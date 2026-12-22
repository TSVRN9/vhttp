//! `contract` for a row from one integer to a 64-bit one: `rax` at the return is a value that the function's `ensures` allows.
use crate::abi::{exit_rel, ret_rep, Layout, World};
use crate::abi_pass::*;
use crate::abi_val::*;
use crate::contract::returned_in;
use crate::contract_row::lemma_row;
use crate::refine::*;
use crate::state::MState;
use crate::step::{End, Env};
use crate::refined_table::refined;
use ctcore::sem::Val;
use ctcore::syntax::IntTy as CTy;
use ctmir::contract::meets;
use ctmir::contract_int::{int1, int_fn, int_arg, lemma_arg, thm_int1, Num};
use ctmir::contract_sem::Both;
use ctmir::mir::MirCrate;
use ctmir::sem::{inst_body, mir_entry, mir_run, strip_pat, tfuel, CallPolicy, Out};
use ctmir::sem_eff_ok::Wit;
use ctmir::sem_eff_ready::{can, env0, ready, thm_env};
use vstd::prelude::*;

verus! {

/// The machine returns after `n` steps, making no system call, and `rax` is a result `f` may give on `a`.
pub open spec fn rax_ok<A: Num, R: Num, F>(w: World, f: F, env: Env, lay: Layout, s: MState, a: A, n: nat) -> bool where F: FnOnce(A) -> R {
    let o = run_at(w, env, lay, s, n);
    o.calls.len() == 0 && (o.end matches End::Returned(s2) && exists|r: R| #[trigger] call_ensures(f, (a,), r) && r.num() == s2.gpr[0] as u128)
}

/// The eight bytes of a register are its number.
proof fn lemma_rd8(x: u64, w1: u64)
    ensures rd_le(value_rd(Mode::One(8), x, w1), 0, 8) == x as nat,
{
    let rd = value_rd(Mode::One(8), x, w1);
    lemma_rd_reg(rd, 0, 8, x);
}

/// `n` bytes of `rd` from `i` are `y`, where the byte `i + j` of `rd` is byte `j` of `y`.
proof fn lemma_rd_reg(rd: spec_fn(int) -> u8, i: int, n: nat, y: u64)
    requires forall|j: int| 0 <= j < n ==> #[trigger] rd(i + j) == byte_of(y, j), n <= 8, n < 8 ==> (y as nat) < p256(n),
    ensures rd_le(rd, i, n) == y as nat,
    decreases n,
{
    reveal_with_fuel(p256, 9);
    if n > 0 {
        assert(rd(i + 0) == byte_of(y, 0));
        assert forall|j: int| 0 <= j < n - 1 implies #[trigger] rd(i + 1 + j) == byte_of(y / 256, j) by { assert(rd(i + (j + 1)) == byte_of(y, j + 1)); }
        lemma_rd_reg(rd, i + 1, (n - 1) as nat, y / 256);
    }
}

pub open spec fn p256(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 256 * p256((n - 1) as nat) }
}

/// A 64-bit integer result is `rax`.
proof fn lemma_rax<R: Num>(w: World, i: nat, lay: Layout, fr: ctcore::sem::Frame, s: MState, s2: MState)
    requires
        exit_rel(w, i, lay, fr, s, s2), inst_body(w.m, i) matches Some(b) && ctmir::sem_eff_ty::prim(w.m, b.locals@[0].ty) == Some(R::cty()),
        ctmir::sem::rigid(w.m, inst_body(w.m, i)->Some_0.locals@[0].ty) != Some(ctmir::mir::RigidTy::Char),
        R::cty() == CTy::U64 || R::cty() == CTy::Usize,
    ensures fr.locals.len() > 0, fr.locals[0] == Val::Int(s2.gpr[0] as u128), fr.slots.len() == inst_body(w.m, i)->Some_0.arg_count,
{
    let t = inst_body(w.m, i)->Some_0.locals@[0].ty;
    assert(strip_pat(w.m, t) == t);
    assert(size_of(w.m, t, tfuel(w.m)) == Some(8nat));
    lemma_rd8(s2.gpr[0], s2.gpr[2]);
}

/// `rax_ok` of every call that `f` allows and that MIR completes.
pub open spec fn word_kept<A: Num, R: Num, F>(w: World, r: Row, f: F) -> bool where F: FnOnce(A) -> R {
    forall|env: Env, lay: Layout, s: MState, a: A, slot: Val, fuel: nat|
        #[trigger] entry(w, r, env, lay, seq![Val::Int(a.num())], seq![slot], s) && call_requires(f, (a,))
            && #[trigger] mir_run(w.m, w.cp, r.inst as nat, mir_entry(w.m, r.inst as nat, seq![Val::Int(a.num())], seq![slot]), fuel) is Done
            ==> exists|n: nat| #[trigger] rax_ok::<A, R, F>(w, f, env, lay, s, a, n)
}

/// The MIR side: the number that `sem` returns is a result that `f` allows.
#[verifier::spinoff_prover]
proof fn lemma_mir<A: Num, R: Num, F: FnOnce(A) -> R>(m: MirCrate, cp: CallPolicy, rk: Seq<usize>, i: nat, f: F, a: A, slot: Val, fuel: nat, x: u128)
    requires
        meets(m, i, f, true), can(m, cp, rk, i), int1::<A, R>(m, i), call_requires(f, (a,)),
        mir_run(m, cp, i, mir_entry(m, i, seq![Val::Int(a.num())], seq![slot]), fuel) matches Out::Done(fr, _, _) && fr.slots.len() == 1 && fr.locals.len() > 0 && fr.locals[0] == Val::Int(x),
    ensures exists|r: R| #[trigger] call_ensures(f, (a,), r) && r.num() == x,
{
    let (k, full) = choose|k: Both, full: Wit| ready(m, cp, k, rk, full, i);
    lemma_arg(m, k, i, env0(0), a, slot);
    let e = thm_env(m, cp, k, rk, full, i, int_arg(m, i, a));
    thm_int1::<A, R, F>(m, cp, k, i, f, e, a, slot, fuel, x);
}

/// One call.
proof fn lemma_word<A: Num, R: Num, F: FnOnce(A) -> R>(w: World, r: Row, g: Option<LeakFn>, rk: Seq<usize>, f: F, env: Env, lay: Layout, s: MState, a: A, slot: Val, fuel: nat) -> (n: nat)
    requires
        fn_refines(w, r, g), entry(w, r, env, lay, seq![Val::Int(a.num())], seq![slot], s),
        meets(w.m, r.inst as nat, f, true), can(w.m, w.cp, rk, r.inst as nat), int1::<A, R>(w.m, r.inst as nat), call_requires(f, (a,)),
        R::cty() == CTy::U64 || R::cty() == CTy::Usize,
        mir_run(w.m, w.cp, r.inst as nat, mir_entry(w.m, r.inst as nat, seq![Val::Int(a.num())], seq![slot]), fuel) is Done,
    ensures rax_ok::<A, R, F>(w, f, env, lay, s, a, n),
{
    let (args, slots, i) = (seq![Val::Int(a.num())], seq![slot], r.inst as nat);
    let n = lemma_row(w, r, g, env, lay, args, slots, s, fuel);
    let fr = mir_out(w, r, args, slots, fuel)->Done_0;
    let s2 = run_at(w, env, lay, s, n).end->Returned_0;
    lemma_rax::<R>(w, i, lay, fr, s, s2);
    lemma_mir::<A, R, F>(w.m, w.cp, rk, i, f, a, slot, fuel, s2.gpr[0] as u128);
    n
}

/// **A row from an integer to a 64-bit integer honours the contract**: called with an `a` that `f` allows, as `entry` places it, the machine returns with
/// a result in `rax` that `f`'s `ensures` allows on `a`. The premise is `meets`; `can` and `int1` are checked (`ctmir::sem_eff_ready`).
pub proof fn thm_word<A: Num, R: Num, F: FnOnce(A) -> R>(w: World, r: Row, g: Option<LeakFn>, rk: Seq<usize>, f: F)
    requires
        fn_refines(w, r, g), can(w.m, w.cp, rk, r.inst as nat), int1::<A, R>(w.m, r.inst as nat), R::cty() == CTy::U64 || R::cty() == CTy::Usize,
    ensures meets(w.m, r.inst as nat, f, true) ==> word_kept::<A, R, F>(w, r, f),
{
    if meets(w.m, r.inst as nat, f, true) { lemma_words::<A, R, F>(w, r, g, rk, f); }
}

proof fn lemma_words<A: Num, R: Num, F: FnOnce(A) -> R>(w: World, r: Row, g: Option<LeakFn>, rk: Seq<usize>, f: F)
    requires
        fn_refines(w, r, g), meets(w.m, r.inst as nat, f, true), can(w.m, w.cp, rk, r.inst as nat), int1::<A, R>(w.m, r.inst as nat), R::cty() == CTy::U64 || R::cty() == CTy::Usize,
    ensures word_kept::<A, R, F>(w, r, f),
{
    assert forall|env: Env, lay: Layout, s: MState, a: A, slot: Val, fuel: nat|
        #[trigger] entry(w, r, env, lay, seq![Val::Int(a.num())], seq![slot], s) && call_requires(f, (a,))
            && #[trigger] mir_run(w.m, w.cp, r.inst as nat, mir_entry(w.m, r.inst as nat, seq![Val::Int(a.num())], seq![slot]), fuel) is Done
            implies exists|n: nat| #[trigger] rax_ok::<A, R, F>(w, f, env, lay, s, a, n) by {
        let n = lemma_word::<A, R, F>(w, r, g, rk, f, env, lay, s, a, slot, fuel);
        assert(rax_ok::<A, R, F>(w, f, env, lay, s, a, n));
    }
}

/// `thm_word` of a row of a table that was accepted (`refined_table::check_refined`).
pub proof fn thm_word_row<A: Num, R: Num, F: FnOnce(A) -> R>(w: World, r: Row, rk: Seq<usize>, f: F)
    requires refined(w, r), can(w.m, w.cp, rk, r.inst as nat), int_fn(w.m, r.inst as nat, A::cty(), R::cty()), R::cty() == CTy::U64 || R::cty() == CTy::Usize,
    ensures meets(w.m, r.inst as nat, f, true) ==> word_kept::<A, R, F>(w, r, f),
{
    reveal(refined);
    let g = choose|g: Option<LeakFn>| fn_refines(w, r, g);
    thm_word::<A, R, F>(w, r, g, rk, f);
}

} // verus!
