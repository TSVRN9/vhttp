//! CT-ASM NUM-R2 (docs/design/ct-asm.md §15.4): `rel_mem`'s facts hold. With `sound_rel`, the only place
//! `rel::rel_ok` is revealed (R-A3).
//! - `lemma_rel_kill`: a fact or congruence whose variables a step leaves unchanged (`same_at`) and whose meaning it
//!   keeps (`rel::compat`, R-A1) still holds (§15.4 `lemma_rel_kill`; generic in the kill set).
//! - `lemma_rel_gen_mem`: a spill's or reload's equality and its congruence copies hold (§15.4 `lemma_rel_gen`, the
//!   spill/reload group).
//! - `lemma_rel_mem`: `sound::rel_one` for `rel_mem::mem_cls`, from what each step writes (`step_ok_mem`, one lemma
//!   per instruction: `lemma_st_mov_st`, `lemma_st_mov_ld`, `lemma_st_push`, `lemma_st_pop`, `lemma_st_call`,
//!   `lemma_st_ret`, `lemma_st_jmp`).
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge::{insn_at, succ_at};
#[cfg(verus_keep_ghost)]
use crate::judge_fact::{fin, fin_cmp};
#[cfg(verus_keep_ghost)]
use crate::judge_mem::{acc, add_val, at_rsp, gpr, set_gpr, store, sub_val, Env};
#[cfg(verus_keep_ghost)]
use crate::judge_post::post;
#[cfg(verus_keep_ghost)]
use crate::rel::*;
#[cfg(verus_keep_ghost)]
use crate::rel_mem::*;
#[cfg(verus_keep_ghost)]
use crate::seed::{read64, wrap};
#[cfg(verus_keep_ghost)]
use crate::seed_wit::lemma_gpr_of;
#[cfg(verus_keep_ghost)]
use crate::sem::{decoded, step, Ctx, Leak, MState, StepOut};
#[cfg(verus_keep_ghost)]
use crate::sem_core::{ea, merge_gpr, put_bytes, read_mem, read_opnd, write_opnd, wrap as cwrap};
#[cfg(verus_keep_ghost)]
use crate::sem_ctl::{ctl_exec, pop64, push64, rsp_of, target_of};
#[cfg(verus_keep_ghost)]
use crate::sem_alu::alu_exec;
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::sound_acc::{lemma_acc_off, lemma_span_mapped};
#[cfg(verus_keep_ghost)]
use crate::sound_alu_mov::{exec_alu_mov, lemma_step_alu_mov_glue, s1_alu_mov};
#[cfg(verus_keep_ghost)]
use crate::sound_bytes::lemma_read64_le;
#[cfg(verus_keep_ghost)]
use crate::sound_ctl::s1_ctl;
#[cfg(verus_keep_ghost)]
use crate::sound_rel::{lemma_seed_rel, lemma_val_eq};
#[cfg(verus_keep_ghost)]
use crate::sound_wr::{lemma_slot_kept, lemma_slot_new, lemma_store_keeps, put_st};
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::{bit8, cst, exact, slot_at};
#[cfg(verus_keep_ghost)]
use crate::theorem::ctx_of;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::lemma_small_mod;
use vstd::prelude::*;

verus! {

// ---- the generic kill ----

/// `v`'s value is the same in `s` and `t` (a slot outside the stack has none).
pub open spec fn same_at(e: Env, f: Frame, s: MState, t: MState, v: Var) -> bool {
    match v {
        Var::G(r) => t.gpr[gpr_index(r) as int] == s.gpr[gpr_index(r) as int],
        Var::S(p) => in_slot(e, f, p as int) ==> read64(t, addr(f, Region::Stack, p as int)) == read64(s, addr(f, Region::Stack, p as int)),
        Var::L(_) => true,
    }
}

/// An element of a filter is one of the sequence's.
pub proof fn lemma_filter_src<A>(s: Seq<A>, p: spec_fn(A) -> bool, i: int) -> (k: int)
    requires 0 <= i < s.filter(p).len(),
    ensures 0 <= k < s.len(), s[k] == s.filter(p)[i],
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() == 0 {
        0
    } else if i < s.drop_last().filter(p).len() {
        lemma_filter_src(s.drop_last(), p, i)
    } else {
        s.len() - 1
    }
}

/// A variable unchanged and `compat` has one value before and after (in any `b2` with `b`'s registers and slots).
proof fn lemma_var_kept(e: Env, f: Frame, a: AbsSt, b: AbsSt, b2: AbsSt, s: MState, t: MState, v: Var)
    requires desc(e, f, a, s), compat(a.gpr, a.stk, b.gpr, b.stk, v), same_at(e, f, s, t, v), b2.gpr == b.gpr, b2.stk == b.stk,
    ensures nu(e, f, a, s)(v) == nu(e, f, b2, t)(v),
{
    lemma_val_eq(e, f, a, a, b, s, v);
}

/// A fact holds under `nb` if it holds under `na` and the two agree on its variables.
proof fn lemma_fact_same(na: spec_fn(Var) -> int, nb: spec_fn(Var) -> int, x: Fact)
    requires holds(na, x), x.t0.a == 0 || na(x.t0.v) == nb(x.t0.v), x.t1.a == 0 || na(x.t1.v) == nb(x.t1.v),
        x.t2.a == 0 || na(x.t2.v) == nb(x.t2.v),
    ensures holds(nb, x),
{
    if x.t0.a == 0 { assert(0 * na(x.t0.v) == 0 && 0 * nb(x.t0.v) == 0); }
    if x.t1.a == 0 { assert(0 * na(x.t1.v) == 0 && 0 * nb(x.t1.v) == 0); }
    if x.t2.a == 0 { assert(0 * na(x.t2.v) == 0 && 0 * nb(x.t2.v) == 0); }
}

/// A fact whose variables are kept still holds.
#[verifier::spinoff_prover]
proof fn lemma_kept_fact(e: Env, f: Frame, a: AbsSt, b: AbsSt, b2: AbsSt, s: MState, t: MState, kill: spec_fn(Var) -> bool, x: Fact)
    requires
        desc(e, f, a, s), b2.gpr == b.gpr, b2.stk == b.stk, holds(nu(e, f, a, s), x), keep_f(a, b, kill, x),
        forall|v: Var| !kill(v) ==> #[trigger] same_at(e, f, s, t, v),
    ensures holds(nu(e, f, b2, t), x),
{
    if x.t0.a != 0 { lemma_var_kept(e, f, a, b, b2, s, t, x.t0.v); }
    if x.t1.a != 0 { lemma_var_kept(e, f, a, b, b2, s, t, x.t1.v); }
    if x.t2.a != 0 { lemma_var_kept(e, f, a, b, b2, s, t, x.t2.v); }
    lemma_fact_same(nu(e, f, a, s), nu(e, f, b2, t), x);
}

/// §15.4 `lemma_rel_kill`: a fact or congruence of `a` whose variables `kill` spares (each unchanged from `s` to `t`)
/// and keep their meaning into `b` (R-A1) holds of `t` in any state `b2` with `b`'s registers and slots.
#[verifier::spinoff_prover]
pub proof fn lemma_rel_kill(e: Env, f: Frame, a: AbsSt, b: AbsSt, b2: AbsSt, s: MState, t: MState, kill: spec_fn(Var) -> bool)
    requires
        desc(e, f, a, s), rel_ok(e, f, a, s), b2.gpr == b.gpr, b2.stk == b.stk,
        forall|v: Var| !kill(v) ==> #[trigger] same_at(e, f, s, t, v),
    ensures
        forall|j: int| 0 <= j < kept(a, b, kill).facts.len() ==> holds(nu(e, f, b2, t), #[trigger] kept(a, b, kill).facts[j]),
        forall|j: int| 0 <= j < kept(a, b, kill).cong.len() ==> cong_holds(nu(e, f, b2, t), #[trigger] kept(a, b, kill).cong[j]),
{
    reveal(rel_ok);
    let pf = |x: Fact| keep_f(a, b, kill, x);
    let pc = |c: Cong| keep_v(a, b, kill, c.v);
    assert forall|j: int| 0 <= j < kept(a, b, kill).facts.len() implies holds(nu(e, f, b2, t), #[trigger] kept(a, b, kill).facts[j]) by {
        a.rel.facts.lemma_filter_pred(pf, j);
        let k = lemma_filter_src(a.rel.facts, pf, j);
        assert(holds(nu(e, f, a, s), a.rel.facts[k]));
        lemma_kept_fact(e, f, a, b, b2, s, t, kill, a.rel.facts[k]);
    }
    assert forall|j: int| 0 <= j < kept(a, b, kill).cong.len() implies cong_holds(nu(e, f, b2, t), #[trigger] kept(a, b, kill).cong[j]) by {
        let c = a.rel.cong.filter(pc)[j];
        a.rel.cong.lemma_filter_pred(pc, j);
        let k = lemma_filter_src(a.rel.cong, pc, j);
        assert(cong_holds(nu(e, f, a, s), a.rel.cong[k]));
        lemma_var_kept(e, f, a, b, b2, s, t, c.v);
    }
}

// ---- the generated facts ----

/// §15.4 `lemma_rel_gen`, spill/reload group: `d = x` and `x`'s congruences moved to `d` hold of `t` when `d`'s
/// value there is `x`'s, both there and before the step.
pub proof fn lemma_rel_gen_mem(e: Env, f: Frame, a: AbsSt, b2: AbsSt, s: MState, t: MState, d: Var, x: Var)
    requires rel_ok(e, f, a, s), nu(e, f, b2, t)(d) == nu(e, f, b2, t)(x), nu(e, f, b2, t)(d) == nu(e, f, a, s)(x),
    ensures
        forall|j: int| 0 <= j < eq_facts(d, x).len() ==> holds(nu(e, f, b2, t), #[trigger] eq_facts(d, x)[j]),
        forall|j: int| 0 <= j < cong_copy(a.rel.cong, d, x).len() ==> cong_holds(nu(e, f, b2, t), #[trigger] cong_copy(a.rel.cong, d, x)[j]),
{
    lemma_eq_facts(nu(e, f, b2, t), d, x);
    lemma_cong_copy(e, f, a, b2, s, t, d, x);
}

/// `d = x` holds where `d` and `x` have one value.
proof fn lemma_eq_facts(n: spec_fn(Var) -> int, d: Var, x: Var)
    requires n(d) == n(x),
    ensures forall|j: int| 0 <= j < eq_facts(d, x).len() ==> holds(n, #[trigger] eq_facts(d, x)[j]),
{
    let (g0, g1) = (eq_facts(d, x)[0], eq_facts(d, x)[1]);
    assert(g0.t0.a as int == 1 && g0.t1.a as int == -1 && g0.t2.a as int == 0 && g0.c == 0);
    assert(g1.t0.a as int == 1 && g1.t1.a as int == -1 && g1.t2.a as int == 0 && g1.c == 0);
    assert(1 * n(d) + -1 * n(x) + 0 * n(x) == 0) by (nonlinear_arith) requires n(d) == n(x);
    assert(1 * n(x) + -1 * n(d) + 0 * n(x) == 0) by (nonlinear_arith) requires n(d) == n(x);
    assert(holds(n, g0));
    assert(holds(n, g1));
}

/// `x`'s congruences hold of `d` where `d`'s value is `x`'s before the step.
#[verifier::spinoff_prover]
proof fn lemma_cong_copy(e: Env, f: Frame, a: AbsSt, b2: AbsSt, s: MState, t: MState, d: Var, x: Var)
    requires rel_ok(e, f, a, s), nu(e, f, b2, t)(d) == nu(e, f, a, s)(x),
    ensures forall|j: int| 0 <= j < cong_copy(a.rel.cong, d, x).len() ==> cong_holds(nu(e, f, b2, t), #[trigger] cong_copy(a.rel.cong, d, x)[j]),
{
    reveal(rel_ok);
    let p = |c: Cong| c.v == x;
    let m = |c: Cong| Cong { v: d, ..c };
    let fl = a.rel.cong.filter(p);
    assert(cong_copy(a.rel.cong, d, x) == fl.map_values(m));
    assert forall|j: int| 0 <= j < cong_copy(a.rel.cong, d, x).len() implies cong_holds(nu(e, f, b2, t), #[trigger] cong_copy(a.rel.cong, d, x)[j]) by {
        a.rel.cong.lemma_filter_pred(p, j);
        let k = lemma_filter_src(a.rel.cong, p, j);
        assert(cong_holds(nu(e, f, a, s), a.rel.cong[k]));
        assert(cong_copy(a.rel.cong, d, x)[j] == m(fl[j]));
    }
}

// ---- what each step writes ----

/// What a step of `i` from `s` (described by `a`) to `t` (in successor `b`) does to the facts' variables: the
/// registers `i` does not write and the slots its store does not hit keep their values; `i`'s equality `d = x` holds
/// in `b`, with `d`'s value `x`'s before the step.
pub open spec fn step_ok_mem(e: Env, f: Frame, i: Instr, next: u64, a: AbsSt, b: AbsSt, s: MState, t: MState) -> bool {
    &&& forall|k: int| 0 <= k < 16 && !wr_gpr(i, k) ==> #[trigger] t.gpr[k] == s.gpr[k]
    &&& forall|p: int| in_slot(e, f, p) && !hits(e, i, next, a, p) ==>
        #[trigger] read64(t, addr(f, Region::Stack, p)) == read64(s, addr(f, Region::Stack, p))
    &&& eq_ok(e, f, i, next, a, b, s, t)
}

/// `i`'s equality `d = x` holds in `b`, with `d`'s value `x`'s before the step.
pub open spec fn eq_ok(e: Env, f: Frame, i: Instr, next: u64, a: AbsSt, b: AbsSt, s: MState, t: MState) -> bool {
    eq_mem(e, i, next, a) matches Some((d, x)) ==> val(e, f, b, t, d) == val(e, f, b, t, x) && val(e, f, b, t, d) == val(e, f, a, s, x)
}

/// One step of `i` at `pc` from a state `a` describes, landing at successor `j`.
pub open spec fn pre_mem(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState,
    ev: Seq<Leak>, j: int) -> bool {
    &&& insn_at(e.img, pc) == Some((i, n)) && post(e, i, pc, n, a) == Some(succ)
    &&& at_pc(e, f, pc, s) && desc(e, f, a, s) && rel_ok(e, f, a, s)
    &&& step(ctx_of(e.img, e.seed, f.b), s) == StepOut::Next(t, ev) && 0 <= j < succ.len()
}

/// `acc` does not read the recorded comparison.
proof fn lemma_acc_cmp(e: Env, a: AbsSt, m: Mem, nx: u64, n: nat, w: bool)
    ensures acc(e, AbsSt { cmp: None, ..a }, m, nx, n, w) == acc(e, a, m, nx, n, w),
{
    reveal(acc);
    reveal(crate::judge_mem::span_rel);
}

/// `fin` of a `mov`, `push` or `pop` only sets the recorded comparison.
proof fn lemma_fin_mem(e: Env, i: Instr, nx: u64, a: AbsSt, a1: AbsSt)
    requires i is Mov || i is Push || i is Pop,
    ensures fin(e, i, nx, a, a1) == (AbsSt { cmp: fin_cmp(e, a, i, nx, a1.cmp), ..a1 }),
{
    reveal(fin);
}

/// An exact 8-byte stack store's value is the last slot at its offset.
proof fn lemma_store_top(a: AbsSt, rg: Range, n: nat, sec: spec_fn(int) -> bool, v: AbsVal)
    requires exact(rg),
    ensures slot_at(store(a, Region::Stack, rg, n, sec, v, true).stk, rg.lo as int) == Some(v),
{
    reveal(store);
    let st = store(a, Region::Stack, rg, n, sec, v, true).stk;
    assert(st.len() > 0 && st.last() == (rg.lo, v));
}

/// An `nb`-byte store of `y` at `m`: the slots it does not hit read as before; an exact 8-byte stack store reads back
/// as `y`.
#[verifier::spinoff_prover]
proof fn lemma_st_slots(e: Env, f: Frame, a: AbsSt, s: MState, t: MState, m: Mem, next: u64, nb: nat, y: u64)
    requires desc(e, f, a, s), rel_ok(e, f, a, s), 0 < nb <= 8, t.mem == put_bytes(s.mem, ea(s, m, wrap(f.b + next)), nb, y as nat),
        acc(e, a, m, next, nb, true) is Some,
    ensures
        forall|p: int| in_slot(e, f, p) && !hit_at(e, a, m, next, nb, p) ==>
            #[trigger] read64(t, addr(f, Region::Stack, p)) == read64(s, addr(f, Region::Stack, p)),
        (acc(e, a, m, next, nb, true) matches Some((r, rg)) ==> (r is Stack && exact(rg) && nb == 8 ==>
            in_slot(e, f, rg.lo as int) && read64(t, addr(f, Region::Stack, rg.lo as int)) == Some(y))),
{
    let (r, rg) = acc(e, a, m, next, nb, true)->Some_0;
    let x = ea(s, m, wrap(f.b + next));
    let o = lemma_acc_off(e, f, a, s, m, next, nb, true);
    lemma_span_mapped(e, f, s, r, o, x, nb);
    let u = put_st(s, x, nb, y as nat);
    assert(t.mem == u.mem);
    assert forall|p: int| in_slot(e, f, p) && !hit_at(e, a, m, next, nb, p) implies
        #[trigger] read64(t, addr(f, Region::Stack, p)) == read64(s, addr(f, Region::Stack, p)) by {
        lemma_slot_kept(e, f, s, r, o, x, nb, y as nat, p);
        assert(read64(t, addr(f, Region::Stack, p)) == read64(u, addr(f, Region::Stack, p)));
    }
    if r is Stack && exact(rg) && nb == 8 {
        assert(in_reg(e, f, r, o + 0) && in_reg(e, f, r, o + 7));
        assert(addr(f, r, o + 0) == x);
        lemma_slot_new(s, x, y);
        assert(read64(t, x) == read64(u, x));
    }
}

/// An exact 8-byte load of a stack slot reads the slot.
#[verifier::spinoff_prover]
pub proof fn lemma_ld_slot(e: Env, f: Frame, a: AbsSt, s: MState, m: Mem, next: u64, rg: Range)
    requires desc(e, f, a, s), rel_ok(e, f, a, s), acc(e, a, m, next, 8, false) == Some((Region::Stack, rg)), exact(rg),
    ensures
        in_slot(e, f, rg.lo as int),
        (read_mem(s, ea(s, m, wrap(f.b + next)), 8) matches Some(v) && read64(s, addr(f, Region::Stack, rg.lo as int)) == Some(v as u64)),
{
    let x = ea(s, m, wrap(f.b + next));
    let o = lemma_acc_off(e, f, a, s, m, next, 8, false);
    lemma_span_mapped(e, f, s, Region::Stack, o, x, 8);
    lemma_read64_le(s, x);
    assert(in_reg(e, f, Region::Stack, o + 0) && in_reg(e, f, Region::Stack, o + 7));
    assert(addr(f, Region::Stack, o + 0) == x);
}

/// A `Ctl` step that goes on is `ctl_exec` on the fetched state.
#[verifier::spinoff_prover]
proof fn lemma_ctl_next(e: Env, f: Frame, pc: u64, s: MState, i: Instr, n: nat, t: MState, ev: Seq<Leak>)
    requires at_pc(e, f, pc, s), insn_at(e.img, pc) == Some((i, n)), grp(i) == Grp::Ctl,
        step(ctx_of(e.img, e.seed, f.b), s) == StepOut::Next(t, ev),
    ensures (ctl_exec(ctx_of(e.img, e.seed, f.b), moved(i, f.b), s1_ctl(s, n)) matches Some((t2, _)) && t2 == t),
{
    hide(crate::sem::exec_alu);
    hide(crate::sem::exec_mov);
    hide(crate::sem::exec_shift);
    hide(crate::sem::exec_arith);
    hide(crate::sem::exec_flag);
    hide(crate::sem::exec_sse);
    hide(crate::sem::exec_str);
    hide(ctl_exec);
    assert(decoded(s) == Some((moved(i, f.b), n)));
}

/// A described state has 16 registers.
proof fn lemma_desc_len(e: Env, f: Frame, a: AbsSt, s: MState)
    requires desc(e, f, a, s),
    ensures s.gpr.len() == 16,
{
}

/// `push64`'s state: `rsp` moved down 8 and the value stored there.
/// A call's state: the return address pushed and `rsp` lowered by 8, whatever the context.
proof fn lemma_call_exec(ctx: Ctx, i: Instr, u: MState, t: MState)
    requires i is Call, ctl_exec(ctx, i, u) matches Some((t2, _)) && t2 == t,
    ensures t.gpr == u.gpr.update(4, cwrap(rsp_of(u) as int - 8)),
        t.mem == put_bytes(u.mem, cwrap(rsp_of(u) as int - 8), 8, u.rip as nat),
{
    lemma_push64(u, u.rip);
    let s2 = push64(u, u.rip)->Some_0.0;
    assert(t.gpr =~= s2.gpr);
}

proof fn lemma_push64(u: MState, y: u64)
    requires push64(u, y) is Some,
    ensures
        push64(u, y)->Some_0.0.gpr == u.gpr.update(4, cwrap(rsp_of(u) as int - 8)),
        push64(u, y)->Some_0.0.mem == put_bytes(u.mem, cwrap(rsp_of(u) as int - 8), 8, y as nat),
{
}

/// A `push` or `call`'s return address push of `y`: the registers but `rsp` and the slots it does not hit keep their
/// values.
#[verifier::spinoff_prover]
proof fn lemma_st_push8(e: Env, f: Frame, i: Instr, next: u64, a: AbsSt, s: MState, t: MState, y: u64, r4: u64)
    requires desc(e, f, a, s), rel_ok(e, f, a, s), i is Push || i is Call, s.gpr.len() == 16, t.gpr == s.gpr.update(4, r4),
        t.mem == put_bytes(s.mem, cwrap(s.gpr[4] as int - 8), 8, y as nat),
    ensures
        forall|k: int| 0 <= k < 16 && !wr_gpr(i, k) ==> #[trigger] t.gpr[k] == s.gpr[k],
        forall|p: int| in_slot(e, f, p) && !hits(e, i, next, a, p) ==>
            #[trigger] read64(t, addr(f, Region::Stack, p)) == read64(s, addr(f, Region::Stack, p)),
        (acc(e, a, rsp_m(-8i64), next, 8, true) matches Some((r, rg)) ==> (r is Stack && exact(rg) ==>
            in_slot(e, f, rg.lo as int) && read64(t, addr(f, Region::Stack, rg.lo as int)) == Some(y))),
{
    hide(desc);
    let m = rsp_m(-8i64);
    assert(ea(s, m, wrap(f.b + next)) == cwrap(s.gpr[4] as int - 8));
    if acc(e, a, m, next, 8, true) is Some {
        lemma_st_slots(e, f, a, s, t, m, next, 8, y);
    }
}

/// `push %q`'s equality `S(o) = G(q)`.
#[verifier::spinoff_prover]
proof fn lemma_push_gen(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState,
    ev: Seq<Leak>, j: int, q: Gpr)
    requires pre_mem(e, f, pc, a, s, i, n, succ, t, ev, j), i == (Instr::Push { src: Opnd::Reg(q) }),
        eq_mem(e, i, (pc + n) as u64, a) is Some, t.gpr[gpr_index(q) as int] == s.gpr[gpr_index(q) as int],
        ({
            let rg = acc(e, a, rsp_m(-8i64), (pc + n) as u64, 8, true)->Some_0.1;
            in_slot(e, f, rg.lo as int) && read64(t, addr(f, Region::Stack, rg.lo as int)) == Some(s.gpr[gpr_index(q) as int])
        }),
    ensures eq_ok(e, f, i, (pc + n) as u64, a, succ[j].1, s, t),
{
    hide(desc);
    let next = (pc + n) as u64;
    let m = rsp_m(-8i64);
    let gq = gpr_index(q) as int;
    lemma_gpr_of(q);
    let rg = acc(e, a, m, next, 8, true)->Some_0.1;
    let a1 = AbsSt { cmp: None, ..a };
    lemma_acc_cmp(e, a, m, next, 8, true);
    let v = a.gpr[gq];
    let sec = |k: int| bit8(v.sec, k);
    let a3 = store(a1, Region::Stack, rg, 8, sec, v, true);
    lemma_store_keeps(a1, Region::Stack, rg, 8, sec, v, true);
    lemma_store_top(a1, rg, 8, sec, v);
    assert(at_rsp(-8i64) == Opnd::Mem(m));
    let a4 = set_gpr(a3, Gpr::Rsp, sub_val(Width::W8, gpr(a1, Gpr::Rsp), cst(Width::W8, 8)));
    lemma_fin_mem(e, i, next, a, a4);
    assert(succ[j].1 == AbsSt { cmp: fin_cmp(e, a, i, next, a4.cmp), ..a4 });
}

/// A filter by offset that keeps `o` keeps the last slot at `o`.
proof fn lemma_filter_slot(stk: Seq<(i128, AbsVal)>, p: spec_fn((i128, AbsVal)) -> bool, o: int)
    requires forall|s: (i128, AbsVal)| s.0 == o ==> #[trigger] p(s),
    ensures slot_at(stk.filter(p), o) == slot_at(stk, o),
    decreases stk.len(),
{
    reveal(Seq::filter);
    if stk.len() > 0 {
        lemma_filter_slot(stk.drop_last(), p, o);
        let g = stk.drop_last().filter(p);
        if p(stk.last()) {
            assert(stk.filter(p) == g.push(stk.last()));
            assert(g.push(stk.last()).drop_last() =~= g);
        }
    }
}

/// An exact 8-byte stack store keeps a slot 8 bytes or more away.
proof fn lemma_store_far(a: AbsSt, rg: Range, sec: spec_fn(int) -> bool, v: AbsVal, o: int)
    requires exact(rg), rg.hi + 8 <= i128::MAX, o + 8 <= rg.lo || rg.lo + 8 <= o,
    ensures slot_at(store(a, Region::Stack, rg, 8, sec, v, true).stk, o) == slot_at(a.stk, o),
{
    reveal(store);
    let h = (rg.hi + 8) as i128;
    let p = |s: (i128, AbsVal)| !(s.0 < h && rg.lo < s.0 + 8);
    lemma_filter_slot(a.stk, p, o);
    let k = a.stk.filter(p);
    assert(k.push((rg.lo, v)).drop_last() =~= k);
}

/// `push m`'s equality `S(new) = S(o)` (PUSH-MEM).
#[verifier::spinoff_prover]
proof fn lemma_push_mem_gen(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState,
    ev: Seq<Leak>, j: int, m0: Mem, y: u64)
    requires pre_mem(e, f, pc, a, s, i, n, succ, t, ev, j), i == (Instr::Push { src: Opnd::Mem(m0) }),
        eq_mem(e, i, (pc + n) as u64, a) is Some,
        ({
            let r = acc(e, a, m0, (pc + n) as u64, 8, false)->Some_0.1;
            let w = acc(e, a, rsp_m(-8i64), (pc + n) as u64, 8, true)->Some_0.1;
            &&& in_slot(e, f, w.lo as int) && read64(t, addr(f, Region::Stack, w.lo as int)) == Some(y)
            &&& in_slot(e, f, r.lo as int) && read64(s, addr(f, Region::Stack, r.lo as int)) == Some(y)
            &&& read64(t, addr(f, Region::Stack, r.lo as int)) == Some(y)
            &&& w.hi + 8 <= i128::MAX
        }),
    ensures eq_ok(e, f, i, (pc + n) as u64, a, succ[j].1, s, t),
{
    hide(desc);
    let next = (pc + n) as u64;
    let m = rsp_m(-8i64);
    let r = acc(e, a, m0, next, 8, false)->Some_0.1;
    let w = acc(e, a, m, next, 8, true)->Some_0.1;
    let a1 = AbsSt { cmp: None, ..a };
    lemma_acc_cmp(e, a, m0, next, 8, false);
    lemma_acc_cmp(e, a, m, next, 8, true);
    let v = slot_at(a.stk, r.lo as int)->Some_0;
    assert(crate::judge_mem::rd(e, a1, Opnd::Mem(m0), Width::W8, next) == Some(v));
    let sec = |k: int| bit8(v.sec, k);
    let a3 = store(a1, Region::Stack, w, 8, sec, v, true);
    lemma_store_keeps(a1, Region::Stack, w, 8, sec, v, true);
    lemma_store_top(a1, w, 8, sec, v);
    lemma_store_far(a1, w, sec, v, r.lo as int);
    assert(at_rsp(-8i64) == Opnd::Mem(m));
    let a4 = set_gpr(a3, Gpr::Rsp, sub_val(Width::W8, gpr(a1, Gpr::Rsp), cst(Width::W8, 8)));
    lemma_fin_mem(e, i, next, a, a4);
    assert(succ[j].1 == AbsSt { cmp: fin_cmp(e, a, i, next, a4.cmp), ..a4 });
}

/// PUSH-MEM's equality from the step's state `t`, `u` the state after the fetch and `y` the value read.
#[verifier::spinoff_prover]
proof fn lemma_st_push_mem(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState,
    ev: Seq<Leak>, j: int, m0: Mem, u: MState, y: u64)
    requires pre_mem(e, f, pc, a, s, i, n, succ, t, ev, j), i == (Instr::Push { src: Opnd::Mem(m0) }),
        eq_mem(e, i, (pc + n) as u64, a) is Some, u == s1_ctl(s, n), u.mem == s.mem, u.gpr == s.gpr, u.rip == wrap(f.b + (pc + n) as u64),
        read_opnd(u, Opnd::Mem(m0), Width::W8, u.rip) matches Some((z, _)) && z == y,
        forall|p: int| in_slot(e, f, p) && !hits(e, i, (pc + n) as u64, a, p) ==>
            #[trigger] read64(t, addr(f, Region::Stack, p)) == read64(s, addr(f, Region::Stack, p)),
        ({
            let w = acc(e, a, rsp_m(-8i64), (pc + n) as u64, 8, true)->Some_0.1;
            in_slot(e, f, w.lo as int) && read64(t, addr(f, Region::Stack, w.lo as int)) == Some(y)
        }),
    ensures eq_ok(e, f, i, (pc + n) as u64, a, succ[j].1, s, t),
{
    hide(post);
    hide(step);
    hide(read64);
    hide(read_mem);
    hide(eq_ok);
    let next = (pc + n) as u64;
    let r = acc(e, a, m0, next, 8, false)->Some_0.1;
    lemma_ld_slot(e, f, a, s, m0, next, r);
    lemma_read_mem_mem(s, u);
    assert(ea(u, m0, u.rip) == ea(s, m0, wrap(f.b + next)));
    assert(read64(s, addr(f, Region::Stack, r.lo as int)) == Some(y));
    assert(!hits(e, i, next, a, r.lo as int));
    let _ = lemma_acc_off(e, f, a, s, rsp_m(-8i64), next, 8, true);
    lemma_push_mem_gen(e, f, pc, a, s, i, n, succ, t, ev, j, m0, y);
}

#[verifier::spinoff_prover]
proof fn lemma_st_push(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState,
    ev: Seq<Leak>, j: int, src: Opnd)
    requires pre_mem(e, f, pc, a, s, i, n, succ, t, ev, j), i == (Instr::Push { src }),
    ensures step_ok_mem(e, f, i, (pc + n) as u64, a, succ[j].1, s, t),
{
    hide(post);
    hide(desc);
    hide(step);
    hide(read_opnd);
    hide(read64);
    hide(eq_ok);
    hide(eq_mem);
    hide(ctl_exec);
    hide(hits);
    let next = (pc + n) as u64;
    let u = s1_ctl(s, n);
    lemma_ctl_next(e, f, pc, s, i, n, t, ev);
    assert(moved(i, f.b) == i);
    lemma_push_rip(e, f, pc, s, i, n);
    let y = lemma_push_exec(ctx_of(e.img, e.seed, f.b), i, src, u, t);
    lemma_desc_len(e, f, a, s);
    lemma_st_push8(e, f, i, next, a, s, t, y, cwrap(rsp_of(u) as int - 8));
    lemma_push_eq(e, f, pc, a, s, i, n, succ, t, ev, j, src, u, y);
}

/// `rip` after a `push`'s fetch.
proof fn lemma_push_rip(e: Env, f: Frame, pc: u64, s: MState, i: Instr, n: nat)
    requires at_pc(e, f, pc, s), insn_at(e.img, pc) == Some((i, n)),
    ensures s1_ctl(s, n).rip == wrap(f.b + (pc + n) as u64),
{
    crate::sound_alu_mov::lemma_insn_len_alu_mov(e.img, pc, i, n);
    crate::sound_alu_mov::lemma_rip_alu_mov(f, pc, n, s.rip);
}

/// A `push`'s state: the operand's value `y`, read at the old `rsp`, stored below it, and `rsp` lowered by 8.
proof fn lemma_push_exec(ctx: Ctx, i: Instr, src: Opnd, u: MState, t: MState) -> (y: u64)
    requires i == (Instr::Push { src }), ctl_exec(ctx, i, u) matches Some((t2, _)) && t2 == t,
    ensures read_opnd(u, src, Width::W8, u.rip) matches Some((z, _)) && z == y,
        t.gpr == u.gpr.update(4, cwrap(rsp_of(u) as int - 8)),
        t.mem == put_bytes(u.mem, cwrap(rsp_of(u) as int - 8), 8, y as nat),
{
    hide(read_opnd);
    let y = read_opnd(u, src, Width::W8, u.rip)->Some_0.0;
    lemma_push64(u, y);
    y
}

/// `push`'s equality, by its operand.
#[verifier::spinoff_prover]
proof fn lemma_push_eq(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState,
    ev: Seq<Leak>, j: int, src: Opnd, u: MState, y: u64)
    requires pre_mem(e, f, pc, a, s, i, n, succ, t, ev, j), i == (Instr::Push { src }),
        u == s1_ctl(s, n), u.mem == s.mem, u.gpr == s.gpr, u.rip == wrap(f.b + (pc + n) as u64),
        read_opnd(u, src, Width::W8, u.rip) matches Some((z, _)) && z == y,
        forall|k: int| 0 <= k < 16 && !wr_gpr(i, k) ==> #[trigger] t.gpr[k] == s.gpr[k],
        forall|p: int| in_slot(e, f, p) && !hits(e, i, (pc + n) as u64, a, p) ==>
            #[trigger] read64(t, addr(f, Region::Stack, p)) == read64(s, addr(f, Region::Stack, p)),
        (acc(e, a, rsp_m(-8i64), (pc + n) as u64, 8, true) matches Some((r, rg)) ==> (r is Stack && exact(rg) ==>
            in_slot(e, f, rg.lo as int) && read64(t, addr(f, Region::Stack, rg.lo as int)) == Some(y))),
    ensures eq_ok(e, f, i, (pc + n) as u64, a, succ[j].1, s, t),
{
    hide(post);
    hide(desc);
    hide(step);
    hide(read64);
    hide(read_mem);
    hide(val);
    let next = (pc + n) as u64;
    if eq_mem(e, i, next, a) is Some {
        match src {
            Opnd::Reg(q) => {
                lemma_gpr_of(q);
                lemma_small_mod(s.gpr[gpr_index(q) as int] as nat, 0x1_0000_0000_0000_0000nat);
                lemma_push_gen(e, f, pc, a, s, i, n, succ, t, ev, j, q);
            },
            Opnd::Mem(m0) => lemma_st_push_mem(e, f, pc, a, s, i, n, succ, t, ev, j, m0, u, y),
            _ => {},
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_st_call(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState,
    ev: Seq<Leak>, j: int, tg: Target)
    requires pre_mem(e, f, pc, a, s, i, n, succ, t, ev, j), i == (Instr::Call { t: tg }),
    ensures step_ok_mem(e, f, i, (pc + n) as u64, a, succ[j].1, s, t),
{
    hide(post);
    hide(desc);
    hide(crate::sem::step);
    let next = (pc + n) as u64;
    let u = s1_ctl(s, n);
    lemma_ctl_next(e, f, pc, s, i, n, t, ev);
    lemma_call_exec(ctx_of(e.img, e.seed, f.b), moved(i, f.b), u, t);
    assert(t.gpr =~= s.gpr.update(4, cwrap(rsp_of(u) as int - 8)));
    lemma_desc_len(e, f, a, s);
    lemma_st_push8(e, f, i, next, a, s, t, u.rip, cwrap(rsp_of(u) as int - 8));
}

#[verifier::spinoff_prover]
proof fn lemma_st_pop(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState,
    ev: Seq<Leak>, j: int, dd: Gpr)
    requires pre_mem(e, f, pc, a, s, i, n, succ, t, ev, j), i == (Instr::Pop { dst: Opnd::Reg(dd) }),
    ensures step_ok_mem(e, f, i, (pc + n) as u64, a, succ[j].1, s, t),
{
    hide(fin_cmp);
    let next = (pc + n) as u64;
    let u = s1_ctl(s, n);
    lemma_ctl_next(e, f, pc, s, i, n, t, ev);
    let (y, q1, _) = pop64(u)->Some_0;
    let gd = gpr_index(dd) as int;
    lemma_gpr_of(dd);
    assert(q1.gpr == s.gpr.update(4, cwrap(s.gpr[4] as int + 8)));
    assert(t.gpr == q1.gpr.update(gd, merge_gpr(q1.gpr[gd], Width::W8, y)));
    assert(t.mem == s.mem);
    if let Some((d, x)) = eq_mem(e, i, next, a) {
        let m = rsp_m(0i64);
        let rg = acc(e, a, m, next, 8, false)->Some_0.1;
        lemma_ld_slot(e, f, a, s, m, next, rg);
        lemma_small_mod(s.gpr[4] as nat, 0x1_0000_0000_0000_0000nat);
        assert(ea(s, m, wrap(f.b + next)) == rsp_of(u));
        let a1 = AbsSt { cmp: None, ..a };
        lemma_acc_cmp(e, a, m, next, 8, false);
        assert(at_rsp(0i64) == Opnd::Mem(m));
        let v0 = slot_at(a.stk, rg.lo as int)->Some_0;
        let a2 = with_rel(set_gpr(a1, Gpr::Rsp, add_val(Width::W8, gpr(a1, Gpr::Rsp), cst(Width::W8, 8))), rel_none());
        lemma_fin_mem(e, i, next, a, set_gpr(a2, dd, v0));
        assert(succ[j].1 == AbsSt { cmp: fin_cmp(e, a, i, next, set_gpr(a2, dd, v0).cmp), ..set_gpr(a2, dd, v0) });
        assert(val(e, f, succ[j].1, t, d) == rep(f, v0, y));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_st_ret(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState,
    ev: Seq<Leak>, j: int)
    requires pre_mem(e, f, pc, a, s, i, n, succ, t, ev, j), i == Instr::Ret,
    ensures step_ok_mem(e, f, i, (pc + n) as u64, a, succ[j].1, s, t),
{
    hide(post);
    hide(desc);
    lemma_desc_len(e, f, a, s);
    let u = s1_ctl(s, n);
    lemma_ctl_next(e, f, pc, s, i, n, t, ev);
    let (y, q1, _) = pop64(u)->Some_0;
    assert(q1.gpr == s.gpr.update(4, cwrap(s.gpr[4] as int + 8)));
    assert(t.gpr == q1.gpr.update(4, q1.gpr[4]));
    assert(t.mem == s.mem);
}

/// A `jmp`'s or `nop`'s state: registers and memory unchanged but `rip`.
proof fn lemma_jmp_exec(c: Ctx, i: Instr, u: MState, t: MState)
    requires i is Jmp || i is Nop, (ctl_exec(c, i, u) matches Some((t2, _)) && t2 == t),
    ensures t.mem == u.mem, t.gpr == u.gpr || t.gpr == u.gpr.update(4, u.gpr[4]),
{
    hide(target_of);
}

#[verifier::spinoff_prover]
proof fn lemma_st_jmp(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState,
    ev: Seq<Leak>, j: int)
    requires pre_mem(e, f, pc, a, s, i, n, succ, t, ev, j), i is Jmp || i is Nop,
    ensures step_ok_mem(e, f, i, (pc + n) as u64, a, succ[j].1, s, t),
{
    hide(post);
    hide(desc);
    hide(step);
    lemma_desc_len(e, f, a, s);
    lemma_ctl_next(e, f, pc, s, i, n, t, ev);
    lemma_jmp_exec(ctx_of(e.img, e.seed, f.b), moved(i, f.b), s1_ctl(s, n), t);
    assert(t.gpr =~= s.gpr);
}

/// A `mov`'s state: its source read, then its destination written.
proof fn lemma_mov_exec(i: Instr, u: MState, t: MState, w: Width, dst: Opnd, src: Opnd)
    requires i == (Instr::Mov { w, dst, src }), (exec_alu_mov(i, u) matches Some((t2, _)) && t2 == t),
    ensures (read_opnd(u, src, w, u.rip) matches Some((y, _)) && write_opnd(u, dst, w, y, u.rip) matches Some((t3, _)) && t3 == t),
{
    hide(alu_exec);
}

/// The fetched state of an `AluMov` step that goes on, and its successor `t`.
#[verifier::spinoff_prover]
proof fn lemma_mov_next(e: Env, f: Frame, pc: u64, s: MState, i: Instr, n: nat, t: MState, ev: Seq<Leak>, w: Width, dst: Opnd, src: Opnd)
    requires at_pc(e, f, pc, s), insn_at(e.img, pc) == Some((i, n)), i == (Instr::Mov { w, dst, src }),
        step(ctx_of(e.img, e.seed, f.b), s) == StepOut::Next(t, ev),
    ensures
        s1_alu_mov(s, n).rip == wrap(f.b + (pc + n) as u64), s1_alu_mov(s, n).gpr == s.gpr, s1_alu_mov(s, n).mem == s.mem,
        (read_opnd(s1_alu_mov(s, n), src, w, s1_alu_mov(s, n).rip) matches Some((y, _))
            && write_opnd(s1_alu_mov(s, n), dst, w, y, s1_alu_mov(s, n).rip) matches Some((t3, _)) && t3 == t),
{
    hide(exec_alu_mov);
    lemma_step_alu_mov_glue(e, f, pc, n, i, s);
    reveal(exec_alu_mov);
    lemma_mov_exec(i, s1_alu_mov(s, n), t, w, dst, src);
}

/// `mov %q, m`'s equality `S(o) = G(q)`.
#[verifier::spinoff_prover]
proof fn lemma_mov_st_gen(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState,
    ev: Seq<Leak>, j: int, m: Mem, q: Gpr)
    requires pre_mem(e, f, pc, a, s, i, n, succ, t, ev, j), i == (Instr::Mov { w: Width::W8, dst: Opnd::Mem(m), src: Opnd::Reg(q) }),
        eq_mem(e, i, (pc + n) as u64, a) is Some, t.gpr == s.gpr,
        ({
            let rg = acc(e, a, m, (pc + n) as u64, 8, true)->Some_0.1;
            in_slot(e, f, rg.lo as int) && read64(t, addr(f, Region::Stack, rg.lo as int)) == Some(s.gpr[gpr_index(q) as int])
        }),
    ensures eq_ok(e, f, i, (pc + n) as u64, a, succ[j].1, s, t),
{
    hide(desc);
    hide(step);
    let next = (pc + n) as u64;
    let gq = gpr_index(q) as int;
    lemma_gpr_of(q);
    let rg = acc(e, a, m, next, 8, true)->Some_0.1;
    let a1 = AbsSt { cmp: None, ..a };
    lemma_acc_cmp(e, a, m, next, 8, true);
    let v = a.gpr[gq];
    let sec = |k: int| bit8(v.sec, k);
    lemma_store_keeps(a1, Region::Stack, rg, 8, sec, v, true);
    lemma_store_top(a1, rg, 8, sec, v);
    let a3 = store(a1, Region::Stack, rg, 8, sec, v, true);
    lemma_fin_mem(e, i, next, a, a3);
    assert(succ[j].1 == AbsSt { cmp: fin_cmp(e, a, i, next, a3.cmp), ..a3 });
    let d = eq_mem(e, i, next, a)->Some_0.0;
    assert(val(e, f, succ[j].1, t, d) == rep(f, v, s.gpr[gq]));
}

/// A `mov` to memory's state: the registers kept, the source's value `y` stored at the operand's address.
#[verifier::spinoff_prover]
proof fn lemma_mov_st_state(e: Env, f: Frame, pc: u64, s: MState, i: Instr, n: nat, t: MState, ev: Seq<Leak>, w: Width, m: Mem,
    src: Opnd) -> (y: u64)
    requires at_pc(e, f, pc, s), insn_at(e.img, pc) == Some((i, n)), i == (Instr::Mov { w, dst: Opnd::Mem(m), src }),
        step(ctx_of(e.img, e.seed, f.b), s) == StepOut::Next(t, ev),
    ensures
        t.gpr == s.gpr, 0 < width_bytes(w) <= 8,
        t.mem == put_bytes(s.mem, ea(s, m, wrap(f.b + (pc + n) as u64)), width_bytes(w), y as nat),
        (src matches Opnd::Reg(q) ==> (w == Width::W8 ==> y == s.gpr[gpr_index(q) as int])),
{
    hide(step);
    hide(ctx_of);
    assert(step(ctx_of(e.img, e.seed, f.b), s) == StepOut::Next(t, ev));
    lemma_mov_next(e, f, pc, s, i, n, t, ev, w, Opnd::Mem(m), src);
    let u = s1_alu_mov(s, n);
    assert(ea(u, m, u.rip) == ea(s, m, wrap(f.b + (pc + n) as u64)));
    lemma_mov_st_write(u, t, w, m, src)
}

/// A `mov` to memory, from the state after the fetch (split from `lemma_mov_st_state` for its rlimit).
proof fn lemma_mov_st_write(u: MState, t: MState, w: Width, m: Mem, src: Opnd) -> (y: u64)
    requires
        read_opnd(u, src, w, u.rip) matches Some((y, _))
            && write_opnd(u, Opnd::Mem(m), w, y, u.rip) matches Some((t3, _)) && t3 == t,
    ensures
        y == read_opnd(u, src, w, u.rip)->Some_0.0, t.gpr == u.gpr, 0 < width_bytes(w) <= 8,
        t.mem == put_bytes(u.mem, ea(u, m, u.rip), width_bytes(w), y as nat),
        (src matches Opnd::Reg(q) ==> (w == Width::W8 ==> y == u.gpr[gpr_index(q) as int])),
{
    let y = read_opnd(u, src, w, u.rip)->Some_0.0;
    if let Opnd::Reg(q) = src {
        lemma_small_mod(u.gpr[gpr_index(q) as int] as nat, 0x1_0000_0000_0000_0000nat);
    }
    y
}

#[verifier::spinoff_prover]
proof fn lemma_st_mov_st(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState,
    ev: Seq<Leak>, j: int, w: Width, m: Mem, src: Opnd)
    requires pre_mem(e, f, pc, a, s, i, n, succ, t, ev, j), i == (Instr::Mov { w, dst: Opnd::Mem(m), src }),
    ensures step_ok_mem(e, f, i, (pc + n) as u64, a, succ[j].1, s, t),
{
    hide(post);
    hide(desc);
    hide(step);
    let next = (pc + n) as u64;
    let y = lemma_mov_st_state(e, f, pc, s, i, n, t, ev, w, m, src);
    let nb = width_bytes(w);
    if acc(e, a, m, next, nb, true) is Some {
        lemma_st_slots(e, f, a, s, t, m, next, nb, y);
    }
    if eq_mem(e, i, next, a) is Some {
        let q = src->Reg_0;
        lemma_mov_st_gen(e, f, pc, a, s, i, n, succ, t, ev, j, m, q);
    }
}

/// `mov m, %d`'s equality `G(d) = S(o)`.
#[verifier::spinoff_prover]
proof fn lemma_mov_ld_gen(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState,
    ev: Seq<Leak>, j: int, m: Mem, dd: Gpr, y: u64)
    requires pre_mem(e, f, pc, a, s, i, n, succ, t, ev, j), i == (Instr::Mov { w: Width::W8, dst: Opnd::Reg(dd), src: Opnd::Mem(m) }),
        eq_mem(e, i, (pc + n) as u64, a) is Some, t.mem == s.mem, t.gpr[gpr_index(dd) as int] == y,
        ({
            let rg = acc(e, a, m, (pc + n) as u64, 8, false)->Some_0.1;
            in_slot(e, f, rg.lo as int) && read64(s, addr(f, Region::Stack, rg.lo as int)) == Some(y)
        }),
    ensures eq_ok(e, f, i, (pc + n) as u64, a, succ[j].1, s, t),
{
    hide(desc);
    hide(step);
    let next = (pc + n) as u64;
    lemma_gpr_of(dd);
    let rg = acc(e, a, m, next, 8, false)->Some_0.1;
    let a1 = AbsSt { cmp: None, ..a };
    lemma_acc_cmp(e, a, m, next, 8, false);
    let v0 = slot_at(a.stk, rg.lo as int)->Some_0;
    lemma_fin_mem(e, i, next, a, set_gpr(a1, dd, v0));
    assert(succ[j].1 == AbsSt { cmp: fin_cmp(e, a, i, next, set_gpr(a1, dd, v0).cmp), ..set_gpr(a1, dd, v0) });
    assert(read64(t, addr(f, Region::Stack, rg.lo as int)) == Some(y));
    let d = eq_mem(e, i, next, a)->Some_0.0;
    assert(val(e, f, succ[j].1, t, d) == rep(f, v0, y));
}

/// A `mov` from memory's state: memory kept, the loaded value `y` merged into the destination register.
#[verifier::spinoff_prover]
proof fn lemma_mov_ld_state(e: Env, f: Frame, pc: u64, s: MState, i: Instr, n: nat, t: MState, ev: Seq<Leak>, w: Width, dst: Opnd,
    m: Mem) -> (y: u64)
    requires at_pc(e, f, pc, s), insn_at(e.img, pc) == Some((i, n)), i == (Instr::Mov { w, dst, src: Opnd::Mem(m) }), !(dst is Mem),
        step(ctx_of(e.img, e.seed, f.b), s) == StepOut::Next(t, ev),
    ensures
        t.mem == s.mem, dst is Reg || dst is RegH,
        (read_mem(s, ea(s, m, wrap(f.b + (pc + n) as u64)), width_bytes(w)) matches Some(v) && y == v as u64),
        (dst matches Opnd::Reg(dd) ==> t.gpr == s.gpr.update(gpr_index(dd) as int, merge_gpr(s.gpr[gpr_index(dd) as int], w, y))),
        (dst matches Opnd::RegH(dd) ==> t.gpr == s.gpr.update(gpr_index(dd) as int,
            crate::sem_core::merge_gprh(s.gpr[gpr_index(dd) as int], y))),
{
    hide(step);
    hide(read_mem);
    let next = (pc + n) as u64;
    lemma_mov_next(e, f, pc, s, i, n, t, ev, w, dst, Opnd::Mem(m));
    let u = s1_alu_mov(s, n);
    lemma_read_mem_mem(s, u);
    assert(ea(u, m, u.rip) == ea(s, m, wrap(f.b + next)));
    let y = read_opnd(u, Opnd::Mem(m), w, u.rip)->Some_0.0;
    match dst {
        Opnd::Reg(dd) => assert(t.gpr == s.gpr.update(gpr_index(dd) as int, merge_gpr(s.gpr[gpr_index(dd) as int], w, y))),
        Opnd::RegH(dd) => assert(t.gpr == s.gpr.update(gpr_index(dd) as int,
            crate::sem_core::merge_gprh(s.gpr[gpr_index(dd) as int], y))),
        _ => {},
    }
    y
}

/// `read_mem` reads only memory.
proof fn lemma_read_mem_mem(s: MState, t: MState)
    requires s.mem == t.mem,
    ensures forall|x: u64, k: nat| #[trigger] read_mem(t, x, k) == read_mem(s, x, k),
{
}

/// `read64` reads only memory.
proof fn lemma_read64_mem(s: MState, t: MState)
    requires s.mem == t.mem,
    ensures forall|x: u64| #[trigger] read64(t, x) == read64(s, x),
{
}

#[verifier::spinoff_prover]
proof fn lemma_st_mov_ld(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState,
    ev: Seq<Leak>, j: int, w: Width, dst: Opnd, m: Mem)
    requires pre_mem(e, f, pc, a, s, i, n, succ, t, ev, j), i == (Instr::Mov { w, dst, src: Opnd::Mem(m) }), !(dst is Mem),
    ensures step_ok_mem(e, f, i, (pc + n) as u64, a, succ[j].1, s, t),
{
    hide(post);
    hide(desc);
    hide(step);
    hide(read64);
    hide(read_mem);
    let next = (pc + n) as u64;
    let y = lemma_mov_ld_state(e, f, pc, s, i, n, t, ev, w, dst, m);
    lemma_read64_mem(s, t);
    match dst {
        Opnd::Reg(dd) => {
            lemma_gpr_of(dd);
            if eq_mem(e, i, next, a) is Some {
                lemma_mov_ld_eq(e, f, pc, a, s, i, n, succ, t, ev, j, w, dd, m, y);
            }
        },
        Opnd::RegH(dd) => lemma_gpr_of(dd),
        _ => {},
    }
}

/// `mov m, %d`'s equality from the loaded value.
#[verifier::spinoff_prover]
proof fn lemma_mov_ld_eq(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState,
    ev: Seq<Leak>, j: int, w: Width, dd: Gpr, m: Mem, y: u64)
    requires pre_mem(e, f, pc, a, s, i, n, succ, t, ev, j), i == (Instr::Mov { w, dst: Opnd::Reg(dd), src: Opnd::Mem(m) }),
        eq_mem(e, i, (pc + n) as u64, a) is Some, t.mem == s.mem,
        t.gpr == s.gpr.update(gpr_index(dd) as int, merge_gpr(s.gpr[gpr_index(dd) as int], w, y)),
        (read_mem(s, ea(s, m, wrap(f.b + (pc + n) as u64)), width_bytes(w)) matches Some(v) && y == v as u64),
    ensures eq_ok(e, f, i, (pc + n) as u64, a, succ[j].1, s, t),
{
    hide(post);
    hide(desc);
    hide(step);
    hide(read_mem);
    hide(read64);
    hide(merge_gpr);
    let next = (pc + n) as u64;
    lemma_gpr_of(dd);
    assert(w == Width::W8);
    assert(merge_gpr(s.gpr[gpr_index(dd) as int], w, y) == y) by { reveal(merge_gpr); }
    let rg = acc(e, a, m, next, 8, false)->Some_0.1;
    assert(acc(e, a, m, next, 8, false) == Some((Region::Stack, rg)) && exact(rg));
    lemma_ld_slot(e, f, a, s, m, next, rg);
    lemma_desc_len(e, f, a, s);
    assert(t.gpr[gpr_index(dd) as int] == y);
    lemma_mov_ld_gen(e, f, pc, a, s, i, n, succ, t, ev, j, m, dd, y);
}

/// `step_ok_mem` for each of `mem_cls`'s instructions.
#[verifier::spinoff_prover]
pub proof fn lemma_step_mem(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState,
    ev: Seq<Leak>, j: int)
    requires pre_mem(e, f, pc, a, s, i, n, succ, t, ev, j), mem_cls(i),
    ensures step_ok_mem(e, f, i, (pc + n) as u64, a, succ[j].1, s, t),
{
    match i {
        Instr::Mov { w, dst, src } => match dst {
            Opnd::Mem(m) => lemma_st_mov_st(e, f, pc, a, s, i, n, succ, t, ev, j, w, m, src),
            _ => lemma_st_mov_ld(e, f, pc, a, s, i, n, succ, t, ev, j, w, dst, src->Mem_0),
        },
        Instr::Push { src } => lemma_st_push(e, f, pc, a, s, i, n, succ, t, ev, j, src),
        Instr::Pop { dst } => lemma_st_pop(e, f, pc, a, s, i, n, succ, t, ev, j, dst->Reg_0),
        Instr::Call { t: tg } => lemma_st_call(e, f, pc, a, s, i, n, succ, t, ev, j, tg),
        Instr::Ret => lemma_st_ret(e, f, pc, a, s, i, n, succ, t, ev, j),
        _ => lemma_st_jmp(e, f, pc, a, s, i, n, succ, t, ev, j),
    }
}

// ---- the obligation ----

/// `sound::rel_one`'s conclusion for `mem_cls`'s instructions: the successor's facts (`rel_mem::rel_post_mem`) hold.
#[verifier::spinoff_prover]
pub proof fn lemma_rel_mem(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, t: MState,
    ev: Seq<Leak>, j: int)
    requires pre_mem(e, f, pc, a, s, i, n, succ, t, ev, j), mem_cls(i), rel_ok(e, f, a, s),
    ensures rel_ok(e, f, succ_at(e, i, pc, n, a, succ, j), t),
{
    let next = (pc + n) as u64;
    let b = succ[j].1;
    let b2 = succ_at(e, i, pc, n, a, succ, j);
    lemma_step_mem(e, f, pc, a, s, i, n, succ, t, ev, j);
    if b.gpr.len() != 16 {
        lemma_seed_rel(e, f, b2, t);
    } else {
        let kl = kill_mem(e, i, next, a);
        assert forall|v: Var| !kl(v) implies #[trigger] same_at(e, f, s, t, v) by {
            match v {
                Var::G(r) => {
                    lemma_gpr_of(r);
                    assert(t.gpr[gpr_index(r) as int] == s.gpr[gpr_index(r) as int]);
                },
                Var::S(p) => {
                    if in_slot(e, f, p as int) {
                        assert(read64(t, addr(f, Region::Stack, p as int)) == read64(s, addr(f, Region::Stack, p as int)));
                    }
                },
                Var::L(_) => {},
            }
        }
        lemma_rel_kill(e, f, a, b, b2, s, t, kl);
        let k = kept(a, b, kl);
        let nb = nu(e, f, b2, t);
        reveal(rel_ok);
        match eq_mem(e, i, next, a) {
            Some((d, x)) => {
                assert(nu(e, f, b2, t)(d) == val(e, f, b, t, d));
                assert(nu(e, f, b2, t)(x) == val(e, f, b, t, x));
                assert(nu(e, f, a, s)(x) == val(e, f, a, s, x));
                lemma_rel_gen_mem(e, f, a, b2, s, t, d, x);
                let g = eq_facts(d, x);
                let cc = cong_copy(a.rel.cong, d, x);
                assert(b2.rel.facts == k.facts + g && b2.rel.cong == k.cong + cc);
                assert forall|q: int| 0 <= q < b2.rel.facts.len() implies holds(nb, #[trigger] b2.rel.facts[q]) by {
                    if q < k.facts.len() { assert(b2.rel.facts[q] == k.facts[q]); } else { assert(b2.rel.facts[q] == g[q - k.facts.len()]); }
                }
                assert forall|q: int| 0 <= q < b2.rel.cong.len() implies cong_holds(nb, #[trigger] b2.rel.cong[q]) by {
                    if q < k.cong.len() { assert(b2.rel.cong[q] == k.cong[q]); } else { assert(b2.rel.cong[q] == cc[q - k.cong.len()]); }
                }
            },
            None => {
                assert(b2.rel == k);
            },
        }
    }
}

} // verus!
