//! The statement for functions that allocate nothing and make no system call (docs/x86/design.md §7): each refines its MIR
//! body, its leakage, where a `LeakFn` is given, a function of the MIR trace and of public addresses. `theorem_carry_ct`
//! takes `ctmir`'s constant-time theorem to the machine code. `whole` states the program's exchanges with the kernel.
#[cfg(verus_keep_ghost)]
use crate::abi::{ctx_of, entry_rel, exit_rel};
use crate::abi::{Layout, World};
use crate::state::{Leak, MState};
#[cfg(verus_keep_ghost)]
use crate::step::{env_ok, run};
use crate::step::{End, Env, RunOut};
#[cfg(verus_keep_ghost)]
use ctcore::ct::{diverge, dv_at};
use ctcore::sem::{Event, Frame, Val};
#[cfg(verus_keep_ghost)]
use ctmir::pipeline::{ct_mir, pub_agree};
use ctmir::sem::Out;
#[cfg(verus_keep_ghost)]
use ctmir::sem::{in_subset, mir_entry, mir_run, mir_run_fn};
#[cfg(verus_keep_ghost)]
use ctmir::sim_entry::wt_args;
use vstd::prelude::*;

verus! {

/// The machine trace as a function of the environment's answers, the layout and the MIR trace. A function that branches
/// or addresses memory on a value the MIR trace does not hold has no such `LeakFn`.
pub type LeakFn = spec_fn(Env, Layout, Seq<Event>) -> Seq<Leak>;

pub open spec fn prefix<T>(p: Seq<T>, t: Seq<T>) -> bool { p.len() <= t.len() && t.take(p.len() as int) == p }

/// A longer MIR trace only adds to the machine trace: nothing leaks before the MIR event it depends on.
pub open spec fn leak_mono(g: LeakFn) -> bool {
    forall|e: Env, lay: Layout, t: Seq<Event>, j: int| 0 <= j <= t.len() ==> prefix(#[trigger] g(e, lay, t.take(j)), g(e, lay, t))
}

/// A function of the executable: `insts[inst]`'s code is at symbol value `sym` and uses at most `stk` stack bytes below
/// its return address, its callees' included. The check of `main`'s row compares its `stk` with the stack P-OS 2 gives.
/// `eff` marks a function that may allocate or make system calls; no row with it is accepted yet.
#[derive(Clone, Copy)]
pub struct Row { pub inst: usize, pub sym: u64, pub stk: u64, pub eff: bool }

/// The hypotheses of a call of row `r`.
pub open spec fn entry(w: World, r: Row, e: Env, lay: Layout, a: Seq<Val>, sl: Seq<Val>, s: MState) -> bool {
    &&& env_ok(e)
    &&& r.stk <= lay.stk
    &&& wt_args(w.m, r.inst as nat, a, sl)
    &&& entry_rel(w, r.inst as nat, r.sym, lay, a, sl, s)
}

pub open spec fn mir_out(w: World, r: Row, a: Seq<Val>, sl: Seq<Val>, fuel: nat) -> Out {
    mir_run(w.m, w.cp, r.inst as nat, mir_entry(w.m, r.inst as nat, a, sl), fuel)
}

pub open spec fn run_at(w: World, e: Env, lay: Layout, s: MState, n: nat) -> RunOut {
    run(ctx_of(w.img, lay), e, s, lay.ret, lay.rsp, 0, n)
}

/// The run of `insts[i]` that MIR completes in `fr` with trace `t` returns in the executable with `fr`'s result, makes
/// no system call and leaks `f` of `t` if there is an `f`.
pub open spec fn returns_as(w: World, i: nat, f: Option<LeakFn>, e: Env, lay: Layout, s: MState, fr: Frame, t: Seq<Event>, n: nat) -> bool {
    let o = run_at(w, e, lay, s, n);
    &&& f matches Some(g) ==> o.trace == g(e, lay, t)
    &&& o.calls.len() == 0
    &&& o.end matches End::Returned(s2) && exit_rel(w, i, lay, fr, s, s2)
}

/// **Refinement** of the MIR body `insts[r.inst]` by the code at `r.sym`, over every environment, layout, well-typed
/// arguments and entry state. The body is in `ctmir::sem`'s subset, so no run is `Unsup`. On `Panic` (a panic or
/// undefined behaviour) there is no claim: the source proofs exclude it. `Fuel` asks for more fuel; a run that no fuel
/// completes has no claim here.
pub open spec fn fn_refines(w: World, r: Row, f: Option<LeakFn>) -> bool {
    &&& in_subset(w.m, w.cp, r.inst as nat)
    &&& f matches Some(g) ==> leak_mono(g)
    &&& forall|e: Env, lay: Layout, a: Seq<Val>, sl: Seq<Val>, s: MState, fuel: nat|
        #![trigger entry(w, r, e, lay, a, sl, s), mir_out(w, r, a, sl, fuel)]
        entry(w, r, e, lay, a, sl, s) ==> match mir_out(w, r, a, sl, fuel) {
            Out::Done(fr, t, _) => exists|n: nat| #[trigger] returns_as(w, r.inst as nat, f, e, lay, s, fr, t, n),
            Out::Unsup => false,
            Out::Panic | Out::Fuel => true,
        }
}

/// Some call meets the hypotheses of `fn_refines` and MIR completes it, so that the claim is not vacuous.
pub open spec fn entry_sat(w: World, r: Row) -> bool {
    exists|e: Env, lay: Layout, a: Seq<Val>, sl: Seq<Val>, s: MState, fuel: nat|
        #[trigger] entry(w, r, e, lay, a, sl, s) && #[trigger] mir_out(w, r, a, sl, fuel) is Done
}

/// The machine runs matching the MIR traces `t1` and `t2` return, and each leaks `g` of its MIR trace: so equal ones if
/// those are equal. If those first differ at event `i`, two different declassified values, both machine traces begin with
/// `g` of the common part.
pub open spec fn same_leak(w: World, g: LeakFn, e: Env, lay: Layout, s1: MState, s2: MState, t1: Seq<Event>, t2: Seq<Event>) -> bool {
    exists|n1: nat, n2: nat| {
        let (o1, o2) = (#[trigger] run_at(w, e, lay, s1, n1), #[trigger] run_at(w, e, lay, s2, n2));
        &&& o1.end is Returned && o2.end is Returned
        &&& o1.trace == g(e, lay, t1) && o2.trace == g(e, lay, t2)
        &&& t1 == t2 || exists|i: int| #[trigger] dv_at(t1, t2, i) && prefix(g(e, lay, t1.take(i)), o1.trace)
            && prefix(g(e, lay, t1.take(i)), o2.trace)
    }
}

/// **CT over the machine code** of row `r`: two calls at one layout, under one environment, whose arguments agree on
/// `lab`'s public parameters, leak nothing the MIR traces do not hold.
pub open spec fn ct_x86(w: World, r: Row, g: LeakFn, lab: Seq<bool>) -> bool {
    forall|e: Env, lay: Layout, a1: Seq<Val>, sl1: Seq<Val>, s1: MState, a2: Seq<Val>, sl2: Seq<Val>, s2: MState, fuel: nat|
        #![trigger entry(w, r, e, lay, a1, sl1, s1), entry(w, r, e, lay, a2, sl2, s2), mir_out(w, r, a1, sl1, fuel),
            mir_out(w, r, a2, sl2, fuel)]
        entry(w, r, e, lay, a1, sl1, s1) && entry(w, r, e, lay, a2, sl2, s2)
            && pub_agree(w.m, r.inst as nat, lab, a1, a2, sl1, sl2)
            && mir_out(w, r, a1, sl1, fuel) is Done && mir_out(w, r, a2, sl2, fuel) is Done ==>
            same_leak(w, g, e, lay, s1, s2, mir_out(w, r, a1, sl1, fuel)->Done_1, mir_out(w, r, a2, sl2, fuel)->Done_1)
}

/// MIR-level constant time and refinement give machine-code constant time.
pub proof fn theorem_carry_ct(w: World, r: Row, g: LeakFn, lab: Seq<bool>)
    requires
        fn_refines(w, r, Some(g)),
        ct_mir(w.m, w.cp, r.inst as nat, lab),
    ensures ct_x86(w, r, g, lab),
{
    let i = r.inst as nat;
    assert forall|e: Env, lay: Layout, a1: Seq<Val>, sl1: Seq<Val>, s1: MState, a2: Seq<Val>, sl2: Seq<Val>, s2: MState, fuel: nat|
        #![trigger entry(w, r, e, lay, a1, sl1, s1), entry(w, r, e, lay, a2, sl2, s2), mir_out(w, r, a1, sl1, fuel),
            mir_out(w, r, a2, sl2, fuel)]
        entry(w, r, e, lay, a1, sl1, s1) && entry(w, r, e, lay, a2, sl2, s2) && pub_agree(w.m, i, lab, a1, a2, sl1, sl2)
            && mir_out(w, r, a1, sl1, fuel) is Done && mir_out(w, r, a2, sl2, fuel) is Done implies
            same_leak(w, g, e, lay, s1, s2, mir_out(w, r, a1, sl1, fuel)->Done_1, mir_out(w, r, a2, sl2, fuel)->Done_1) by {
        let (o1, o2) = (mir_out(w, r, a1, sl1, fuel), mir_out(w, r, a2, sl2, fuel));
        let (t1, t2) = (o1->Done_1, o2->Done_1);
        assert(mir_run_fn(w.m, w.cp, i, mir_entry(w.m, i, a1, sl1), fuel) == Some((o1->Done_0, t1, o1->Done_2)));
        assert(mir_run_fn(w.m, w.cp, i, mir_entry(w.m, i, a2, sl2), fuel) == Some((o2->Done_0, t2, o2->Done_2)));
        let n1 = choose|n: nat| #[trigger] returns_as(w, i, Some(g), e, lay, s1, o1->Done_0, t1, n);
        let n2 = choose|n: nat| #[trigger] returns_as(w, i, Some(g), e, lay, s2, o2->Done_0, t2, n);
        let (x1, x2) = (run_at(w, e, lay, s1, n1), run_at(w, e, lay, s2, n2));
        assert(x1.trace == g(e, lay, t1) && x2.trace == g(e, lay, t2));
        if t1 != t2 {
            let j = choose|j: int| #[trigger] dv_at(t1, t2, j);
            assert(prefix(g(e, lay, t1.take(j)), x1.trace));
            assert(prefix(g(e, lay, t2.take(j)), x2.trace));
        }
    }
}

} // verus!
