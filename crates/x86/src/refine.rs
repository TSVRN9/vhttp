//! The statement (docs/x86/design.md §7): each function of the executable refines its MIR body, its leakage, where
//! a `LeakFn` is given, a function of the MIR trace and of public addresses. `theorem_carry_ct` takes `ctmir`'s
//! constant-time theorem to the machine code.
#[cfg(verus_keep_ghost)]
use crate::abi::{ctx_of, entry_rel, exit_rel};
use crate::abi::{Layout, World};
use crate::state::{Leak, MState};
#[cfg(verus_keep_ghost)]
use crate::step::{env_ok, run};
use crate::step::{End, Env, RunOut};
#[cfg(verus_keep_ghost)]
use ctcore::ct::diverge;
use ctcore::sem::{Event, Frame, Val};
#[cfg(verus_keep_ghost)]
use ctmir::pipeline::{ct_mir, pub_agree};
#[cfg(verus_keep_ghost)]
use ctmir::sem::{mir_entry, mir_run_fn};
#[cfg(verus_keep_ghost)]
use ctmir::sim_entry::wt_args;
use vstd::prelude::*;

verus! {

/// The machine trace as a function of the environment's answers, the layout and the MIR trace. A function that branches
/// or addresses memory on a value the MIR trace does not hold has no such `LeakFn`.
pub type LeakFn = spec_fn(Env, Layout, Seq<Event>) -> Seq<Leak>;

/// A function of the executable: `insts[inst]`'s code is at symbol value `sym` and uses at most `stk` stack bytes below
/// its return address, its callees' included. The check of `main`'s row compares its `stk` with the stack P-OS 2 gives.
#[derive(Clone, Copy)]
pub struct Row { pub inst: usize, pub sym: u64, pub stk: u64 }

/// The hypotheses of a call of row `r`.
pub open spec fn entry(w: World, r: Row, e: Env, lay: Layout, a: Seq<Val>, sl: Seq<Val>, s: MState) -> bool {
    &&& env_ok(ctx_of(w.img, lay), e)
    &&& r.stk <= lay.stk
    &&& wt_args(w.m, r.inst as nat, a, sl)
    &&& entry_rel(w, r.inst as nat, r.sym, lay, a, sl, s)
}

pub open spec fn mir_run(w: World, r: Row, a: Seq<Val>, sl: Seq<Val>, fuel: nat) -> Option<(Frame, Seq<Event>, nat)> {
    mir_run_fn(w.m, w.cp, r.inst as nat, mir_entry(w.m, r.inst as nat, a, sl), fuel)
}

pub open spec fn run_at(w: World, e: Env, lay: Layout, s: MState, n: nat) -> RunOut {
    run(ctx_of(w.img, lay), e, s, lay.ret, lay.rsp, 0, n)
}

/// The run of `insts[i]` that MIR completes as `r` returns in the executable with `r`'s result, leaking `f` if there is
/// one. `None` claims behaviour only: an allocating function's addresses come from the allocator, which no `LeakFn` sees.
pub open spec fn returns_as(w: World, i: nat, f: Option<LeakFn>, e: Env, lay: Layout, s: MState, r: (Frame, Seq<Event>, nat), n: nat) -> bool {
    let o = run_at(w, e, lay, s, n);
    (f matches Some(g) ==> o.trace == g(e, lay, r.1)) && (o.end matches End::Returned(s2) && exit_rel(w, i, lay, r.0, s, s2))
}

/// **Refinement** of the MIR body `insts[r.inst]` by the code at `r.sym`, over every environment, layout, well-typed
/// arguments and entry state. It speaks of the runs MIR completes; that MIR does not panic or leave its subset is the
/// source proofs' claim.
pub open spec fn fn_refines(w: World, r: Row, f: Option<LeakFn>) -> bool {
    forall|e: Env, lay: Layout, a: Seq<Val>, sl: Seq<Val>, s: MState, fuel: nat|
        #![trigger entry(w, r, e, lay, a, sl, s), mir_run(w, r, a, sl, fuel)]
        entry(w, r, e, lay, a, sl, s) ==> (mir_run(w, r, a, sl, fuel) matches Some(o) ==>
            exists|n: nat| #[trigger] returns_as(w, r.inst as nat, f, e, lay, s, o, n))
}

/// Some call meets the hypotheses of `fn_refines`, so that it is not vacuous.
pub open spec fn entry_sat(w: World, r: Row) -> bool {
    exists|e: Env, lay: Layout, a: Seq<Val>, sl: Seq<Val>, s: MState| #[trigger] entry(w, r, e, lay, a, sl, s)
}

/// Both machine runs return and leak the same trace, or the MIR traces first differ at two declassified values.
pub open spec fn same_leak(w: World, e: Env, lay: Layout, s1: MState, s2: MState, t1: Seq<Event>, t2: Seq<Event>) -> bool {
    exists|n1: nat, n2: nat| {
        let (o1, o2) = (#[trigger] run_at(w, e, lay, s1, n1), #[trigger] run_at(w, e, lay, s2, n2));
        o1.end is Returned && o2.end is Returned && (o1.trace == o2.trace || diverge(t1, t2))
    }
}

/// **CT over the machine code** of row `r`: two calls at one layout, under one environment, whose arguments agree on
/// `lab`'s public parameters.
pub open spec fn ct_x86(w: World, r: Row, lab: Seq<bool>) -> bool {
    forall|e: Env, lay: Layout, a1: Seq<Val>, sl1: Seq<Val>, s1: MState, a2: Seq<Val>, sl2: Seq<Val>, s2: MState, fuel: nat|
        #![trigger entry(w, r, e, lay, a1, sl1, s1), entry(w, r, e, lay, a2, sl2, s2), mir_run(w, r, a1, sl1, fuel),
            mir_run(w, r, a2, sl2, fuel)]
        entry(w, r, e, lay, a1, sl1, s1) && entry(w, r, e, lay, a2, sl2, s2)
            && pub_agree(w.m, r.inst as nat, lab, a1, a2, sl1, sl2)
            && mir_run(w, r, a1, sl1, fuel) is Some && mir_run(w, r, a2, sl2, fuel) is Some ==>
            same_leak(w, e, lay, s1, s2, mir_run(w, r, a1, sl1, fuel)->Some_0.1, mir_run(w, r, a2, sl2, fuel)->Some_0.1)
}

/// MIR-level constant time and refinement give machine-code constant time.
pub proof fn theorem_carry_ct(w: World, r: Row, f: Option<LeakFn>, lab: Seq<bool>)
    requires
        f is Some,
        fn_refines(w, r, f),
        ct_mir(w.m, w.cp, r.inst as nat, lab),
    ensures ct_x86(w, r, lab),
{
    let i = r.inst as nat;
    assert forall|e: Env, lay: Layout, a1: Seq<Val>, sl1: Seq<Val>, s1: MState, a2: Seq<Val>, sl2: Seq<Val>, s2: MState, fuel: nat|
        #![trigger entry(w, r, e, lay, a1, sl1, s1), entry(w, r, e, lay, a2, sl2, s2), mir_run(w, r, a1, sl1, fuel),
            mir_run(w, r, a2, sl2, fuel)]
        entry(w, r, e, lay, a1, sl1, s1) && entry(w, r, e, lay, a2, sl2, s2) && pub_agree(w.m, i, lab, a1, a2, sl1, sl2)
            && mir_run(w, r, a1, sl1, fuel) is Some && mir_run(w, r, a2, sl2, fuel) is Some implies
            same_leak(w, e, lay, s1, s2, mir_run(w, r, a1, sl1, fuel)->Some_0.1, mir_run(w, r, a2, sl2, fuel)->Some_0.1) by {
        let o1 = mir_run(w, r, a1, sl1, fuel)->Some_0;
        let o2 = mir_run(w, r, a2, sl2, fuel)->Some_0;
        let n1 = choose|n: nat| #[trigger] returns_as(w, i, f, e, lay, s1, o1, n);
        let n2 = choose|n: nat| #[trigger] returns_as(w, i, f, e, lay, s2, o2, n);
        assert(run_at(w, e, lay, s1, n1).end is Returned && run_at(w, e, lay, s2, n2).end is Returned);
    }
}

} // verus!
