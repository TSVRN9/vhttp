//! **A Verus contract of the machine code** (docs/x86/source.md §2). A row of the table refines its MIR body (`refine::fn_refines`),
//! and the MIR body meets the function's contract (`ctmir::contract::meets`, the premise), so the code meets the contract.
use crate::abi::{exit_rel, Layout, World};
use crate::contract_row::lemma_row;
use crate::refine::*;
use crate::state::MState;
use crate::step::{End, Env};
use ctcore::sem::{Frame, Val};
use ctmir::contract::{meets, Args, At, Repr};
use ctmir::contract_sem::{ample, both, honours, same_call, thm_honours, Both};
use ctmir::sem::{mir_entry, mir_run, Out};
use ctmir::sem_eff::{EEnv, EV};
use ctmir::sem_eff_agree::{fr_free, Rg};
use vstd::prelude::*;

verus! {

/// The machine returns after `n` steps, making no system call, with the result and slots of `fr`.
pub open spec fn returned_in(w: World, r: Row, env: Env, lay: Layout, s: MState, fr: Frame, n: nat) -> bool {
    let o = run_at(w, env, lay, s, n);
    o.calls.len() == 0 && (o.end matches End::Returned(s2) && exit_rel(w, r.inst as nat, lay, fr, s, s2))
}

/// **The machine code of a row honours the contract** of the function it was compiled from. `args` and `slots` name one call on all
/// sides: they are what `entry` puts in the machine's registers and memory, `same_call` in `sem_eff`'s memory `st`, where they hold
/// `a`. The machine returns with a result `fr` after `z.0` steps, and `f`'s `ensures` holds of `a` and that `fr`.
pub proof fn thm_contract<A: Args, R: Repr, F: FnOnce<A, Output = R>>(
    w: World, k: Both, r: Row, g: Option<LeakFn>, f: F, env: Env, lay: Layout, s: MState, args: Seq<Val>, slots: Seq<Val>, e: EEnv, a: A, vs: Seq<EV>, st: At,
    rs: Seq<Option<Rg>>, fuel: nat,
) -> (z: (nat, nat))
    requires
        fn_refines(w, r, g), entry(w, r, env, lay, args, slots, s),
        meets(w.m, r.inst as nat, f, true), both(w.m, w.cp, k, r.inst as nat), same_call(w.m, k, r.inst as nat, f, e, a, vs, st, args, slots, rs),
        ample(w.m, e, r.inst as nat, vs, st),
        mir_run(w.m, w.cp, r.inst as nat, mir_entry(w.m, r.inst as nat, args, slots), fuel) matches Out::Done(fr, _, _) && fr_free(fr, rs),
    ensures ({
        let fr = mir_run(w.m, w.cp, r.inst as nat, mir_entry(w.m, r.inst as nat, args, slots), fuel)->Done_0;
        returned_in(w, r, env, lay, s, fr, z.0) && honours(w.m, r.inst as nat, f, e, a, vs, st, fr, rs, z.1)
    }),
{
    let n = lemma_row(w, r, g, env, lay, args, slots, s, fuel);
    let j = thm_honours(w.m, w.cp, k, r.inst as nat, f, e, a, vs, st, args, slots, rs, fuel);
    (n, j)
}

} // verus!
