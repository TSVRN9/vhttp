//! `refine::fn_refines` for one call that MIR completes (`contract`).
use crate::abi::{exit_rel, Layout, World};
use crate::refine::*;
use crate::state::MState;
use crate::step::{End, Env};
use ctcore::sem::Val;
use ctmir::sem::Out;
use vstd::prelude::*;

verus! {

/// The machine's side: the row's claim for this call.
pub proof fn lemma_row(w: World, r: Row, g: Option<LeakFn>, e: Env, lay: Layout, a: Seq<Val>, sl: Seq<Val>, s: MState, fuel: nat) -> (n: nat)
    requires
        fn_refines(w, r, g), entry(w, r, e, lay, a, sl, s), mir_out(w, r, a, sl, fuel) is Done,
    ensures ({
        let o = run_at(w, e, lay, s, n);
        o.calls.len() == 0 && (o.end matches End::Returned(s2) && exit_rel(w, r.inst as nat, lay, mir_out(w, r, a, sl, fuel)->Done_0, s, s2))
    }),
{
    let o = mir_out(w, r, a, sl, fuel);
    choose|n: nat| #[trigger] returns_as(w, r.inst as nat, g, e, lay, s, o->Done_0, o->Done_1, n)
}

} // verus!
