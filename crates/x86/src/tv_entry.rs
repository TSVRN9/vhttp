//! The call's ends (docs/x86/design.md §8): an instance whose parameters and result are integers (or zero-sized) in registers, its
//! arguments as terms over the entry's variables, and where its result is; and a check that some call meets `refine::entry`.
//! Every other signature is refused.
#[cfg(verus_keep_ghost)]
use crate::abi::{exit_rel, World};
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::elf::loaded;
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::refine::{entry, entry_sat};
use crate::refine::Row;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::{state_ok, wrap};
#[cfg(verus_keep_ghost)]
use crate::step::Env;
#[cfg(verus_keep_ghost)]
use crate::tv_mx::at_ret;
use crate::tv_mx::RK;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{Frame, Val};
use ctmir::eval_tab::Tabs;
#[cfg(verus_keep_ghost)]
use ctmir::eval_tab::tabs_ok;
use ctmir::mir::*;
use ctmir::policy::Policy;
#[cfg(verus_keep_ghost)]
use ctmir::policy::cpol;
#[cfg(verus_keep_ghost)]
use ctmir::sem::in_subset;
use vstd::prelude::*;

verus! {

/// The arguments as terms, what else is known of them (a `bool` is at most 1), and the result's place.
pub struct En { pub a: Arena, pub args: Vec<SV>, pub facts: Vec<Fact>, pub rk: RK }

/// Every entry of instance `i` is what `en` says, and holds what `mrel` asks of the entry state.
pub open spec fn en_ok(m: MirCrate, i: nat, en: En) -> bool {
    forall|w: World, r: Row, e: Env, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState, q: Rho|
        w.m == m && r.inst == i && #[trigger] entry(w, r, e, lay, args, sl, s) && #[trigger] pin(q, lay, s) ==> {
            &&& args == svals(en.a.ns@, q, en.args@) && facts_ok(en.a.ns@, q, en.facts@)
            &&& sl.len() == args.len() && forall|k: int| 0 <= k < sl.len() ==> sl[k] is Unit
            &&& mem_rel(lay, s, s) && loaded(w.img, lay.base, s) && s.rip == wrap(lay.base + r.sym) && !s.df && state_ok(s)
            &&& lay.rsp == s.gpr[4]
        }
}

/// A return as `at_ret` has it is one of the ABI.
pub open spec fn ex_ok(m: MirCrate, i: nat, rk: RK) -> bool {
    forall|w: World, r: Row, e: Env, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState, fr: Frame, s2: MState|
        w.m == m && r.inst == i && #[trigger] entry(w, r, e, lay, args, sl, s) && #[trigger] at_ret(rk, fr, lay, s, s2) ==> exit_rel(w, i, lay, fr, s, s2)
}

// SC-STUB: cl-x86-tv
pub fn entry_of(m: &MirCrate, tb: &Tabs, i: usize) -> (r: Option<En>)
    requires tabs_ok(*m, *tb),
    ensures
        r matches Some(en) ==> en.a.wf() && svs_in(en.a.ns@, en.args@) && facts_in(en.a.ns@, en.facts@) && en_ok(*m, i as nat, en) && ex_ok(*m, i as nat, en.rk),
{
    None
}

/// `insts[r.inst]` is in the subset, and some call of `r` completes: found by running the MIR on a few argument lists.
// SC-STUB: cl-x86-tv
pub fn sat_row(img: &Image, m: &MirCrate, tb: &Tabs, pol: &Policy, r: &Row) -> (ok: bool)
    requires tabs_ok(*m, *tb),
    ensures ok ==> in_subset(*m, cpol(*pol), r.inst as nat) && forall|w: World| w.img == *img && w.m == *m && w.cp == cpol(*pol) ==> #[trigger] entry_sat(w, *r),
{
    false
}

} // verus!
