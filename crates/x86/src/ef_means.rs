//! **The types at which every read and every typed copy has a meaning** (`ef_take::means`, `copies`), as a table by type id. The ranks behind it are searched for by `sem_eff_search::largest`, which nothing trusts:
//! `sem_eff_okx::x_nd` checks them.
#[cfg(verus_keep_ghost)]
use crate::ef_take::{copies, means};
use ctmir::eval_tab::Tabs;
#[cfg(verus_keep_ghost)]
use ctmir::eval_tab::tabs_ok;
use ctmir::mir::{MirCrate, Ty};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{EEnv, Mem, Pl, AB};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_means::{thm_copy, thm_get};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ok::rank;
use ctmir::sem_eff_ok::Wit;
use ctmir::sem_eff_okx::{x_cx, x_nd};
use vstd::prelude::*;

verus! {

/// `rd` marks only types at which every read has a meaning.
pub open spec fn rd_ok(m: MirCrate, rd: Seq<bool>) -> bool { forall|t: int| 0 <= t < rd.len() && #[trigger] rd[t] ==> means(m, t as usize) && copies(m, t as usize) }

/// Whether type `t` is marked.
pub fn reads_at(rd: &Vec<bool>, t: Ty) -> (r: bool)
    ensures r ==> forall|m: MirCrate| #[trigger] rd_ok(m, rd@) ==> means(m, t) && copies(m, t),
{
    t < rd.len() && rd[t]
}

/// The table, from the ranks in `w`. `None`: they are not in order.
pub fn readable(m: &MirCrate, tb: &Tabs, w: &Wit) -> (r: Option<Vec<bool>>)
    requires tabs_ok(*m, *tb),
    ensures r matches Some(rd) ==> rd_ok(*m, rd@),
{
    let cx = x_cx(m, tb, w)?;
    if !x_nd(&cx) { return None; }
    let mut rd: Vec<bool> = Vec::new();
    while rd.len() < w.nd.len()
        invariant rd@.len() <= w.nd@.len(), forall|t: int| 0 <= t < rd@.len() && #[trigger] rd@[t] ==> rank(*w, t as usize) > 0,
        decreases w.nd@.len() - rd@.len(),
    {
        let k = rd.len();
        rd.push(w.nd[k] > 0);
    }
    proof {
        assert forall|t: int| 0 <= t < rd@.len() && #[trigger] rd@[t] implies means(*m, t as usize) && copies(*m, t as usize) by {
            reveal(means);
            reveal(copies);
            assert forall|bs: Seq<AB>| ctmir::sem_eff_ty::szal(*m, t as usize) matches Some((n, _)) && n == bs.len() implies !(#[trigger] ctmir::sem_eff_ty::tnorm(*m, t as usize, bs) matches Err(r) && r is Unsup) by { thm_copy(*m, *w, t as usize, bs); }
            assert forall|e: EEnv, mem: Mem, pl: Pl| pl.ty == t as usize implies !(#[trigger] ctmir::sem_eff_ev::get(*m, e, mem, pl) matches Err(r) && r is Unsup) by { thm_get(*m, *w, e, mem, pl); }
        }
    }
    Some(rd)
}

} // verus!
