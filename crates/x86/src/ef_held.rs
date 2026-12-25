//! **A read, given that its place may be read** (docs/x86/calls.md §2.4a). A read outside every living object is undefined, so the value may be worked out with the fact that the run
//! may read the bytes (`ef_may`): it is what tells an element of a slice that the caller passed from the function's own frame, of whose length nothing constant is known at the entry.
#[cfg(verus_keep_ghost)]
use crate::ef_go::{nums_of, spot};
use crate::ef_may::permit;
#[cfg(verus_keep_ghost)]
use crate::ef_may::{granted, has};
#[cfg(verus_keep_ghost)]
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
use crate::ef_state::*;
use crate::ef_take::take;
#[cfg(verus_keep_ghost)]
use crate::ef_take::{get_at, get_goes, lemma_no_other, lemma_one, lemma_under_env, means};
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{target, Er, Pl, EV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::szal;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::{x_szal, Cx as Dump};
#[cfg(verus_keep_ghost)]
use crate::ef_way::under;
use vstd::prelude::*;

verus! {

/// `get_goes`, with the facts `f1` after the read.
#[verifier::opaque]
pub open spec fn held_goes(w: Side, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, d: SPl, n1: Seq<Node>, f1: Seq<Fact>, cs: Seq<Ck>) -> bool {
    forall|b: Bk, v: Vw, p: Pt, pl: Pl| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) && #[trigger] pl_ok(v, n0, b.q, d, pl)
        ==> exists|ch1: Ch, o: Result<EV, Er>| #[trigger] get_at(w, n1, f1, st, cs, b, v, p, pl, ch1, o)
}

/// From one pair: the place is a living object's, or the read is undefined.
proof fn lemma_held_at(w: Side, a0: Arena, a1: Arena, a2: Arena, f0: Seq<Fact>, st: SSt, d: SPl, f1: Seq<Fact>, cs: Seq<Ck>, b: Bk, v: Vw, p: Pt, pl: Pl)
    requires
        ext(a0, a1), st_in(a0.ns@, st), pl_in(a0.ns@, d), facts_in(a0.ns@, f0), means(w.m, d.ty), get_goes(w, a1.ns@, f1, st, d, a2.ns@, cs),
        szal(w.m, d.ty) matches Some((n, _)) && granted(a1.ns@, st, d, n as nat, false, f0, f1),
        mir_ok(a0.ns@, st, b, v, p), facts_ok(a0.ns@, b.q, f0), knows(w, b), pl_ok(v, a0.ns@, b.q, d, pl),
    ensures exists|ch1: Ch, o: Result<EV, Er>| #[trigger] get_at(w, a2.ns@, f1, st, cs, b, v, p, pl, ch1, o),
{
    hide(mir_ok);
    hide(under);
    hide(cks_ok);
    let (n, al) = szal(w.m, d.ty)->Some_0;
    assert(pl.ty == d.ty);
    if has(v.mem, pl.p, n as nat, false) {
        lemma_mir_ext(a0, a1, st, b, v, p);
        crate::ef_assign::lemma_pl_same(a0, a1, v, b.q, d, pl);
        lemma_facts_ext(a0, a1, f0);
        assert(facts_ok(a1.ns@, b.q, f1)) by { reveal(granted); assert(mir_ok(a1.ns@, st, b, v, p) && pl_ok(v, a1.ns@, b.q, d, pl)); }
        reveal(get_goes);
        assert(mir_ok(a1.ns@, st, b, v, p) && pl_ok(v, a1.ns@, b.q, d, pl));
    } else {
        assert(v.mem == p.c.mem) by { reveal(mir_ok); crate::ef_store::lemma_st_facts(cx_of(b, v), a0.ns@, b.q, st, p.c); }
        assert(target(v.mem, pl.p, n as nat) is None);
        let o = lemma_one(w, p.ch, v.mem, pl);
        let u = spot(w.fx, p.ch, nums_of(p.ch));
        lemma_under_env(w, p.ch);
        assert(o is Err);
        reveal(means);
        lemma_no_other(w.m, u, v.mem, pl, o->Err_0);
        lemma_ch_refl(p.ch);
        assert(get_at(w, a2.ns@, f1, st, cs, b, v, p, pl, p.ch, o));
    }
}

/// **A read from the place `d`, and the facts after it.**
pub fn take_held(a: &mut Arena, c: &Dump, fs: Vec<Fact>, st: &SSt, d: &SPl, fuel: usize) -> (r: Option<(Vec<Fact>, Vec<Ck>)>)
    requires old(a).wf(), cx_ok(*c), pl_in(old(a).ns@, *d), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((f1, cs)) ==> facts_in(final(a).ns@, f1@) && cks_in(final(a).ns@, cs@) && forall|w: Side| w.m == *c.m && means(*c.m, d.ty) ==> #[trigger] held_goes(w, old(a).ns@, fs@, *st, *d, final(a).ns@, f1@, cs@),
{
    let ghost (a0, f0) = (*a, fs@);
    let (n, _) = x_szal(c, d.ty)?;
    let f1 = permit(a, fs, Ghost(*st), d, n, false);
    let ghost a1 = *a;
    proof {
        crate::ef_seg::lemma_st_ext(a0, a1, arbitrary(), arbitrary(), *st, arbitrary());
        crate::ef_assign::lemma_pl_same(a0, a1, arbitrary(), arbitrary(), *d, arbitrary());
    }
    let cs = take(a, c, &f1, st, d, fuel);
    proof { lemma_ext_trans(a0, a1, *a); }
    let cs = cs?;
    proof {
        lemma_facts_ext(a1, *a, f1@);
        assert forall|w: Side| w.m == *c.m && means(*c.m, d.ty) implies #[trigger] held_goes(w, a0.ns@, f0, *st, *d, a.ns@, f1@, cs@) by {
            assert(get_goes(w, a1.ns@, f1@, *st, *d, a.ns@, cs@));
            assert forall|b: Bk, v: Vw, p: Pt, pl: Pl| #[trigger] mir_ok(a0.ns@, *st, b, v, p) && facts_ok(a0.ns@, b.q, f0) && knows(w, b) && #[trigger] pl_ok(v, a0.ns@, b.q, *d, pl)
                implies exists|ch1: Ch, o: Result<EV, Er>| #[trigger] get_at(w, a.ns@, f1@, *st, cs@, b, v, p, pl, ch1, o) by {
                lemma_held_at(w, a0, a1, *a, f0, *st, *d, f1@, cs@, b, v, p, pl);
            }
            reveal(held_goes);
        }
    }
    Some((f1, cs))
}

} // verus!
