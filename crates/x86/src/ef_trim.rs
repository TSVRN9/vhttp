//! **The numbers of an rvalue as the facts leave them.** MIR takes the low bytes at every `as` and after every operation; the machine only where a register held more. `narrow` says when the
//! low bytes are all of it (`low4(v)` where `v < 2^32`), and the terms of both sides are one again: an address of MIR that a permission is about, above all.
#[cfg(verus_keep_ghost)]
use crate::ef_rval::{rval_at, rval_goes};
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
use crate::ef_state::*;
use crate::ef_val::*;
use crate::tv_simp::narrow;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctmir::mir::{Body, Rvalue, Ty};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::AB;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::mir_ok;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::Bk;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::knows;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::Er;
use vstd::prelude::*;

verus! {

/// `d` is `c`, or the same number where the facts hold.
pub open spec fn as_told(ns: Seq<Node>, fs: Seq<Fact>, c: Ck, d: Ck) -> bool {
    d == c || (d.n == c.n && match (c.k, d.k) { (CK::Int(t), CK::Int(u)) => forall|q: Rho| #[trigger] facts_ok(ns, q, fs) ==> val(ns, q, u) == val(ns, q, t), _ => false })
}

pub open spec fn all_told(ns: Seq<Node>, fs: Seq<Fact>, cs: Seq<Ck>, ds: Seq<Ck>) -> bool { cs.len() == ds.len() && forall|i: int| 0 <= i < cs.len() ==> as_told(ns, fs, #[trigger] cs[i], ds[i]) }

proof fn lemma_told_cks(v: Vw, ns: Seq<Node>, q: Rho, fs: Seq<Fact>, cs: Seq<Ck>, ds: Seq<Ck>, bs: Seq<AB>)
    requires all_told(ns, fs, cs, ds), facts_ok(ns, q, fs), cks_ok(v, ns, q, cs, bs),
    ensures cks_ok(v, ns, q, ds, bs),
    decreases cs.len(),
{
    if cs.len() > 0 {
        assert(as_told(ns, fs, cs[0], ds[0]));
        assert(all_told(ns, fs, cs.drop_first(), ds.drop_first())) by {
            assert forall|i: int| 0 <= i < cs.len() - 1 implies as_told(ns, fs, #[trigger] cs.drop_first()[i], ds.drop_first()[i]) by { assert(as_told(ns, fs, cs[i + 1], ds[i + 1])); }
        }
        lemma_told_cks(v, ns, q, fs, cs.drop_first(), ds.drop_first(), bs.skip(cs[0].n as int));
    }
}

/// An rvalue may be written with what the facts after it say.
pub proof fn lemma_told_goes(w: Side, bd: Body, rv: Rvalue, dt: Ty, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, n1: Seq<Node>, f1: Seq<Fact>, cs: Seq<Ck>, ds: Seq<Ck>)
    requires rval_goes(w, bd, rv, dt, n0, f0, st, n1, f1, cs), all_told(n1, f1, cs, ds),
    ensures rval_goes(w, bd, rv, dt, n0, f0, st, n1, f1, ds),
{
    hide(mir_ok);
    hide(cks_ok);
    hide(all_told);
    reveal(rval_goes);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) implies exists|ch1: Ch, o: Result<Seq<AB>, Er>| #[trigger] rval_at(w, bd, rv, dt, n1, f1, st, ds, b, v, p, ch1, o) by {
        let (ch1, o) = choose|ch1: Ch, o: Result<Seq<AB>, Er>| #[trigger] rval_at(w, bd, rv, dt, n1, f1, st, cs, b, v, p, ch1, o);
        if let Ok(bs) = o { lemma_told_cks(v, n1, b.q, f1, cs, ds, bs); }
        assert(rval_at(w, bd, rv, dt, n1, f1, st, ds, b, v, p, ch1, o));
    }
}

/// The chunks with each number as the facts leave it.
pub fn trim(a: &Arena, fs: &Vec<Fact>, cs: Vec<Ck>) -> (r: Vec<Ck>)
    requires a.wf(), facts_in(a.ns@, fs@), cks_in(a.ns@, cs@),
    ensures cks_in(a.ns@, r@), all_told(a.ns@, fs@, cs@, r@),
{
    let mut r: Vec<Ck> = Vec::new();
    let mut i: usize = 0;
    while i < cs.len()
        invariant a.wf(), facts_in(a.ns@, fs@), cks_in(a.ns@, cs@), i <= cs@.len(), r@.len() == i, cks_in(a.ns@, r@), forall|j: int| 0 <= j < i ==> as_told(a.ns@, fs@, #[trigger] cs@[j], r@[j]),
        decreases cs.len() - i,
    {
        let c = cs[i];
        proof { assert(ck_in(a.ns@, cs@[i as int])); }
        let k = match c.k { CK::Int(t) => CK::Int(narrow(a, fs, t)), k => k };
        r.push(Ck { n: c.n, k });
        i += 1;
    }
    r
}

} // verus!
