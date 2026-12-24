//! What a function's code may do from its beginning because of where its holes are: read and write them (docs/x86/calls.md §2.4). As facts, so that a callee that is handed a place in the
//! frame may be told that it can be read.
use crate::ef_act::Tab;
use crate::ef_act::Fun;
#[cfg(verus_keep_ghost)]
use crate::ef_cut::{begun, footing, may_has, stands, We};
#[cfg(verus_keep_ghost)]
use crate::ef_seg::{pinned, Bk};
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
#[cfg(verus_keep_ghost)]
use crate::tv_mt::lemma_ext_refl;
use crate::tv_seg::facts_clone;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// The holes may be read and written, wherever a piece of the function's code begins.
#[verifier::opaque]
pub open spec fn hole_facts(t: Tab, f: nat, ns: Seq<Node>, f0: Seq<Fact>, f1: Seq<Fact>) -> bool {
    forall|we: We, b: Bk| #[trigger] begun(t, we, f, b) && pinned(b) && b.q.vars.len() >= V_CUT && facts_ok(ns, b.q, f0) ==> facts_ok(ns, b.q, f1)
}

/// Hole `j`, at its place.
proof fn lemma_hole_can(t: Tab, we: We, f: nat, b: Bk, j: int, w: bool)
    requires begun(t, we, f, b), pinned(b), 0 <= j < t.funs[f as int].hs@.len(),
    ensures ({ let h = t.funs[f as int].hs@[j]; may_at(b.q.may, wrap(b.q.vars[V_RSP as int] - h.off), h.n, w) }),
{
    let (hs, h) = (t.funs[f as int].hs@, t.funs[f as int].hs@[j]);
    assert(footing(t, we, f, b)) by { reveal(begun); }
    assert(h.n <= h.off <= b.lay.rsp) by { reveal(stands); reveal(crate::ef_cut::fun_ok); }
    assert(b.q.vars[V_RSP as int] == b.lay.rsp) by { reveal(pinned); }
    let x = wrap(b.lay.rsp - h.off);
    crate::ef_place::lemma_wrap_id((b.lay.rsp - h.off) as u64);
    assert forall|y: u64| x <= y < x + h.n implies #[trigger] b.q.may.contains((y, w)) by {
        assert(b.lay.rsp - hs[j].off <= y < b.lay.rsp - hs[j].off + hs[j].n);
        assert(in_hole(hs, b.lay, y));
        assert(may_has(b, hs));
        let l = b.lent.contains(y);
        if w { assert(b.q.may.contains((y, true))); } else { assert(b.q.may.contains((y, false))); }
    }
}

/// One more fact that holds there.
proof fn lemma_one_more(t: Tab, f: nat, a: Arena, a1: Arena, f0: Seq<Fact>, f1: Seq<Fact>, x: Fact)
    requires ext(a, a1), facts_in(a.ns@, f0), facts_in(a.ns@, f1), hole_facts(t, f, a.ns@, f0, f1), forall|we: We, b: Bk| #[trigger] begun(t, we, f, b) && pinned(b) && b.q.vars.len() >= V_CUT ==> val(a1.ns@, b.q, x.t) == x.v,
    ensures hole_facts(t, f, a1.ns@, f0, f1.push(x)),
{
    reveal(hole_facts);
    crate::tv_cut::lemma_facts_ext(a, a1, f0);
    crate::tv_cut::lemma_facts_ext(a, a1, f1);
    assert forall|we: We, b: Bk| #[trigger] begun(t, we, f, b) && pinned(b) && b.q.vars.len() >= V_CUT && facts_ok(a1.ns@, b.q, f0) implies facts_ok(a1.ns@, b.q, f1.push(x)) by {
        assert(facts_ok(a.ns@, b.q, f0));
        assert(facts_ok(a1.ns@, b.q, f1));
        let r = f1.push(x);
        assert forall|j: int| 0 <= j < r.len() implies val(a1.ns@, b.q, (#[trigger] r[j]).t) == r[j].v by { if j < f1.len() { assert(r[j] == f1[j]); } }
    }
}

/// The facts, with those of the holes.
pub fn hole_facts_x(Ghost(t): Ghost<Tab>, Ghost(f): Ghost<nat>, u: &Fun, a: &mut Arena, facts: &Vec<Fact>) -> (r: Vec<Fact>)
    requires old(a).wf(), f < t.funs.len(), t.funs[f as int] == *u, facts_in(old(a).ns@, facts@),
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, r@), hole_facts(t, f, final(a).ns@, facts@, r@),
{
    let ghost a0 = *a;
    let mut r = facts_clone(facts);
    let mut j: usize = 0;
    proof { lemma_ext_refl(*a); reveal(hole_facts); }
    while j < u.hs.len()
        invariant a.wf(), ext(a0, *a), j <= u.hs@.len(), f < t.funs.len(), t.funs[f as int] == *u, facts_in(a0.ns@, facts@), facts_in(a.ns@, r@), hole_facts(t, f, a.ns@, facts@, r@),
        decreases u.hs.len() - j,
    {
        let ghost a1 = *a;
        let h = u.hs[j];
        let s = intern(a, Node::Var(V_RSP));
        let ghost a2 = *a;
        let x = bin_c(a, Op::Add, s, 0u64.wrapping_sub(h.off), 8);
        let ghost a3 = *a;
        let k = konst(a, h.n);
        let ghost a4 = *a;
        let y = intern(a, Node::Can(false, x, k));
        let ghost a5 = *a;
        let z = intern(a, Node::Can(true, x, k));
        proof {
            lemma_ext_trans(a1, a2, a3);
            lemma_ext_trans(a1, a3, a4);
            lemma_ext_trans(a1, a4, a5);
            lemma_ext_trans(a4, a5, *a);
            lemma_ext_trans(a1, a5, *a);
            lemma_ext_trans(a0, a1, *a);
            crate::tv_cut::lemma_facts_ext(a0, a1, facts@);
            crate::tv_cut::lemma_facts_ext(a1, *a, r@);
            assert forall|we: We, b: Bk| #[trigger] begun(t, we, f, b) && pinned(b) && b.q.vars.len() >= V_CUT implies val(a.ns@, b.q, y) == 1 && val(a.ns@, b.q, z) == 1 by {
                lemma_hole_can(t, we, f, b, j as int, false);
                lemma_hole_can(t, we, f, b, j as int, true);
                crate::ef_see::lemma_x(a2, a3, s, x, h.off);
                lemma_ext_val(a3, a4, b.q, x);
                lemma_ext_val(a4, *a, b.q, x);
                lemma_ext_val(a4, *a, b.q, k);
                lemma_ext_val(a4, a5, b.q, x);
                lemma_ext_val(a4, a5, b.q, k);
                lemma_ext_val(a5, *a, b.q, y);
                assert(val(a.ns@, b.q, x) == wrap(b.q.vars[V_RSP as int] - h.off));
            }
            lemma_one_more(t, f, a1, *a, facts@, r@, Fact { t: y, v: 1 });
            lemma_ext_refl(*a);
            lemma_one_more(t, f, *a, *a, facts@, r@.push(Fact { t: y, v: 1 }), Fact { t: z, v: 1 });
        }
        r.push(Fact { t: y, v: 1 });
        r.push(Fact { t: z, v: 1 });
        j += 1;
    }
    r
}

} // verus!
