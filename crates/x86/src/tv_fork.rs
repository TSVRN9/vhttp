//! Values that depend on a term (`SV::Sel`: an enum argument, by its tag) in the MIR explorer (docs/x86/design.md §8.5): before a block
//! runs, the facts of the path settle the choices they decide, and a block that reads the discriminant of an unsettled one is run
//! once for each side, under the fact of that side. `mt` is `tv_mt::mt_at` behind these two steps.
use crate::tv_mir_val::{e_read, sv_clone};
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
use crate::tv_mt::*;
use crate::tv_mx::add_fact;
use crate::tv_simp::known_ev;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctmir::eval_tab::tabs_ok;
use ctmir::mir::*;
use ctmir::policy::Policy;
#[cfg(verus_keep_ghost)]
use ctmir::policy::cpol;
#[cfg(verus_keep_ghost)]
use ctmir::sem::{inst_body, run_block};
use vstd::prelude::*;

verus! {

/// `w` is `v` wherever the facts hold.
pub open spec fn same_in(ns: Seq<Node>, fs: Seq<Fact>, v: SV, w: SV) -> bool {
    sv_in(ns, w) && forall|q: Rho| facts_ok(ns, q, fs) ==> #[trigger] sval(ns, q, w) == sval(ns, q, v)
}

pub open spec fn all_same_in(ns: Seq<Node>, fs: Seq<Fact>, v: Seq<SV>, w: Seq<SV>) -> bool {
    v.len() == w.len() && forall|i: int| 0 <= i < v.len() ==> same_in(ns, fs, v[i], #[trigger] w[i])
}

fn settle_vec(a: &Arena, fs: &Vec<Fact>, vs: &Vec<SV>) -> (r: Vec<SV>)
    requires a.wf(), facts_in(a.ns@, fs@), svs_in(a.ns@, vs@),
    ensures all_same_in(a.ns@, fs@, vs@, r@), svs_in(a.ns@, r@), forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] svals(a.ns@, q, r@) == svals(a.ns@, q, vs@),
    decreases vs,
{
    let mut r: Vec<SV> = Vec::new();
    let mut i: usize = 0;
    while i < vs.len()
        invariant a.wf(), facts_in(a.ns@, fs@), svs_in(a.ns@, vs@), i <= vs@.len(), r@.len() == i, forall|j: int| 0 <= j < i ==> same_in(a.ns@, fs@, vs@[j], #[trigger] r@[j]),
        decreases vs.len() - i,
    {
        proof { assert(sv_in(a.ns@, vs@[i as int])); }
        r.push(settle(a, fs, &vs[i]));
        i += 1;
    }
    proof {
        assert forall|j: int| 0 <= j < r@.len() implies sv_in(a.ns@, #[trigger] r@[j]) by { assert(same_in(a.ns@, fs@, vs@[j], r@[j])); }
        assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] svals(a.ns@, q, r@) == svals(a.ns@, q, vs@) by {
            assert forall|j: int| 0 <= j < r@.len() implies sval(a.ns@, q, #[trigger] r@[j]) == sval(a.ns@, q, vs@[j]) by { assert(same_in(a.ns@, fs@, vs@[j], r@[j])); }
            assert(svals(a.ns@, q, r@) =~= svals(a.ns@, q, vs@));
        }
    }
    r
}

/// `v` with the choices the facts decide made.
pub fn settle(a: &Arena, fs: &Vec<Fact>, v: &SV) -> (r: SV)
    requires a.wf(), facts_in(a.ns@, fs@), sv_in(a.ns@, *v),
    ensures same_in(a.ns@, fs@, *v, r),
    decreases v,
{
    match v {
        SV::Sel(c, x, y) => {
            if let Some(k) = known_ev(a, fs, *c, 6) {
                let r = if k != 0 { settle(a, fs, &**x) } else { settle(a, fs, &**y) };
                proof {
                    assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] sval(a.ns@, q, r) == sval(a.ns@, q, *v) by { assert(val(a.ns@, q, *c) == k); }
                }
                return r;
            }
            let (x1, y1) = (settle(a, fs, &**x), settle(a, fs, &**y));
            let ghost (gx, gy) = (x1, y1);
            let r = SV::Sel(*c, Box::new(x1), Box::new(y1));
            proof {
                assert(sv_in(a.ns@, gx) && sv_in(a.ns@, gy));
                assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] sval(a.ns@, q, r) == sval(a.ns@, q, *v) by {
                    assert(sval(a.ns@, q, gx) == sval(a.ns@, q, **x) && sval(a.ns@, q, gy) == sval(a.ns@, q, **y));
                }
            }
            r
        },
        SV::Tup(vs) => {
            proof { assert forall|i: int| 0 <= i < vs@.len() implies sv_in(a.ns@, #[trigger] vs@[i]) by {} }
            let r = SV::Tup(settle_vec(a, fs, vs));
            proof {
                assert(svs_in(a.ns@, r->Tup_0@));
                assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] sval(a.ns@, q, r) == sval(a.ns@, q, *v) by { lemma_sval_agg(a.ns@, q, *v); lemma_sval_agg(a.ns@, q, r); }
            }
            r
        },
        SV::Adt(k, vs) => {
            proof { assert forall|i: int| 0 <= i < vs@.len() implies sv_in(a.ns@, #[trigger] vs@[i]) by {} }
            let r = SV::Adt(*k, settle_vec(a, fs, vs));
            proof {
                assert(svs_in(a.ns@, r->Adt_1@));
                assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] sval(a.ns@, q, r) == sval(a.ns@, q, *v) by { lemma_sval_agg(a.ns@, q, *v); lemma_sval_agg(a.ns@, q, r); }
            }
            r
        },
        SV::Shr(b) => {
            let x = settle(a, fs, &**b);
            let ghost gx = x;
            let r = SV::Shr(Box::new(x));
            proof {
                assert(sv_in(a.ns@, gx));
                assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] sval(a.ns@, q, r) == sval(a.ns@, q, *v) by { assert(sval(a.ns@, q, gx) == sval(a.ns@, q, **b)); }
            }
            r
        },
        _ => {
            let r = sv_clone(v);
            proof { assert(sv_in(a.ns@, r)); }
            r
        },
    }
}

fn has_sel(v: &SV) -> (r: bool)
    decreases v,
{
    match v {
        SV::Sel(_, _, _) => true,
        SV::Tup(vs) | SV::Adt(_, vs) => any_sel(vs),
        SV::Shr(b) => has_sel(&**b),
        _ => false,
    }
}

fn any_sel(vs: &Vec<SV>) -> (r: bool)
    decreases vs,
{
    let mut i: usize = 0;
    while i < vs.len()
        invariant i <= vs@.len(),
        decreases vs.len() - i,
    {
        if has_sel(&vs[i]) { return true; }
        i += 1;
    }
    false
}

/// The frame with the choices the facts decide made.
fn settle_sf(a: &Arena, fs: &Vec<Fact>, f: SF) -> (r: SF)
    requires a.wf(), facts_in(a.ns@, fs@), sf_in(a.ns@, f),
    ensures sf_in(a.ns@, r), forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] sframe(a.ns@, q, r) == sframe(a.ns@, q, f),
{
    if !any_sel(&f.locals) && !any_sel(&f.slots) { return f; }
    SF { locals: settle_vec(a, fs, &f.locals), slots: settle_vec(a, fs, &f.slots) }
}

/// The term an unsettled value turns on, if block `bb` reads its discriminant.
fn turns_on(a: &Arena, b: &Body, bb: usize, f: &SF) -> (r: Option<usize>)
    requires a.wf(), sf_in(a.ns@, *f),
    ensures r matches Some(c) ==> a.has(c),
{
    if bb >= b.blocks.len() || (!any_sel(&f.locals) && !any_sel(&f.slots)) { return None; }
    let ss = &b.blocks[bb].statements;
    let mut i: usize = 0;
    while i < ss.len()
        invariant a.wf(), sf_in(a.ns@, *f), i <= ss@.len(),
        decreases ss.len() - i,
    {
        if let StatementKind::Assign(_, Rvalue::Discriminant(p)) = &ss[i].kind {
            if let Some(SV::Sel(c, _, _)) = e_read(Ghost(a.ns@), f, p) { return Some(c); }
        }
        i += 1;
    }
    None
}

/// Frames that denote the same where the facts hold have the same paths.
proof fn lemma_settled(m: MirCrate, pol: Policy, b: Body, bb: nat, ns: Seq<Node>, facts: Seq<Fact>, f: SF, g: SF, n1: Seq<Node>, t: MT, lt: bool)
    requires mt_right(m, pol, b, bb, ns, facts, g, n1, t, lt), forall|q: Rho| facts_ok(ns, q, facts) ==> #[trigger] sframe(ns, q, g) == sframe(ns, q, f),
    ensures mt_right(m, pol, b, bb, ns, facts, f, n1, t, lt),
{
    hide(mt_ok);
    hide(sframe);
    assert forall|q: Rho, fuel: nat| facts_ok(ns, q, facts) implies
        mt_ok(m, pol, b, n1, q, t, #[trigger] run_block(m, cpol(pol), b, bb, sframe(ns, q, f), fuel), wt_of(fuel, lt)) by {
        assert(sframe(ns, q, g) == sframe(ns, q, f));
        assert(mt_ok(m, pol, b, n1, q, t, run_block(m, cpol(pol), b, bb, sframe(ns, q, g), fuel), wt_of(fuel, lt)));
    }
}

/// The two sides of a 0/1 term, from the same block and frame.
proof fn lemma_fork(m: MirCrate, pol: Policy, b: Body, bb: nat, ns: Seq<Node>, facts: Seq<Fact>, g1: Seq<Fact>, g2: Seq<Fact>, f: SF, n1: Seq<Node>, c: usize, x: MT, y: MT, t: MT, lt: bool)
    requires
        with_fact(ns, facts, c, 1, g1), with_fact(ns, facts, c, 0, g2), forall|q: Rho| #[trigger] val(ns, q, c) <= 1,
        forall|q: Rho| #[trigger] val(n1, q, c) == val(ns, q, c),
        mt_right(m, pol, b, bb, ns, g1, f, n1, x, lt), mt_right(m, pol, b, bb, ns, g2, f, n1, y, lt),
        t matches MT::If(c1, x1, y1) && c1 == c && *x1 == x && *y1 == y,
    ensures mt_right(m, pol, b, bb, ns, facts, f, n1, t, lt),
{
    hide(sframe);
    hide(todo);
    assert forall|q: Rho, fuel: nat| facts_ok(ns, q, facts) implies
        mt_ok(m, pol, b, n1, q, t, #[trigger] run_block(m, cpol(pol), b, bb, sframe(ns, q, f), fuel), wt_of(fuel, lt)) by {
        let o = run_block(m, cpol(pol), b, bb, sframe(ns, q, f), fuel);
        assert(val(n1, q, c) == val(ns, q, c));
        if val(ns, q, c) == 1 {
            assert(facts_ok(ns, q, g1));
            assert(mt_ok(m, pol, b, n1, q, x, o, wt_of(fuel, lt)));
            assert(mend(n1, q, t) == mend(n1, q, x));
        } else {
            assert(facts_ok(ns, q, g2));
            assert(mt_ok(m, pol, b, n1, q, y, o, wt_of(fuel, lt)));
            assert(mend(n1, q, t) == mend(n1, q, y));
        }
    }
}

/// The same with the arenas the two sides grew: `a0` before, `a2` after the first, `a3` after both.
proof fn lemma_forked(m: MirCrate, pol: Policy, b: Body, bb: nat, a0: Arena, a2: Arena, a3: Arena, facts: Seq<Fact>, g1: Seq<Fact>, g2: Seq<Fact>, f: SF, c: usize, x: MT, y: MT, t: MT, lt: bool)
    requires
        ext(a0, a2), ext(a2, a3), c < a0.ns@.len(), facts_in(a0.ns@, facts), facts_in(a0.ns@, g1), sf_in(a0.ns@, f), mt_in(a2.ns@, x),
        with_fact(a0.ns@, facts, c, 1, g1), with_fact(a2.ns@, facts, c, 0, g2), forall|q: Rho| #[trigger] val(a0.ns@, q, c) <= 1,
        mt_right(m, pol, b, bb, a0.ns@, g1, f, a2.ns@, x, lt), mt_right(m, pol, b, bb, a2.ns@, g2, f, a3.ns@, y, lt),
        t matches MT::If(c1, x1, y1) && c1 == c && *x1 == x && *y1 == y,
    ensures mt_right(m, pol, b, bb, a0.ns@, facts, f, a3.ns@, t, lt),
{
    hide(mt_ok);
    hide(mt_in);
    hide(sframe);
    lemma_facts_ext(a0, a2, facts);
    lemma_sframe_ext(a0, a2, f);
    assert(mt_right(m, pol, b, bb, a2.ns@, facts, f, a3.ns@, t, lt)) by {
        lemma_with_fact_up(a0, a2, facts, c, 1, g1);
        lemma_mt_right_up(m, pol, b, bb, a0, a2, a2, a3, g1, f, x, lt);
        assert forall|q: Rho| #[trigger] val(a2.ns@, q, c) <= 1 by { lemma_ext_val(a0, a2, q, c); assert(val(a0.ns@, q, c) <= 1); }
        assert forall|q: Rho| #[trigger] val(a3.ns@, q, c) == val(a2.ns@, q, c) by { lemma_ext_val(a2, a3, q, c); }
        lemma_fork(m, pol, b, bb, a2.ns@, facts, g1, g2, f, a3.ns@, c, x, y, t, lt);
    }
    assert forall|q: Rho, fuel: nat| facts_ok(a0.ns@, q, facts) implies
        mt_ok(m, pol, b, a3.ns@, q, t, #[trigger] run_block(m, cpol(pol), b, bb, sframe(a0.ns@, q, f), fuel), wt_of(fuel, lt)) by {
        assert(facts_ok(a2.ns@, q, facts));
        assert(sframe(a2.ns@, q, f) == sframe(a0.ns@, q, f));
        assert(mt_ok(m, pol, b, a3.ns@, q, t, run_block(m, cpol(pol), b, bb, sframe(a2.ns@, q, f), fuel), wt_of(fuel, lt)));
    }
}

/// How many ends the tree has.
fn ends(t: &MT) -> usize
    decreases t,
{
    match t {
        MT::Ev(_, y) => ends(&**y),
        MT::If(_, y, z) => { let (m, n) = (ends(&**y), ends(&**z)); if m > usize::MAX - n { usize::MAX } else { m + n } },
        _ => 1,
    }
}

/// The fuel left for the other side of a fork once this side is `t`. A path's length and the ends of the tree draw on one fuel, an end
/// for an eighth of a block, so the work is at most eight times the square of it, not two to its power.
pub fn spent(fuel: usize, t: &MT) -> (r: usize)
    ensures r <= fuel,
{
    fuel.saturating_sub(ends(t) / 8)
}

/// The paths of block `bb` from `f` under `facts`: to a return, or to the head of a block in `stops` (not `bb` itself when `first`).
#[verifier::spinoff_prover]
pub fn mt(x: &Mx, bi: usize, b: &Body, stops: &Vec<usize>, a: &mut Arena, facts: &mut Vec<Fact>, f: SF, bb: usize, first: bool, fuel: usize) -> (r: Option<MT>)
    requires tabs_ok(*x.m, *x.tb), old(a).wf(), sf_in(old(a).ns@, f), facts_in(old(a).ns@, old(facts)@), inst_body(*x.m, bi as nat) == Some(*b),
    ensures
        r matches Some(t) ==> {
            &&& final(a).wf() && ext(*old(a), *final(a)) && final(facts)@ == old(facts)@
            &&& mt_in(final(a).ns@, t)
            &&& mt_right(*x.m, *x.pol, *b, bb as nat, old(a).ns@, old(facts)@, f, final(a).ns@, t, first)
        },
    decreases fuel, 1nat, MT::End(ML::Dead), 0nat,
{
    hide(mt_right);
    hide(mt_in);
    hide(sframe);
    let ghost (a0, f0, fs0) = (*a, f, facts@);
    let f = settle_sf(a, facts, f);
    let ghost f1 = f;
    if fuel > 0 {
        if let Some(c) = turns_on(a, b, bb, &f) {
            if !cmp_node(a, c) { return None; }
            let n = facts.len();
            let g = sf_clone(&f);
            add_fact(a, facts, c, 1);
            let ghost (g1, k1) = (facts@, g);
            let t1 = match mt(x, bi, b, stops, a, facts, g, bb, first, fuel - 1) { Some(t) => t, None => return None };
            facts.truncate(n);
            let ghost a2 = *a;
            proof {
                assert(facts@ =~= fs0);
                lemma_same_frame(*x.m, *x.pol, *b, bb as nat, a0.ns@, g1, f1, k1, a2.ns@, t1, first);
                lemma_facts_ext(a0, a2, fs0);
                lemma_sframe_ext(a0, a2, f1);
                lemma_ext(a0, a2);
            }
            let g = sf_clone(&f);
            add_fact(a, facts, c, 0);
            let ghost (g2, k2) = (facts@, g);
            let left = spent(fuel - 1, &t1);
            let t2 = match mt(x, bi, b, stops, a, facts, g, bb, first, left) { Some(t) => t, None => return None };
            facts.truncate(n);
            let (b1, b2) = (Box::new(t1), Box::new(t2));
            let t = MT::If(c, b1, b2);
            proof {
                assert(facts@ =~= fs0);
                let a3 = *a;
                lemma_same_frame(*x.m, *x.pol, *b, bb as nat, a2.ns@, g2, f1, k2, a3.ns@, t2, first);
                lemma_ext_trans(a0, a2, a3);
                lemma_mt_ext(a2, a3, t1);
                assert(a3.ns@[c as int] == a0.ns@[c as int]);
                lemma_if_in(a3.ns@, c, b1, b2);
                lemma_forked(*x.m, *x.pol, *b, bb as nat, a0, a2, a3, fs0, g1, g2, f1, c, t1, t2, t, first);
                lemma_settled(*x.m, *x.pol, *b, bb as nat, a0.ns@, fs0, f0, f1, a3.ns@, t, first);
            }
            return Some(t);
        }
    }
    let t = match mt_at(x, bi, b, stops, a, facts, f, bb, first, fuel) { Some(t) => t, None => return None };
    proof { lemma_settled(*x.m, *x.pol, *b, bb as nat, a0.ns@, fs0, f0, f1, a.ns@, t, first); }
    Some(t)
}

} // verus!
