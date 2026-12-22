//! One segment (docs/x86/design.md §8): the MIR paths from a cut (`mt`), and at the end of each the machine's run under that path's
//! facts (`mx`), as one tree. `seg_ok` is what the soundness proof uses of it.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::mem_run::{goes, Fix};
use crate::state::{Leak, MState};
use crate::tv_cut::*;
use crate::tv_leak::*;
use crate::tv_mir_val::sv_clone_vec;
use crate::tv_mt::*;
use crate::tv_mx::*;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{Event, Frame};
#[cfg(verus_keep_ghost)]
use ctmir::eval_tab::tabs_ok;
use ctmir::mir::*;
use ctmir::policy::Policy;
#[cfg(verus_keep_ghost)]
use ctmir::policy::cpol;
#[cfg(verus_keep_ghost)]
use ctmir::sem::{run_block, Out};
use vstd::prelude::*;

verus! {

/// The events and the machine part of `q`'s path.
pub open spec fn pleaf(ns: Seq<Node>, q: Rho, w: PT) -> (Seq<Event>, Option<XT>)
    decreases w,
{
    match w {
        PT::Ev(e, x) => { let r = pleaf(ns, q, *x); (seq![sev(ns, q, e)] + r.0, r.1) },
        PT::If(i, x, y) => if val(ns, q, i) != 0 { pleaf(ns, q, *x) } else { pleaf(ns, q, *y) },
        PT::X(x) => (seq![], Some(x)),
        PT::Dead => (seq![], None),
    }
}

proof fn lemma_pleaf(ns: Seq<Node>, q: Rho, w: PT)
    ensures
        pend(ns, q, w).0 == pleaf(ns, q, w).0,
        pleaf(ns, q, w).1 matches Some(x) ==> pend(ns, q, w).1 == xend(ns, q, x).0 && pend(ns, q, w).2 == xend(ns, q, x).1,
    decreases w,
{
    match w {
        PT::Ev(e, x) => lemma_pleaf(ns, q, *x),
        PT::If(i, x, y) => { lemma_pleaf(ns, q, *x); lemma_pleaf(ns, q, *y); },
        _ => {},
    }
}

pub open spec fn pt_in(ns: Seq<Node>, w: PT) -> bool
    decreases w,
{
    match w {
        PT::Ev(e, x) => e.a < ns.len() && e.b < ns.len() && pt_in(ns, *x),
        PT::If(i, x, y) => i < ns.len() && pt_in(ns, *x) && pt_in(ns, *y),
        PT::X(x) => xt_in(ns, x),
        PT::Dead => true,
    }
}

proof fn lemma_pleaf_ext(a: Arena, b: Arena, q: Rho, w: PT)
    requires ext(a, b), pt_in(a.ns@, w),
    ensures pt_in(b.ns@, w), pleaf(b.ns@, q, w) == pleaf(a.ns@, q, w), pleaf(a.ns@, q, w).1 matches Some(x) ==> xt_in(a.ns@, x),
    decreases w,
{
    match w {
        PT::Ev(e, x) => { lemma_pleaf_ext(a, b, q, *x); lemma_ext_val(a, b, q, e.a); lemma_ext_val(a, b, q, e.b); },
        PT::If(i, x, y) => { lemma_ext_val(a, b, q, i); lemma_pleaf_ext(a, b, q, *x); lemma_pleaf_ext(a, b, q, *y); },
        PT::X(x) => lemma_xt_ext(a, b, x),
        PT::Dead => {},
    }
}

/// The machine part `w` runs from `s` to where the MIR path's end `l` is.
pub open spec fn meets(z: Fix, cx: Cx, cuts: Seq<Cut>, ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, l: ML, w: Option<XT>, s: MState) -> bool {
    match l {
        ML::Dead => true,
        ML::Ret(g) => w matches Some(x) && lands(z, cx, cuts, ns, q, lay, s0, g, None, x, s),
        ML::At(bb, g) => w matches Some(x) && lands(z, cx, cuts, ns, q, lay, s0, g, Some(bb), x, s),
    }
}

/// `w` is `t` with the machine's part, run from `m`, at each end.
pub open spec fn att_right(cx: Cx, cuts: Seq<Cut>, n0: Seq<Node>, facts: Seq<Fact>, m: MS, t: MT, n1: Seq<Node>, w: PT) -> bool {
    forall|q: Rho, z: Fix, lay: Layout, s0: MState, s: MState| #[trigger] fixed(cx, z, lay, s0) && facts_ok(n0, q, facts) && #[trigger] msim(n0, q, lay, s0, m, s)
        ==> pleaf(n1, q, w).0 == mend(n1, q, t).0 && meets(z, cx, cuts, n1, q, lay, s0, mend(n1, q, t).1, pleaf(n1, q, w).1, s)
}

proof fn lemma_meets_ext(a: Arena, b: Arena, z: Fix, cx: Cx, cuts: Seq<Cut>, q: Rho, lay: Layout, s0: MState, t: MT, w: PT, s: MState)
    requires ext(a, b), mt_in(a.ns@, t), pt_in(a.ns@, w), pleaf(a.ns@, q, w).0 == mend(a.ns@, q, t).0,
        meets(z, cx, cuts, a.ns@, q, lay, s0, mend(a.ns@, q, t).1, pleaf(a.ns@, q, w).1, s),
    ensures pleaf(b.ns@, q, w).0 == mend(b.ns@, q, t).0, meets(z, cx, cuts, b.ns@, q, lay, s0, mend(b.ns@, q, t).1, pleaf(b.ns@, q, w).1, s),
{
    hide(lands);
    lemma_pleaf_ext(a, b, q, w);
    lemma_mt_ext(a, b, t);
    assert(mend(b.ns@, q, t) == mend(a.ns@, q, t));
    match mend(a.ns@, q, t).1 {
        ML::Ret(g) => lemma_lands_ext(a, b, z, cx, cuts, q, lay, s0, g, None, pleaf(a.ns@, q, w).1->Some_0, s),
        ML::At(bb, g) => lemma_lands_ext(a, b, z, cx, cuts, q, lay, s0, g, Some(bb), pleaf(a.ns@, q, w).1->Some_0, s),
        ML::Dead => {},
    }
}

/// From `m` over the smaller arena, and to a larger.
proof fn lemma_att_ext(cx: Cx, cuts: Seq<Cut>, a0: Arena, a1: Arena, a2: Arena, a3: Arena, facts: Seq<Fact>, m: MS, t: MT, w: PT)
    requires
        ext(a0, a1), ext(a2, a3), facts_in(a0.ns@, facts), ms_in(a0.ns@, cx.stk, m), mt_in(a2.ns@, t), pt_in(a2.ns@, w),
        att_right(cx, cuts, a1.ns@, facts, m, t, a2.ns@, w),
    ensures att_right(cx, cuts, a0.ns@, facts, m, t, a3.ns@, w),
{
    hide(meets);
    lemma_facts_ext(a0, a1, facts);
    assert forall|q: Rho, z: Fix, lay: Layout, s0: MState, s: MState| #[trigger] fixed(cx, z, lay, s0) && facts_ok(a0.ns@, q, facts) && #[trigger] msim(a0.ns@, q, lay, s0, m, s)
        implies pleaf(a3.ns@, q, w).0 == mend(a3.ns@, q, t).0 && meets(z, cx, cuts, a3.ns@, q, lay, s0, mend(a3.ns@, q, t).1, pleaf(a3.ns@, q, w).1, s) by {
        lemma_mrel_ext(a0, a1, cx.stk, m, q, lay, s0, s);
        assert(msim(a1.ns@, q, lay, s0, m, s));
        assert(facts_ok(a1.ns@, q, facts));
        lemma_meets_ext(a2, a3, z, cx, cuts, q, lay, s0, t, w, s);
    }
}

proof fn lemma_att_leaf(cx: Cx, cuts: Seq<Cut>, n0: Seq<Node>, facts: Seq<Fact>, m: MS, g: SF, at: Option<usize>, t: MT, n1: Seq<Node>, x: XT)
    requires mx_right(cx, cuts, n0, facts, m, g, at, n1, x), t == (match at { Some(bb) => MT::At(bb, g), None => MT::Ret(g) }),
    ensures att_right(cx, cuts, n0, facts, m, t, n1, PT::X(x)),
{
    hide(lands);
}

proof fn lemma_att_ev(cx: Cx, cuts: Seq<Cut>, n0: Seq<Node>, facts: Seq<Fact>, m: MS, e: SE, t: Box<MT>, n1: Seq<Node>, w: Box<PT>)
    requires att_right(cx, cuts, n0, facts, m, *t, n1, *w),
    ensures att_right(cx, cuts, n0, facts, m, MT::Ev(e, t), n1, PT::Ev(e, w)),
{
    hide(meets);
}

proof fn lemma_att_if(cx: Cx, cuts: Seq<Cut>, a0: Arena, a1: Arena, a2: Arena, facts: Seq<Fact>, g1: Seq<Fact>, g2: Seq<Fact>, m: MS, c: usize, t1: Box<MT>, t2: Box<MT>, w1: Box<PT>, w2: Box<PT>)
    requires
        ext(a0, a1), ext(a1, a2), facts_in(a0.ns@, facts), ms_in(a0.ns@, cx.stk, m), c < a0.ns@.len(), is_cmp(a0.ns@[c as int]),
        forall|q: Rho| #[trigger] val(a0.ns@, q, c) <= 1,
        mt_in(a0.ns@, *t1), pt_in(a1.ns@, *w1),
        with_fact(a0.ns@, facts, c, 1, g1), with_fact(a1.ns@, facts, c, 0, g2),
        att_right(cx, cuts, a0.ns@, g1, m, *t1, a1.ns@, *w1), att_right(cx, cuts, a1.ns@, g2, m, *t2, a2.ns@, *w2),
    ensures att_right(cx, cuts, a0.ns@, facts, m, MT::If(c, t1, t2), a2.ns@, PT::If(c, w1, w2)),
{
    hide(meets);
    lemma_facts_ext(a0, a1, facts);
    lemma_ext_trans(a0, a1, a2);
    lemma_mt_ext(a0, a1, *t1);
    let (t, w) = (MT::If(c, t1, t2), PT::If(c, w1, w2));
    assert forall|q: Rho, z: Fix, lay: Layout, s0: MState, s: MState| #[trigger] fixed(cx, z, lay, s0) && facts_ok(a0.ns@, q, facts) && #[trigger] msim(a0.ns@, q, lay, s0, m, s)
        implies pleaf(a2.ns@, q, w).0 == mend(a2.ns@, q, t).0 && meets(z, cx, cuts, a2.ns@, q, lay, s0, mend(a2.ns@, q, t).1, pleaf(a2.ns@, q, w).1, s) by {
        lemma_ext_val(a0, a1, q, c);
        lemma_ext_val(a0, a2, q, c);
        assert(val(a0.ns@, q, c) <= 1);
        if val(a0.ns@, q, c) != 0 {
            assert(facts_ok(a0.ns@, q, g1));
            lemma_meets_ext(a1, a2, z, cx, cuts, q, lay, s0, *t1, *w1, s);
        } else {
            lemma_mrel_ext(a0, a1, cx.stk, m, q, lay, s0, s);
            assert(msim(a1.ns@, q, lay, s0, m, s));
            assert(facts_ok(a1.ns@, q, facts));
            assert(facts_ok(a1.ns@, q, g2));
        }
    }
}

pub const X_FUEL: u64 = 4000;

/// Runs the machine from `m` along each path of `t`.
#[verifier::spinoff_prover]
pub fn attach(cx: &Cx, cuts: &Vec<Cut>, a: &mut Arena, facts: &mut Vec<Fact>, m: &MS, t: &MT) -> (r: Option<PT>)
    requires old(a).wf(), ms_in(old(a).ns@, cx.stk, *m), mt_in(old(a).ns@, *t), facts_in(old(a).ns@, old(facts)@), cuts_in(cuts@, cx.stk),
    ensures
        r matches Some(w) ==> {
            &&& final(a).wf() && ext(*old(a), *final(a)) && pt_in(final(a).ns@, w) && final(facts)@ == old(facts)@
            &&& att_right(*cx, cuts@, old(a).ns@, old(facts)@, *m, *t, final(a).ns@, w)
        },
    decreases t,
{
    hide(att_right);
    hide(mx_right);
    hide(is_cmp);
    let ghost (a0, f0) = (*a, facts@);
    if a.ns.len() > MAX_TERMS { return None; }
    match t {
        MT::Ev(e, x) => {
            let w = match attach(cx, cuts, a, facts, m, &**x) { Some(w) => w, None => return None };
            let b = Box::new(w);
            let r = PT::Ev(*e, b);
            proof { lemma_att_ev(*cx, cuts@, a0.ns@, f0, *m, *e, *x, a.ns@, b); assert(pt_in(a.ns@, *b)); }
            Some(r)
        },
        MT::If(c, x, y) => {
            let c = *c;
            let is = cmp_node(a, c);
            proof { assert(is); }
            let n = facts.len();
            add_fact(a, facts, c, 1);
            let ghost g1 = facts@;
            let w1 = match attach(cx, cuts, a, facts, m, &**x) { Some(w) => w, None => return None };
            facts.truncate(n);
            let ghost a1 = *a;
            proof { assert(facts@ =~= f0); lemma_facts_ext(a0, a1, f0); lemma_ms_ext(a0, a1, cx.stk, *m); lemma_mt_ext(a0, a1, **y); }
            add_fact(a, facts, c, 0);
            let ghost g2 = facts@;
            let w2 = match attach(cx, cuts, a, facts, m, &**y) { Some(w) => w, None => return None };
            facts.truncate(n);
            let (b1, b2) = (Box::new(w1), Box::new(w2));
            let r = PT::If(c, b1, b2);
            proof {
                assert(facts@ =~= f0);
                lemma_ext_trans(a0, a1, *a);
                lemma_pleaf_ext(a1, *a, Rho { vars: seq![], mem: Map::empty(), vals: seq![] }, *b1);
                lemma_att_if(*cx, cuts@, a0, a1, *a, f0, g1, g2, *m, c, *x, *y, b1, b2);
                assert(pt_in(a.ns@, *b1) && pt_in(a.ns@, *b2));
            }
            Some(r)
        },
        MT::Ret(g) => {
            let x = match mx(cx, cuts, a, facts, ms_clone(m, m.pc), g, None, X_FUEL) { Some(x) => x, None => return None };
            proof { lemma_same_ms(*cx, cuts@, a0.ns@, f0, *m, *g, None, a.ns@, x); lemma_att_leaf(*cx, cuts@, a0.ns@, f0, *m, *g, None, *t, a.ns@, x); }
            Some(PT::X(x))
        },
        MT::At(bb, g) => {
            let x = match mx(cx, cuts, a, facts, ms_clone(m, m.pc), g, Some(*bb), X_FUEL) { Some(x) => x, None => return None };
            proof { lemma_same_ms(*cx, cuts@, a0.ns@, f0, *m, *g, Some(*bb), a.ns@, x); lemma_att_leaf(*cx, cuts@, a0.ns@, f0, *m, *g, Some(*bb), *t, a.ns@, x); }
            Some(PT::X(x))
        },
        MT::Dead => { proof { lemma_att_dead(*cx, cuts@, a0.ns@, f0, *m); } Some(PT::Dead) },
    }
}

proof fn lemma_att_dead(cx: Cx, cuts: Seq<Cut>, ns: Seq<Node>, facts: Seq<Fact>, m: MS)
    ensures att_right(cx, cuts, ns, facts, m, MT::Dead, ns, PT::Dead),
{
}

pub open spec fn ms_same(m: MS, r: MS) -> bool { r.g@ == m.g@ && r.fl == m.fl && r.stk@ == m.stk@ && r.pc == m.pc }

proof fn lemma_same_ms(cx: Cx, cuts: Seq<Cut>, n0: Seq<Node>, facts: Seq<Fact>, m: MS, g: SF, at: Option<usize>, n1: Seq<Node>, x: XT)
    requires exists|r: MS| ms_same(m, r) && #[trigger] mx_right(cx, cuts, n0, facts, r, g, at, n1, x),
    ensures mx_right(cx, cuts, n0, facts, m, g, at, n1, x),
{
    hide(lands);
    let r = choose|r: MS| ms_same(m, r) && #[trigger] mx_right(cx, cuts, n0, facts, r, g, at, n1, x);
    assert forall|q: Rho, z: Fix, lay: Layout, s0: MState, s: MState| #[trigger] fixed(cx, z, lay, s0) && facts_ok(n0, q, facts) && #[trigger] msim(n0, q, lay, s0, m, s)
        implies lands(z, cx, cuts, n1, q, lay, s0, g, at, x, s) by { assert(msim(n0, q, lay, s0, r, s)); }
}

// ---- a cut's segment ----

/// What a run of the MIR that completes in `fr` with the trace `tr`, and the machine from `s`, do until the next cut or the return: the events
/// `ev`, the leaks `ls`, the end `en`.
pub open spec fn seg_end(z: Fix, cx: Cx, m: MirCrate, pol: Policy, b: Body, cuts: Seq<Cut>, q: Rho, ns: Seq<Node>, lay: Layout, s0: MState, s: MState, fuel: nat,
    fr: Frame, tr: Seq<Event>, ev: Seq<Event>, ls: Seq<Leak>, en: XE) -> bool {
    exists|s2: MState, n: nat| #[trigger] goes(z, s, s2, ls, n) && match en {
        XE::End => tr == ev && at_ret(cx.rk, fr, lay, s0, s2),
        XE::Goto(c, ids) => c < cuts.len() && goes_next(m, pol, b, cuts[c as int], q, ns, lay, s0, s2, fuel, fr, tr, ev, ids),
        XE::Dead => false,
    }
}

/// The run goes on from cut `c` with less fuel, its variables the terms `ids`.
pub open spec fn goes_next(m: MirCrate, pol: Policy, b: Body, c: Cut, q: Rho, ns: Seq<Node>, lay: Layout, s0: MState, s2: MState, fuel: nat, fr: Frame, tr: Seq<Event>, ev: Seq<Event>, ids: Seq<usize>) -> bool {
    exists|q2: Rho, f2: nat, g2: Frame| q2.vars == next_vars(ns, q, ids) && #[trigger] next_seg(m, pol, b, c, q2, lay, s0, s2, fuel, fr, tr, ev, f2, g2)
}

pub open spec fn next_seg(m: MirCrate, pol: Policy, b: Body, c: Cut, q2: Rho, lay: Layout, s0: MState, s2: MState, fuel: nat, fr: Frame, tr: Seq<Event>, ev: Seq<Event>, f2: nat, g2: Frame) -> bool {
    f2 < fuel && at_cut(c, q2, lay, s0, g2, s2) && (run_block(m, cpol(pol), b, c.bb as nat, g2, f2) matches Out::Done(fr2, t2, _) && fr2 == fr && tr == ev + t2)
}

/// **What a checked segment gives**: from any state at cut `c` whose MIR run completes, the machine runs along the tree `w`.
pub open spec fn seg_ok(m: MirCrate, pol: Policy, b: Body, cx: Cx, cuts: Seq<Cut>, c: Cut, ns: Seq<Node>, w: PT) -> bool {
    forall|q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, fuel: nat|
        #[trigger] fixed(cx, z, lay, s0) && #[trigger] at_cut(c, q, lay, s0, sframe(c.a.ns@, q, c.f), s)
            && #[trigger] run_block(m, cpol(pol), b, c.bb as nat, sframe(c.a.ns@, q, c.f), fuel) is Done
        ==> {
            let o = run_block(m, cpol(pol), b, c.bb as nat, sframe(c.a.ns@, q, c.f), fuel);
            let p = pend(ns, q, w);
            seg_end(z, cx, m, pol, b, cuts, q, ns, lay, s0, s, fuel, o->Done_0, o->Done_1, p.0, p.1, p.2)
        }
}

proof fn lemma_seg(m: MirCrate, pol: Policy, b: Body, cx: Cx, cuts: Seq<Cut>, c: Cut, a1: Arena, a2: Arena, t: MT, w: PT)
    requires
        ext(c.a, a1), ext(a1, a2), cut_in(c, cx.stk), mt_in(a1.ns@, t), pt_in(a2.ns@, w),
        mt_right(m, pol, b, c.bb as nat, c.a.ns@, c.facts@, c.f, a1.ns@, t, true),
        att_right(cx, cuts, a1.ns@, c.facts@, c.m, t, a2.ns@, w),
    ensures seg_ok(m, pol, b, cx, cuts, c, a2.ns@, w),
{
    hide(run_block);
    hide(fixed);
    hide(msim);
    let a0 = c.a;
    lemma_facts_ext(a0, a1, c.facts@);
    lemma_mt_ext(a1, a2, t);
    assert forall|q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, fuel: nat|
        #[trigger] fixed(cx, z, lay, s0) && #[trigger] at_cut(c, q, lay, s0, sframe(c.a.ns@, q, c.f), s)
            && #[trigger] run_block(m, cpol(pol), b, c.bb as nat, sframe(c.a.ns@, q, c.f), fuel) is Done
        implies {
            let o = run_block(m, cpol(pol), b, c.bb as nat, sframe(c.a.ns@, q, c.f), fuel);
            let p = pend(a2.ns@, q, w);
            seg_end(z, cx, m, pol, b, cuts, q, a2.ns@, lay, s0, s, fuel, o->Done_0, o->Done_1, p.0, p.1, p.2)
        } by {
        let o = run_block(m, cpol(pol), b, c.bb as nat, sframe(a0.ns@, q, c.f), fuel);
        lemma_seg1(m, pol, b, cx, cuts, c, a1, a2, t, w, q, z, lay, s0, s, fuel, o->Done_0, o->Done_1, o->Done_2);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_seg1(m: MirCrate, pol: Policy, b: Body, cx: Cx, cuts: Seq<Cut>, c: Cut, a1: Arena, a2: Arena, t: MT, w: PT,
    q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, fuel: nat, fr: Frame, tr: Seq<Event>, n: nat)
    requires
        ext(c.a, a1), ext(a1, a2), cut_in(c, cx.stk), mt_in(a1.ns@, t), pt_in(a2.ns@, w),
        mt_right(m, pol, b, c.bb as nat, c.a.ns@, c.facts@, c.f, a1.ns@, t, true),
        att_right(cx, cuts, a1.ns@, c.facts@, c.m, t, a2.ns@, w),
        fixed(cx, z, lay, s0), at_cut(c, q, lay, s0, sframe(c.a.ns@, q, c.f), s),
        run_block(m, cpol(pol), b, c.bb as nat, sframe(c.a.ns@, q, c.f), fuel) == Out::Done(fr, tr, n),
    ensures seg_end(z, cx, m, pol, b, cuts, q, a2.ns@, lay, s0, s, fuel, fr, tr, pend(a2.ns@, q, w).0, pend(a2.ns@, q, w).1, pend(a2.ns@, q, w).2),
{
    hide(run_block);
    hide(fixed);
    hide(at_ret);
    hide(at_cut);
    let a0 = c.a;
    let o = run_block(m, cpol(pol), b, c.bb as nat, sframe(a0.ns@, q, c.f), fuel);
    lemma_facts_ext(a0, a1, c.facts@);
    lemma_mt_ext(a1, a2, t);
    lemma_pleaf(a2.ns@, q, w);
    assert(facts_ok(a0.ns@, q, c.facts@) && msim(a0.ns@, q, lay, s0, c.m, s)) by { reveal(at_cut); }
    lemma_mrel_ext(a0, a1, cx.stk, c.m, q, lay, s0, s);
    assert(msim(a1.ns@, q, lay, s0, c.m, s) && facts_ok(a1.ns@, q, c.facts@));
    assert(mt_ok(m, pol, b, a1.ns@, q, t, seq![], o, fuel, true));
    lemma_ok_ext(m, pol, b, a1, a2, q, t, seq![], o, fuel, true);
    let (e, l) = mend(a2.ns@, q, t);
    let p = pend(a2.ns@, q, w);
    assert(p.0 == e);
    assert(Seq::<Event>::empty() + tr =~= tr);
    let (at, g) = match l { ML::Ret(g) => (None, g), ML::At(k, g) => (Some(k), g), ML::Dead => arbitrary() };
    let x = pleaf(a2.ns@, q, w).1->Some_0;
    assert(lands(z, cx, cuts, a2.ns@, q, lay, s0, g, at, x, s));
    let (s2, k2) = choose|s2: MState, k2: nat| #[trigger] ends_at(z, cx, cuts, a2.ns@, q, lay, s0, g, at, x, s, s2, k2);
    assert(goes(z, s, s2, p.1, k2));
    match l {
        ML::Ret(_) => {},
        ML::At(k, _) => {
            let f2 = choose|f2: nat| #[trigger] passes(m, pol, b, k, sframe(a2.ns@, q, g), f2, fr, Seq::<Event>::empty() + tr, e) && f2 < fuel;
            let (c2, ids) = (p.2->Goto_0, p.2->Goto_1);
            assert(next_seg(m, pol, b, cuts[c2 as int], enter_q(a2.ns@, q, ids, g), lay, s0, s2, fuel, fr, tr, e, f2, sframe(a2.ns@, q, g)));
            assert(goes_next(m, pol, b, cuts[c2 as int], q, a2.ns@, lay, s0, s2, fuel, fr, tr, e, ids));
        },
        ML::Dead => {},
    }
}

fn arena_clone(a: &Arena) -> (r: Arena)
    requires a.wf(),
    ensures r.ns@ == a.ns@, r.wf(),
{
    let mut ns: Vec<Node> = Vec::new();
    let mut k: usize = 0;
    while k < a.ns.len()
        invariant k <= a.ns@.len(), ns@ =~= a.ns@.take(k as int),
        decreases a.ns@.len() - k,
    {
        ns.push(a.ns[k]);
        k += 1;
    }
    Arena { ns }
}

pub const M_FUEL: usize = 400;

/// The segment of cut `c`: its terms and its tree.
#[verifier::spinoff_prover]
pub fn segment(x: &Mx, b: &Body, cx: &Cx, cuts: &Vec<Cut>, c: usize) -> (r: Option<(Arena, PT)>)
    requires tabs_ok(*x.m, *x.tb), c < cuts@.len(), cuts_in(cuts@, cx.stk),
    ensures r matches Some((a, w)) ==> ext(cuts@[c as int].a, a) && seg_ok(*x.m, *x.pol, *b, *cx, cuts@, cuts@[c as int], a.ns@, w),
{
    hide(seg_ok);
    hide(mt_right);
    hide(att_right);
    let cu = &cuts[c];
    proof { assert(cut_in(cuts@[c as int], cx.stk)); }
    let mut a = arena_clone(&cu.a);
    let mut stops: Vec<usize> = Vec::new();
    let mut k: usize = 0;
    while k < cuts.len()
        invariant k <= cuts@.len(),
        decreases cuts@.len() - k,
    {
        stops.push(cuts[k].bb);
        k += 1;
    }
    let mut facts: Vec<Fact> = Vec::new();
    let mut k: usize = 0;
    while k < cu.facts.len()
        invariant k <= cu.facts@.len(), facts@ =~= cu.facts@.take(k as int),
        decreases cu.facts@.len() - k,
    {
        facts.push(cu.facts[k]);
        k += 1;
    }
    let f = sf_clone(&cu.f);
    proof { assert(facts@ =~= cu.facts@); assert(sf_in(a.ns@, f)); }
    let ghost a0 = a;
    let t = match mt(x, b, &stops, &mut a, &mut facts, f, cu.bb, true, M_FUEL) { Some(t) => t, None => return None };
    let ghost a1 = a;
    proof { lemma_ms_ext(cu.a, a1, cx.stk, cu.m); lemma_facts_ext(cu.a, a1, cu.facts@); }
    let w = match attach(cx, cuts, &mut a, &mut facts, &cu.m, &t) { Some(w) => w, None => return None };
    proof {
        lemma_same_frame(*x.m, *x.pol, *b, cu.bb as nat, a0.ns@, cu.facts@, cu.f, f, a1.ns@, t, true);
        lemma_ext_trans(cu.a, a1, a);
        lemma_seg(*x.m, *x.pol, *b, *cx, cuts@, *cu, a1, a, t, w);
    }
    Some((a, w))
}

} // verus!
