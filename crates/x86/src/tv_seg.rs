//! One segment (docs/x86/design.md §8): the MIR paths from a cut (`mt`), and at the end of each the machine's run under that path's
//! facts (`mx`), as one tree. `seg_ok` is what the soundness proof uses of it.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::mem_run::Fix;
use crate::state::MState;
use crate::tv_cut::*;
#[cfg(verus_keep_ghost)]
use crate::tv_kont::*;
use crate::tv_leak::*;
use crate::tv_mt::*;
use crate::tv_mx::*;
use crate::tv_run::*;
#[cfg(verus_keep_ghost)]
use crate::tv_same::{lemma_same_val, rv, same};
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{Event, Frame};
#[cfg(verus_keep_ghost)]
use ctmir::policy::cpol;
#[cfg(verus_keep_ghost)]
use ctmir::sem::run_block;
use vstd::prelude::*;

verus! {

proof fn lemma_att_leaf(cx: Cx, cuts: Seq<Cut>, n0: Seq<Node>, facts: Seq<Fact>, m: MS, l: ML, n1: Seq<Node>, w: PT)
    requires mx_right(cx, cuts, n0, facts, m, l, n1, w),
    ensures att_right(cx, cuts, n0, facts, m, MT::End(l), n1, w),
{
    hide(good);
    hide(at);
    hide(todo);
    assert forall|q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, r: Rem| #[trigger] at(cx, n0, facts, m, q, z, lay, s0, s) && #[trigger] left_t(cx, n0, q, MT::End(l), r)
        implies good(cx, cuts, n0, q, n1, z, lay, s0, s, r, w) by {
        lemma_end(*cx.x.m, cpol(*cx.x.pol), *cx.b, n0, q, l, r.wt, r.fr, r.tr);
        assert(left_l(cx, n0, q, l, r));
    }
}

proof fn lemma_att_ev(cx: Cx, cuts: Seq<Cut>, a0: Arena, facts: Seq<Fact>, m: MS, e: SE, t: Box<MT>, a1: Arena, w: Box<PT>)
    requires att_right(cx, cuts, a0.ns@, facts, m, *t, a1.ns@, *w), ext(a0, a1), e.a < a0.ns@.len(), e.b < a0.ns@.len(),
    ensures att_right(cx, cuts, a0.ns@, facts, m, MT::Ev(e, t), a1.ns@, PT::Ev(e, w)),
{
    hide(ends);
    hide(at);
    hide(tdone);
    hide(rows_ok);
    assert forall|q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, r: Rem| #[trigger] at(cx, a0.ns@, facts, m, q, z, lay, s0, s) && #[trigger] left_t(cx, a0.ns@, q, MT::Ev(e, t), r)
        implies good(cx, cuts, a0.ns@, q, a1.ns@, z, lay, s0, s, r, PT::Ev(e, w)) by {
        lemma_ev(*cx.x.m, cpol(*cx.x.pol), *cx.b, a0.ns@, q, e, t, r.wt, r.fr, r.tr);
        let r1 = past(r, 1);
        assert(left_t(cx, a0.ns@, q, *t, r1));
        let q2 = choose|q2: Rho| #[trigger] same(a0.ns@, q, q2) && ends(cx, cuts, a1.ns@, q2, z, lay, s0, s, r1, *w);
        lemma_same_val(a0.ns@, q, q2, e.a);
        lemma_same_val(a0.ns@, q, q2, e.b);
        lemma_ext_val(a0, a1, q2, e.a);
        lemma_ext_val(a0, a1, q2, e.b);
        assert(sev(a1.ns@, q2, e) == sev(a0.ns@, q, e));
        lemma_ends_ev(cx, cuts, a1.ns@, q2, z, lay, s0, s, r, e, w);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_att_if(cx: Cx, cuts: Seq<Cut>, a0: Arena, a1: Arena, a2: Arena, facts: Seq<Fact>, g1: Seq<Fact>, g2: Seq<Fact>, m: MS, c: usize, t1: Box<MT>, t2: Box<MT>, w1: Box<PT>, w2: Box<PT>)
    requires
        ext(a0, a1), ext(a1, a2), facts_in(a0.ns@, facts), ms_in(a0.ns@, cx.stk, m), c < a0.ns@.len(),
        forall|q: Rho| #[trigger] val(a0.ns@, q, c) <= 1,
        mt_in(a0.ns@, *t2), pt_in(a1.ns@, *w1),
        with_fact(a0.ns@, facts, c, 1, g1), with_fact(a1.ns@, facts, c, 0, g2),
        att_right(cx, cuts, a0.ns@, g1, m, *t1, a1.ns@, *w1), att_right(cx, cuts, a1.ns@, g2, m, *t2, a2.ns@, *w2),
    ensures att_right(cx, cuts, a0.ns@, facts, m, MT::If(c, t1, t2), a2.ns@, PT::If(c, w1, w2)),
{
    hide(good);
    hide(fixed);
    hide(msim);
    hide(rows_ok);
    hide(todo);
    hide(left_t);
    lemma_ext_trans(a0, a1, a2);
    let t = MT::If(c, t1, t2);
    assert forall|q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, r: Rem| #[trigger] at(cx, a0.ns@, facts, m, q, z, lay, s0, s) && #[trigger] left_t(cx, a0.ns@, q, t, r)
        implies good(cx, cuts, a0.ns@, q, a2.ns@, z, lay, s0, s, r, PT::If(c, w1, w2)) by {
        lemma_ext_val(a0, a1, q, c);
        assert(val(a0.ns@, q, c) <= 1);
        assert(left_t(cx, a0.ns@, q, if val(a0.ns@, q, c) != 0 { *t1 } else { *t2 }, r)) by { reveal(left_t); }
        if val(a0.ns@, q, c) != 0 {
            assert(facts_ok(a0.ns@, q, g1));
            assert(at(cx, a0.ns@, g1, m, q, z, lay, s0, s));
            lemma_good_ext(cx, cuts, a0.ns@, q, a1, a2, z, lay, s0, s, r, *w1);
        } else {
            lemma_at_ext(cx, a0, a1, facts, m, q, z, lay, s0, s);
            assert(facts_ok(a1.ns@, q, g2));
            assert(at(cx, a1.ns@, g2, m, q, z, lay, s0, s));
            lemma_left_t_ext(cx, a0, a1, q, *t2, r);
            lemma_good_back(cx, cuts, a0, a1, q, a2.ns@, z, lay, s0, s, r, *w2);
        }
        lemma_good_if(cx, cuts, a0, q, a2, z, lay, s0, s, r, c, w1, w2);
    }
}

/// Bounds the steps, and the case splits and calls, on one path.
pub const X_FUEL: u64 = 4000;

/// Runs the machine from `m` along each path of `t`.
#[verifier::spinoff_prover]
pub fn attach(cx: &Cx, cuts: &Vec<Cut>, a: &mut Arena, facts: &mut Vec<Fact>, m: &MS, t: &MT, fuel: u64) -> (r: Option<PT>)
    requires cx_ok(*cx), old(a).wf(), ms_in(old(a).ns@, cx.stk, *m), mt_in(old(a).ns@, *t), facts_in(old(a).ns@, old(facts)@), cuts_in(cuts@, cx.stk),
    ensures
        r matches Some(w) ==> {
            &&& final(a).wf() && ext(*old(a), *final(a)) && pt_in(final(a).ns@, w) && final(facts)@ == old(facts)@
            &&& att_right(*cx, cuts@, old(a).ns@, old(facts)@, *m, *t, final(a).ns@, w)
        },
    decreases fuel, 1int, t,
{
    hide(att_right);
    hide(cx_ok);
    hide(mx_right);
    hide(is_cmp);
    let ghost (a0, f0) = (*a, facts@);
    if a.ns.len() > MAX_TERMS { return None; }
    match t {
        MT::Ev(e, x) => {
            let w = match attach(cx, cuts, a, facts, m, &**x, fuel) { Some(w) => w, None => return None };
            let b = Box::new(w);
            let r = PT::Ev(*e, b);
            proof { lemma_att_ev(*cx, cuts@, a0, f0, *m, *e, *x, *a, b); assert(pt_in(a.ns@, *b)); }
            Some(r)
        },
        MT::If(c, x, y) => {
            let c = *c;
            let is = cmp_node(a, c);
            proof { assert(is); }
            let n = facts.len();
            add_fact(a, facts, c, 1);
            let ghost g1 = facts@;
            let w1 = match attach(cx, cuts, a, facts, m, &**x, fuel) { Some(w) => w, None => return None };
            facts.truncate(n);
            let ghost a1 = *a;
            proof { assert(facts@ =~= f0); lemma_facts_ext(a0, a1, f0); lemma_ms_ext(a0, a1, cx.stk, *m); lemma_mt_ext(a0, a1, **y); }
            add_fact(a, facts, c, 0);
            let ghost g2 = facts@;
            let w2 = match attach(cx, cuts, a, facts, m, &**y, fuel) { Some(w) => w, None => return None };
            facts.truncate(n);
            let (b1, b2) = (Box::new(w1), Box::new(w2));
            let r = PT::If(c, b1, b2);
            proof {
                assert(facts@ =~= f0);
                lemma_ext_trans(a0, a1, *a);
                lemma_pt_ext(a1, *a, cx.gh@.ps, *b1);
                lemma_att_if(*cx, cuts@, a0, a1, *a, f0, g1, g2, *m, c, *x, *y, b1, b2);
                assert(pt_in(a.ns@, *b1) && pt_in(a.ns@, *b2));
            }
            Some(r)
        },
        MT::End(ML::Dead) => {
            proof {
                assert(att_right(*cx, cuts@, a0.ns@, f0, *m, *t, a0.ns@, PT::Dead)) by { reveal(att_right); }
                lemma_ext(a0, a0);
            }
            Some(PT::Dead)
        },
        MT::End(l) => {
            let w = match mx(cx, cuts, a, facts, ms_clone(m, m.pc), l, fuel) { Some(w) => w, None => return None };
            proof { crate::tv_case::lemma_ms_same(a0.ns@, *cx, cuts@, f0, *m, *l, a.ns@, w); lemma_att_leaf(*cx, cuts@, a0.ns@, f0, *m, *l, a.ns@, w); }
            Some(w)
        },
    }
}

// ---- a cut's segment ----

/// The MIR run from cut `c` under `q`, with `n` fuel.
pub open spec fn from_cut(cx: Cx, c: Cut, q: Rho, n: nat, fr: Frame, tr: Seq<Event>) -> bool {
    ran(*cx.x.m, cpol(*cx.x.pol), *cx.b, c.bb as nat, sframe(c.a.ns@, q, c.f), n, fr, tr)
}

/// **What a checked segment gives**: from any state at cut `c` whose MIR run completes, the machine runs along the tree `w`. The rows' claims are
/// needed for calls of less fuel.
pub open spec fn seg_ok(cx: Cx, cuts: Seq<Cut>, c: Cut, ns: Seq<Node>, w: PT) -> bool {
    forall|q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, n: nat, fr: Frame, tr: Seq<Event>|
        #[trigger] fixed(cx, q, z, lay, s0) && #[trigger] at_cut(c, q, lay, s0, sframe(c.a.ns@, q, c.f), s) && #[trigger] from_cut(cx, c, q, n, fr, tr) && rows_ok(cx, (pw(n) - 1) as nat)
        ==> good(cx, cuts, ns_of(c), q, ns, z, lay, s0, s, Rem { wt: (pw(n) - 1) as nat, fr, tr }, w)
}

/// The variables of cut `c`, which its segment's calls leave alone.
pub open spec fn ns_of(c: Cut) -> Seq<Node> { Seq::new((V_CUT + c.src@.len()) as nat, |k: int| Node::Var(k as usize)) }

#[verifier::spinoff_prover]
proof fn lemma_seg(cx: Cx, cuts: Seq<Cut>, c: Cut, a0: Arena, a1: Arena, a2: Arena, t: MT, w: PT)
    requires
        ext(c.a, a0), ext(a0, a1), ext(a1, a2), cut_in(c, cx.stk), mt_in(a1.ns@, t), pt_in(a2.ns@, w), has_vars(a0.ns@, (V_CUT + c.src@.len()) as nat),
        mt_right(*cx.x.m, *cx.x.pol, *cx.b, c.bb as nat, a0.ns@, c.facts@, c.f, a1.ns@, t, true),
        att_right(cx, cuts, a1.ns@, c.facts@, c.m, t, a2.ns@, w),
    ensures seg_ok(cx, cuts, c, a2.ns@, w),
{
    hide(run_block);
    hide(fixed);
    hide(msim);
    hide(rows_ok);
    hide(tdone);
    hide(ends);
    lemma_ext_trans(c.a, a0, a1);
    assert forall|q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, n: nat, fr: Frame, tr: Seq<Event>|
        #[trigger] fixed(cx, q, z, lay, s0) && #[trigger] at_cut(c, q, lay, s0, sframe(c.a.ns@, q, c.f), s) && #[trigger] from_cut(cx, c, q, n, fr, tr) && rows_ok(cx, (pw(n) - 1) as nat)
        implies good(cx, cuts, ns_of(c), q, a2.ns@, z, lay, s0, s, Rem { wt: (pw(n) - 1) as nat, fr, tr }, w) by {
        let r = Rem { wt: (pw(n) - 1) as nat, fr, tr };
        lemma_facts_ext(c.a, a0, c.facts@);
        lemma_facts_ext(c.a, a1, c.facts@);
        lemma_sframe_ext(c.a, a0, c.f);
        lemma_pw(0, n);
        assert(sframe(a0.ns@, q, c.f) == sframe(c.a.ns@, q, c.f));
        let o = run_block(*cx.x.m, cpol(*cx.x.pol), *cx.b, c.bb as nat, sframe(a0.ns@, q, c.f), n);
        assert(mt_ok(*cx.x.m, *cx.x.pol, *cx.b, a1.ns@, q, t, o, wt_of(n, true)));
        assert(left_t(cx, a1.ns@, q, t, r));
        assert(at(cx, c.a.ns@, c.facts@, c.m, q, z, lay, s0, s));
        lemma_at_ext(cx, c.a, a1, c.facts@, c.m, q, z, lay, s0, s);
        assert(good(cx, cuts, a1.ns@, q, a2.ns@, z, lay, s0, s, r, w));
        let q2 = choose|q2: Rho| #[trigger] same(a1.ns@, q, q2) && ends(cx, cuts, a2.ns@, q2, z, lay, s0, s, r, w);
        assert(same(ns_of(c), q, q2)) by {
            assert forall|i: int| #![trigger ns_of(c)[i]] 0 <= i < ns_of(c).len() implies (ns_of(c)[i] matches Node::Var(k) ==> rv(q2, k) == rv(q, k) && q2.cs[k] == q.cs[k]) by {
                assert(has_var(a0.ns@, i));
                let j = choose|j: int| 0 <= j < a0.ns@.len() && #[trigger] a0.ns@[j] == Node::Var(i as usize);
                assert(a1.ns@[j] == a0.ns@[j]);
            }
        }
    }
}

pub open spec fn has_vars(ns: Seq<Node>, n: nat) -> bool { forall|k: int| 0 <= k < n ==> #[trigger] has_var(ns, k) }

pub open spec fn has_var(ns: Seq<Node>, k: int) -> bool { exists|j: int| 0 <= j < ns.len() && #[trigger] ns[j] == Node::Var(k as usize) }

/// The arena with a term for every variable of the cut.
fn add_vars(a: &mut Arena, n: usize)
    requires old(a).wf(),
    ensures final(a).wf(), ext(*old(a), *final(a)), has_vars(final(a).ns@, n as nat),
{
    let ghost a0 = *a;
    let mut k: usize = 0;
    while k < n
        invariant k <= n, a.wf(), ext(a0, *a), has_vars(a.ns@, k as nat),
        decreases n - k,
    {
        let ghost a1 = *a;
        let r = intern(a, Node::Var(k));
        proof {
            lemma_ext_trans(a0, a1, *a);
            assert forall|i: int| 0 <= i < k + 1 implies #[trigger] has_var(a.ns@, i) by {
                if i < k {
                    assert(has_var(a1.ns@, i));
                    let j = choose|j: int| 0 <= j < a1.ns@.len() && #[trigger] a1.ns@[j] == Node::Var(i as usize);
                    assert(a.ns@[j] == a1.ns@[j]);
                } else { assert(a.ns@[r as int] == Node::Var(k)); }
            }
        }
        k += 1;
    }
}

pub fn arena_clone(a: &Arena) -> (r: Arena)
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
pub fn segment(cx: &Cx, cuts: &Vec<Cut>, c: usize) -> (r: Option<(Arena, PT)>)
    requires cx_ok(*cx), c < cuts@.len(), cuts_in(cuts@, cx.stk),
    ensures r matches Some((a, w)) ==> ext(cuts@[c as int].a, a) && seg_ok(*cx, cuts@, cuts@[c as int], a.ns@, w),
{
    hide(seg_ok);
    hide(mt_right);
    hide(att_right);
    let cu = &cuts[c];
    proof { assert(cut_in(cuts@[c as int], cx.stk)); }
    let mut a = arena_clone(&cu.a);
    if cu.src.len() > MAX_TERMS { return None; }
    add_vars(&mut a, V_CUT + cu.src.len());
    let mut facts: Vec<Fact> = facts_clone(&cu.facts);
    let f = sf_clone(&cu.f);
    let ghost a0 = a;
    proof { lemma_sframe_ext(cu.a, a0, cu.f); lemma_facts_ext(cu.a, a0, cu.facts@); assert(sf_in(a.ns@, f)); }
    let t = match mt(cx.x, cx.bi, cx.b, cx.stops, &mut a, &mut facts, f, cu.bb, true, M_FUEL) { Some(t) => t, None => return None };
    let ghost a1 = a;
    proof { lemma_ext_trans(cu.a, a0, a1); lemma_ms_ext(cu.a, a1, cx.stk, cu.m); lemma_facts_ext(cu.a, a1, cu.facts@); }
    let w = match attach(cx, cuts, &mut a, &mut facts, &cu.m, &t, X_FUEL) { Some(w) => w, None => return None };
    proof {
        lemma_same_frame(*cx.x.m, *cx.x.pol, *cx.b, cu.bb as nat, a0.ns@, cu.facts@, cu.f, f, a1.ns@, t, true);
        lemma_ext_trans(cu.a, a1, a);
        lemma_seg(*cx, cuts@, *cu, a0, a1, a, t, w);
    }
    Some((a, w))
}

pub fn facts_clone(fs: &Vec<Fact>) -> (r: Vec<Fact>)
    ensures r@ == fs@,
{
    let mut r: Vec<Fact> = Vec::new();
    let mut k: usize = 0;
    while k < fs.len()
        invariant k <= fs@.len(), r@ =~= fs@.take(k as int),
        decreases fs@.len() - k,
    {
        r.push(fs[k]);
        k += 1;
    }
    r
}

} // verus!
