//! The MIR side of a segment (docs/x86/design.md §8): runs a body symbolically from a block to its returns and to the
//! blocks that have cuts, calls of loop-free bodies unfolded in place, and gives every path as a tree: its events, its splits
//! on switch values, and the frame it ends in.
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
use crate::tv_mir::*;
use crate::tv_mir_val::sv_clone_vec;
#[cfg(verus_keep_ghost)]
use crate::tv_mir_val::svs_same;
use crate::tv_mx::add_fact;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{Event, Frame};
use ctmir::eval_tab::Tabs;
#[cfg(verus_keep_ghost)]
use ctmir::eval_tab::tabs_ok;
use ctmir::eval_tab::t_inst_body;
use ctmir::mir::*;
use ctmir::policy::Policy;
#[cfg(verus_keep_ghost)]
use ctmir::policy::cpol;
#[cfg(verus_keep_ghost)]
use ctmir::sem::{exec_stmts, mir_run, run_block, step_term, Out, Step};
use vstd::prelude::*;

verus! {

/// An event; a split on a 0/1 term (1: left); a return in a frame; a stop at the head of a block; no run.
pub enum MT { Ev(SE, Box<MT>), If(usize, Box<MT>, Box<MT>), Ret(SF), At(usize, SF), Dead }

pub enum ML { Ret(SF), At(usize, SF), Dead }

/// The events and the end of the path `q` takes.
pub open spec fn mend(ns: Seq<Node>, q: Rho, t: MT) -> (Seq<Event>, ML)
    decreases t,
{
    match t {
        MT::Ev(e, x) => { let r = mend(ns, q, *x); (seq![sev(ns, q, e)] + r.0, r.1) },
        MT::If(i, x, y) => if val(ns, q, i) != 0 { mend(ns, q, *x) } else { mend(ns, q, *y) },
        MT::Ret(f) => (seq![], ML::Ret(f)),
        MT::At(bb, f) => (seq![], ML::At(bb, f)),
        MT::Dead => (seq![], ML::Dead),
    }
}

pub open spec fn mt_in(ns: Seq<Node>, t: MT) -> bool
    decreases t,
{
    match t {
        MT::Ev(e, x) => e.a < ns.len() && e.b < ns.len() && mt_in(ns, *x),
        MT::If(i, x, y) => i < ns.len() && is_cmp(ns[i as int]) && mt_in(ns, *x) && mt_in(ns, *y),
        MT::Ret(f) | MT::At(_, f) => sf_in(ns, f),
        MT::Dead => true,
    }
}

/// The value under `q` of where a path ends, which a larger arena does not change.
pub open spec fn ml_same(a: Seq<Node>, b: Seq<Node>, q: Rho, l: ML) -> bool {
    match l { ML::Ret(f) | ML::At(_, f) => sframe(b, q, f) == sframe(a, q, f) && sf_in(a, f) && sf_in(b, f), ML::Dead => true }
}

proof fn lemma_mend_ext(a: Arena, b: Arena, t: MT, q: Rho)
    requires ext(a, b), mt_in(a.ns@, t),
    ensures mt_in(b.ns@, t), mend(b.ns@, q, t) == mend(a.ns@, q, t), ml_same(a.ns@, b.ns@, q, mend(a.ns@, q, t).1),
    decreases t,
{
    lemma_ext(a, b);
    match t {
        MT::Ev(e, x) => lemma_mend_ext(a, b, *x, q),
        MT::If(i, x, y) => {
            assert(b.ns@[i as int] == a.ns@[i as int]);
            assert(val(b.ns@, q, i) == val(a.ns@, q, i));
            lemma_mend_ext(a, b, *x, q);
            lemma_mend_ext(a, b, *y, q);
        },
        MT::Ret(f) | MT::At(_, f) => { lemma_sframe_ext(a, b, f); assert(sframe(b.ns@, q, f) == sframe(a.ns@, q, f)); },
        MT::Dead => {},
    }
}

pub proof fn lemma_mt_ext(a: Arena, b: Arena, t: MT)
    requires ext(a, b), mt_in(a.ns@, t),
    ensures
        mt_in(b.ns@, t),
        forall|q: Rho| #[trigger] mend(b.ns@, q, t) == mend(a.ns@, q, t),
        forall|q: Rho| ml_same(a.ns@, b.ns@, q, (#[trigger] mend(a.ns@, q, t)).1),
{
    lemma_mend_ext(a, b, t, Rho { vars: seq![], mem: Map::empty(), vals: seq![] });
    assert forall|q: Rho| #[trigger] mend(b.ns@, q, t) == mend(a.ns@, q, t) by { lemma_mend_ext(a, b, t, q); }
    assert forall|q: Rho| ml_same(a.ns@, b.ns@, q, (#[trigger] mend(a.ns@, q, t)).1) by { lemma_mend_ext(a, b, t, q); }
}

/// `t` describes the outcome `o` of a run with `fuel`, whose trace so far was `pre`: a completed run ends in the frame of its
/// `Ret`, or passes block `k` of its `At(k, _)` with the frame there and no more fuel (less, if `lt`).
pub open spec fn mt_ok(m: MirCrate, pol: Policy, b: Body, ns: Seq<Node>, q: Rho, t: MT, pre: Seq<Event>, o: Out, fuel: nat, lt: bool) -> bool {
    o matches Out::Done(fr, tr, _) ==> match mend(ns, q, t) {
        (e, ML::Ret(g)) => fr == sframe(ns, q, g) && pre + tr == e,
        (e, ML::At(k, g)) => exists|f2: nat| #[trigger] passes(m, pol, b, k, sframe(ns, q, g), f2, fr, pre + tr, e) && f2 <= fuel && (lt ==> f2 < fuel),
        (_, ML::Dead) => false,
    }
}

/// The run from block `k` with `f2` completes in `fr`, and its trace after `e` is `tr`.
pub open spec fn passes(m: MirCrate, pol: Policy, b: Body, k: usize, g: Frame, f2: nat, fr: Frame, tr: Seq<Event>, e: Seq<Event>) -> bool {
    run_block(m, cpol(pol), b, k as nat, g, f2) matches Out::Done(fr2, t2, _) && fr2 == fr && tr == e + t2
}

/// **What the MIR explorer claims** of `t`, from block `bb` in the frame `f` under `facts`.
pub open spec fn mt_right(m: MirCrate, pol: Policy, b: Body, bb: nat, n0: Seq<Node>, facts: Seq<Fact>, f: SF, n1: Seq<Node>, t: MT, lt: bool) -> bool {
    forall|q: Rho, fuel: nat| facts_ok(n0, q, facts) ==>
        mt_ok(m, pol, b, n1, q, t, seq![], #[trigger] run_block(m, cpol(pol), b, bb, sframe(n0, q, f), fuel), fuel, lt)
}

pub fn sf_clone(f: &SF) -> (r: SF)
    ensures forall|ns: Seq<Node>, q: Rho| #[trigger] sframe(ns, q, r) == sframe(ns, q, *f), forall|ns: Seq<Node>| sf_in(ns, *f) ==> #[trigger] sf_in(ns, r),
{
    let r = SF { locals: sv_clone_vec(&f.locals), slots: sv_clone_vec(&f.slots) };
    proof {
        assert forall|ns: Seq<Node>, q: Rho| #[trigger] sframe(ns, q, r) == sframe(ns, q, *f) by {
            assert(svals(ns, q, r.locals@) =~= svals(ns, q, f.locals@));
            assert(svals(ns, q, r.slots@) =~= svals(ns, q, f.slots@));
        }
    }
    r
}

/// `es` in front of `t`.
fn with_evs(a: &Arena, es: &Vec<SE>, t: MT) -> (r: MT)
    requires evs_in(a.ns@, es@), mt_in(a.ns@, t),
    ensures mt_in(a.ns@, r), no_stop(r) == no_stop(t), forall|q: Rho| #[trigger] mend(a.ns@, q, r) == (sevs(a.ns@, q, es@) + mend(a.ns@, q, t).0, mend(a.ns@, q, t).1),
{
    let ghost t0 = t;
    let mut t = t;
    let mut k: usize = es.len();
    proof {
        assert forall|q: Rho| #[trigger] mend(a.ns@, q, t) == (sevs(a.ns@, q, es@.skip(k as int)) + mend(a.ns@, q, t0).0, mend(a.ns@, q, t0).1) by {
            assert(sevs(a.ns@, q, es@.skip(k as int)) + mend(a.ns@, q, t0).0 =~= mend(a.ns@, q, t0).0);
        }
    }
    while k > 0
        invariant
            k <= es@.len(), evs_in(a.ns@, es@), mt_in(a.ns@, t), no_stop(t) == no_stop(t0),
            forall|q: Rho| #[trigger] mend(a.ns@, q, t) == (sevs(a.ns@, q, es@.skip(k as int)) + mend(a.ns@, q, t0).0, mend(a.ns@, q, t0).1),
        decreases k,
    {
        k -= 1;
        let e = es[k];
        let ghost t1 = t;
        t = MT::Ev(e, Box::new(t));
        proof {
            assert(es@[k as int].a < a.ns@.len());
            assert forall|q: Rho| #[trigger] mend(a.ns@, q, t) == (sevs(a.ns@, q, es@.skip(k as int)) + mend(a.ns@, q, t0).0, mend(a.ns@, q, t0).1) by {
                assert(mend(a.ns@, q, t1).0 == sevs(a.ns@, q, es@.skip(k + 1)) + mend(a.ns@, q, t0).0);
                assert(seq![sev(a.ns@, q, e)] + (sevs(a.ns@, q, es@.skip(k + 1)) + mend(a.ns@, q, t0).0)
                    =~= sevs(a.ns@, q, es@.skip(k as int)) + mend(a.ns@, q, t0).0);
            }
        }
    }
    proof { assert(es@.skip(0) =~= es@); }
    t
}

fn is_stop(stops: &Vec<usize>, bb: usize) -> (r: bool)
    ensures r ==> stops@.len() > 0,
{
    let mut k: usize = 0;
    while k < stops.len()
        decreases stops@.len() - k,
    {
        if stops[k] == bb { return true; }
        k += 1;
    }
    false
}

/// What stays fixed: the dump, its lookups and the policy.
pub struct Mx<'a> { pub m: &'a MirCrate, pub tb: &'a Tabs, pub pol: &'a Policy }

/// Events in front of a path, over the fuel that is left after a block.
proof fn lemma_pre(m: MirCrate, pol: Policy, b: Body, ns: Seq<Node>, q: Rho, t: MT, r: MT, pre: Seq<Event>, tr: Seq<Event>, fr: Frame, s: nat, s2: nat, f1: nat, f2: nat, l1: bool, l2: bool)
    requires
        mt_ok(m, pol, b, ns, q, t, seq![], Out::Done(fr, tr, s), f1, l1),
        mend(ns, q, r) == (pre + mend(ns, q, t).0, mend(ns, q, t).1),
        f1 <= f2, l2 ==> l1 || f1 < f2,
    ensures mt_ok(m, pol, b, ns, q, r, seq![], Out::Done(fr, pre + tr, s2), f2, l2),
{
    let e = mend(ns, q, t).0;
    assert(Seq::<Event>::empty() + tr =~= tr);
    assert(Seq::<Event>::empty() + (pre + tr) =~= pre + tr);
    let o2 = Out::Done(fr, pre + tr, s2);
    if mend(ns, q, t).1 is Ret { assert(mt_ok(m, pol, b, ns, q, r, seq![], o2, f2, l2)); }
    if mend(ns, q, t).1 is Dead { assert(false); }
    if let ML::At(k, g) = mend(ns, q, t).1 {
        let x = choose|x: nat| #[trigger] passes(m, pol, b, k, sframe(ns, q, g), x, fr, Seq::<Event>::empty() + tr, e) && x <= f1 && (l1 ==> x < f1);
        let t2 = run_block(m, cpol(pol), b, k as nat, sframe(ns, q, g), x)->Done_1;
        assert(pre + (e + t2) =~= (pre + e) + t2);
        assert(passes(m, pol, b, k, sframe(ns, q, g), x, fr, Seq::<Event>::empty() + (pre + tr), pre + e));
        assert(x <= f2 && (l2 ==> x < f2));
        assert(mend(ns, q, r) == (pre + e, ML::At(k, g)));
        assert(mend(ns, q, r).0 == pre + e && mend(ns, q, r).1->At_0 == k && mend(ns, q, r).1->At_1 == g);
        assert(passes(m, pol, b, mend(ns, q, r).1->At_0, sframe(ns, q, mend(ns, q, r).1->At_1), x, o2->Done_0, Seq::<Event>::empty() + o2->Done_1, mend(ns, q, r).0));
        assert(mt_ok(m, pol, b, ns, q, r, seq![], o2, f2, l2));
    }
}

// ---- one block ----

/// Statements and terminator of one block, as a completed run of it goes on.
pub open spec fn blk_sim(m: MirCrate, pol: Policy, b: Body, bb: nat, n0: Seq<Node>, f0: SF, n1: Seq<Node>, f1: SF, es: Seq<SE>, st: ST) -> bool {
    forall|q: Rho, fuel: nat| (#[trigger] run_block(m, cpol(pol), b, bb, sframe(n0, q, f0), fuel)) matches Out::Done(fr, tr, _)
        ==> blk_out(m, pol, b, bb, n1, q, f1, es, st, fuel, fr, tr)
}

pub open spec fn blk_out(m: MirCrate, pol: Policy, b: Body, bb: nat, n1: Seq<Node>, q: Rho, f1: SF, es: Seq<SE>, st: ST, fuel: nat, fr: Frame, tr: Seq<Event>) -> bool {
    fuel > 0 && match st {
        ST::To { to, fact } => (fact matches Some(x) ==> val(n1, q, x.t) == x.v)
            && goes_on(m, pol, b, to as nat, sframe(n1, q, f1), (fuel - 1) as nat, fr, tr, sevs(n1, q, es)),
        ST::Sw { d, br, other } => goes_on(m, pol, b, sw_to(br@, other, val(n1, q, d)) as nat, sframe(n1, q, f1), (fuel - 1) as nat, fr, tr, sevs(n1, q, es)),
        ST::Ret => fr == sframe(n1, q, f1) && tr == sevs(n1, q, es),
        ST::Call { j, cf, to } => mir_run(m, cpol(pol), j as nat, sframe(n1, q, cf), (fuel - 1) as nat) matches Out::Done(g, e1, _)
            && after_call(b.blocks@[bb as int].terminator.kind, sframe(n1, q, f1), g) matches Some((f2, e2))
            && goes_on(m, pol, b, to as nat, f2, (fuel - 1) as nat, fr, tr, sevs(n1, q, es) + (e1 + e2)),
        ST::Dead => false,
    }
}

/// The run from `to` completes in `fr`, and `e` in front of its trace is `tr`.
pub open spec fn goes_on(m: MirCrate, pol: Policy, b: Body, to: nat, g: Frame, f: nat, fr: Frame, tr: Seq<Event>, e: Seq<Event>) -> bool {
    run_block(m, cpol(pol), b, to, g, f) matches Out::Done(fr2, t2, _) && fr2 == fr && tr == e + t2
}

/// A completed run of a block, taken apart.
proof fn lemma_run_unf(m: MirCrate, pol: Policy, b: Body, bb: nat, g0: Frame, fuel: nat) -> (r: (Frame, Seq<Event>))
    requires run_block(m, cpol(pol), b, bb, g0, fuel) is Done, bb < b.blocks@.len(),
    ensures
        fuel > 0,
        exec_stmts(m, b, g0, b.blocks@[bb as int].statements@, b.blocks@[bb as int].statements@.len()) matches Some((g1, e1, _)) && r == (g1, e1),
        ({
            let o = run_block(m, cpol(pol), b, bb, g0, fuel);
            match step_term(m, cpol(pol), b, b.blocks@[bb as int].terminator.kind, r.0, fuel) {
                Step::Jump(k, g2, e2, _) => run_block(m, cpol(pol), b, k, g2, (fuel - 1) as nat) matches Out::Done(fr, t3, _) && o->Done_0 == fr && o->Done_1 == r.1 + e2 + t3,
                Step::Stop(Out::Done(g2, e2, _)) => o->Done_0 == g2 && o->Done_1 == r.1 + e2,
                _ => false,
            }
        }),
{
    hide(exec_stmts);
    let o = run_block(m, cpol(pol), b, bb, g0, fuel);
    let x = exec_stmts(m, b, g0, b.blocks@[bb as int].statements@, b.blocks@[bb as int].statements@.len())->Some_0;
    match step_term(m, cpol(pol), b, b.blocks@[bb as int].terminator.kind, x.0, fuel) {
        Step::Jump(k, g2, e2, s2) => {
            let i = run_block(m, cpol(pol), b, k, g2, (fuel - 1) as nat);
            assert(i is Done);
            assert(o == Out::Done(i->Done_0, x.1 + e2 + i->Done_1, x.2 + s2 + i->Done_2));
        },
        Step::Stop(Out::Done(g2, e2, s2)) => assert(o == Out::Done(g2, x.1 + e2, x.2 + s2)),
        Step::Stop(q) => assert(o == q),
    }
    (x.0, x.1)
}

proof fn lemma_blk(m: MirCrate, pol: Policy, b: Body, bb: nat, n0: Seq<Node>, f0: SF, n1: Seq<Node>, f1: SF, es1: Seq<SE>, n2: Seq<Node>, f2: SF, es2: Seq<SE>, st: ST)
    requires
        bb < b.blocks@.len(),
        stmts_sim(m, b, b.blocks@[bb as int].statements@, n0, f0, seq![], n1, f1, es1),
        term_sim(m, pol, b, b.blocks@[bb as int].terminator.kind, st, n1, f1, es1, n2, f2, es2),
    ensures blk_sim(m, pol, b, bb, n0, f0, n2, f2, es2, st),
{
    hide(run_block);
    hide(mir_run);
    hide(step_term);
    hide(exec_stmts);
    hide(after_call);
    let blk = b.blocks@[bb as int];
    assert forall|q: Rho, fuel: nat| (#[trigger] run_block(m, cpol(pol), b, bb, sframe(n0, q, f0), fuel)) is Done implies ({
        let o = run_block(m, cpol(pol), b, bb, sframe(n0, q, f0), fuel);
        blk_out(m, pol, b, bb, n2, q, f2, es2, st, fuel, o->Done_0, o->Done_1)
    }) by {
        let o = run_block(m, cpol(pol), b, bb, sframe(n0, q, f0), fuel);
        let (g1, e1) = lemma_run_unf(m, pol, b, bb, sframe(n0, q, f0), fuel);
        assert(sevs(n0, q, Seq::<SE>::empty()) =~= Seq::<Event>::empty());
        assert(grew_by(n0, seq![], n1, es1, q, e1));
        assert(Seq::<Event>::empty() + e1 =~= e1);
        assert(g1 == sframe(n1, q, f1) && sevs(n1, q, es1) == e1);
        let sp = step_term(m, cpol(pol), b, blk.terminator.kind, g1, fuel);
        match sp {
            Step::Jump(k, g2, e2, _) => {
                let t3 = run_block(m, cpol(pol), b, k, g2, (fuel - 1) as nat)->Done_1;
                assert(o->Done_1 == e1 + e2 + t3);
                if let ST::Call { j, cf, to } = st {
                    let e3 = mir_run(m, cpol(pol), j as nat, sframe(n2, q, cf), (fuel - 1) as nat)->Done_1;
                    let e4 = after_call(blk.terminator.kind, sframe(n2, q, f2), mir_run(m, cpol(pol), j as nat, sframe(n2, q, cf), (fuel - 1) as nat)->Done_0)->Some_0.1;
                    assert(sevs(n2, q, es2) + (e3 + e4) =~= sevs(n2, q, es2) + e3 + e4);
                }
            },
            Step::Stop(Out::Done(g2, e2, _)) => {},
            Step::Stop(_) => {},
        }
    }
}

/// Runs block `bb` from `f`.
fn step_blk(x: &Mx, b: &Body, bb: usize, a: &mut Arena, f: &mut SF, es: &mut Vec<SE>) -> (r: Option<ST>)
    requires tabs_ok(*x.m, *x.tb), old(a).wf(), sf_in(old(a).ns@, *old(f)), old(es)@.len() == 0,
    ensures
        r matches Some(st) ==> {
            &&& bb < b.blocks@.len()
            &&& final(a).wf() && ext(*old(a), *final(a)) && sf_in(final(a).ns@, *final(f)) && evs_in(final(a).ns@, final(es)@) && st_in(final(a).ns@, st)
            &&& blk_sim(*x.m, *x.pol, *b, bb as nat, old(a).ns@, *old(f), final(a).ns@, *final(f), final(es)@, st)
        },
{
    let ghost (a0, f0) = (*a, *f);
    if bb >= b.blocks.len() { return None; }
    let blk = &b.blocks[bb];
    proof { assert(es@ =~= seq![]); }
    if !sym_stmts(x.m, x.tb, b, a, f, &blk.statements, es) { return None; }
    let ghost (a1, f1, es1) = (*a, *f, es@);
    let st = match sym_term(x.m, x.tb, x.pol, b, a, f, &blk.terminator.kind, es) { Some(st) => st, None => return None };
    proof {
        lemma_ext_trans(a0, a1, *a);
        lemma_blk(*x.m, *x.pol, *b, bb as nat, a0.ns@, f0, a1.ns@, f1, es1, a.ns@, *f, es@, st);
    }
    Some(st)
}

proof fn lemma_sevs_ext(a: Arena, b: Arena, es: Seq<SE>)
    requires ext(a, b), evs_in(a.ns@, es),
    ensures evs_in(b.ns@, es), forall|q: Rho| #[trigger] sevs(b.ns@, q, es) == sevs(a.ns@, q, es),
{
    assert forall|i: int| 0 <= i < es.len() implies (#[trigger] es[i]).a < b.ns@.len() && es[i].b < b.ns@.len() by { assert(es[i].a < a.ns@.len()); }
    assert forall|q: Rho| #[trigger] sevs(b.ns@, q, es) == sevs(a.ns@, q, es) by {
        assert forall|i: int| 0 <= i < es.len() implies sev(b.ns@, q, #[trigger] es[i]) == sev(a.ns@, q, es[i]) by {
            assert(es[i].a < a.ns@.len() && es[i].b < a.ns@.len());
            lemma_ext_val(a, b, q, es[i].a);
            lemma_ext_val(a, b, q, es[i].b);
        }
        assert(sevs(b.ns@, q, es) =~= sevs(a.ns@, q, es));
    }
}

// ---- gluing ----

/// `r` is `t` with the block's events in front.
pub open spec fn fronted(ns: Seq<Node>, es: Seq<SE>, t: MT, r: MT) -> bool {
    forall|q: Rho| #[trigger] mend(ns, q, r) == (sevs(ns, q, es) + mend(ns, q, t).0, mend(ns, q, t).1)
}

/// The same on the runs on which `fact` holds.
pub open spec fn fronted_if(ns: Seq<Node>, fact: Option<Fact>, es: Seq<SE>, t: MT, r: MT) -> bool {
    forall|q: Rho| (fact matches Some(x) ==> val(ns, q, x.t) == x.v) ==> #[trigger] mend(ns, q, r) == (sevs(ns, q, es) + mend(ns, q, t).0, mend(ns, q, t).1)
}

/// `t` behind the condition of an `Assert`, whose other side panics: the machine side then runs under that fact as well.
fn with_dead(a: &Arena, fact: &Option<Fact>, t: MT) -> (r: MT)
    requires a.wf(), mt_in(a.ns@, t), fact matches Some(x) ==> x.t < a.ns@.len(),
    ensures
        mt_in(a.ns@, r), no_stop(t) ==> no_stop(r),
        forall|q: Rho| (*fact matches Some(x) ==> val(a.ns@, q, x.t) == x.v) ==> #[trigger] mend(a.ns@, q, r) == mend(a.ns@, q, t),
{
    match fact {
        Some(x) => {
            if !cmp_node(a, x.t) { return t; }
            let (b, d) = (Box::new(t), Box::new(MT::Dead));
            let r = if x.v != 0 { MT::If(x.t, b, d) } else { MT::If(x.t, d, b) };
            proof {
                assert forall|q: Rho| val(a.ns@, q, x.t) == x.v implies #[trigger] mend(a.ns@, q, r) == mend(a.ns@, q, t) by {}
                assert(mt_in(a.ns@, *d) && no_stop(*d) && mt_in(a.ns@, *b));
                lemma_if_in(a.ns@, x.t, b, d);
                lemma_if_in(a.ns@, x.t, d, b);
                assert(no_stop(t) == no_stop(*b));
            }
            r
        },
        None => t,
    }
}

/// After a jump: `t` from block `to` under the facts `f1`, which hold there.
proof fn lemma_glue_to(m: MirCrate, pol: Policy, b: Body, bb: nat, a0: Arena, a1: Arena, a2: Arena, f0: SF, f1: SF, facts: Seq<Fact>, facts1: Seq<Fact>, es: Seq<SE>, st: ST, t: MT, r: MT, lt: bool)
    requires
        ext(a0, a1), ext(a1, a2), facts_in(a0.ns@, facts), evs_in(a1.ns@, es),
        blk_sim(m, pol, b, bb, a0.ns@, f0, a1.ns@, f1, es, st),
        st matches ST::To { to, fact } && mt_right(m, pol, b, to as nat, a1.ns@, facts1, f1, a2.ns@, t, false)
            && forall|q: Rho| #[trigger] facts_ok(a1.ns@, q, facts1) <== facts_ok(a1.ns@, q, facts) && (fact matches Some(x) ==> val(a1.ns@, q, x.t) == x.v),
        fronted_if(a2.ns@, st->To_fact, es, t, r), st->To_fact matches Some(x) ==> x.t < a1.ns@.len(),
    ensures mt_right(m, pol, b, bb, a0.ns@, facts, f0, a2.ns@, r, lt),
{
    lemma_facts_ext(a0, a1, facts);
    lemma_sevs_ext(a1, a2, es);
    let to = st->To_to;
    assert forall|q: Rho, fuel: nat| facts_ok(a0.ns@, q, facts) implies
        mt_ok(m, pol, b, a2.ns@, q, r, seq![], #[trigger] run_block(m, cpol(pol), b, bb, sframe(a0.ns@, q, f0), fuel), fuel, lt) by {
        if let Out::Done(fr, tr, s) = run_block(m, cpol(pol), b, bb, sframe(a0.ns@, q, f0), fuel) {
            let n = (fuel - 1) as nat;
            assert(facts_ok(a1.ns@, q, facts));
            assert(facts_ok(a1.ns@, q, facts1));
            if let Some(x) = st->To_fact { lemma_ext_val(a1, a2, q, x.t); }
            assert(mend(a2.ns@, q, r) == (sevs(a2.ns@, q, es) + mend(a2.ns@, q, t).0, mend(a2.ns@, q, t).1));
            let o2 = run_block(m, cpol(pol), b, to as nat, sframe(a1.ns@, q, f1), n);
            assert(mt_ok(m, pol, b, a2.ns@, q, t, seq![], o2, n, false));
            assert(sevs(a2.ns@, q, es) == sevs(a1.ns@, q, es));
            lemma_pre(m, pol, b, a2.ns@, q, t, r, sevs(a1.ns@, q, es), o2->Done_1, fr, o2->Done_2, s, n, fuel, false, lt);
        }
    }
}

proof fn lemma_glue_sw(m: MirCrate, pol: Policy, b: Body, bb: nat, a0: Arena, a1: Arena, a2: Arena, f0: SF, f1: SF, facts: Seq<Fact>, es: Seq<SE>, st: ST, t: MT, r: MT, lt: bool)
    requires
        ext(a0, a1), ext(a1, a2), facts_in(a0.ns@, facts), evs_in(a1.ns@, es),
        blk_sim(m, pol, b, bb, a0.ns@, f0, a1.ns@, f1, es, st),
        st matches ST::Sw { d, br, other } && sw_right(m, pol, b, d, br@, other, a1.ns@, facts, f1, a2.ns@, t),
        fronted(a2.ns@, es, t, r),
    ensures mt_right(m, pol, b, bb, a0.ns@, facts, f0, a2.ns@, r, lt),
{
    lemma_facts_ext(a0, a1, facts);
    lemma_sevs_ext(a1, a2, es);
    let (d, br, other) = (st->d, st->br@, st->other);
    assert forall|q: Rho, fuel: nat| facts_ok(a0.ns@, q, facts) implies
        mt_ok(m, pol, b, a2.ns@, q, r, seq![], #[trigger] run_block(m, cpol(pol), b, bb, sframe(a0.ns@, q, f0), fuel), fuel, lt) by {
        if let Out::Done(fr, tr, s) = run_block(m, cpol(pol), b, bb, sframe(a0.ns@, q, f0), fuel) {
            let n = (fuel - 1) as nat;
            assert(facts_ok(a1.ns@, q, facts));
            let o2 = run_block(m, cpol(pol), b, sw_to(br, other, val(a1.ns@, q, d)) as nat, sframe(a1.ns@, q, f1), n);
            assert(mt_ok(m, pol, b, a2.ns@, q, t, seq![], o2, n, false));
            assert(sevs(a2.ns@, q, es) == sevs(a1.ns@, q, es));
            lemma_pre(m, pol, b, a2.ns@, q, t, r, sevs(a1.ns@, q, es), o2->Done_1, fr, o2->Done_2, s, n, fuel, false, lt);
        }
    }
}

/// `t` from the block a switch on `d` picks among `br`.
pub open spec fn sw_right(m: MirCrate, pol: Policy, b: Body, d: usize, br: Seq<(u64, usize)>, other: usize, n0: Seq<Node>, facts: Seq<Fact>, f: SF, n1: Seq<Node>, t: MT) -> bool {
    forall|q: Rho, fuel: nat| facts_ok(n0, q, facts) ==>
        mt_ok(m, pol, b, n1, q, t, seq![], #[trigger] run_block(m, cpol(pol), b, sw_to(br, other, val(n0, q, d)) as nat, sframe(n0, q, f), fuel), fuel, false)
}

/// The caller's state after the return at the end of `t`'s path is `f2`; `ret_ev` are the events of the return.
pub open spec fn ret_to(ns: Seq<Node>, q: Rho, f: SF, tk: TerminatorKind, t: MT, f2: Frame) -> bool {
    mend(ns, q, t).1 matches ML::Ret(cg) && (after_call(tk, sframe(ns, q, f), sframe(ns, q, cg)) matches Some((g, _)) && g == f2)
}

pub open spec fn ret_ev(ns: Seq<Node>, q: Rho, f: SF, tk: TerminatorKind, t: MT) -> Seq<Event> {
    after_call(tk, sframe(ns, q, f), sframe(ns, q, mend(ns, q, t).1->Ret_0))->Some_0.1
}

/// `t1` is the callee's tree `t` with the caller's continuation, from its block `to` on, at each return.
pub open spec fn graft_right(m: MirCrate, pol: Policy, b: Body, n0: Seq<Node>, facts: Seq<Fact>, f: SF, tk: TerminatorKind, to: usize, t: MT, n1: Seq<Node>, t1: MT) -> bool {
    forall|q: Rho, fuel: nat, f2: Frame| #[trigger] facts_ok(n0, q, facts) && ret_to(n0, q, f, tk, t, f2) ==>
        mt_ok(m, pol, b, n1, q, t1, mend(n0, q, t).0 + ret_ev(n0, q, f, tk, t), #[trigger] run_block(m, cpol(pol), b, to as nat, f2, fuel), fuel, false)
}

/// The callee's tree ends in returns or nowhere.
pub open spec fn no_stop(t: MT) -> bool
    decreases t,
{
    match t { MT::Ev(_, x) => no_stop(*x), MT::If(_, x, y) => no_stop(*x) && no_stop(*y), MT::At(_, _) => false, _ => true }
}

proof fn lemma_no_stop(ns: Seq<Node>, q: Rho, t: MT)
    requires no_stop(t),
    ensures !(mend(ns, q, t).1 is At),
    decreases t,
{
    match t {
        MT::Ev(_, x) => lemma_no_stop(ns, q, *x),
        MT::If(_, x, y) => { lemma_no_stop(ns, q, *x); lemma_no_stop(ns, q, *y); },
        _ => {},
    }
}

proof fn lemma_glue_call(m: MirCrate, pol: Policy, b: Body, bb: nat, cb: Body, a0: Arena, a1: Arena, a2: Arena, a3: Arena, f0: SF, f1: SF, facts: Seq<Fact>, es: Seq<SE>, st: ST, ct: MT, t: MT, r: MT, lt: bool)
    requires
        ext(a0, a1), ext(a1, a2), ext(a2, a3), facts_in(a0.ns@, facts), evs_in(a1.ns@, es), sf_in(a1.ns@, f1), mt_in(a2.ns@, ct),
        blk_sim(m, pol, b, bb, a0.ns@, f0, a1.ns@, f1, es, st), no_stop(ct),
        st matches ST::Call { j, cf, to } && ctmir::sem::inst_body(m, j as nat) == Some(cb)
            && mt_right(m, pol, cb, 0, a1.ns@, facts, cf, a2.ns@, ct, true)
            && graft_right(m, pol, b, a2.ns@, facts, f1, b.blocks@[bb as int].terminator.kind, to, ct, a3.ns@, t),
        fronted(a3.ns@, es, t, r),
    ensures mt_right(m, pol, b, bb, a0.ns@, facts, f0, a3.ns@, r, lt),
{
    lemma_facts_ext(a0, a1, facts);
    lemma_facts_ext(a1, a2, facts);
    lemma_ext_trans(a1, a2, a3);
    lemma_sevs_ext(a1, a3, es);
    lemma_sframe_ext(a1, a2, f1);
    let (j, cf, to) = (st->j, st->cf, st->Call_to);
    let tk = b.blocks@[bb as int].terminator.kind;
    assert forall|q: Rho, fuel: nat| facts_ok(a0.ns@, q, facts) implies
        mt_ok(m, pol, b, a3.ns@, q, r, seq![], #[trigger] run_block(m, cpol(pol), b, bb, sframe(a0.ns@, q, f0), fuel), fuel, lt) by {
        if let Out::Done(fr, tr, s) = run_block(m, cpol(pol), b, bb, sframe(a0.ns@, q, f0), fuel) {
            let n = (fuel - 1) as nat;
            assert(facts_ok(a1.ns@, q, facts) && facts_ok(a2.ns@, q, facts));
            let o1 = run_block(m, cpol(pol), cb, 0, sframe(a1.ns@, q, cf), n);
            assert(mir_run(m, cpol(pol), j as nat, sframe(a1.ns@, q, cf), n) == o1);
            let (g, e1) = (o1->Done_0, o1->Done_1);
            assert(mt_ok(m, pol, cb, a2.ns@, q, ct, seq![], o1, n, true));
            lemma_no_stop(a2.ns@, q, ct);
            let cg = mend(a2.ns@, q, ct).1->Ret_0;
            assert(mend(a2.ns@, q, ct).1 == ML::Ret(cg));
            assert(Seq::<Event>::empty() + e1 =~= e1);
            assert(g == sframe(a2.ns@, q, cg));
            let (f2, e2) = after_call(tk, sframe(a1.ns@, q, f1), g)->Some_0;
            assert(sframe(a2.ns@, q, f1) == sframe(a1.ns@, q, f1));
            assert(after_call(tk, sframe(a2.ns@, q, f1), sframe(a2.ns@, q, cg)) == Some((f2, e2)));
            let o2 = run_block(m, cpol(pol), b, to as nat, f2, n);
            assert(ret_to(a2.ns@, q, f1, tk, ct, f2) && ret_ev(a2.ns@, q, f1, tk, ct) == e2);
            assert(mt_ok(m, pol, b, a3.ns@, q, t, e1 + e2, o2, n, false));
            assert(sevs(a3.ns@, q, es) == sevs(a1.ns@, q, es));
            lemma_pre2(m, pol, b, a3.ns@, q, t, r, sevs(a1.ns@, q, es), e1 + e2, o2->Done_1, fr, o2->Done_2, s, n, fuel, false, lt);
        }
    }
}

/// `lemma_pre` for a path that has a trace `mid` behind it already.
proof fn lemma_pre2(m: MirCrate, pol: Policy, b: Body, ns: Seq<Node>, q: Rho, t: MT, r: MT, pre: Seq<Event>, mid: Seq<Event>, tr: Seq<Event>, fr: Frame, s: nat, s2: nat, f1: nat, f2: nat, l1: bool, l2: bool)
    requires
        mt_ok(m, pol, b, ns, q, t, mid, Out::Done(fr, tr, s), f1, l1),
        mend(ns, q, r) == (pre + mend(ns, q, t).0, mend(ns, q, t).1),
        f1 <= f2, l2 ==> l1 || f1 < f2,
    ensures mt_ok(m, pol, b, ns, q, r, seq![], Out::Done(fr, pre + mid + tr, s2), f2, l2),
{
    hide(passes);
    hide(mend);
    hide(sframe);
    lemma_mid(m, pol, b, ns, q, t, mid, tr, fr, s, f1, l1);
    lemma_pre(m, pol, b, ns, q, t, r, pre, mid + tr, fr, s, s2, f1, f2, l1, l2);
    assert(pre + (mid + tr) =~= pre + mid + tr);
}

proof fn lemma_mid(m: MirCrate, pol: Policy, b: Body, ns: Seq<Node>, q: Rho, t: MT, mid: Seq<Event>, tr: Seq<Event>, fr: Frame, s: nat, f1: nat, l1: bool)
    requires mt_ok(m, pol, b, ns, q, t, mid, Out::Done(fr, tr, s), f1, l1),
    ensures mt_ok(m, pol, b, ns, q, t, seq![], Out::Done(fr, mid + tr, s), f1, l1),
{
    hide(passes);
    hide(mend);
    hide(sframe);
    let o2 = Out::Done(fr, mid + tr, s);
    let e = mend(ns, q, t).0;
    assert(Seq::<Event>::empty() + (mid + tr) =~= mid + tr);
    assert(Seq::<Event>::empty() + o2->Done_1 == mid + tr);
    match mend(ns, q, t).1 {
        ML::At(k, g) => {
            let x = choose|x: nat| #[trigger] passes(m, pol, b, k, sframe(ns, q, g), x, fr, mid + tr, e) && x <= f1 && (l1 ==> x < f1);
            assert(passes(m, pol, b, k, sframe(ns, q, g), x, o2->Done_0, Seq::<Event>::empty() + o2->Done_1, e) && x <= f1 && (l1 ==> x < f1));
            assert(mt_ok(m, pol, b, ns, q, t, seq![], o2, f1, l1));
        },
        ML::Ret(_) => {},
        ML::Dead => {},
    }
}

// ---- arenas ----

pub proof fn lemma_ok_ext(m: MirCrate, pol: Policy, b: Body, a1: Arena, a2: Arena, q: Rho, t: MT, pre: Seq<Event>, o: Out, fuel: nat, lt: bool)
    requires ext(a1, a2), mt_in(a1.ns@, t), mt_ok(m, pol, b, a1.ns@, q, t, pre, o, fuel, lt),
    ensures mt_ok(m, pol, b, a2.ns@, q, t, pre, o, fuel, lt),
{
    hide(passes);
    hide(mend);
    hide(sframe);
    lemma_mt_ext(a1, a2, t);
    assert(mend(a2.ns@, q, t) == mend(a1.ns@, q, t));
    if let Out::Done(fr, tr, _) = o {
        let e = mend(a1.ns@, q, t).0;
        if let ML::At(k, g) = mend(a1.ns@, q, t).1 {
            assert(sframe(a2.ns@, q, g) == sframe(a1.ns@, q, g));
            let x = choose|x: nat| #[trigger] passes(m, pol, b, k, sframe(a1.ns@, q, g), x, fr, pre + tr, e) && x <= fuel && (lt ==> x < fuel);
            assert(passes(m, pol, b, k, sframe(a2.ns@, q, g), x, fr, pre + tr, e) && x <= fuel && (lt ==> x < fuel));
        }
    }
}

/// A claim over `a1` to `a2`, as one over `a0` to `a3`.
proof fn lemma_mt_right_ext(m: MirCrate, pol: Policy, b: Body, bb: nat, a0: Arena, a1: Arena, a2: Arena, a3: Arena, facts: Seq<Fact>, f: SF, t: MT, lt: bool)
    requires ext(a0, a1), ext(a2, a3), facts_in(a0.ns@, facts), sf_in(a0.ns@, f), mt_in(a2.ns@, t), mt_right(m, pol, b, bb, a1.ns@, facts, f, a2.ns@, t, lt),
    ensures mt_right(m, pol, b, bb, a0.ns@, facts, f, a3.ns@, t, lt),
{
    hide(mt_ok);
    lemma_facts_ext(a0, a1, facts);
    lemma_sframe_ext(a0, a1, f);
    assert forall|q: Rho, fuel: nat| facts_ok(a0.ns@, q, facts) implies
        mt_ok(m, pol, b, a3.ns@, q, t, seq![], #[trigger] run_block(m, cpol(pol), b, bb, sframe(a0.ns@, q, f), fuel), fuel, lt) by {
        assert(facts_ok(a1.ns@, q, facts));
        assert(sframe(a1.ns@, q, f) == sframe(a0.ns@, q, f));
        lemma_ok_ext(m, pol, b, a2, a3, q, t, seq![], run_block(m, cpol(pol), b, bb, sframe(a1.ns@, q, f), fuel), fuel, lt);
    }
}

proof fn lemma_sw_right_ext(m: MirCrate, pol: Policy, b: Body, d: usize, br: Seq<(u64, usize)>, other: usize, a0: Arena, a1: Arena, a2: Arena, a3: Arena, facts: Seq<Fact>, f: SF, t: MT)
    requires
        ext(a0, a1), ext(a2, a3), facts_in(a0.ns@, facts), sf_in(a0.ns@, f), d < a0.ns@.len(), mt_in(a2.ns@, t),
        sw_right(m, pol, b, d, br, other, a1.ns@, facts, f, a2.ns@, t),
    ensures sw_right(m, pol, b, d, br, other, a0.ns@, facts, f, a3.ns@, t),
{
    hide(mt_ok);
    lemma_facts_ext(a0, a1, facts);
    lemma_sframe_ext(a0, a1, f);
    assert forall|q: Rho, fuel: nat| facts_ok(a0.ns@, q, facts) implies
        mt_ok(m, pol, b, a3.ns@, q, t, seq![], #[trigger] run_block(m, cpol(pol), b, sw_to(br, other, val(a0.ns@, q, d)) as nat, sframe(a0.ns@, q, f), fuel), fuel, false) by {
        assert(facts_ok(a1.ns@, q, facts));
        lemma_ext_val(a0, a1, q, d);
        assert(sframe(a1.ns@, q, f) == sframe(a0.ns@, q, f));
        lemma_ok_ext(m, pol, b, a2, a3, q, t, seq![], run_block(m, cpol(pol), b, sw_to(br, other, val(a1.ns@, q, d)) as nat, sframe(a1.ns@, q, f), fuel), fuel, false);
    }
}

proof fn lemma_graft_ext(m: MirCrate, pol: Policy, b: Body, a0: Arena, a1: Arena, a2: Arena, a3: Arena, facts: Seq<Fact>, f: SF, tk: TerminatorKind, to: usize, t: MT, t1: MT)
    requires
        ext(a0, a1), ext(a2, a3), facts_in(a0.ns@, facts), sf_in(a0.ns@, f), mt_in(a0.ns@, t), mt_in(a2.ns@, t1),
        graft_right(m, pol, b, a1.ns@, facts, f, tk, to, t, a2.ns@, t1),
    ensures graft_right(m, pol, b, a0.ns@, facts, f, tk, to, t, a3.ns@, t1),
{
    hide(mt_ok);
    hide(mend);
    hide(sframe);
    lemma_facts_ext(a0, a1, facts);
    lemma_sframe_ext(a0, a1, f);
    lemma_mt_ext(a0, a1, t);
    assert forall|q: Rho, fuel: nat, f2: Frame| #[trigger] facts_ok(a0.ns@, q, facts) && ret_to(a0.ns@, q, f, tk, t, f2) implies
        mt_ok(m, pol, b, a3.ns@, q, t1, mend(a0.ns@, q, t).0 + ret_ev(a0.ns@, q, f, tk, t), #[trigger] run_block(m, cpol(pol), b, to as nat, f2, fuel), fuel, false) by {
        assert(facts_ok(a1.ns@, q, facts));
        assert(mend(a1.ns@, q, t) == mend(a0.ns@, q, t));
        assert(sframe(a1.ns@, q, f) == sframe(a0.ns@, q, f));
        assert(ret_to(a1.ns@, q, f, tk, t, f2));
        lemma_ok_ext(m, pol, b, a2, a3, q, t1, mend(a0.ns@, q, t).0 + ret_ev(a0.ns@, q, f, tk, t), run_block(m, cpol(pol), b, to as nat, f2, fuel), fuel, false);
    }
}

// ---- splits ----

/// `facts` with `c == v` added.
pub open spec fn with_fact(ns: Seq<Node>, facts: Seq<Fact>, c: usize, v: u64, g: Seq<Fact>) -> bool {
    forall|q: Rho| #[trigger] facts_ok(ns, q, g) <== facts_ok(ns, q, facts) && val(ns, q, c) == v
}

/// The branch taken for `d == v`, and the switch without it.
proof fn lemma_sw_if(m: MirCrate, pol: Policy, b: Body, d: usize, br: Seq<(u64, usize)>, other: usize, ns: Seq<Node>, facts: Seq<Fact>, g1: Seq<Fact>, g2: Seq<Fact>, f: SF, n1: Seq<Node>, c: usize, x: MT, y: MT, t: MT)
    requires
        br.len() > 0, with_fact(ns, facts, c, 1, g1), with_fact(ns, facts, c, 0, g2),
        forall|q: Rho| #[trigger] val(ns, q, c) == (if val(ns, q, d) == br[0].0 { 1u64 } else { 0u64 }),
        forall|q: Rho| #[trigger] val(n1, q, c) == val(ns, q, c),
        mt_right(m, pol, b, br[0].1 as nat, ns, g1, f, n1, x, false),
        sw_right(m, pol, b, d, br.drop_first(), other, ns, g2, f, n1, y),
        t matches MT::If(c1, x1, y1) && c1 == c && *x1 == x && *y1 == y,
    ensures sw_right(m, pol, b, d, br, other, ns, facts, f, n1, t),
{
    hide(sframe);
    hide(passes);
    assert forall|q: Rho, fuel: nat| facts_ok(ns, q, facts) implies
        mt_ok(m, pol, b, n1, q, t, seq![], #[trigger] run_block(m, cpol(pol), b, sw_to(br, other, val(ns, q, d)) as nat, sframe(ns, q, f), fuel), fuel, false) by {
        assert(val(n1, q, c) == val(ns, q, c));
        if val(ns, q, d) == br[0].0 {
            assert(facts_ok(ns, q, g1));
            let o = run_block(m, cpol(pol), b, br[0].1 as nat, sframe(ns, q, f), fuel);
            assert(mt_ok(m, pol, b, n1, q, x, seq![], o, fuel, false));
            assert(mend(n1, q, t) == mend(n1, q, x));
        } else {
            assert(facts_ok(ns, q, g2));
            let o = run_block(m, cpol(pol), b, sw_to(br.drop_first(), other, val(ns, q, d)) as nat, sframe(ns, q, f), fuel);
            assert(mt_ok(m, pol, b, n1, q, y, seq![], o, fuel, false));
            assert(mend(n1, q, t) == mend(n1, q, y));
        }
    }
}

/// The first branch is known to be taken (`v` 1) or not (0).
proof fn lemma_sw_known(m: MirCrate, pol: Policy, b: Body, d: usize, br: Seq<(u64, usize)>, other: usize, ns: Seq<Node>, facts: Seq<Fact>, f: SF, n1: Seq<Node>, c: usize, v: u64, t: MT)
    requires
        br.len() > 0,
        forall|q: Rho| #[trigger] val(ns, q, c) == (if val(ns, q, d) == br[0].0 { 1u64 } else { 0u64 }),
        forall|q: Rho| facts_ok(ns, q, facts) ==> #[trigger] val(ns, q, c) == v,
        v != 0 ==> mt_right(m, pol, b, br[0].1 as nat, ns, facts, f, n1, t, false),
        v == 0 ==> sw_right(m, pol, b, d, br.drop_first(), other, ns, facts, f, n1, t),
    ensures sw_right(m, pol, b, d, br, other, ns, facts, f, n1, t),
{
    hide(mt_ok);
    hide(sframe);
    assert forall|q: Rho, fuel: nat| facts_ok(ns, q, facts) implies
        mt_ok(m, pol, b, n1, q, t, seq![], #[trigger] run_block(m, cpol(pol), b, sw_to(br, other, val(ns, q, d)) as nat, sframe(ns, q, f), fuel), fuel, false) by {
        assert(val(ns, q, c) == v);
        if v != 0 {
            let o = run_block(m, cpol(pol), b, br[0].1 as nat, sframe(ns, q, f), fuel);
            assert(mt_ok(m, pol, b, n1, q, t, seq![], o, fuel, false));
        } else {
            let o = run_block(m, cpol(pol), b, sw_to(br.drop_first(), other, val(ns, q, d)) as nat, sframe(ns, q, f), fuel);
            assert(mt_ok(m, pol, b, n1, q, t, seq![], o, fuel, false));
        }
    }
}

// ---- grafting ----

proof fn lemma_graft_ev(m: MirCrate, pol: Policy, b: Body, ns: Seq<Node>, facts: Seq<Fact>, f: SF, tk: TerminatorKind, to: usize, e: SE, y: MT, t: MT, n1: Seq<Node>, y1: MT, t1: MT)
    requires
        t matches MT::Ev(e0, y0) && e0 == e && *y0 == y,
        t1 matches MT::Ev(e0, y0) && e0 == e && *y0 == y1,
        forall|q: Rho| #[trigger] sev(n1, q, e) == sev(ns, q, e),
        graft_right(m, pol, b, ns, facts, f, tk, to, y, n1, y1),
    ensures graft_right(m, pol, b, ns, facts, f, tk, to, t, n1, t1),
{
    hide(after_call);
    hide(sframe);
    hide(passes);
    assert forall|q: Rho, fuel: nat, f2: Frame| #[trigger] facts_ok(ns, q, facts) && ret_to(ns, q, f, tk, t, f2) implies
        mt_ok(m, pol, b, n1, q, t1, mend(ns, q, t).0 + ret_ev(ns, q, f, tk, t), #[trigger] run_block(m, cpol(pol), b, to as nat, f2, fuel), fuel, false) by {
        let o = run_block(m, cpol(pol), b, to as nat, f2, fuel);
        let ev = seq![sev(ns, q, e)];
        let (my, r) = (mend(ns, q, y).0, ret_ev(ns, q, f, tk, y));
        assert(mend(ns, q, t) == (ev + my, mend(ns, q, y).1));
        assert(ret_ev(ns, q, f, tk, t) == r);
        assert(ret_to(ns, q, f, tk, y, f2));
        assert(mt_ok(m, pol, b, n1, q, y1, my + r, o, fuel, false));
        assert(sev(n1, q, e) == sev(ns, q, e));
        assert(mend(n1, q, t1) == (ev + mend(n1, q, y1).0, mend(n1, q, y1).1));
        if let Out::Done(fr, tr, s) = o {
            lemma_mid(m, pol, b, n1, q, y1, my + r, tr, fr, s, fuel, false);
            lemma_pre(m, pol, b, n1, q, y1, t1, ev, my + r + tr, fr, s, s, fuel, fuel, false, false);
            assert(ev + my + r + tr =~= ev + (my + r + tr));
            lemma_unmid(m, pol, b, n1, q, t1, ev + my + r, tr, fr, s, fuel);
            assert(ev + my + r == mend(ns, q, t).0 + ret_ev(ns, q, f, tk, t));
        }
    }
}

proof fn lemma_unmid(m: MirCrate, pol: Policy, b: Body, ns: Seq<Node>, q: Rho, t: MT, mid: Seq<Event>, tr: Seq<Event>, fr: Frame, s: nat, f1: nat)
    requires mt_ok(m, pol, b, ns, q, t, seq![], Out::Done(fr, mid + tr, s), f1, false),
    ensures mt_ok(m, pol, b, ns, q, t, mid, Out::Done(fr, tr, s), f1, false),
{
    hide(passes);
    hide(mend);
    hide(sframe);
    let o1 = Out::Done(fr, mid + tr, s);
    let o2 = Out::Done(fr, tr, s);
    let e = mend(ns, q, t).0;
    assert(Seq::<Event>::empty() + (mid + tr) =~= mid + tr);
    match mend(ns, q, t).1 {
        ML::At(k, g) => {
            let x = choose|x: nat| #[trigger] passes(m, pol, b, k, sframe(ns, q, g), x, fr, Seq::<Event>::empty() + o1->Done_1, e) && x <= f1;
            assert(passes(m, pol, b, k, sframe(ns, q, g), x, o2->Done_0, mid + o2->Done_1, e) && x <= f1);
            assert(mt_ok(m, pol, b, ns, q, t, mid, o2, f1, false));
        },
        ML::Ret(_) => {},
        ML::Dead => {},
    }
}

proof fn lemma_graft_if(m: MirCrate, pol: Policy, b: Body, ns: Seq<Node>, facts: Seq<Fact>, g1: Seq<Fact>, g2: Seq<Fact>, f: SF, tk: TerminatorKind, to: usize, c: usize, y: MT, z: MT, t: MT, n1: Seq<Node>, y1: MT, z1: MT, t1: MT)
    requires
        t matches MT::If(c0, y0, z0) && c0 == c && *y0 == y && *z0 == z,
        t1 matches MT::If(c0, y0, z0) && c0 == c && *y0 == y1 && *z0 == z1,
        forall|q: Rho| #[trigger] val(ns, q, c) <= 1,
        forall|q: Rho| #[trigger] val(n1, q, c) == val(ns, q, c),
        with_fact(ns, facts, c, 1, g1), with_fact(ns, facts, c, 0, g2),
        graft_right(m, pol, b, ns, g1, f, tk, to, y, n1, y1),
        graft_right(m, pol, b, ns, g2, f, tk, to, z, n1, z1),
    ensures graft_right(m, pol, b, ns, facts, f, tk, to, t, n1, t1),
{
    hide(after_call);
    hide(sframe);
    hide(passes);
    assert forall|q: Rho, fuel: nat, f2: Frame| #[trigger] facts_ok(ns, q, facts) && ret_to(ns, q, f, tk, t, f2) implies
        mt_ok(m, pol, b, n1, q, t1, mend(ns, q, t).0 + ret_ev(ns, q, f, tk, t), #[trigger] run_block(m, cpol(pol), b, to as nat, f2, fuel), fuel, false) by {
        let o = run_block(m, cpol(pol), b, to as nat, f2, fuel);
        assert(val(n1, q, c) == val(ns, q, c) && val(ns, q, c) <= 1);
        let (w, w1, g) = if val(ns, q, c) != 0 { (y, y1, g1) } else { (z, z1, g2) };
        assert(facts_ok(ns, q, g));
        assert(mend(ns, q, t) == mend(ns, q, w) && mend(n1, q, t1) == mend(n1, q, w1));
        assert(ret_to(ns, q, f, tk, w, f2) && ret_ev(ns, q, f, tk, w) == ret_ev(ns, q, f, tk, t));
        assert(mt_ok(m, pol, b, n1, q, w1, mend(ns, q, w).0 + ret_ev(ns, q, f, tk, w), o, fuel, false));
    }
}

/// The caller's frame and the events after a return, as `sym_ret` gives them.
pub open spec fn aft(n0: Seq<Node>, q: Rho, n1: Seq<Node>, f1: SF, es: Seq<SE>, r: (Frame, Seq<Event>)) -> bool {
    r.0 == sframe(n1, q, f1) && grew_by(n0, seq![], n1, es, q, r.1)
}

/// At a return in `cg`: the caller goes on in `f1` after the events `es`, along `t`.
proof fn lemma_graft_ret(m: MirCrate, pol: Policy, b: Body, a0: Arena, a1: Arena, a2: Arena, facts: Seq<Fact>, f: SF, f1: SF, tk: TerminatorKind, to: usize, cg: SF, es: Seq<SE>, t: MT, r: MT)
    requires
        ext(a0, a1), ext(a1, a2), facts_in(a0.ns@, facts), evs_in(a1.ns@, es),
        forall|q: Rho| (#[trigger] after_call(tk, sframe(a0.ns@, q, f), sframe(a0.ns@, q, cg))) is Some
            ==> aft(a0.ns@, q, a1.ns@, f1, es, after_call(tk, sframe(a0.ns@, q, f), sframe(a0.ns@, q, cg))->Some_0),
        mt_right(m, pol, b, to as nat, a1.ns@, facts, f1, a2.ns@, t, false),
        fronted(a2.ns@, es, t, r),
    ensures graft_right(m, pol, b, a0.ns@, facts, f, tk, to, MT::Ret(cg), a2.ns@, r),
{
    hide(after_call);
    hide(sframe);
    hide(passes);
    lemma_facts_ext(a0, a1, facts);
    lemma_sevs_ext(a1, a2, es);
    let c = MT::Ret(cg);
    assert forall|q: Rho, fuel: nat, f2: Frame| #[trigger] facts_ok(a0.ns@, q, facts) && ret_to(a0.ns@, q, f, tk, c, f2) implies
        mt_ok(m, pol, b, a2.ns@, q, r, mend(a0.ns@, q, c).0 + ret_ev(a0.ns@, q, f, tk, c), #[trigger] run_block(m, cpol(pol), b, to as nat, f2, fuel), fuel, false) by {
        assert(facts_ok(a1.ns@, q, facts));
        assert(mend(a0.ns@, q, c) == (Seq::<Event>::empty(), ML::Ret(cg)));
        let e = after_call(tk, sframe(a0.ns@, q, f), sframe(a0.ns@, q, cg))->Some_0.1;
        assert(ret_ev(a0.ns@, q, f, tk, c) == e);
        assert(sevs(a0.ns@, q, Seq::<SE>::empty()) =~= Seq::<Event>::empty());
        assert(Seq::<Event>::empty() + e =~= e);
        assert(sevs(a1.ns@, q, es) == e);
        assert(sevs(a2.ns@, q, es) == sevs(a1.ns@, q, es));
        let o = run_block(m, cpol(pol), b, to as nat, f2, fuel);
        assert(mt_ok(m, pol, b, a2.ns@, q, t, seq![], o, fuel, false));
        if let Out::Done(fr, tr, s) = o {
            lemma_pre(m, pol, b, a2.ns@, q, t, r, e, tr, fr, s, s, fuel, fuel, false, false);
            lemma_unmid(m, pol, b, a2.ns@, q, r, e, tr, fr, s, fuel);
        }
    }
}

// ---- the explorer ----

pub const BIN_FUEL: u8 = 8;
/// More terms than this and the segment is refused, which bounds the unfolding.
pub const MAX_TERMS: usize = 200_000;

/// The caller's side of a call that is being unfolded.
pub struct Co<'a> { pub b: &'a Body, pub stops: &'a Vec<usize>, pub f: &'a SF, pub tk: &'a TerminatorKind, pub to: usize }

/// The paths from the head of block `bb` in the frame `f`; a stop at `bb` itself counts unless `first`.
#[verifier::spinoff_prover]
pub fn mt(x: &Mx, b: &Body, stops: &Vec<usize>, a: &mut Arena, facts: &mut Vec<Fact>, f: SF, bb: usize, first: bool, fuel: usize) -> (r: Option<MT>)
    requires tabs_ok(*x.m, *x.tb), old(a).wf(), sf_in(old(a).ns@, f), facts_in(old(a).ns@, old(facts)@),
    ensures
        r matches Some(t) ==> {
            &&& final(a).wf() && ext(*old(a), *final(a)) && final(facts)@ == old(facts)@
            &&& mt_in(final(a).ns@, t) && (stops@.len() == 0 ==> no_stop(t))
            &&& mt_right(*x.m, *x.pol, *b, bb as nat, old(a).ns@, old(facts)@, f, final(a).ns@, t, first)
        },
    decreases fuel, 0nat, MT::Dead, 0nat,
{
    hide(mt_right);
    hide(blk_sim);
    hide(sw_right);
    hide(graft_right);
    hide(fronted);
    hide(no_stop);
    hide(mt_in);
    let ghost (a0, f0, fs0) = (*a, f, facts@);
    if fuel == 0 || a.ns.len() > MAX_TERMS { return None; }
    if !first && is_stop(stops, bb) {
        let t = MT::At(bb, f);
        proof { lemma_at(*x.m, *x.pol, *b, bb, a0.ns@, fs0, f0); }
        return Some(t);
    }
    let mut f = f;
    let mut es: Vec<SE> = Vec::new();
    let st = match step_blk(x, b, bb, a, &mut f, &mut es) { Some(st) => st, None => return None };
    let ghost (a1, f1) = (*a, f);
    proof { lemma_facts_ext(a0, a1, fs0); }
    match st {
        ST::To { to, fact } => {
            let n = facts.len();
            if let Some(x0) = &fact { add_fact(a, facts, x0.t, x0.v); }
            let ghost fs1 = facts@;
            let t = match mt(x, b, stops, a, facts, f, to, false, fuel - 1) { Some(t) => t, None => return None };
            facts.truncate(n);
            proof { assert(facts@ =~= fs0); lemma_sevs_ext(a1, *a, es@); lemma_ext_trans(a0, a1, *a); }
            let t0 = t;
            let ghost gt = t0;
            let t = with_dead(a, &fact, t0);
            let r = with_evs(a, &es, t);
            proof {
                lemma_fronted(a.ns@, es@, t, r);
                assert(fronted_if(a.ns@, fact, es@, gt, r)) by { reveal(fronted); }
                lemma_glue_to(*x.m, *x.pol, *b, bb as nat, a0, a1, *a, f0, f1, fs0, fs1, es@, st, gt, r, first);
            }
            proof { assert(mt_in(a.ns@, r)); assert(facts@ == fs0); assert(stops@.len() == 0 ==> no_stop(r)); assert(mt_right(*x.m, *x.pol, *b, bb as nat, a0.ns@, fs0, f0, a.ns@, r, first)); }
            Some(r)
        },
        ST::Sw { d, br, other } => {
            let t = match mt_sw(x, b, stops, a, facts, &f, d, &br, 0, other, fuel - 1) { Some(t) => t, None => return None };
            proof { assert(br@.skip(0) =~= br@); lemma_sevs_ext(a1, *a, es@); lemma_ext_trans(a0, a1, *a); }
            let r = with_evs(a, &es, t);
            proof {
                lemma_fronted(a.ns@, es@, t, r);
                lemma_glue_sw(*x.m, *x.pol, *b, bb as nat, a0, a1, *a, f0, f1, fs0, es@, st, t, r, first);
            }
            proof { assert(mt_in(a.ns@, r)); assert(facts@ == fs0); assert(stops@.len() == 0 ==> no_stop(r)); assert(mt_right(*x.m, *x.pol, *b, bb as nat, a0.ns@, fs0, f0, a.ns@, r, first)); }
            Some(r)
        },
        ST::Ret => {
            let t = MT::Ret(f);
            proof { lemma_ret_in(a.ns@, f); }
            let r = with_evs(a, &es, t);
            proof {
                lemma_fronted(a.ns@, es@, t, r);
                lemma_ret(*x.m, *x.pol, *b, bb as nat, a0, a1, f0, f1, fs0, es@, r, first);
            }
            proof { assert(mt_in(a.ns@, r)); assert(facts@ == fs0); assert(stops@.len() == 0 ==> no_stop(r)); assert(mt_right(*x.m, *x.pol, *b, bb as nat, a0.ns@, fs0, f0, a.ns@, r, first)); }
            Some(r)
        },
        ST::Call { j, cf, to } => {
            let cb = match t_inst_body(x.m, x.tb, j) { Some(cb) => cb, None => return None };
            let none: Vec<usize> = Vec::new();
            let ct = match mt(x, cb, &none, a, facts, cf, 0, true, fuel - 1) { Some(t) => t, None => return None };
            let ghost a2 = *a;
            proof { lemma_facts_ext(a1, a2, fs0); lemma_sframe_ext(a1, a2, f1); }
            let co = Co { b, stops, f: &f, tk: &b.blocks[bb].terminator.kind, to };
            let t = match graft(x, &co, a, facts, &ct, fuel - 1) { Some(t) => t, None => return None };
            proof { lemma_ext_trans(a1, a2, *a); lemma_sevs_ext(a1, *a, es@); lemma_ext_trans(a0, a1, *a); }
            let r = with_evs(a, &es, t);
            proof {
                lemma_fronted(a.ns@, es@, t, r);
                lemma_glue_call(*x.m, *x.pol, *b, bb as nat, *cb, a0, a1, a2, *a, f0, f1, fs0, es@, st, ct, t, r, first);
            }
            proof { assert(mt_in(a.ns@, r)); assert(facts@ == fs0); assert(stops@.len() == 0 ==> no_stop(r)); assert(mt_right(*x.m, *x.pol, *b, bb as nat, a0.ns@, fs0, f0, a.ns@, r, first)); }
            Some(r)
        },
        ST::Dead => {
            let t = MT::Dead;
            proof { lemma_dead(*x.m, *x.pol, *b, bb as nat, a0, a1, f0, f1, fs0, es@, first); }
            proof { assert(mt_in(a.ns@, t)); assert(ext(a0, *a)); assert(stops@.len() == 0 ==> no_stop(t)); }
            Some(t)
        },
    }
}

proof fn lemma_fronted(ns: Seq<Node>, es: Seq<SE>, t: MT, r: MT)
    requires forall|q: Rho| #[trigger] mend(ns, q, r) == (sevs(ns, q, es) + mend(ns, q, t).0, mend(ns, q, t).1),
    ensures fronted(ns, es, t, r),
{
}

proof fn lemma_ret_in(ns: Seq<Node>, f: SF)
    requires sf_in(ns, f),
    ensures mt_in(ns, MT::Ret(f)), no_stop(MT::Ret(f)),
{
}

proof fn lemma_at(m: MirCrate, pol: Policy, b: Body, bb: usize, ns: Seq<Node>, facts: Seq<Fact>, f: SF)
    requires sf_in(ns, f),
    ensures mt_in(ns, MT::At(bb, f)), mt_right(m, pol, b, bb as nat, ns, facts, f, ns, MT::At(bb, f), false),
{
    let t = MT::At(bb, f);
    assert forall|q: Rho, fuel: nat| facts_ok(ns, q, facts) implies
        mt_ok(m, pol, b, ns, q, t, seq![], #[trigger] run_block(m, cpol(pol), b, bb as nat, sframe(ns, q, f), fuel), fuel, false) by {
        if let Out::Done(fr, tr, _) = run_block(m, cpol(pol), b, bb as nat, sframe(ns, q, f), fuel) {
            let e = Seq::<Event>::empty();
            assert(mend(ns, q, t) == (e, ML::At(bb, f)));
            let o = run_block(m, cpol(pol), b, bb as nat, sframe(ns, q, f), fuel);
            assert(e + tr =~= tr);
            assert(mend(ns, q, t).1->At_0 == bb && mend(ns, q, t).1->At_1 == f);
            assert(passes(m, pol, b, mend(ns, q, t).1->At_0, sframe(ns, q, mend(ns, q, t).1->At_1), fuel, o->Done_0, Seq::<Event>::empty() + o->Done_1, mend(ns, q, t).0));
        }
    }
}

proof fn lemma_ret(m: MirCrate, pol: Policy, b: Body, bb: nat, a0: Arena, a1: Arena, f0: SF, f1: SF, facts: Seq<Fact>, es: Seq<SE>, r: MT, lt: bool)
    requires blk_sim(m, pol, b, bb, a0.ns@, f0, a1.ns@, f1, es, ST::Ret), fronted(a1.ns@, es, MT::Ret(f1), r),
    ensures mt_right(m, pol, b, bb, a0.ns@, facts, f0, a1.ns@, r, lt),
{
    assert forall|q: Rho, fuel: nat| facts_ok(a0.ns@, q, facts) implies
        mt_ok(m, pol, b, a1.ns@, q, r, seq![], #[trigger] run_block(m, cpol(pol), b, bb, sframe(a0.ns@, q, f0), fuel), fuel, lt) by {
        if let Out::Done(fr, tr, _) = run_block(m, cpol(pol), b, bb, sframe(a0.ns@, q, f0), fuel) {
            assert(blk_out(m, pol, b, bb, a1.ns@, q, f1, es, ST::Ret, fuel, fr, tr));
            assert(mend(a1.ns@, q, MT::Ret(f1)) == (Seq::<Event>::empty(), ML::Ret(f1)));
            assert(mend(a1.ns@, q, r) == (sevs(a1.ns@, q, es) + Seq::<Event>::empty(), ML::Ret(f1)));
            assert(sevs(a1.ns@, q, es) + Seq::<Event>::empty() =~= tr);
            assert(Seq::<Event>::empty() + tr =~= tr);
        }
    }
}

proof fn lemma_dead(m: MirCrate, pol: Policy, b: Body, bb: nat, a0: Arena, a1: Arena, f0: SF, f1: SF, facts: Seq<Fact>, es: Seq<SE>, lt: bool)
    requires blk_sim(m, pol, b, bb, a0.ns@, f0, a1.ns@, f1, es, ST::Dead),
    ensures mt_in(a1.ns@, MT::Dead), no_stop(MT::Dead), mt_right(m, pol, b, bb, a0.ns@, facts, f0, a1.ns@, MT::Dead, lt),
{
    assert forall|q: Rho, fuel: nat| facts_ok(a0.ns@, q, facts) implies
        mt_ok(m, pol, b, a1.ns@, q, MT::Dead, seq![], #[trigger] run_block(m, cpol(pol), b, bb, sframe(a0.ns@, q, f0), fuel), fuel, lt) by {
        if let Out::Done(fr, tr, _) = run_block(m, cpol(pol), b, bb, sframe(a0.ns@, q, f0), fuel) {
            assert(blk_out(m, pol, b, bb, a1.ns@, q, f1, es, ST::Dead, fuel, fr, tr));
        }
    }
}

proof fn lemma_if_in(ns: Seq<Node>, c: usize, x: Box<MT>, y: Box<MT>)
    requires c < ns.len(), is_cmp(ns[c as int]), mt_in(ns, *x), mt_in(ns, *y),
    ensures mt_in(ns, MT::If(c, x, y)), no_stop(*x) && no_stop(*y) ==> no_stop(MT::If(c, x, y)),
{
}

/// The switch on `d` among `br` from `k` on.
#[verifier::spinoff_prover]
fn mt_sw(x: &Mx, b: &Body, stops: &Vec<usize>, a: &mut Arena, facts: &mut Vec<Fact>, f: &SF, d: usize, br: &Vec<(u64, usize)>, k: usize, other: usize, fuel: usize) -> (r: Option<MT>)
    requires tabs_ok(*x.m, *x.tb), old(a).wf(), sf_in(old(a).ns@, *f), facts_in(old(a).ns@, old(facts)@), old(a).has(d), k <= br@.len(),
    ensures
        r matches Some(t) ==> {
            &&& final(a).wf() && ext(*old(a), *final(a)) && final(facts)@ == old(facts)@
            &&& mt_in(final(a).ns@, t) && (stops@.len() == 0 ==> no_stop(t))
            &&& sw_right(*x.m, *x.pol, *b, d, br@.skip(k as int), other, old(a).ns@, old(facts)@, *f, final(a).ns@, t)
        },
    decreases fuel, 1nat, MT::Dead, br@.len() - k,
{
    hide(mt_right);
    hide(sw_right);
    hide(no_stop);
    hide(mt_in);
    hide(is_cmp);
    let ghost (a0, fs0, rest) = (*a, facts@, br@.skip(k as int));
    if k == br.len() {
        let g = sf_clone(f);
        let t = match mt(x, b, stops, a, facts, g, other, false, fuel) { Some(t) => t, None => return None };
        proof { lemma_sw_none(*x.m, *x.pol, *b, d, rest, other, a0.ns@, fs0, *f, g, a.ns@, t); }
        return Some(t);
    }
    let (v, to) = br[k];
    let c = bin_c(a, Op::Eq, d, v, BIN_FUEL);
    let ghost a1 = *a;
    proof {
        lemma_facts_ext(a0, a1, fs0);
        lemma_sframe_ext(a0, a1, *f);
        assert(rest[0] == br@[k as int] && rest.drop_first() =~= br@.skip(k + 1));
        assert forall|q: Rho| #[trigger] val(a1.ns@, q, c) == (if val(a1.ns@, q, d) == rest[0].0 { 1u64 } else { 0u64 }) by { lemma_ext_val(a0, a1, q, d); }
    }
    if let Some(w) = known(a, facts, c) {
        let t = if w != 0 {
            let g = sf_clone(f);
            let t = match mt(x, b, stops, a, facts, g, to, false, fuel) { Some(t) => t, None => return None };
            proof { lemma_same_frame(*x.m, *x.pol, *b, to as nat, a1.ns@, fs0, *f, g, a.ns@, t, false); }
            t
        } else {
            match mt_sw(x, b, stops, a, facts, f, d, br, k + 1, other, fuel) { Some(t) => t, None => return None }
        };
        proof {
            lemma_sw_known(*x.m, *x.pol, *b, d, rest, other, a1.ns@, fs0, *f, a.ns@, c, w, t);
            lemma_ext_trans(a0, a1, *a);
            lemma_sw_right_ext(*x.m, *x.pol, *b, d, rest, other, a0, a1, *a, *a, fs0, *f, t);
        }
        return Some(t);
    }
    if !cmp_node(a, c) { return None; }
    let n = facts.len();
    add_fact(a, facts, c, 1);
    let ghost g1 = facts@;
    let g = sf_clone(f);
    let t1 = match mt(x, b, stops, a, facts, g, to, false, fuel) { Some(t) => t, None => return None };
    facts.truncate(n);
    let ghost a2 = *a;
    proof {
        assert(facts@ =~= fs0);
        lemma_same_frame(*x.m, *x.pol, *b, to as nat, a1.ns@, g1, *f, g, a2.ns@, t1, false);
        lemma_facts_ext(a1, a2, fs0);
        lemma_sframe_ext(a1, a2, *f);
    }
    add_fact(a, facts, c, 0);
    let ghost g2 = facts@;
    let t2 = match mt_sw(x, b, stops, a, facts, f, d, br, k + 1, other, fuel) { Some(t) => t, None => return None };
    facts.truncate(n);
    let (b1, b2) = (Box::new(t1), Box::new(t2));
    let t = MT::If(c, b1, b2);
    proof {
        assert(facts@ =~= fs0);
        let a3 = *a;
        lemma_ext_trans(a1, a2, a3);
        lemma_ext_trans(a0, a1, a3);
        lemma_mt_ext(a2, a3, t1);
        assert(a3.ns@[c as int] == a1.ns@[c as int]);
        lemma_if_in(a3.ns@, c, b1, b2);
        lemma_sw_split(*x.m, *x.pol, *b, d, rest, other, a0, a1, a2, a3, fs0, g1, g2, *f, c, t1, t2, t);
    }
    Some(t)
}

/// Frames that denote the same have the same paths.
pub proof fn lemma_same_frame(m: MirCrate, pol: Policy, b: Body, bb: nat, ns: Seq<Node>, facts: Seq<Fact>, f: SF, g: SF, n1: Seq<Node>, t: MT, lt: bool)
    requires mt_right(m, pol, b, bb, ns, facts, g, n1, t, lt), forall|q: Rho| #[trigger] sframe(ns, q, g) == sframe(ns, q, f),
    ensures mt_right(m, pol, b, bb, ns, facts, f, n1, t, lt),
{
    hide(mt_ok);
    hide(sframe);
    assert forall|q: Rho, fuel: nat| facts_ok(ns, q, facts) implies
        mt_ok(m, pol, b, n1, q, t, seq![], #[trigger] run_block(m, cpol(pol), b, bb, sframe(ns, q, f), fuel), fuel, lt) by {
        assert(sframe(ns, q, g) == sframe(ns, q, f));
        assert(mt_ok(m, pol, b, n1, q, t, seq![], run_block(m, cpol(pol), b, bb, sframe(ns, q, g), fuel), fuel, lt));
    }
}

proof fn lemma_sw_none(m: MirCrate, pol: Policy, b: Body, d: usize, br: Seq<(u64, usize)>, other: usize, ns: Seq<Node>, facts: Seq<Fact>, f: SF, g: SF, n1: Seq<Node>, t: MT)
    requires br.len() == 0, mt_right(m, pol, b, other as nat, ns, facts, g, n1, t, false), forall|q: Rho| #[trigger] sframe(ns, q, g) == sframe(ns, q, f),
    ensures sw_right(m, pol, b, d, br, other, ns, facts, f, n1, t),
{
    hide(mt_ok);
    hide(sframe);
    lemma_same_frame(m, pol, b, other as nat, ns, facts, f, g, n1, t, false);
    assert forall|q: Rho, fuel: nat| facts_ok(ns, q, facts) implies
        mt_ok(m, pol, b, n1, q, t, seq![], #[trigger] run_block(m, cpol(pol), b, sw_to(br, other, val(ns, q, d)) as nat, sframe(ns, q, f), fuel), fuel, false) by {
        assert(mt_ok(m, pol, b, n1, q, t, seq![], run_block(m, cpol(pol), b, other as nat, sframe(ns, q, f), fuel), fuel, false));
    }
}

/// `mt_right` from the larger arena `a1`.
proof fn lemma_mt_right_up(m: MirCrate, pol: Policy, b: Body, bb: nat, a0: Arena, a1: Arena, a2: Arena, a3: Arena, facts: Seq<Fact>, f: SF, t: MT, lt: bool)
    requires ext(a0, a1), ext(a2, a3), facts_in(a0.ns@, facts), sf_in(a0.ns@, f), mt_in(a2.ns@, t), mt_right(m, pol, b, bb, a0.ns@, facts, f, a2.ns@, t, lt),
    ensures mt_right(m, pol, b, bb, a1.ns@, facts, f, a3.ns@, t, lt),
{
    hide(mt_ok);
    lemma_facts_ext(a0, a1, facts);
    lemma_sframe_ext(a0, a1, f);
    assert forall|q: Rho, fuel: nat| facts_ok(a1.ns@, q, facts) implies
        mt_ok(m, pol, b, a3.ns@, q, t, seq![], #[trigger] run_block(m, cpol(pol), b, bb, sframe(a1.ns@, q, f), fuel), fuel, lt) by {
        assert(facts_ok(a0.ns@, q, facts));
        assert(sframe(a1.ns@, q, f) == sframe(a0.ns@, q, f));
        lemma_ok_ext(m, pol, b, a2, a3, q, t, seq![], run_block(m, cpol(pol), b, bb, sframe(a0.ns@, q, f), fuel), fuel, lt);
    }
}

proof fn lemma_with_fact_up(a0: Arena, a1: Arena, facts: Seq<Fact>, c: usize, v: u64, g: Seq<Fact>)
    requires ext(a0, a1), facts_in(a0.ns@, facts), facts_in(a0.ns@, g), c < a0.ns@.len(), with_fact(a0.ns@, facts, c, v, g),
    ensures with_fact(a1.ns@, facts, c, v, g),
{
    lemma_facts_ext(a0, a1, facts);
    lemma_facts_ext(a0, a1, g);
    assert forall|q: Rho| facts_ok(a1.ns@, q, facts) && val(a1.ns@, q, c) == v implies #[trigger] facts_ok(a1.ns@, q, g) by {
        lemma_ext_val(a0, a1, q, c);
        assert(facts_ok(a0.ns@, q, facts));
        assert(facts_ok(a0.ns@, q, g));
    }
}

/// Both sides of a split on `c`, the first explored from `a1` to `a2`, the second from `a2` to `a3`.
proof fn lemma_sw_split(m: MirCrate, pol: Policy, b: Body, d: usize, br: Seq<(u64, usize)>, other: usize, a0: Arena, a1: Arena, a2: Arena, a3: Arena, facts: Seq<Fact>, g1: Seq<Fact>, g2: Seq<Fact>, f: SF, c: usize, x: MT, y: MT, t: MT)
    requires
        ext(a0, a1), ext(a1, a2), ext(a2, a3), br.len() > 0, d < a0.ns@.len(), c < a1.ns@.len(),
        facts_in(a0.ns@, facts), facts_in(a1.ns@, g1), sf_in(a0.ns@, f), sf_in(a1.ns@, f), mt_in(a2.ns@, x), mt_in(a3.ns@, t),
        with_fact(a1.ns@, facts, c, 1, g1), with_fact(a2.ns@, facts, c, 0, g2),
        forall|q: Rho| #[trigger] val(a1.ns@, q, c) == (if val(a1.ns@, q, d) == br[0].0 { 1u64 } else { 0u64 }),
        mt_right(m, pol, b, br[0].1 as nat, a1.ns@, g1, f, a2.ns@, x, false),
        sw_right(m, pol, b, d, br.drop_first(), other, a2.ns@, g2, f, a3.ns@, y),
        t matches MT::If(c1, x1, y1) && c1 == c && *x1 == x && *y1 == y,
    ensures sw_right(m, pol, b, d, br, other, a0.ns@, facts, f, a3.ns@, t),
{
    hide(mt_right);
    hide(sw_right);
    hide(mt_in);
    lemma_facts_ext(a0, a1, facts);
    lemma_with_fact_up(a1, a2, facts, c, 1, g1);
    lemma_mt_right_up(m, pol, b, br[0].1 as nat, a1, a2, a2, a3, g1, f, x, false);
    assert forall|q: Rho| #[trigger] val(a2.ns@, q, c) == (if val(a2.ns@, q, d) == br[0].0 { 1u64 } else { 0u64 }) by {
        lemma_ext_val(a1, a2, q, c);
        lemma_ext_val(a1, a2, q, d);
        assert(val(a1.ns@, q, c) == (if val(a1.ns@, q, d) == br[0].0 { 1u64 } else { 0u64 }));
    }
    assert forall|q: Rho| #[trigger] val(a3.ns@, q, c) == val(a2.ns@, q, c) by { lemma_ext_val(a2, a3, q, c); }
    lemma_sw_if(m, pol, b, d, br, other, a2.ns@, facts, g1, g2, f, a3.ns@, c, x, y, t);
    lemma_ext_trans(a0, a1, a2);
    lemma_ext_refl(a3);
    lemma_sw_right_ext(m, pol, b, d, br, other, a0, a2, a3, a3, facts, f, t);
}

proof fn lemma_ext_refl(a: Arena)
    ensures ext(a, a),
{
}

/// The callee's paths `ct` with the caller's own from each return on.
#[verifier::spinoff_prover]
fn graft(x: &Mx, co: &Co, a: &mut Arena, facts: &mut Vec<Fact>, ct: &MT, fuel: usize) -> (r: Option<MT>)
    requires tabs_ok(*x.m, *x.tb), old(a).wf(), sf_in(old(a).ns@, *co.f), facts_in(old(a).ns@, old(facts)@), mt_in(old(a).ns@, *ct),
    ensures
        r matches Some(t) ==> {
            &&& final(a).wf() && ext(*old(a), *final(a)) && final(facts)@ == old(facts)@
            &&& mt_in(final(a).ns@, t) && (co.stops@.len() == 0 ==> no_stop(t))
            &&& graft_right(*x.m, *x.pol, *co.b, old(a).ns@, old(facts)@, *co.f, *co.tk, co.to, *ct, final(a).ns@, t)
        },
    decreases fuel, 2nat, *ct, 0nat,
{
    hide(mt_right);
    hide(graft_right);
    hide(fronted);
    hide(is_cmp);
    let ghost (a0, fs0) = (*a, facts@);
    if a.ns.len() > MAX_TERMS { return None; }
    match ct {
        MT::Ev(e, y) => {
            let y1 = match graft(x, co, a, facts, &**y, fuel) { Some(t) => t, None => return None };
            let e1 = *e;
            let b1 = Box::new(y1);
            let t = MT::Ev(e1, b1);
            proof {
                assert forall|q: Rho| #[trigger] sev(a.ns@, q, *e) == sev(a0.ns@, q, *e) by { lemma_ext_val(a0, *a, q, e.a); lemma_ext_val(a0, *a, q, e.b); }
                lemma_graft_ev(*x.m, *x.pol, *co.b, a0.ns@, fs0, *co.f, *co.tk, co.to, *e, **y, *ct, a.ns@, y1, t);
                assert(mt_in(a.ns@, *b1));
            }
            Some(t)
        },
        MT::If(c, y, z) => {
            let c = *c;
            let is = cmp_node(a, c);
            proof { assert(is); }
            let n = facts.len();
            add_fact(a, facts, c, 1);
            let ghost g1 = facts@;
            let y1 = match graft(x, co, a, facts, &**y, fuel) { Some(t) => t, None => return None };
            facts.truncate(n);
            let ghost a1 = *a;
            proof { assert(facts@ =~= fs0); lemma_facts_ext(a0, a1, fs0); lemma_sframe_ext(a0, a1, *co.f); lemma_mt_ext(a0, a1, **z); }
            add_fact(a, facts, c, 0);
            let ghost g2 = facts@;
            let z1 = match graft(x, co, a, facts, &**z, fuel) { Some(t) => t, None => return None };
            facts.truncate(n);
            let (b1, b2) = (Box::new(y1), Box::new(z1));
            let t = MT::If(c, b1, b2);
            proof {
                assert(facts@ =~= fs0);
                let a2 = *a;
                lemma_ext_trans(a0, a1, a2);
                lemma_mt_ext(a1, a2, y1);
                assert(a2.ns@[c as int] == a0.ns@[c as int]);
                lemma_if_in(a2.ns@, c, b1, b2);
                lemma_graft_split(*x.m, *x.pol, *co.b, a0, a1, a2, fs0, g1, g2, *co.f, *co.tk, co.to, c, **y, **z, *ct, y1, z1, t);
            }
            Some(t)
        },
        MT::Ret(cg) => {
            let mut es: Vec<SE> = Vec::new();
            let mut f1 = sf_clone(co.f);
            let ghost g = f1;
            proof { assert(es@ =~= seq![]); }
            if fuel == 0 || !sym_ret(x.m, x.tb, a, &mut f1, co.tk, cg, &mut es) { return None; }
            let ghost (a1, f2) = (*a, f1);
            proof { lemma_facts_ext(a0, a1, fs0); }
            let t = match mt(x, co.b, co.stops, a, facts, f1, co.to, false, fuel - 1) { Some(t) => t, None => return None };
            proof { lemma_sevs_ext(a1, *a, es@); lemma_ext_trans(a0, a1, *a); }
            let r = with_evs(a, &es, t);
            proof {
                lemma_fronted(a.ns@, es@, t, r);
                assert forall|q: Rho| (#[trigger] after_call(*co.tk, sframe(a0.ns@, q, *co.f), sframe(a0.ns@, q, *cg))) is Some
                    implies aft(a0.ns@, q, a1.ns@, f2, es@, after_call(*co.tk, sframe(a0.ns@, q, *co.f), sframe(a0.ns@, q, *cg))->Some_0) by {
                    assert(sframe(a0.ns@, q, g) == sframe(a0.ns@, q, *co.f));
                    assert(after_call(*co.tk, sframe(a0.ns@, q, g), sframe(a0.ns@, q, *cg)) is Some);
                }
                lemma_graft_ret(*x.m, *x.pol, *co.b, a0, a1, *a, fs0, *co.f, f2, *co.tk, co.to, *cg, es@, t, r);
            }
            Some(r)
        },
        MT::Dead => {
            proof { lemma_graft_dead(*x.m, *x.pol, *co.b, a0.ns@, fs0, *co.f, *co.tk, co.to); }
            Some(MT::Dead)
        },
        MT::At(_, _) => None,
    }
}

proof fn lemma_graft_dead(m: MirCrate, pol: Policy, b: Body, ns: Seq<Node>, facts: Seq<Fact>, f: SF, tk: TerminatorKind, to: usize)
    ensures graft_right(m, pol, b, ns, facts, f, tk, to, MT::Dead, ns, MT::Dead),
{
    assert forall|q: Rho, f2: Frame| !ret_to(ns, q, f, tk, MT::Dead, f2) by { assert(mend(ns, q, MT::Dead).1 is Dead); }
}

proof fn lemma_graft_split(m: MirCrate, pol: Policy, b: Body, a0: Arena, a1: Arena, a2: Arena, facts: Seq<Fact>, g1: Seq<Fact>, g2: Seq<Fact>, f: SF, tk: TerminatorKind, to: usize, c: usize, y: MT, z: MT, ct: MT, y1: MT, z1: MT, t: MT)
    requires
        ext(a0, a1), ext(a1, a2), facts_in(a0.ns@, facts), facts_in(a0.ns@, g1), sf_in(a0.ns@, f), c < a0.ns@.len(),
        mt_in(a0.ns@, ct), mt_in(a0.ns@, y), mt_in(a0.ns@, z), mt_in(a1.ns@, y1), mt_in(a2.ns@, t),
        forall|q: Rho| #[trigger] val(a0.ns@, q, c) <= 1,
        with_fact(a0.ns@, facts, c, 1, g1), with_fact(a1.ns@, facts, c, 0, g2),
        graft_right(m, pol, b, a0.ns@, g1, f, tk, to, y, a1.ns@, y1),
        graft_right(m, pol, b, a1.ns@, g2, f, tk, to, z, a2.ns@, z1),
        ct matches MT::If(c0, y0, z0) && c0 == c && *y0 == y && *z0 == z,
        t matches MT::If(c0, y0, z0) && c0 == c && *y0 == y1 && *z0 == z1,
    ensures graft_right(m, pol, b, a0.ns@, facts, f, tk, to, ct, a2.ns@, t),
{
    hide(graft_right);
    hide(mt_in);
    lemma_with_fact_up(a0, a1, facts, c, 1, g1);
    lemma_graft_up(m, pol, b, a0, a1, a1, a2, g1, f, tk, to, y, y1);
    assert forall|q: Rho| #[trigger] val(a1.ns@, q, c) <= 1 by { lemma_ext_val(a0, a1, q, c); assert(val(a0.ns@, q, c) <= 1); }
    assert forall|q: Rho| #[trigger] val(a2.ns@, q, c) == val(a1.ns@, q, c) by { lemma_ext_val(a1, a2, q, c); }
    lemma_graft_if(m, pol, b, a1.ns@, facts, g1, g2, f, tk, to, c, y, z, ct, a2.ns@, y1, z1, t);
    lemma_ext_refl(a2);
    lemma_graft_ext(m, pol, b, a0, a1, a2, a2, facts, f, tk, to, ct, t);
}

proof fn lemma_graft_up(m: MirCrate, pol: Policy, b: Body, a0: Arena, a1: Arena, a2: Arena, a3: Arena, facts: Seq<Fact>, f: SF, tk: TerminatorKind, to: usize, t: MT, t1: MT)
    requires
        ext(a0, a1), ext(a2, a3), facts_in(a0.ns@, facts), sf_in(a0.ns@, f), mt_in(a0.ns@, t), mt_in(a2.ns@, t1),
        graft_right(m, pol, b, a0.ns@, facts, f, tk, to, t, a2.ns@, t1),
    ensures graft_right(m, pol, b, a1.ns@, facts, f, tk, to, t, a3.ns@, t1),
{
    hide(mt_ok);
    hide(mend);
    hide(sframe);
    lemma_facts_ext(a0, a1, facts);
    lemma_sframe_ext(a0, a1, f);
    lemma_mt_ext(a0, a1, t);
    assert forall|q: Rho, fuel: nat, f2: Frame| #[trigger] facts_ok(a1.ns@, q, facts) && ret_to(a1.ns@, q, f, tk, t, f2) implies
        mt_ok(m, pol, b, a3.ns@, q, t1, mend(a1.ns@, q, t).0 + ret_ev(a1.ns@, q, f, tk, t), #[trigger] run_block(m, cpol(pol), b, to as nat, f2, fuel), fuel, false) by {
        assert(facts_ok(a0.ns@, q, facts));
        assert(mend(a1.ns@, q, t) == mend(a0.ns@, q, t));
        assert(sframe(a1.ns@, q, f) == sframe(a0.ns@, q, f));
        assert(ret_to(a0.ns@, q, f, tk, t, f2));
        lemma_ok_ext(m, pol, b, a2, a3, q, t1, mend(a0.ns@, q, t).0 + ret_ev(a0.ns@, q, f, tk, t), run_block(m, cpol(pol), b, to as nat, f2, fuel), fuel, false);
    }
}

} // verus!
