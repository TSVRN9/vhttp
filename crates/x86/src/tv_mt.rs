//! The MIR side of a segment (docs/x86/design.md §8): runs a body symbolically from a block to its returns and to the
//! blocks that have cuts, calls of loop-free bodies unfolded in place, and gives every path as a tree: its events, its splits
//! on switch values, and where it ends: a return, a block that has a cut, or a call that the machine code makes too (`tv_kont`).
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
pub use crate::tv_fork::mt;
use crate::tv_kont::*;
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
use ctmir::sem::{exec_stmts, inst_body, mir_run, run_block, step_term, CallPolicy, Out, Step};
use vstd::prelude::*;

verus! {

/// Where a path ends: a return in a frame; the head of a block that has a cut; a call that the machine code makes too; no run.
pub enum ML { Ret(SF), At(usize, SF), Call(CL), Dead }

/// An event; a split on a 0/1 term (1: left); the end.
pub enum MT { Ev(SE, Box<MT>), If(usize, Box<MT>, Box<MT>), End(ML) }

/// The events and the end of the path `q` takes.
pub open spec fn mend(ns: Seq<Node>, q: Rho, t: MT) -> (Seq<Event>, ML)
    decreases t,
{
    match t {
        MT::Ev(e, x) => { let r = mend(ns, q, *x); (seq![sev(ns, q, e)] + r.0, r.1) },
        MT::If(i, x, y) => if val(ns, q, i) != 0 { mend(ns, q, *x) } else { mend(ns, q, *y) },
        MT::End(l) => (seq![], l),
    }
}

pub open spec fn ml_in(ns: Seq<Node>, l: ML) -> bool {
    match l { ML::Ret(f) | ML::At(_, f) => sf_in(ns, f), ML::Call(c) => cl_in(ns, c), ML::Dead => true }
}

pub open spec fn mt_in(ns: Seq<Node>, t: MT) -> bool
    decreases t,
{
    match t {
        MT::Ev(e, x) => e.a < ns.len() && e.b < ns.len() && mt_in(ns, *x),
        MT::If(i, x, y) => i < ns.len() && is_cmp(ns[i as int]) && mt_in(ns, *x) && mt_in(ns, *y),
        MT::End(l) => ml_in(ns, l),
    }
}

/// What the MIR run still does from the end `l` of a path, by its weight `w` (`tv_kont::pw`): it returns in `fr`, after the events `tr`. `b` is
/// the body the path's cuts are in.
pub open spec fn todo(m: MirCrate, cp: CallPolicy, b: Body, ns: Seq<Node>, q: Rho, l: ML, w: nat, fr: Frame, tr: Seq<Event>) -> bool {
    match l {
        ML::Ret(g) => fr == sframe(ns, q, g) && tr == Seq::<Event>::empty(),
        ML::At(k, g) => exists|n: nat| #[trigger] ran(m, cp, b, k as nat, sframe(ns, q, g), n, fr, tr) && pw(n) <= w,
        ML::Call(c) => calls(m, cp, kvs(m, ns, q, c.ks@), c.j as nat, sframe(ns, q, c.cf), w, fr, tr),
        ML::Dead => false,
    }
}

/// `t` describes a run of weight `w` that returns in `fr` with the events `tr`: its path's events come first, then `todo`.
pub open spec fn tdone(m: MirCrate, cp: CallPolicy, b: Body, ns: Seq<Node>, q: Rho, t: MT, w: nat, fr: Frame, tr: Seq<Event>) -> bool {
    let (e, l) = mend(ns, q, t);
    &&& e.len() <= tr.len() && tr.take(e.len() as int) == e
    &&& todo(m, cp, b, ns, q, l, w, fr, tr.skip(e.len() as int))
}

pub open spec fn mt_ok(m: MirCrate, pol: Policy, b: Body, ns: Seq<Node>, q: Rho, t: MT, o: Out, w: int) -> bool {
    o matches Out::Done(fr, tr, _) ==> w >= 0 && tdone(m, cpol(pol), b, ns, q, t, w as nat, fr, tr)
}

/// The weight of a run with `fuel`, less one if it has gone past a block (`lt`).
pub open spec fn wt_of(fuel: nat, lt: bool) -> int { pw(fuel) - (if lt { 1int } else { 0 }) }

/// **What the MIR explorer claims** of `t`, from block `bb` in the frame `f` under `facts`.
pub open spec fn mt_right(m: MirCrate, pol: Policy, b: Body, bb: nat, n0: Seq<Node>, facts: Seq<Fact>, f: SF, n1: Seq<Node>, t: MT, lt: bool) -> bool {
    forall|q: Rho, fuel: nat| facts_ok(n0, q, facts) ==>
        mt_ok(m, pol, b, n1, q, t, #[trigger] run_block(m, cpol(pol), b, bb, sframe(n0, q, f), fuel), wt_of(fuel, lt))
}

// ---- arenas ----

pub proof fn lemma_todo_ext(m: MirCrate, cp: CallPolicy, b: Body, a1: Arena, a2: Arena, q: Rho, l: ML, w: nat, fr: Frame, tr: Seq<Event>)
    requires ext(a1, a2), ml_in(a1.ns@, l),
    ensures ml_in(a2.ns@, l), todo(m, cp, b, a2.ns@, q, l, w, fr, tr) == todo(m, cp, b, a1.ns@, q, l, w, fr, tr),
{
    hide(calls);
    hide(ran);
    hide(sframe);
    match l {
        ML::Ret(f) | ML::At(_, f) => { lemma_sframe_ext(a1, a2, f); assert(sframe(a2.ns@, q, f) == sframe(a1.ns@, q, f)); },
        ML::Call(c) => {
            lemma_sframe_ext(a1, a2, c.cf);
            lemma_kvs_ext(m, a1, a2, c.ks@);
            assert(sframe(a2.ns@, q, c.cf) == sframe(a1.ns@, q, c.cf));
            assert(kvs(m, a2.ns@, q, c.ks@) == kvs(m, a1.ns@, q, c.ks@));
        },
        ML::Dead => {},
    }
}

proof fn lemma_mend_ext(a: Arena, b: Arena, t: MT, q: Rho)
    requires ext(a, b), mt_in(a.ns@, t),
    ensures mt_in(b.ns@, t), mend(b.ns@, q, t) == mend(a.ns@, q, t), ml_in(a.ns@, mend(a.ns@, q, t).1),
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
        MT::End(ML::Ret(f)) | MT::End(ML::At(_, f)) => lemma_sframe_ext(a, b, f),
        MT::End(ML::Call(c)) => { lemma_sframe_ext(a, b, c.cf); lemma_kvs_ext(arbitrary(), a, b, c.ks@); },
        MT::End(ML::Dead) => {},
    }
}

pub proof fn lemma_mt_ext(a: Arena, b: Arena, t: MT)
    requires ext(a, b), mt_in(a.ns@, t),
    ensures
        mt_in(b.ns@, t),
        forall|q: Rho| #[trigger] mend(b.ns@, q, t) == mend(a.ns@, q, t),
        forall|q: Rho| ml_in(a.ns@, (#[trigger] mend(a.ns@, q, t)).1),
{
    lemma_mend_ext(a, b, t, rho0());
    assert forall|q: Rho| #[trigger] mend(b.ns@, q, t) == mend(a.ns@, q, t) by { lemma_mend_ext(a, b, t, q); }
    assert forall|q: Rho| ml_in(a.ns@, (#[trigger] mend(a.ns@, q, t)).1) by { lemma_mend_ext(a, b, t, q); }
}

pub proof fn lemma_tdone_ext(m: MirCrate, cp: CallPolicy, b: Body, a1: Arena, a2: Arena, q: Rho, t: MT, w: nat, fr: Frame, tr: Seq<Event>)
    requires ext(a1, a2), mt_in(a1.ns@, t),
    ensures tdone(m, cp, b, a2.ns@, q, t, w, fr, tr) == tdone(m, cp, b, a1.ns@, q, t, w, fr, tr),
{
    hide(todo);
    lemma_mt_ext(a1, a2, t);
    assert(mend(a2.ns@, q, t) == mend(a1.ns@, q, t));
    let (e, l) = mend(a1.ns@, q, t);
    assert(ml_in(a1.ns@, l));
    lemma_todo_ext(m, cp, b, a1, a2, q, l, w, fr, tr.skip(e.len() as int));
}

proof fn lemma_ok_ext(m: MirCrate, pol: Policy, b: Body, a1: Arena, a2: Arena, q: Rho, t: MT, o: Out, w: int)
    requires ext(a1, a2), mt_in(a1.ns@, t), mt_ok(m, pol, b, a1.ns@, q, t, o, w),
    ensures mt_ok(m, pol, b, a2.ns@, q, t, o, w),
{
    hide(tdone);
    if let Out::Done(fr, tr, _) = o { lemma_tdone_ext(m, cpol(pol), b, a1, a2, q, t, w as nat, fr, tr); }
}

// ---- weights and events in front ----

pub proof fn lemma_todo_up(m: MirCrate, cp: CallPolicy, b: Body, ns: Seq<Node>, q: Rho, l: ML, w: nat, w2: nat, fr: Frame, tr: Seq<Event>)
    requires todo(m, cp, b, ns, q, l, w, fr, tr), w <= w2,
    ensures todo(m, cp, b, ns, q, l, w2, fr, tr),
{
    hide(ran);
    hide(sframe);
    match l {
        ML::At(k, g) => { let n = choose|n: nat| #[trigger] ran(m, cp, b, k as nat, sframe(ns, q, g), n, fr, tr) && pw(n) <= w; assert(ran(m, cp, b, k as nat, sframe(ns, q, g), n, fr, tr) && pw(n) <= w2); },
        ML::Call(c) => lemma_calls_up(m, cp, kvs(m, ns, q, c.ks@), c.j as nat, sframe(ns, q, c.cf), w, w2, fr, tr),
        _ => {},
    }
}

/// `r` is `t` with the events `pre` in front.
proof fn lemma_pre(m: MirCrate, cp: CallPolicy, b: Body, ns: Seq<Node>, q: Rho, t: MT, r: MT, pre: Seq<Event>, w: nat, w2: nat, fr: Frame, tr: Seq<Event>)
    requires tdone(m, cp, b, ns, q, t, w, fr, tr), mend(ns, q, r) == (pre + mend(ns, q, t).0, mend(ns, q, t).1), w <= w2,
    ensures tdone(m, cp, b, ns, q, r, w2, fr, pre + tr),
{
    hide(todo);
    let (e, l) = mend(ns, q, t);
    assert((pre + tr).skip((pre + e).len() as int) =~= tr.skip(e.len() as int));
    assert((pre + tr).take((pre + e).len() as int) =~= pre + tr.take(e.len() as int));
    lemma_todo_up(m, cp, b, ns, q, l, w, w2, fr, tr.skip(e.len() as int));
}

/// The run without its path's first event.
pub proof fn lemma_ev(m: MirCrate, cp: CallPolicy, b: Body, ns: Seq<Node>, q: Rho, e: SE, y: Box<MT>, w: nat, fr: Frame, tr: Seq<Event>)
    requires tdone(m, cp, b, ns, q, MT::Ev(e, y), w, fr, tr),
    ensures tr.len() > 0, tr == seq![sev(ns, q, e)] + tr.skip(1), tdone(m, cp, b, ns, q, *y, w, fr, tr.skip(1)),
{
    hide(todo);
    let e1 = mend(ns, q, *y).0;
    let p = seq![sev(ns, q, e)] + e1;
    assert(mend(ns, q, MT::Ev(e, y)) == (p, mend(ns, q, *y).1));
    assert(tr[0] == tr.take(p.len() as int)[0]);
    assert(tr =~= seq![sev(ns, q, e)] + tr.skip(1));
    assert(tr.skip(1).take(e1.len() as int) =~= tr.take(p.len() as int).skip(1));
    assert(p.skip(1) =~= e1);
    assert(tr.skip(1).skip(e1.len() as int) =~= tr.skip(p.len() as int));
}

pub proof fn lemma_end(m: MirCrate, cp: CallPolicy, b: Body, ns: Seq<Node>, q: Rho, l: ML, w: nat, fr: Frame, tr: Seq<Event>)
    ensures tdone(m, cp, b, ns, q, MT::End(l), w, fr, tr) == todo(m, cp, b, ns, q, l, w, fr, tr),
{
    assert(tr.take(0) =~= Seq::<Event>::empty());
    assert(tr.skip(0) =~= tr);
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
    ensures mt_in(a.ns@, r), forall|q: Rho| #[trigger] mend(a.ns@, q, r) == (sevs(a.ns@, q, es@) + mend(a.ns@, q, t).0, mend(a.ns@, q, t).1),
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
            k <= es@.len(), evs_in(a.ns@, es@), mt_in(a.ns@, t),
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

/// What stays fixed: the dump, its lookups and the policy; `rows`: the instances whose calls are left to their rows.
pub struct Mx<'a> { pub m: &'a MirCrate, pub tb: &'a Tabs, pub pol: &'a Policy, pub rows: &'a Vec<usize> }

// ---- one block ----

/// Statements and terminator of one block, as a completed run of it goes on.
pub open spec fn blk_sim(m: MirCrate, pol: Policy, b: Body, bb: nat, n0: Seq<Node>, f0: SF, n1: Seq<Node>, f1: SF, es: Seq<SE>, st: ST) -> bool {
    forall|q: Rho, fuel: nat| (#[trigger] run_block(m, cpol(pol), b, bb, sframe(n0, q, f0), fuel)) matches Out::Done(fr, tr, _)
        ==> blk_out(m, pol, b, bb, n1, q, f1, es, st, fuel, fr, tr)
}

pub open spec fn blk_out(m: MirCrate, pol: Policy, b: Body, bb: nat, n1: Seq<Node>, q: Rho, f1: SF, es: Seq<SE>, st: ST, fuel: nat, fr: Frame, tr: Seq<Event>) -> bool {
    fuel > 0 && match st {
        ST::To { to, facts } => facts_ok(n1, q, facts@)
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

/// The same on the runs that meet `fs`.
pub open spec fn fronted_if(ns: Seq<Node>, fs: Seq<Fact>, es: Seq<SE>, t: MT, r: MT) -> bool {
    forall|q: Rho| facts_ok(ns, q, fs) ==> #[trigger] mend(ns, q, r) == (sevs(ns, q, es) + mend(ns, q, t).0, mend(ns, q, t).1)
}

/// `t` behind the condition of an `Assert`, whose other side panics: the machine side then runs under that fact as well.
fn with_dead(a: &Arena, fact: &Option<Fact>, t: MT) -> (r: MT)
    requires a.wf(), mt_in(a.ns@, t), fact matches Some(x) ==> x.t < a.ns@.len(),
    ensures
        mt_in(a.ns@, r),
        forall|q: Rho| (*fact matches Some(x) ==> val(a.ns@, q, x.t) == x.v) ==> #[trigger] mend(a.ns@, q, r) == mend(a.ns@, q, t),
{
    match fact {
        Some(x) => {
            if !cmp_node(a, x.t) { return t; }
            let (b, d) = (Box::new(t), Box::new(MT::End(ML::Dead)));
            let r = if x.v != 0 { MT::If(x.t, b, d) } else { MT::If(x.t, d, b) };
            proof {
                assert forall|q: Rho| val(a.ns@, q, x.t) == x.v implies #[trigger] mend(a.ns@, q, r) == mend(a.ns@, q, t) by {}
                assert(mt_in(a.ns@, *d) && mt_in(a.ns@, *b));
                lemma_if_in(a.ns@, x.t, b, d);
                lemma_if_in(a.ns@, x.t, d, b);
            }
            r
        },
        None => t,
    }
}

/// `with_dead` for each of `fs`.
fn with_deads(a: &Arena, fs: &Vec<Fact>, t: MT) -> (r: MT)
    requires a.wf(), mt_in(a.ns@, t), facts_in(a.ns@, fs@),
    ensures mt_in(a.ns@, r), forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] mend(a.ns@, q, r) == mend(a.ns@, q, t),
{
    let ghost t0 = t;
    let mut t = t;
    let mut k: usize = fs.len();
    while k > 0
        invariant a.wf(), k <= fs@.len(), mt_in(a.ns@, t), facts_in(a.ns@, fs@), forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] mend(a.ns@, q, t) == mend(a.ns@, q, t0),
        decreases k,
    {
        k -= 1;
        let ghost t1 = t;
        proof { assert(fs@[k as int].t < a.ns@.len()); }
        t = with_dead(a, &Some(Fact { t: fs[k].t, v: fs[k].v }), t);
        proof {
            assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] mend(a.ns@, q, t) == mend(a.ns@, q, t0) by {
                assert(val(a.ns@, q, fs@[k as int].t) == fs@[k as int].v);
                assert(mend(a.ns@, q, t1) == mend(a.ns@, q, t0));
            }
        }
    }
    t
}

/// `add_fact` for each of `more`.
fn add_facts(a: &Arena, facts: &mut Vec<Fact>, more: &Vec<Fact>)
    requires a.wf(), facts_in(a.ns@, old(facts)@), facts_in(a.ns@, more@),
    ensures
        facts_in(a.ns@, final(facts)@), final(facts)@.len() >= old(facts)@.len(), final(facts)@.take(old(facts)@.len() as int) == old(facts)@,
        forall|q: Rho| #[trigger] facts_ok(a.ns@, q, final(facts)@) <== facts_ok(a.ns@, q, old(facts)@) && facts_ok(a.ns@, q, more@),
{
    let ghost f0 = facts@;
    let mut k: usize = 0;
    proof { assert(f0.take(f0.len() as int) =~= f0); }
    while k < more.len()
        invariant
            a.wf(), k <= more@.len(), facts_in(a.ns@, facts@), facts_in(a.ns@, more@), facts@.len() >= f0.len(), facts@.take(f0.len() as int) == f0,
            forall|q: Rho| #[trigger] facts_ok(a.ns@, q, facts@) <== facts_ok(a.ns@, q, f0) && facts_ok(a.ns@, q, more@),
        decreases more@.len() - k,
    {
        let ghost f1 = facts@;
        proof { assert(more@[k as int].t < a.ns@.len()); }
        add_fact(a, facts, more[k].t, more[k].v);
        proof {
            assert(facts@.take(f0.len() as int) =~= facts@.take(f1.len() as int).take(f0.len() as int));
            assert forall|q: Rho| facts_ok(a.ns@, q, f0) && facts_ok(a.ns@, q, more@) implies #[trigger] facts_ok(a.ns@, q, facts@) by {
                assert(facts_ok(a.ns@, q, f1));
                assert(val(a.ns@, q, more@[k as int].t) == more@[k as int].v);
            }
        }
        k += 1;
    }
}

/// After a jump: `t` from block `to` under the facts `f1`, which hold there.
proof fn lemma_glue_to(m: MirCrate, pol: Policy, b: Body, bb: nat, a0: Arena, a1: Arena, a2: Arena, f0: SF, f1: SF, facts: Seq<Fact>, facts1: Seq<Fact>, es: Seq<SE>, st: ST, t: MT, r: MT, lt: bool)
    requires
        ext(a0, a1), ext(a1, a2), facts_in(a0.ns@, facts), evs_in(a1.ns@, es),
        blk_sim(m, pol, b, bb, a0.ns@, f0, a1.ns@, f1, es, st),
        st matches ST::To { to, facts: g } && mt_right(m, pol, b, to as nat, a1.ns@, facts1, f1, a2.ns@, t, false)
            && forall|q: Rho| #[trigger] facts_ok(a1.ns@, q, facts1) <== facts_ok(a1.ns@, q, facts) && facts_ok(a1.ns@, q, g@),
        fronted_if(a2.ns@, st->To_facts@, es, t, r), facts_in(a1.ns@, st->To_facts@),
    ensures mt_right(m, pol, b, bb, a0.ns@, facts, f0, a2.ns@, r, lt),
{
    hide(tdone);
    hide(run_block);
    lemma_facts_ext(a0, a1, facts);
    lemma_sevs_ext(a1, a2, es);
    let to = st->To_to;
    assert forall|q: Rho, fuel: nat| facts_ok(a0.ns@, q, facts) implies
        mt_ok(m, pol, b, a2.ns@, q, r, #[trigger] run_block(m, cpol(pol), b, bb, sframe(a0.ns@, q, f0), fuel), wt_of(fuel, lt)) by {
        if let Out::Done(fr, tr, s) = run_block(m, cpol(pol), b, bb, sframe(a0.ns@, q, f0), fuel) {
            let n = (fuel - 1) as nat;
            assert(blk_out(m, pol, b, bb, a1.ns@, q, f1, es, st, fuel, fr, tr));
            assert(facts_ok(a1.ns@, q, facts));
            assert(facts_ok(a1.ns@, q, facts1));
            lemma_facts_ext(a1, a2, st->To_facts@);
            assert(mend(a2.ns@, q, r) == (sevs(a2.ns@, q, es) + mend(a2.ns@, q, t).0, mend(a2.ns@, q, t).1));
            let o2 = run_block(m, cpol(pol), b, to as nat, sframe(a1.ns@, q, f1), n);
            assert(mt_ok(m, pol, b, a2.ns@, q, t, o2, wt_of(n, false)));
            assert(sevs(a2.ns@, q, es) == sevs(a1.ns@, q, es));
            lemma_pw(n, fuel);
            lemma_pre(m, cpol(pol), b, a2.ns@, q, t, r, sevs(a1.ns@, q, es), pw(n), wt_of(fuel, lt) as nat, fr, o2->Done_1);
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
    hide(tdone);
    hide(run_block);
    lemma_facts_ext(a0, a1, facts);
    lemma_sevs_ext(a1, a2, es);
    let (d, br, other) = (st->d, st->br@, st->other);
    assert forall|q: Rho, fuel: nat| facts_ok(a0.ns@, q, facts) implies
        mt_ok(m, pol, b, a2.ns@, q, r, #[trigger] run_block(m, cpol(pol), b, bb, sframe(a0.ns@, q, f0), fuel), wt_of(fuel, lt)) by {
        if let Out::Done(fr, tr, s) = run_block(m, cpol(pol), b, bb, sframe(a0.ns@, q, f0), fuel) {
            let n = (fuel - 1) as nat;
            assert(blk_out(m, pol, b, bb, a1.ns@, q, f1, es, st, fuel, fr, tr));
            assert(facts_ok(a1.ns@, q, facts));
            let o2 = run_block(m, cpol(pol), b, sw_to(br, other, val(a1.ns@, q, d)) as nat, sframe(a1.ns@, q, f1), n);
            assert(mt_ok(m, pol, b, a2.ns@, q, t, o2, wt_of(n, false)));
            assert(sevs(a2.ns@, q, es) == sevs(a1.ns@, q, es));
            lemma_pw(n, fuel);
            lemma_pre(m, cpol(pol), b, a2.ns@, q, t, r, sevs(a1.ns@, q, es), pw(n), wt_of(fuel, lt) as nat, fr, o2->Done_1);
        }
    }
}

/// `t` from the block a switch on `d` picks among `br`.
pub open spec fn sw_right(m: MirCrate, pol: Policy, b: Body, d: usize, br: Seq<(u64, usize)>, other: usize, n0: Seq<Node>, facts: Seq<Fact>, f: SF, n1: Seq<Node>, t: MT) -> bool {
    forall|q: Rho, fuel: nat| facts_ok(n0, q, facts) ==>
        mt_ok(m, pol, b, n1, q, t, #[trigger] run_block(m, cpol(pol), b, sw_to(br, other, val(n0, q, d)) as nat, sframe(n0, q, f), fuel), wt_of(fuel, false))
}

/// `t` is the tree `ct` of a body `cb` that the frame `k` called, with `k`'s own run after each return.
pub open spec fn graft_right(m: MirCrate, pol: Policy, cb: Body, k: KF, n0: Seq<Node>, facts: Seq<Fact>, ct: MT, n1: Seq<Node>, t: MT) -> bool {
    forall|q: Rho, w: nat, h: Frame, t1: Seq<Event>, n: nat, fr: Frame, t2: Seq<Event>|
        facts_ok(n0, q, facts) && #[trigger] tdone(m, cpol(pol), cb, n0, q, ct, w, h, t1) && #[trigger] popped(m, cpol(pol), kv(m, n0, q, k), h, n, fr, t2)
            ==> tdone(m, cpol(pol), inst_body(m, k.j as nat)->Some_0, n1, q, t, w + pw(n), fr, t1 + t2)
}

proof fn lemma_glue_call(m: MirCrate, pol: Policy, b: Body, bb: usize, cb: Body, k: KF, a0: Arena, a1: Arena, a2: Arena, a3: Arena, f0: SF, f1: SF, facts: Seq<Fact>, es: Seq<SE>, st: ST, ct: MT, t: MT, r: MT, lt: bool)
    requires
        ext(a0, a1), ext(a1, a2), ext(a2, a3), facts_in(a0.ns@, facts), evs_in(a1.ns@, es), sf_in(a1.ns@, f1),
        blk_sim(m, pol, b, bb as nat, a0.ns@, f0, a1.ns@, f1, es, st), inst_body(m, k.j as nat) == Some(b), k.bb == bb,
        forall|q: Rho| #[trigger] sframe(a1.ns@, q, k.f) == sframe(a1.ns@, q, f1), sf_in(a1.ns@, k.f),
        st matches ST::Call { j, cf, to } && k.to == to && inst_body(m, j as nat) == Some(cb)
            && mt_right(m, pol, cb, 0, a1.ns@, facts, cf, a2.ns@, ct, true)
            && graft_right(m, pol, cb, k, a2.ns@, facts, ct, a3.ns@, t),
        fronted(a3.ns@, es, t, r),
    ensures mt_right(m, pol, b, bb as nat, a0.ns@, facts, f0, a3.ns@, r, lt),
{
    hide(tdone);
    hide(run_block);
    lemma_facts_ext(a0, a1, facts);
    lemma_facts_ext(a1, a2, facts);
    lemma_ext_trans(a1, a2, a3);
    lemma_sevs_ext(a1, a3, es);
    lemma_sframe_ext(a1, a2, k.f);
    let (j, cf, to) = (st->j, st->cf, st->Call_to);
    assert forall|q: Rho, fuel: nat| facts_ok(a0.ns@, q, facts) implies
        mt_ok(m, pol, b, a3.ns@, q, r, #[trigger] run_block(m, cpol(pol), b, bb as nat, sframe(a0.ns@, q, f0), fuel), wt_of(fuel, lt)) by {
        if let Out::Done(fr, tr, s) = run_block(m, cpol(pol), b, bb as nat, sframe(a0.ns@, q, f0), fuel) {
            assert(blk_out(m, pol, b, bb as nat, a1.ns@, q, f1, es, st, fuel, fr, tr));
            assert(facts_ok(a1.ns@, q, facts) && facts_ok(a2.ns@, q, facts));
            let o1 = run_block(m, cpol(pol), cb, 0, sframe(a1.ns@, q, cf), (fuel - 1) as nat);
            assert(mt_ok(m, pol, cb, a2.ns@, q, ct, o1, wt_of((fuel - 1) as nat, true)));
            assert(sframe(a2.ns@, q, k.f) == sframe(a1.ns@, q, k.f));
            assert(sevs(a3.ns@, q, es) == sevs(a1.ns@, q, es));
            assert(mend(a3.ns@, q, r) == (sevs(a3.ns@, q, es) + mend(a3.ns@, q, t).0, mend(a3.ns@, q, t).1));
            lemma_glue_call1(m, pol, b, bb, cb, k, a1.ns@, a2.ns@, a3.ns@, q, f1, facts, es, st, ct, t, r, lt, fuel, fr, tr);
        }
    }
}

/// `lemma_glue_call` for one run.
#[verifier::spinoff_prover]
proof fn lemma_glue_call1(m: MirCrate, pol: Policy, b: Body, bb: usize, cb: Body, k: KF, n1: Seq<Node>, n2: Seq<Node>, n3: Seq<Node>, q: Rho, f1: SF, facts: Seq<Fact>, es: Seq<SE>, st: ST, ct: MT, t: MT, r: MT, lt: bool, fuel: nat, fr: Frame, tr: Seq<Event>)
    requires
        blk_out(m, pol, b, bb as nat, n1, q, f1, es, st, fuel, fr, tr), inst_body(m, k.j as nat) == Some(b), k.bb == bb, sframe(n2, q, k.f) == sframe(n1, q, f1),
        facts_ok(n2, q, facts), sevs(n3, q, es) == sevs(n1, q, es), mend(n3, q, r) == (sevs(n3, q, es) + mend(n3, q, t).0, mend(n3, q, t).1),
        st matches ST::Call { j, cf, to } && k.to == to && inst_body(m, j as nat) == Some(cb)
            && mt_ok(m, pol, cb, n2, q, ct, run_block(m, cpol(pol), cb, 0, sframe(n1, q, cf), (fuel - 1) as nat), wt_of((fuel - 1) as nat, true)),
        graft_right(m, pol, cb, k, n2, facts, ct, n3, t),
    ensures tdone(m, cpol(pol), b, n3, q, r, wt_of(fuel, lt) as nat, fr, tr), wt_of(fuel, lt) >= 0,
{
    hide(tdone);
    hide(run_block);
    hide(sframe);
    hide(after_call);
    hide(pw);
    hide(mend);
    hide(inst_body);
    hide(mir_run);
    let (j, cf, to) = (st->j, st->cf, st->Call_to);
    let n = (fuel - 1) as nat;
    let o1 = run_block(m, cpol(pol), cb, 0, sframe(n1, q, cf), n);
    lemma_mir_run(m, cpol(pol), j as nat, cb, sframe(n1, q, cf), n);
    let (g, e1) = (o1->Done_0, o1->Done_1);
    let c = kv(m, n2, q, k);
    let (f2, e2) = after_call(c.tk, c.f, g)->Some_0;
    let o2 = run_block(m, cpol(pol), b, to as nat, f2, n);
    let t2 = e2 + o2->Done_1;
    assert(popped(m, cpol(pol), c, g, n, fr, t2));
    lemma_pw(n, fuel);
    let w = (pw(n) - 1) as nat;
    assert(tdone(m, cpol(pol), b, n3, q, t, w + pw(n), fr, e1 + t2));
    lemma_pre(m, cpol(pol), b, n3, q, t, r, sevs(n1, q, es), w + pw(n), wt_of(fuel, lt) as nat, fr, e1 + t2);
    assert(tr =~= sevs(n1, q, es) + (e1 + t2));
}

pub proof fn lemma_mir_run(m: MirCrate, cp: CallPolicy, j: nat, cb: Body, f: Frame, n: nat)
    requires inst_body(m, j) == Some(cb),
    ensures mir_run(m, cp, j, f, n) == run_block(m, cp, cb, 0, f, n),
{
    hide(inst_body);
    hide(exec_stmts);
    hide(step_term);
}

/// The call is left to its row: `c` has the one frame that waits.
proof fn lemma_glue_stop(m: MirCrate, pol: Policy, b: Body, bb: usize, a0: Arena, a1: Arena, f0: SF, f1: SF, facts: Seq<Fact>, es: Seq<SE>, st: ST, c: CL, r: MT, lt: bool)
    requires
        blk_sim(m, pol, b, bb as nat, a0.ns@, f0, a1.ns@, f1, es, st), c.ks@.len() == 1, inst_body(m, c.ks@[0].j as nat) == Some(b), c.ks@[0].bb == bb,
        c.ks@[0].f == f1, st matches ST::Call { j, cf, to } && c.ks@[0].to == to && c.j == j && c.cf == cf,
        fronted(a1.ns@, es, MT::End(ML::Call(c)), r),
    ensures mt_right(m, pol, b, bb as nat, a0.ns@, facts, f0, a1.ns@, r, lt),
{
    hide(tdone);
    hide(run_block);
    hide(mir_run);
    let (j, cf, to) = (st->j, st->cf, st->Call_to);
    assert forall|q: Rho, fuel: nat| facts_ok(a0.ns@, q, facts) implies
        mt_ok(m, pol, b, a1.ns@, q, r, #[trigger] run_block(m, cpol(pol), b, bb as nat, sframe(a0.ns@, q, f0), fuel), wt_of(fuel, lt)) by {
        if let Out::Done(fr, tr, s) = run_block(m, cpol(pol), b, bb as nat, sframe(a0.ns@, q, f0), fuel) {
            let n = (fuel - 1) as nat;
            assert(blk_out(m, pol, b, bb as nat, a1.ns@, q, f1, es, st, fuel, fr, tr));
            let o1 = mir_run(m, cpol(pol), j as nat, sframe(a1.ns@, q, cf), n);
            let (g, e1) = (o1->Done_0, o1->Done_1);
            let k = kv(m, a1.ns@, q, c.ks@[0]);
            let (f2, e2) = after_call(k.tk, k.f, g)->Some_0;
            let t2 = e2 + run_block(m, cpol(pol), b, to as nat, f2, n)->Done_1;
            assert(popped(m, cpol(pol), k, g, n, fr, t2));
            assert(mrun(m, cpol(pol), j as nat, sframe(a1.ns@, q, cf), n, g, e1));
            lemma_calls_one(m, cpol(pol), k, j as nat, sframe(a1.ns@, q, cf), fuel, g, e1, fr, t2);
            assert(kvs(m, a1.ns@, q, c.ks@) =~= seq![k]);
            let w = (pw(fuel) - 1) as nat;
            assert(todo(m, cpol(pol), b, a1.ns@, q, ML::Call(c), w, fr, e1 + t2));
            lemma_end(m, cpol(pol), b, a1.ns@, q, ML::Call(c), w, fr, e1 + t2);
            lemma_pre(m, cpol(pol), b, a1.ns@, q, MT::End(ML::Call(c)), r, sevs(a1.ns@, q, es), w, wt_of(fuel, lt) as nat, fr, e1 + t2);
            assert(tr =~= sevs(a1.ns@, q, es) + (e1 + t2));
        }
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
        mt_ok(m, pol, b, a3.ns@, q, t, #[trigger] run_block(m, cpol(pol), b, sw_to(br, other, val(a0.ns@, q, d)) as nat, sframe(a0.ns@, q, f), fuel), wt_of(fuel, false)) by {
        assert(facts_ok(a1.ns@, q, facts));
        lemma_ext_val(a0, a1, q, d);
        assert(sframe(a1.ns@, q, f) == sframe(a0.ns@, q, f));
        lemma_ok_ext(m, pol, b, a2, a3, q, t, run_block(m, cpol(pol), b, sw_to(br, other, val(a1.ns@, q, d)) as nat, sframe(a1.ns@, q, f), fuel), wt_of(fuel, false));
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
    hide(todo);
    assert forall|q: Rho, fuel: nat| facts_ok(ns, q, facts) implies
        mt_ok(m, pol, b, n1, q, t, #[trigger] run_block(m, cpol(pol), b, sw_to(br, other, val(ns, q, d)) as nat, sframe(ns, q, f), fuel), wt_of(fuel, false)) by {
        assert(val(n1, q, c) == val(ns, q, c));
        if val(ns, q, d) == br[0].0 {
            assert(facts_ok(ns, q, g1));
            let o = run_block(m, cpol(pol), b, br[0].1 as nat, sframe(ns, q, f), fuel);
            assert(mt_ok(m, pol, b, n1, q, x, o, wt_of(fuel, false)));
            assert(mend(n1, q, t) == mend(n1, q, x));
        } else {
            assert(facts_ok(ns, q, g2));
            let o = run_block(m, cpol(pol), b, sw_to(br.drop_first(), other, val(ns, q, d)) as nat, sframe(ns, q, f), fuel);
            assert(mt_ok(m, pol, b, n1, q, y, o, wt_of(fuel, false)));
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
        mt_ok(m, pol, b, n1, q, t, #[trigger] run_block(m, cpol(pol), b, sw_to(br, other, val(ns, q, d)) as nat, sframe(ns, q, f), fuel), wt_of(fuel, false)) by {
        assert(val(ns, q, c) == v);
        if v != 0 {
            let o = run_block(m, cpol(pol), b, br[0].1 as nat, sframe(ns, q, f), fuel);
            assert(mt_ok(m, pol, b, n1, q, t, o, wt_of(fuel, false)));
        } else {
            let o = run_block(m, cpol(pol), b, sw_to(br.drop_first(), other, val(ns, q, d)) as nat, sframe(ns, q, f), fuel);
            assert(mt_ok(m, pol, b, n1, q, t, o, wt_of(fuel, false)));
        }
    }
}

// ---- grafting ----

proof fn lemma_graft_ev(m: MirCrate, pol: Policy, cb: Body, k: KF, ns: Seq<Node>, facts: Seq<Fact>, e: SE, y: Box<MT>, n1: Seq<Node>, y1: Box<MT>)
    requires forall|q: Rho| #[trigger] sev(n1, q, e) == sev(ns, q, e), graft_right(m, pol, cb, k, ns, facts, *y, n1, *y1),
    ensures graft_right(m, pol, cb, k, ns, facts, MT::Ev(e, y), n1, MT::Ev(e, y1)),
{
    hide(tdone);
    hide(popped);
    let b = inst_body(m, k.j as nat)->Some_0;
    let (t, t1) = (MT::Ev(e, y), MT::Ev(e, y1));
    assert forall|q: Rho, w: nat, h: Frame, r1: Seq<Event>, n: nat, fr: Frame, r2: Seq<Event>|
        facts_ok(ns, q, facts) && #[trigger] tdone(m, cpol(pol), cb, ns, q, t, w, h, r1) && #[trigger] popped(m, cpol(pol), kv(m, ns, q, k), h, n, fr, r2)
            implies tdone(m, cpol(pol), b, n1, q, t1, w + pw(n), fr, r1 + r2) by {
        lemma_ev(m, cpol(pol), cb, ns, q, e, y, w, h, r1);
        assert(tdone(m, cpol(pol), b, n1, q, *y1, w + pw(n), fr, r1.skip(1) + r2));
        let p = seq![sev(n1, q, e)];
        assert(sev(n1, q, e) == sev(ns, q, e));
        assert(mend(n1, q, t1) == (p + mend(n1, q, *y1).0, mend(n1, q, *y1).1));
        lemma_pre(m, cpol(pol), b, n1, q, *y1, t1, p, w + pw(n), w + pw(n), fr, r1.skip(1) + r2);
        assert(p + (r1.skip(1) + r2) =~= r1 + r2);
    }
}

proof fn lemma_graft_if(m: MirCrate, pol: Policy, cb: Body, k: KF, ns: Seq<Node>, facts: Seq<Fact>, g1: Seq<Fact>, g2: Seq<Fact>, c: usize, y: Box<MT>, z: Box<MT>, n1: Seq<Node>, y1: Box<MT>, z1: Box<MT>)
    requires
        forall|q: Rho| #[trigger] val(ns, q, c) <= 1,
        forall|q: Rho| #[trigger] val(n1, q, c) == val(ns, q, c),
        with_fact(ns, facts, c, 1, g1), with_fact(ns, facts, c, 0, g2),
        graft_right(m, pol, cb, k, ns, g1, *y, n1, *y1),
        graft_right(m, pol, cb, k, ns, g2, *z, n1, *z1),
    ensures graft_right(m, pol, cb, k, ns, facts, MT::If(c, y, z), n1, MT::If(c, y1, z1)),
{
    hide(todo);
    hide(popped);
    let b = inst_body(m, k.j as nat)->Some_0;
    let (t, t1) = (MT::If(c, y, z), MT::If(c, y1, z1));
    assert forall|q: Rho, w: nat, h: Frame, r1: Seq<Event>, n: nat, fr: Frame, r2: Seq<Event>|
        facts_ok(ns, q, facts) && #[trigger] tdone(m, cpol(pol), cb, ns, q, t, w, h, r1) && #[trigger] popped(m, cpol(pol), kv(m, ns, q, k), h, n, fr, r2)
            implies tdone(m, cpol(pol), b, n1, q, t1, w + pw(n), fr, r1 + r2) by {
        assert(val(n1, q, c) == val(ns, q, c) && val(ns, q, c) <= 1);
        let (u, u1, g) = if val(ns, q, c) != 0 { (*y, *y1, g1) } else { (*z, *z1, g2) };
        assert(facts_ok(ns, q, g));
        assert(mend(ns, q, t) == mend(ns, q, u) && mend(n1, q, t1) == mend(n1, q, u1));
        assert(tdone(m, cpol(pol), cb, ns, q, u, w, h, r1));
        assert(tdone(m, cpol(pol), b, n1, q, u1, w + pw(n), fr, r1 + r2));
    }
}

/// The caller's frame and the events after a return, as `sym_ret` gives them.
pub open spec fn aft(n0: Seq<Node>, q: Rho, n1: Seq<Node>, f1: SF, es: Seq<SE>, r: (Frame, Seq<Event>)) -> bool {
    r.0 == sframe(n1, q, f1) && grew_by(n0, seq![], n1, es, q, r.1)
}

/// At a return in `cg`: the caller goes on in `f1` after the events `es`, along `t`.
proof fn lemma_graft_ret(m: MirCrate, pol: Policy, cb: Body, k: KF, a0: Arena, a1: Arena, a2: Arena, facts: Seq<Fact>, f1: SF, cg: SF, es: Seq<SE>, t: MT, r: MT)
    requires
        ext(a0, a1), ext(a1, a2), facts_in(a0.ns@, facts), evs_in(a1.ns@, es), kf_ok(m, k),
        ({
            let b = inst_body(m, k.j as nat)->Some_0;
            let tk = b.blocks@[k.bb as int].terminator.kind;
            &&& forall|q: Rho| (#[trigger] after_call(tk, sframe(a0.ns@, q, k.f), sframe(a0.ns@, q, cg))) is Some
                ==> aft(a0.ns@, q, a1.ns@, f1, es, after_call(tk, sframe(a0.ns@, q, k.f), sframe(a0.ns@, q, cg))->Some_0)
            &&& mt_right(m, pol, b, k.to as nat, a1.ns@, facts, f1, a2.ns@, t, false)
        }),
        fronted(a2.ns@, es, t, r),
    ensures graft_right(m, pol, cb, k, a0.ns@, facts, MT::End(ML::Ret(cg)), a2.ns@, r),
{
    hide(after_call);
    hide(sframe);
    hide(tdone);
    hide(run_block);
    lemma_facts_ext(a0, a1, facts);
    lemma_sevs_ext(a1, a2, es);
    let b = inst_body(m, k.j as nat)->Some_0;
    let c = MT::End(ML::Ret(cg));
    assert forall|q: Rho, w: nat, h: Frame, r1: Seq<Event>, n: nat, fr: Frame, r2: Seq<Event>|
        facts_ok(a0.ns@, q, facts) && #[trigger] tdone(m, cpol(pol), cb, a0.ns@, q, c, w, h, r1) && #[trigger] popped(m, cpol(pol), kv(m, a0.ns@, q, k), h, n, fr, r2)
            implies tdone(m, cpol(pol), b, a2.ns@, q, r, w + pw(n), fr, r1 + r2) by {
        lemma_end(m, cpol(pol), cb, a0.ns@, q, ML::Ret(cg), w, h, r1);
        assert(facts_ok(a1.ns@, q, facts));
        let x = kv(m, a0.ns@, q, k);
        let (f2, e2) = after_call(x.tk, x.f, h)->Some_0;
        assert(aft(a0.ns@, q, a1.ns@, f1, es, (f2, e2)));
        assert(sevs(a0.ns@, q, Seq::<SE>::empty()) =~= Seq::<Event>::empty());
        assert(Seq::<Event>::empty() + e2 =~= e2);
        assert(sevs(a1.ns@, q, es) == e2);
        assert(sevs(a2.ns@, q, es) == sevs(a1.ns@, q, es));
        let o = run_block(m, cpol(pol), b, k.to as nat, sframe(a1.ns@, q, f1), n);
        assert(mt_ok(m, pol, b, a2.ns@, q, t, o, wt_of(n, false)));
        lemma_pre(m, cpol(pol), b, a2.ns@, q, t, r, e2, pw(n), w + pw(n), fr, o->Done_1);
        assert(r1 + r2 =~= e2 + o->Done_1);
    }
}

/// At a call left to its row: `k` waits below the others.
proof fn lemma_graft_call(m: MirCrate, pol: Policy, cb: Body, k: KF, ns: Seq<Node>, facts: Seq<Fact>, c: CL, c1: CL)
    requires c1.j == c.j, forall|q: Rho| #[trigger] kvs(m, ns, q, c1.ks@) == seq![kv(m, ns, q, k)] + kvs(m, ns, q, c.ks@), forall|q: Rho| #[trigger] sframe(ns, q, c1.cf) == sframe(ns, q, c.cf),
    ensures graft_right(m, pol, cb, k, ns, facts, MT::End(ML::Call(c)), ns, MT::End(ML::Call(c1))),
{
    hide(tdone);
    hide(popped);
    hide(calls);
    hide(sframe);
    hide(kv);
    let b = inst_body(m, k.j as nat)->Some_0;
    assert forall|q: Rho, w: nat, h: Frame, r1: Seq<Event>, n: nat, fr: Frame, r2: Seq<Event>|
        facts_ok(ns, q, facts) && #[trigger] tdone(m, cpol(pol), cb, ns, q, MT::End(ML::Call(c)), w, h, r1) && #[trigger] popped(m, cpol(pol), kv(m, ns, q, k), h, n, fr, r2)
            implies tdone(m, cpol(pol), b, ns, q, MT::End(ML::Call(c1)), w + pw(n), fr, r1 + r2) by {
        lemma_end(m, cpol(pol), cb, ns, q, ML::Call(c), w, h, r1);
        lemma_end(m, cpol(pol), b, ns, q, ML::Call(c1), w + pw(n), fr, r1 + r2);
        assert(kvs(m, ns, q, c1.ks@) == seq![kv(m, ns, q, k)] + kvs(m, ns, q, c.ks@));
        assert(sframe(ns, q, c1.cf) == sframe(ns, q, c.cf));
        lemma_calls_under(m, cpol(pol), kv(m, ns, q, k), kvs(m, ns, q, c.ks@), c.j as nat, sframe(ns, q, c.cf), w, h, r1, n, fr, r2);
    }
}

proof fn lemma_graft_dead(m: MirCrate, pol: Policy, cb: Body, k: KF, ns: Seq<Node>, facts: Seq<Fact>)
    ensures graft_right(m, pol, cb, k, ns, facts, MT::End(ML::Dead), ns, MT::End(ML::Dead)),
{
    assert forall|q: Rho, w: nat, h: Frame, r1: Seq<Event>| !#[trigger] tdone(m, cpol(pol), cb, ns, q, MT::End(ML::Dead), w, h, r1) by {
        lemma_end(m, cpol(pol), cb, ns, q, ML::Dead, w, h, r1);
    }
}

proof fn lemma_graft_split(m: MirCrate, pol: Policy, cb: Body, k: KF, a0: Arena, a1: Arena, a2: Arena, facts: Seq<Fact>, g1: Seq<Fact>, g2: Seq<Fact>, c: usize, y: Box<MT>, z: Box<MT>, y1: Box<MT>, z1: Box<MT>)
    requires
        ext(a0, a1), ext(a1, a2), facts_in(a0.ns@, facts), facts_in(a0.ns@, g1), sf_in(a0.ns@, k.f), c < a0.ns@.len(),
        mt_in(a0.ns@, *y), mt_in(a0.ns@, *z), mt_in(a0.ns@, MT::If(c, y, z)), mt_in(a1.ns@, *y1), mt_in(a2.ns@, MT::If(c, y1, z1)),
        forall|q: Rho| #[trigger] val(a0.ns@, q, c) <= 1,
        with_fact(a0.ns@, facts, c, 1, g1), with_fact(a1.ns@, facts, c, 0, g2),
        graft_right(m, pol, cb, k, a0.ns@, g1, *y, a1.ns@, *y1),
        graft_right(m, pol, cb, k, a1.ns@, g2, *z, a2.ns@, *z1),
    ensures graft_right(m, pol, cb, k, a0.ns@, facts, MT::If(c, y, z), a2.ns@, MT::If(c, y1, z1)),
{
    hide(graft_right);
    hide(mt_in);
    lemma_with_fact_up(a0, a1, facts, c, 1, g1);
    lemma_facts_ext(a0, a1, g1);
    lemma_facts_ext(a0, a1, facts);
    lemma_graft_up(m, pol, cb, k, a0, a1, a1, a2, g1, *y, *y1);
    assert forall|q: Rho| #[trigger] val(a1.ns@, q, c) <= 1 by { lemma_ext_val(a0, a1, q, c); assert(val(a0.ns@, q, c) <= 1); }
    assert forall|q: Rho| #[trigger] val(a2.ns@, q, c) == val(a1.ns@, q, c) by { lemma_ext_val(a1, a2, q, c); }
    lemma_graft_if(m, pol, cb, k, a1.ns@, facts, g1, g2, c, y, z, a2.ns@, y1, z1);
    lemma_graft_down(m, pol, cb, k, a0, a1, a2, facts, MT::If(c, y, z), MT::If(c, y1, z1));
}

/// `graft_right` from the smaller arena `a0`.
proof fn lemma_graft_down(m: MirCrate, pol: Policy, cb: Body, k: KF, a0: Arena, a1: Arena, a2: Arena, facts: Seq<Fact>, t: MT, t1: MT)
    requires ext(a0, a1), facts_in(a0.ns@, facts), sf_in(a0.ns@, k.f), mt_in(a0.ns@, t), graft_right(m, pol, cb, k, a1.ns@, facts, t, a2.ns@, t1),
    ensures graft_right(m, pol, cb, k, a0.ns@, facts, t, a2.ns@, t1),
{
    hide(tdone);
    hide(popped);
    lemma_facts_ext(a0, a1, facts);
    let b = inst_body(m, k.j as nat)->Some_0;
    assert forall|q: Rho, w: nat, h: Frame, r1: Seq<Event>, n: nat, fr: Frame, r2: Seq<Event>|
        facts_ok(a0.ns@, q, facts) && #[trigger] tdone(m, cpol(pol), cb, a0.ns@, q, t, w, h, r1) && #[trigger] popped(m, cpol(pol), kv(m, a0.ns@, q, k), h, n, fr, r2)
            implies tdone(m, cpol(pol), b, a2.ns@, q, t1, w + pw(n), fr, r1 + r2) by {
        lemma_tdone_ext(m, cpol(pol), cb, a0, a1, q, t, w, h, r1);
        lemma_sframe_ext(a0, a1, k.f);
        assert(sframe(a1.ns@, q, k.f) == sframe(a0.ns@, q, k.f));
        assert(facts_ok(a1.ns@, q, facts));
        assert(popped(m, cpol(pol), kv(m, a1.ns@, q, k), h, n, fr, r2));
        assert(tdone(m, cpol(pol), cb, a1.ns@, q, t, w, h, r1));
    }
}

/// `graft_right` from the larger arena `a1`, to a larger one.
proof fn lemma_graft_up(m: MirCrate, pol: Policy, cb: Body, k: KF, a0: Arena, a1: Arena, a2: Arena, a3: Arena, facts: Seq<Fact>, t: MT, t1: MT)
    requires ext(a0, a1), ext(a2, a3), facts_in(a0.ns@, facts), sf_in(a0.ns@, k.f), mt_in(a0.ns@, t), mt_in(a2.ns@, t1), graft_right(m, pol, cb, k, a0.ns@, facts, t, a2.ns@, t1),
    ensures graft_right(m, pol, cb, k, a1.ns@, facts, t, a3.ns@, t1),
{
    hide(tdone);
    hide(popped);
    lemma_facts_ext(a0, a1, facts);
    let b = inst_body(m, k.j as nat)->Some_0;
    assert forall|q: Rho, w: nat, h: Frame, r1: Seq<Event>, n: nat, fr: Frame, r2: Seq<Event>|
        facts_ok(a1.ns@, q, facts) && #[trigger] tdone(m, cpol(pol), cb, a1.ns@, q, t, w, h, r1) && #[trigger] popped(m, cpol(pol), kv(m, a1.ns@, q, k), h, n, fr, r2)
            implies tdone(m, cpol(pol), b, a3.ns@, q, t1, w + pw(n), fr, r1 + r2) by {
        lemma_tdone_ext(m, cpol(pol), cb, a0, a1, q, t, w, h, r1);
        lemma_sframe_ext(a0, a1, k.f);
        assert(sframe(a1.ns@, q, k.f) == sframe(a0.ns@, q, k.f));
        assert(facts_ok(a0.ns@, q, facts));
        assert(popped(m, cpol(pol), kv(m, a0.ns@, q, k), h, n, fr, r2));
        assert(tdone(m, cpol(pol), b, a2.ns@, q, t1, w + pw(n), fr, r1 + r2));
        lemma_tdone_ext(m, cpol(pol), b, a2, a3, q, t1, w + pw(n), fr, r1 + r2);
    }
}

// ---- the explorer ----

pub const BIN_FUEL: u8 = 8;
/// More terms than this and the segment is refused, which bounds the unfolding.
pub const MAX_TERMS: usize = 200_000;

/// The caller's side of a call that is being unfolded, or has returned: the frame that waits and its body.
pub struct Co<'a> { pub b: &'a Body, pub stops: &'a Vec<usize>, pub k: &'a KF }

fn is_row(x: &Mx, j: usize) -> bool {
    let mut k: usize = 0;
    while k < x.rows.len()
        decreases x.rows@.len() - k,
    {
        if x.rows[k] == j { return true; }
        k += 1;
    }
    false
}

/// The paths from the head of block `bb` in the frame `f`; a stop at `bb` itself counts unless `first`.
#[verifier::spinoff_prover]
pub fn mt_at(x: &Mx, bi: usize, b: &Body, stops: &Vec<usize>, a: &mut Arena, facts: &mut Vec<Fact>, f: SF, bb: usize, first: bool, fuel: usize) -> (r: Option<MT>)
    requires tabs_ok(*x.m, *x.tb), old(a).wf(), sf_in(old(a).ns@, f), facts_in(old(a).ns@, old(facts)@), inst_body(*x.m, bi as nat) == Some(*b),
    ensures
        r matches Some(t) ==> {
            &&& final(a).wf() && ext(*old(a), *final(a)) && final(facts)@ == old(facts)@
            &&& mt_in(final(a).ns@, t)
            &&& mt_right(*x.m, *x.pol, *b, bb as nat, old(a).ns@, old(facts)@, f, final(a).ns@, t, first)
        },
    decreases fuel, 0nat, MT::End(ML::Dead), 0nat,
{
    hide(mt_right);
    hide(blk_sim);
    hide(sw_right);
    hide(graft_right);
    hide(fronted);
    hide(mt_in);
    let ghost (a0, f0, fs0) = (*a, f, facts@);
    if fuel == 0 || a.ns.len() > MAX_TERMS { return None; }
    if !first && is_stop(stops, bb) {
        let t = MT::End(ML::At(bb, f));
        proof { lemma_at(*x.m, *x.pol, *b, bb, a0.ns@, fs0, f0); }
        return Some(t);
    }
    let mut f = f;
    let mut es: Vec<SE> = Vec::new();
    let st = match step_blk(x, b, bb, a, &mut f, &mut es) { Some(st) => st, None => return None };
    let ghost (a1, f1) = (*a, f);
    proof { lemma_facts_ext(a0, a1, fs0); }
    match st {
        ST::To { to, facts: more } => {
            let n = facts.len();
            add_facts(a, facts, &more);
            let ghost fs1 = facts@;
            let t = match mt(x, bi, b, stops, a, facts, f, to, false, fuel - 1) { Some(t) => t, None => return None };
            facts.truncate(n);
            proof { assert(facts@ =~= fs0); lemma_sevs_ext(a1, *a, es@); lemma_ext_trans(a0, a1, *a); }
            let t0 = t;
            let ghost gt = t0;
            proof { lemma_facts_ext(a1, *a, more@); }
            let t = with_deads(a, &more, t0);
            let r = with_evs(a, &es, t);
            proof {
                lemma_fronted(a.ns@, es@, t, r);
                assert(fronted_if(a.ns@, more@, es@, gt, r)) by { reveal(fronted); }
                lemma_glue_to(*x.m, *x.pol, *b, bb as nat, a0, a1, *a, f0, f1, fs0, fs1, es@, st, gt, r, first);
            }
            proof { assert(mt_in(a.ns@, r)); assert(facts@ == fs0); assert(mt_right(*x.m, *x.pol, *b, bb as nat, a0.ns@, fs0, f0, a.ns@, r, first)); }
            Some(r)
        },
        ST::Sw { d, br, other } => {
            let t = match mt_sw(x, bi, b, stops, a, facts, &f, d, &br, 0, other, fuel - 1) { Some(t) => t, None => return None };
            proof { assert(br@.skip(0) =~= br@); lemma_sevs_ext(a1, *a, es@); lemma_ext_trans(a0, a1, *a); }
            let r = with_evs(a, &es, t);
            proof {
                lemma_fronted(a.ns@, es@, t, r);
                lemma_glue_sw(*x.m, *x.pol, *b, bb as nat, a0, a1, *a, f0, f1, fs0, es@, st, t, r, first);
            }
            proof { assert(mt_in(a.ns@, r)); assert(facts@ == fs0); assert(mt_right(*x.m, *x.pol, *b, bb as nat, a0.ns@, fs0, f0, a.ns@, r, first)); }
            Some(r)
        },
        ST::Ret => {
            let t = MT::End(ML::Ret(f));
            proof { lemma_ret_in(a.ns@, f); }
            let r = with_evs(a, &es, t);
            proof {
                lemma_fronted(a.ns@, es@, t, r);
                lemma_ret(*x.m, *x.pol, *b, bb as nat, a0, a1, f0, f1, fs0, es@, r, first);
            }
            proof { assert(mt_in(a.ns@, r)); assert(facts@ == fs0); assert(mt_right(*x.m, *x.pol, *b, bb as nat, a0.ns@, fs0, f0, a.ns@, r, first)); }
            Some(r)
        },
        ST::Call { j, cf, to } => {
            let ghost f2 = f;
            let k = KF { j: bi, bb, f, to };
            proof { assert(sf_in(a.ns@, k.f)); }
            if is_row(x, j) {
                let mut ks: Vec<KF> = Vec::new();
                ks.push(k);
                let c = CL { ks, j, cf };
                let ghost gc = c;
                let t = MT::End(ML::Call(c));
                proof { lemma_cl_in(a.ns@, gc, k); }
                let r = with_evs(a, &es, t);
                proof {
                    lemma_fronted(a.ns@, es@, t, r);
                    lemma_glue_stop(*x.m, *x.pol, *b, bb, a0, a1, f0, f2, fs0, es@, st, gc, r, first);
                    assert(mt_in(a.ns@, r)); assert(facts@ == fs0);
                }
                return Some(r);
            }
            let cb = match t_inst_body(x.m, x.tb, j) { Some(cb) => cb, None => return None };
            let none: Vec<usize> = Vec::new();
            let ct = match mt(x, j, cb, &none, a, facts, cf, 0, true, fuel - 1) { Some(t) => t, None => return None };
            let ghost a2 = *a;
            proof { lemma_facts_ext(a1, a2, fs0); lemma_sframe_ext(a1, a2, k.f); }
            let co = Co { b, stops, k: &k };
            let t = match graft(x, &co, a, facts, &ct, Ghost(*cb), fuel - 1) { Some(t) => t, None => return None };
            proof { lemma_ext_trans(a1, a2, *a); lemma_sevs_ext(a1, *a, es@); lemma_ext_trans(a0, a1, *a); }
            let r = with_evs(a, &es, t);
            proof {
                lemma_fronted(a.ns@, es@, t, r);
                lemma_glue_call(*x.m, *x.pol, *b, bb, *cb, k, a0, a1, a2, *a, f0, f1, fs0, es@, st, ct, t, r, first);
            }
            proof { assert(mt_in(a.ns@, r)); assert(facts@ == fs0); assert(mt_right(*x.m, *x.pol, *b, bb as nat, a0.ns@, fs0, f0, a.ns@, r, first)); }
            Some(r)
        },
        ST::Dead => {
            let t = MT::End(ML::Dead);
            proof { lemma_dead(*x.m, *x.pol, *b, bb as nat, a0, a1, f0, f1, fs0, es@, first); }
            proof { assert(mt_in(a.ns@, t)); assert(ext(a0, *a)); }
            Some(t)
        },
    }
}

proof fn lemma_cl_in(ns: Seq<Node>, c: CL, k: KF)
    requires c.ks@ == seq![k], sf_in(ns, k.f), sf_in(ns, c.cf),
    ensures mt_in(ns, MT::End(ML::Call(c))),
{
}

proof fn lemma_fronted(ns: Seq<Node>, es: Seq<SE>, t: MT, r: MT)
    requires forall|q: Rho| #[trigger] mend(ns, q, r) == (sevs(ns, q, es) + mend(ns, q, t).0, mend(ns, q, t).1),
    ensures fronted(ns, es, t, r),
{
}

proof fn lemma_ret_in(ns: Seq<Node>, f: SF)
    requires sf_in(ns, f),
    ensures mt_in(ns, MT::End(ML::Ret(f))),
{
}

proof fn lemma_at(m: MirCrate, pol: Policy, b: Body, bb: usize, ns: Seq<Node>, facts: Seq<Fact>, f: SF)
    requires sf_in(ns, f),
    ensures mt_in(ns, MT::End(ML::At(bb, f))), mt_right(m, pol, b, bb as nat, ns, facts, f, ns, MT::End(ML::At(bb, f)), false),
{
    hide(run_block);
    let l = ML::At(bb, f);
    assert forall|q: Rho, fuel: nat| facts_ok(ns, q, facts) implies
        mt_ok(m, pol, b, ns, q, MT::End(l), #[trigger] run_block(m, cpol(pol), b, bb as nat, sframe(ns, q, f), fuel), wt_of(fuel, false)) by {
        if let Out::Done(fr, tr, _) = run_block(m, cpol(pol), b, bb as nat, sframe(ns, q, f), fuel) {
            assert(ran(m, cpol(pol), b, bb as nat, sframe(ns, q, f), fuel, fr, tr));
            let w = pw(fuel);
            assert(ran(m, cpol(pol), b, l->At_0 as nat, sframe(ns, q, l->At_1), fuel, fr, tr) && pw(fuel) <= w);
            assert(todo(m, cpol(pol), b, ns, q, l, w, fr, tr));
            lemma_end(m, cpol(pol), b, ns, q, l, pw(fuel), fr, tr);
        }
    }
}

proof fn lemma_ret(m: MirCrate, pol: Policy, b: Body, bb: nat, a0: Arena, a1: Arena, f0: SF, f1: SF, facts: Seq<Fact>, es: Seq<SE>, r: MT, lt: bool)
    requires blk_sim(m, pol, b, bb, a0.ns@, f0, a1.ns@, f1, es, ST::Ret), fronted(a1.ns@, es, MT::End(ML::Ret(f1)), r),
    ensures mt_right(m, pol, b, bb, a0.ns@, facts, f0, a1.ns@, r, lt),
{
    hide(run_block);
    let l = ML::Ret(f1);
    assert forall|q: Rho, fuel: nat| facts_ok(a0.ns@, q, facts) implies
        mt_ok(m, pol, b, a1.ns@, q, r, #[trigger] run_block(m, cpol(pol), b, bb, sframe(a0.ns@, q, f0), fuel), wt_of(fuel, lt)) by {
        if let Out::Done(fr, tr, _) = run_block(m, cpol(pol), b, bb, sframe(a0.ns@, q, f0), fuel) {
            assert(blk_out(m, pol, b, bb, a1.ns@, q, f1, es, ST::Ret, fuel, fr, tr));
            lemma_pw(0, fuel);
            lemma_end(m, cpol(pol), b, a1.ns@, q, l, 0, fr, Seq::<Event>::empty());
            lemma_pre(m, cpol(pol), b, a1.ns@, q, MT::End(l), r, sevs(a1.ns@, q, es), 0, wt_of(fuel, lt) as nat, fr, Seq::<Event>::empty());
            assert(sevs(a1.ns@, q, es) + Seq::<Event>::empty() =~= tr);
        }
    }
}

proof fn lemma_dead(m: MirCrate, pol: Policy, b: Body, bb: nat, a0: Arena, a1: Arena, f0: SF, f1: SF, facts: Seq<Fact>, es: Seq<SE>, lt: bool)
    requires blk_sim(m, pol, b, bb, a0.ns@, f0, a1.ns@, f1, es, ST::Dead),
    ensures mt_in(a1.ns@, MT::End(ML::Dead)), mt_right(m, pol, b, bb, a0.ns@, facts, f0, a1.ns@, MT::End(ML::Dead), lt),
{
    assert forall|q: Rho, fuel: nat| facts_ok(a0.ns@, q, facts) implies
        mt_ok(m, pol, b, a1.ns@, q, MT::End(ML::Dead), #[trigger] run_block(m, cpol(pol), b, bb, sframe(a0.ns@, q, f0), fuel), wt_of(fuel, lt)) by {
        if let Out::Done(fr, tr, _) = run_block(m, cpol(pol), b, bb, sframe(a0.ns@, q, f0), fuel) {
            assert(blk_out(m, pol, b, bb, a1.ns@, q, f1, es, ST::Dead, fuel, fr, tr));
        }
    }
}

pub proof fn lemma_if_in(ns: Seq<Node>, c: usize, x: Box<MT>, y: Box<MT>)
    requires c < ns.len(), is_cmp(ns[c as int]), mt_in(ns, *x), mt_in(ns, *y),
    ensures mt_in(ns, MT::If(c, x, y)),
{
}

/// The switch on `d` among `br` from `k` on.
#[verifier::spinoff_prover]
fn mt_sw(x: &Mx, bi: usize, b: &Body, stops: &Vec<usize>, a: &mut Arena, facts: &mut Vec<Fact>, f: &SF, d: usize, br: &Vec<(u64, usize)>, k: usize, other: usize, fuel: usize) -> (r: Option<MT>)
    requires tabs_ok(*x.m, *x.tb), old(a).wf(), sf_in(old(a).ns@, *f), facts_in(old(a).ns@, old(facts)@), old(a).has(d), k <= br@.len(), inst_body(*x.m, bi as nat) == Some(*b),
    ensures
        r matches Some(t) ==> {
            &&& final(a).wf() && ext(*old(a), *final(a)) && final(facts)@ == old(facts)@
            &&& mt_in(final(a).ns@, t)
            &&& sw_right(*x.m, *x.pol, *b, d, br@.skip(k as int), other, old(a).ns@, old(facts)@, *f, final(a).ns@, t)
        },
    decreases fuel, 2nat, MT::End(ML::Dead), br@.len() - k,
{
    hide(mt_right);
    hide(sw_right);
    hide(mt_in);
    hide(is_cmp);
    let ghost (a0, fs0, rest) = (*a, facts@, br@.skip(k as int));
    if k == br.len() {
        let g = sf_clone(f);
        let t = match mt(x, bi, b, stops, a, facts, g, other, false, fuel) { Some(t) => t, None => return None };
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
            let t = match mt(x, bi, b, stops, a, facts, g, to, false, fuel) { Some(t) => t, None => return None };
            proof { lemma_same_frame(*x.m, *x.pol, *b, to as nat, a1.ns@, fs0, *f, g, a.ns@, t, false); }
            t
        } else {
            match mt_sw(x, bi, b, stops, a, facts, f, d, br, k + 1, other, fuel) { Some(t) => t, None => return None }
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
    let t1 = match mt(x, bi, b, stops, a, facts, g, to, false, fuel) { Some(t) => t, None => return None };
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
    let left = crate::tv_fork::spent(fuel, &t1);
    let t2 = match mt_sw(x, bi, b, stops, a, facts, f, d, br, k + 1, other, left) { Some(t) => t, None => return None };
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
        mt_ok(m, pol, b, n1, q, t, #[trigger] run_block(m, cpol(pol), b, bb, sframe(ns, q, f), fuel), wt_of(fuel, lt)) by {
        assert(sframe(ns, q, g) == sframe(ns, q, f));
        assert(mt_ok(m, pol, b, n1, q, t, run_block(m, cpol(pol), b, bb, sframe(ns, q, g), fuel), wt_of(fuel, lt)));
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
        mt_ok(m, pol, b, n1, q, t, #[trigger] run_block(m, cpol(pol), b, sw_to(br, other, val(ns, q, d)) as nat, sframe(ns, q, f), fuel), wt_of(fuel, false)) by {
        assert(mt_ok(m, pol, b, n1, q, t, run_block(m, cpol(pol), b, other as nat, sframe(ns, q, f), fuel), wt_of(fuel, false)));
    }
}

/// `mt_right` from the larger arena `a1`.
pub proof fn lemma_mt_right_up(m: MirCrate, pol: Policy, b: Body, bb: nat, a0: Arena, a1: Arena, a2: Arena, a3: Arena, facts: Seq<Fact>, f: SF, t: MT, lt: bool)
    requires ext(a0, a1), ext(a2, a3), facts_in(a0.ns@, facts), sf_in(a0.ns@, f), mt_in(a2.ns@, t), mt_right(m, pol, b, bb, a0.ns@, facts, f, a2.ns@, t, lt),
    ensures mt_right(m, pol, b, bb, a1.ns@, facts, f, a3.ns@, t, lt),
{
    hide(mt_ok);
    lemma_facts_ext(a0, a1, facts);
    lemma_sframe_ext(a0, a1, f);
    assert forall|q: Rho, fuel: nat| facts_ok(a1.ns@, q, facts) implies
        mt_ok(m, pol, b, a3.ns@, q, t, #[trigger] run_block(m, cpol(pol), b, bb, sframe(a1.ns@, q, f), fuel), wt_of(fuel, lt)) by {
        assert(facts_ok(a0.ns@, q, facts));
        assert(sframe(a1.ns@, q, f) == sframe(a0.ns@, q, f));
        lemma_ok_ext(m, pol, b, a2, a3, q, t, run_block(m, cpol(pol), b, bb, sframe(a0.ns@, q, f), fuel), wt_of(fuel, lt));
    }
}

pub proof fn lemma_with_fact_up(a0: Arena, a1: Arena, facts: Seq<Fact>, c: usize, v: u64, g: Seq<Fact>)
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

/// The paths `ct` of a body that the frame `co.k` called, with that frame's own from each return on.
#[verifier::spinoff_prover]
fn graft(x: &Mx, co: &Co, a: &mut Arena, facts: &mut Vec<Fact>, ct: &MT, Ghost(cb): Ghost<Body>, fuel: usize) -> (r: Option<MT>)
    requires
        tabs_ok(*x.m, *x.tb), old(a).wf(), sf_in(old(a).ns@, co.k.f), facts_in(old(a).ns@, old(facts)@), mt_in(old(a).ns@, *ct),
        inst_body(*x.m, co.k.j as nat) == Some(*co.b), co.k.bb < co.b.blocks@.len(),
    ensures
        r matches Some(t) ==> {
            &&& final(a).wf() && ext(*old(a), *final(a)) && final(facts)@ == old(facts)@
            &&& mt_in(final(a).ns@, t)
            &&& graft_right(*x.m, *x.pol, cb, *co.k, old(a).ns@, old(facts)@, *ct, final(a).ns@, t)
        },
    decreases fuel, 3nat, *ct, 0nat,
{
    hide(mt_right);
    hide(graft_right);
    hide(fronted);
    hide(is_cmp);
    let ghost (a0, fs0) = (*a, facts@);
    if a.ns.len() > MAX_TERMS { return None; }
    let k = co.k;
    match ct {
        MT::Ev(e, y) => {
            let y1 = match graft(x, co, a, facts, &**y, Ghost(cb), fuel) { Some(t) => t, None => return None };
            let e1 = *e;
            let b1 = Box::new(y1);
            let t = MT::Ev(e1, b1);
            proof {
                assert forall|q: Rho| #[trigger] sev(a.ns@, q, *e) == sev(a0.ns@, q, *e) by { lemma_ext_val(a0, *a, q, e.a); lemma_ext_val(a0, *a, q, e.b); }
                lemma_graft_ev(*x.m, *x.pol, cb, *k, a0.ns@, fs0, *e, *y, a.ns@, b1);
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
            let y1 = match graft(x, co, a, facts, &**y, Ghost(cb), fuel) { Some(t) => t, None => return None };
            facts.truncate(n);
            let ghost a1 = *a;
            proof { assert(facts@ =~= fs0); lemma_facts_ext(a0, a1, fs0); lemma_sframe_ext(a0, a1, k.f); lemma_mt_ext(a0, a1, **z); }
            add_fact(a, facts, c, 0);
            let ghost g2 = facts@;
            let left = crate::tv_fork::spent(fuel, &y1);
            let z1 = match graft(x, co, a, facts, &**z, Ghost(cb), left) { Some(t) => t, None => return None };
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
                lemma_graft_split(*x.m, *x.pol, cb, *k, a0, a1, a2, fs0, g1, g2, c, *y, *z, b1, b2);
            }
            Some(t)
        },
        MT::End(ML::Ret(cg)) => {
            let mut es: Vec<SE> = Vec::new();
            let mut f1 = sf_clone(&k.f);
            let ghost g = f1;
            proof { assert(es@ =~= seq![]); }
            let tk = &co.b.blocks[k.bb].terminator.kind;
            if fuel == 0 || !sym_ret(x.m, x.tb, a, &mut f1, tk, cg, &mut es) { return None; }
            let ghost (a1, f2) = (*a, f1);
            proof { lemma_facts_ext(a0, a1, fs0); }
            let t = match mt(x, k.j, co.b, co.stops, a, facts, f1, k.to, false, fuel - 1) { Some(t) => t, None => return None };
            proof { lemma_sevs_ext(a1, *a, es@); lemma_ext_trans(a0, a1, *a); }
            let r = with_evs(a, &es, t);
            proof {
                lemma_fronted(a.ns@, es@, t, r);
                assert forall|q: Rho| (#[trigger] after_call(*tk, sframe(a0.ns@, q, k.f), sframe(a0.ns@, q, *cg))) is Some
                    implies aft(a0.ns@, q, a1.ns@, f2, es@, after_call(*tk, sframe(a0.ns@, q, k.f), sframe(a0.ns@, q, *cg))->Some_0) by {
                    assert(sframe(a0.ns@, q, g) == sframe(a0.ns@, q, k.f));
                    assert(after_call(*tk, sframe(a0.ns@, q, g), sframe(a0.ns@, q, *cg)) is Some);
                }
                lemma_graft_ret(*x.m, *x.pol, cb, *k, a0, a1, *a, fs0, f2, *cg, es@, t, r);
            }
            Some(r)
        },
        MT::End(ML::Call(c)) => {
            let c1 = cl_clone(c, Some(KF { j: k.j, bb: k.bb, f: sf_clone(&k.f), to: k.to }));
            proof {
                assert forall|q: Rho| #[trigger] kvs(*x.m, a.ns@, q, c1.ks@) == seq![kv(*x.m, a.ns@, q, *k)] + kvs(*x.m, a.ns@, q, c.ks@) by {}
                lemma_graft_call(*x.m, *x.pol, cb, *k, a.ns@, fs0, *c, c1);
                assert(cl_in(a.ns@, c1));
                lemma_ext_refl(*a);
            }
            Some(MT::End(ML::Call(c1)))
        },
        MT::End(ML::Dead) => {
            proof { lemma_graft_dead(*x.m, *x.pol, cb, *k, a0.ns@, fs0); lemma_ext_refl(*a); }
            Some(MT::End(ML::Dead))
        },
        MT::End(ML::At(_, _)) => None,
    }
}

// ---- after a call that was left to its row ----

/// The callee of the last of `ks` returned in `cg`: `t` is what the frames do from there, `b` the body of the first.
pub open spec fn back_right(m: MirCrate, pol: Policy, b: Body, ks: Seq<KF>, n0: Seq<Node>, facts: Seq<Fact>, cg: SF, n1: Seq<Node>, t: MT) -> bool {
    forall|q: Rho, w: nat, fr: Frame, tr: Seq<Event>| facts_ok(n0, q, facts) && #[trigger] back(m, cpol(pol), kvs(m, n0, q, ks), sframe(n0, q, cg), w, fr, tr)
        ==> tdone(m, cpol(pol), b, n1, q, t, w, fr, tr)
}

proof fn lemma_back_none(m: MirCrate, pol: Policy, b: Body, ks: Seq<KF>, ns: Seq<Node>, facts: Seq<Fact>, cg: SF)
    requires ks.len() == 0,
    ensures back_right(m, pol, b, ks, ns, facts, cg, ns, MT::End(ML::Ret(cg))),
{
    assert forall|q: Rho, w: nat, fr: Frame, tr: Seq<Event>| facts_ok(ns, q, facts) && #[trigger] back(m, cpol(pol), kvs(m, ns, q, ks), sframe(ns, q, cg), w, fr, tr)
        implies tdone(m, cpol(pol), b, ns, q, MT::End(ML::Ret(cg)), w, fr, tr) by {
        lemma_end(m, cpol(pol), b, ns, q, ML::Ret(cg), w, fr, tr);
    }
}

/// One frame more, from below.
proof fn lemma_back_more(m: MirCrate, pol: Policy, cb: Body, k: KF, ks: Seq<KF>, a0: Arena, a1: Arena, a2: Arena, facts: Seq<Fact>, cg: SF, t: MT, t1: MT)
    requires
        ext(a0, a1), facts_in(a0.ns@, facts), sf_in(a0.ns@, k.f), back_right(m, pol, cb, ks, a0.ns@, facts, cg, a1.ns@, t),
        graft_right(m, pol, cb, k, a1.ns@, facts, t, a2.ns@, t1),
    ensures back_right(m, pol, inst_body(m, k.j as nat)->Some_0, seq![k] + ks, a0.ns@, facts, cg, a2.ns@, t1),
{
    hide(tdone);
    hide(popped);
    hide(back);
    lemma_facts_ext(a0, a1, facts);
    lemma_sframe_ext(a0, a1, k.f);
    let b = inst_body(m, k.j as nat)->Some_0;
    assert forall|q: Rho, w: nat, fr: Frame, tr: Seq<Event>|
        facts_ok(a0.ns@, q, facts) && #[trigger] back(m, cpol(pol), kvs(m, a0.ns@, q, seq![k] + ks), sframe(a0.ns@, q, cg), w, fr, tr)
        implies tdone(m, cpol(pol), b, a2.ns@, q, t1, w, fr, tr) by {
        let c = kv(m, a0.ns@, q, k);
        assert(kvs(m, a0.ns@, q, seq![k] + ks) =~= seq![c] + kvs(m, a0.ns@, q, ks));
        let (w1, h, r1, n, r2) = lemma_back_split(m, cpol(pol), c, kvs(m, a0.ns@, q, ks), sframe(a0.ns@, q, cg), w, fr, tr);
        assert(tdone(m, cpol(pol), cb, a1.ns@, q, t, w1, h, r1));
        assert(facts_ok(a1.ns@, q, facts));
        assert(sframe(a1.ns@, q, k.f) == sframe(a0.ns@, q, k.f));
        assert(kv(m, a1.ns@, q, k) == c);
        assert(tdone(m, cpol(pol), b, a2.ns@, q, t1, w1 + pw(n), fr, r1 + r2));
        lemma_tdone_up(m, cpol(pol), b, a2.ns@, q, t1, w1 + pw(n), w, fr, tr);
    }
}

proof fn lemma_tdone_up(m: MirCrate, cp: CallPolicy, b: Body, ns: Seq<Node>, q: Rho, t: MT, w: nat, w2: nat, fr: Frame, tr: Seq<Event>)
    requires tdone(m, cp, b, ns, q, t, w, fr, tr), w <= w2,
    ensures tdone(m, cp, b, ns, q, t, w2, fr, tr),
{
    hide(todo);
    let (e, l) = mend(ns, q, t);
    lemma_todo_up(m, cp, b, ns, q, l, w, w2, fr, tr.skip(e.len() as int));
}

/// The paths from the return in `cg` of a call left to its row: every frame of `ks` runs on, the first one of `bi`'s body `b`, up to `stops`.
#[verifier::spinoff_prover]
pub fn resume(x: &Mx, bi: usize, b: &Body, stops: &Vec<usize>, ks: &Vec<KF>, a: &mut Arena, facts: &mut Vec<Fact>, cg: SF, fuel: usize) -> (r: Option<MT>)
    requires
        tabs_ok(*x.m, *x.tb), old(a).wf(), sf_in(old(a).ns@, cg), ks_in(old(a).ns@, ks@), facts_in(old(a).ns@, old(facts)@), inst_body(*x.m, bi as nat) == Some(*b),
    ensures
        r matches Some(t) ==> {
            &&& final(a).wf() && ext(*old(a), *final(a)) && final(facts)@ == old(facts)@ && mt_in(final(a).ns@, t)
            &&& back_right(*x.m, *x.pol, *b, ks@, old(a).ns@, old(facts)@, cg, final(a).ns@, t)
        },
{
    hide(back_right);
    hide(graft_right);
    let ghost (a0, fs0) = (*a, facts@);
    if ks.len() == 0 || ks[0].j != bi { return None; }
    let none: Vec<usize> = Vec::new();
    let mut t = MT::End(ML::Ret(cg));
    let mut i = ks.len();
    let ghost mut cb = *b;
    proof { assert(ks@.skip(i as int) =~= seq![]); lemma_back_none(*x.m, *x.pol, cb, ks@.skip(i as int), a0.ns@, fs0, cg); lemma_ext_refl(a0); }
    while i > 0
        invariant
            i <= ks@.len(), ks@.len() > 0, a0 == *old(a), fs0 == old(facts)@, facts@ == fs0, a.wf(), ext(a0, *a), a0.wf(), mt_in(a.ns@, t), ks_in(a0.ns@, ks@), facts_in(a0.ns@, fs0),
            tabs_ok(*x.m, *x.tb), ks@[0].j == bi, inst_body(*x.m, bi as nat) == Some(*b), i == 0 ==> cb == *b,
            back_right(*x.m, *x.pol, cb, ks@.skip(i as int), a0.ns@, fs0, cg, a.ns@, t),
        decreases i,
    {
        i -= 1;
        let k = &ks[i];
        let kb = match t_inst_body(x.m, x.tb, k.j) { Some(kb) => kb, None => return None };
        if k.bb >= kb.blocks.len() { return None; }
        let ghost a1 = *a;
        proof { assert(sf_in(a0.ns@, ks@[i as int].f)); lemma_sframe_ext(a0, a1, k.f); lemma_facts_ext(a0, a1, fs0); }
        let co = Co { b: kb, stops: if i == 0 { stops } else { &none }, k };
        let t1 = match graft(x, &co, a, facts, &t, Ghost(cb), fuel) { Some(t1) => t1, None => return None };
        proof {
            lemma_back_more(*x.m, *x.pol, cb, *k, ks@.skip(i + 1), a0, a1, *a, fs0, cg, t, t1);
            assert(seq![*k] + ks@.skip(i + 1) =~= ks@.skip(i as int));
            lemma_ext_trans(a0, a1, *a);
            cb = *kb;
        }
        t = t1;
    }
    proof { assert(ks@.skip(0) =~= ks@); }
    Some(t)
}

} // verus!
