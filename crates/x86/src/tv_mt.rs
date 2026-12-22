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

fn is_stop(stops: &Vec<usize>, bb: usize) -> bool {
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

/// After a jump: `t` from block `to` under the facts `f1`, which hold there.
proof fn lemma_glue_to(m: MirCrate, pol: Policy, b: Body, bb: nat, a0: Arena, a1: Arena, a2: Arena, f0: SF, f1: SF, facts: Seq<Fact>, facts1: Seq<Fact>, es: Seq<SE>, st: ST, t: MT, r: MT, lt: bool)
    requires
        ext(a0, a1), ext(a1, a2), facts_in(a0.ns@, facts), evs_in(a1.ns@, es),
        blk_sim(m, pol, b, bb, a0.ns@, f0, a1.ns@, f1, es, st),
        st matches ST::To { to, fact } && mt_right(m, pol, b, to as nat, a1.ns@, facts1, f1, a2.ns@, t, false)
            && forall|q: Rho| #[trigger] facts_ok(a1.ns@, q, facts1) <== facts_ok(a1.ns@, q, facts) && (fact matches Some(x) ==> val(a1.ns@, q, x.t) == x.v),
        fronted(a2.ns@, es, t, r),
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

} // verus!
