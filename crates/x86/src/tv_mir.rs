//! Symbolic MIR (docs/x86/design.md §8): statements and terminators of `ctmir::sem` over symbolic frames. Each fn says
//! what the MIR step did *if it succeeded*: a panic or undefined behaviour has no claim (`refine::fn_refines`), so nothing
//! here proves a MIR step defined. `None`/`false` refuses a construct and claims nothing.
#[cfg(verus_keep_ghost)]
use crate::tv_mir_int::flag_val;
use crate::tv_mir_rv::*;
#[cfg(verus_keep_ghost)]
use ctcore::syntax::BinOp;
use crate::tv_mir_term::*;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{Event, Frame};
use ctmir::eval_tab::Tabs;
#[cfg(verus_keep_ghost)]
use ctmir::eval_tab::tabs_ok;
use ctmir::mir::*;
use ctmir::policy::Policy;
#[cfg(verus_keep_ghost)]
use ctmir::policy::cpol;
#[cfg(verus_keep_ghost)]
use ctmir::sem::{exec_stmt, exec_stmts, mir_run, step_term, store, eval_place, Out, PRes, Step};
use vstd::prelude::*;

verus! {

/// The events `es` grew by are `e`.
pub open spec fn grew_by(n0: Seq<Node>, es0: Seq<SE>, n1: Seq<Node>, es1: Seq<SE>, q: Rho, e: Seq<Event>) -> bool {
    sevs(n1, q, es1) == sevs(n0, q, es0) + e
}

/// The first `n` statements of `ss`, from the frame `f0` to `f1`.
pub open spec fn stmts_sim(m: MirCrate, b: Body, ss: Seq<Statement>, n0: Seq<Node>, f0: SF, es0: Seq<SE>, n1: Seq<Node>, f1: SF, es1: Seq<SE>) -> bool {
    forall|q: Rho| (#[trigger] exec_stmts(m, b, sframe(n0, q, f0), ss, ss.len())) matches Some((f2, e, _))
        ==> f2 == sframe(n1, q, f1) && grew_by(n0, es0, n1, es1, q, e)
}

pub fn sym_stmts(m: &MirCrate, tb: &Tabs, b: &Body, a: &mut Arena, f: &mut SF, ss: &Vec<Statement>, es: &mut Vec<SE>) -> (r: bool)
    requires tabs_ok(*m, *tb), old(a).wf(), sf_in(old(a).ns@, *old(f)), evs_in(old(a).ns@, old(es)@),
    ensures
        r ==> {
            &&& final(a).wf() && ext(*old(a), *final(a))
            &&& sf_in(final(a).ns@, *final(f)) && evs_in(final(a).ns@, final(es)@)
            &&& stmts_sim(*m, *b, ss@, old(a).ns@, *old(f), old(es)@, final(a).ns@, *final(f), final(es)@)
        },
{
    let ghost a0 = *a;
    let ghost f0 = *f;
    let ghost es0 = es@;
    let mut i: usize = 0;
    proof {
        assert forall|q: Rho| #[trigger] sevs(a.ns@, q, es@) == sevs(a0.ns@, q, es0) + Seq::<Event>::empty() by {
            assert(sevs(a.ns@, q, es@) =~= sevs(a0.ns@, q, es0) + Seq::<Event>::empty());
        }
    }
    while i < ss.len()
        invariant
            tabs_ok(*m, *tb), a0.wf(), a.wf(), ext(a0, *a), sf_in(a.ns@, *f), evs_in(a.ns@, es@), evs_in(a0.ns@, es0), i <= ss@.len(),
            forall|q: Rho| (#[trigger] exec_stmts(*m, *b, sframe(a0.ns@, q, f0), ss@, i as nat)) matches Some((f2, e, n))
                ==> f2 == sframe(a.ns@, q, *f) && sevs(a.ns@, q, es@) == sevs(a0.ns@, q, es0) + e,
        decreases ss.len() - i,
    {
        let ghost a1 = *a;
        let ghost f1 = *f;
        let ghost es1 = es@;
        let ev = match e_stmt(m, tb, b, a, f, &ss[i]) { Some(x) => x, None => return false };
        match ev { Some(x) => es.push(x), None => {} }
        proof {
            lemma_evs_ext(a1, *a, es1);
            assert forall|k: int| 0 <= k < es@.len() implies (#[trigger] es@[k]).a < a.ns@.len() && es@[k].b < a.ns@.len() by {
                if k < es1.len() { assert(es@[k] == es1[k]); }
            }
            assert forall|q: Rho| true implies ((#[trigger] exec_stmts(*m, *b, sframe(a0.ns@, q, f0), ss@, (i + 1) as nat)) matches Some((f2, e, n))
                ==> f2 == sframe(a.ns@, q, *f) && sevs(a.ns@, q, es@) == sevs(a0.ns@, q, es0) + e) by {
                match exec_stmts(*m, *b, sframe(a0.ns@, q, f0), ss@, i as nat) {
                    Some((g1, e1, n1)) => {
                        assert(sevs(a1.ns@, q, es1) == sevs(a0.ns@, q, es0) + e1);
                        lemma_sevs_ext(a1, *a, q, es1);
                        assert(sevs(a.ns@, q, es@) =~= sevs(a1.ns@, q, es1) + opt_ev(a.ns@, q, ev));
                        match exec_stmt(*m, *b, g1, ss@[i as int]) {
                            Some((g2, e2, n2)) => {
                                assert((sevs(a0.ns@, q, es0) + e1) + e2 =~= sevs(a0.ns@, q, es0) + (e1 + e2));
                            },
                            None => {},
                        }
                    },
                    None => {},
                }
            }
        }
        i += 1;
    }
    true
}

/// A terminator's outcome over the symbolic frame. `To`: on to `to`, and if `fact` is given it holds on every run that
/// goes on (an `Assert`'s condition). `Sw`: to the first branch whose value is the term `d`'s, else to `other`; its
/// `Cond(d)` is already in the events. `Call`: instance `j` runs from the frame `cf`, whose return `sym_ret` handles.
/// `Dead`: no run goes on.
pub enum ST { To { to: usize, fact: Option<Fact> }, Sw { d: usize, br: Vec<(u64, usize)>, other: usize }, Ret, Call { j: usize, cf: SF, to: usize }, Dead }

/// The block `Sw` picks.
pub open spec fn sw_to(br: Seq<(u64, usize)>, other: usize, d: u64) -> usize
    decreases br.len(),
{
    if br.len() == 0 { other } else if br[0].0 == d { br[0].1 } else { sw_to(br.drop_first(), other, d) }
}

/// The caller's frame after the call `t`, made in `fr`, of a body without `&mut` parameters returned in `cf`, and the
/// destination's events.
pub open spec fn after_call(t: TerminatorKind, fr: Frame, cf: Frame) -> Option<(Frame, Seq<Event>)> {
    match t {
        TerminatorKind::Call { destination, .. } => match eval_place(fr, destination) {
            Some((PRes::At(l), e)) => if cf.locals.len() > 0 {
                match store(fr, l, cf.locals[0]) { Some(f2) => Some((f2, e)), None => None }
            } else { None },
            _ => None,
        },
        _ => None,
    }
}

/// What `st` says of the terminator `t` run from `fr`, the frame of `f1` under `q`. A run that stops elsewhere than at a
/// `Return` has no claim.
pub open spec fn term_sim(m: MirCrate, pol: Policy, b: Body, t: TerminatorKind, st: ST, n0: Seq<Node>, f0: SF, es0: Seq<SE>,
    n1: Seq<Node>, f1: SF, es1: Seq<SE>) -> bool {
    forall|q: Rho, fuel: nat| #![trigger step_term(m, cpol(pol), b, t, sframe(n0, q, f0), fuel)]
        match step_term(m, cpol(pol), b, t, sframe(n0, q, f0), fuel) {
            Step::Jump(k, f2, e, _) => match st {
                ST::To { to, fact } => k == to && f2 == sframe(n1, q, f1) && grew_by(n0, es0, n1, es1, q, e)
                    && (fact matches Some(x) ==> val(n1, q, x.t) == x.v),
                ST::Sw { d, br, other } => k == sw_to(br@, other, val(n1, q, d)) && f2 == sframe(n1, q, f1) && grew_by(n0, es0, n1, es1, q, e),
                ST::Call { j, cf, to } => k == to && fuel > 0
                    && (mir_run(m, cpol(pol), j as nat, sframe(n1, q, cf), (fuel - 1) as nat) matches Out::Done(g, e1, _)
                        && (after_call(t, sframe(n1, q, f1), g) matches Some((f3, e2))
                            && f3 == f2 && sevs(n1, q, es1) + e1 + e2 == sevs(n0, q, es0) + e)),
                ST::Ret | ST::Dead => false,
            },
            Step::Stop(Out::Done(f2, e, _)) => st is Ret && f2 == sframe(n1, q, f1) && grew_by(n0, es0, n1, es1, q, e),
            Step::Stop(_) => true,
        }
}

pub open spec fn st_in(ns: Seq<Node>, st: ST) -> bool {
    match st {
        ST::To { fact: Some(x), .. } => x.t < ns.len(),
        ST::Sw { d, .. } => d < ns.len(),
        ST::Call { cf, .. } => sf_in(ns, cf),
        _ => true,
    }
}

/// Refuses a call of a body with a `&mut` parameter, a marked callee (`key_mark`), and a drop that runs glue.
pub fn sym_term(m: &MirCrate, tb: &Tabs, pol: &Policy, b: &Body, a: &mut Arena, f: &mut SF, t: &TerminatorKind, es: &mut Vec<SE>) -> (r: Option<ST>)
    requires tabs_ok(*m, *tb), old(a).wf(), sf_in(old(a).ns@, *old(f)), evs_in(old(a).ns@, old(es)@),
    ensures
        r matches Some(st) ==> {
            &&& final(a).wf() && ext(*old(a), *final(a))
            &&& sf_in(final(a).ns@, *final(f)) && evs_in(final(a).ns@, final(es)@) && st_in(final(a).ns@, st)
            &&& term_sim(*m, *pol, *b, *t, st, old(a).ns@, *old(f), old(es)@, final(a).ns@, *final(f), final(es)@)
        },
{
    e_term(m, tb, pol, b, a, f, t, es)
}

/// The caller's frame after the callee returned in `cf`: `t` is the `Call` that `sym_term` gave `ST::Call` for.
pub fn sym_ret(m: &MirCrate, tb: &Tabs, a: &mut Arena, f: &mut SF, t: &TerminatorKind, cf: &SF, es: &mut Vec<SE>) -> (r: bool)
    requires tabs_ok(*m, *tb), old(a).wf(), sf_in(old(a).ns@, *old(f)), sf_in(old(a).ns@, *cf), evs_in(old(a).ns@, old(es)@),
    ensures
        r ==> {
            &&& final(a).wf() && ext(*old(a), *final(a))
            &&& sf_in(final(a).ns@, *final(f)) && evs_in(final(a).ns@, final(es)@)
            &&& forall|q: Rho|
                (#[trigger] after_call(*t, sframe(old(a).ns@, q, *old(f)), sframe(old(a).ns@, q, *cf))) matches Some((f2, e))
                ==> f2 == sframe(final(a).ns@, q, *final(f)) && grew_by(old(a).ns@, old(es)@, final(a).ns@, final(es)@, q, e)
        },
{
    e_ret(a, f, t, cf, es)
}

/// The entry frame of instance `i` on `args`, its parameters none of them `&mut`.
pub fn sym_entry(m: &MirCrate, tb: &Tabs, i: usize, a: &mut Arena, args: Vec<SV>) -> (r: Option<SF>)
    requires tabs_ok(*m, *tb), old(a).wf(), svs_in(old(a).ns@, args@),
    ensures
        r matches Some(f) ==> {
            &&& final(a).wf() && ext(*old(a), *final(a)) && sf_in(final(a).ns@, f)
            &&& forall|q: Rho, sl: Seq<ctcore::sem::Val>| sl.len() == args@.len() && (forall|k: int| 0 <= k < sl.len() ==> sl[k] is Unit) ==>
                sframe(final(a).ns@, q, f) == #[trigger] ctmir::sem::mir_entry(*m, i as nat, svals(old(a).ns@, q, args@), sl)
        },
{
    match e_entry(m, tb, i, a, &args) { Some((f, _)) => Some(f), None => None }
}

proof fn lemma_evs_ext(a: Arena, b: Arena, es: Seq<SE>)
    requires ext(a, b), evs_in(a.ns@, es),
    ensures evs_in(b.ns@, es),
{
}

/// Hand-derived results: the carry of `0xff + 1` at 8 bits, the borrow of `0 - 1`, no overflow of `0xff * 0xff` at 16
/// bits, and the block a switch picks.
proof fn witness_tv_mir() {
    assert(flag_val(BinOp::Add, 8, 0xff, 1, 0) == 1) by (compute);
    assert(flag_val(BinOp::Sub, 64, 0, 1, 0xffff_ffff_ffff_ffff) == 1) by (compute);
    assert(flag_val(BinOp::Mul, 16, 0xff, 0xff, 0xfe01) == 0) by (compute);
    assert(sw_to(seq![(1u64, 5usize), (2u64, 6usize)], 9, 2) == 6) by (compute);
    assert(sw_to(seq![(1u64, 5usize), (2u64, 6usize)], 9, 3) == 9) by (compute);
}

} // verus!
