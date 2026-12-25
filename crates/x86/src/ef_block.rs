//! **One block of MIR on terms** (docs/x86/calls.md §2.3): its statements in turn, then its terminator, each by the function of its kind. What comes out has the claim that a
//! piece takes, `ef_seg::mir_goes`.
//!
//! `Reads` is what this file asks of places and operands; it is code with a contract, so an instance proves it.
use crate::ef_may::permit;
use crate::ef_assign::{needs_x, place_rv, set_st};
#[cfg(verus_keep_ghost)]
use crate::ef_assign::{of_place, place_of, thm_rval_deref, thm_rval_place, thm_st_assign, writes};
#[cfg(verus_keep_ghost)]
use crate::ef_back::mir_rets;
use crate::ef_callee::*;
use crate::ef_drop::end_drop;
#[cfg(verus_keep_ghost)]
use crate::ef_drop::is_drop;
use crate::ef_end::*;
use crate::ef_end_call::end_call;
#[cfg(verus_keep_ghost)]
use crate::ef_end_call::call_ways;
use crate::ef_end_ret::end_ret;
use crate::ef_end_rets::end_rets;
#[cfg(verus_keep_ghost)]
use crate::ef_end_rets::{rets_as, thm_rets};
use crate::ef_life::{st_dead, st_live};
#[cfg(verus_keep_ghost)]
use crate::ef_rval::{args, rval_goes, rval_of, thm_rval_vals};
use crate::ef_rval::shown;
use crate::ef_rval::vals_rv;
#[cfg(verus_keep_ghost)]
use crate::ef_rv::done;
use crate::ef_seg::Mw;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
#[cfg(verus_keep_ghost)]
use crate::ef_site::*;
use crate::ef_state::*;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::ef_way::*;
#[cfg(verus_keep_ghost)]
use crate::tv_mt::lemma_ext_refl;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctmir::json::Json;
use ctmir::mir::{BasicBlock, Body, NonDivergingIntrinsic, Operand, Place, Rvalue, Statement, StatementKind, TerminatorKind, Ty};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_idem::fit;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_jump::is_res;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::{x_szal, Cx as Dump};
use vstd::prelude::*;

verus! {

/// Places and operands on terms, by what `self` knows of the program and of the image: `ok` is what that has to be, `sees` of which runs it speaks.
pub trait Reads {
    spec fn ok(&self, c: Dump) -> bool;

    fn copies_x(&self, c: &Dump, t: Ty) -> (r: bool)
        requires self.ok(*c),
        ensures r ==> crate::ef_take::copies(*c.m, t) && crate::ef_take::means(*c.m, t);

    spec fn sees(&self, c: Dump, w: Side) -> bool;

    fn spots(&self) -> &Vec<Spot>;

    fn place_x(&self, a: &mut Arena, c: &Dump, bd: &Body, fs: &Vec<Fact>, st: &SSt, p: &Place) -> (r: Option<(Vec<Fact>, SPl)>)
        requires old(a).wf(), cx_ok(*c), self.ok(*c), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st),
        ensures
            final(a).wf(), ext(*old(a), *final(a)),
            r matches Some((f1, d)) ==> facts_in(final(a).ns@, f1@) && pl_in(final(a).ns@, d) && forall|w: Side| w.m == *c.m && self.sees(*c, w) ==> #[trigger] place_goes(w, *bd, *p, old(a).ns@, fs@, *st, final(a).ns@, f1@, d);

    fn oper_x(&self, a: &mut Arena, c: &Dump, bd: &Body, fs: &Vec<Fact>, st: &SSt, x: &Operand) -> (r: Option<(Vec<Fact>, SV)>)
        requires old(a).wf(), cx_ok(*c), self.ok(*c), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st),
        ensures
            final(a).wf(), ext(*old(a), *final(a)),
            r matches Some((f1, sv)) ==> facts_in(final(a).ns@, f1@) && cks_in(final(a).ns@, sv.cs@) && forall|w: Side| w.m == *c.m && self.sees(*c, w) ==> #[trigger] oper_goes(w, *bd, *x, old(a).ns@, fs@, *st, final(a).ns@, f1@, sv);
}

/// A step's state in the larger arena.
pub proof fn lemma_st_in(a: Arena, b: Arena, st: SSt)
    requires ext(a, b), st_in(a.ns@, st),
    ensures st_in(b.ns@, st),
{
    lemma_st_ext(a, b, arbitrary(), arbitrary(), st, arbitrary());
}

fn facts_copy(fs: &Vec<Fact>) -> (r: Vec<Fact>)
    ensures r@ == fs@,
{
    let mut r: Vec<Fact> = Vec::new();
    let mut i: usize = 0;
    while i < fs.len()
        invariant i <= fs@.len(), r@ == fs@.take(i as int),
        decreases fs.len() - i,
    {
        r.push(fs[i]);
        i += 1;
        assert(r@ =~= fs@.take(i as int));
    }
    assert(fs@.take(i as int) =~= fs@);
    r
}

/// Operands, left to right.
pub fn opers_x<R: Reads>(rd: &R, a: &mut Arena, c: &Dump, bd: &Body, fs: &Vec<Fact>, st: &SSt, ds: &Vec<Operand>) -> (r: Option<(Vec<Fact>, Vec<SV>)>)
    requires old(a).wf(), cx_ok(*c), rd.ok(*c), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((f1, vs)) ==> facts_in(final(a).ns@, f1@) && svs_in(final(a).ns@, vs@) && vs@.len() == ds@.len()
            && forall|w: Side| w.m == *c.m && rd.sees(*c, w) ==> #[trigger] opers_goes(w, *bd, ds@, ds@.len(), old(a).ns@, fs@, *st, final(a).ns@, f1@, vs@),
{
    let ghost a0 = *a;
    let mut f = facts_copy(fs);
    let mut vs: Vec<SV> = Vec::new();
    let mut i: usize = 0;
    proof {
        lemma_ext_refl(*a);
        assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies #[trigger] opers_goes(w, *bd, ds@, 0, a0.ns@, fs@, *st, a.ns@, f@, vs@) by { assert(vs@ =~= seq![]); lemma_opers_none(w, *bd, ds@, a0.ns@, fs@, *st); }
    }
    while i < ds.len()
        invariant
            i <= ds@.len(), a.wf(), a0 == *old(a), ext(a0, *a), cx_ok(*c), rd.ok(*c), facts_in(a.ns@, f@), st_in(a0.ns@, *st), svs_in(a.ns@, vs@), vs@.len() == i,
            forall|w: Side| w.m == *c.m && rd.sees(*c, w) ==> #[trigger] opers_goes(w, *bd, ds@, i as nat, a0.ns@, fs@, *st, a.ns@, f@, vs@),
        decreases ds.len() - i,
    {
        let ghost a1 = *a;
        let ghost (f1, v1) = (f@, vs@);
        proof { lemma_st_in(a0, a1, *st); }
        let r = rd.oper_x(a, c, bd, &f, st, &ds[i]);
        proof { lemma_ext_trans(a0, a1, *a); }
        let (f2, sv) = r?;
        let ghost s = sv;
        proof { lemma_svs_ext(a1, *a, v1); }
        vs.push(sv);
        f = f2;
        proof {
            assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies #[trigger] opers_goes(w, *bd, ds@, (i + 1) as nat, a0.ns@, fs@, *st, a.ns@, f@, vs@) by {
                assert(opers_goes(w, *bd, ds@, i as nat, a0.ns@, fs@, *st, a1.ns@, f1, v1));
                assert(oper_goes(w, *bd, ds@[i as int], a1.ns@, f1, *st, a.ns@, f@, s));
                lemma_opers_more(w, *bd, ds@, i as nat, a0.ns@, fs@, *st, a1, f1, v1, *a, f@, s);
            }
        }
        i += 1;
    }
    Some((f, vs))
}

pub open spec fn none() -> Seq<Operand> { seq![] }

pub open spec fn one(x: Operand) -> Seq<Operand> { seq![x] }

pub open spec fn two(x: Operand, y: Operand) -> Seq<Operand> { seq![x, y] }

/// One operand as a list, and two.
fn oper1_x<R: Reads>(rd: &R, a: &mut Arena, c: &Dump, bd: &Body, fs: &Vec<Fact>, st: &SSt, x: &Operand) -> (r: Option<(Vec<Fact>, Vec<SV>)>)
    requires old(a).wf(), cx_ok(*c), rd.ok(*c), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((f1, vs)) ==> facts_in(final(a).ns@, f1@) && svs_in(final(a).ns@, vs@) && vs@.len() == 1
            && forall|w: Side| w.m == *c.m && rd.sees(*c, w) ==> #[trigger] opers_goes(w, *bd, one(*x), 1, old(a).ns@, fs@, *st, final(a).ns@, f1@, vs@),
{
    let ghost a0 = *a;
    let (f1, sv) = rd.oper_x(a, c, bd, fs, st, x)?;
    let ghost s = sv;
    let mut vs: Vec<SV> = Vec::new();
    vs.push(sv);
    proof {
        lemma_ext_refl(a0);
        assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies #[trigger] opers_goes(w, *bd, one(*x), 1, a0.ns@, fs@, *st, a.ns@, f1@, vs@) by {
            lemma_opers_none(w, *bd, one(*x), a0.ns@, fs@, *st);
            assert(oper_goes(w, *bd, one(*x)[0], a0.ns@, fs@, *st, a.ns@, f1@, s));
            lemma_opers_more(w, *bd, one(*x), 0, a0.ns@, fs@, *st, a0, fs@, seq![], *a, f1@, s);
            assert(seq![].push(s) =~= vs@);
        }
    }
    Some((f1, vs))
}

fn oper2_x<R: Reads>(rd: &R, a: &mut Arena, c: &Dump, bd: &Body, fs: &Vec<Fact>, st: &SSt, x: &Operand, y: &Operand) -> (r: Option<(Vec<Fact>, Vec<SV>)>)
    requires old(a).wf(), cx_ok(*c), rd.ok(*c), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((f1, vs)) ==> facts_in(final(a).ns@, f1@) && svs_in(final(a).ns@, vs@) && vs@.len() == 2
            && forall|w: Side| w.m == *c.m && rd.sees(*c, w) ==> #[trigger] opers_goes(w, *bd, two(*x, *y), 2, old(a).ns@, fs@, *st, final(a).ns@, f1@, vs@),
{
    let ghost a0 = *a;
    let ghost ds = two(*x, *y);
    let (f1, s1) = rd.oper_x(a, c, bd, fs, st, x)?;
    let ghost a1 = *a;
    proof { lemma_st_in(a0, a1, *st); }
    let r = rd.oper_x(a, c, bd, &f1, st, y);
    proof { lemma_ext_trans(a0, a1, *a); }
    let (f2, s2) = r?;
    let ghost (g1, g2) = (s1, s2);
    let mut vs: Vec<SV> = Vec::new();
    vs.push(s1);
    vs.push(s2);
    proof {
        lemma_ext_refl(a0);
        assert(svs_in(a1.ns@, seq![g1]));
        lemma_svs_ext(a1, *a, seq![g1]);
        assert(cks_in(a.ns@, seq![g1][0].cs@));
        assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies #[trigger] opers_goes(w, *bd, ds, 2, a0.ns@, fs@, *st, a.ns@, f2@, vs@) by {
            lemma_opers_none(w, *bd, ds, a0.ns@, fs@, *st);
            assert(oper_goes(w, *bd, ds[0], a0.ns@, fs@, *st, a1.ns@, f1@, g1));
            lemma_opers_more(w, *bd, ds, 0, a0.ns@, fs@, *st, a0, fs@, seq![], a1, f1@, g1);
            assert(seq![].push(g1) =~= seq![g1]);
            assert(oper_goes(w, *bd, ds[1], a1.ns@, f1@, *st, a.ns@, f2@, g2));
            lemma_opers_more(w, *bd, ds, 1, a0.ns@, fs@, *st, a1, f1@, seq![g1], *a, f2@, g2);
            assert(seq![g1].push(g2) =~= vs@);
        }
    }
    Some((f2, vs))
}

/// The operands of an rvalue that takes no place.
fn args_x<R: Reads>(rd: &R, a: &mut Arena, c: &Dump, bd: &Body, fs: &Vec<Fact>, st: &SSt, rv: &Rvalue) -> (r: Option<(Vec<Fact>, Vec<SV>)>)
    requires old(a).wf(), cx_ok(*c), rd.ok(*c), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((f1, vs)) ==> facts_in(final(a).ns@, f1@) && svs_in(final(a).ns@, vs@) && (args(*rv) matches Some(ds) && vs@.len() == ds.len()
            && forall|w: Side| w.m == *c.m && rd.sees(*c, w) ==> #[trigger] opers_goes(w, *bd, ds, ds.len(), old(a).ns@, fs@, *st, final(a).ns@, f1@, vs@)),
{
    proof { lemma_ext_refl(*a); }
    match rv {
        Rvalue::Use(Operand::RuntimeChecks(_), _) => {
            assert(args(*rv) == Some(none()));
            let f1 = facts_copy(fs);
            let vs: Vec<SV> = Vec::new();
            proof {
                assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies #[trigger] opers_goes(w, *bd, none(), 0, a.ns@, fs@, *st, a.ns@, f1@, vs@) by { assert(vs@ =~= seq![]); lemma_opers_none(w, *bd, none(), a.ns@, fs@, *st); }
            }
            Some((f1, vs))
        },
        Rvalue::Use(x, _) | Rvalue::UnaryOp(_, x) | Rvalue::Cast(_, x, _) | Rvalue::Repeat(x, _) => { assert(args(*rv) == Some(one(*x))); oper1_x(rd, a, c, bd, fs, st, x) },
        Rvalue::BinaryOp(_, x, y) | Rvalue::CheckedBinaryOp(_, x, y) => { assert(args(*rv) == Some(two(*x, *y))); oper2_x(rd, a, c, bd, fs, st, x, y) },
        Rvalue::Aggregate(_, xs) => opers_x(rd, a, c, bd, fs, st, xs),
        _ => None,
    }
}

/// What the function for an rvalue claims.
pub open spec fn rv_done<R: Reads>(rd: &R, c: Dump, bd: Body, rv: Rvalue, dt: Ty, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, a2: Arena, r: Option<(Vec<Fact>, Vec<Ck>)>) -> bool {
    r matches Some((f1, cs)) ==> facts_in(a2.ns@, f1@) && cks_in(a2.ns@, cs@) && forall|w: Side| w.m == *c.m && rd.sees(c, w) ==> #[trigger] rval_goes(w, bd, rv, dt, n0, f0, st, a2.ns@, f1@, cs@)
}

fn rv_vals<R: Reads>(rd: &R, a: &mut Arena, c: &Dump, bd: &Body, fs: &Vec<Fact>, st: &SSt, rv: &Rvalue, dt: Ty) -> (r: Option<(Vec<Fact>, Vec<Ck>)>)
    requires old(a).wf(), cx_ok(*c), rd.ok(*c), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st),
    ensures final(a).wf(), ext(*old(a), *final(a)), rv_done(rd, *c, *bd, *rv, dt, old(a).ns@, fs@, *st, *final(a), r),
{
    hide(rval_of);
    hide(svs_ok);
    let ghost a0 = *a;
    let (f1, vs) = args_x(rd, a, c, bd, fs, st, rv)?;
    let ghost a1 = *a;
    let r = vals_rv(a, c, rd.copies_x(c, dt), rv, &vs, dt);
    proof { lemma_ext_trans(a0, a1, *a); }
    let cs = r?;
    let ghost (a2, g1) = (*a, f1@);
    proof {
        lemma_ext_trans(a0, a1, a2);
        crate::tv_cut::lemma_facts_ext(a1, a2, f1@);
        assert forall|i: int| 0 <= i < vs@.len() implies cks_in(a2.ns@, (#[trigger] vs@[i]).cs@) by { crate::ef_val::lemma_cks_ext(a1, a2, arbitrary(), arbitrary(), vs@[i].cs@, arbitrary()); }
    }
    let f2 = shown(a, c, f1, rv, &vs, Ghost(dt));
    proof {
        lemma_st_in(a0, a1, *st);
        lemma_ext_trans(a1, a2, *a);
        lemma_ext_trans(a0, a1, *a);
        crate::ef_val::lemma_cks_ext(a2, *a, arbitrary(), arbitrary(), cs@, arbitrary());
        assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies #[trigger] rval_goes(w, *bd, *rv, dt, a0.ns@, fs@, *st, a.ns@, f2@, cs@) by {
            let ds = args(*rv)->Some_0;
            assert(opers_goes(w, *bd, ds, ds.len(), a0.ns@, fs@, *st, a1.ns@, g1, vs@));
            thm_rval_vals(w, *bd, *rv, dt, a0.ns@, fs@, *st, a1, g1, vs@, a2, cs@, *a, f2@);
        }
    }
    let ghost c0 = cs@;
    let cs = crate::ef_trim::trim(a, &f2, cs);
    proof {
        assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies #[trigger] rval_goes(w, *bd, *rv, dt, a0.ns@, fs@, *st, a.ns@, f2@, cs@) by {
            crate::ef_trim::lemma_told_goes(w, *bd, *rv, dt, a0.ns@, fs@, *st, a.ns@, f2@, c0, cs@);
        }
    }
    Some((f2, cs))
}

fn rv_place<R: Reads>(rd: &R, a: &mut Arena, c: &Dump, bd: &Body, fs: &Vec<Fact>, st: &SSt, rv: &Rvalue, p: &Place, dt: Ty) -> (r: Option<(Vec<Fact>, Vec<Ck>)>)
    requires old(a).wf(), cx_ok(*c), rd.ok(*c), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st), place_of(*rv) == Some(*p),
    ensures final(a).wf(), ext(*old(a), *final(a)), rv_done(rd, *c, *bd, *rv, dt, old(a).ns@, fs@, *st, *final(a), r),
{
    let ghost a0 = *a;
    let (f1, d) = rd.place_x(a, c, bd, fs, st, p)?;
    let ghost a1 = *a;
    proof { lemma_st_in(a0, a1, *st); }
    let r = place_rv(a, c, &f1, st, rv, &d, dt);
    proof { lemma_ext_trans(a0, a1, *a); }
    let (cs, fm) = r?;
    let ghost (a2, g1, gm) = (*a, f1@, fm@);
    proof {
        crate::tv_cut::lemma_facts_ext(a1, a2, f1@);
        lemma_st_in(a1, a2, *st);
        crate::ef_assign::lemma_pl_same(a1, a2, arbitrary(), arbitrary(), d, arbitrary());
        lemma_ext_refl(a2);
    }
    let f2 = match needs_x(c, rv, &d) { Some(n) => permit(a, fm, Ghost(*st), &d, n, false), None => fm };
    proof {
        lemma_ext_trans(a0, a2, *a);
        crate::ef_val::lemma_cks_ext(a2, *a, arbitrary(), arbitrary(), cs@, arbitrary());
        assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies #[trigger] rval_goes(w, *bd, *rv, dt, a0.ns@, fs@, *st, a.ns@, f2@, cs@) by {
            assert(place_goes(w, *bd, *p, a0.ns@, fs@, *st, a1.ns@, g1, d));
            thm_rval_place(w, *bd, *rv, dt, a0.ns@, fs@, *st, a1, g1, d, a2, cs@, gm, *a, f2@);
        }
    }
    Some((f2, cs))
}

/// **An rvalue**, for a place of type `dt`. `CopyForDeref` is refused for now: it wants the read of a place as a value (`ef_assign::thm_rval_deref`).
fn rval_x<R: Reads>(rd: &R, a: &mut Arena, c: &Dump, bd: &Body, fs: &Vec<Fact>, st: &SSt, rv: &Rvalue, dt: Ty) -> (r: Option<(Vec<Fact>, Vec<Ck>)>)
    requires old(a).wf(), cx_ok(*c), rd.ok(*c), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st),
    ensures final(a).wf(), ext(*old(a), *final(a)), rv_done(rd, *c, *bd, *rv, dt, old(a).ns@, fs@, *st, *final(a), r),
{
    match rv {
        Rvalue::Ref(_, _, p) | Rvalue::Reborrow(_, _, p) | Rvalue::AddressOf(_, p) | Rvalue::Len(p) | Rvalue::Discriminant(p) => rv_place(rd, a, c, bd, fs, st, rv, p, dt),
        _ => rv_vals(rd, a, c, bd, fs, st, rv, dt),
    }
}

// ---- statements ----

pub open spec fn st_done<R: Reads>(rd: &R, c: Dump, bd: Body, k: StatementKind, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, a2: Arena, r: Option<(Vec<Fact>, SSt)>) -> bool {
    r matches Some((f1, s1)) ==> facts_in(a2.ns@, f1@) && st_in(a2.ns@, s1) && forall|w: Side| w.m == *c.m && rd.sees(c, w) ==> #[trigger] stmt_goes(w, bd, k, n0, f0, st, a2.ns@, f1@, s1)
}

fn assign_x<R: Reads>(rd: &R, a: &mut Arena, c: &Dump, bd: &Body, fs: &Vec<Fact>, st: SSt, p: &Place, rv: &Rvalue) -> (r: Option<(Vec<Fact>, SSt)>)
    requires old(a).wf(), cx_ok(*c), rd.ok(*c), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, st),
    ensures final(a).wf(), ext(*old(a), *final(a)), st_done(rd, *c, *bd, StatementKind::Assign(*p, *rv), old(a).ns@, fs@, st, *final(a), r),
{
    let ghost a0 = *a;
    let (f1, d) = rd.place_x(a, c, bd, fs, &st, p)?;
    let ghost a1 = *a;
    proof { lemma_st_in(a0, a1, st); }
    let r = rval_x(rd, a, c, bd, &f1, &st, rv, d.ty);
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); }
    let (f2, cs) = r?;
    proof { lemma_st_in(a1, a2, st); crate::ef_assign::lemma_pl_same(a1, a2, arbitrary(), arbitrary(), d, arbitrary()); }
    let ghost s0 = st;
    let r = set_st(a, c, st, &d, &cs);
    proof { lemma_ext_trans(a0, a2, *a); }
    let s1 = r?;
    let ghost a3 = *a;
    let (n, _) = x_szal(c, d.ty)?;
    let ghost g2 = f2@;
    proof {
        crate::tv_cut::lemma_facts_ext(a2, a3, f2@);
        lemma_st_in(a2, a3, s0);
        crate::ef_assign::lemma_pl_same(a2, a3, arbitrary(), arbitrary(), d, arbitrary());
    }
    let f3 = permit(a, f2, Ghost(s0), &d, n, true);
    proof {
        lemma_ext_trans(a0, a3, *a);
        lemma_st_in(a3, *a, s1);
        assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies #[trigger] stmt_goes(w, *bd, StatementKind::Assign(*p, *rv), a0.ns@, fs@, s0, a.ns@, f3@, s1) by {
            assert(place_goes(w, *bd, *p, a0.ns@, fs@, s0, a1.ns@, f1@, d));
            assert(rval_goes(w, *bd, *rv, d.ty, a1.ns@, f1@, s0, a2.ns@, g2, cs@));
            thm_st_assign(w, *bd, *p, *rv, a0.ns@, fs@, s0, a1, f1@, d, a2, g2, cs@, a3, s1, *a, f3@);
        }
    }
    Some((f3, s1))
}

/// The state is passed on as it is.
fn idle_x<R: Reads>(rd: &R, a: &mut Arena, c: &Dump, bd: &Body, fs: &Vec<Fact>, st: SSt, k: &StatementKind) -> (r: Option<(Vec<Fact>, SSt)>)
    requires old(a).wf(), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, st), ctmir::sem_eff_jump::idle(*k),
    ensures final(a).wf(), ext(*old(a), *final(a)), st_done(rd, *c, *bd, *k, old(a).ns@, fs@, st, *final(a), r),
{
    let f1 = facts_copy(fs);
    proof {
        lemma_ext_refl(*a);
        assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies #[trigger] stmt_goes(w, *bd, *k, a.ns@, fs@, st, a.ns@, f1@, st) by { thm_st_idle(w, *bd, *k, a.ns@, fs@, st); }
    }
    Some((f1, st))
}

fn assume_x<R: Reads>(rd: &R, a: &mut Arena, c: &Dump, bd: &Body, fs: &Vec<Fact>, st: SSt, x: &Operand) -> (r: Option<(Vec<Fact>, SSt)>)
    requires old(a).wf(), cx_ok(*c), rd.ok(*c), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, st),
    ensures final(a).wf(), ext(*old(a), *final(a)), st_done(rd, *c, *bd, StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(*x)), old(a).ns@, fs@, st, *final(a), r),
{
    let ghost a0 = *a;
    let (f1, sv) = rd.oper_x(a, c, bd, fs, &st, x)?;
    let ghost a1 = *a;
    proof { lemma_st_in(a0, a1, st); }
    let r = st_hint(a, &f1, &st, &sv);
    proof { lemma_ext_trans(a0, a1, *a); lemma_st_in(a1, *a, st); }
    let f2 = r?;
    proof {
        assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies #[trigger] stmt_goes(w, *bd, StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(*x)), a0.ns@, fs@, st, a.ns@, f2@, st) by {
            assert(oper_goes(w, *bd, *x, a0.ns@, fs@, st, a1.ns@, f1@, sv));
        }
    }
    Some((f2, st))
}

/// Storage statements change no term.
fn storage_x<R: Reads>(rd: &R, a: &mut Arena, c: &Dump, bd: &Body, fs: &Vec<Fact>, st: SSt, k: &StatementKind) -> (r: Option<(Vec<Fact>, SSt)>)
    requires old(a).wf(), cx_ok(*c), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, st), k is StorageLive || k is StorageDead,
    ensures final(a).wf(), ext(*old(a), *final(a)), st_done(rd, *c, *bd, *k, old(a).ns@, fs@, st, *final(a), r),
{
    let ghost s0 = st;
    proof { lemma_ext_refl(*a); }
    let f1 = facts_copy(fs);
    match k {
        StatementKind::StorageLive(n) => {
            let s1 = { let pos = spot_of(rd.spots(), &st, *n); st_live(c, bd, st, *n, pos)? };
            proof { assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies #[trigger] stmt_goes(w, *bd, *k, a.ns@, fs@, s0, a.ns@, f1@, s1) by { assert(stmt_goes(w, *bd, StatementKind::StorageLive(*n), a.ns@, fs@, s0, a.ns@, fs@, s1)); } }
            Some((f1, s1))
        },
        StatementKind::StorageDead(n) => {
            let s1 = st_dead(st, *n)?;
            proof { assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies #[trigger] stmt_goes(w, *bd, *k, a.ns@, fs@, s0, a.ns@, f1@, s1) by { assert(stmt_goes(w, *bd, StatementKind::StorageDead(*n), a.ns@, fs@, s0, a.ns@, fs@, s1)); } }
            Some((f1, s1))
        },
        _ => None,
    }
}

/// **One statement.** `SetDiscriminant` and `CopyNonOverlapping` are refused.
pub fn stmt_x<R: Reads>(rd: &R, a: &mut Arena, c: &Dump, bd: &Body, fs: &Vec<Fact>, st: SSt, k: &StatementKind) -> (r: Option<(Vec<Fact>, SSt)>)
    requires old(a).wf(), cx_ok(*c), rd.ok(*c), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, st),
    ensures final(a).wf(), ext(*old(a), *final(a)), st_done(rd, *c, *bd, *k, old(a).ns@, fs@, st, *final(a), r),
{
    proof { lemma_ext_refl(*a); }
    match k {
        StatementKind::Assign(p, rv) => assign_x(rd, a, c, bd, fs, st, p, rv),
        StatementKind::StorageLive(_) | StatementKind::StorageDead(_) => storage_x(rd, a, c, bd, fs, st, k),
        StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(x)) => assume_x(rd, a, c, bd, fs, st, x),
        StatementKind::FakeRead(..) | StatementKind::PlaceMention(_) | StatementKind::AscribeUserType { .. } | StatementKind::Coverage(_) | StatementKind::ConstEvalCounter | StatementKind::Nop => idle_x(rd, a, c, bd, fs, st, k),
        _ => None,
    }
}

/// The statements of a block, in turn.
pub fn stmts_x<R: Reads>(rd: &R, a: &mut Arena, c: &Dump, bd: &Body, fs: &Vec<Fact>, st: SSt, ss: &Vec<Statement>) -> (r: Option<(Vec<Fact>, SSt)>)
    requires old(a).wf(), cx_ok(*c), rd.ok(*c), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, st),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((f1, s1)) ==> facts_in(final(a).ns@, f1@) && st_in(final(a).ns@, s1)
            && forall|w: Side| w.m == *c.m && rd.sees(*c, w) ==> #[trigger] stmts_go(w, *bd, ss@, ss@.len(), old(a).ns@, fs@, st, final(a).ns@, f1@, s1),
{
    stmts_n_x(rd, a, c, bd, fs, st, ss, ss.len())
}

/// The first `n` statements.
pub fn stmts_n_x<R: Reads>(rd: &R, a: &mut Arena, c: &Dump, bd: &Body, fs: &Vec<Fact>, st: SSt, ss: &Vec<Statement>, n: usize) -> (r: Option<(Vec<Fact>, SSt)>)
    requires n <= ss@.len(), old(a).wf(), cx_ok(*c), rd.ok(*c), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, st),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((f1, s1)) ==> facts_in(final(a).ns@, f1@) && st_in(final(a).ns@, s1)
            && forall|w: Side| w.m == *c.m && rd.sees(*c, w) ==> #[trigger] stmts_go(w, *bd, ss@, n as nat, old(a).ns@, fs@, st, final(a).ns@, f1@, s1),
{
    let ghost (a0, s0) = (*a, st);
    let mut f = facts_copy(fs);
    let mut s = st;
    let mut i: usize = 0;
    proof {
        lemma_ext_refl(*a);
        assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies #[trigger] stmts_go(w, *bd, ss@, 0, a0.ns@, fs@, s0, a.ns@, f@, s) by { lemma_none(w, *bd, ss@, a0.ns@, fs@, s0); }
    }
    while i < n
        invariant
            i <= n <= ss@.len(), a.wf(), a0 == *old(a), ext(a0, *a), cx_ok(*c), rd.ok(*c), facts_in(a.ns@, f@), st_in(a.ns@, s),
            forall|w: Side| w.m == *c.m && rd.sees(*c, w) ==> #[trigger] stmts_go(w, *bd, ss@, i as nat, a0.ns@, fs@, s0, a.ns@, f@, s),
        decreases n - i,
    {
        let ghost (a1, f1, s1) = (*a, f@, s);
        let r = stmt_x(rd, a, c, bd, &f, s, &ss[i].kind);
        proof { lemma_ext_trans(a0, a1, *a); }
        let (f2, s2) = r?;
        f = f2;
        s = s2;
        i += 1;
        proof {
            assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies #[trigger] stmts_go(w, *bd, ss@, i as nat, a0.ns@, fs@, s0, a.ns@, f@, s) by {
                assert(stmts_go(w, *bd, ss@, (i - 1) as nat, a0.ns@, fs@, s0, a1.ns@, f1, s1));
                assert(stmt_goes(w, *bd, ss@[i - 1].kind, a1.ns@, f1, s1, a.ns@, f@, s));
                lemma_more(w, *bd, ss@, (i - 1) as nat, a0.ns@, fs@, s0, a1.ns@, f1, s1, a.ns@, f@, s);
            }
        }
    }
    Some((f, s))
}

/// What a terminator that is a step of its own claims: its ways, and whether it may end in a panic.
pub open spec fn tm_done<R: Reads>(rd: &R, c: Dump, bd: Body, t: TerminatorKind, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, a2: Arena, r: Option<(Vec<Mw>, bool)>) -> bool {
    r matches Some((ws, die)) ==> mws_in(a2.ns@, ws@) && forall|w: Side| w.m == *c.m && rd.sees(c, w) ==> #[trigger] term_goes(w, bd, t, n0, f0, st, a2.ns@, ws@, die)
}

fn switch_x<R: Reads>(rd: &R, a: &mut Arena, c: &Dump, bd: &Body, fs: &Vec<Fact>, st: &SSt, x: &Operand, tg: &ctmir::mir::SwitchTargets) -> (r: Option<(Vec<Mw>, bool)>)
    requires old(a).wf(), cx_ok(*c), rd.ok(*c), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st),
    ensures final(a).wf(), ext(*old(a), *final(a)), tm_done(rd, *c, *bd, TerminatorKind::SwitchInt { discr: *x, targets: *tg }, old(a).ns@, fs@, *st, *final(a), r),
{
    let ghost a0 = *a;
    let (f1, sv) = rd.oper_x(a, c, bd, fs, st, x)?;
    let ghost a1 = *a;
    proof { lemma_st_in(a0, a1, *st); }
    let r = end_switch(a, &f1, st, &sv, tg);
    proof { lemma_ext_trans(a0, a1, *a); }
    let ws = r?;
    proof {
        assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies #[trigger] term_goes(w, *bd, TerminatorKind::SwitchInt { discr: *x, targets: *tg }, a0.ns@, fs@, *st, a.ns@, ws@, false) by {
            assert(oper_goes(w, *bd, *x, a0.ns@, fs@, *st, a1.ns@, f1@, sv));
        }
    }
    Some((ws, false))
}

fn assert_x<R: Reads>(rd: &R, a: &mut Arena, c: &Dump, bd: &Body, fs: &Vec<Fact>, st: &SSt, x: &Operand, expected: bool, to: usize, Ghost(t): Ghost<TerminatorKind>) -> (r: Option<(Vec<Mw>, bool)>)
    requires old(a).wf(), cx_ok(*c), rd.ok(*c), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st), is_assert(t, *x, expected, to),
    ensures final(a).wf(), ext(*old(a), *final(a)), tm_done(rd, *c, *bd, t, old(a).ns@, fs@, *st, *final(a), r),
{
    let ghost a0 = *a;
    let (f1, sv) = rd.oper_x(a, c, bd, fs, st, x)?;
    let ghost a1 = *a;
    proof { lemma_st_in(a0, a1, *st); }
    let r = end_assert(a, &f1, st, &sv, expected, to);
    proof { lemma_ext_trans(a0, a1, *a); }
    let (ws, die) = r?;
    proof {
        assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies #[trigger] term_goes(w, *bd, t, a0.ns@, fs@, *st, a.ns@, ws@, die) by {
            assert(oper_goes(w, *bd, *x, a0.ns@, fs@, *st, a1.ns@, f1@, sv));
        }
    }
    Some((ws, die))
}

/// A call: the arguments, then the place of the result.
fn call_x<R: Reads>(rd: &R, a: &mut Arena, c: &Dump, bd: &Body, fs: &Vec<Fact>, st: &SSt, g: &Operand, ds: &Vec<Operand>, d: &Place, to: Option<usize>, Ghost(t): Ghost<TerminatorKind>) -> (r: Option<(Vec<Mw>, bool)>)
    requires old(a).wf(), cx_ok(*c), rd.ok(*c), fit(*c.m), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st), is_call(t, *g, ds@, *d, to),
    ensures final(a).wf(), ext(*old(a), *final(a)), tm_done(rd, *c, *bd, t, old(a).ns@, fs@, *st, *final(a), r),
{
    hide(is_call);
    let ghost a0 = *a;
    let (f1, vs) = opers_x(rd, a, c, bd, fs, st, ds)?;
    let ghost a1 = *a;
    proof { lemma_st_in(a0, a1, *st); }
    let r = rd.place_x(a, c, bd, &f1, st, d);
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); }
    let (f2, pl) = r?;
    let ghost (gs, gp) = (vs@, pl);
    proof { lemma_svs_ext(a1, a2, gs); lemma_st_in(a1, a2, *st); }
    // a swap reads and writes values of its type, which `rd` must know to have a meaning
    let sw = match (to, crate::ef_swap::swaps_at(c, g)) { (Some(k), Some(u)) => if rd.copies_x(c, u) { Some((k, u)) } else { None }, _ => None };
    let r = match sw {
        Some((k, u)) => match crate::ef_swap::swap_call(a, c, g, ds, &f2, st, &vs, &pl, k, u) { Some(ws) => Some((ws, false)), None => None },
        None => end_call(a, c, rd.spots(), g, ds, &f2, st, vs, pl, to),
    };
    proof { lemma_ext_trans(a0, a2, *a); }
    let (ws, die) = r?;
    proof {
        assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies #[trigger] term_goes(w, *bd, t, a0.ns@, fs@, *st, a.ns@, ws@, die) by {
            assert(opers_goes(w, *bd, ds@, ds@.len(), a0.ns@, fs@, *st, a1.ns@, f1@, gs));
            assert(place_goes(w, *bd, *d, a1.ns@, f1@, *st, a2.ns@, f2@, gp));
            lemma_site(w, *bd, ds@, *d, a0.ns@, fs@, *st, a1, f1@, gs, a2, f2@, gp);
            assert(call_ways(*c.m, *g, ds@, to, a2.ns@, f2@, *st, gs, gp, a.ns@, ws@, die));
        }
    }
    Some((ws, die))
}

/// The operand that reads the result.
fn result_op() -> (r: Operand)
    ensures is_res(r),
{
    Operand::Copy(Place { local: 0, projection: Vec::new() })
}

/// The return of an activation that was unfolded in this piece.
fn return_x<R: Reads>(rd: &R, a: &mut Arena, c: &Dump, bd: &Body, fs: &Vec<Fact>, st: &SSt) -> (r: Option<(Vec<Mw>, bool)>)
    requires old(a).wf(), cx_ok(*c), rd.ok(*c), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st),
    ensures final(a).wf(), ext(*old(a), *final(a)), tm_done(rd, *c, *bd, TerminatorKind::Return, old(a).ns@, fs@, *st, *final(a), r),
{
    hide(is_res);
    let ghost a0 = *a;
    let x = result_op();
    let (f1, sv) = rd.oper_x(a, c, bd, fs, st, &x)?;
    let ghost a1 = *a;
    proof { lemma_st_in(a0, a1, *st); }
    let r = end_ret(a, c, &f1, st, &sv);
    proof { lemma_ext_trans(a0, a1, *a); }
    let ws = r?;
    proof {
        assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies #[trigger] term_goes(w, *bd, TerminatorKind::Return, a0.ns@, fs@, *st, a.ns@, ws@, false) by {
            assert(oper_goes(w, *bd, x, a0.ns@, fs@, *st, a1.ns@, f1@, sv));
        }
    }
    Some((ws, false))
}

fn drop_x<R: Reads>(rd: &R, a: &mut Arena, c: &Dump, bd: &Body, fs: &Vec<Fact>, st: &SSt, d: &Place, to: usize, Ghost(t): Ghost<TerminatorKind>) -> (r: Option<(Vec<Mw>, bool)>)
    requires old(a).wf(), cx_ok(*c), rd.ok(*c), fit(*c.m), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st), is_drop(t, *d, to),
    ensures final(a).wf(), ext(*old(a), *final(a)), tm_done(rd, *c, *bd, t, old(a).ns@, fs@, *st, *final(a), r),
{
    hide(is_drop);
    let ghost a0 = *a;
    let (f1, pl) = rd.place_x(a, c, bd, fs, st, d)?;
    let ghost a1 = *a;
    proof { lemma_st_in(a0, a1, *st); }
    let r = end_drop(a, c, rd.spots(), &f1, st, &pl, to);
    proof { lemma_ext_trans(a0, a1, *a); }
    let ws = r?;
    proof {
        assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies #[trigger] term_goes(w, *bd, t, a0.ns@, fs@, *st, a.ns@, ws@, false) by {
            assert(place_goes(w, *bd, *d, a0.ns@, fs@, *st, a1.ns@, f1@, pl));
        }
    }
    Some((ws, false))
}

/// **The terminator.** The return of the piece's first activation is no step of its own (`ret_block_x`, for `ef_ret`): `end_ret` refuses it.
pub fn term_x<R: Reads>(rd: &R, a: &mut Arena, c: &Dump, bd: &Body, fs: &Vec<Fact>, st: &SSt, t: &TerminatorKind) -> (r: Option<(Vec<Mw>, bool)>)
    requires old(a).wf(), cx_ok(*c), rd.ok(*c), fit(*c.m), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st),
    ensures final(a).wf(), ext(*old(a), *final(a)), tm_done(rd, *c, *bd, *t, old(a).ns@, fs@, *st, *final(a), r),
{
    proof { lemma_ext_refl(*a); }
    match t {
        TerminatorKind::Goto { target } => {
            let ws = end_goto(a, fs, st, *target)?;
            proof { assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies #[trigger] term_goes(w, *bd, *t, a.ns@, fs@, *st, a.ns@, ws@, false) by { assert(term_goes(w, *bd, TerminatorKind::Goto { target: *target }, a.ns@, fs@, *st, a.ns@, ws@, false)); } }
            Some((ws, false))
        },
        TerminatorKind::SwitchInt { discr, targets } => switch_x(rd, a, c, bd, fs, st, discr, targets),
        TerminatorKind::Assert { cond, expected, target, .. } => assert_x(rd, a, c, bd, fs, st, cond, *expected, *target, Ghost(*t)),
        TerminatorKind::Call { func, args, destination, target, .. } => call_x(rd, a, c, bd, fs, st, func, args, destination, *target, Ghost(*t)),
        TerminatorKind::Unreachable | TerminatorKind::Abort => {
            let die = match t { TerminatorKind::Abort => true, _ => false };
            let ws: Vec<Mw> = Vec::new();
            proof { assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies #[trigger] term_goes(w, *bd, *t, a.ns@, fs@, *st, a.ns@, ws@, die) by { assert(ws@ =~= seq![]); thm_end_none(w, *bd, *t, a.ns@, fs@, *st); } }
            Some((ws, die))
        },
        TerminatorKind::Return => return_x(rd, a, c, bd, fs, st),
        TerminatorKind::Drop { place, target, .. } => drop_x(rd, a, c, bd, fs, st, place, *target, Ghost(*t)),
        _ => None,
    }
}

/// The body and the block that `st` is at.
pub fn here_x<'a>(c: &Dump<'a>, st: &SSt) -> (r: Option<(&'a Body, &'a BasicBlock)>)
    ensures r matches Some((bd, k)) ==> forall|w: Side| w.m == *c.m ==> #[trigger] at_block(w, *st, *bd, *k),
{
    if st.frs.len() == 0 { return None; }
    let (i, bb) = { let f = &st.frs[st.frs.len() - 1]; (f.inst, f.bb) };
    if i >= c.m.insts.len() { return None; }
    let bd = match &c.m.insts[i].body { Some(b) => b, None => return None };
    if bb >= bd.blocks.len() { return None; }
    Some((bd, &bd.blocks[bb]))
}

/// The result in the parts `res`, if it can be cut so.
fn result_x<R: Reads>(rd: &R, a: &mut Arena, c: &Dump, bd: &Body, fs: &Vec<Fact>, st: &SSt, x: &Operand, res: &Vec<crate::ef_act::Rp>) -> (r: Option<(Vec<Fact>, SV)>)
    requires old(a).wf(), cx_ok(*c), rd.ok(*c), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st), is_res(*x),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((f2, sv)) ==> facts_in(final(a).ns@, f2@) && cks_in(final(a).ns@, sv.cs@) && forall|w: Side| w.m == *c.m && rd.sees(*c, w) ==> #[trigger] oper_goes(w, *bd, *x, old(a).ns@, fs@, *st, final(a).ns@, f2@, sv),
{
    let ghost a1 = *a;
    let r = rd.oper_x(a, c, bd, fs, st, x);
    let ghost a2 = *a;
    let (f2, sv0) = r?;
    let ghost gv = sv0;
    let sv = crate::ef_pad::padded(a, c, sv0, res);
    proof {
        lemma_ext_trans(a1, a2, *a);
        lemma_st_in(a1, a2, *st);
        crate::tv_cut::lemma_facts_ext(a2, *a, f2@);
        assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies #[trigger] oper_goes(w, *bd, *x, a1.ns@, fs@, *st, a.ns@, f2@, sv) by {
            assert(oper_goes(w, *bd, *x, a1.ns@, fs@, *st, a2.ns@, f2@, gv));
            crate::ef_pad::lemma_padded_goes(w, *bd, *x, x->Copy_0, a1.ns@, fs@, *st, a2, *a, f2@, gv, sv);
        }
    }
    Some((f2, sv))
}

/// **The block with which the piece's first activation returns**: the state after its statements, the result's chunks, in the parts `res` if they can be cut so, and their type. `None` for a block with another end.
pub fn ret_block_x<R: Reads>(rd: &R, a: &mut Arena, c: &Dump, fs: &Vec<Fact>, st: SSt, res: &Vec<crate::ef_act::Rp>) -> (r: Option<(Mw, Vec<Ck>, Ty)>)
    requires old(a).wf(), cx_ok(*c), rd.ok(*c), fit(*c.m), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, st),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((y, cs, rt)) ==> facts_in(final(a).ns@, y.facts@) && st_in(final(a).ns@, y.st) && cks_in(final(a).ns@, cs@)
            && forall|w: Side| w.m == *c.m && rd.sees(*c, w) ==> #[trigger] mir_rets(w, old(a).ns@, fs@, st, final(a).ns@, y, cs@, rt),
{
    hide(is_res);
    hide(at_block);
    hide(rets_as);
    let ghost (a0, s0) = (*a, st);
    proof { lemma_ext_refl(*a); }
    if st.frs.len() != 1 { return None; }
    let (bd, k) = here_x(c, &st)?;
    match k.terminator.kind { TerminatorKind::Return => {}, _ => return None }
    let (f1, s1) = stmts_x(rd, a, c, bd, fs, st, &k.statements)?;
    let ghost a1 = *a;
    let x = result_op();
    let r = result_x(rd, a, c, bd, &f1, &s1, &x, res);
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); lemma_st_in(a1, a2, s1); }
    let (f2, sv) = r?;
    let (y, cs) = end_rets(a, &f2, &s1, &sv)?;
    proof {
        assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies #[trigger] mir_rets(w, a0.ns@, fs@, s0, a.ns@, y, cs@, sv.ty) by {
            assert(stmts_go(w, *bd, k.statements@, k.statements@.len(), a0.ns@, fs@, s0, a1.ns@, f1@, s1));
            assert(oper_goes(w, *bd, x, a1.ns@, f1@, s1, a2.ns@, f2@, sv));
            assert(at_block(w, s0, *bd, *k));
            thm_rets(w, *bd, *k, x, a0.ns@, fs@, s0, a1.ns@, f1@, s1, a2.ns@, f2@, sv, y, cs@, sv.ty);
        }
    }
    Some((y, cs, sv.ty))
}

/// **One block**: from `st`, which is at the start of block `st.frs.last().bb` of `bd`, the ways it can go.
pub fn block_x<R: Reads>(rd: &R, a: &mut Arena, c: &Dump, fs: &Vec<Fact>, st: SSt) -> (r: Option<(Vec<Mw>, bool)>)
    requires old(a).wf(), cx_ok(*c), rd.ok(*c), fit(*c.m), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, st),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((ws, die)) ==> mws_in(final(a).ns@, ws@) && forall|w: Side| w.m == *c.m && rd.sees(*c, w) ==> #[trigger] mir_goes(w, old(a).ns@, fs@, st, final(a).ns@, ws@, die),
{
    let ghost (a0, s0) = (*a, st);
    proof { lemma_ext_refl(*a); }
    let (bd, k) = here_x(c, &st)?;
    let (f1, s1) = stmts_x(rd, a, c, bd, fs, st, &k.statements)?;
    let ghost a1 = *a;
    let r = term_x(rd, a, c, bd, &f1, &s1, &k.terminator.kind);
    proof { lemma_ext_trans(a0, a1, *a); }
    let (ws, die) = r?;
    proof {
        assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies #[trigger] mir_goes(w, a0.ns@, fs@, s0, a.ns@, ws@, die) by {
            assert(stmts_go(w, *bd, k.statements@, k.statements@.len(), a0.ns@, fs@, s0, a1.ns@, f1@, s1));
            assert(term_goes(w, *bd, k.terminator.kind, a1.ns@, f1@, s1, a.ns@, ws@, die));
            assert(at_block(w, s0, *bd, *k));
            thm_block(w, *bd, *k, a0.ns@, fs@, s0, a1.ns@, f1@, s1, a.ns@, ws@, die);
        }
    }
    Some((ws, die))
}

} // verus!
