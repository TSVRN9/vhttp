//! **What a call reads, on terms** (docs/x86/calls.md §2.3): its operands one by one (`opers_goes`), its destination (`place_goes`), and both together (`site_goes`).
#[cfg(verus_keep_ghost)]
use crate::ef_rvp::{counted, pl_fits};
#[cfg(verus_keep_ghost)]
use crate::ef_begin::MOST;
use crate::ef_callee::*;
use crate::ef_end::*;
#[cfg(verus_keep_ghost)]
use crate::ef_frame::*;
#[cfg(verus_keep_ghost)]
use crate::ef_go::*;
#[cfg(verus_keep_ghost)]
use crate::ef_life::*;
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
use crate::ef_state::*;
use crate::ef_term::*;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::ef_way::*;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
use crate::tv_term::*;
use ctmir::mir::{Operand, Ty};
#[cfg(verus_keep_ghost)]
use ctmir::mir::{Body, GenericArgs, MirCrate, Place, TerminatorKind};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::{oper, opers, place};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_idem::{fit, lemma_opers, tidy};
use ctmir::sem_eff_idem::x_tidy;
use ctmir::sem_eff_okx::x_rust_call;
use ctmir::sem_eff_xr::x_panics;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_jump::{lemma_call_same, lemma_call_term, lemma_locals_new};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::leaf_of;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::{call, new_locals, panics, stop, target_of, term, Tgt};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::Cx as Dump;
#[cfg(verus_keep_ghost)]
use ctmir::sem_heap::BShape;
use vstd::prelude::*;

verus! {

// ---- the operands ----

/// What the first `n` operands `ds` come to from `p`, as `ef_end::oper_at` says it of one.
pub open spec fn opers_at(w: Side, bd: Body, ds: Seq<Operand>, n: nat, n1: Seq<Node>, f1: Seq<Fact>, st: SSt, svs: Seq<SV>, b: Bk, v: Vw, p: Pt, ch1: Ch, o: Result<Seq<EV>, Er>) -> bool {
    &&& ch_le(p.ch, ch1) && forall|e: EEnv| #[trigger] under(w, e, ch1) ==> opers(w.m, e, bd, p.c.mem, p.c.stk.last(), ds, n) == o
    &&& match o { Ok(xs) => facts_ok(n1, b.q, f1) && mir_ok(n1, st, b, v, Pt { ch: ch1, ..p }) && svs_ok(v, n1, b.q, svs, xs), Err(r) => r is Ub }
}

/// **The first operands on terms.**
#[verifier::opaque]
pub open spec fn opers_goes(w: Side, bd: Body, ds: Seq<Operand>, n: nat, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, n1: Seq<Node>, f1: Seq<Fact>, svs: Seq<SV>) -> bool {
    forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) ==> exists|ch1: Ch, o: Result<Seq<EV>, Er>| #[trigger] opers_at(w, bd, ds, n, n1, f1, st, svs, b, v, p, ch1, o)
}

pub proof fn lemma_opers_none(w: Side, bd: Body, ds: Seq<Operand>, n0: Seq<Node>, f0: Seq<Fact>, st: SSt)
    ensures opers_goes(w, bd, ds, 0, n0, f0, st, n0, f0, seq![]),
{
    hide(mir_ok);
    reveal(opers_goes);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) implies exists|ch1: Ch, o: Result<Seq<EV>, Er>|
        #[trigger] opers_at(w, bd, ds, 0, n0, f0, st, seq![], b, v, p, ch1, o) by {
        lemma_ch_refl(p.ch);
        assert(opers_at(w, bd, ds, 0, n0, f0, st, seq![], b, v, p, p.ch, Ok(seq![])));
    }
}

proof fn lemma_svs_push(v: Vw, ns: Seq<Node>, q: Rho, svs: Seq<SV>, xs: Seq<EV>, sv: SV, x: EV)
    requires svs_ok(v, ns, q, svs, xs), sv_ok(v, ns, q, sv, x),
    ensures svs_ok(v, ns, q, svs.push(sv), xs.push(x)),
{
    hide(sv_ok);
    assert forall|i: int| 0 <= i < svs.len() + 1 implies sv_ok(v, ns, q, #[trigger] svs.push(sv)[i], xs.push(x)[i]) by { if i < svs.len() { assert(sv_ok(v, ns, q, svs[i], xs[i])); } }
}

/// **One operand more.**
pub proof fn lemma_opers_more(w: Side, bd: Body, ds: Seq<Operand>, n: nat, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, a1: Arena, f1: Seq<Fact>, svs: Seq<SV>, a2: Arena, f2: Seq<Fact>, sv: SV)
    requires n < ds.len(), ext(a1, a2), svs_in(a1.ns@, svs), opers_goes(w, bd, ds, n, n0, f0, st, a1.ns@, f1, svs), oper_goes(w, bd, ds[n as int], a1.ns@, f1, st, a2.ns@, f2, sv),
    ensures opers_goes(w, bd, ds, n + 1, n0, f0, st, a2.ns@, f2, svs.push(sv)),
{
    hide(mir_ok);
    reveal(opers_goes);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) implies exists|ch1: Ch, o: Result<Seq<EV>, Er>|
        #[trigger] opers_at(w, bd, ds, n + 1, a2.ns@, f2, st, svs.push(sv), b, v, p, ch1, o) by {
        let (ch1, o) = choose|ch1: Ch, o: Result<Seq<EV>, Er>| #[trigger] opers_at(w, bd, ds, n, a1.ns@, f1, st, svs, b, v, p, ch1, o);
        lemma_oper_after(w, bd, ds, n, st, a1, f1, svs, a2, f2, sv, b, v, p, ch1, o);
    }
}

proof fn lemma_oper_after(w: Side, bd: Body, ds: Seq<Operand>, n: nat, st: SSt, a1: Arena, f1: Seq<Fact>, svs: Seq<SV>, a2: Arena, f2: Seq<Fact>, sv: SV, b: Bk, v: Vw, p: Pt, ch1: Ch, o: Result<Seq<EV>, Er>)
    requires
        knows(w, b),
        n < ds.len(), ext(a1, a2), svs_in(a1.ns@, svs), opers_at(w, bd, ds, n, a1.ns@, f1, st, svs, b, v, p, ch1, o), oper_goes(w, bd, ds[n as int], a1.ns@, f1, st, a2.ns@, f2, sv),
    ensures exists|c: Ch, r: Result<Seq<EV>, Er>| #[trigger] opers_at(w, bd, ds, n + 1, a2.ns@, f2, st, svs.push(sv), b, v, p, c, r),
{
    hide(mir_ok);
    hide(oper);
    hide(cks_ok);
    hide(svs_ok);
    let fr = p.c.stk.last();
    match o {
        Ok(xs) => {
            let p1 = Pt { ch: ch1, ..p };
            reveal(oper_goes);
            let (ch2, r) = choose|c: Ch, r: Result<EV, Er>| #[trigger] oper_at(w, bd, ds[n as int], a2.ns@, f2, st, sv, b, v, p1, c, r);
            lemma_ch_trans(p.ch, ch1, ch2);
            let o2 = match r { Ok(x) => Ok(xs.push(x)), Err(z) => Err(z) };
            assert forall|e: EEnv| #[trigger] under(w, e, ch2) implies opers(w.m, e, bd, p.c.mem, fr, ds, n + 1) == o2 by { lemma_under(w, e, ch1, ch2); }
            if let Ok(x) = r {
                lemma_svs_ext(a1, a2, svs);
                assert(svs_ok(v, a2.ns@, b.q, svs, xs));
                lemma_svs_push(v, a2.ns@, b.q, svs, xs, sv, x);
            }
            assert(opers_at(w, bd, ds, n + 1, a2.ns@, f2, st, svs.push(sv), b, v, p, ch2, o2));
        },
        Err(z) => {
            assert forall|e: EEnv| #[trigger] under(w, e, ch1) implies opers(w.m, e, bd, p.c.mem, fr, ds, n + 1) == o by {}
            assert(opers_at(w, bd, ds, n + 1, a2.ns@, f2, st, svs.push(sv), b, v, p, ch1, o));
        },
    }
}

/// What the place `d` comes to from `p`.
pub open spec fn place_at(w: Side, bd: Body, d: Place, n1: Seq<Node>, f1: Seq<Fact>, st: SSt, pl: SPl, b: Bk, v: Vw, p: Pt, ch1: Ch, o: Result<Pl, Er>) -> bool {
    &&& ch_le(p.ch, ch1) && forall|e: EEnv| #[trigger] under(w, e, ch1) ==> place(w.m, e, bd, p.c.mem, p.c.stk.last(), d) == o
    &&& match o { Ok(x) => facts_ok(n1, b.q, f1) && mir_ok(n1, st, b, v, Pt { ch: ch1, ..p }) && pl_ok(v, n1, b.q, pl, x) && pl_fits(x) && counted(w.m, x), Err(r) => r is Ub }
}

/// **A place on terms** (E3 is to give it).
#[verifier::opaque]
pub open spec fn place_goes(w: Side, bd: Body, d: Place, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, n1: Seq<Node>, f1: Seq<Fact>, pl: SPl) -> bool {
    forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) ==> exists|ch1: Ch, o: Result<Pl, Er>| #[trigger] place_at(w, bd, d, n1, f1, st, pl, b, v, p, ch1, o)
}

/// What a call reads: its arguments and its destination.
pub open spec fn site(w: Side, bd: Body, ds: Seq<Operand>, d: Place, p: Pt, e: EEnv) -> Result<(Seq<EV>, Pl), Er> {
    match (opers(w.m, e, bd, p.c.mem, p.c.stk.last(), ds, ds.len()), place(w.m, e, bd, p.c.mem, p.c.stk.last(), d)) { (Err(r), _) => Err(r), (_, Err(r)) => Err(r), (Ok(xs), Ok(x)) => Ok((xs, x)) }
}

pub open spec fn site_at(w: Side, bd: Body, ds: Seq<Operand>, d: Place, n1: Seq<Node>, f1: Seq<Fact>, st: SSt, svs: Seq<SV>, pl: SPl, b: Bk, v: Vw, p: Pt, ch1: Ch, o: Result<(Seq<EV>, Pl), Er>) -> bool {
    &&& ch_le(p.ch, ch1) && forall|e: EEnv| #[trigger] under(w, e, ch1) ==> site(w, bd, ds, d, p, e) == o
    &&& match o { Ok((xs, x)) => facts_ok(n1, b.q, f1) && mir_ok(n1, st, b, v, Pt { ch: ch1, ..p }) && svs_ok(v, n1, b.q, svs, xs) && pl_ok(v, n1, b.q, pl, x), Err(r) => r is Ub }
}

/// **All that a call reads, on terms.**
#[verifier::opaque]
pub open spec fn site_goes(w: Side, bd: Body, ds: Seq<Operand>, d: Place, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, n1: Seq<Node>, f1: Seq<Fact>, svs: Seq<SV>, pl: SPl) -> bool {
    forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) ==> exists|ch1: Ch, o: Result<(Seq<EV>, Pl), Er>| #[trigger] site_at(w, bd, ds, d, n1, f1, st, svs, pl, b, v, p, ch1, o)
}

pub proof fn lemma_site(w: Side, bd: Body, ds: Seq<Operand>, d: Place, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, a1: Arena, f1: Seq<Fact>, svs: Seq<SV>, a2: Arena, f2: Seq<Fact>, pl: SPl)
    requires ext(a1, a2), svs_in(a1.ns@, svs), opers_goes(w, bd, ds, ds.len(), n0, f0, st, a1.ns@, f1, svs), place_goes(w, bd, d, a1.ns@, f1, st, a2.ns@, f2, pl),
    ensures site_goes(w, bd, ds, d, n0, f0, st, a2.ns@, f2, svs, pl),
{
    hide(mir_ok);
    reveal(site_goes);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) implies exists|ch1: Ch, o: Result<(Seq<EV>, Pl), Er>|
        #[trigger] site_at(w, bd, ds, d, a2.ns@, f2, st, svs, pl, b, v, p, ch1, o) by {
        reveal(opers_goes);
        let (ch1, o) = choose|ch1: Ch, o: Result<Seq<EV>, Er>| #[trigger] opers_at(w, bd, ds, ds.len(), a1.ns@, f1, st, svs, b, v, p, ch1, o);
        lemma_place_after(w, bd, ds, d, st, a1, f1, svs, a2, f2, pl, b, v, p, ch1, o);
    }
}

proof fn lemma_place_after(w: Side, bd: Body, ds: Seq<Operand>, d: Place, st: SSt, a1: Arena, f1: Seq<Fact>, svs: Seq<SV>, a2: Arena, f2: Seq<Fact>, pl: SPl, b: Bk, v: Vw, p: Pt, ch1: Ch, o: Result<Seq<EV>, Er>)
    requires knows(w, b), ext(a1, a2), svs_in(a1.ns@, svs), opers_at(w, bd, ds, ds.len(), a1.ns@, f1, st, svs, b, v, p, ch1, o), place_goes(w, bd, d, a1.ns@, f1, st, a2.ns@, f2, pl),
    ensures exists|c: Ch, r: Result<(Seq<EV>, Pl), Er>| #[trigger] site_at(w, bd, ds, d, a2.ns@, f2, st, svs, pl, b, v, p, c, r),
{
    hide(mir_ok);
    hide(opers);
    hide(place);
    hide(svs_ok);
    match o {
        Ok(xs) => {
            let p1 = Pt { ch: ch1, ..p };
            reveal(place_goes);
            let (ch2, r) = choose|c: Ch, r: Result<Pl, Er>| #[trigger] place_at(w, bd, d, a2.ns@, f2, st, pl, b, v, p1, c, r);
            lemma_ch_trans(p.ch, ch1, ch2);
            let o2 = match r { Ok(x) => Ok((xs, x)), Err(z) => Err(z) };
            assert forall|e: EEnv| #[trigger] under(w, e, ch2) implies site(w, bd, ds, d, p, e) == o2 by { lemma_under(w, e, ch1, ch2); }
            lemma_svs_ext(a1, a2, svs);
            assert(site_at(w, bd, ds, d, a2.ns@, f2, st, svs, pl, b, v, p, ch2, o2));
        },
        Err(z) => {
            let o2 = Err::<(Seq<EV>, Pl), Er>(z);
            assert forall|e: EEnv| #[trigger] under(w, e, ch1) implies site(w, bd, ds, d, p, e) == o2 by {}
            assert(site_at(w, bd, ds, d, a2.ns@, f2, st, svs, pl, b, v, p, ch1, o2));
        },
    }
}

// ---- the call that reads it ----

pub open spec fn is_call(k: TerminatorKind, f: Operand, ds: Seq<Operand>, d: Place, to: Option<usize>) -> bool {
    k matches TerminatorKind::Call { func, args, destination, target, .. } && func == f && args@ == ds && destination == d && target == to
}

pub open spec fn block_of(to: Option<usize>) -> Option<nat> { match to { Some(k) => Some(k as nat), None => None } }

/// The constant `f` names a function of the type `t`.
pub open spec fn names(m: MirCrate, f: Operand, t: Ty) -> bool { forall|e: EEnv, b: Body, mem: Mem, fr: EFr| #[trigger] oper(m, e, b, mem, fr, f) == Ok::<EV, Er>(EV { ty: t, bs: seq![] }) }

/// The call of `t` on the values `xs` is one of `insts[j]`.
pub open spec fn goes_to(m: MirCrate, t: Ty, j: nat, g: Option<GenericArgs>) -> bool {
    forall|e: EEnv, mem: Mem, f: EV, vs: Seq<EV>| f.ty == t ==> #[trigger] target_of(m, e, mem, f, vs) == match given(m, j, vs) { Ok(tv) => Ok::<Tgt, Er>(Tgt { j, vs: tv, g }), Err(r) => Err(r) }
}

/// The term of a call, once its parts have a value.
pub proof fn lemma_call_is(w: Side, bd: Body, k: TerminatorKind, f: Operand, ds: Seq<Operand>, d: Place, to: Option<usize>, t: Ty, j: nat, g: Option<GenericArgs>, p: Pt, e: EEnv)
    requires is_call(k, f, ds, d, to), names(w.m, f, t), goes_to(w.m, t, j, g),
    ensures
        term(w.m, e, p.c, bd, p.c.mem, p.c.stk.last(), k) == match site(w, bd, ds, d, p, e) {
            Err(r) => stop(p.c, r),
            Ok((xs, x)) => match given(w.m, j, xs) { Ok(tv) => call(w.m, e, p.c, p.c.mem, p.c.stk.last(), Tgt { j, vs: tv, g }, Some(x), block_of(to)), Err(r) => stop(p.c, r) },
        },
{
    hide(term);
    hide(oper);
    hide(opers);
    hide(place);
    hide(target_of);
    hide(call);
    hide(given);
    lemma_call_term(w.m, e, p.c, bd, p.c.mem, p.c.stk.last(), k);
}

/// The arguments are normal at their types.
pub proof fn lemma_site_normal(w: Side, bd: Body, ds: Seq<Operand>, d: Place, p: Pt, e: EEnv)
    requires forall|i: int| 0 <= i < ds.len() ==> tidy(w.m, #[trigger] ds[i]),
    ensures site(w, bd, ds, d, p, e) matches Ok((xs, _)) ==> normals(w.m, xs),
{
    hide(oper);
    hide(place);
    hide(ctmir::sem_eff_idem::normal);
    lemma_opers(w.m, e, bd, p.c.mem, p.c.stk.last(), ds, ds.len());
    if let Ok((xs, _)) = site(w, bd, ds, d, p, e) {
        assert forall|i: int| 0 <= i < xs.len() implies ctmir::sem_eff_idem::normal(w.m, (#[trigger] xs[i]).ty, xs[i].bs) by { assert(tidy(w.m, ds[i])); assert(oper(w.m, e, bd, p.c.mem, p.c.stk.last(), ds[i]) == Ok::<EV, Er>(xs[i])); }
    }
}

/// The spot environment of `ch` is one to come.
pub proof fn lemma_spot_under(w: Side, ch: Ch)
    ensures under(w, spot(w.fx, ch, nums_of(ch)), ch),
{
    lemma_ch_refl(ch);
    assert(agrees(nums_of(ch), ch));
}

/// What a call reads is undefined, and so is the call.
pub proof fn lemma_call_err(w: Side, bd: Body, k: TerminatorKind, f: Operand, ds: Seq<Operand>, d: Place, to: Option<usize>, t: Ty, j: nat, g: Option<GenericArgs>, p: Pt, ch1: Ch, r: Er)
    requires is_call(k, f, ds, d, to), names(w.m, f, t), goes_to(w.m, t, j, g), forall|e: EEnv| #[trigger] under(w, e, ch1) ==> site(w, bd, ds, d, p, e) == Err::<(Seq<EV>, Pl), Er>(r),
    ensures forall|e: EEnv| #[trigger] under(w, e, ch1) ==> term(w.m, e, p.c, bd, p.c.mem, p.c.stk.last(), k) == stop(p.c, r),
{
    hide(term);
    hide(call);
    hide(site);
    hide(under);
    hide(given);
    hide(is_call);
    hide(names);
    hide(goes_to);
    assert forall|e: EEnv| #[trigger] under(w, e, ch1) implies term(w.m, e, p.c, bd, p.c.mem, p.c.stk.last(), k) == stop(p.c, r) by { lemma_call_is(w, bd, k, f, ds, d, to, t, j, g, p, e); }
}

} // verus!
