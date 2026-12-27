//! **`Assign` on terms, and the rvalues that take a place** (docs/x86/bytes.md §2, stage E3).
//!
//! `set_st` writes chunks to a place of either kind and claims `writes`: every pair that the state before describes goes to one that the state after describes, or the write is
//! undefined. It is what a statement needs (`thm_st_assign`), and what the result of a return needs (`thm_sets`, for `ef_back::mir_sets`).
#[cfg(verus_keep_ghost)]
use crate::ef_back::{mir_sets, p_mem, sets_at};
use crate::ef_callee::*;
#[cfg(verus_keep_ghost)]
use crate::ef_go::*;
#[cfg(verus_keep_ghost)]
use crate::ef_put::{set_to, thm_put};
use crate::ef_put::put;
use crate::ef_rv::bytes_of;
#[cfg(verus_keep_ghost)]
use crate::ef_rv::done;
#[cfg(verus_keep_ghost)]
use crate::ef_rval::{rval_at, rval_goes};
use crate::ef_rvp::*;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
#[cfg(verus_keep_ghost)]
use crate::ef_site::{place_at, place_goes};
use crate::ef_state::*;
use crate::ef_store::write_seen;
use crate::ef_tag::rdiscr_rv;
#[cfg(verus_keep_ghost)]
use crate::ef_term::mid;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::ef_way::*;
use crate::tv_term::*;
use ctcore::syntax::IntTy as CTy;
use ctmir::mir::{BorrowKind, Rvalue, Ty};
#[cfg(verus_keep_ghost)]
use ctmir::json::Json;
#[cfg(verus_keep_ghost)]
use ctmir::mir::{Body, MirCrate, Operand, Place, StatementKind};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::{assign, stmt};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::{pbytes, pointee, prim, szal};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::{x_prim, x_row, x_szal, Cx as Dump};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::ef_may::granted;

verus! {

// ---- the write ----

/// The write of `bs` to `pl` from `p` leads to `st1`, or is undefined.
pub open spec fn write_at(m: MirCrate, e: EEnv, n2: Seq<Node>, st1: SSt, b: Bk, v: Vw, p: Pt, pl: Pl, bs: Seq<AB>) -> bool {
    match set(m, e, v.mem, pl, bs) { Ok(m2) => mir_ok(n2, st1, b, Vw { mem: m2, ..v }, p_mem(p, m2)), Err(r) => r is Ub }
}

/// **`st1` is `st` after the chunks `cs` are written to `d`.**
#[verifier::opaque]
pub open spec fn writes(m: MirCrate, n0: Seq<Node>, st: SSt, d: SPl, cs: Seq<Ck>, n2: Seq<Node>, st1: SSt) -> bool {
    forall|b: Bk, v: Vw, p: Pt, pl: Pl, bs: Seq<AB>, e: EEnv| #![trigger mir_ok(n0, st, b, v, p), pl_ok(v, n0, b.q, d, pl), cks_ok(v, n0, b.q, cs, bs), set(m, e, v.mem, pl, bs)]
        mir_ok(n0, st, b, v, p) && pl_ok(v, n0, b.q, d, pl) && cks_ok(v, n0, b.q, cs, bs) && !e.strict ==> write_at(m, e, n2, st1, b, v, p, pl, bs)
}

/// The last activation is there, and to put it back changes nothing.
pub proof fn lemma_amid(ns: Seq<Node>, st: SSt, b: Bk, v: Vw, p: Pt, m2: Mem)
    requires mir_ok(ns, st, b, v, p),
    ensures amid(p, p.ch, m2, p.c.stk.last()) == p_mem(p, m2), p.c.mem == v.mem,
{
    assert(p.c.stk.update(p.c.stk.len() - 1, p.c.stk.last()) =~= p.c.stk);
}

/// What `set` does where it is defined, and that it is undefined otherwise.
pub proof fn lemma_set_to(m: MirCrate, e: EEnv, mem: Mem, pl: Pl, bs: Seq<AB>)
    requires szal(m, pl.ty) matches Some((n, _)) && bs.len() == n, pl.meta is None, !e.strict,
    ensures match set(m, e, mem, pl, bs) { Ok(m2) => m2 == set_to(mem, pl, bs), Err(r) => r is Ub },
{
    hide(szal);
}

/// **`sem_eff_ev::set` of the chunks `cs` at the place `d`.** Refused: what `ef_put::put` and `ef_store::write_seen` refuse, and a value of another size than the place.
pub fn set_st(a: &mut Arena, c: &Dump, st: SSt, d: &SPl, cs: &Vec<Ck>) -> (r: Option<SSt>)
    requires old(a).wf(), cx_ok(*c), st_in(old(a).ns@, st), pl_in(old(a).ns@, *d), cks_in(old(a).ns@, cs@),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(st1) ==> st_in(final(a).ns@, st1) && writes(*c.m, old(a).ns@, st, *d, cs@, final(a).ns@, st1),
{
    hide(mir_ok);
    hide(cks_ok);
    hide(pk_ok);
    hide(set);
    hide(szal);
    let ghost a0 = *a;
    let ghost s0 = st;
    let (n, _) = x_szal(c, d.ty)?;
    let k = bytes_of(cs)?;
    if k != n || d.meta.is_some() { return None; }
    match d.p {
        PK::Word(x) if n > 0 => {
            let ds = crate::ef_whole::whole(a, cs);
            let ghost a1 = *a;
            proof { crate::ef_seg::lemma_st_ext(a0, a1, arbitrary(), arbitrary(), st, arbitrary()); lemma_ext(a0, a1); }
            let r = write_seen(a, c, st, x, &ds, d.ty)?;
            proof {
                reveal(writes);
                lemma_ext_trans(a0, a1, *a);
                assert forall|b: Bk, v: Vw, p: Pt, pl: Pl, bs: Seq<AB>, e: EEnv| #![trigger mir_ok(a0.ns@, s0, b, v, p), pl_ok(v, a0.ns@, b.q, *d, pl), cks_ok(v, a0.ns@, b.q, cs@, bs), set(*c.m, e, v.mem, pl, bs)]
                    mir_ok(a0.ns@, s0, b, v, p) && pl_ok(v, a0.ns@, b.q, *d, pl) && cks_ok(v, a0.ns@, b.q, cs@, bs) && !e.strict implies write_at(*c.m, e, a.ns@, r, b, v, p, pl, bs) by {
                    lemma_set_to(*c.m, e, v.mem, pl, bs);
                    crate::ef_seg::lemma_mir_ext(a0, a1, s0, b, v, p);
                    crate::ef_seg::lemma_pk_ext(a0, a1, v, b.q, d.p, pl.p);
                    assert(cks_ok(v, a1.ns@, b.q, ds@, bs));
                    if let Ok(m2) = set(*c.m, e, v.mem, pl, bs) { lemma_amid(a0.ns@, s0, b, v, p, m2); }
                }
            }
            Some(r)
        },
        _ => {
            let r = put(a, st, d, cs, n)?;
            proof {
                reveal(writes);
                assert forall|b: Bk, v: Vw, p: Pt, pl: Pl, bs: Seq<AB>, e: EEnv| #![trigger mir_ok(a0.ns@, s0, b, v, p), pl_ok(v, a0.ns@, b.q, *d, pl), cks_ok(v, a0.ns@, b.q, cs@, bs), set(*c.m, e, v.mem, pl, bs)]
                    mir_ok(a0.ns@, s0, b, v, p) && pl_ok(v, a0.ns@, b.q, *d, pl) && cks_ok(v, a0.ns@, b.q, cs@, bs) && !e.strict implies write_at(*c.m, e, a.ns@, r, b, v, p, pl, bs) by {
                    lemma_set_to(*c.m, e, v.mem, pl, bs);
                    lemma_amid(a0.ns@, s0, b, v, p, v.mem);
                    thm_put(a0, s0, *d, cs@, n, *a, r, b, v, p, pl, bs);
                }
            }
            Some(r)
        },
    }
}

/// The claim of `ef_back`, whose terms are all in one arena.
pub proof fn thm_sets(w: Side, a0: Arena, a2: Arena, facts: Seq<Fact>, st: SSt, d: SPl, cs: Seq<Ck>, st1: SSt)
    requires ext(a0, a2), st_in(a0.ns@, st), pl_in(a0.ns@, d), cks_in(a0.ns@, cs), writes(w.m, a0.ns@, st, d, cs, a2.ns@, st1),
    ensures mir_sets(w, a2.ns@, facts, st, d, cs, st1),
{
    hide(mir_ok);
    hide(cks_ok);
    hide(pk_ok);
    hide(set);
    reveal(mir_sets);
    reveal(writes);
    let (n0, n2) = (a0.ns@, a2.ns@);
    assert forall|b: Bk, v: Vw, p: Pt, pl: Pl, bs: Seq<AB>| #[trigger] mir_ok(n2, st, b, v, p) && facts_ok(n2, b.q, facts) && #[trigger] pl_ok(v, n2, b.q, d, pl) && #[trigger] cks_ok(v, n2, b.q, cs, bs)
        implies sets_at(w, n2, st1, b, p, pl, bs) by {
        lemma_mir_back(a0, a2, st, b, v, p);
        lemma_pl_same(a0, a2, v, b.q, d, pl);
        lemma_cks_ext(a0, a2, v, b.q, cs, bs);
        lemma_amid(n2, st, b, v, p, v.mem);
        let e = spot(w.fx, p.ch, nums_of(p.ch));
        assert(write_at(w.m, e, n2, st1, b, v, p, pl, bs));
    }
}

pub proof fn lemma_mir_back(a: Arena, c: Arena, st: SSt, b: Bk, v: Vw, p: Pt)
    requires ext(a, c), st_in(a.ns@, st),
    ensures mir_ok(c.ns@, st, b, v, p) == mir_ok(a.ns@, st, b, v, p),
{
    lemma_st_ext(a, c, cx_of(b, v), b.q, st, p.c);
    crate::ef_told::lemma_own_ext(a, c, v, p.ch.nu, b.q, st.obs@);
}

pub proof fn lemma_pl_same(a: Arena, c: Arena, v: Vw, q: Rho, d: SPl, pl: Pl)
    requires ext(a, c), pl_in(a.ns@, d),
    ensures pl_ok(v, c.ns@, q, d, pl) == pl_ok(v, a.ns@, q, d, pl), pl_in(c.ns@, d),
{
    lemma_ext(a, c);
}

// ---- rvalues of a place ----

/// The place that an rvalue takes, if it takes one and reads no operand.
pub open spec fn place_of(rv: Rvalue) -> Option<Place> {
    match rv { Rvalue::Ref(_, _, p) | Rvalue::Reborrow(_, _, p) | Rvalue::AddressOf(_, p) | Rvalue::Len(p) | Rvalue::Discriminant(p) => Some(p), _ => None }
}

/// `rval` of the place.
pub open spec fn rval_pl(m: MirCrate, e: EEnv, mem: Mem, rv: Rvalue, pl: Pl, dt: Ty) -> Result<Seq<AB>, Er> {
    match rv {
        Rvalue::Ref(_, bk, _) => match bk { BorrowKind::Shared => rref(m, e, mem, pl, true, dt), BorrowKind::Mut { .. } => rref(m, e, mem, pl, false, dt), _ => Err(Er::Unsup) },
        Rvalue::Reborrow(_, _, _) => rref(m, e, mem, pl, false, dt),
        Rvalue::AddressOf(_, _) => if pointee(m, dt) == Some(pl.ty) { Ok(addr_bs(pl)) } else { Err(Er::Unsup) },
        Rvalue::Len(_) => match pl_len(m, pl) { Ok(n) => int_res(m, dt, CTy::Usize, n as u128), Err(r) => Err(r) },
        Rvalue::Discriminant(_) => rdiscr(m, e, mem, pl, dt),
        _ => Err(Er::Unsup),
    }
}

proof fn lemma_rval_ref(m: MirCrate, e: EEnv, bd: Body, mem: Mem, fr: EFr, rv: Rvalue, dt: Ty)
    requires rv is Ref,
    ensures rval(m, e, bd, mem, fr, rv, dt) == match place(m, e, bd, mem, fr, place_of(rv)->Some_0) { Ok(pl) => rval_pl(m, e, mem, rv, pl, dt), Err(r) => Err(r) },
{
    hide(place);
    hide(rref);
    hide(rdiscr);
    hide(oper);
    hide(opers);
    hide(rbin);
    hide(rchecked);
    hide(runary);
    hide(rcast);
    hide(ragg);
    hide(get);
    hide(szal);
    hide(ctmir::sem_eff_ty::gd_ok);
    hide(pl_len);
    hide(pointee);
    hide(prim);
    hide(same);
    hide(ctmir::sem_eff_ty::elem);
    hide(ctmir::sem_eff_ty::arr_len);
    hide(ctmir::sem::const_usize);
    hide(enc_pv);
}

proof fn lemma_rval_reborrow(m: MirCrate, e: EEnv, bd: Body, mem: Mem, fr: EFr, rv: Rvalue, dt: Ty)
    requires rv is Reborrow,
    ensures rval(m, e, bd, mem, fr, rv, dt) == match place(m, e, bd, mem, fr, place_of(rv)->Some_0) { Ok(pl) => rval_pl(m, e, mem, rv, pl, dt), Err(r) => Err(r) },
{
    hide(place);
    hide(rref);
    hide(rdiscr);
    hide(oper);
    hide(opers);
    hide(rbin);
    hide(rchecked);
    hide(runary);
    hide(rcast);
    hide(ragg);
    hide(get);
    hide(szal);
    hide(ctmir::sem_eff_ty::gd_ok);
    hide(pl_len);
    hide(pointee);
    hide(prim);
    hide(same);
    hide(ctmir::sem_eff_ty::elem);
    hide(ctmir::sem_eff_ty::arr_len);
    hide(ctmir::sem::const_usize);
    hide(enc_pv);
}

proof fn lemma_rval_addressof(m: MirCrate, e: EEnv, bd: Body, mem: Mem, fr: EFr, rv: Rvalue, dt: Ty)
    requires rv is AddressOf,
    ensures rval(m, e, bd, mem, fr, rv, dt) == match place(m, e, bd, mem, fr, place_of(rv)->Some_0) { Ok(pl) => rval_pl(m, e, mem, rv, pl, dt), Err(r) => Err(r) },
{
    hide(place);
    hide(rref);
    hide(rdiscr);
    hide(oper);
    hide(opers);
    hide(rbin);
    hide(rchecked);
    hide(runary);
    hide(rcast);
    hide(ragg);
    hide(get);
    hide(szal);
    hide(ctmir::sem_eff_ty::gd_ok);
    hide(pl_len);
    hide(pointee);
    hide(prim);
    hide(same);
    hide(ctmir::sem_eff_ty::elem);
    hide(ctmir::sem_eff_ty::arr_len);
    hide(ctmir::sem::const_usize);
    hide(enc_pv);
}

proof fn lemma_rval_len(m: MirCrate, e: EEnv, bd: Body, mem: Mem, fr: EFr, rv: Rvalue, dt: Ty)
    requires rv is Len,
    ensures rval(m, e, bd, mem, fr, rv, dt) == match place(m, e, bd, mem, fr, place_of(rv)->Some_0) { Ok(pl) => rval_pl(m, e, mem, rv, pl, dt), Err(r) => Err(r) },
{
    hide(place);
    hide(rref);
    hide(rdiscr);
    hide(oper);
    hide(opers);
    hide(rbin);
    hide(rchecked);
    hide(runary);
    hide(rcast);
    hide(ragg);
    hide(get);
    hide(szal);
    hide(ctmir::sem_eff_ty::gd_ok);
    hide(pl_len);
    hide(pointee);
    hide(prim);
    hide(same);
    hide(ctmir::sem_eff_ty::elem);
    hide(ctmir::sem_eff_ty::arr_len);
    hide(ctmir::sem::const_usize);
    hide(enc_pv);
}

proof fn lemma_rval_discriminant(m: MirCrate, e: EEnv, bd: Body, mem: Mem, fr: EFr, rv: Rvalue, dt: Ty)
    requires rv is Discriminant,
    ensures rval(m, e, bd, mem, fr, rv, dt) == match place(m, e, bd, mem, fr, place_of(rv)->Some_0) { Ok(pl) => rval_pl(m, e, mem, rv, pl, dt), Err(r) => Err(r) },
{
    hide(place);
    hide(rref);
    hide(rdiscr);
    hide(oper);
    hide(opers);
    hide(rbin);
    hide(rchecked);
    hide(runary);
    hide(rcast);
    hide(ragg);
    hide(get);
    hide(szal);
    hide(ctmir::sem_eff_ty::gd_ok);
    hide(pl_len);
    hide(pointee);
    hide(prim);
    hide(same);
    hide(ctmir::sem_eff_ty::elem);
    hide(ctmir::sem_eff_ty::arr_len);
    hide(ctmir::sem::const_usize);
    hide(enc_pv);
}

proof fn lemma_rval_pl(m: MirCrate, e: EEnv, bd: Body, mem: Mem, fr: EFr, rv: Rvalue, dt: Ty)
    requires place_of(rv) is Some,
    ensures rval(m, e, bd, mem, fr, rv, dt) == match place(m, e, bd, mem, fr, place_of(rv)->Some_0) { Ok(pl) => rval_pl(m, e, mem, rv, pl, dt), Err(r) => Err(r) },
{
    hide(rval);
    hide(place);
    hide(rval_pl);
    if rv is Ref { lemma_rval_ref(m, e, bd, mem, fr, rv, dt); } else if rv is Reborrow { lemma_rval_reborrow(m, e, bd, mem, fr, rv, dt); } else if rv is AddressOf { lemma_rval_addressof(m, e, bd, mem, fr, rv, dt); } else if rv is Len { lemma_rval_len(m, e, bd, mem, fr, rv, dt); } else { lemma_rval_discriminant(m, e, bd, mem, fr, rv, dt); }
}

/// Of the environment only `strict` matters.
proof fn lemma_rval_pl_env(m: MirCrate, e: EEnv, e2: EEnv, mem: Mem, rv: Rvalue, pl: Pl, dt: Ty)
    requires !e.strict, !e2.strict,
    ensures rval_pl(m, e, mem, rv, pl, dt) == rval_pl(m, e2, mem, rv, pl, dt),
{
    hide(dsz);
    hide(clean);
    hide(ctmir::sem_eff_ty::active);
    reveal(clean_at);
}

/// **An rvalue of the place `d`**: what `rval_pl` gives, for a place of type `dt`.
pub fn place_rv(a: &mut Arena, c: &Dump, fs: &Vec<Fact>, st: &SSt, rv: &Rvalue, d: &SPl, dt: Ty) -> (r: Option<(Vec<Ck>, Vec<Fact>)>)
    requires old(a).wf(), cx_ok(*c), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st), pl_in(old(a).ns@, *d),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some((z, g)) ==> place_of(*rv) is Some && cks_in(final(a).ns@, z@) && facts_in(final(a).ns@, g@)
        && of_place(*c.m, old(a).ns@, fs@, *st, *rv, *d, dt, final(a).ns@, z@, g@),
{
    hide(mir_ok);
    hide(cks_ok);
    hide(cks_in);
    hide(pl_in);
    hide(pl_ok);
    hide(rref);
    hide(rdiscr);
    let ghost a0 = *a;
    if let Rvalue::Discriminant(_) = rv {
        let r = rdiscr_rv(a, c, fs, st, d, dt);
        proof {
            if r is Some {
                let (z, g) = r->Some_0;
                lemma_place_discr(*c.m, a0.ns@, a.ns@, fs@, *st, *rv, *d, dt, z@, g@);
            }
        }
        return r;
    }
    let r = match rv {
        Rvalue::Ref(_, bk, _) => match bk { BorrowKind::Shared => ref_rv(c, d, true, dt), BorrowKind::Mut { .. } => ref_rv(c, d, false, dt), _ => None },
        Rvalue::Reborrow(_, _, _) => ref_rv(c, d, false, dt),
        Rvalue::AddressOf(_, _) => addr_rv(c, d, dt),
        Rvalue::Len(_) => if matches!(x_prim(c, dt), Some(CTy::Usize)) { len_rv(a, c, d) } else { None },
        _ => None,
    };
    proof {
        reveal(of_place);
        if r is Some {
            let z = r->Some_0;
            assert forall|b: Bk, v: Vw, p: Pt, pl: Pl, e: EEnv| #![trigger mir_ok(a0.ns@, *st, b, v, p), pl_ok(v, a0.ns@, b.q, *d, pl), rval_pl(*c.m, e, v.mem, *rv, pl, dt)]
                mir_ok(a0.ns@, *st, b, v, p) && facts_ok(a0.ns@, b.q, fs@) && pl_ok(v, a0.ns@, b.q, *d, pl) && pl_fits(pl) && !e.strict implies done(rval_pl(*c.m, e, v.mem, *rv, pl, dt), v, a.ns@, b.q, z@)
                    && (rval_pl(*c.m, e, v.mem, *rv, pl, dt) is Ok ==> facts_ok(a.ns@, b.q, fs@)) by {
                crate::tv_cut::lemma_facts_ext(a0, *a, fs@);
                assert(pl.ty == d.ty) by { reveal(pl_ok); }
            }
            crate::tv_cut::lemma_facts_ext(a0, *a, fs@);
        }
    }
    let z = r?;
    Some((z, crate::tv_seg::facts_clone(fs)))
}

proof fn lemma_place_discr(m: MirCrate, n0: Seq<Node>, n2: Seq<Node>, fs: Seq<Fact>, st: SSt, rv: Rvalue, d: SPl, dt: Ty, z: Seq<Ck>, g: Seq<Fact>)
    requires
        rv is Discriminant,
        forall|b: Bk, v: Vw, p: Pt, pl: Pl, e: EEnv| #![trigger mir_ok(n0, st, b, v, p), pl_ok(v, n0, b.q, d, pl), rdiscr(m, e, v.mem, pl, dt)]
            mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, fs) && pl_ok(v, n0, b.q, d, pl) && !e.strict ==> done(rdiscr(m, e, v.mem, pl, dt), v, n2, b.q, z) && (rdiscr(m, e, v.mem, pl, dt) is Ok ==> facts_ok(n2, b.q, g)),
    ensures of_place(m, n0, fs, st, rv, d, dt, n2, z, g),
{
    hide(mir_ok);
    hide(pl_ok);
    hide(rdiscr);
    hide(cks_ok);
    reveal(of_place);
    assert forall|b: Bk, v: Vw, p: Pt, pl: Pl, e: EEnv| #![trigger mir_ok(n0, st, b, v, p), pl_ok(v, n0, b.q, d, pl), rval_pl(m, e, v.mem, rv, pl, dt)]
        mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, fs) && pl_ok(v, n0, b.q, d, pl) && pl_fits(pl) && !e.strict implies done(rval_pl(m, e, v.mem, rv, pl, dt), v, n2, b.q, z)
            && (rval_pl(m, e, v.mem, rv, pl, dt) is Ok ==> facts_ok(n2, b.q, g)) by {
        assert(rval_pl(m, e, v.mem, rv, pl, dt) == rdiscr(m, e, v.mem, pl, dt));
    }
}

/// The chunks `z` are the rvalue of every place that `d` is, and the facts `g` hold if it is defined.
#[verifier::opaque]
pub open spec fn of_place(m: MirCrate, n0: Seq<Node>, fs: Seq<Fact>, st: SSt, rv: Rvalue, d: SPl, dt: Ty, n2: Seq<Node>, z: Seq<Ck>, g: Seq<Fact>) -> bool {
    forall|b: Bk, v: Vw, p: Pt, pl: Pl, e: EEnv| #![trigger mir_ok(n0, st, b, v, p), pl_ok(v, n0, b.q, d, pl), rval_pl(m, e, v.mem, rv, pl, dt)]
        mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, fs) && pl_ok(v, n0, b.q, d, pl) && pl_fits(pl) && !e.strict
            ==> done(rval_pl(m, e, v.mem, rv, pl, dt), v, n2, b.q, z) && (rval_pl(m, e, v.mem, rv, pl, dt) is Ok ==> facts_ok(n2, b.q, g))
}

/// The rvalue `rv` of the place `d` is defined only if the place's `n` bytes are a living object's: a discriminant is read from the whole value, and a reference is one to
/// memory that is there.
pub open spec fn needs(m: MirCrate, rv: Rvalue, d: SPl, n: nat) -> bool {
    &&& szal(m, d.ty) matches Some((k, _)) && k == n
    &&& match rv { Rvalue::Discriminant(_) => ctmir::sem::adt_row(m, d.ty) matches Some(row) && row.kind is Enum, Rvalue::Ref(..) | Rvalue::Reborrow(..) => d.meta is None, _ => false }
}

proof fn lemma_needs(m: MirCrate, e: EEnv, mem: Mem, rv: Rvalue, d: SPl, pl: Pl, dt: Ty, n: nat)
    requires rval_pl(m, e, mem, rv, pl, dt) is Ok, needs(m, rv, d, n), pl.ty == d.ty, d.meta is None ==> pl.meta is None,
    ensures crate::ef_may::has(mem, pl.p, n, false),
{
}

/// The bytes that `needs` names.
pub fn needs_x(c: &Dump, rv: &Rvalue, d: &SPl) -> (r: Option<usize>)
    requires cx_ok(*c),
    ensures r matches Some(n) ==> needs(*c.m, *rv, *d, n as nat),
{
    let (n, _) = x_szal(c, d.ty)?;
    match rv {
        Rvalue::Discriminant(_) => if matches!(x_row(c, d.ty)?.kind, ctmir::mir::AdtKind::Enum) { Some(n) } else { None },
        Rvalue::Ref(..) | Rvalue::Reborrow(..) => if d.meta.is_none() { Some(n) } else { None },
        _ => None,
    }
}

/// **An rvalue of a place, on terms.**
pub proof fn thm_rval_place(w: Side, bd: Body, rv: Rvalue, dt: Ty, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, a1: Arena, f1: Seq<Fact>, d: SPl, a2: Arena, cs: Seq<Ck>, fm: Seq<Fact>, a3: Arena, f2: Seq<Fact>)
    requires place_of(rv) matches Some(q) && place_goes(w, bd, q, n0, f0, st, a1.ns@, f1, d), ext(a1, a2), st_in(a1.ns@, st), facts_in(a1.ns@, f1), of_place(w.m, a1.ns@, f1, st, rv, d, dt, a2.ns@, cs, fm), facts_in(a2.ns@, fm),
        ext(a2, a3), pl_in(a1.ns@, d), cks_in(a2.ns@, cs), f2 == fm || exists|n: nat| needs(w.m, rv, d, n) && #[trigger] granted(a3.ns@, st, d, n, false, fm, f2),
    ensures rval_goes(w, bd, rv, dt, n0, f0, st, a3.ns@, f2, cs),
{
    hide(mir_ok);
    hide(rval);
    hide(rval_pl);
    hide(cks_ok);
    hide(pl_ok);
    hide(place);
    reveal(place_goes);
    reveal(rval_goes);
    let (n1, n2, n3, q) = (a1.ns@, a2.ns@, a3.ns@, place_of(rv)->Some_0);
    lemma_ext_trans(a1, a2, a3);
    crate::tv_cut::lemma_facts_ext(a1, a3, f1);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) implies exists|ch1: Ch, o: Result<Seq<AB>, Er>| #[trigger] rval_at(w, bd, rv, dt, n3, f2, st, cs, b, v, p, ch1, o) by {
        let (ch1, u) = choose|ch1: Ch, u: Result<Pl, Er>| #[trigger] place_at(w, bd, q, n1, f1, st, d, b, v, p, ch1, u);
        let (mem, fr, e1) = (p.c.mem, p.c.stk.last(), spot(w.fx, ch1, nums_of(ch1)));
        let o = match u { Ok(pl) => rval_pl(w.m, e1, mem, rv, pl, dt), Err(r) => Err(r) };
        assert forall|e: EEnv| #[trigger] under(w, e, ch1) implies rval(w.m, e, bd, mem, fr, rv, dt) == o by {
            lemma_rval_pl(w.m, e, bd, mem, fr, rv, dt);
            if let Ok(pl) = u { lemma_rval_pl_env(w.m, e, e1, mem, rv, pl, dt); }
        }
        if let Ok(pl) = u {
            let p1 = Pt { ch: ch1, ..p };
            lemma_amid(n1, st, b, v, p1, mem);
            assert(done(rval_pl(w.m, e1, v.mem, rv, pl, dt), v, n2, b.q, cs) && (rval_pl(w.m, e1, v.mem, rv, pl, dt) is Ok ==> facts_ok(n2, b.q, fm))) by { reveal(of_place); }
            lemma_mir_ext(a1, a3, st, b, v, p1);
            if let Ok(bs) = o {
                lemma_cks_ext(a2, a3, v, b.q, cs, bs);
                lemma_pl_same(a1, a3, v, b.q, d, pl);
                crate::tv_cut::lemma_facts_ext(a2, a3, fm);
                if f2 != fm {
                    let n = choose|n: nat| needs(w.m, rv, d, n) && #[trigger] granted(a3.ns@, st, d, n, false, fm, f2);
                    assert(pl.ty == d.ty && (d.meta is None ==> pl.meta is None)) by { reveal(pl_ok); }
                    lemma_needs(w.m, e1, v.mem, rv, d, pl, dt, n);
                    assert(facts_ok(n3, b.q, f2)) by { reveal(granted); assert(mir_ok(n3, st, b, v, p1) && pl_ok(v, n3, b.q, d, pl)); }
                }
            }
        }
        assert(rval_at(w, bd, rv, dt, n3, f2, st, cs, b, v, p, ch1, o));
    }
}

/// What a read of the place gives.
pub open spec fn read_pl(m: MirCrate, e: EEnv, bd: Body, mem: Mem, fr: EFr, q: Place) -> Result<EV, Er> { match place(m, e, bd, mem, fr, q) { Ok(pl) => get(m, e, mem, pl), Err(r) => Err(r) } }

proof fn lemma_rval_deref(m: MirCrate, e: EEnv, bd: Body, mem: Mem, fr: EFr, q: Place, dt: Ty)
    ensures rval(m, e, bd, mem, fr, Rvalue::CopyForDeref(q), dt) == same(read_pl(m, e, bd, mem, fr, q), dt),
{
    hide(place);
    hide(rref);
    hide(rdiscr);
    hide(oper);
    hide(opers);
    hide(rbin);
    hide(rchecked);
    hide(runary);
    hide(rcast);
    hide(ragg);
    hide(get);
    hide(szal);
    hide(pl_len);
    hide(pointee);
    hide(prim);
    hide(ctmir::sem_eff_ty::gd_ok);
    hide(ctmir::sem_eff_ty::elem);
    hide(ctmir::sem_eff_ty::arr_len);
    hide(ctmir::sem::const_usize);
    hide(same);
    if place(m, e, bd, mem, fr, q) is Err { reveal(same); }
}

proof fn lemma_oper_copy(m: MirCrate, e: EEnv, bd: Body, mem: Mem, fr: EFr, q: Place)
    ensures oper(m, e, bd, mem, fr, Operand::Copy(q)) == read_pl(m, e, bd, mem, fr, q),
{
    hide(place);
    hide(get);
    hide(const_ev);
}

/// `CopyForDeref` is a read of the place.
pub proof fn thm_rval_deref(w: Side, bd: Body, q: Place, j: Json, dt: Ty, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, n1: Seq<Node>, f1: Seq<Fact>, cs: Seq<Ck>)
    requires rval_goes(w, bd, Rvalue::Use(Operand::Copy(q), j), dt, n0, f0, st, n1, f1, cs),
    ensures rval_goes(w, bd, Rvalue::CopyForDeref(q), dt, n0, f0, st, n1, f1, cs),
{
    hide(mir_ok);
    hide(rval);
    hide(cks_ok);
    reveal(rval_goes);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) implies exists|ch1: Ch, o: Result<Seq<AB>, Er>|
        #[trigger] rval_at(w, bd, Rvalue::CopyForDeref(q), dt, n1, f1, st, cs, b, v, p, ch1, o) by {
        let (ch1, o) = choose|ch1: Ch, o: Result<Seq<AB>, Er>| #[trigger] rval_at(w, bd, Rvalue::Use(Operand::Copy(q), j), dt, n1, f1, st, cs, b, v, p, ch1, o);
        assert forall|e: EEnv| #[trigger] under(w, e, ch1) implies rval(w.m, e, bd, p.c.mem, p.c.stk.last(), Rvalue::CopyForDeref(q), dt) == o by {
            let (mem, fr) = (p.c.mem, p.c.stk.last());
            lemma_rval_deref(w.m, e, bd, mem, fr, q, dt);
            lemma_oper_copy(w.m, e, bd, mem, fr, q);
            crate::ef_rval::lemma_rval_one(w.m, e, bd, mem, fr, Operand::Copy(q), j, ctmir::mir::UnOp::Not, ctmir::mir::CastKind::IntToInt, dt);
        }
        assert(rval_at(w, bd, Rvalue::CopyForDeref(q), dt, n1, f1, st, cs, b, v, p, ch1, o));
    }
}

// ---- the statement ----

/// **`Assign`**: the place, the rvalue at the place's type, the write.
pub proof fn thm_st_assign(w: Side, bd: Body, q: Place, rv: Rvalue, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, a1: Arena, f1: Seq<Fact>, d: SPl, a2: Arena, f2: Seq<Fact>, cs: Seq<Ck>, a3: Arena, st1: SSt, a4: Arena, f3: Seq<Fact>)
    requires
        place_goes(w, bd, q, n0, f0, st, a1.ns@, f1, d), rval_goes(w, bd, rv, d.ty, a1.ns@, f1, st, a2.ns@, f2, cs), writes(w.m, a2.ns@, st, d, cs, a3.ns@, st1),
        ext(a1, a2), ext(a2, a3), pl_in(a1.ns@, d), facts_in(a2.ns@, f2),
        ext(a3, a4), st_in(a2.ns@, st), st_in(a3.ns@, st1), szal(w.m, d.ty) matches Some((n, _)) && granted(a4.ns@, st, d, n as nat, true, f2, f3),
    ensures stmt_goes(w, bd, StatementKind::Assign(q, rv), n0, f0, st, a4.ns@, f3, st1),
{
    hide(mir_ok);
    reveal(stmt_goes);
    reveal(place_goes);
    let k = StatementKind::Assign(q, rv);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) implies exists|ch1: Ch, v1: Vw, o: Result<(Mem, EFr), Er>|
        #[trigger] comes(w, did(w, bd, p, k), a4.ns@, f3, st1, b, p, ch1, v1, o) by {
        let (ch1, u) = choose|ch1: Ch, u: Result<Pl, Er>| #[trigger] place_at(w, bd, q, a1.ns@, f1, st, d, b, v, p, ch1, u);
        lemma_assign_at(w, bd, q, rv, st, a1, f1, d, a2, f2, cs, a3, st1, a4, f3, b, v, p, ch1, u);
    }
}

proof fn lemma_assign_at(w: Side, bd: Body, q: Place, rv: Rvalue, st: SSt, a1: Arena, f1: Seq<Fact>, d: SPl, a2: Arena, f2: Seq<Fact>, cs: Seq<Ck>, a3: Arena, st1: SSt, a4: Arena, f3: Seq<Fact>, b: Bk, v: Vw, p: Pt, ch1: Ch, u: Result<Pl, Er>)
    requires
        knows(w, b),
        place_at(w, bd, q, a1.ns@, f1, st, d, b, v, p, ch1, u), rval_goes(w, bd, rv, d.ty, a1.ns@, f1, st, a2.ns@, f2, cs), writes(w.m, a2.ns@, st, d, cs, a3.ns@, st1),
        ext(a1, a2), ext(a2, a3), pl_in(a1.ns@, d), facts_in(a2.ns@, f2),
        ext(a3, a4), st_in(a2.ns@, st), st_in(a3.ns@, st1), szal(w.m, d.ty) matches Some((n, _)) && granted(a4.ns@, st, d, n as nat, true, f2, f3),
    ensures exists|c: Ch, v1: Vw, o: Result<(Mem, EFr), Er>| #[trigger] comes(w, did(w, bd, p, StatementKind::Assign(q, rv)), a4.ns@, f3, st1, b, p, c, v1, o),
{
    hide(mir_ok);
    hide(rval);
    hide(place);
    hide(set);
    hide(cks_ok);
    hide(pl_ok);
    hide(pl_in);
    let (r, mem, fr) = (did(w, bd, p, StatementKind::Assign(q, rv)), p.c.mem, p.c.stk.last());
    match u {
        Err(x) => {
            let o = Err::<(Mem, EFr), Er>(x);
            assert forall|e: EEnv| #[trigger] under(w, e, ch1) implies r(e) == o by {}
            assert(comes(w, r, a4.ns@, f3, st1, b, p, ch1, v, o));
        },
        Ok(pl) => {
            reveal(rval_goes);
            let p1 = Pt { ch: ch1, ..p };
            assert(pl.ty == d.ty) by { reveal(pl_ok); }
            let (ch2, y) = choose|c: Ch, y: Result<Seq<AB>, Er>| #[trigger] rval_at(w, bd, rv, d.ty, a2.ns@, f2, st, cs, b, v, p1, c, y);
            lemma_ch_trans(p.ch, ch1, ch2);
            let p2 = Pt { ch: ch2, ..p };
            let e2 = spot(w.fx, ch2, nums_of(ch2));
            let z = match y { Ok(bs) => set(w.m, e2, mem, pl, bs), Err(x) => Err(x) };
            let o = ctmir::sem_eff_run::keep(z, fr);
            assert forall|e: EEnv| #[trigger] under(w, e, ch2) implies r(e) == o by {
                lemma_under(w, e, ch1, ch2);
                if let Ok(bs) = y { assert(set(w.m, e, mem, pl, bs) == set(w.m, e2, mem, pl, bs)) by { reveal(set); } }
            }
            if let Ok(bs) = y {
                lemma_pl_same(a1, a2, v, b.q, d, pl);
                lemma_amid(a2.ns@, st, b, v, p2, mem);
                assert(write_at(w.m, e2, a3.ns@, st1, b, v, p2, pl, bs)) by { reveal(writes); }
                crate::tv_cut::lemma_facts_ext(a2, a3, f2);
                if let Ok(m2) = z {
                    lemma_amid(a2.ns@, st, b, v, p2, m2);
                    lemma_ext_trans(a2, a3, a4);
                    lemma_pl_same(a1, a2, v, b.q, d, pl);
                    lemma_pl_same(a2, a4, v, b.q, d, pl);
                    crate::ef_seg::lemma_mir_ext(a2, a4, st, b, v, p2);
                    crate::ef_seg::lemma_mir_ext(a3, a4, st1, b, Vw { mem: m2, ..v }, p_mem(p2, m2));
                    crate::tv_cut::lemma_facts_ext(a2, a4, f2);
                    crate::ef_may::lemma_has_set(w.m, e2, mem, pl, bs);
                    assert(facts_ok(a4.ns@, b.q, f3)) by { reveal(granted); assert(mir_ok(a4.ns@, st, b, v, p2) && pl_ok(v, a4.ns@, b.q, d, pl)); }
                    assert(comes(w, r, a4.ns@, f3, st1, b, p, ch2, Vw { mem: m2, ..v }, o));
                } else {
                    assert(comes(w, r, a4.ns@, f3, st1, b, p, ch2, v, o));
                }
            } else {
                assert(comes(w, r, a4.ns@, f3, st1, b, p, ch2, v, o));
            }
        },
    }
}

} // verus!
