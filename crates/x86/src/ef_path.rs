//! **Places on terms** (docs/x86/bytes.md §2): `place_x` gives the place that MIR's `Place` names, with the claim `ef_site::place_goes`. A place is a local and projections one after the
//! other; those that read nothing are in `ef_proj`, a deref and an index by a local read (`ef_take::take`) and so may settle a number.
#[cfg(verus_keep_ghost)]
use crate::ef_frame::firm;
#[cfg(verus_keep_ghost)]
use crate::ef_go::*;
#[cfg(verus_keep_ghost)]
use crate::ef_means::rd_ok;
use crate::ef_means::reads_at;
#[cfg(verus_keep_ghost)]
use crate::ef_place::{seats, sized};
use crate::ef_proj::*;
#[cfg(verus_keep_ghost)]
use crate::ef_rvp::pl_fits;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
#[cfg(verus_keep_ghost)]
use crate::ef_site::{place_at, place_goes};
use crate::ef_state::*;
use crate::ef_take::take;
#[cfg(verus_keep_ghost)]
use crate::ef_take::{get_at, get_goes, means};
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::ef_way::*;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
use crate::tv_term::*;
use ctcore::syntax::IntTy as CTy;
use ctmir::mir::{Body, Place, ProjectionElem};
#[cfg(verus_keep_ghost)]
use ctmir::mir::MirCrate;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{load, part};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_agree_b::{cap, lemma_cap, lemma_dec, lemma_enc, lemma_enc_pv, lemma_split};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::{int_val, pbytes, pointee, prim, szal, wide};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::{x_counts, x_pointee, x_prim, x_szal, x_wide, Cx as Dump};
use vstd::prelude::*;

use crate::ef_may::permit;
#[cfg(verus_keep_ghost)]
use crate::ef_may::granted;

verus! {

// ---- one projection ----

/// What the projection `pe` of `pl` comes to from `p` under the choices `ch1`: undefined, or the place `s1`.
pub open spec fn step_at(w: Side, bd: Body, pe: ProjectionElem, n1: Seq<Node>, fs: Seq<Fact>, st: SSt, s1: SPl, k1: bool, b: Bk, v: Vw, p: Pt, pl: Pl, ch1: Ch, o: Result<Pl, Er>) -> bool {
    &&& ch_le(p.ch, ch1) && forall|e: EEnv| #[trigger] under(w, e, ch1) ==> proj(w.m, e, bd, p.c.mem, p.c.stk.last(), pl, pe) == o
    &&& match o { Ok(x) => facts_ok(n1, b.q, fs) && mir_ok(n1, st, b, v, Pt { ch: ch1, ..p }) && here(v, n1, b.q, s1, k1, x), Err(r) => r is Ub }
}

/// **The claim of one projection**, from the place `s0` to `s1`.
#[verifier::opaque]
pub open spec fn step_goes(w: Side, bd: Body, pe: ProjectionElem, n0: Seq<Node>, fs: Seq<Fact>, st: SSt, s0: SPl, k0: bool, n1: Seq<Node>, f1: Seq<Fact>, s1: SPl, k1: bool) -> bool {
    forall|b: Bk, v: Vw, p: Pt, pl: Pl| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, fs) && knows(w, b) && #[trigger] here(v, n0, b.q, s0, k0, pl)
        ==> exists|ch1: Ch, o: Result<Pl, Er>| #[trigger] step_at(w, bd, pe, n1, f1, st, s1, k1, b, v, p, pl, ch1, o)
}

/// What the relation says of the sizes.
pub proof fn lemma_whole_sized(ns: Seq<Node>, st: SSt, b: Bk, v: Vw, p: Pt)
    requires mir_ok(ns, st, b, v, p),
    ensures p.c.mem == v.mem, sized(v), firm(v.mem), seats(v.kn, v.mem, v.l),
{
    crate::ef_tag::lemma_whole(ns, st, b, v, p);
    assert forall|i: int| 0 <= i < v.ob.len() && (#[trigger] v.ob[i]) < v.mem.objs.len() implies v.mem.objs[v.ob[i] as int].size <= u64::MAX by {
        crate::ef_place::lemma_owned_in(v, i);
        reveal(firm);
        assert(crate::ef_frame::hale(v.mem.objs[v.ob[i] as int]));
    }
}

proof fn lemma_plain_goes(w: Side, bd: Body, pe: ProjectionElem, a0: Arena, fs: Seq<Fact>, st: SSt, s0: SPl, k0: bool, a1: Arena, s1: SPl, k1: bool)
    requires ext(a0, a1), facts_in(a0.ns@, fs), st_in(a0.ns@, st), reads_none(pe), plain(w.m, pe, a0.ns@, s0, k0, a1.ns@, s1, k1),
    ensures step_goes(w, bd, pe, a0.ns@, fs, st, s0, k0, a1.ns@, fs, s1, k1),
{
    hide(mir_ok);
    hide(here);
    hide(proj);
    hide(under);
    reveal(step_goes);
    assert forall|b: Bk, v: Vw, p: Pt, pl: Pl| #[trigger] mir_ok(a0.ns@, st, b, v, p) && facts_ok(a0.ns@, b.q, fs) && knows(w, b) && #[trigger] here(v, a0.ns@, b.q, s0, k0, pl)
        implies exists|ch1: Ch, o: Result<Pl, Er>| #[trigger] step_at(w, bd, pe, a1.ns@, fs, st, s1, k1, b, v, p, pl, ch1, o) by {
        lemma_whole_sized(a0.ns@, st, b, v, p);
        lemma_ch_refl(p.ch);
        let u = spot(w.fx, p.ch, nums_of(p.ch));
        let fr = p.c.stk.last();
        let o = proj(w.m, u, bd, v.mem, fr, pl, pe);
        assert forall|e: EEnv| #[trigger] under(w, e, p.ch) implies proj(w.m, e, bd, p.c.mem, fr, pl, pe) == o by {
            assert(!e.strict) by { reveal(under); }
            lemma_any_env(w.m, e, u, bd, v.mem, fr, pl, pe);
        }
        assert(goes_to(v, a1.ns@, b.q, s1, k1, o)) by { reveal(plain); }
        lemma_mir_ext(a0, a1, st, b, v, p);
        lemma_facts_ext(a0, a1, fs);
        assert(Pt { ch: p.ch, ..p } == p);
        assert(step_at(w, bd, pe, a1.ns@, fs, st, s1, k1, b, v, p, pl, p.ch, o));
    }
}

// ---- deref ----

/// The bytes of a pointer value.
pub open spec fn ptr_bs(p: PV, d: Option<PV>) -> Seq<AB> { match d { Some(x) => enc_pv(p) + enc_pv(x), None => enc_pv(p) } }

/// What a read at a pointer type gives.
proof fn lemma_ptr_read(m: MirCrate, e: EEnv, mem: Mem, pl: Pl)
    requires pointee(m, pl.ty) is Some,
    ensures get(m, e, mem, pl) matches Ok(v) ==> (split_ptr(v.bs) matches Ok((p, d)) && v.bs == ptr_bs(p, d) && (d is Some <==> wide(m, pl.ty) == Some(true)) && p.addr <= u64::MAX && (d matches Some(x) ==> x.addr <= u64::MAX)),
{
    if let Ok(v) = get(m, e, mem, pl) {
        let (n, al) = szal(m, pl.ty)->Some_0;
        let bs = load(e.strict, mem, pl.p, n, al)->Ok_0;
        lemma_ptr_norm(m, pl.ty, bs);
        if let (Ok(x), Some(f)) = (ctmir::sem_eff_ty::tnorm(m, pl.ty, bs), e.num) { lemma_ptr_norm(m, pl.ty, as_nums(bs, x, f(mem, pl.p))); }
    }
}

pub proof fn lemma_ptr_norm(m: MirCrate, t: ctmir::mir::Ty, bs: Seq<AB>)
    requires pointee(m, t) is Some,
    ensures ctmir::sem_eff_ty::tnorm(m, t, bs) matches Ok(y) ==> (split_ptr(y) matches Ok((p, d)) && y == ptr_bs(p, d) && (d is Some <==> wide(m, t) == Some(true)) && p.addr <= u64::MAX && (d matches Some(x) ==> x.addr <= u64::MAX)),
{
    if let Ok(y) = ctmir::sem_eff_ty::tnorm(m, t, bs) {
        assert(Ok::<Seq<AB>, Er>(y) == ctmir::sem_eff_ty::norm_ptr(m, t, bs));
        lemma_cap();
        lemma_dec(part(bs, 0, 8));
        lemma_dec(part(bs, 8, 8));
        let p = dec_pv(part(bs, 0, 8))->Some_0;
        let d = if wide(m, t) == Some(true) { Some(ctmir::sem_eff_ty::md_of(m, pointee(m, t)->Some_0, dec_pv(part(bs, 8, 8))->Some_0)) } else { None };
        lemma_split(p, d);
    }
}

pub proof fn lemma_enc_one(p: PV)
    requires p.addr <= u64::MAX,
    ensures one_prov(enc_pv(p)), dec_pv(enc_pv(p)) == Some(p), enc_pv(p).len() == 8, enc_pv(p)[0] matches AB::By(_, x) && x == p.prov,
{
    lemma_cap();
    lemma_enc_pv(p);
    lemma_enc(p.addr, 8, p.prov);
}

/// The pointer in the chunks `cs`, and the metadata if it is `wide`; and whether that is a number.
fn ptr_of(a: &mut Arena, cs: &Vec<Ck>, wide: bool) -> (r: Option<(PK, Option<PK>, bool)>)
    requires old(a).wf(), cks_in(old(a).ns@, cs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((k, d, num)) ==> pk_in(final(a).ns@, k) && (d matches Some(z) ==> pk_in(final(a).ns@, z)) && forall|v: Vw, q: Rho, p: PV, x: Option<PV>| #![trigger cks_ok(v, old(a).ns@, q, cs@, ptr_bs(p, x))]
            cks_ok(v, old(a).ns@, q, cs@, ptr_bs(p, x)) && p.addr <= u64::MAX && (x matches Some(y) ==> y.addr <= u64::MAX) && (x is Some <==> wide)
                ==> pk_ok(v, final(a).ns@, q, k, p) && match (d, x) { (Some(z), Some(y)) => pk_ok(v, final(a).ns@, q, z, y) && (num ==> y.prov is None), (None, None) => true, _ => false },
{
    hide(cks_ok);
    hide(pk_ok);
    let ghost a0 = *a;
    if !wide {
        let k = pointer(a, cs)?;
        proof {
            assert forall|v: Vw, q: Rho, p: PV, x: Option<PV>| #![trigger cks_ok(v, a0.ns@, q, cs@, ptr_bs(p, x))] cks_ok(v, a0.ns@, q, cs@, ptr_bs(p, x)) && p.addr <= u64::MAX && x is None implies pk_ok(v, a.ns@, q, k, p) by { lemma_enc_one(p); }
        }
        return Some((k, None, true));
    }
    let (l, r) = split(a, cs, 0, 8)?;
    let k = pointer(a, &l)?;
    let d = pointer(a, &r)?;
    if r.len() != 1 || r[0].n != 8 { return None; }
    let num = matches!(r[0].k, CK::Int(_));
    proof {
        assert(cs@.skip(0) =~= cs@);
        assert forall|v: Vw, q: Rho, p: PV, x: Option<PV>| #![trigger cks_ok(v, a0.ns@, q, cs@, ptr_bs(p, x))]
            cks_ok(v, a0.ns@, q, cs@, ptr_bs(p, x)) && p.addr <= u64::MAX && (x matches Some(y) ==> y.addr <= u64::MAX) && x is Some
            implies pk_ok(v, a.ns@, q, k, p) && pk_ok(v, a.ns@, q, d, x->Some_0) && (num ==> x->Some_0.prov is None) by {
            let y = x->Some_0;
            lemma_enc_one(p);
            lemma_enc_one(y);
            let bs = ptr_bs(p, x);
            assert(bs.take(8) =~= enc_pv(p) && bs.skip(8) =~= enc_pv(y));
            assert(cks_ok(v, a.ns@, q, r@, enc_pv(y)));
            if num { reveal_with_fuel(cks_ok, 2); assert(enc_pv(y).take(8) =~= enc_pv(y)); assert(ints(enc_pv(y), val(a.ns@, q, r@[0].k->Int_0))); }
        }
    }
    Some((k, Some(d), num))
}

/// **Through the pointer at `s`.**
pub fn go_deref(a: &mut Arena, c: &Dump, rd: &Vec<bool>, fs: &Vec<Fact>, st: &SSt, s: SPl, Ghost(k0): Ghost<bool>, Ghost(bd): Ghost<Body>) -> (r: Option<(Vec<Fact>, SPl, bool)>)
    requires old(a).wf(), cx_ok(*c), rd_ok(*c.m, rd@), pl_in(old(a).ns@, s), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((f1, z, k)) ==> facts_in(final(a).ns@, f1@) && pl_in(final(a).ns@, z) && forall|w: Side| w.m == *c.m ==> #[trigger] step_goes(w, bd, ProjectionElem::Deref, old(a).ns@, fs@, *st, s, k0, final(a).ns@, f1@, z, k),
{
    let ghost a0 = *a;
    let t = x_pointee(c, s.ty)?;
    let big = x_wide(c, s.ty)?;
    if !reads_at(rd, s.ty) { return None; }
    let cs = take(a, c, fs, st, &s, 64)?;
    let ghost a1 = *a;
    let (p, meta, k) = ptr_of(a, &cs, big)?;
    let z = SPl { p, meta, ty: t, var: None };
    let ghost a2 = *a;
    let (n, _) = x_szal(c, s.ty)?;
    proof {
        lemma_ext_trans(a0, a1, a2);
        lemma_facts_ext(a0, a2, fs@);
        lemma_pl_in(a0, a2, s);
        lemma_st_in(a0, a2, *st);
    }
    // the pointer itself is read
    let f1 = permit(a, facts_copy(fs), Ghost(*st), &s, n, false);
    proof {
        lemma_ext_trans(a0, a2, *a);
        lemma_pl_in(a2, *a, z);
        assert(means(*c.m, s.ty));
        assert forall|w: Side| w.m == *c.m implies #[trigger] step_goes(w, bd, ProjectionElem::Deref, a0.ns@, fs@, *st, s, k0, a.ns@, f1@, z, k) by {
            assert(get_goes(w, a0.ns@, fs@, *st, s, a1.ns@, cs@));
            thm_deref(w, bd, a0, a1, a2, fs@, *st, s, k0, cs@, big, z, k);
            lemma_deref_more(w, bd, a0, a2, *a, fs@, f1@, n, *st, s, k0, z, k);
        }
    }
    let ghost z0 = z;
    let z = crate::ef_was::place_told(a, &f1, z, Ghost(*st), Ghost(bd), Ghost(ProjectionElem::Deref), Ghost(a0.ns@), Ghost(fs@), Ghost(s), Ghost(k0), Ghost(k));
    proof { assert forall|w: Side| w.m == *c.m implies #[trigger] step_goes(w, bd, ProjectionElem::Deref, a0.ns@, fs@, *st, s, k0, a.ns@, f1@, z, k) by { assert(step_goes(w, bd, ProjectionElem::Deref, a0.ns@, fs@, *st, s, k0, a.ns@, f1@, z0, k)); } }
    Some((f1, z, k))
}

/// The pointer is read from living memory, so what `ef_may::permit` says of its place holds afterwards.
proof fn lemma_deref_more(w: Side, bd: Body, a0: Arena, a2: Arena, a3: Arena, fs: Seq<Fact>, f1: Seq<Fact>, n: usize, st: SSt, s: SPl, k0: bool, z: SPl, k: bool)
    requires
        step_goes(w, bd, ProjectionElem::Deref, a0.ns@, fs, st, s, k0, a2.ns@, fs, z, k), ext(a0, a2), ext(a2, a3), pl_in(a0.ns@, s), pl_in(a2.ns@, z), st_in(a2.ns@, st), facts_in(a2.ns@, fs),
        granted(a3.ns@, st, s, n as nat, false, fs, f1), szal(w.m, s.ty) matches Some((m, _)) && m == n,
    ensures step_goes(w, bd, ProjectionElem::Deref, a0.ns@, fs, st, s, k0, a3.ns@, f1, z, k),
{
    hide(mir_ok);
    hide(pk_ok);
    hide(get);
    hide(under);
    hide(split_ptr);
    let (n0, n2, n3, pe) = (a0.ns@, a2.ns@, a3.ns@, ProjectionElem::Deref);
    reveal(step_goes);
    lemma_ext_trans(a0, a2, a3);
    lemma_facts_ext(a2, a3, fs);
    assert forall|b: Bk, v: Vw, p: Pt, pl: Pl| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, fs) && knows(w, b) && #[trigger] here(v, n0, b.q, s, k0, pl)
        implies exists|ch1: Ch, o: Result<Pl, Er>| #[trigger] step_at(w, bd, pe, n3, f1, st, z, k, b, v, p, pl, ch1, o) by {
        let (ch1, o) = choose|ch1: Ch, o: Result<Pl, Er>| #[trigger] step_at(w, bd, pe, n2, fs, st, z, k, b, v, p, pl, ch1, o);
        if let Ok(x) = o {
            let (u, p1) = (spot(w.fx, ch1, nums_of(ch1)), Pt { ch: ch1, ..p });
            crate::ef_take::lemma_under_env(w, ch1);
            lemma_whole_sized(n2, st, b, v, p1);
            crate::ef_may::lemma_has_get(w.m, u, v.mem, pl);
            lemma_mir_ext(a2, a3, st, b, v, p1);
            lemma_here_ext(a0, a3, v, b.q, s, k0, pl);
            lemma_here_ext(a2, a3, v, b.q, z, k, x);
            assert(facts_ok(n3, b.q, f1)) by { reveal(granted); assert(mir_ok(n3, st, b, v, p1) && pl_ok(v, n3, b.q, s, pl)); }
        }
        assert(step_at(w, bd, pe, n3, f1, st, z, k, b, v, p, pl, ch1, o));
    }
}

/// `ptr_of` in one word.
spec fn ptr_told(n1: Seq<Node>, n2: Seq<Node>, cs: Seq<Ck>, big: bool, z: SPl, num: bool) -> bool {
    forall|v: Vw, q: Rho, p: PV, x: Option<PV>| #![trigger cks_ok(v, n1, q, cs, ptr_bs(p, x))]
        cks_ok(v, n1, q, cs, ptr_bs(p, x)) && p.addr <= u64::MAX && (x matches Some(y) ==> y.addr <= u64::MAX) && (x is Some <==> big)
            ==> pk_ok(v, n2, q, z.p, p) && match (z.meta, x) { (Some(z), Some(y)) => pk_ok(v, n2, q, z, y) && (num ==> y.prov is None), (None, None) => true, _ => false }
}

proof fn thm_deref(w: Side, bd: Body, a0: Arena, a1: Arena, a2: Arena, fs: Seq<Fact>, st: SSt, s: SPl, k0: bool, cs: Seq<Ck>, big: bool, z: SPl, k: bool)
    requires
        ext(a0, a1), ext(a1, a2), facts_in(a0.ns@, fs), st_in(a0.ns@, st), get_goes(w, a0.ns@, fs, st, s, a1.ns@, cs), pointee(w.m, s.ty) == Some(z.ty), wide(w.m, s.ty) == Some(big), z.var is None,
        ptr_told(a1.ns@, a2.ns@, cs, big, z, k),
    ensures step_goes(w, bd, ProjectionElem::Deref, a0.ns@, fs, st, s, k0, a2.ns@, fs, z, k),
{
    hide(mir_ok);
    hide(cks_ok);
    hide(pk_ok);
    hide(get);
    hide(under);
    hide(split_ptr);
    reveal(step_goes);
    lemma_facts_ext(a0, a1, fs);
    lemma_facts_ext(a1, a2, fs);
    lemma_st_in(a0, a1, st);
    assert forall|b: Bk, v: Vw, p: Pt, pl: Pl| #[trigger] mir_ok(a0.ns@, st, b, v, p) && facts_ok(a0.ns@, b.q, fs) && knows(w, b) && #[trigger] here(v, a0.ns@, b.q, s, k0, pl)
        implies exists|ch1: Ch, o: Result<Pl, Er>| #[trigger] step_at(w, bd, ProjectionElem::Deref, a2.ns@, fs, st, z, k, b, v, p, pl, ch1, o) by {
        reveal(get_goes);
        assert(pl_ok(v, a0.ns@, b.q, s, pl));
        let (ch1, o) = choose|ch1: Ch, o: Result<EV, Er>| #[trigger] get_at(w, a1.ns@, fs, st, cs, b, v, p, pl, ch1, o);
        let o2 = match o { Ok(x) => match split_ptr(x.bs) { Ok((p, meta)) => Ok(Pl { p, meta, ty: z.ty, var: None, bad: !ty_level(w.m, z.ty, p) }), Err(r) => Err(r) }, Err(r) => Err(r) };
        assert forall|e: EEnv| #[trigger] under(w, e, ch1) implies proj(w.m, e, bd, p.c.mem, p.c.stk.last(), pl, ProjectionElem::Deref) == o2 by { assert(!e.strict) by { reveal(under); } }
        if let Ok(x) = o {
            let u = spot(w.fx, ch1, nums_of(ch1));
            assert(under(w, u, ch1)) by { reveal(under); lemma_ch_refl(ch1); assert(agrees(nums_of(ch1), ch1)); }
            lemma_ptr_read(w.m, u, p.c.mem, pl);
            let (y, d) = split_ptr(x.bs)->Ok_0;
            assert(cks_ok(v, a1.ns@, b.q, cs, ptr_bs(y, d)));
            lemma_mir_ext(a1, a2, st, b, v, Pt { ch: ch1, ..p });
        }
        assert(step_at(w, bd, ProjectionElem::Deref, a2.ns@, fs, st, z, k, b, v, p, pl, ch1, o2));
    }
}

pub proof fn lemma_st_in(a: Arena, b: Arena, st: SSt)
    requires ext(a, b), st_in(a.ns@, st),
    ensures st_in(b.ns@, st),
{
}

// ---- an index by a local ----

/// What a read at `usize` gives.
proof fn lemma_usize_read(m: MirCrate, e: EEnv, mem: Mem, pl: Pl)
    requires prim(m, pl.ty) == Some(CTy::Usize),
    ensures get(m, e, mem, pl) matches Ok(v) ==> v.bs.len() == 8 && (dec(v.bs) matches Some(x) && int_val(v.bs) == Ok::<u128, Er>(x as u128) && x <= u64::MAX),
{
    if let Ok(v) = get(m, e, mem, pl) {
        let (n, al) = szal(m, pl.ty)->Some_0;
        let bs = load(e.strict, mem, pl.p, n, al)->Ok_0;
        lemma_usize_norm(m, pl.ty, bs);
        if let (Ok(x), Some(f)) = (ctmir::sem_eff_ty::tnorm(m, pl.ty, bs), e.num) { lemma_usize_norm(m, pl.ty, as_nums(bs, x, f(mem, pl.p))); }
    }
}

proof fn lemma_usize_norm(m: MirCrate, t: ctmir::mir::Ty, bs: Seq<AB>)
    requires prim(m, t) == Some(CTy::Usize),
    ensures ctmir::sem_eff_ty::tnorm(m, t, bs) matches Ok(y) ==> y.len() == 8 && (dec(y) matches Some(x) && int_val(y) == Ok::<u128, Er>(x as u128) && x <= u64::MAX),
{
    if let Ok(y) = ctmir::sem_eff_ty::tnorm(m, t, bs) {
        assert(pbytes(CTy::Usize) == 8);
        lemma_cap();
        lemma_dec(bs);
        let x = dec(bs)->Some_0;
        assert(y == enc(x, 8, None));
        lemma_enc(x, 8, None);
    }
}

/// The number that the facts say `i` is, if they fix it: an element is then found among those that the state has.
fn settled(a: &mut Arena, fs: &Vec<Fact>, i: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(i), facts_in(old(a).ns@, fs@),
    ensures final(a).wf(), ext(*old(a), *final(a)), final(a).has(r), forall|q: Rho| facts_ok(old(a).ns@, q, fs@) ==> #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
{
    let ghost a0 = *a;
    proof { crate::tv_mt::lemma_ext_refl(*a); }
    let (lo, hi) = range(a, fs, i);
    if lo == hi { konst(a, lo) } else { i }
}

/// **The element that local `x` numbers.**
pub fn go_index(a: &mut Arena, c: &Dump, rd: &Vec<bool>, bd: &Body, fs: &Vec<Fact>, st: &SSt, s: SPl, k: bool, x: usize) -> (r: Option<SPl>)
    requires old(a).wf(), cx_ok(*c), rd_ok(*c.m, rd@), pl_in(old(a).ns@, s), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(z) ==> pl_in(final(a).ns@, z) && forall|w: Side| w.m == *c.m ==> #[trigger] step_goes(w, *bd, ProjectionElem::Index(x), old(a).ns@, fs@, *st, s, k, final(a).ns@, fs@, z, true),
{
    let ghost a0 = *a;
    let l = at_local(a, st, bd, x)?;
    let ghost a1 = *a;
    if !matches!(x_prim(c, l.ty), Some(CTy::Usize)) || !reads_at(rd, l.ty) { return None; }
    proof {
        lemma_facts_ext(a0, a1, fs@);
        lemma_st_in(a0, a1, *st);
    }
    let cs = take(a, c, fs, st, &l, 64)?;
    let ghost a2 = *a;
    let i0 = number(a, &cs, 8)?;
    let ghost ai = *a;
    proof { lemma_ext_trans(a0, a1, a2); lemma_ext_trans(a0, a2, ai); lemma_facts_ext(a0, ai, fs@); }
    let i = settled(a, fs, i0);
    let ghost a3 = *a;
    proof {
        lemma_ext_trans(a0, ai, a3);
        lemma_ext_trans(a2, ai, a3);
        lemma_facts_ext(a0, a3, fs@);
        lemma_pl_in(a0, a3, s);
        assert forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, a2.ns@, q, cs@, bs) && bs.len() == 8 && facts_ok(a3.ns@, q, fs@) implies (dec(bs) matches Some(x) ==> x == val(a3.ns@, q, i)) by { assert(facts_ok(ai.ns@, q, fs@)); }
    }
    let z = go_elem(a, c, s, k, i)?;
    proof {
        lemma_ext_trans(a2, a3, *a);
        lemma_ext_trans(a0, a3, *a);
        assert(means(*c.m, l.ty));
        assert forall|w: Side| w.m == *c.m implies #[trigger] step_goes(w, *bd, ProjectionElem::Index(x), a0.ns@, fs@, *st, s, k, a.ns@, fs@, z, true) by {
            assert(get_goes(w, a1.ns@, fs@, *st, l, a2.ns@, cs@));
            reveal(step_goes);
            assert forall|b: Bk, v: Vw, p: Pt, pl: Pl| #[trigger] mir_ok(a0.ns@, *st, b, v, p) && facts_ok(a0.ns@, b.q, fs@) && knows(w, b) && #[trigger] here(v, a0.ns@, b.q, s, k, pl)
                implies exists|ch1: Ch, o: Result<Pl, Er>| #[trigger] step_at(w, *bd, ProjectionElem::Index(x), a.ns@, fs@, *st, z, true, b, v, p, pl, ch1, o) by {
                lemma_index_at(w, *bd, x, a0, a1, a2, a3, *a, fs@, *st, l, cs@, i, s, k, z, b, v, p, pl);
            }
        }
    }
    Some(z)
}

/// `ef_state::local` of the last activation, as a claim.
#[verifier::opaque]
pub open spec fn local_goes(bd: Body, x: usize, n0: Seq<Node>, st: SSt, n1: Seq<Node>, l: SPl) -> bool {
    forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) ==> (loc_pl(bd, v.mem, p.c.stk.last(), x as nat) matches Ok(pl) && here(v, n1, b.q, l, true, pl))
}

pub fn at_local(a: &mut Arena, st: &SSt, bd: &Body, x: usize) -> (r: Option<SPl>)
    requires old(a).wf(), st_in(old(a).ns@, *st),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(l) ==> l.var is None && pl_in(final(a).ns@, l) && local_goes(*bd, x, old(a).ns@, *st, final(a).ns@, l),
{
    if st.frs.len() == 0 { return None; }
    let ghost a0 = *a;
    let f = st.frs.len() - 1;
    let l = local(a, st, f, bd, x)?;
    if l.var.is_some() || l.meta.is_some() { return None; }
    proof {
        reveal(local_goes);
        assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(a0.ns@, *st, b, v, p) implies (loc_pl(*bd, v.mem, p.c.stk.last(), x as nat) matches Ok(pl) && here(v, a.ns@, b.q, l, true, pl)) by {
            lemma_whole_sized(a0.ns@, *st, b, v, p);
            let fr = p.c.stk.last();
            assert(fr_ok(v, a0.ns@, b.q, st.frs@[f as int], fr));
            assert(loc_ok(v, a0.ns@, b.q, st.frs@[f as int].locs@[x as int], fr.locs[x as int]));
            lemma_loc_fits(a0.ns@, *st, b, v, p, st.frs@[f as int].locs@[x as int], fr.locs[x as int]);
        }
    }
    Some(l)
}

proof fn lemma_loc_fits(ns: Seq<Node>, st: SSt, b: Bk, v: Vw, p: Pt, k: LK, id: nat)
    requires mir_ok(ns, st, b, v, p), loc_ok(v, ns, b.q, k, id),
    ensures v.mem.objs[id as int].addr <= u64::MAX,
{
    crate::ef_tag::lemma_whole(ns, st, b, v, p);
    if let LK::Priv(ob) = k { crate::ef_place::lemma_owned_in(v, ob as int); }
    assert(v.mem.objs[id as int].kind is Stack);
    lemma_whole_sized(ns, st, b, v, p);
    reveal(firm);
    assert(crate::ef_frame::hale(v.mem.objs[id as int]));
}

proof fn lemma_index_at(
    w: Side, bd: Body, x: usize, a0: Arena, a1: Arena, a2: Arena, a3: Arena, a4: Arena, fs: Seq<Fact>, st: SSt, l: SPl, cs: Seq<Ck>, i: usize, s: SPl, k: bool, z: SPl, b: Bk, v: Vw, p: Pt, pl: Pl,
)
    requires
        knows(w, b),
        ext(a0, a1), ext(a1, a2), ext(a2, a3), ext(a3, a4), ext(a0, a3), ext(a2, a4), facts_in(a0.ns@, fs), st_in(a0.ns@, st), pl_in(a0.ns@, s), local_goes(bd, x, a0.ns@, st, a1.ns@, l),
        prim(w.m, l.ty) == Some(CTy::Usize), get_goes(w, a1.ns@, fs, st, l, a2.ns@, cs), a3.has(i),
        forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, a2.ns@, q, cs, bs) && bs.len() == 8 && facts_ok(a3.ns@, q, fs) ==> (dec(bs) matches Some(x) ==> x == val(a3.ns@, q, i)),
        forall|v: Vw, q: Rho, pl: Pl| #[trigger] here(v, a3.ns@, q, s, k, pl) && sized(v) && firm(v.mem) ==> goes_to(v, a4.ns@, q, z, true, elem_pl(w.m, v.mem, pl, val(a3.ns@, q, i) as nat)),
        mir_ok(a0.ns@, st, b, v, p), facts_ok(a0.ns@, b.q, fs), here(v, a0.ns@, b.q, s, k, pl),
    ensures exists|ch1: Ch, o: Result<Pl, Er>| #[trigger] step_at(w, bd, ProjectionElem::Index(x), a4.ns@, fs, st, z, true, b, v, p, pl, ch1, o),
{
    hide(mir_ok);
    hide(cks_ok);
    hide(get);
    hide(under);
    hide(elem_pl);
    hide(loc_pl);
    lemma_whole_sized(a0.ns@, st, b, v, p);
    lemma_facts_ext(a0, a1, fs);
    lemma_facts_ext(a1, a2, fs);
    lemma_facts_ext(a2, a4, fs);
    lemma_facts_ext(a2, a3, fs);
    lemma_st_in(a0, a1, st);
    lemma_st_in(a1, a2, st);
    lemma_mir_ext(a0, a1, st, b, v, p);
    let ip = loc_pl(bd, v.mem, p.c.stk.last(), x as nat)->Ok_0;
    assert(loc_pl(bd, v.mem, p.c.stk.last(), x as nat) is Ok && here(v, a1.ns@, b.q, l, true, ip)) by { reveal(local_goes); }
    assert(pl_ok(v, a1.ns@, b.q, l, ip));
    reveal(get_goes);
    let (ch1, o) = choose|ch1: Ch, o: Result<EV, Er>| #[trigger] get_at(w, a2.ns@, fs, st, cs, b, v, p, ip, ch1, o);
    let n = val(a3.ns@, b.q, i) as nat;
    let o2 = match o { Ok(_) => elem_pl(w.m, v.mem, pl, n), Err(r) => Err(r) };
    if let Ok(y) = o {
        let u = spot(w.fx, ch1, nums_of(ch1));
        assert(under(w, u, ch1)) by { reveal(under); lemma_ch_refl(ch1); assert(agrees(nums_of(ch1), ch1)); }
        lemma_usize_read(w.m, u, p.c.mem, ip);
        lemma_mir_ext(a2, a4, st, b, v, Pt { ch: ch1, ..p });
        lemma_here_ext(a0, a3, v, b.q, s, k, pl);
        assert(goes_to(v, a4.ns@, b.q, z, true, o2));
    }
    assert forall|e: EEnv| #[trigger] under(w, e, ch1) implies proj(w.m, e, bd, p.c.mem, p.c.stk.last(), pl, ProjectionElem::Index(x)) == o2 by { assert(get(w.m, e, p.c.mem, ip) == o); }
    assert(step_at(w, bd, ProjectionElem::Index(x), a4.ns@, fs, st, z, true, b, v, p, pl, ch1, o2));
}

// ---- all of them ----

/// The place after the first `n` projections.
pub open spec fn path(m: MirCrate, e: EEnv, bd: Body, p: Pt, d: Place, n: nat) -> Result<Pl, Er> {
    match loc_pl(bd, p.c.mem, p.c.stk.last(), d.local as nat) { Ok(base) => projs(m, e, bd, p.c.mem, p.c.stk.last(), base, d.projection@, n), Err(r) => Err(r) }
}

pub open spec fn path_at(w: Side, bd: Body, d: Place, n: nat, n1: Seq<Node>, fs: Seq<Fact>, st: SSt, s: SPl, k: bool, b: Bk, v: Vw, p: Pt, ch1: Ch, o: Result<Pl, Er>) -> bool {
    &&& ch_le(p.ch, ch1) && forall|e: EEnv| #[trigger] under(w, e, ch1) ==> path(w.m, e, bd, p, d, n) == o
    &&& match o { Ok(x) => facts_ok(n1, b.q, fs) && mir_ok(n1, st, b, v, Pt { ch: ch1, ..p }) && here(v, n1, b.q, s, k, x), Err(r) => r is Ub }
}

#[verifier::opaque]
pub open spec fn path_goes(w: Side, bd: Body, d: Place, n: nat, n0: Seq<Node>, fs: Seq<Fact>, st: SSt, n1: Seq<Node>, f1: Seq<Fact>, s: SPl, k: bool) -> bool {
    forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, fs) && knows(w, b) ==> exists|ch1: Ch, o: Result<Pl, Er>| #[trigger] path_at(w, bd, d, n, n1, f1, st, s, k, b, v, p, ch1, o)
}

proof fn lemma_path_none(w: Side, bd: Body, d: Place, a0: Arena, fs: Seq<Fact>, st: SSt, a1: Arena, s: SPl)
    requires ext(a0, a1), facts_in(a0.ns@, fs), st_in(a0.ns@, st), local_goes(bd, d.local, a0.ns@, st, a1.ns@, s),
    ensures path_goes(w, bd, d, 0, a0.ns@, fs, st, a1.ns@, fs, s, true),
{
    hide(mir_ok);
    hide(loc_pl);
    hide(here);
    reveal(path_goes);
    reveal(local_goes);
    lemma_facts_ext(a0, a1, fs);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(a0.ns@, st, b, v, p) && facts_ok(a0.ns@, b.q, fs) && knows(w, b) implies exists|ch1: Ch, o: Result<Pl, Er>| #[trigger] path_at(w, bd, d, 0, a1.ns@, fs, st, s, true, b, v, p, ch1, o) by {
        lemma_ch_refl(p.ch);
        lemma_whole_sized(a0.ns@, st, b, v, p);
        lemma_mir_ext(a0, a1, st, b, v, p);
        assert(Pt { ch: p.ch, ..p } == p);
        assert(path_at(w, bd, d, 0, a1.ns@, fs, st, s, true, b, v, p, p.ch, loc_pl(bd, v.mem, p.c.stk.last(), d.local as nat)));
    }
}

/// **One projection more.**
proof fn lemma_path_more(w: Side, bd: Body, d: Place, n: nat, n0: Seq<Node>, fs: Seq<Fact>, st: SSt, n1: Seq<Node>, f1: Seq<Fact>, s1: SPl, k1: bool, n2: Seq<Node>, f2: Seq<Fact>, s2: SPl, k2: bool)
    requires n < d.projection@.len(), path_goes(w, bd, d, n, n0, fs, st, n1, f1, s1, k1), step_goes(w, bd, d.projection@[n as int], n1, f1, st, s1, k1, n2, f2, s2, k2),
    ensures path_goes(w, bd, d, n + 1, n0, fs, st, n2, f2, s2, k2),
{
    hide(mir_ok);
    hide(loc_pl);
    hide(here);
    hide(proj);
    hide(under);
    reveal(path_goes);
    let pe = d.projection@[n as int];
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, fs) && knows(w, b) implies exists|ch1: Ch, o: Result<Pl, Er>| #[trigger] path_at(w, bd, d, n + 1, n2, f2, st, s2, k2, b, v, p, ch1, o) by {
        let (ch1, o) = choose|ch1: Ch, o: Result<Pl, Er>| #[trigger] path_at(w, bd, d, n, n1, f1, st, s1, k1, b, v, p, ch1, o);
        match o {
            Ok(pl) => {
                reveal(step_goes);
                let p1 = Pt { ch: ch1, ..p };
                assert(mir_ok(n1, st, b, v, p1) && here(v, n1, b.q, s1, k1, pl));
                let (ch2, o2) = choose|c: Ch, r: Result<Pl, Er>| #[trigger] step_at(w, bd, pe, n2, f2, st, s2, k2, b, v, p1, pl, c, r);
                lemma_ch_trans(p.ch, ch1, ch2);
                assert forall|e: EEnv| #[trigger] under(w, e, ch2) implies path(w.m, e, bd, p, d, n + 1) == o2 by {
                    lemma_under(w, e, ch1, ch2);
                    assert(!e.strict) by { reveal(under); }
                    assert(path(w.m, e, bd, p, d, n) == o);
                }
                assert(path_at(w, bd, d, n + 1, n2, f2, st, s2, k2, b, v, p, ch2, o2));
            },
            Err(r) => {
                assert forall|e: EEnv| #[trigger] under(w, e, ch1) implies path(w.m, e, bd, p, d, n + 1) == o by { assert(path(w.m, e, bd, p, d, n) == o); }
                assert(path_at(w, bd, d, n + 1, n2, f2, st, s2, k2, b, v, p, ch1, o));
            },
        }
    }
}

proof fn lemma_path_all(w: Side, bd: Body, d: Place, n0: Seq<Node>, fs: Seq<Fact>, st: SSt, n1: Seq<Node>, f1: Seq<Fact>, s: SPl, k: bool)
    requires path_goes(w, bd, d, d.projection@.len(), n0, fs, st, n1, f1, s, k), s.var is None, k || s.meta is None || !ctmir::sem_eff_ty::counts(w.m, s.ty),
    ensures place_goes(w, bd, d, n0, fs, st, n1, f1, s),
{
    hide(mir_ok);
    hide(loc_pl);
    hide(projs);
    hide(under);
    reveal(path_goes);
    reveal(place_goes);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, fs) && knows(w, b) implies exists|ch1: Ch, o: Result<Pl, Er>| #[trigger] place_at(w, bd, d, n1, f1, st, s, b, v, p, ch1, o) by {
        let (ch1, o) = choose|ch1: Ch, o: Result<Pl, Er>| #[trigger] path_at(w, bd, d, d.projection@.len(), n1, f1, st, s, k, b, v, p, ch1, o);
        assert forall|e: EEnv| #[trigger] under(w, e, ch1) implies place(w.m, e, bd, p.c.mem, p.c.stk.last(), d) == o by { assert(path(w.m, e, bd, p, d, d.projection@.len()) == o); }
        if let Ok(x) = o { assert(crate::ef_rvp::counted(w.m, x)); }
        assert(place_at(w, bd, d, n1, f1, st, s, b, v, p, ch1, o));
    }
}

/// One projection.
fn go(a: &mut Arena, c: &Dump, rd: &Vec<bool>, bd: &Body, fs: &Vec<Fact>, st: &SSt, s: SPl, k: bool, pe: &ProjectionElem) -> (r: Option<(Vec<Fact>, SPl, bool)>)
    requires old(a).wf(), cx_ok(*c), rd_ok(*c.m, rd@), pl_in(old(a).ns@, s), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((f1, z, k1)) ==> facts_in(final(a).ns@, f1@) && pl_in(final(a).ns@, z) && forall|w: Side| w.m == *c.m ==> #[trigger] step_goes(w, *bd, *pe, old(a).ns@, fs@, *st, s, k, final(a).ns@, f1@, z, k1),
{
    let ghost a0 = *a;
    let r = match pe {
        ProjectionElem::Deref => return go_deref(a, c, rd, fs, st, s, Ghost(k), Ghost(*bd)),
        ProjectionElem::Index(x) => { 
            let z = go_index(a, c, rd, bd, fs, st, s, k, *x)?;
            proof {
                lemma_facts_ext(a0, *a, fs@);
                assert(*pe == ProjectionElem::Index(*x));
                assert forall|w: Side| w.m == *c.m implies #[trigger] step_goes(w, *bd, *pe, a0.ns@, fs@, *st, s, k, a.ns@, fs@, z, true) by { assert(step_goes(w, *bd, ProjectionElem::Index(*x), a0.ns@, fs@, *st, s, k, a.ns@, fs@, z, true)); }
            }
            return Some((facts_copy(fs), z, true));
        },
        ProjectionElem::Field(i, ft) => (go_field(a, c, s, Ghost(k), *i, *ft)?, true),
        ProjectionElem::ConstantIndex { offset, min_length, from_end } => (go_const(a, c, s, k, *offset, *min_length, *from_end)?, true),
        ProjectionElem::Subslice { from, to, from_end } => (go_part(a, c, s, k, *from, *to, *from_end)?, true),
        ProjectionElem::Downcast(x) => (go_down(c, s, k, *x, Ghost(a.ns@))?, k),
        _ => return None,
    };
    proof {
        lemma_facts_ext(a0, *a, fs@);
        assert forall|w: Side| w.m == *c.m implies #[trigger] step_goes(w, *bd, *pe, a0.ns@, fs@, *st, s, k, a.ns@, fs@, r.0, r.1) by { lemma_plain_goes(w, *bd, *pe, a0, fs@, *st, s, k, *a, r.0, r.1); }
    }
    Some((facts_copy(fs), r.0, r.1))
}

pub fn facts_copy(fs: &Vec<Fact>) -> (r: Vec<Fact>)
    ensures r@ == fs@,
{
    let mut r: Vec<Fact> = Vec::new();
    let mut i: usize = 0;
    while i < fs.len()
        invariant i <= fs@.len(), r@ =~= fs@.take(i as int),
        decreases fs@.len() - i,
    {
        r.push(fs[i]);
        i += 1;
    }
    r
}

/// **The place after the first `n` projections of `d`, on terms.**
pub fn path_x(a: &mut Arena, c: &Dump, rd: &Vec<bool>, bd: &Body, fs: &Vec<Fact>, st: &SSt, d: &Place, n: usize) -> (r: Option<(Vec<Fact>, SPl, bool)>)
    requires old(a).wf(), cx_ok(*c), rd_ok(*c.m, rd@), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st), n <= d.projection@.len(),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((f1, s, k)) ==> facts_in(final(a).ns@, f1@) && pl_in(final(a).ns@, s) && forall|w: Side| w.m == *c.m ==> #[trigger] path_goes(w, *bd, *d, n as nat, old(a).ns@, fs@, *st, final(a).ns@, f1@, s, k),
{
    let ghost a0 = *a;
    let mut s = at_local(a, st, bd, d.local)?;
    let mut k = true;
    let mut i: usize = 0;
    let mut f1 = facts_copy(fs);
    proof {
        lemma_facts_ext(a0, *a, fs@); assert forall|w: Side| w.m == *c.m implies #[trigger] path_goes(w, *bd, *d, 0, a0.ns@, fs@, *st, a.ns@, f1@, s, true) by { lemma_path_none(w, *bd, *d, a0, fs@, *st, *a, s); } }
    while i < n
        invariant
            a0 == *old(a), i <= n <= d.projection@.len(), a.wf(), ext(a0, *a), cx_ok(*c), rd_ok(*c.m, rd@), pl_in(a.ns@, s), facts_in(a.ns@, f1@), facts_in(a0.ns@, fs@), st_in(a0.ns@, *st),
            forall|w: Side| w.m == *c.m ==> #[trigger] path_goes(w, *bd, *d, i as nat, a0.ns@, fs@, *st, a.ns@, f1@, s, k),
        decreases n - i,
    {
        let ghost (a1, s1, k1, g1) = (*a, s, k, f1@);
        proof { lemma_st_in(a0, a1, *st); }
        let r = go(a, c, rd, bd, &f1, st, s, k, &d.projection[i]);
        proof { lemma_ext_trans(a0, a1, *a); }
        let (f2, z, y) = r?;
        let ghost j = i as nat;
        s = z;
        f1 = f2;
        k = y;
        i += 1;
        proof {
            assert forall|w: Side| w.m == *c.m implies #[trigger] path_goes(w, *bd, *d, i as nat, a0.ns@, fs@, *st, a.ns@, f1@, s, k) by {
                assert(path_goes(w, *bd, *d, j, a0.ns@, fs@, *st, a1.ns@, g1, s1, k1));
                assert(step_goes(w, *bd, d.projection@[j as int], a1.ns@, g1, *st, s1, k1, a.ns@, f1@, z, y));
                lemma_path_more(w, *bd, *d, j, a0.ns@, fs@, *st, a1.ns@, g1, s1, k1, a.ns@, f1@, z, y);
            }
        }
    }
    Some((f1, s, k))
}

/// **The place that `d` names, on terms.** Refused: what `ef_proj` and `ef_take` refuse, and an opaque cast.
pub fn place_x(a: &mut Arena, c: &Dump, rd: &Vec<bool>, bd: &Body, fs: &Vec<Fact>, st: &SSt, d: &Place) -> (r: Option<(Vec<Fact>, SPl)>)
    requires old(a).wf(), cx_ok(*c), rd_ok(*c.m, rd@), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((f1, s)) ==> facts_in(final(a).ns@, f1@) && pl_in(final(a).ns@, s) && forall|w: Side| w.m == *c.m ==> #[trigger] place_goes(w, *bd, *d, old(a).ns@, fs@, *st, final(a).ns@, f1@, s),
{
    let ghost a0 = *a;
    let n = d.projection.len();
    let (f1, s, k) = path_x(a, c, rd, bd, fs, st, d, n)?;
    if s.var.is_some() || s.meta.is_some() && !k && x_counts(c, s.ty) { return None; }
    proof {
        assert forall|w: Side| w.m == *c.m implies #[trigger] place_goes(w, *bd, *d, a0.ns@, fs@, *st, a.ns@, f1@, s) by {
            assert(path_goes(w, *bd, *d, n as nat, a0.ns@, fs@, *st, a.ns@, f1@, s, k));
            lemma_path_all(w, *bd, *d, a0.ns@, fs@, *st, a.ns@, f1@, s, k);
        }
    }
    Some((f1, s))
}

} // verus!
