//! Projections, for the proof of `sem_eff_agree`: the two semantics walk a place alike.
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{
    adt_row, eval_place, extend, int_ty, is_mut_ref, layout, load as vload, place_ty, places, pres_val, proj_step, proj_ty, rigid, root_val, strip_pat, tfuel,
    tys_along, vec_elem,
};
#[allow(unused_imports)]
use crate::sem::PRes;
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_b::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_f::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_n::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_p::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_r::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_v::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{get as vget, read_at};
#[allow(unused_imports)]
use ctcore::sem::{Frame, Loc, Root, Val, PE};
#[allow(unused_imports)]
pub use crate::sem_eff_agree_d::*;
use vstd::prelude::*;

verus! {

/// The guards of a place hold if those of one reached from it do.
pub proof fn lemma_gd_back(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, pl: Pl, pe: ProjectionElem)
    requires proj(m, e, b, mem, f, pl, pe) is Ok, gd_ok(m, mem, proj(m, e, b, mem, f, pl, pe)->Ok_0.p), e.strict,
    ensures gd_ok(m, mem, pl.p),
{
    let p2 = proj(m, e, b, mem, f, pl, pe)->Ok_0.p;
    if let ProjectionElem::Field(_, _) = pe {
        if let Some(Prov::Obj { id, gd, .. }) = pl.p.prov {
            let gd2 = p2.prov->Some_0->Obj_gd;
            assert forall|i: int| 0 <= i < gd.len() implies gd1_ok(m, mem, id, #[trigger] gd[i]) by { assert(gd2[i] == gd[i]); assert(gd1_ok(m, mem, id, gd2[i])); }
        }
    }
}

/// Local `x`.
pub proof fn lemma_local(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, x: nat)
    requires frel(m, e, mem, b, f, am, fr, lo), loc_pl(b, mem, f, x) is Ok,
    ensures prel(m, mem, am, PRes::At(Loc { root: Root::Local(x), path: seq![] }), loc_pl(b, mem, f, x)->Ok_0), loc_pl(b, mem, f, x)->Ok_0.var is None,
        x < fr.locals.len(),
{
    let l = Loc { root: Root::Local(x), path: seq![] };
    assert(am.locals[x as int] == lrg(f.locs[x as int], b.locals@[x as int].ty));
    assert(loc_at(m, am, l) == Some(am.locals[x as int]));
}

/// The integer a local holds.
pub proof fn lemma_idx(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, x: nat)
    requires
        frel(m, e, mem, b, f, am, fr, lo), lay_ok(m), e.strict, loc_pl(b, mem, f, x) matches Ok(ip) && get(m, e, mem, ip) matches Ok(v) && int_val(v.bs) is Ok,
        root_val(fr, Root::Local(x)) matches Some(Val::Int(_)),
    ensures int_val(get(m, e, mem, loc_pl(b, mem, f, x)->Ok_0)->Ok_0.bs)->Ok_0 == root_val(fr, Root::Local(x))->Some_0->Int_0,
{
    lemma_local(m, e, mem, b, f, am, fr, lo, x);
    let q = PRes::At(Loc { root: Root::Local(x), path: seq![] });
    let ip = loc_pl(b, mem, f, x)->Ok_0;
    assert(pres_val(fr, q) == root_val(fr, Root::Local(x)));
    lemma_get(m, e, mem, b, f, am, fr, lo, q, ip);
    lemma_yes(get(m, e, mem, ip)->Ok_0.bs.len(), 0, 0);
}

/// **One projection.**
pub proof fn lemma_proj(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, q: PRes, pl: Pl, pe: ProjectionElem)
    requires
        frel(m, e, mem, b, f, am, fr, lo), lay_ok(m), e.strict, prel(m, mem, am, q, pl), proj_step(fr, q, pe) is Some,
        proj(m, e, b, mem, f, pl, pe) is Ok, gd_ok(m, mem, proj(m, e, b, mem, f, pl, pe)->Ok_0.p),
    ensures prel(m, mem, am, proj_step(fr, q, pe)->Some_0.0, proj(m, e, b, mem, f, pl, pe)->Ok_0),
{
    lemma_frel_ok(m, e, mem, b, f, am, fr, lo);
    lemma_gd_back(m, e, b, mem, f, pl, pe);
    if let PRes::At(l) = q { lemma_path_gd(m, root_at(am, l.root)->Some_0, l.path, l.path.len()); }
    match pe {
        ProjectionElem::Deref => {
            lemma_deref(m, e, mem, b, f, am, fr, lo, q, pl);
        },
        ProjectionElem::Field(i, ft) => { lemma_fld(m, e, mem, am, q, pl, i as nat, ft); },
        ProjectionElem::Index(x) => {
            lemma_idx(m, e, mem, b, f, am, fr, lo, x as nat);
            lemma_elem(m, e, mem, am, q, pl, root_val(fr, Root::Local(x as nat))->Some_0->Int_0 as nat);
        },
        ProjectionElem::ConstantIndex { offset, min_length, from_end } => {
            assert(elem(m, pl.ty) is Some && thin_ok(m, pl));
            lemma_len(m, e, mem, b, f, am, fr, lo, q, pl);
            let n = pl_len(m, pl)->Ok_0;
            lemma_elem(m, e, mem, am, q, pl, if from_end { (n - offset) as nat } else { offset as nat });
        },
        ProjectionElem::Downcast(k) => { lemma_downcast(m, e, mem, b, f, am, fr, lo, q, pl, k as nat); },
        _ => {},
    }
}

/// `Deref`.
pub proof fn lemma_deref(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, q: PRes, pl: Pl)
    requires
        frel(m, e, mem, b, f, am, fr, lo), lay_ok(m), e.strict, prel(m, mem, am, q, pl), proj_step(fr, q, ProjectionElem::Deref) is Some,
        proj(m, e, b, mem, f, pl, ProjectionElem::Deref) is Ok, gd_ok(m, mem, proj(m, e, b, mem, f, pl, ProjectionElem::Deref)->Ok_0.p),
    ensures prel(m, mem, am, proj_step(fr, q, ProjectionElem::Deref)->Some_0.0, proj(m, e, b, mem, f, pl, ProjectionElem::Deref)->Ok_0),
{
    lemma_frel_ok(m, e, mem, b, f, am, fr, lo);
    if pl.var is Some { assert(is_enum(m, pl.ty)); assert(false); }
    lemma_get(m, e, mem, b, f, am, fr, lo, q, pl);
    let bs = get(m, e, mem, pl)->Ok_0.bs;
    let (p, d) = split_ptr(bs)->Ok_0;
    let ty = pointee(m, pl.ty)->Some_0;
    lemma_yes(bs.len(), 0, 0);
    match pres_val(fr, q)->Some_0 {
        Val::Shr(x) => { lemma_snap(m, mem, am, x, pl.ty, ty, bs, p, d); },
        _ => {},
    }
}

/// `Downcast`: the variant in memory is the value's.
pub proof fn lemma_downcast(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, q: PRes, pl: Pl, k: nat)
    requires
        frel(m, e, mem, b, f, am, fr, lo), lay_ok(m), e.strict, prel(m, mem, am, q, pl), pres_val(fr, q) is Some, gd_ok(m, mem, pl.p),
        is_enum(m, pl.ty), pl.var is None, pl_active(m, e, mem, pl) == Ok::<nat, Er>(k),
    ensures prel(m, mem, am, extend(q, PE::Variant(k)), Pl { var: Some(k), ..pl }),
{
    let (n, al) = szal(m, pl.ty)->Some_0;
    match q {
        PRes::At(l) => { lemma_at_step(m, mem, am, l, PE::Variant(k)); },
        PRes::Snap(v) => {
            lemma_loaded(m, e, mem, b, f, am, fr, lo, q, pl, n, al);
            if let Val::Adt(j, _) = v { lemma_tag_yes(m, pl.ty, j, load(true, mem, pl.p, n, al)->Ok_0); }
            assert(vget(v, PE::Variant(k)) == v || vget(v, PE::Variant(k)) is Unit);
        },
    }
}

/// **The first `n` projections.**
pub proof fn lemma_projs(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, q: PRes, pl: Pl, ps: Seq<ProjectionElem>, n: nat)
    requires
        frel(m, e, mem, b, f, am, fr, lo), lay_ok(m), e.strict, prel(m, mem, am, q, pl), places(fr, q, ps, n) is Some, projs(m, e, b, mem, f, pl, ps, n) is Ok,
    ensures
        prel(m, mem, am, places(fr, q, ps, n)->Some_0.0, projs(m, e, b, mem, f, pl, ps, n)->Ok_0),
        n > 0 ==> gd_ok(m, mem, projs(m, e, b, mem, f, pl, ps, n)->Ok_0.p),
    decreases n,
{
    if n > 0 {
        lemma_projs(m, e, mem, b, f, am, fr, lo, q, pl, ps, (n - 1) as nat);
        lemma_proj(m, e, mem, b, f, am, fr, lo, places(fr, q, ps, (n - 1) as nat)->Some_0.0, projs(m, e, b, mem, f, pl, ps, (n - 1) as nat)->Ok_0, ps[n - 1]);
    }
}

/// **A place.**
pub proof fn lemma_place(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, p: Place)
    requires frel(m, e, mem, b, f, am, fr, lo), lay_ok(m), e.strict, eval_place(fr, p) is Some, place(m, e, b, mem, f, p) is Ok,
    ensures prel(m, mem, am, eval_place(fr, p)->Some_0.0, place(m, e, b, mem, f, p)->Ok_0), place(m, e, b, mem, f, p)->Ok_0.var is None,
{
    lemma_local(m, e, mem, b, f, am, fr, lo, p.local as nat);
    lemma_projs(m, e, mem, b, f, am, fr, lo, PRes::At(Loc { root: Root::Local(p.local as nat), path: seq![] }), loc_pl(b, mem, f, p.local as nat)->Ok_0, p.projection@, p.projection@.len());
}

} // verus!
