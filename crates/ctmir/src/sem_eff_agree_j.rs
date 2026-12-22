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
use vstd::prelude::*;

verus! {

pub proof fn lemma_round1(n: nat)
    ensures round(n, 1) == n,
{
}

/// A step from a location is the step of its region.
pub proof fn lemma_at_step(m: MirCrate, mem: Mem, am: AMap, l: Loc, p: PE)
    requires loc_at(m, am, l) is Some,
    ensures loc_at(m, am, Loc { root: l.root, path: l.path.push(p) }) == rg_step(m, loc_at(m, am, l)->Some_0, p),
{
    lemma_path_push(m, root_at(am, l.root)->Some_0, l.path, p);
    assert(l.path.push(p).len() == l.path.len() + 1);
}

/// The number of elements a location's value has.
pub proof fn lemma_len(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, q: PRes, pl: Pl)
    requires
        frel(m, e, mem, b, f, am, fr, lo), lay_ok(m), prel(m, mem, am, q, pl), pl.var is None, gd_ok(m, mem, pl.p), pres_val(fr, q) matches Some(Val::Arr(_)),
        pl_len(m, pl) is Ok, thin_ok(m, pl),
    ensures pres_val(fr, q)->Some_0->Arr_0.len() == pl_len(m, pl)->Ok_0,
{
    if pl.meta is None { assert(rigid(m, pl.ty) is Some); assert(arr_ok(m, pl.ty)); }
    if let PRes::At(l) = q {
        let r = loc_at(m, am, l)->Some_0;
        lemma_loc_val(m, e, mem, b, f, am, fr, lo, l);
        assert(rigid(m, r.ty) is Some);
        if r.len is None && rigid(m, r.ty)->Some_0 is Array { assert(layout(m, r.ty) is Some); assert(arr_ok(m, r.ty)); }
    }
}

/// The element `i` of a place, in its region.
pub proof fn lemma_elem_step(m: MirCrate, mem: Mem, pl: Pl, i: nat, r: Rg)
    requires lay_ok(m), elem_pl(m, mem, pl, i) is Ok, pl_as(m, r, pl.ty, pl.meta, pl.var),
    ensures
        ({
            let z = elem(m, pl.ty)->Some_0.1;
            rg_step(m, r, PE::Index(i)) == Some(Rg { id: r.id, off: r.off + i * z, ty: elem(m, pl.ty)->Some_0.0, len: None, var: None, gd: r.gd }) && i * z >= 0
                && size0(m, r) == pl_len(m, pl)->Ok_0 * z && i < pl_len(m, pl)->Ok_0
        }),
        elem_pl(m, mem, pl, i)->Ok_0 == (Pl { p: PV { addr: pl.p.addr + i * elem(m, pl.ty)->Some_0.1, prov: pl.p.prov }, meta: None, ty: elem(m, pl.ty)->Some_0.0, var: None }),
{
    let z = elem(m, pl.ty)->Some_0.1;
    assert(i * z >= 0) by (nonlinear_arith);
    assert(rigid(m, r.ty) is Some);
    if rigid(m, r.ty)->Some_0 is Array { assert(layout(m, r.ty) is Some); assert(arr_ok(m, r.ty)); }
}

pub proof fn lemma_elem_at(m: MirCrate, mem: Mem, am: AMap, l: Loc, pl: Pl, i: nat)
    requires lay_ok(m), prel(m, mem, am, PRes::At(l), pl), elem_pl(m, mem, pl, i) is Ok,
    ensures prel(m, mem, am, extend(PRes::At(l), PE::Index(i)), elem_pl(m, mem, pl, i)->Ok_0),
{
    lemma_at_step(m, mem, am, l, PE::Index(i));
    lemma_elem_step(m, mem, pl, i, loc_at(m, am, l)->Some_0);
}

pub proof fn lemma_elem_snap(m: MirCrate, mem: Mem, am: AMap, v: Val, pl: Pl, i: nat)
    requires lay_ok(m), snap(m, mem, am, v, pl.ty, pl.p, pl.meta, pl.var), elem_pl(m, mem, pl, i) is Ok,
    ensures snap(m, mem, am, vget(v, PE::Index(i)), elem_pl(m, mem, pl, i)->Ok_0.ty, elem_pl(m, mem, pl, i)->Ok_0.p, None, None),
{
    let z = elem(m, pl.ty)->Some_0.1;
    assert(rigid(m, pl.ty) is Some);
    if rigid(m, pl.ty)->Some_0 is Array { assert(arr_ok(m, pl.ty)); }
    let n = rg_size(m, pl.ty, match pl.meta { Some(c) => Some(c.addr), None => None })->Some_0;
    let r = snap_rg(mem, pl.ty, pl.p, pl.meta, pl.var, n);
    lemma_elem_step(m, mem, pl, i, r);
    let len = pl_len(m, pl)->Ok_0;
    let c = rg_step(m, r, PE::Index(i))->Some_0;
    if n == 0 {
        assert(z == 0) by (nonlinear_arith) requires len * z == 0, i < len;
        assert(i * z == 0) by (nonlinear_arith) requires z == 0;
        lemma_down(m, mem, am, v, r, seq![], seq![], PE::Index(i));
        lemma_snap_child(m, mem, am, vget(v, PE::Index(i)), c, seq![], seq![]);
    } else {
        let id = pl.p.prov->Some_0->Obj_id;
        let w = omask(mem, id, pl.p.prov->Some_0->Obj_since->Some_0);
        lemma_down(m, mem, am, v, r, mem.objs[id as int].bytes, w, PE::Index(i));
        lemma_snap_child(m, mem, am, vget(v, PE::Index(i)), c, mem.objs[id as int].bytes, w);
    }
}

/// The element `i` of a place.
pub proof fn lemma_elem(m: MirCrate, e: EEnv, mem: Mem, am: AMap, q: PRes, pl: Pl, i: nat)
    requires lay_ok(m), prel(m, mem, am, q, pl), elem_pl(m, mem, pl, i) is Ok,
    ensures prel(m, mem, am, extend(q, PE::Index(i)), elem_pl(m, mem, pl, i)->Ok_0),
{
    match q { PRes::At(l) => { lemma_elem_at(m, mem, am, l, pl, i); }, PRes::Snap(v) => { lemma_elem_snap(m, mem, am, v, pl, i); } }
}

/// A region of no bytes holds its value anywhere.
pub proof fn lemma_snap_child(m: MirCrate, mem: Mem, am: AMap, v: Val, c: Rg, bs: Seq<AB>, w: Seq<bool>)
    requires regrep(m, mem, am, v, c, bs, w),
    ensures rg_size(m, c.ty, c.len) == Some(0nat) ==> regrep(m, mem, am, v, Rg { off: 0, id: 0, gd: seq![], ..c }, seq![], seq![]),
{
    if rg_size(m, c.ty, c.len) == Some(0nat) {
        assert(part(bs, c.off, 0) =~= seq![]);
        assert(wpart(w, c.off, 0) =~= seq![]);
        assert(part(seq![], 0, 0) =~= seq![]);
        assert(wpart(seq![], 0, 0) =~= seq![]);
    }
}

/// The offset `fld_pl` uses is the region's.
pub proof fn lemma_fld_off(m: MirCrate, mem: Mem, pl: Pl, i: nat, ft: Ty, r: Rg)
    requires fld_pl(m, mem, pl, i, ft) is Ok, r.ty == pl.ty, r.var == pl.var, r.len is None <==> pl.meta is None, pl.meta is Some ==> rigid(m, pl.ty)->Some_0 is Slice,
    ensures
        rg_step(m, r, PE::Field(i)) is Some, pl.meta is None,
        ({
            let c = rg_step(m, r, PE::Field(i))->Some_0;
            let o = (c.off - r.off) as nat;
            let p1 = match pl.var { Some(k) => guard(mem, pl.p, pl.ty, k), None => pl.p };
            c.off >= r.off && c.ty == ft && shift(mem, p1, o as int) == Ok::<PV, Er>(fld_pl(m, mem, pl, i, ft)->Ok_0.p)
                && fld_pl(m, mem, pl, i, ft)->Ok_0 == (Pl { p: fld_pl(m, mem, pl, i, ft)->Ok_0.p, meta: None, ty: ft, var: None })
        }),
{
    let l = layout(m, pl.ty)->Some_0;
    let fl = layout(m, ft)->Some_0;
    if unsz_lay(fl) { assert(dsz(m, mem, ft, None, tfuel(m)) is Err); }
    let os = rg_offs(m, r.ty, r.var)->Some_0;
    lemma_round1(off_at(os, i)->Some_0);
}

pub proof fn lemma_fld_at(m: MirCrate, mem: Mem, am: AMap, l: Loc, pl: Pl, i: nat, ft: Ty)
    requires lay_ok(m), prel(m, mem, am, PRes::At(l), pl), fld_pl(m, mem, pl, i, ft) is Ok, loc_at(m, am, l)->Some_0.id < mem.objs.len(),
    ensures prel(m, mem, am, extend(PRes::At(l), PE::Field(i)), fld_pl(m, mem, pl, i, ft)->Ok_0),
{
    let r = loc_at(m, am, l)->Some_0;
    lemma_at_step(m, mem, am, l, PE::Field(i));
    if r.ty != pl.ty { assert(rigid(m, pl.ty)->Some_0 is Slice); assert(false); }
    lemma_fld_off(m, mem, pl, i, ft, r);
    let c = rg_step(m, r, PE::Field(i))->Some_0;
    let pl2 = fld_pl(m, mem, pl, i, ft)->Ok_0;
    let p1 = match pl.var { Some(k) => guard(mem, pl.p, pl.ty, k), None => pl.p };
    assert(p1.addr == mem.objs[r.id as int].addr + r.off);
    assert(p1.prov == Some(Prov::Obj { id: r.id, since: None, gd: c.gd }));
    assert(pl2.p.addr == mem.objs[r.id as int].addr + c.off);
    assert(pl2.p == rg_pv(mem, c));
    assert(pl_as(m, c, pl2.ty, pl2.meta, pl2.var));
    assert(extend(PRes::At(l), PE::Field(i)) == PRes::At(Loc { root: l.root, path: l.path.push(PE::Field(i)) }));
}

pub proof fn lemma_fld_snap(m: MirCrate, mem: Mem, am: AMap, v: Val, pl: Pl, i: nat, ft: Ty)
    requires lay_ok(m), snap(m, mem, am, v, pl.ty, pl.p, pl.meta, pl.var), fld_pl(m, mem, pl, i, ft) is Ok,
    ensures snap(m, mem, am, vget(v, PE::Field(i)), ft, fld_pl(m, mem, pl, i, ft)->Ok_0.p, None, None),
{
    if pl.meta is Some { assert(rigid(m, pl.ty)->Some_0 is Slice); assert(false); }
    let n = szal(m, pl.ty)->Some_0.0;
    let r = snap_rg(mem, pl.ty, pl.p, pl.meta, pl.var, n);
    lemma_fld_off(m, mem, pl, i, ft, r);
    let c = rg_step(m, r, PE::Field(i))->Some_0;
    lemma_step_in(m, r, PE::Field(i));
    if n == 0 {
        lemma_down(m, mem, am, v, r, seq![], seq![], PE::Field(i));
        lemma_snap_child(m, mem, am, vget(v, PE::Field(i)), c, seq![], seq![]);
    } else {
        let id = pl.p.prov->Some_0->Obj_id;
        let w = omask(mem, id, pl.p.prov->Some_0->Obj_since->Some_0);
        lemma_down(m, mem, am, v, r, mem.objs[id as int].bytes, w, PE::Field(i));
        lemma_snap_child(m, mem, am, vget(v, PE::Field(i)), c, mem.objs[id as int].bytes, w);
    }
}

/// Field `i` of a place.
pub proof fn lemma_fld(m: MirCrate, e: EEnv, mem: Mem, am: AMap, q: PRes, pl: Pl, i: nat, ft: Ty)
    requires lay_ok(m), prel(m, mem, am, q, pl), fld_pl(m, mem, pl, i, ft) is Ok, q is At ==> loc_at(m, am, q->At_0)->Some_0.id < mem.objs.len(),
    ensures prel(m, mem, am, extend(q, PE::Field(i)), fld_pl(m, mem, pl, i, ft)->Ok_0),
{
    match q {
        PRes::At(l) => { lemma_fld_at(m, mem, am, l, pl, i, ft); },
        PRes::Snap(v) => {
            lemma_fld_snap(m, mem, am, v, pl, i, ft);
            if pl.meta is None { lemma_fld_off(m, mem, pl, i, ft, Rg { id: 0, off: 0, ty: pl.ty, len: None, var: pl.var, gd: seq![] }); } else { assert(false); }
        },
    }
}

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
