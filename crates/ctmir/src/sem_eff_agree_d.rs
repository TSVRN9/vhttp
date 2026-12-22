//! Fields and elements of a place, for the proof of `sem_eff_agree`.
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
    }
    let (bs, w) = if n == 0 { (seq![], seq![]) } else {
        let id = pl.p.prov->Some_0->Obj_id;
        (mem.objs[id as int].bytes, omask(mem, id, pl.p.prov->Some_0->Obj_since->Some_0))
    };
    lemma_down(m, mem, am, v, r, bs, w, PE::Index(i));
    lemma_snap_child(m, mem, am, vget(v, PE::Index(i)), c, bs, w);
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

} // verus!
