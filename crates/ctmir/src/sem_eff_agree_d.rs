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
        elem_pl(m, mem, pl, i)->Ok_0 == (Pl { p: PV { addr: pl.p.addr + i * elem(m, pl.ty)->Some_0.1, prov: pl.p.prov }, meta: None, ty: elem(m, pl.ty)->Some_0.0, var: None, bad: pl.bad }),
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

/// The bytes a shared reference shows, and which may be read: none for a value of no bytes.
pub open spec fn snap_mem(mem: Mem, p: PV, n: nat) -> (Seq<AB>, Seq<bool>) {
    if n == 0 { (seq![], seq![]) } else { (mem.objs[p.prov->Some_0->Obj_id as int].bytes, omask(mem, p.prov->Some_0->Obj_id, p.prov->Some_0->Obj_since->Some_0)) }
}

/// A shared pointer to `off` in its object.
pub open spec fn shr_at(mem: Mem, p: PV, off: nat) -> bool {
    p.prov matches Some(Prov::Obj { id, since: Some(t0), .. }) && id < mem.objs.len() && t0 <= mem.log.len() && p.addr == mem.objs[id as int].addr + off
}

/// `snap`, unfolded.
proof fn lemma_snap_open(m: MirCrate, mem: Mem, am: AMap, v: Val, ty: Ty, p: PV, meta: Option<PV>, var: Option<nat>, n: nat)
    requires snap(m, mem, am, v, ty, p, meta, var), rg_size(m, ty, match meta { Some(c) => Some(c.addr), None => None }) == Some(n),
    ensures
        regrep(m, mem, am, v, snap_rg(mem, ty, p, meta, var, n), snap_mem(mem, p, n).0, snap_mem(mem, p, n).1), snap_mem(mem, p, n).0.len() == snap_mem(mem, p, n).1.len(),
        n > 0 ==> shr_at(mem, p, snap_rg(mem, ty, p, meta, var, n).off), meta_ok(m, ty, v, meta),
{
    hide(regrep); hide(rg_size); hide(meta_ok);
}

/// The length of an array value.
proof fn lemma_reg_meta(m: MirCrate, mem: Mem, am: AMap, x: Val, c: Rg, bs: Seq<AB>, w: Seq<bool>)
    requires regrep(m, mem, am, x, c, bs, w), c.len is None, lay_ok(m),
    ensures meta_ok(m, c.ty, x, None),
{
    if arr_len(m, c.ty) is Some { assert(rigid(m, c.ty)->Some_0 is Array); assert(arr_ok(m, c.ty)); }
}

/// `snap` of a part of what `p` shows, from its region.
proof fn lemma_snap_close(m: MirCrate, mem: Mem, am: AMap, x: Val, c: Rg, p: PV, n: nat, p2: PV)
    requires
        regrep(m, mem, am, x, c, snap_mem(mem, p, n).0, snap_mem(mem, p, n).1), c.len is None, c.var is None, szal(m, c.ty) matches Some((z, _)) ==> z <= n,
        lay_ok(m),
        n > 0 ==> shr_at(mem, p2, c.off) && p2.prov->Some_0->Obj_id == p.prov->Some_0->Obj_id && p2.prov->Some_0->Obj_since == p.prov->Some_0->Obj_since,
    ensures snap(m, mem, am, x, c.ty, p2, None, None),
{
    hide(rep); hide(szal); hide(omask); hide(meta_ok); hide(lay_ok);
    let (bs, w) = snap_mem(mem, p, n);
    lemma_reg_meta(m, mem, am, x, c, bs, w);
    lemma_snap_child(m, mem, am, x, c, bs, w);
}

pub proof fn lemma_elem_snap(m: MirCrate, mem: Mem, am: AMap, v: Val, pl: Pl, i: nat)
    requires lay_ok(m), snap(m, mem, am, v, pl.ty, pl.p, pl.meta, pl.var), elem_pl(m, mem, pl, i) is Ok,
    ensures snap(m, mem, am, vget(v, PE::Index(i)), elem_pl(m, mem, pl, i)->Ok_0.ty, elem_pl(m, mem, pl, i)->Ok_0.p, None, None),
{
    hide(snap); hide(regrep); hide(snap_mem); hide(elem_pl); hide(rg_step);
    lemma_elem_size(m, mem, am, v, pl, i);
    let n = rg_size(m, pl.ty, match pl.meta { Some(c) => Some(c.addr), None => None })->Some_0;
    let r = snap_rg(mem, pl.ty, pl.p, pl.meta, pl.var, n);
    lemma_elem_step(m, mem, pl, i, r);
    lemma_snap_open(m, mem, am, v, pl.ty, pl.p, pl.meta, pl.var, n);
    let c = rg_step(m, r, PE::Index(i))->Some_0;
    let (bs, w) = snap_mem(mem, pl.p, n);
    lemma_down(m, mem, am, v, r, bs, w, PE::Index(i));
    lemma_step_in(m, r, PE::Index(i));
    if n > 0 { assert(shr_at(mem, elem_pl(m, mem, pl, i)->Ok_0.p, c.off)); }
    lemma_snap_close(m, mem, am, vget(v, PE::Index(i)), c, pl.p, n, elem_pl(m, mem, pl, i)->Ok_0.p);
}

/// A place with elements has a size and is in no variant, and its elements have one.
proof fn lemma_elem_size(m: MirCrate, mem: Mem, am: AMap, v: Val, pl: Pl, i: nat)
    requires lay_ok(m), elem_pl(m, mem, pl, i) is Ok, snap(m, mem, am, v, pl.ty, pl.p, pl.meta, pl.var),
    ensures
        rg_size(m, pl.ty, match pl.meta { Some(c) => Some(c.addr), None => None }) matches Some(n) && pl_as(m, snap_rg(mem, pl.ty, pl.p, pl.meta, pl.var, n), pl.ty, pl.meta, pl.var),
        pl.var is None,
{
    hide(rep);
    assert(rigid(m, pl.ty) is Some);
    if rigid(m, pl.ty)->Some_0 is Array { assert(arr_ok(m, pl.ty)); }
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
                && fld_pl(m, mem, pl, i, ft)->Ok_0 == (Pl { p: fld_pl(m, mem, pl, i, ft)->Ok_0.p, meta: None, ty: ft, var: None, bad: pl.bad })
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

/// A place with metadata has no field, and one with a field has a size.
proof fn lemma_fld_thin(m: MirCrate, mem: Mem, v: Val, pl: Pl, i: nat, ft: Ty)
    requires meta_ok(m, pl.ty, v, pl.meta), fld_pl(m, mem, pl, i, ft) is Ok,
    ensures pl.meta is None, szal(m, pl.ty) is Some,
{
    if pl.meta is Some { assert(rigid(m, pl.ty)->Some_0 is Slice); assert(false); }
}

/// The pointer to a field: in the same object, at the region's offset.
proof fn lemma_fld_ptr(mem: Mem, p: PV, ty: Ty, var: Option<nat>, off: nat, o: nat, p2: PV)
    requires shr_at(mem, p, off), shift(mem, match var { Some(k) => guard(mem, p, ty, k), None => p }, o as int) == Ok::<PV, Er>(p2),
    ensures shr_at(mem, p2, off + o), p2.prov->Some_0->Obj_id == p.prov->Some_0->Obj_id, p2.prov->Some_0->Obj_since == p.prov->Some_0->Obj_since,
{
}

pub proof fn lemma_fld_snap(m: MirCrate, mem: Mem, am: AMap, v: Val, pl: Pl, i: nat, ft: Ty)
    requires lay_ok(m), snap(m, mem, am, v, pl.ty, pl.p, pl.meta, pl.var), fld_pl(m, mem, pl, i, ft) is Ok,
    ensures snap(m, mem, am, vget(v, PE::Field(i)), ft, fld_pl(m, mem, pl, i, ft)->Ok_0.p, None, None),
{
    hide(regrep); hide(snap_mem); hide(fld_pl); hide(rg_step); hide(shr_at); hide(shift); hide(guard); hide(szal); hide(meta_ok); hide(snap); hide(is_enum); hide(lay_ok);
    assert(meta_ok(m, pl.ty, v, pl.meta)) by { reveal(snap); }
    lemma_fld_thin(m, mem, v, pl, i, ft);
    let n = szal(m, pl.ty)->Some_0.0;
    let r = snap_rg(mem, pl.ty, pl.p, pl.meta, pl.var, n);
    lemma_snap_open(m, mem, am, v, pl.ty, pl.p, pl.meta, pl.var, n);
    lemma_fld_off(m, mem, pl, i, ft, r);
    let c = rg_step(m, r, PE::Field(i))->Some_0;
    let (bs, w) = snap_mem(mem, pl.p, n);
    let p2 = fld_pl(m, mem, pl, i, ft)->Ok_0.p;
    lemma_down(m, mem, am, v, r, bs, w, PE::Field(i));
    assert(r.var is Some ==> is_enum(m, r.ty)) by { reveal(regrep); }
    lemma_step_in(m, r, PE::Field(i));
    if n > 0 { lemma_fld_ptr(mem, pl.p, pl.ty, pl.var, r.off, (c.off - r.off) as nat, p2); }
    lemma_snap_close(m, mem, am, vget(v, PE::Field(i)), c, pl.p, n, p2);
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
