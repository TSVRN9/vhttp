//! Frames and places, for the proof of `sem_eff_agree`: a frame of `sem` and the memory of a frame of `sem_eff`, and the
//! places the two name.
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{
    adt_row, extend, is_mut_ref, layout, load as vload, place_ty, places, pres_val, proj_step, rigid, root_val, strip_pat, tfuel, tys_along, vec_elem,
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

// ------------------------------------------------------------------ frames

/// The region `r` holds `v`, all of it claimed.
pub open spec fn cell(m: MirCrate, mem: Mem, am: AMap, v: Val, r: Rg) -> bool {
    r.var is None && r.id < mem.objs.len() && rg_size(m, r.ty, r.len) is Some
        && regrep(m, mem, am, v, r, mem.objs[r.id as int].bytes, yes(mem.objs[r.id as int].bytes.len()))
}

/// The region of a local.
pub open spec fn lrg(id: nat, t: Ty) -> Rg { Rg { id, off: 0, ty: t, len: None, var: None, gd: seq![] } }

/// Two regions that do not meet.
pub open spec fn far(m: MirCrate, a: Rg, c: Rg) -> bool { a.id != c.id || off_range(a.off, size0(m, a), c.off, size0(m, c)) }

/// Where the parts of the two frames are: the locals of the frame `f` of `sem_eff` are among the objects from `lo` on, its
/// slots are older, and no two roots meet.
pub open spec fn shape(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat) -> bool {
    &&& mem_ok(m, e, mem) && m.allocs@.len() <= lo
    &&& f.locs.len() == b.locals@.len() && fr.locals.len() == b.locals@.len() && am.locals.len() == b.locals@.len() && am.slots.len() == fr.slots.len()
    &&& forall|x: int| 0 <= x < f.locs.len() ==> lo <= #[trigger] f.locs[x] < mem.objs.len() && am.locals[x] == lrg(f.locs[x], b.locals@[x].ty)
    &&& forall|x: int, y: int| 0 <= x < y < f.locs.len() ==> #[trigger] f.locs[x] != #[trigger] f.locs[y]
    &&& forall|j: int| 0 <= j < am.slots.len() ==> ((#[trigger] am.slots[j]) matches Some(q) ==> q.id < lo)
    &&& forall|i: int, j: int| 0 <= i < j < am.slots.len() && (#[trigger] am.slots[i]) is Some && (#[trigger] am.slots[j]) is Some ==> far(m, am.slots[i]->Some_0, am.slots[j]->Some_0)
}

/// **`sem`'s frame `fr` is what memory holds.**
pub open spec fn frel(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat) -> bool {
    shape(m, e, mem, b, f, am, fr, lo) && forall|r: Root| (#[trigger] root_at(am, r)) matches Some(q) ==> cell(m, mem, am, root_val(fr, r)->Some_0, q)
}

pub proof fn lemma_roots_far(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, r: Root, s: Root)
    requires shape(m, e, mem, b, f, am, fr, lo), r != s, root_at(am, r) is Some, root_at(am, s) is Some,
    ensures far(m, root_at(am, r)->Some_0, root_at(am, s)->Some_0),
{
    match (r, s) {
        (Root::Local(x), Root::Local(y)) => { let (a, c) = (f.locs[x as int], f.locs[y as int]); if x < y {} else {} },
        (Root::Local(x), Root::Slot(j)) => { let a = f.locs[x as int]; let c = am.slots[j as int]; },
        (Root::Slot(j), Root::Local(x)) => { let a = f.locs[x as int]; let c = am.slots[j as int]; },
        (Root::Slot(i), Root::Slot(j)) => { let (a, c) = (am.slots[i as int], am.slots[j as int]); if i < j {} else {} },
    }
}

pub proof fn lemma_frel_ok(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat)
    requires frel(m, e, mem, b, f, am, fr, lo),
    ensures am_ok(mem, am), sized_mem(mem), forall|r: Root| (#[trigger] root_at(am, r)) is Some ==> root_val(fr, r) is Some,
{
    assert forall|r: Root| (#[trigger] root_at(am, r)) is Some implies root_val(fr, r) is Some by {}
}

// ------------------------------------------------------------------ what a shared reference shows

/// The region of `n` bytes at `p`, as a shared reference shows it.
pub open spec fn snap_rg(mem: Mem, ty: Ty, p: PV, meta: Option<PV>, var: Option<nat>, n: nat) -> Rg {
    Rg { id: 0, off: if n == 0 { 0 } else { (p.addr - mem.objs[p.prov->Some_0->Obj_id as int].addr) as nat }, ty, len: match meta { Some(c) => Some(c.addr), None => None }, var, gd: seq![] }
}

/// What may be read of object `id` through a reference made at `t0`.
pub open spec fn omask(mem: Mem, id: nat, t0: nat) -> Seq<bool> { mask(mem, id, 0, mem.objs[id as int].bytes.len(), t0) }

/// **The memory behind a shared reference holds the copy `sem` made.**
pub open spec fn snap(m: MirCrate, mem: Mem, am: AMap, v: Val, ty: Ty, p: PV, meta: Option<PV>, var: Option<nat>) -> bool {
    meta_ok(m, ty, v, meta) && (rg_size(m, ty, match meta { Some(c) => Some(c.addr), None => None }) matches Some(n) ==> if n == 0 {
        regrep(m, mem, am, v, snap_rg(mem, ty, p, meta, var, n), seq![], seq![])
    } else {
        p.prov matches Some(Prov::Obj { id, since: Some(t0), .. }) && id < mem.objs.len() && t0 <= mem.log.len() && mem.objs[id as int].addr <= p.addr
            && regrep(m, mem, am, v, snap_rg(mem, ty, p, meta, var, n), mem.objs[id as int].bytes, omask(mem, id, t0))
    })
}

/// A shared reference whose memory is there shows its value.
pub proof fn lemma_snap(m: MirCrate, mem: Mem, am: AMap, b: Box<Val>, t: Ty, q: Ty, bs: Seq<AB>, p: PV, d: Option<PV>)
    requires
        rep(m, mem, am, Val::Shr(b), t, bs, yes(bs.len())), pointee(m, t) == Some(q), split_ptr(bs) == Ok::<(PV, Option<PV>), Er>((p, d)), covers(m, mem, q, p, d),
        sized_mem(mem),
    ensures snap(m, mem, am, *b, q, p, d, None),
{
    lemma_yes(bs.len(), 0, 0);
    let n = rg_size(m, q, match d { Some(c) => Some(c.addr), None => None })->Some_0;
    if n == 0 {
        assert(part(seq![], 0, 0) =~= seq![]);
        assert(wpart(seq![], 0, 0) =~= seq![]);
    } else {
        lemma_dsz(m, mem, q, d);
        let id = p.prov->Some_0->Obj_id;
        let t0 = p.prov->Some_0->Obj_since->Some_0;
        let off = (p.addr - mem.objs[id as int].addr) as nat;
        assert(wpart(omask(mem, id, t0), off, n) =~= mask(mem, id, off, n, t0));
    }
}

/// The two ways to a size agree.
pub proof fn lemma_dsz(m: MirCrate, mem: Mem, q: Ty, d: Option<PV>)
    requires d matches Some(c) ==> rigid(m, q) is Some && rigid(m, q)->Some_0 is Slice,
    ensures dsz(m, mem, q, d, tfuel(m)) matches Ok((n, _)) ==> rg_size(m, q, match d { Some(c) => Some(c.addr), None => None }) == Some(n),
{
}

// ------------------------------------------------------------------ places

/// Type and metadata of a place at the region `r`: the region's own, or an array's seen as a slice.
pub open spec fn pl_as(m: MirCrate, r: Rg, ty: Ty, meta: Option<PV>, var: Option<nat>) -> bool { r.var == var && seen_at(m, Rg { var: None, ..r }, ty, meta) }

/// **The two name the same place.**
pub open spec fn prel(m: MirCrate, mem: Mem, am: AMap, q: PRes, pl: Pl) -> bool {
    match q {
        PRes::At(l) => loc_at(m, am, l) matches Some(r) && pl.p == rg_pv(mem, r) && pl_as(m, r, pl.ty, pl.meta, pl.var),
        PRes::Snap(v) => snap(m, mem, am, v, pl.ty, pl.p, pl.meta, pl.var),
    }
}

/// Guards that hold in memory, hold in the object's bytes.
pub proof fn lemma_gds(m: MirCrate, mem: Mem, r: Rg, n: nat)
    requires gd_ok(m, mem, rg_pv(mem, r)),
    ensures r.id < mem.objs.len(), mem.objs[r.id as int].live, gds(m, r, n, mem.objs[r.id as int].bytes),
{
    assert forall|i: int| n <= i < r.gd.len() implies gd_in(m, #[trigger] r.gd[i], mem.objs[r.id as int].bytes) by {
        let p = rg_pv(mem, r);
        assert(p.prov->Some_0->Obj_gd[i] == r.gd[i]);
        assert(gd1_ok(m, mem, r.id, r.gd[i]));
    }
}

/// **The value at a location whose guards hold is what its region holds.**
pub proof fn lemma_loc_val(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, l: Loc)
    requires
        frel(m, e, mem, b, f, am, fr, lo), lay_ok(m), loc_at(m, am, l) matches Some(r) && r.var is None && gd_ok(m, mem, rg_pv(mem, r)),
    ensures
        ({
            let r = loc_at(m, am, l)->Some_0;
            let bs = mem.objs[r.id as int].bytes;
            root_val(fr, l.root) is Some && vpath(root_val(fr, l.root)->Some_0, l.path) && vload(fr, l) is Some
                && regrep(m, mem, am, vload(fr, l)->Some_0, r, bs, yes(bs.len())) && r.id == root_at(am, l.root)->Some_0.id
        }),
{
    lemma_frel_ok(m, e, mem, b, f, am, fr, lo);
    let r0 = root_at(am, l.root)->Some_0;
    let r = loc_at(m, am, l)->Some_0;
    lemma_path_gd(m, r0, l.path, l.path.len());
    lemma_gds(m, mem, r, r0.gd.len());
    let bs = mem.objs[r.id as int].bytes;
    let v = root_val(fr, l.root)->Some_0;
    lemma_vpath_rep(m, mem, am, v, r0, bs, yes(bs.len()), l.path);
    lemma_read(m, mem, am, v, r0, bs, yes(bs.len()), l.path);
}

/// Bytes loaded from a region.
pub proof fn lemma_load_rg(m: MirCrate, mem: Mem, strict: bool, r: Rg, n: nat, al: nat)
    requires load(strict, mem, rg_pv(mem, r), n, al) is Ok, r.id < mem.objs.len(), r.off + n <= mem.objs[r.id as int].bytes.len(),
    ensures load(strict, mem, rg_pv(mem, r), n, al)->Ok_0 == part(mem.objs[r.id as int].bytes, r.off, n),
{
    if n == 0 { assert(part(mem.objs[r.id as int].bytes, r.off, 0) =~= seq![]); }
}

/// **What a load at a place gives holds the place's value.**
pub proof fn lemma_loaded(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, q: PRes, pl: Pl, n: nat, al: nat)
    requires
        frel(m, e, mem, b, f, am, fr, lo), lay_ok(m), e.strict, prel(m, mem, am, q, pl), pl.var is None, gd_ok(m, mem, pl.p), pres_val(fr, q) is Some,
        !(rigid(m, pl.ty) is Some && rigid(m, pl.ty)->Some_0 is Slice), szal(m, pl.ty) == Some((n, al)), load(true, mem, pl.p, n, al) is Ok,
    ensures rep(m, mem, am, pres_val(fr, q)->Some_0, pl.ty, load(true, mem, pl.p, n, al)->Ok_0, yes(n)), load(true, mem, pl.p, n, al)->Ok_0.len() == n,
{
    let bs = load(true, mem, pl.p, n, al)->Ok_0;
    match q {
        PRes::At(l) => {
            let r = loc_at(m, am, l)->Some_0;
            lemma_loc_val(m, e, mem, b, f, am, fr, lo, l);
            lemma_load_rg(m, mem, true, r, n, al);
            lemma_yes(mem.objs[r.id as int].bytes.len(), r.off, n);
        },
        PRes::Snap(v) => {
            if n == 0 {
                assert(part(seq![], 0, 0) =~= seq![]);
                assert(wpart(seq![], 0, 0) =~= yes(0));
            } else {
                let id = pl.p.prov->Some_0->Obj_id;
                let t0 = pl.p.prov->Some_0->Obj_since->Some_0;
                let off = (pl.p.addr - mem.objs[id as int].addr) as nat;
                assert(bs =~= part(mem.objs[id as int].bytes, off, n));
                assert forall|i: int| 0 <= i < n implies #[trigger] wpart(omask(mem, id, t0), off, n)[i] by {
                    assert(unwritten(mem.log, t0, id, off, n));
                    assert(unwritten(mem.log, t0, id, (off + i) as nat, 1));
                }
                assert(wpart(omask(mem, id, t0), off, n) =~= yes(n));
            }
        },
    }
}

/// **A typed read of a place gives its value.**
pub proof fn lemma_get(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, q: PRes, pl: Pl)
    requires
        frel(m, e, mem, b, f, am, fr, lo), lay_ok(m), e.strict, prel(m, mem, am, q, pl), pl.var is None, pres_val(fr, q) is Some, get(m, e, mem, pl) is Ok,
    ensures
        get(m, e, mem, pl)->Ok_0.ty == pl.ty,
        rep(m, mem, am, pres_val(fr, q)->Some_0, pl.ty, get(m, e, mem, pl)->Ok_0.bs, yes(get(m, e, mem, pl)->Ok_0.bs.len())),
{
    let (n, al) = szal(m, pl.ty)->Some_0;
    let bs = load(true, mem, pl.p, n, al)->Ok_0;
    lemma_loaded(m, e, mem, b, f, am, fr, lo, q, pl, n, al);
    lemma_norm_len(m, pl.ty, bs, tfuel(m));
    lemma_norm_rep(m, mem, am, pres_val(fr, q)->Some_0, pl.ty, bs, tfuel(m));
}

} // verus!
