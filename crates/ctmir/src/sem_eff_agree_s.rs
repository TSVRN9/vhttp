//! Statements, for the proof of `sem_eff_agree`: stores, and locals that come and go.
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{eval_place, eval_rv, exec_stmt, exec_stmts, layout, load as vload, pres_val, rigid, root_val, set_root, stmt_ok, store as vstore, tfuel};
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
use crate::sem_eff_agree_g::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_j::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_o::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_p::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_r::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_v::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_run::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::write_at;
#[allow(unused_imports)]
use ctcore::sem::{Frame, Loc, Root, Val};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ the relation where only some bytes are known

/// For each object, the bytes that are known to hold what `sem`'s frame says.
pub type Ws = spec_fn(nat) -> Seq<bool>;

pub open spec fn ws_ok(mem: Mem, w: Ws) -> bool { forall|id: nat| id < mem.objs.len() ==> (#[trigger] w(id)).len() == mem.objs[id as int].bytes.len() }

pub open spec fn all_yes(mem: Mem) -> Ws { |id: nat| yes(mem.objs[id as int].bytes.len()) }

pub open spec fn cellw(m: MirCrate, mem: Mem, am: AMap, v: Val, r: Rg, w: Ws) -> bool {
    r.var is None && r.id < mem.objs.len() && rg_size(m, r.ty, r.len) is Some && regrep(m, mem, am, v, r, mem.objs[r.id as int].bytes, w(r.id))
}

/// `frel`, of the bytes in `w` only.
pub open spec fn frelw(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, w: Ws) -> bool {
    shape(m, e, mem, b, f, am, fr, lo) && ws_ok(mem, w) && forall|r: Root| (#[trigger] root_at(am, r)) matches Some(q) ==> cellw(m, mem, am, root_val(fr, r)->Some_0, q, w)
}

pub proof fn lemma_all_yes(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat)
    ensures frel(m, e, mem, b, f, am, fr, lo) <==> frelw(m, e, mem, b, f, am, fr, lo, all_yes(mem)),
{
    let w = all_yes(mem);
    if frel(m, e, mem, b, f, am, fr, lo) {
        assert forall|r: Root| (#[trigger] root_at(am, r)) is Some implies cellw(m, mem, am, root_val(fr, r)->Some_0, root_at(am, r)->Some_0, w) by {
            assert(cell(m, mem, am, root_val(fr, r)->Some_0, root_at(am, r)->Some_0));
        }
    }
    if frelw(m, e, mem, b, f, am, fr, lo, w) {
        assert forall|r: Root| (#[trigger] root_at(am, r)) is Some implies cell(m, mem, am, root_val(fr, r)->Some_0, root_at(am, r)->Some_0) by {
            assert(cellw(m, mem, am, root_val(fr, r)->Some_0, root_at(am, r)->Some_0, w));
        }
    }
}

/// Of the region `q`, now `q2`, what `w2` knows, `w1` knew, and it has not changed.
pub open spec fn keeps(m: MirCrate, mem: Mem, mem2: Mem, q: Rg, q2: Rg, w1: Ws, w2: Ws) -> bool {
    let (a, c) = (mem.objs[q.id as int].bytes, mem2.objs[q2.id as int].bytes);
    q2.id < mem2.objs.len() && q.off + size0(m, q) <= c.len()
        && forall|i: int| q.off <= i < q.off + size0(m, q) ==> (#[trigger] w2(q2.id)[i] ==> w1(q.id)[i] && (c[i] is Un || c[i] == a[i]))
}

/// The same of one region.
proof fn lemma_later1(m: MirCrate, mem: Mem, mem2: Mem, am: AMap, am2: AMap, v: Val, q: Rg, q2: Rg, w1: Ws, w2: Ws)
    requires cellw(m, mem, am, v, q, w1), like(q, q2), grows(mem, mem2), am_grows(mem2, am, am2), am_ok(mem, am), sized_mem(mem), keeps(m, mem, mem2, q, q2, w1, w2),
        w1(q.id).len() == mem.objs[q.id as int].bytes.len(), w2(q2.id).len() == mem2.objs[q2.id as int].bytes.len(),
    ensures cellw(m, mem2, am2, v, q2, w2),
{
    let n = size0(m, q);
    let (a, c) = (mem.objs[q.id as int].bytes, mem2.objs[q2.id as int].bytes);
    assert(cov(part(a, q.off, n), wpart(w1(q.id), q.off, n), part(c, q.off, n), wpart(w2(q2.id), q.off, n)));
    lemma_rep_mono(m, mem, am, mem2, am2, v, q.ty, part(a, q.off, n), wpart(w1(q.id), q.off, n), part(c, q.off, n), wpart(w2(q2.id), q.off, n));
}

/// **What is still known after some steps.**
pub proof fn lemma_later(m: MirCrate, e: EEnv, mem: Mem, mem2: Mem, b: Body, f: EFr, f2: EFr, am: AMap, am2: AMap, fr: Frame, lo: nat, w1: Ws, w2: Ws)
    requires
        frelw(m, e, mem, b, f, am, fr, lo, w1), grows(mem, mem2), am_grows(mem2, am, am2), shape(m, e, mem2, b, f2, am2, fr, lo), ws_ok(mem2, w2),
        forall|r: Root| (#[trigger] root_at(am2, r)) is Some ==> root_at(am, r) is Some && keeps(m, mem, mem2, root_at(am, r)->Some_0, root_at(am2, r)->Some_0, w1, w2),
    ensures frelw(m, e, mem2, b, f2, am2, fr, lo, w2),
{
    assert forall|r: Root| (#[trigger] root_at(am2, r)) is Some implies cellw(m, mem2, am2, root_val(fr, r)->Some_0, root_at(am2, r)->Some_0, w2) by {
        let (q, q2) = (root_at(am, r)->Some_0, root_at(am2, r)->Some_0);
        assert(cellw(m, mem, am, root_val(fr, r)->Some_0, q, w1));
        assert(like(q, q2));
        assert(w1(q.id).len() == mem.objs[q.id as int].bytes.len() && w2(q2.id).len() == mem2.objs[q2.id as int].bytes.len());
        lemma_later1(m, mem, mem2, am, am2, root_val(fr, r)->Some_0, q, q2, w1, w2);
    }
}

/// **Writing `x` where the bytes hold it.**
pub proof fn lemma_put(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, w1: Ws, w2: Ws, l: Loc, x: Val)
    requires
        frelw(m, e, mem, b, f, am, fr, lo, w1), ws_ok(mem, w2), lay_ok(m),
        loc_at(m, am, l) matches Some(r) && r.var is None && gds(m, r, root_at(am, l.root)->Some_0.gd.len(), mem.objs[r.id as int].bytes)
            && regrep(m, mem, am, x, r, mem.objs[r.id as int].bytes, w2(r.id)) && more(w1(r.id), w2(r.id), r.off, size0(m, r))
            && forall|id: nat| id != r.id ==> #[trigger] w2(id) == w1(id),
        vpath(root_val(fr, l.root)->Some_0, l.path),
    ensures vstore(fr, l, x) is Some, frelw(m, e, mem, b, f, am, vstore(fr, l, x)->Some_0, lo, w2),
{
    let r = loc_at(m, am, l)->Some_0;
    let r0 = root_at(am, l.root)->Some_0;
    let v = root_val(fr, l.root)->Some_0;
    let bs = mem.objs[r.id as int].bytes;
    assert(cellw(m, mem, am, v, r0, w1));
    lemma_path_gd(m, r0, l.path, l.path.len());
    lemma_path_in(m, r0, l.path);
    assert(sized_mem(mem) && am_ok(mem, am)) by { lemma_frelw_ok(m, e, mem, b, f, am, fr, lo, w1); }
    lemma_fill(m, mem, am, v, r0, bs, w1(r.id), w2(r.id), l.path, x);
    let fr2 = vstore(fr, l, x)->Some_0;
    assert forall|s: Root| (#[trigger] root_at(am, s)) is Some implies cellw(m, mem, am, root_val(fr2, s)->Some_0, root_at(am, s)->Some_0, w2) by {
        let q = root_at(am, s)->Some_0;
        assert(cellw(m, mem, am, root_val(fr, s)->Some_0, q, w1));
        if s == l.root {} else {
            assert(root_val(fr2, s) == root_val(fr, s));
            if q.id == r.id {
                lemma_roots_far(m, e, mem, b, f, am, fr, lo, s, l.root);
                let n = size0(m, q);
                let c = part(bs, q.off, n);
                assert(cov(c, wpart(w1(q.id), q.off, n), c, wpart(w2(q.id), q.off, n)));
                lemma_grows_refl(mem);
                assert(am_grows(mem, am, am));
                lemma_rep_mono(m, mem, am, mem, am, root_val(fr, s)->Some_0, q.ty, c, wpart(w1(q.id), q.off, n), c, wpart(w2(q.id), q.off, n));
            }
        }
    }
}

pub proof fn lemma_frelw_ok(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, w: Ws)
    requires frelw(m, e, mem, b, f, am, fr, lo, w),
    ensures am_ok(mem, am), sized_mem(mem), am_grows(mem, am, am),
{
}

// ------------------------------------------------------------------ what a body may change

/// Byte `i` of object `id` is in the region `r`.
pub open spec fn within(m: MirCrate, r: Rg, id: nat, i: int) -> bool { r.id == id && r.off <= i < r.off + size0(m, r) }

pub open spec fn in_slot(m: MirCrate, rs: Seq<Option<Rg>>, id: nat, i: int) -> bool { exists|j: int| 0 <= j < rs.len() && (#[trigger] rs[j]) is Some && within(m, rs[j]->Some_0, id, i) }

/// From `mem` to `mem2`, the objects before `lo` changed only in the slots `rs`.
pub open spec fn foot(m: MirCrate, mem: Mem, mem2: Mem, rs: Seq<Option<Rg>>, lo: nat) -> bool {
    &&& lo <= mem.objs.len() && grows(mem, mem2)
    &&& forall|id: nat| id < lo ==> (#[trigger] mem2.objs[id as int]).live == mem.objs[id as int].live
    &&& forall|id: nat, i: int| id < lo && 0 <= i < mem.objs[id as int].bytes.len() && !in_slot(m, rs, id, i)
        ==> #[trigger] mem2.objs[id as int].bytes[i] == mem.objs[id as int].bytes[i]
}

pub proof fn lemma_foot_trans(m: MirCrate, a: Mem, b: Mem, c: Mem, rs: Seq<Option<Rg>>, lo: nat)
    requires foot(m, a, b, rs, lo), foot(m, b, c, rs, lo),
    ensures foot(m, a, c, rs, lo),
{
    lemma_grows_trans(a, b, c);
    assert forall|id: nat| id < lo implies (#[trigger] c.objs[id as int]).live == a.objs[id as int].live by { assert(b.objs[id as int].live == a.objs[id as int].live); }
    assert forall|id: nat, i: int| id < lo && 0 <= i < a.objs[id as int].bytes.len() && !in_slot(m, rs, id, i) implies #[trigger] c.objs[id as int].bytes[i] == a.objs[id as int].bytes[i] by {
        assert(obj_grows(a.objs[id as int], b.objs[id as int], b.log, a.log.len(), id));
        assert(b.objs[id as int].bytes[i] == a.objs[id as int].bytes[i]);
    }
}

/// Everything outside `n` bytes of object `id` from `off` is as it was.
pub open spec fn wrote(mem: Mem, mem2: Mem, id: nat, off: nat, bs: Seq<AB>) -> bool {
    &&& id < mem.objs.len() && off + bs.len() <= mem.objs[id as int].bytes.len() && grows(mem, mem2)
    &&& mem2.objs == mem.objs.update(id as int, Obj { bytes: over(mem.objs[id as int].bytes, off, bs), ..mem.objs[id as int] })
}

/// A store through a pointer into object `id`.
pub proof fn lemma_store(m: MirCrate, e: EEnv, mem: Mem, p: PV, bs: Seq<AB>, al: nat, id: nat, off: nat)
    requires
        store(true, mem, p, bs, al) is Ok, p.prov matches Some(Prov::Obj { id: i, .. }) && i == id, id < mem.objs.len(), p.addr == mem.objs[id as int].addr + off, mem_ok(m, e, mem),
        off + bs.len() <= mem.objs[id as int].bytes.len(), const_mem(m),
    ensures wrote(mem, store(true, mem, p, bs, al)->Ok_0, id, off, bs), mem_ok(m, e, store(true, mem, p, bs, al)->Ok_0),
{
    let mem2 = store(true, mem, p, bs, al)->Ok_0;
    let o = mem.objs[id as int];
    if bs.len() == 0 {
        lemma_grows_refl(mem);
        assert(over(o.bytes, off, bs) =~= o.bytes);
        assert(mem2.objs =~= mem.objs.update(id as int, Obj { bytes: over(o.bytes, off, bs), ..o }));
    } else {
        assert(o.wr);
        if id < m.allocs@.len() { assert(o == glob_obj(m, e, id)); assert(false); }
        let t = mem.log.len();
        assert forall|k: int| 0 <= k < mem.objs.len() implies obj_grows(#[trigger] mem.objs[k], mem2.objs[k], mem2.log, t, k as nat) by {
            if k == id {
                assert forall|i: int| 0 <= i < o.bytes.len() implies #[trigger] mem2.objs[k].bytes[i] == o.bytes[i] || !unwritten(mem2.log, t, k as nat, i as nat, 1) by {
                    if off <= i < off + bs.len() { assert(mem2.log[t as int] == (Wr { id, off, n: bs.len() })); }
                }
            }
        }
    }
}

/// All bytes but `n` of object `id` from `off`.
pub open spec fn but(mem: Mem, id: nat, off: nat, n: nat) -> Ws { |k: nat| Seq::new(mem.objs[k as int].bytes.len(), |i: int| !(k == id && off <= i < off + n)) }

/// After a write, all else is as it was.
pub proof fn lemma_wrote(m: MirCrate, e: EEnv, mem: Mem, mem2: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, id: nat, off: nat, bs: Seq<AB>)
    requires frel(m, e, mem, b, f, am, fr, lo), wrote(mem, mem2, id, off, bs), mem_ok(m, e, mem2),
    ensures frelw(m, e, mem2, b, f, am, fr, lo, but(mem2, id, off, bs.len())), am_grows(mem2, am, am),
{
    let w1 = but(mem2, id, off, bs.len());
    lemma_all_yes(m, e, mem, b, f, am, fr, lo);
    assert(shape(m, e, mem2, b, f, am, fr, lo));
    assert(am_grows(mem2, am, am)) by { lemma_frel_ok(m, e, mem, b, f, am, fr, lo); }
    assert forall|s: Root| (#[trigger] root_at(am, s)) is Some implies keeps(m, mem, mem2, root_at(am, s)->Some_0, root_at(am, s)->Some_0, all_yes(mem), w1) by {
        assert(cell(m, mem, am, root_val(fr, s)->Some_0, root_at(am, s)->Some_0));
    }
    lemma_later(m, e, mem, mem2, b, f, f, am, am, fr, lo, all_yes(mem), w1);
}

/// The write stays in the slots and the frame's own locals.
pub proof fn lemma_wrote_foot(m: MirCrate, e: EEnv, mem: Mem, mem2: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, l: Loc, bs: Seq<AB>)
    requires
        frel(m, e, mem, b, f, am, fr, lo), lay_ok(m), lo <= mem.objs.len(), loc_at(m, am, l) matches Some(r) && wrote(mem, mem2, r.id, r.off, bs) && bs.len() == size0(m, r),
    ensures foot(m, mem, mem2, am.slots, lo),
{
    let r = loc_at(m, am, l)->Some_0;
    let r0 = root_at(am, l.root)->Some_0;
    let n = bs.len();
    assert(cell(m, mem, am, root_val(fr, l.root)->Some_0, r0));
    lemma_path_in(m, r0, l.path);
    assert forall|id: nat, i: int| id < lo && 0 <= i < mem.objs[id as int].bytes.len() && !in_slot(m, am.slots, id, i)
        implies #[trigger] mem2.objs[id as int].bytes[i] == mem.objs[id as int].bytes[i] by {
        if id == r.id && r.off <= i < r.off + n {
            match l.root { Root::Local(k) => { assert(f.locs[k as int] >= lo); }, Root::Slot(j) => { assert(within(m, am.slots[j as int]->Some_0, id, i)); } }
        }
    }
}

/// **The store of `x` at a place, and `sem`'s.**
pub proof fn lemma_set(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, l: Loc, pl: Pl, x: Val, bs: Seq<AB>)
    requires
        ctx(m, e, mem, b, f, am, fr, lo), lo <= mem.objs.len(), prel(m, mem, am, PRes::At(l), pl), pl.var is None, rep(m, mem, am, x, pl.ty, bs, yes(bs.len())), set(m, e, mem, pl, bs) is Ok,
    ensures
        vstore(fr, l, x) is Some, ctx(m, e, set(m, e, mem, pl, bs)->Ok_0, b, f, am, vstore(fr, l, x)->Some_0, lo), foot(m, mem, set(m, e, mem, pl, bs)->Ok_0, am.slots, lo),
{
    hide(frel); hide(frelw); hide(shape); hide(lay_ok); hide(rep); hide(store); hide(gd_ok); hide(grows); hide(foot); hide(mem_ok); hide(const_mem); hide(gds);
    let mem2 = set(m, e, mem, pl, bs)->Ok_0;
    let r = loc_at(m, am, l)->Some_0;
    let r0 = root_at(am, l.root)->Some_0;
    let n = bs.len();
    let (_, al) = szal(m, pl.ty)->Some_0;
    assert(mem_ok(m, e, mem)) by { reveal(frel); reveal(shape); }
    lemma_frel_ok(m, e, mem, b, f, am, fr, lo);
    lemma_loc_val(m, e, mem, b, f, am, fr, lo, l);
    assert(r.id < mem.objs.len());
    lemma_store(m, e, mem, pl.p, bs, al, r.id, r.off);
    assert(rg_pv(mem2, r) == rg_pv(mem, r));
    lemma_gds(m, mem2, r, r0.gd.len());
    lemma_wrote(m, e, mem, mem2, b, f, am, fr, lo, r.id, r.off, bs);
    lemma_wrote_foot(m, e, mem, mem2, b, f, am, fr, lo, l, bs);
    let b1 = mem.objs[r.id as int].bytes;
    let b2 = mem2.objs[r.id as int].bytes;
    let w1 = but(mem2, r.id, r.off, n);
    let w2 = all_yes(mem2);
    lemma_over(b1, r.off, bs, r.off, n);
    lemma_part_all(bs);
    lemma_yes(b2.len(), r.off, n);
    assert(cov(bs, yes(n), bs, yes(n)));
    lemma_rep_mono(m, mem, am, mem2, am, x, pl.ty, bs, yes(n), bs, yes(n));
    assert(regrep(m, mem2, am, x, r, b2, w2(r.id)));
    assert forall|id: nat| id != r.id implies #[trigger] w2(id) == w1(id) by { assert(w2(id) =~= w1(id)); }
    lemma_put(m, e, mem2, b, f, am, fr, lo, w1, w2, l, x);
    lemma_all_yes(m, e, mem2, b, f, am, vstore(fr, l, x)->Some_0, lo);
}

// ------------------------------------------------------------------ storage

/// `StorageDead`, and the first half of `StorageLive`.
pub proof fn lemma_kill(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, x: nat)
    requires ctx(m, e, mem, b, f, am, fr, lo), lo <= mem.objs.len(), x < f.locs.len(),
    ensures
        ctx(m, e, kill(mem, f.locs[x as int]), b, f, am, fr, lo), foot(m, mem, kill(mem, f.locs[x as int]), am.slots, lo), grows(mem, kill(mem, f.locs[x as int])),
{
    let id = f.locs[x as int];
    let mem2 = kill(mem, id);
    assert(shape(m, e, mem2, b, f, am, fr, lo));
    lemma_all_yes(m, e, mem, b, f, am, fr, lo);
    lemma_frel_ok(m, e, mem, b, f, am, fr, lo);
    assert(am_grows(mem2, am, am));
    assert forall|s: Root| (#[trigger] root_at(am, s)) is Some implies keeps(m, mem, mem2, root_at(am, s)->Some_0, root_at(am, s)->Some_0, all_yes(mem), all_yes(mem2)) by {
        assert(cell(m, mem, am, root_val(fr, s)->Some_0, root_at(am, s)->Some_0));
    }
    lemma_later(m, e, mem, mem2, b, f, f, am, am, fr, lo, all_yes(mem), all_yes(mem2));
    lemma_all_yes(m, e, mem2, b, f, am, fr, lo);
}

/// `StorageLive`: the local's bytes are new, its value in `sem` is the old one.
pub proof fn lemma_live(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, x: nat) -> (am2: AMap)
    requires ctx(m, e, mem, b, f, am, fr, lo), lo <= mem.objs.len(), live(m, e, b, mem, f, x) is Ok,
    ensures
        ({
            let (mem2, f2) = live(m, e, b, mem, f, x)->Ok_0;
            ctx(m, e, mem2, b, f2, am2, fr, lo) && foot(m, mem, mem2, am.slots, lo) && am2.slots == am.slots && f2 == (EFr { locs: f2.locs, ..f })
        }),
{
    let (mem2, f2) = live(m, e, b, mem, f, x)->Ok_0;
    let old = f.locs[x as int];
    let id = mem.objs.len();
    let m0 = kill(mem, old);
    let t = b.locals@[x as int].ty;
    let am2 = AMap { locals: am.locals.update(x as int, lrg(id, t)), slots: am.slots };
    lemma_kill(m, e, mem, b, f, am, fr, lo, x);
    let mk = Mem { objs: m0.objs, log: mem.log, maps: mem.maps };
    assert(mem2.objs.len() == id + 1 && mem2.log == mem.log);
    assert forall|k: int| 0 <= k < id implies #[trigger] mem2.objs[k] == m0.objs[k] by {}
    lemma_grows_push(m0, mem2);
    lemma_grows_trans(mem, m0, mem2);
    assert(shape(m, e, mem2, b, f2, am2, fr, lo));
    assert(am_grows(mem2, am, am2)) by { lemma_frel_ok(m, e, mem, b, f, am, fr, lo); }
    lemma_all_yes(m, e, mem, b, f, am, fr, lo);
    assert forall|s: Root| (#[trigger] root_at(am2, s)) is Some implies root_at(am, s) is Some && keeps(m, mem, mem2, root_at(am, s)->Some_0, root_at(am2, s)->Some_0, all_yes(mem), all_yes(mem2)) by {
        assert(root_at(am, s) is Some);
        assert(cell(m, mem, am, root_val(fr, s)->Some_0, root_at(am, s)->Some_0));
    }
    lemma_later(m, e, mem, mem2, b, f, f2, am, am2, fr, lo, all_yes(mem), all_yes(mem2));
    lemma_all_yes(m, e, mem2, b, f2, am2, fr, lo);
    am2
}

/// New objects change nothing.
pub proof fn lemma_grows_push(a: Mem, c: Mem)
    requires a.log == c.log, a.objs.len() <= c.objs.len(), forall|k: int| 0 <= k < a.objs.len() ==> #[trigger] c.objs[k] == a.objs[k],
    ensures grows(a, c),
{
}

// ------------------------------------------------------------------ statements

/// What the steps of one activation keep of its `EFr`.
pub open spec fn same_act(f: EFr, f2: EFr) -> bool { f2 == (EFr { locs: f2.locs, bb: f2.bb, ..f }) }

/// **One statement.**
pub proof fn lemma_stmt(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, s: Statement) -> (am2: AMap)
    requires
        ctx(m, e, mem, b, f, am, fr, lo), lo <= mem.objs.len(), stmt_ok(m, b, s), plain_stmt(m, b, s), exec_stmt(m, b, fr, s) is Some, stmt(m, e, b, mem, f, s.kind) is Ok,
    ensures
        ({
            let (mem2, f2) = stmt(m, e, b, mem, f, s.kind)->Ok_0;
            ctx(m, e, mem2, b, f2, am2, exec_stmt(m, b, fr, s)->Some_0.0, lo) && foot(m, mem, mem2, am.slots, lo) && am2.slots == am.slots && same_act(f, f2)
        }),
{
    hide(rval); hide(eval_rv); hide(place); hide(eval_place); hide(frel); hide(lay_ok); hide(rep); hide(set); hide(foot);
    reveal(exec_stmt);
    lemma_foot_refl(m, mem, am.slots, lo);
    match s.kind {
        StatementKind::Assign(p, rv) => {
            let pl = place(m, e, b, mem, f, p)->Ok_0;
            let l = eval_place(fr, p)->Some_0.0->At_0;
            let bs = rval(m, e, b, mem, f, rv, pl.ty)->Ok_0;
            lemma_place(m, e, mem, b, f, am, fr, lo, p);
            lemma_rval(m, e, mem, b, f, am, fr, lo, rv, pl.ty);
            lemma_set(m, e, mem, b, f, am, fr, lo, l, pl, eval_rv(m, b, fr, rv)->Some_0.0, bs);
            am
        },
        StatementKind::StorageLive(x) => lemma_live(m, e, mem, b, f, am, fr, lo, x as nat),
        StatementKind::StorageDead(x) => { lemma_kill(m, e, mem, b, f, am, fr, lo, x as nat); am },
        _ => am,
    }
}

pub proof fn lemma_foot_refl(m: MirCrate, mem: Mem, rs: Seq<Option<Rg>>, lo: nat)
    ensures lo <= mem.objs.len() ==> foot(m, mem, mem, rs, lo),
{
    lemma_grows_refl(mem);
}

/// **The statements of a block.**
pub proof fn lemma_stmts(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, ss: Seq<Statement>, n: nat) -> (am2: AMap)
    requires
        ctx(m, e, mem, b, f, am, fr, lo), lo <= mem.objs.len(), forall|i: int| 0 <= i < ss.len() ==> stmt_ok(m, b, #[trigger] ss[i]) && plain_stmt(m, b, ss[i]),
        exec_stmts(m, b, fr, ss, n) is Some, stmts(m, e, b, mem, f, ss, n) is Ok,
    ensures
        ({
            let (mem2, f2) = stmts(m, e, b, mem, f, ss, n)->Ok_0;
            ctx(m, e, mem2, b, f2, am2, exec_stmts(m, b, fr, ss, n)->Some_0.0, lo) && foot(m, mem, mem2, am.slots, lo) && am2.slots == am.slots && same_act(f, f2)
        }),
    decreases n,
{
    hide(frel); hide(lay_ok); hide(stmt); hide(foot); hide(stmt_ok); hide(plain_stmt);
    lemma_foot_refl(m, mem, am.slots, lo);
    if n == 0 { am } else {
        let a1 = lemma_stmts(m, e, mem, b, f, am, fr, lo, ss, (n - 1) as nat);
        let (m1, f1) = stmts(m, e, b, mem, f, ss, (n - 1) as nat)->Ok_0;
        let fr1 = exec_stmts(m, b, fr, ss, (n - 1) as nat)->Some_0.0;
        assert(lo <= m1.objs.len()) by { reveal(foot); }
        let a2 = lemma_stmt(m, e, m1, b, f1, a1, fr1, lo, ss[n - 1]);
        lemma_foot_trans(m, mem, m1, stmt(m, e, b, m1, f1, ss[n - 1].kind)->Ok_0.0, am.slots, lo);
        a2
    }
}

} // verus!
