//! **What a statement and a write keep of memory**: an object stays where it is, of its size and kind; a dead one stays dead; one that may not be written
//! keeps its bytes. For `sem_eff_room`.
#[allow(unused_imports)]
use crate::mir::*;
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[allow(unused_imports)]
use crate::sem_eff_leaf::*;
#[allow(unused_imports)]
use crate::sem_eff_run::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_sys::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
use vstd::prelude::*;

verus! {

/// `c` is `a` later.
pub open spec fn obj_kept(a: Obj, c: Obj) -> bool { c == Obj { live: c.live, bytes: c.bytes, ..a } && (c.live ==> a.live) && (!a.wr ==> c.bytes == a.bytes) }

/// Live objects lie where they can, and apart.
pub open spec fn all_apart(mem: Mem) -> bool {
    forall|k: int| 0 <= k < mem.objs.len() && (#[trigger] mem.objs[k]).live ==>
        room(Mem { objs: mem.objs.update(k, Obj { live: false, ..mem.objs[k] }), ..mem }, mem.objs[k].addr, mem.objs[k].size, mem.objs[k].align)
}

/// Every object has as many bytes as its size, and `all_apart`.
pub open spec fn well(mem: Mem) -> bool { all_apart(mem) && forall|k: int| 0 <= k < mem.objs.len() ==> (#[trigger] mem.objs[k]).bytes.len() == mem.objs[k].size }

/// From `a` to `c`, some steps later. Of the first `z` objects, which were there before the call, only blocks of the heap died. No global is new.
#[verifier::opaque]
pub open spec fn kept(z: nat, a: Mem, c: Mem) -> bool {
    &&& a.objs.len() <= c.objs.len()
    &&& forall|k: int| 0 <= k < a.objs.len() ==> obj_kept(#[trigger] a.objs[k], c.objs[k])
    &&& forall|k: int| 0 <= k < a.objs.len() && k < z && (#[trigger] a.objs[k]).live && !(a.objs[k].kind is Heap) ==> c.objs[k].live
    &&& well(a) ==> well(c)
    &&& forall|k: int| a.objs.len() <= k < c.objs.len() ==> !((#[trigger] c.objs[k]).kind is Global)
}

pub open spec fn kept_r(z: nat, a: Mem, r: Result<Mem, Er>) -> bool { r matches Ok(c) ==> kept(z, a, c) }

pub open spec fn kept_2<T>(z: nat, a: Mem, r: Result<(Mem, T), Er>) -> bool { r matches Ok((c, _)) ==> kept(z, a, c) }

// ------------------------------------------------------------------ the ways memory changes

pub proof fn lemma_refl(z: nat, a: Mem)
    ensures kept(z, a, a),
{
    reveal(kept);
}

pub proof fn lemma_kept_trans(z: nat, a: Mem, b: Mem, c: Mem)
    requires kept(z, a, b), kept(z, b, c),
    ensures kept(z, a, c),
{
    reveal(kept);
    assert forall|k: int| 0 <= k < a.objs.len() implies obj_kept(#[trigger] a.objs[k], c.objs[k]) && (k < z && a.objs[k].live && !(a.objs[k].kind is Heap) ==> c.objs[k].live) by {
        assert(obj_kept(a.objs[k], b.objs[k]) && obj_kept(b.objs[k], c.objs[k]));
    }
    assert forall|k: int| a.objs.len() <= k < c.objs.len() implies !((#[trigger] c.objs[k]).kind is Global) by { if k < b.objs.len() { assert(obj_kept(b.objs[k], c.objs[k])); } }
}

/// Bytes changed, or an object died; or only the log or the list of areas did.
proof fn lemma_same_place(z: nat, a: Mem, c: Mem)
    requires
        a.objs.len() == c.objs.len(),
        forall|k: int| 0 <= k < a.objs.len() ==> obj_kept(#[trigger] a.objs[k], c.objs[k]) && c.objs[k].bytes.len() == a.objs[k].bytes.len()
            && (k < z && a.objs[k].live && !(a.objs[k].kind is Heap) ==> c.objs[k].live),
    ensures kept(z, a, c),
{
    reveal(kept);
    if well(a) {
        assert forall|k: int| 0 <= k < c.objs.len() implies (#[trigger] c.objs[k]).bytes.len() == c.objs[k].size by { assert(obj_kept(a.objs[k], c.objs[k])); }
        assert forall|k: int| 0 <= k < c.objs.len() && (#[trigger] c.objs[k]).live implies
            room(Mem { objs: c.objs.update(k, Obj { live: false, ..c.objs[k] }), ..c }, c.objs[k].addr, c.objs[k].size, c.objs[k].align) by {
            let (u, v) = (a.objs.update(k, Obj { live: false, ..a.objs[k] }), c.objs.update(k, Obj { live: false, ..c.objs[k] }));
            assert(obj_kept(a.objs[k], c.objs[k]) && a.objs[k].live);
            assert forall|q: int| 0 <= q < v.len() && (#[trigger] v[q]).live && v[q].size > 0 && c.objs[k].size > 0
                implies crate::sem_heap::apart(c.objs[k].addr, c.objs[k].size, v[q].addr, v[q].size) by {
                assert(q != k);
                assert(obj_kept(a.objs[q], c.objs[q]));
                assert(u[q].live);
            }
        }
    }
}

pub proof fn lemma_put(z: nat, mem: Mem, id: nat, off: nat, bs: Seq<AB>)
    requires id < mem.objs.len(), mem.objs[id as int].wr,
    ensures kept(z, mem, put_bytes(mem, id, off, bs)),
{
    lemma_same_place(z, mem, put_bytes(mem, id, off, bs));
}

/// The object is no local or global from before the call.
pub open spec fn may_die(z: nat, mem: Mem, id: nat) -> bool { id < z && id < mem.objs.len() ==> mem.objs[id as int].kind is Heap }

/// The locals of a frame are objects of the run.
#[verifier::opaque]
pub open spec fn own_locs(z: nat, ls: Seq<nat>) -> bool { forall|i: int| 0 <= i < ls.len() ==> #[trigger] ls[i] >= z }

pub proof fn lemma_kill(z: nat, mem: Mem, id: nat)
    requires may_die(z, mem, id),
    ensures kept(z, mem, kill(mem, id)),
{
    lemma_same_place(z, mem, kill(mem, id));
}

/// A new object, which has room if it is live.
pub proof fn lemma_push(z: nat, mem: Mem, o: Obj)
    requires o.live ==> room(mem, o.addr, o.size, o.align), o.bytes.len() == o.size, !(o.kind is Global),
    ensures kept(z, mem, Mem { objs: mem.objs.push(o), ..mem }),
{
    reveal(kept);
    let c = Mem { objs: mem.objs.push(o), ..mem };
    let n = mem.objs.len() as int;
    if well(mem) {
        assert forall|k: int| 0 <= k < c.objs.len() && (#[trigger] c.objs[k]).live implies
            room(Mem { objs: c.objs.update(k, Obj { live: false, ..c.objs[k] }), ..c }, c.objs[k].addr, c.objs[k].size, c.objs[k].align) by {
            let v = c.objs.update(k, Obj { live: false, ..c.objs[k] });
            if k < n { assert(mem.objs[k].live); }
            assert forall|q: int| 0 <= q < v.len() && (#[trigger] v[q]).live && v[q].size > 0 && c.objs[k].size > 0
                implies crate::sem_heap::apart(c.objs[k].addr, c.objs[k].size, v[q].addr, v[q].size) by {
                assert(q != k);
                if k == n { assert(mem.objs[q].live); } else if q == n { assert(mem.objs[k].live); } else {
                    assert(mem.objs.update(k, Obj { live: false, ..mem.objs[k] })[q].live);
                }
            }
        }
    }
}

pub proof fn lemma_new(z: nat, mem: Mem, a: Option<nat>, n: nat, al: nat, kind: OKind, bs: Seq<AB>)
    requires !(kind is Global),
    ensures new_obj(mem, a, n, al, kind, bs) matches Ok((_, m1)) ==> kept(z, mem, m1),
{
    if let (Some(a), Ok(_)) = (a, new_obj(mem, a, n, al, kind, bs)) { lemma_push(z, mem, Obj { addr: a, size: n, align: al, live: true, kind, wr: true, bytes: bs }); }
}

pub proof fn lemma_store(z: nat, strict: bool, mem: Mem, p: PV, bs: Seq<AB>, al: nat)
    ensures kept_r(z, mem, store(strict, mem, p, bs, al)),
{
    lemma_refl(z, mem);
    if let Some((id, off)) = target(mem, p, bs.len()) { if mem.objs[id as int].wr { lemma_put(z, mem, id, off, bs); } }
}

pub proof fn lemma_set(z: nat, m: MirCrate, e: EEnv, mem: Mem, pl: Pl, bs: Seq<AB>)
    ensures kept_r(z, mem, set(m, e, mem, pl, bs)),
{
    if let Some((n, al)) = szal(m, pl.ty) { lemma_store(z, e.strict, mem, pl.p, bs, al); }
}

// ------------------------------------------------------------------ leaves

pub proof fn lemma_copy(z: nat, m: MirCrate, e: EEnv, mem: Mem, t: Ty, p: PV, q: PV, n: nat, a: bool)
    ensures kept_r(z, mem, copy_mem(m, e, mem, t, p, q, n, a)),
{
    if let Some((sz, al)) = szal(m, t) { if let Ok(bs) = load(e.strict, mem, p, n * sz, al) { lemma_store(z, e.strict, mem, q, bs, al); } }
}

// ------------------------------------------------------------------ statements

proof fn lemma_live(z: nat, m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, x: nat)
    requires own_locs(z, f.locs), z <= mem.objs.len(),
    ensures kept_2(z, mem, live(m, e, b, mem, f, x)), live(m, e, b, mem, f, x) matches Ok((_, g)) ==> own_locs(z, g.locs),
{
    reveal(own_locs);
    if x < f.locs.len() && x < b.locals@.len() {
        if let Some((sz, al)) = szal(m, b.locals@[x as int].ty) {
            let m0 = kill(mem, f.locs[x as int]);
            let r = new_obj(m0, (e.stack)(mshape(m0), sz, al), sz, al, OKind::Stack, blank(sz));
            lemma_kill(z, mem, f.locs[x as int]);
            lemma_new(z, m0, (e.stack)(mshape(m0), sz, al), sz, al, OKind::Stack, blank(sz));
            if let Ok((_, m1)) = r { lemma_kept_trans(z, mem, m0, m1); }
        }
    }
}

proof fn lemma_set_discr(z: nat, m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, p: Place, k: nat)
    ensures kept_r(z, mem, set_discr(m, e, b, mem, f, p, k)),
{
    assert forall|pl: Pl, bs: Seq<AB>| kept_r(z, mem, #[trigger] set(m, e, mem, pl, bs)) by { lemma_set(z, m, e, mem, pl, bs); }
}

proof fn lemma_copy_no(z: nat, m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, c: CopyNonOverlapping)
    ensures kept_r(z, mem, copy_no(m, e, b, mem, f, c)),
{
    assert forall|t: Ty, p: PV, q: PV, n: nat| kept_r(z, mem, #[trigger] copy_mem(m, e, mem, t, p, q, n, true)) by { lemma_copy(z, m, e, mem, t, p, q, n, true); }
}

proof fn lemma_assign(z: nat, m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, p: Place, rv: Rvalue)
    ensures kept_r(z, mem, assign(m, e, b, mem, f, p, rv)),
{
    if let Ok(pl) = place(m, e, b, mem, f, p) { if let Ok(bs) = rval(m, e, b, mem, f, rv, pl.ty) { lemma_set(z, m, e, mem, pl, bs); } }
}

pub proof fn lemma_stmt(z: nat, m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, s: StatementKind)
    requires own_locs(z, f.locs), z <= mem.objs.len(),
    ensures kept_2(z, mem, stmt(m, e, b, mem, f, s)), stmt(m, e, b, mem, f, s) matches Ok((_, g)) ==> own_locs(z, g.locs),
{
    hide(assign); hide(copy_no); hide(set_discr); hide(live); hide(kill); hide(oper);
    lemma_refl(z, mem);
    match s {
        StatementKind::Assign(p, rv) => lemma_assign(z, m, e, b, mem, f, p, rv),
        StatementKind::SetDiscriminant { place, variant_index } => lemma_set_discr(z, m, e, b, mem, f, place, variant_index as nat),
        StatementKind::StorageLive(x) => lemma_live(z, m, e, b, mem, f, x as nat),
        StatementKind::StorageDead(x) => if x < f.locs.len() { assert(f.locs[x as int] >= z) by { reveal(own_locs); } lemma_kill(z, mem, f.locs[x as int]); },
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(c)) => lemma_copy_no(z, m, e, b, mem, f, c),
        _ => {},
    }
}

} // verus!
