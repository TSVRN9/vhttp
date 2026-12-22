//! **What a run keeps of memory**: an object stays where it is, of its size and kind; a dead one stays dead; one that may not be written keeps its bytes; and
//! memory that was well formed still is (`thm_keep`). Of what was there before a call, only blocks of the heap die in it. So a caller has its hypotheses on memory again after a call.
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

/// From `a` to `c`, some steps later. Of the first `z` objects, which were there before the call, only blocks of the heap died.
#[verifier::opaque]
pub open spec fn kept(z: nat, a: Mem, c: Mem) -> bool {
    &&& a.objs.len() <= c.objs.len()
    &&& forall|k: int| 0 <= k < a.objs.len() ==> obj_kept(#[trigger] a.objs[k], c.objs[k])
    &&& forall|k: int| 0 <= k < a.objs.len() && k < z && (#[trigger] a.objs[k]).live && !(a.objs[k].kind is Heap) ==> c.objs[k].live
    &&& well(a) ==> well(c)
}

pub open spec fn kept_r(z: nat, a: Mem, r: Result<Mem, Er>) -> bool { r matches Ok(c) ==> kept(z, a, c) }

pub open spec fn kept_2<T>(z: nat, a: Mem, r: Result<(Mem, T), Er>) -> bool { r matches Ok((c, _)) ==> kept(z, a, c) }

pub open spec fn kept_l(z: nat, a: Mem, r: LRes) -> bool { r matches LRes::Val(c, _, _) ==> kept(z, a, c) }

#[verifier::opaque]
pub open spec fn frames_in(z: nat, stk: Seq<EFr>) -> bool { forall|i: int| 0 <= i < stk.len() ==> own_locs(z, (#[trigger] stk[i]).locs) }

pub open spec fn kept_o(z: nat, a: Mem, o: EOut) -> bool { o matches EOut::Ret(_, c, _) ==> kept(z, a, c) }

pub open spec fn kept_s(z: nat, a: Mem, s: St) -> bool { match s { St::Go(c) => kept(z, a, c.mem) && frames_in(z, c.stk) && z <= c.mem.objs.len(), St::Halt(o) => kept_o(z, a, o) } }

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

proof fn lemma_put(z: nat, mem: Mem, id: nat, off: nat, bs: Seq<AB>)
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

proof fn lemma_kill(z: nat, mem: Mem, id: nat)
    requires may_die(z, mem, id),
    ensures kept(z, mem, kill(mem, id)),
{
    lemma_same_place(z, mem, kill(mem, id));
}

proof fn lemma_kill_all(z: nat, mem: Mem, ids: Seq<nat>, n: nat)
    requires own_locs(z, ids),
    ensures kept(z, mem, kill_all(mem, ids, n)),
    decreases n,
{
    reveal(own_locs);
    if 0 < n <= ids.len() {
        lemma_kill_all(z, mem, ids, (n - 1) as nat);
        lemma_kill(z, kill_all(mem, ids, (n - 1) as nat), ids[n - 1]);
        lemma_kept_trans(z, mem, kill_all(mem, ids, (n - 1) as nat), kill_all(mem, ids, n));
    } else { lemma_refl(z, mem); }
}

/// A new object, which has room if it is live.
proof fn lemma_push(z: nat, mem: Mem, o: Obj)
    requires o.live ==> room(mem, o.addr, o.size, o.align), o.bytes.len() == o.size,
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

proof fn lemma_new(z: nat, mem: Mem, a: Option<nat>, n: nat, al: nat, kind: OKind, bs: Seq<AB>)
    ensures new_obj(mem, a, n, al, kind, bs) matches Ok((_, m1)) ==> kept(z, mem, m1),
{
    if let (Some(a), Ok(_)) = (a, new_obj(mem, a, n, al, kind, bs)) { lemma_push(z, mem, Obj { addr: a, size: n, align: al, live: true, kind, wr: true, bytes: bs }); }
}

proof fn lemma_store(z: nat, strict: bool, mem: Mem, p: PV, bs: Seq<AB>, al: nat)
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

proof fn lemma_kwrite(z: nat, mem: Mem, a: nat, n: nat, bs: Seq<u8>)
    ensures kept(z, mem, kwrite(mem, a, n, bs)),
{
    lemma_refl(z, mem);
    if n > 0 {
        if let Some(k) = obj_at(mem, a, n, true) {
            crate::sem_subset::lemma_find(mem.objs, |o: Obj| holds(o, a, n, true), 0);
            lemma_put(z, mem, k, (a - mem.objs[k as int].addr) as nat, Seq::new(n, |i: int| if i < bs.len() { AB::By(bs[i], None) } else { AB::Un }));
        }
    }
}

proof fn lemma_write_outs(z: nat, mem: Mem, outs: Seq<(nat, nat)>, ns: Seq<nat>, got: Seq<u8>, k: nat)
    ensures kept(z, mem, write_outs(mem, outs, ns, got, k)),
    decreases k,
{
    if k == 0 || k > outs.len() || k > ns.len() { lemma_refl(z, mem); } else {
        let (j, at) = ((k - 1) as nat, total(ns, (k - 1) as nat));
        let m1 = write_outs(mem, outs, ns, got, j);
        lemma_write_outs(z, mem, outs, ns, got, j);
        lemma_kwrite(z, m1, outs[k - 1].0, outs[k - 1].1, got.subrange(at as int, (at + ns[k - 1]) as int));
        lemma_kept_trans(z, mem, m1, write_outs(mem, outs, ns, got, k));
    }
}

// ------------------------------------------------------------------ leaves

proof fn lemma_copy(z: nat, m: MirCrate, e: EEnv, mem: Mem, t: Ty, p: PV, q: PV, n: nat, a: bool)
    ensures kept_r(z, mem, copy_mem(m, e, mem, t, p, q, n, a)),
{
    if let Some((sz, al)) = szal(m, t) { if let Ok(bs) = load(e.strict, mem, p, n * sz, al) { lemma_store(z, e.strict, mem, q, bs, al); } }
}

proof fn lemma_swap(z: nat, m: MirCrate, e: EEnv, mem: Mem, t: Ty, p: PV, q: PV)
    ensures kept_r(z, mem, swap(m, e, mem, t, p, q)),
{
    if let (Ok(x), Ok(y)) = (get(m, e, mem, at_ty(p, t)), get(m, e, mem, at_ty(q, t))) {
        lemma_set(z, m, e, mem, at_ty(p, t), y.bs);
        if let Ok(m1) = set(m, e, mem, at_ty(p, t), y.bs) {
            lemma_set(z, m, e, m1, at_ty(q, t), x.bs);
            if let Ok(m2) = set(m, e, m1, at_ty(q, t), x.bs) { lemma_kept_trans(z, mem, m1, m2); }
        }
    }
}

proof fn lemma_cxchg(z: nat, m: MirCrate, e: EEnv, mem: Mem, t: Ty, p: PV, old: EV, new: EV, rt: Ty)
    ensures kept_2(z, mem, cxchg(m, e, mem, t, p, old, new, rt)),
{
    lemma_refl(z, mem);
    lemma_set(z, m, e, mem, at_ty(p, t), new.bs);
}

proof fn lemma_ptr_leaf(z: nat, m: MirCrate, e: EEnv, mem: Mem, io: Io, l: Leaf, t: Ty, p: PV, vs: Seq<EV>, rt: Ty)
    ensures kept_l(z, mem, ptr_leaf(m, e, mem, io, l, t, p, vs, rt)),
{
    hide(get); hide(set); hide(load); hide(store); hide(swap); hide(copy_mem); hide(cxchg); hide(ptr_arg); hide(num_arg); hide(int_val); hide(raw_eq); hide(ptr_dist); hide(arith_offset);
    lemma_refl(z, mem);
    assert forall|pl: Pl, bs: Seq<AB>| kept_r(z, mem, #[trigger] set(m, e, mem, pl, bs)) by { lemma_set(z, m, e, mem, pl, bs); }
    assert forall|q: PV| kept_r(z, mem, #[trigger] swap(m, e, mem, t, p, q)) by { lemma_swap(z, m, e, mem, t, p, q); }
    assert forall|q: PV, n: nat| kept_r(z, mem, #[trigger] copy_mem(m, e, mem, t, p, q, n, false)) by { lemma_copy(z, m, e, mem, t, p, q, n, false); }
    assert forall|bs: Seq<AB>, al: nat| kept_r(z, mem, #[trigger] store(e.strict, mem, p, bs, al)) by { lemma_store(z, e.strict, mem, p, bs, al); }
    lemma_cxchg(z, m, e, mem, t, p, vs[1], vs[2], rt);
}

proof fn lemma_refused(z: nat, mem: Mem)
    ensures kept(z, mem, refused(mem)),
{
    lemma_push(z, mem, Obj { addr: 0, size: 0, align: 1, live: false, kind: OKind::Heap, wr: false, bytes: seq![] });
}

proof fn lemma_alloc(z: nat, e: EEnv, mem: Mem, n: nat, al: nat, fill: Seq<AB>)
    ensures kept_2(z, mem, heap_alloc(e, mem, n, al, fill)),
{
    lemma_refused(z, mem);
    lemma_new(z, mem, (e.heap)(mshape(mem), n, al), n, al, OKind::Heap, fill);
}

proof fn lemma_realloc(z: nat, e: EEnv, mem: Mem, p: PV, n: nat, al: nat, n2: nat)
    ensures kept_2(z, mem, realloc(e, mem, p, n, al, n2)),
{
    lemma_refused(z, mem);
    if let Ok(id) = block_of(e, mem, p, n, al) {
        let old = mem.objs[id as int].bytes;
        let fill = Seq::new(n2, |i: int| if i < n { old[i] } else { AB::Un });
        lemma_kill(z, mem, id);
        lemma_alloc(z, e, kill(mem, id), n2, al, fill);
        if let Ok((m1, _)) = heap_alloc(e, kill(mem, id), n2, al, fill) { lemma_kept_trans(z, mem, kill(mem, id), m1); }
    }
}

proof fn lemma_heap(z: nat, e: EEnv, mem: Mem, io: Io, l: Leaf, vs: Seq<EV>)
    ensures kept_l(z, mem, heap_leaf(e, mem, io, l, vs)),
{
    assert forall|n: nat, al: nat, fill: Seq<AB>| kept_2(z, mem, #[trigger] heap_alloc(e, mem, n, al, fill)) by { lemma_alloc(z, e, mem, n, al, fill); }
    assert forall|p: PV, n: nat, al: nat, n2: nat| kept_2(z, mem, #[trigger] realloc(e, mem, p, n, al, n2)) by { lemma_realloc(z, e, mem, p, n, al, n2); }
    assert forall|id: nat| may_die(z, mem, id) implies kept(z, mem, #[trigger] kill(mem, id)) by { lemma_kill(z, mem, id); }
}

proof fn lemma_sys(z: nat, e: EEnv, mem: Mem, io: Io, vs: Seq<EV>)
    ensures kept_l(z, mem, sys_leaf(e, mem, io, vs)),
{
    assert forall|outs: Seq<(nat, nat)>, ns: Seq<nat>, got: Seq<u8>, k: nat| kept(z, mem, #[trigger] write_outs(mem, outs, ns, got, k)) by { lemma_write_outs(z, mem, outs, ns, got, k); }
    assert forall|a: Seq<nat>| a.len() == 6 implies kept_l(z, mem, #[trigger] map_leaf(e, mem, io, a)) by {
        let r = (e.map)(mem.maps, a[1]);
        lemma_same_place(z, mem, Mem { maps: mem.maps.push((a[1], r)), ..mem });
    }
}

proof fn lemma_leaf(z: nat, m: MirCrate, e: EEnv, mem: Mem, io: Io, l: Leaf, g: Option<GenericArgs>, vs: Seq<EV>, rt: Ty)
    ensures kept_l(z, mem, leaf(m, e, mem, io, l, g, vs, rt)),
{
    lemma_refl(z, mem);
    lemma_sys(z, e, mem, io, vs);
    lemma_heap(z, e, mem, io, l, vs);
    if let (Some(t), Ok(p)) = (ty_arg(g), ptr_arg(vs[0])) { lemma_ptr_leaf(z, m, e, mem, io, l, t, p, vs, rt); }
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

pub proof fn lemma_stmts(z: nat, m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, ss: Seq<Statement>, n: nat)
    requires own_locs(z, f.locs), z <= mem.objs.len(),
    ensures kept_2(z, mem, stmts(m, e, b, mem, f, ss, n)), stmts(m, e, b, mem, f, ss, n) matches Ok((m1, g)) ==> own_locs(z, g.locs) && z <= m1.objs.len(),
    decreases n,
{
    if n == 0 { lemma_refl(z, mem); } else if n <= ss.len() {
        lemma_stmts(z, m, e, b, mem, f, ss, (n - 1) as nat);
        if let Ok((m1, f1)) = stmts(m, e, b, mem, f, ss, (n - 1) as nat) {
            lemma_stmt(z, m, e, b, m1, f1, ss[n - 1].kind);
            if let Ok((m2, _)) = stmt(m, e, b, m1, f1, ss[n - 1].kind) { lemma_kept_trans(z, mem, m1, m2); lemma_len(z, mem, m2); }
        }
    }
}

// ------------------------------------------------------------------ calls, steps, runs

proof fn lemma_locals(z: nat, m: MirCrate, e: EEnv, mem: Mem, b: Body, args: Seq<Seq<AB>>, n: nat)
    requires z <= mem.objs.len(),
    ensures kept_2(z, mem, new_locals(m, e, mem, b, args, n)), new_locals(m, e, mem, b, args, n) matches Ok((m1, ls)) ==> own_locs(z, ls) && z <= m1.objs.len(),
    decreases n,
{
    reveal(own_locs);
    if n == 0 { lemma_refl(z, mem); } else if n <= b.locals@.len() {
        let j = (n - 1) as nat;
        lemma_locals(z, m, e, mem, b, args, j);
        if let (Ok((m1, _)), Some((sz, al))) = (new_locals(m, e, mem, b, args, j), szal(m, b.locals@[n - 1].ty)) {
            let bs = init_bytes(args, j, sz);
            lemma_new(z, m1, (e.stack)(mshape(m1), sz, al), sz, al, OKind::Stack, bs);
            if let Ok((_, m2)) = new_obj(m1, (e.stack)(mshape(m1), sz, al), sz, al, OKind::Stack, bs) { lemma_kept_trans(z, mem, m1, m2); }
        }
    }
}

proof fn lemma_enter(z: nat, m: MirCrate, e: EEnv, mem: Mem, j: nat, b: Body, vs: Seq<EV>, dest: Option<Pl>, next: Option<nat>)
    requires z <= mem.objs.len(),
    ensures kept_2(z, mem, enter(m, e, mem, j, b, vs, dest, next)), enter(m, e, mem, j, b, vs, dest, next) matches Ok((m1, g)) ==> own_locs(z, g.locs) && z <= m1.objs.len(),
{
    assert forall|a: Seq<Seq<AB>>, n: nat| kept_2(z, mem, #[trigger] new_locals(m, e, mem, b, a, n))
        && (new_locals(m, e, mem, b, a, n) matches Ok((m1, ls)) ==> own_locs(z, ls) && z <= m1.objs.len()) by { lemma_locals(z, m, e, mem, b, a, n); }
}

/// The stacks that a step makes.
proof fn lemma_frames(z: nat, c: Cfg, f: EFr)
    requires frames_in(z, c.stk), own_locs(z, f.locs),
    ensures
        forall|g: EFr| g.locs == f.locs ==> frames_in(z, #[trigger] c.stk.update(c.stk.len() - 1, g)),
        forall|g: EFr| own_locs(z, g.locs) ==> frames_in(z, #[trigger] c.stk.update(c.stk.len() - 1, f).push(g)),
        c.stk.len() > 1 ==> forall|g: EFr| g.locs == c.stk.drop_last().last().locs ==> frames_in(z, #[trigger] c.stk.drop_last().update(c.stk.drop_last().len() - 1, g)),
{
    reveal(frames_in);
}

/// The last frame `f` of `c` runs in `mem`.
#[verifier::opaque]
pub open spec fn ready(z: nat, c: Cfg, f: EFr, mem: Mem) -> bool { frames_in(z, c.stk) && own_locs(z, f.locs) && z <= mem.objs.len() && c.stk.len() > 0 }

proof fn lemma_at(z: nat, c: Cfg, f: EFr, mem: Mem)
    requires ready(z, c, f, mem),
    ensures forall|k: nat| kept_s(z, mem, #[trigger] at(c, mem, f, k)),
{
    reveal(ready);
    lemma_refl(z, mem);
    lemma_frames(z, c, f);
}

proof fn lemma_len(z: nat, a: Mem, c: Mem)
    requires kept(z, a, c),
    ensures a.objs.len() <= c.objs.len(),
{
    reveal(kept);
}

proof fn lemma_call(z: nat, m: MirCrate, e: EEnv, c: Cfg, mem: Mem, f: EFr, t: Tgt, dest: Option<Pl>, next: Option<nat>)
    requires ready(z, c, f, mem),
    ensures kept_s(z, mem, call(m, e, c, mem, f, t, dest, next)),
{
    reveal(ready);
    lemma_frames(z, c, f);
    if t.j < m.insts@.len() {
        let x = m.insts@[t.j as int];
        if let Some(l) = leaf_of(x) {
            let r = leaf(m, e, mem, c.io, l, t.g, t.vs, match dest { Some(d) => d.ty, None => 0 });
            lemma_leaf(z, m, e, mem, c.io, l, t.g, t.vs, match dest { Some(d) => d.ty, None => 0 });
            if let (Some(d), LRes::Val(m1, _, bs)) = (dest, r) {
                lemma_set(z, m, e, m1, d, bs);
                if let Ok(m2) = set(m, e, m1, d, bs) { lemma_kept_trans(z, mem, m1, m2); lemma_len(z, mem, m2); }
            }
        }
        if let Some(b) = x.body { lemma_enter(z, m, e, mem, t.j, b, t.vs, dest, next); }
    }
}

proof fn lemma_ret(z: nat, m: MirCrate, e: EEnv, c: Cfg, b: Body, mem: Mem, f: EFr)
    requires ready(z, c, f, mem),
    ensures kept_s(z, mem, ret(m, e, c, b, mem, f)),
{
    reveal(ready);
    lemma_kill_all(z, mem, f.locs, f.locs.len());
    let m1 = kill_all(mem, f.locs, f.locs.len());
    lemma_frames(z, c, f);
    lemma_len(z, mem, m1);
    if let Some(d) = f.dest {
        assert forall|bs: Seq<AB>| kept_r(z, mem, #[trigger] set(m, e, m1, d, bs)) && (set(m, e, m1, d, bs) matches Ok(m2) ==> z <= m2.objs.len()) by {
            lemma_set(z, m, e, m1, d, bs);
            if let Ok(m2) = set(m, e, m1, d, bs) { lemma_kept_trans(z, mem, m1, m2); lemma_len(z, mem, m2); }
        }
    }
}

proof fn lemma_drop(z: nat, m: MirCrate, e: EEnv, c: Cfg, mem: Mem, f: EFr, pl: Pl, k: nat)
    requires ready(z, c, f, mem),
    ensures kept_s(z, mem, drop(m, e, c, mem, f, pl, k)),
{
    hide(at);
    hide(call);
    lemma_at(z, c, f, mem);
    assert forall|t: Tgt| kept_s(z, mem, #[trigger] call(m, e, c, mem, f, t, None, Some(k))) by { lemma_call(z, m, e, c, mem, f, t, None, Some(k)); }
}

proof fn lemma_term_call(z: nat, m: MirCrate, e: EEnv, c: Cfg, b: Body, mem: Mem, f: EFr, t: TerminatorKind)
    requires t is Call, ready(z, c, f, mem),
    ensures kept_s(z, mem, term(m, e, c, b, mem, f, t)),
{
    hide(call); hide(target_of); hide(oper); hide(opers); hide(place);
    if let TerminatorKind::Call { target, destination, func, args, .. } = t {
        let next = match target { Some(k) => Some(k as nat), None => None };
        if let (Ok(g), Ok(vs), Ok(d)) = (oper(m, e, b, mem, f, func), opers(m, e, b, mem, f, args@, args@.len()), place(m, e, b, mem, f, destination)) {
            if let Ok(g) = target_of(m, e, mem, g, vs) { lemma_call(z, m, e, c, mem, f, g, Some(d), next); }
        }
    }
}

proof fn lemma_term_ret(z: nat, m: MirCrate, e: EEnv, c: Cfg, b: Body, mem: Mem, f: EFr, t: TerminatorKind)
    requires t is Return, ready(z, c, f, mem),
    ensures kept_s(z, mem, term(m, e, c, b, mem, f, t)),
{
    hide(ret); hide(oper); hide(opers); hide(place); hide(drop); hide(call); hide(target_of); hide(at);
    lemma_ret(z, m, e, c, b, mem, f);
}

proof fn lemma_term(z: nat, m: MirCrate, e: EEnv, c: Cfg, b: Body, mem: Mem, f: EFr, t: TerminatorKind)
    requires ready(z, c, f, mem),
    ensures kept_s(z, mem, term(m, e, c, b, mem, f, t)),
{
    if t is Return { lemma_term_ret(z, m, e, c, b, mem, f, t); }
    else if t is Drop { lemma_term_drop(z, m, e, c, b, mem, f, t); }
    else if t is Call { lemma_term_call(z, m, e, c, b, mem, f, t); }
    else { lemma_term_go(z, m, e, c, b, mem, f, t); }
}

proof fn lemma_term_drop(z: nat, m: MirCrate, e: EEnv, c: Cfg, b: Body, mem: Mem, f: EFr, t: TerminatorKind)
    requires t is Drop, ready(z, c, f, mem),
    ensures kept_s(z, mem, term(m, e, c, b, mem, f, t)),
{
    hide(drop); hide(place);
    if let TerminatorKind::Drop { place: p, target, .. } = t { if let Ok(pl) = place(m, e, b, mem, f, p) { lemma_drop(z, m, e, c, mem, f, pl, target as nat); } }
}

proof fn lemma_term_go(z: nat, m: MirCrate, e: EEnv, c: Cfg, b: Body, mem: Mem, f: EFr, t: TerminatorKind)
    requires !(t is Return || t is Drop || t is Call), ready(z, c, f, mem),
    ensures kept_s(z, mem, term(m, e, c, b, mem, f, t)),
{
    hide(oper); hide(int_val); hide(pick); hide(at); hide(opers); hide(place); hide(ret); hide(drop); hide(call); hide(target_of);
    lemma_at(z, c, f, mem);
}

pub proof fn lemma_step(z: nat, m: MirCrate, e: EEnv, c: Cfg)
    requires frames_in(z, c.stk), z <= c.mem.objs.len(),
    ensures kept_s(z, c.mem, step(m, e, c)),
{
    if c.stk.len() > 0 && c.stk.last().inst < m.insts@.len() {
        let f = c.stk.last();
        assert(own_locs(z, f.locs)) by { reveal(frames_in); }
        if let Some(b) = m.insts@[f.inst as int].body {
            if f.bb < b.blocks@.len() {
                let k = b.blocks@[f.bb as int];
                lemma_stmts(z, m, e, b, c.mem, f, k.statements@, k.statements@.len());
                if let Ok((m1, f1)) = stmts(m, e, b, c.mem, f, k.statements@, k.statements@.len()) {
                    assert(ready(z, c, f1, m1)) by { reveal(ready); }
                    lemma_term(z, m, e, c, b, m1, f1, k.terminator.kind);
                    match term(m, e, c, b, m1, f1, k.terminator.kind) {
                        St::Go(c2) => lemma_kept_trans(z, c.mem, m1, c2.mem),
                        St::Halt(EOut::Ret(_, m2, _)) => lemma_kept_trans(z, c.mem, m1, m2),
                        _ => {},
                    }
                }
            }
        }
    }
}

pub proof fn lemma_run(z: nat, m: MirCrate, e: EEnv, c: Cfg, n: nat)
    requires frames_in(z, c.stk), z <= c.mem.objs.len(),
    ensures kept_o(z, c.mem, run(m, e, c, n)),
    decreases n,
{
    if n > 0 {
        lemma_step(z, m, e, c);
        if let St::Go(c1) = step(m, e, c) {
            lemma_run(z, m, e, c1, (n - 1) as nat);
            if let EOut::Ret(_, m2, _) = run(m, e, c1, (n - 1) as nat) { lemma_kept_trans(z, c.mem, c1.mem, m2); }
        }
    }
}

/// **A call that returned kept every object's place, and memory well formed.**
pub proof fn thm_keep(m: MirCrate, e: EEnv, i: nat, vs: Seq<EV>, mem: Mem, io: Io, n: nat)
    requires eff_run(m, e, i, vs, mem, io, n) is Ret,
    ensures ({
        let mem2 = eff_run(m, e, i, vs, mem, io, n)->Ret_1;
        &&& mem.objs.len() <= mem2.objs.len() && (well(mem) ==> well(mem2))
        &&& forall|k: int| 0 <= k < mem.objs.len() ==> obj_kept(#[trigger] mem.objs[k], mem2.objs[k]) && (mem.objs[k].live && !(mem.objs[k].kind is Heap) ==> mem2.objs[k].live)
    }),
{
    let z = mem.objs.len();
    let mem2 = eff_run(m, e, i, vs, mem, io, n)->Ret_1;
    if let Some(b) = m.insts@[i as int].body {
        lemma_enter(z, m, e, mem, i, b, vs, None, None);
        if let Ok((m1, f)) = enter(m, e, mem, i, b, vs, None, None) {
            assert(frames_in(z, seq![f])) by { reveal(frames_in); }
            lemma_run(z, m, e, Cfg { mem: m1, stk: seq![f], io }, n);
            lemma_kept_trans(z, mem, m1, mem2);
        }
    }
    reveal(kept);
}

proof fn lemma_kept_well(z: nat, a: Mem, c: Mem)
    requires kept(z, a, c),
    ensures well(a) ==> well(c),
{
    reveal(kept);
}

/// Statements keep the memory well formed.
pub proof fn thm_stmts_well(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, ss: Seq<Statement>)
    ensures stmts(m, e, b, mem, fr, ss, ss.len()) matches Ok((m1, _)) ==> (well(mem) ==> well(m1)),
{
    assert(own_locs(0, fr.locs)) by { reveal(own_locs); }
    lemma_stmts(0, m, e, b, mem, fr, ss, ss.len());
    if let Ok((m1, _)) = stmts(m, e, b, mem, fr, ss, ss.len()) { lemma_kept_well(0, mem, m1); }
}

/// So does a step.
pub proof fn thm_step_well(m: MirCrate, e: EEnv, c: Cfg)
    ensures step(m, e, c) matches St::Go(d) ==> (well(c.mem) ==> well(d.mem)),
{
    assert(frames_in(0, c.stk)) by {
        reveal(frames_in);
        assert forall|i: int| 0 <= i < c.stk.len() implies own_locs(0, (#[trigger] c.stk[i]).locs) by { reveal(own_locs); }
    }
    lemma_step(0, m, e, c);
    if let St::Go(d) = step(m, e, c) { lemma_kept_well(0, c.mem, d.mem); }
}

/// So does entering a fn.
pub proof fn thm_enter_well(m: MirCrate, e: EEnv, mem: Mem, j: nat, b: Body, vs: Seq<EV>, dest: Option<Pl>, next: Option<nat>)
    ensures enter(m, e, mem, j, b, vs, dest, next) matches Ok((m1, _)) ==> (well(mem) ==> well(m1)),
{
    lemma_enter(0, m, e, mem, j, b, vs, dest, next);
    if let Ok((m1, _)) = enter(m, e, mem, j, b, vs, dest, next) { lemma_kept_well(0, mem, m1); }
}

} // verus!
