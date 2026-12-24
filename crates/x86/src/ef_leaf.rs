//! **The allocator's calls under the relation on memory** (docs/x86/calls.md §2.1, stage E7): what `alloc::alloc_post` says of the machine, and `ctmir::sem_eff_leaf`'s
//! `heap_alloc` and `dealloc` of the MIR, lead from related memories to related memories (`thm_alloc`, `thm_free`). The new object lies where the
//! allocator's answer says in the machine, and at `eff_abi::mir_at` of it in MIR; there is room for it there, so MIR's request cannot go wrong.
#[cfg(verus_keep_ghost)]
use crate::abi_val::{mem_rd, rd_le};
#[cfg(verus_keep_ghost)]
use crate::alloc::{alloc_post, req_of, req_ok};
#[cfg(verus_keep_ghost)]
use crate::alloc_rep::{class_v, cls_apart, cls_rep, heap_ok, in_stk, own, rec_w, rw_range, stk_len, view};
#[cfg(verus_keep_ghost)]
use crate::eff_abi::*;
use crate::alloc::AllocFn;
use crate::eff_abi::{Known, Lie};
#[cfg(verus_keep_ghost)]
use crate::ef_room::thm_block_room;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::{mapped, wrap, writable};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{kill, mshape, obj_pv, room};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::{block_of, heap_alloc, refused};
use ctmir::sem_eff::{EEnv, Er, Mem, OKind, Obj, Prov, AB, PV};
#[cfg(verus_keep_ghost)]
use heap::model::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// The machine served the request `r` between `s` and `t`: `alloc_post` without the registers.
pub open spec fn heap_call(s: MState, t: MState, hp: u64, r: Req) -> bool {
    &&& t.wr == s.wr && t.mem.dom() == s.mem.dom()
    &&& forall|a: u64| s.mem.dom().contains(a) && !own(s, hp, a as int) ==> #[trigger] t.mem[a] == s.mem[a]
    &&& heap_ok(t, hp) && forall|a: int| #[trigger] own(t, hp, a) == own(s, hp, a)
    &&& view(t, hp) == step(view(s, hp), r).0
}

pub proof fn lemma_heap_call(f: AllocFn, s: MState, t: MState)
    requires alloc_post(f, s, t),
    ensures heap_call(s, t, s.gpr[7], req_of(f, s)), f is Alloc ==> t.gpr[0] == step(view(s, s.gpr[7]), req_of(f, s)).1,
{
}

/// Every object has the bytes its size says.
pub open spec fn whole_objs(mem: Mem) -> bool { forall|k: int| 0 <= k < mem.objs.len() ==> (#[trigger] mem.objs[k]).bytes.len() == mem.objs[k].size }

// ---- what a request leaves alone ----

/// What stood for a pointer still does.
pub open spec fn ptrs_kept(kn: Known, mem: Mem, l: Lie, mem2: Mem, l2: Lie) -> bool {
    forall|p: PV, x: nat| #[trigger] ptr_rep(kn, mem, l, p, x) ==> ptr_rep(kn, mem2, l2, p, x)
}

pub proof fn lemma_rd_same(f: spec_fn(int) -> u8, g: spec_fn(int) -> u8, i: int, n: nat)
    requires forall|k: int| i <= k < i + n ==> #[trigger] f(k) == g(k),
    ensures rd_le(f, i, n) == rd_le(g, i, n),
    decreases n,
{
    if n > 0 { lemma_rd_same(f, g, i + 1, (n - 1) as nat); }
}

/// Bytes that did not change stand for what they stood for.
pub proof fn lemma_bytes_kept(kn: Known, mem: Mem, l: Lie, mem2: Mem, l2: Lie, bs: Seq<AB>, ph: nat, f: spec_fn(int) -> u8, g: spec_fn(int) -> u8)
    requires bytes_rep(kn, mem, l, bs, ph, f), ptrs_kept(kn, mem, l, mem2, l2), forall|k: int| 0 <= k < bs.len() ==> #[trigger] f(k) == g(k),
    ensures bytes_rep(kn, mem2, l2, bs, ph, g),
{
    assert forall|i: int| 0 <= i < bs.len() implies #[trigger] byte_rep(kn, mem2, l2, bs, ph, i, g) by {
        assert(byte_rep(kn, mem, l, bs, ph, i, f));
        if bs[i] matches AB::By(_, Some(_)) { if word_at(bs, ph, i) is Some { lemma_rd_same(f, g, word_of(ph, i), 8); } }
    }
}

/// An object that did not change lies where it lay.
pub proof fn lemma_obj_kept(kn: Known, mem: Mem, l: Lie, mem2: Mem, l2: Lie, o: Obj, a: nat, s: MState, t: MState)
    requires
        obj_rep(kn, mem, l, o, a, s), ptrs_kept(kn, mem, l, mem2, l2), o.bytes.len() == o.size, s.mem.dom().subset_of(t.mem.dom()),
        forall|x: u64| a <= x < a + o.size ==> #[trigger] t.mem[x] == s.mem[x],
    ensures obj_rep(kn, mem2, l2, o, a, t),
{
    assert forall|k: int| 0 <= k < o.size implies t.mem.dom().contains(#[trigger] wrap(a as u64 + k)) by { assert(s.mem.dom().contains(wrap(a as u64 + k))); }
    assert forall|x: u64| a <= x < a + o.size implies #[trigger] full(t.mem.dom(), x) by { lemma_full_sub(s.mem.dom(), t.mem.dom(), x); }
    lemma_bytes_kept(kn, mem, l, mem2, l2, o.bytes, o.addr, mem_rd(s.mem, a as int), mem_rd(t.mem, a as int));
}

/// Class `b`'s area is mapped, writable and not the allocator's.
proof fn lemma_area_not_own(s: MState, hp: u64, b: int, x: int)
    requires heap_ok(s, hp), 0 <= b < 64, rec_w(s, hp, b, 5) <= x < rec_w(s, hp, b, 3),
    ensures !own(s, hp, x), s.mem.dom().contains(x as u64), s.wr.contains(x as u64),
{
    hide(heap_inv);
    hide(rec_w);
    hide(stk_len);
    assert(cls_rep(s, hp, b));
    assert(x as u64 as int == x);
    if exists|d: int| 0 <= d < 64 && #[trigger] in_stk(s, hp, d, x) {
        let d = choose|d: int| 0 <= d < 64 && #[trigger] in_stk(s, hp, d, x);
        assert(cls_apart(s, hp, d, b));
    }
}

/// A block's bytes are not the allocator's.
pub proof fn lemma_block_not_own(s: MState, hp: u64, b: int, a: u64, x: int)
    requires heap_ok(s, hp), live(view(s, hp), b, a), a <= x < a + blk(b),
    ensures !own(s, hp, x), x < u64::MAX, s.mem.dom().contains(x as u64) && s.wr.contains(x as u64),
{
    hide(own);
    hide(cls_rep);
    hide(cls_apart);
    hide(heap_inv);
    hide(rec_w);
    let h = view(s, hp);
    theorem_disjoint(h, b, a, b, a);
    assert(h[b] == class_v(s, hp, b));
    assert(rec_w(s, hp, b, 5) <= x < rec_w(s, hp, b, 3));
    lemma_area_not_own(s, hp, b, x);
}

/// Of a live block nothing is `loose`.
pub proof fn lemma_block_tight(s: MState, hp: u64, b: int, a: u64, x: int)
    requires heap_ok(s, hp), live(view(s, hp), b, a), a <= x < a + blk(b),
    ensures !loose(s, hp, x),
{
    let h = view(s, hp);
    lemma_block_not_own(s, hp, b, a, x);
    theorem_disjoint(h, b, a, b, a);
    if exists|d: int| 0 <= d < 64 && (#[trigger] h[d]).lo <= x < h[d].end && !in_block(h, d, x) {
        let d = choose|d: int| 0 <= d < 64 && (#[trigger] h[d]).lo <= x < h[d].end && !in_block(h, d, x);
        if d != b { assert(h[b].end <= h[d].lo || h[d].end <= h[b].lo || h[b].lo == h[b].end || h[d].lo == h[d].end); }
        assert(in_block(h, b, x));
    }
}

/// The bytes of a seen object are not the allocator's to write.
pub proof fn lemma_seen_tight(kn: Known, mem: Mem, l: Lie, s: MState, k: nat, x: int)
    requires mem_rep(kn, mem, l, s), l.heap, seen(mem, l, k), within(extent(mem, l, k), x),
    ensures !loose(s, kn.recs, x),
{
    hide(heap_ok);
    hide(loose);
    hide(bytes_rep);
    let o = mem.objs[k as int];
    if o.kind is Heap {
        assert(is_block(mem, l, k));
        lemma_block_tight(s, kn.recs, cls(o), (l.block)(k)->Some_0, x);
    } else {
        assert(tight(s, l, kn.recs, extent(mem, l, k)));
    }
}

/// An object's bytes lie in its extent.
pub proof fn lemma_extent(kn: Known, mem: Mem, l: Lie, s: MState, k: nat)
    requires mem_rep(kn, mem, l, s), seen(mem, l, k),
    ensures extent(mem, l, k).0 == (l.at)(k)->Some_0, mem.objs[k as int].size <= extent(mem, l, k).1,
{
    hide(heap_ok);
    hide(bytes_rep);
    let o = mem.objs[k as int];
    if o.kind is Heap {
        assert(is_block(mem, l, k));
        lemma_cls(o.size as u64, o.align as u64);
    }
}

/// The request between `s` and `t` changes no byte of the seen object `k`.
proof fn lemma_byte_same(kn: Known, mem: Mem, l: Lie, s: MState, t: MState, r: Req, k: nat, x: u64)
    requires
        mem_rep(kn, mem, l, s), l.heap, heap_call(s, t, kn.recs, r), seen(mem, l, k), (l.at)(k)->Some_0 <= x < (l.at)(k)->Some_0 + mem.objs[k as int].size,
    ensures t.mem[x] == s.mem[x],
{
    hide(bytes_rep);
    hide(heap_ok);
    hide(housed);
    hide(own);
    hide(view);
    hide(step);
    let (a, o) = ((l.at)(k)->Some_0, mem.objs[k as int]);
    assert(obj_rep(kn, mem, l, o, a, s));
    lemma_extent(kn, mem, l, s, k);
    lemma_seen_tight(kn, mem, l, s, k, x as int);
    assert(!own(s, kn.recs, x as int));
    assert(s.mem.dom().contains(wrap(a as u64 + (x - a))));
}

/// Nor of a constant.
proof fn lemma_copy_same(kn: Known, mem: Mem, l: Lie, s: MState, t: MState, r: Req, k: nat, a: nat, x: u64)
    requires mem_rep(kn, mem, l, s), l.heap, heap_call(s, t, kn.recs, r), kn.copy.contains((k, a)), a <= x < a + mem.objs[k as int].size,
    ensures t.mem[x] == s.mem[x],
{
    hide(bytes_rep);
    hide(heap_ok);
    hide(own);
    hide(view);
    hide(step);
    let o = mem.objs[k as int];
    assert(obj_rep(kn, mem, l, o, a, s));
    assert(!s.wr.contains(wrap(a + (x - a))));
    assert(s.mem.dom().contains(wrap(a as u64 + (x - a))));
    assert(housed(mem, l, s, kn.recs));
    if own(s, kn.recs, x as int) { lemma_own_wr(s, kn.recs, x); }
}

pub proof fn lemma_bytes_same(kn: Known, mem: Mem, l: Lie, s: MState, t: MState, r: Req)
    requires mem_rep(kn, mem, l, s), l.heap, heap_call(s, t, kn.recs, r),
    ensures
        forall|k: nat, x: u64| #[trigger] seen(mem, l, k) && (l.at)(k)->Some_0 <= x < (l.at)(k)->Some_0 + mem.objs[k as int].size ==> #[trigger] t.mem[x] == s.mem[x],
        forall|k: nat, a: nat, x: u64| #[trigger] kn.copy.contains((k, a)) && a <= x < a + mem.objs[k as int].size ==> #[trigger] t.mem[x] == s.mem[x],
{
    hide(mem_rep);
    hide(heap_call);
    assert forall|k: nat, x: u64| #[trigger] seen(mem, l, k) && (l.at)(k)->Some_0 <= x < (l.at)(k)->Some_0 + mem.objs[k as int].size implies #[trigger] t.mem[x] == s.mem[x] by {
        lemma_byte_same(kn, mem, l, s, t, r, k, x);
    }
    assert forall|k: nat, a: nat, x: u64| #[trigger] kn.copy.contains((k, a)) && a <= x < a + mem.objs[k as int].size implies #[trigger] t.mem[x] == s.mem[x] by {
        lemma_copy_same(kn, mem, l, s, t, r, k, a, x);
    }
}

/// The allocator's bytes are writable.
proof fn lemma_own_wr(s: MState, hp: u64, x: u64)
    requires heap_ok(s, hp), own(s, hp, x as int),
    ensures s.wr.contains(x),
{
    assert(x as int as u64 == x);
    if hp <= x < hp + 4096 { assert(s.mem.dom().contains(x)); } else {
        let b = choose|b: int| 0 <= b < 64 && #[trigger] in_stk(s, hp, b, x as int);
        assert(cls_rep(s, hp, b));
        assert(rw_range(s, rec_w(s, hp, b, 1) as int, stk_len(s, hp, b)));
        assert(s.mem.dom().contains(x));
    }
}

// ---- a request for a block ----

/// MIR's memory with the object that the request made.
pub open spec fn with_obj(mem: Mem, x: nat, n: nat, al: nat, bytes: Seq<AB>) -> Mem {
    Mem { objs: mem.objs.push(Obj { addr: x, size: n, align: al, live: true, kind: OKind::Heap, wr: true, bytes }), ..mem }
}

/// The new object `k` is the allocator's block `a`.
pub open spec fn lie_with(l: Lie, k: nat, a: u64) -> Lie {
    Lie { at: |j: nat| if j == k { Some(a as nat) } else { (l.at)(j) }, block: |j: nat| if j == k { Some(a) } else { (l.block)(j) }, heap: l.heap }
}

proof fn lemma_ptrs_push(kn: Known, mem: Mem, l: Lie, o: Obj, l2: Lie)
    requires forall|k: nat| k < mem.objs.len() ==> #[trigger] (l2.at)(k) == (l.at)(k),
    ensures ptrs_kept(kn, mem, l, Mem { objs: mem.objs.push(o), ..mem }, l2),
{
    let mem2 = Mem { objs: mem.objs.push(o), ..mem };
    assert forall|p: PV, x: nat| #[trigger] ptr_rep(kn, mem, l, p, x) implies ptr_rep(kn, mem2, l2, p, x) by {
        if let Some(Prov::Obj { id, .. }) = p.prov {
            assert(mem2.objs[id as int] == mem.objs[id as int]);
            assert(frozen(mem2, id) == frozen(mem, id));
            assert((l2.at)(id) == (l.at)(id));
        }
    }
}

/// After a request nothing is `loose` that was not.
pub proof fn lemma_loose_less(s: MState, t: MState, hp: u64, size: u64, align: u64, x: int)
    requires heap_ok(s, hp), size >= 1, align >= 1, heap_call(s, t, hp, Req::Alloc { size, align }), loose(t, hp, x),
    ensures loose(s, hp, x),
{
    let (h, h2) = (view(s, hp), view(t, hp));
    theorem_alloc(h, size, align);
    theorem_served(h, Req::Alloc { size, align });
    if !own(t, hp, x) {
        let b = choose|b: int| 0 <= b < 64 && (#[trigger] h2[b]).lo <= x < h2[b].end && !in_block(h2, b, x);
        assert(h2[b].lo == h[b].lo && h2[b].end == h[b].end);
        if in_block(h, b, x) {
            let a = choose|a: u64| #[trigger] live(h, b, a) && a <= x < a + blk(b);
            assert(live(h2, b, a));
        }
        assert(h[b].lo <= x < h[b].end && !in_block(h, b, x));
    }
}

/// The new block was `loose`.
pub proof fn lemma_new_loose(s: MState, hp: u64, size: u64, align: u64, h2: HeapV, a: u64, x: int)
    requires heap_ok(s, hp), size >= 1, align >= 1, (h2, a) == h_alloc(view(s, hp), size, align), a != 0, a <= x < a + blk(cls_of(size, align)),
    ensures loose(s, hp, x),
{
    let (h, b) = (view(s, hp), cls_of(size, align));
    theorem_alloc(h, size, align);
    theorem_served(h, Req::Alloc { size, align });
    lemma_cls(size, align);
    if in_block(h, b, x) {
        let c = choose|c: u64| #[trigger] live(h, b, c) && c <= x < c + blk(b);
        assert(a + blk(b) <= c || c + blk(b) <= a);
    }
    assert(h[b].lo <= x < h[b].end && !in_block(h, b, x));
}

proof fn lemma_housed_with(mem: Mem, l: Lie, s: MState, t: MState, hp: u64, k: nat, a: u64, o: Obj)
    requires
        housed(mem, l, s, hp), k == mem.objs.len(), 1 <= o.size <= u64::MAX, 1 <= o.align <= u64::MAX, o.live, o.kind is Heap,
        heap_call(s, t, hp, Req::Alloc { size: o.size as u64, align: o.align as u64 }),
        a == step(view(s, hp), Req::Alloc { size: o.size as u64, align: o.align as u64 }).1, a != 0, o.addr == mir_at(view(t, hp), cls(o), a),
    ensures housed(Mem { objs: mem.objs.push(o), ..mem }, lie_with(l, k, a), t, hp),
{
    hide(heap_ok);
    let (h, h2, mem2, l2) = (view(s, hp), view(t, hp), Mem { objs: mem.objs.push(o), ..mem }, lie_with(l, k, a));
    let r = Req::Alloc { size: o.size as u64, align: o.align as u64 };
    assert(heap_inv(h)) by { reveal(heap_ok); }
    theorem_alloc(h, o.size as u64, o.align as u64);
    theorem_served(h, r);
    assert forall|b: int| 0 <= b < 64 implies (#[trigger] h2[b]).end - h2[b].lo <= 0x100_0000_0000 by { assert(h[b].end - h[b].lo <= 0x100_0000_0000); }
    assert forall|j: nat| #[trigger] is_block(mem2, l2, j) && j != k implies is_block(mem, l, j) && mem2.objs[j as int] == mem.objs[j as int] && (l2.block)(j) == (l.block)(j) by {}
    assert forall|j: nat| #[trigger] is_block(mem2, l2, j) implies {
        let (q, c) = (mem2.objs[j as int], (l2.block)(j)->Some_0);
        1 <= q.size <= u64::MAX && 1 <= q.align <= u64::MAX && live(h2, cls(q), c) && q.addr == mir_at(h2, cls(q), c)
    } by {
        if j != k {
            assert(is_block(mem, l, j));
            let (q, c) = (mem.objs[j as int], (l.block)(j)->Some_0);
            assert(live(h, cls(q), c));
            if cls(q) == cls(o) && c == a { assert(!live(h, cls(o), a)); }
            assert(h2[cls(q)].lo == h[cls(q)].lo);
        }
    }
    assert forall|i: nat, j: nat| #[trigger] is_block(mem2, l2, i) && #[trigger] is_block(mem2, l2, j) && i != j implies (l2.block)(i) != (l2.block)(j) by {
        let g = if i == k { j } else { i };
        let q = mem.objs[g as int];
        assert(is_block(mem, l, g));
        let c = (l.block)(g)->Some_0;
        assert(live(h, cls(q), c));
        lemma_blk_pos(cls(o));
        lemma_blk_pos(cls(q));
        lemma_cls(o.size as u64, o.align as u64);
        assert(a + blk(cls(o)) <= c || c + blk(cls(q)) <= a);
        if i != k && j != k { assert(is_block(mem, l, i) && is_block(mem, l, j)); }
    }
}

/// `mem_rep`'s clause on the seen object `j`.
pub open spec fn placed(kn: Known, mem: Mem, l: Lie, s: MState, j: nat) -> bool {
    let (q, c) = (mem.objs[j as int], (l.at)(j)->Some_0);
    &&& obj_rep(kn, mem, l, q, c, s)
    &&& q.wr ==> writable(s, c as u64, q.size)
    &&& if q.kind is Heap { l.heap && (l.block)(j) == Some(c as u64) } else { tight(s, l, kn.recs, extent(mem, l, j)) }
}

/// A seen object that the request left alone.
proof fn lemma_placed_kept(kn: Known, mem: Mem, l: Lie, mem2: Mem, l2: Lie, s: MState, t: MState, j: nat)
    requires
        mem_rep(kn, mem, l, s), seen(mem, l, j), whole_objs(mem), ptrs_kept(kn, mem, l, mem2, l2), t.wr == s.wr, t.mem.dom() == s.mem.dom(),
        mem2.objs[j as int] == mem.objs[j as int], (l2.at)(j) == (l.at)(j), (l2.block)(j) == (l.block)(j), l2.heap == l.heap,
        forall|x: u64| (l.at)(j)->Some_0 <= x < (l.at)(j)->Some_0 + mem.objs[j as int].size ==> #[trigger] t.mem[x] == s.mem[x],
        forall|y: int| within(extent(mem, l, j), y) && #[trigger] loose(t, kn.recs, y) ==> loose(s, kn.recs, y),
    ensures placed(kn, mem2, l2, t, j),
{
    hide(housed);
    hide(bytes_rep);
    hide(loose);
    hide(ptr_rep);
    assert(placed(kn, mem, l, s, j));
    lemma_obj_kept(kn, mem, l, mem2, l2, mem.objs[j as int], (l.at)(j)->Some_0, s, t);
}

/// The block a request was given.
pub proof fn lemma_new_block(s: MState, t: MState, hp: u64, size: u64, align: u64, a: u64)
    requires heap_ok(s, hp), size >= 1, align >= 1, heap_call(s, t, hp, Req::Alloc { size, align }), a == step(view(s, hp), Req::Alloc { size, align }).1, a != 0,
    ensures
        heap_ok(t, hp), heap_inv(view(t, hp)), same_areas(view(s, hp), view(t, hp)), granted(view(s, hp), size, align, view(t, hp), a),
        live(view(t, hp), cls_of(size, align), a), size <= blk(cls_of(size, align)), a + blk(cls_of(size, align)) <= u64::MAX,
{
    theorem_alloc(view(s, hp), size, align);
    theorem_served(view(s, hp), Req::Alloc { size, align });
}

/// A block is whole words.
proof fn lemma_block_full(s: MState, hp: u64, size: u64, align: u64, a: u64, x: u64)
    requires heap_ok(s, hp), size >= 1, align >= 1, live(view(s, hp), cls_of(size, align), a), a <= x < a + blk(cls_of(size, align)), a + blk(cls_of(size, align)) <= u64::MAX,
    ensures full(s.mem.dom(), x),
{
    hide(heap_ok);
    hide(own);
    let b = cls_of(size, align);
    heap::model::lemma_cls(size, align);
    vstd::arithmetic::power2::lemma2_to64();
    heap::model::lemma_pow2_div(3, (b + 1) as nat);
    let z = blk(b);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(z as int, 8);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a as int, z as int);
    let (i, j) = (z as int / 8, a as int / z as int);
    assert(a == 8 * (i * j)) by (nonlinear_arith) requires a == z * j, z == 8 * i;
    assert forall|y: u64| a <= y < a + z implies #[trigger] s.mem.dom().contains(y) by { lemma_block_not_own(s, hp, b, a, y as int); }
    lemma_full_in(s.mem.dom(), a, (a + z) as u64, x);
}

/// The new object, where the allocator has it.
proof fn lemma_new_placed(kn: Known, mem: Mem, l: Lie, s: MState, t: MState, o: Obj, a: u64)
    requires
        l.heap, heap_ok(s, kn.recs), 1 <= o.size <= u64::MAX, 1 <= o.align <= u64::MAX, o.kind is Heap, a != 0,
        heap_call(s, t, kn.recs, Req::Alloc { size: o.size as u64, align: o.align as u64 }),
        a == step(view(s, kn.recs), Req::Alloc { size: o.size as u64, align: o.align as u64 }).1, a as int % 4096 == o.addr % 4096,
        bytes_rep(kn, Mem { objs: mem.objs.push(o), ..mem }, lie_with(l, mem.objs.len(), a), o.bytes, o.addr, mem_rd(t.mem, a as int)),
    ensures placed(kn, Mem { objs: mem.objs.push(o), ..mem }, lie_with(l, mem.objs.len(), a), t, mem.objs.len()),
{
    hide(heap_ok);
    hide(bytes_rep);
    hide(own);
    hide(step);
    hide(view);
    let hp = kn.recs;
    lemma_new_block(s, t, hp, o.size as u64, o.align as u64, a);
    assert forall|i: int| 0 <= i < o.size implies t.mem.dom().contains(#[trigger] wrap(a + i)) && t.wr.contains(wrap(a + i)) by { lemma_block_not_own(t, hp, cls(o), a, a + i); }
    assert forall|x: u64| a <= x < a + o.size implies #[trigger] full(t.mem.dom(), x) by { lemma_block_full(t, hp, o.size as u64, o.align as u64, a, x); }
}

/// The new block meets no seen object.
proof fn lemma_new_off(kn: Known, mem: Mem, l: Lie, s: MState, h2: HeapV, o: Obj, a: u64)
    requires
        mem_rep(kn, mem, l, s), l.heap, 1 <= o.size <= u64::MAX, 1 <= o.align <= u64::MAX, o.kind is Heap, a != 0, (h2, a) == h_alloc(view(s, kn.recs), o.size as u64, o.align as u64),
    ensures ({
        let (mem2, l2) = (Mem { objs: mem.objs.push(o), ..mem }, lie_with(l, mem.objs.len(), a));
        forall|i: nat, j: nat| #[trigger] seen(mem2, l2, i) && #[trigger] seen(mem2, l2, j) && i != j ==> off(extent(mem2, l2, i), extent(mem2, l2, j))
    }),
{
    hide(heap_ok);
    hide(housed);
    hide(obj_rep);
    hide(loose);
    let (hp, id, mem2, l2) = (kn.recs, mem.objs.len(), Mem { objs: mem.objs.push(o), ..mem }, lie_with(l, mem.objs.len(), a));
    assert(heap_ok(s, hp)) by { reveal(housed); }
    assert forall|j: nat| j != id && #[trigger] seen(mem2, l2, j) implies seen(mem, l, j) && extent(mem2, l2, j) == extent(mem, l, j) by {}
    assert forall|i: nat, j: nat| #[trigger] seen(mem2, l2, i) && #[trigger] seen(mem2, l2, j) && i != j implies off(extent(mem2, l2, i), extent(mem2, l2, j)) by {
        if i != id && j != id { assert(seen(mem, l, i) && seen(mem, l, j)); } else {
            let g = if i == id { j } else { i };
            assert(seen(mem, l, g));
            let (u, v) = (extent(mem, l, g), extent(mem2, l2, id));
            assert(v == (a as int, blk(cls(o)) as int));
            if !off(u, v) {
                let y = if u.0 >= v.0 { u.0 } else { v.0 };
                assert(within(u, y));
                lemma_new_loose(s, hp, o.size as u64, o.align as u64, h2, a, y);
                lemma_seen_tight(kn, mem, l, s, g, y);
            }
        }
    }
}

/// The constants of the image lie where they lay.
proof fn lemma_copies_kept(kn: Known, mem: Mem, l: Lie, mem2: Mem, l2: Lie, s: MState, t: MState)
    requires
        mem_rep(kn, mem, l, s), ptrs_kept(kn, mem, l, mem2, l2), whole_objs(mem), t.wr == s.wr, t.mem.dom() == s.mem.dom(),
        forall|k: nat, a: nat, x: u64| #[trigger] kn.copy.contains((k, a)) && a <= x < a + mem.objs[k as int].size ==> #[trigger] t.mem[x] == s.mem[x],
        mem.objs.len() <= mem2.objs.len(), forall|k: nat| #[trigger] frozen(mem, k) ==> mem2.objs[k as int] == mem.objs[k as int],
    ensures
        forall|j: nat, c: nat| #[trigger] kn.copy.contains((j, c)) ==> frozen(mem2, j) && mem2.objs[j as int].live && obj_rep(kn, mem2, l2, mem2.objs[j as int], c, t)
            && forall|i: int| 0 <= i < mem2.objs[j as int].size ==> !t.wr.contains(#[trigger] wrap(c + i)),
{
    hide(heap_ok);
    hide(housed);
    hide(bytes_rep);
    hide(ptr_rep);
    assert forall|j: nat, c: nat| #[trigger] kn.copy.contains((j, c)) implies frozen(mem2, j) && mem2.objs[j as int].live && obj_rep(kn, mem2, l2, mem2.objs[j as int], c, t)
        && forall|i: int| 0 <= i < mem2.objs[j as int].size ==> !t.wr.contains(#[trigger] wrap(c + i)) by {
        assert(frozen(mem, j));
        lemma_obj_kept(kn, mem, l, mem2, l2, mem.objs[j as int], c, s, t);
    }
}

/// **A request that is granted**: MIR's `heap_alloc` finds room at `x`, and the memories with the new object are related. `bytes`: what the
/// machine has there, as far as MIR is to know (`blank` for `alloc`).
#[verifier::spinoff_prover]
pub proof fn thm_alloc(kn: Known, mem: Mem, l: Lie, s: MState, t: MState, top: int, n: u64, al: u64, k: nat, bytes: Seq<AB>)
    requires
        mem_rep(kn, mem, l, s), l.heap, whole_objs(mem), low(mem, l, top), top <= heap_base(), n >= 1, al == pow2(k), k <= 40,
        heap_call(s, t, kn.recs, Req::Alloc { size: n, align: al }), bytes.len() == n,
        ({
            let a = step(view(s, kn.recs), Req::Alloc { size: n, align: al }).1;
            let x = mir_at(view(t, kn.recs), cls_of(n, al), a);
            a != 0 && bytes_rep(kn, with_obj(mem, x as nat, n as nat, al as nat, bytes), lie_with(l, mem.objs.len(), a), bytes, x as nat, mem_rd(t.mem, a as int))
        }),
    ensures ({
        let a = step(view(s, kn.recs), Req::Alloc { size: n, align: al }).1;
        let x = mir_at(view(t, kn.recs), cls_of(n, al), a);
        let (mem2, l2) = (with_obj(mem, x as nat, n as nat, al as nat, bytes), lie_with(l, mem.objs.len(), a));
        &&& x > 0 && room(mem, x as nat, n as nat, al as nat)
        &&& mem_rep(kn, mem2, l2, t) && whole_objs(mem2) && low(mem2, l2, top)
        &&& ptr_rep(kn, mem2, l2, obj_pv(x as nat, mem.objs.len()), a as nat)
        &&& forall|p: PV, y: nat| #[trigger] ptr_rep(kn, mem, l, p, y) ==> ptr_rep(kn, mem2, l2, p, y)
    }),
{
    hide(heap_ok);
    hide(housed);
    hide(bytes_rep);
    hide(loose);
    hide(ptr_rep);
    hide(own);
    hide(view);
    hide(granted);
    hide(heap_inv);
    let (hp, r, id) = (kn.recs, Req::Alloc { size: n, align: al }, mem.objs.len());
    let a = step(view(s, hp), r).1;
    let x = mir_at(view(t, hp), cls_of(n, al), a);
    let (mem2, l2) = (with_obj(mem, x as nat, n as nat, al as nat, bytes), lie_with(l, id, a));
    let o = mem2.objs[id as int];
    vstd::arithmetic::power2::lemma_pow2_pos(k);
    assert(housed(mem, l, s, hp) && heap_ok(s, hp)) by { reveal(housed); }
    lemma_new_block(s, t, hp, n, al, a);
    thm_block_room(mem, l, s, hp, top, view(t, hp), a, n, al, k);
    lemma_housed_with(mem, l, s, t, hp, id, a, o);
    lemma_ptrs_push(kn, mem, l, o, l2);
    lemma_bytes_same(kn, mem, l, s, t, r);
    assert(ptr_rep(kn, mem2, l2, obj_pv(x as nat, id), a as nat)) by { reveal(ptr_rep); }
    lemma_new_placed(kn, mem, l, s, t, o, a);
    assert forall|y: int| #[trigger] loose(t, hp, y) implies loose(s, hp, y) by { lemma_loose_less(s, t, hp, n, al, y); }
    assert forall|j: nat| j != id && #[trigger] seen(mem2, l2, j) implies seen(mem, l, j) && extent(mem2, l2, j) == extent(mem, l, j) && mem2.objs[j as int] == mem.objs[j as int] by {}
    assert forall|j: nat| #[trigger] seen(mem2, l2, j) implies placed(kn, mem2, l2, t, j) by {
        if j != id { assert(seen(mem, l, j)); lemma_placed_kept(kn, mem, l, mem2, l2, s, t, j); }
    }
    lemma_new_off(kn, mem, l, s, view(t, hp), o, a);
    lemma_copies_kept(kn, mem, l, mem2, l2, s, t);
    assert forall|j: nat| (#[trigger] (l2.at)(j)) is Some implies j < mem2.objs.len() && !frozen(mem2, j) by {
        if j != id { assert((l.at)(j) is Some); }
    }
    assert(low(mem2, l2, top)) by {
        assert(is_block(mem2, l2, id));
        assert forall|j: nat| j < mem2.objs.len() && (#[trigger] mem2.objs[j as int]).live && !is_block(mem2, l2, j) implies mem2.objs[j as int].addr + mem2.objs[j as int].size <= top by {
            assert(j != id);
            assert(!is_block(mem, l, j));
        }
    }
}

/// **A request that is refused** leaves the memories related, with MIR's record of it.
#[verifier::spinoff_prover]
pub proof fn thm_refused(kn: Known, mem: Mem, l: Lie, s: MState, t: MState, top: int, n: u64, al: u64)
    requires
        mem_rep(kn, mem, l, s), l.heap, whole_objs(mem), low(mem, l, top), n >= 1, al >= 1,
        heap_call(s, t, kn.recs, Req::Alloc { size: n, align: al }), step(view(s, kn.recs), Req::Alloc { size: n, align: al }).1 == 0,
    ensures ({
        let mem2 = refused(mem);
        &&& mem_rep(kn, mem2, l, t) && whole_objs(mem2) && low(mem2, l, top)
        &&& forall|p: PV, y: nat| #[trigger] ptr_rep(kn, mem, l, p, y) ==> ptr_rep(kn, mem2, l, p, y)
    }),
{
    hide(heap_ok);
    hide(housed);
    hide(bytes_rep);
    hide(loose);
    hide(ptr_rep);
    let (hp, r, id) = (kn.recs, Req::Alloc { size: n, align: al }, mem.objs.len());
    let mem2 = refused(mem);
    let o = mem2.objs[id as int];
    assert(heap_ok(s, hp)) by { reveal(housed); }
    assert(heap_inv(view(s, hp))) by { reveal(heap_ok); }
    theorem_alloc(view(s, hp), n, al);
    lemma_ptrs_push(kn, mem, l, o, l);
    lemma_bytes_same(kn, mem, l, s, t, r);
    assert forall|j: nat| #[trigger] seen(mem2, l, j) implies j != id && seen(mem, l, j) && extent(mem2, l, j) == extent(mem, l, j) && mem2.objs[j as int] == mem.objs[j as int] by {}
    assert(housed(mem2, l, t, hp)) by {
        reveal(housed);
        assert forall|j: nat| #[trigger] is_block(mem2, l, j) implies is_block(mem, l, j) && mem2.objs[j as int] == mem.objs[j as int] by {}
    }
    assert forall|j: nat| #[trigger] seen(mem2, l, j) implies {
        let (q, c) = (mem2.objs[j as int], (l.at)(j)->Some_0);
        &&& obj_rep(kn, mem2, l, q, c, t)
        &&& q.wr ==> writable(t, c as u64, q.size)
        &&& if q.kind is Heap { l.heap && (l.block)(j) == Some(c as u64) } else { tight(t, l, kn.recs, extent(mem2, l, j)) }
    } by {
        assert(seen(mem, l, j));
        let (q, c) = (mem.objs[j as int], (l.at)(j)->Some_0);
        lemma_obj_kept(kn, mem, l, mem2, l, q, c, s, t);
        if !(q.kind is Heap) {
            assert forall|y: int| #[trigger] within(extent(mem2, l, j), y) implies !loose(t, hp, y) by {
                assert(within(extent(mem, l, j), y));
                if loose(t, hp, y) { lemma_loose_less(s, t, hp, n, al, y); }
            }
        }
    }
    assert forall|i: nat, j: nat| #[trigger] seen(mem2, l, i) && #[trigger] seen(mem2, l, j) && i != j implies off(extent(mem2, l, i), extent(mem2, l, j)) by {
        assert(seen(mem, l, i) && seen(mem, l, j));
    }
    lemma_copies_kept(kn, mem, l, mem2, l, s, t);
    assert(low(mem2, l, top)) by {
        assert forall|j: nat| j < mem2.objs.len() && (#[trigger] mem2.objs[j as int]).live && !is_block(mem2, l, j) implies mem2.objs[j as int].addr + mem2.objs[j as int].size <= top by {
            assert(j != id && !is_block(mem, l, j));
        }
    }
}

// ---- a block given back ----

proof fn lemma_ptrs_kill(kn: Known, mem: Mem, l: Lie, id: nat)
    requires id < mem.objs.len(), !frozen(mem, id),
    ensures ptrs_kept(kn, mem, l, kill(mem, id), l),
{
    let mem2 = kill(mem, id);
    assert forall|p: PV, x: nat| #[trigger] ptr_rep(kn, mem, l, p, x) implies ptr_rep(kn, mem2, l, p, x) by {
        if let Some(Prov::Obj { id: j, .. }) = p.prov {
            assert(frozen(mem2, j) == frozen(mem, j));
            if j != id { assert(mem2.objs[j as int] == mem.objs[j as int]); }
        }
    }
}

/// What is `loose` after a block is given back was, or is of the block.
pub proof fn lemma_loose_freed(s: MState, t: MState, hp: u64, ptr: u64, size: u64, align: u64, x: int)
    requires
        heap_ok(s, hp), size >= 1, align >= 1, live(view(s, hp), cls_of(size, align), ptr), heap_call(s, t, hp, Req::Free { ptr, size, align }), loose(t, hp, x),
    ensures loose(s, hp, x) || ptr <= x < ptr + blk(cls_of(size, align)),
{
    let (h, h2) = (view(s, hp), view(t, hp));
    theorem_free(h, ptr, size, align);
    if !own(t, hp, x) {
        let b = choose|b: int| 0 <= b < 64 && (#[trigger] h2[b]).lo <= x < h2[b].end && !in_block(h2, b, x);
        assert(h2[b].lo == h[b].lo && h2[b].end == h[b].end);
        if in_block(h, b, x) {
            let a = choose|a: u64| #[trigger] live(h, b, a) && a <= x < a + blk(b);
            if !(b == cls_of(size, align) && a == ptr) { assert(live(h2, b, a)); }
        } else {
            assert(h[b].lo <= x < h[b].end && !in_block(h, b, x));
        }
    }
}

proof fn lemma_housed_less(mem: Mem, l: Lie, s: MState, t: MState, hp: u64, id: nat)
    requires
        housed(mem, l, s, hp), is_block(mem, l, id),
        heap_call(s, t, hp, Req::Free { ptr: (l.block)(id)->Some_0, size: mem.objs[id as int].size as u64, align: mem.objs[id as int].align as u64 }),
    ensures housed(kill(mem, id), l, t, hp),
{
    hide(heap_ok);
    let (h, h2, mem2, o, p) = (view(s, hp), view(t, hp), kill(mem, id), mem.objs[id as int], (l.block)(id)->Some_0);
    assert(heap_inv(h)) by { reveal(heap_ok); }
    theorem_free(h, p, o.size as u64, o.align as u64);
    assert forall|b: int| 0 <= b < 64 implies (#[trigger] h2[b]).end - h2[b].lo <= 0x100_0000_0000 by { assert(h[b].end - h[b].lo <= 0x100_0000_0000); }
    assert forall|j: nat| #[trigger] is_block(mem2, l, j) implies j != id && is_block(mem, l, j) && mem2.objs[j as int] == mem.objs[j as int] by {}
    assert forall|j: nat| #[trigger] is_block(mem2, l, j) implies {
        let (q, c) = (mem2.objs[j as int], (l.block)(j)->Some_0);
        1 <= q.size <= u64::MAX && 1 <= q.align <= u64::MAX && live(h2, cls(q), c) && q.addr == mir_at(h2, cls(q), c)
    } by {
        assert(is_block(mem, l, j) && (l.block)(j) != (l.block)(id));
        let (q, c) = (mem.objs[j as int], (l.block)(j)->Some_0);
        assert(live(h, cls(q), c));
        assert(h2[cls(q)].lo == h[cls(q)].lo);
    }
}

/// **A block given back**: the object is dead in MIR, and the memories are related.
#[verifier::spinoff_prover]
pub proof fn thm_free(kn: Known, mem: Mem, l: Lie, s: MState, t: MState, top: int, id: nat)
    requires
        mem_rep(kn, mem, l, s), l.heap, whole_objs(mem), low(mem, l, top), is_block(mem, l, id),
        heap_call(s, t, kn.recs, Req::Free { ptr: (l.block)(id)->Some_0, size: mem.objs[id as int].size as u64, align: mem.objs[id as int].align as u64 }),
        (l.at)(id) is Some,
    ensures ({
        let mem2 = kill(mem, id);
        &&& mem_rep(kn, mem2, l, t) && whole_objs(mem2) && low(mem2, l, top)
        &&& forall|p: PV, y: nat| #[trigger] ptr_rep(kn, mem, l, p, y) ==> ptr_rep(kn, mem2, l, p, y)
    }),
{
    hide(heap_ok);
    hide(housed);
    hide(bytes_rep);
    hide(loose);
    hide(ptr_rep);
    let (hp, mem2, o, a) = (kn.recs, kill(mem, id), mem.objs[id as int], (l.block)(id)->Some_0);
    let r = Req::Free { ptr: a, size: o.size as u64, align: o.align as u64 };
    assert(housed(mem, l, s, hp));
    assert(heap_ok(s, hp) && live(view(s, hp), cls(o), a) && 1 <= o.size <= u64::MAX && 1 <= o.align <= u64::MAX) by { reveal(housed); }
    lemma_housed_less(mem, l, s, t, hp, id);
    lemma_ptrs_kill(kn, mem, l, id);
    lemma_bytes_same(kn, mem, l, s, t, r);
    assert(seen(mem, l, id));
    assert(obj_rep(kn, mem, l, o, (l.at)(id)->Some_0, s));
    assert(extent(mem, l, id) == (a as int, blk(cls(o)) as int));
    assert forall|j: nat| #[trigger] seen(mem2, l, j) implies j != id && seen(mem, l, j) && extent(mem2, l, j) == extent(mem, l, j) && mem2.objs[j as int] == mem.objs[j as int] by {}
    assert forall|j: nat| #[trigger] seen(mem2, l, j) implies {
        let (q, c) = (mem2.objs[j as int], (l.at)(j)->Some_0);
        &&& obj_rep(kn, mem2, l, q, c, t)
        &&& q.wr ==> writable(t, c as u64, q.size)
        &&& if q.kind is Heap { l.heap && (l.block)(j) == Some(c as u64) } else { tight(t, l, kn.recs, extent(mem2, l, j)) }
    } by {
        assert(seen(mem, l, j));
        let (q, c) = (mem.objs[j as int], (l.at)(j)->Some_0);
        lemma_obj_kept(kn, mem, l, mem2, l, q, c, s, t);
        if !(q.kind is Heap) {
            assert forall|y: int| #[trigger] within(extent(mem2, l, j), y) implies !loose(t, hp, y) by {
                assert(within(extent(mem, l, j), y) && off(extent(mem, l, j), extent(mem, l, id)));
                if loose(t, hp, y) { lemma_loose_freed(s, t, hp, a, o.size as u64, o.align as u64, y); }
            }
        }
    }
    assert forall|i: nat, j: nat| #[trigger] seen(mem2, l, i) && #[trigger] seen(mem2, l, j) && i != j implies off(extent(mem2, l, i), extent(mem2, l, j)) by {
        assert(seen(mem, l, i) && seen(mem, l, j));
    }
    lemma_copies_kept(kn, mem, l, mem2, l, s, t);
    assert(low(mem2, l, top)) by {
        assert forall|j: nat| j < mem2.objs.len() && (#[trigger] mem2.objs[j as int]).live && !is_block(mem2, l, j) implies mem2.objs[j as int].addr + mem2.objs[j as int].size <= top by {
            assert(j != id && !is_block(mem, l, j));
        }
    }
}

// ---- the MIR side ----

/// MIR's `alloc` where the environment has the address `x` for it.
pub proof fn lemma_mir_alloc(e: EEnv, mem: Mem, x: nat, n: nat, al: nat, fill: Seq<AB>)
    requires n > 0, al > 0, (e.heap)(mshape(mem), n, al) == Some(x), room(mem, x, n, al), fill.len() == n,
    ensures heap_alloc(e, mem, n, al, fill) == Ok::<(Mem, PV), Er>((with_obj(mem, x, n, al, fill), obj_pv(x, mem.objs.len()))),
{
}

/// The object of a pointer that MIR's `dealloc` or `realloc` takes, and what the machine has for the pointer: its block, for which the allocator's
/// entry point may be called.
pub proof fn lemma_mir_block(kn: Known, e: EEnv, mem: Mem, l: Lie, s: MState, p: PV, y: nat, n: nat, al: nat) -> (id: nat)
    requires mem_rep(kn, mem, l, s), l.heap, block_of(e, mem, p, n, al) is Ok, ptr_rep(kn, mem, l, p, y),
    ensures
        block_of(e, mem, p, n, al) == Ok::<nat, Er>(id), is_block(mem, l, id), (l.at)(id) == Some(y), (l.block)(id) == Some(y as u64), y <= u64::MAX, y != 0,
        mem.objs[id as int].size == n, mem.objs[id as int].align == al, 1 <= n <= u64::MAX, 1 <= al <= u64::MAX, p.addr == mem.objs[id as int].addr,
        req_ok(view(s, kn.recs), Req::Free { ptr: y as u64, size: n as u64, align: al as u64 }),
{
    hide(bytes_rep);
    hide(heap_ok);
    let id = block_of(e, mem, p, n, al)->Ok_0;
    let o = mem.objs[id as int];
    assert(!frozen(mem, id));
    assert(seen(mem, l, id));
    assert(obj_rep(kn, mem, l, o, (l.at)(id)->Some_0, s));
    assert(is_block(mem, l, id));
    id
}

} // verus!
