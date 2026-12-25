//! **There is always an address for a new object**, so no row fails for want of one: a block that the allocator gives has room where `eff_abi::housed` wants
//! it (`thm_block_room`), and a local has room above `top` (`lemma_local_room`).
#[cfg(verus_keep_ghost)]
use crate::alloc_rep::view;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::*;
use crate::eff_abi::{Known, Lie};
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::room;
use ctmir::sem_eff::Mem;
#[cfg(verus_keep_ghost)]
use heap::model::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma2_to64, lemma_pow2_adds, lemma_pow2_pos, pow2};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::lemma2_to64_rest;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::lemma_pow2_strictly_increases;
use vstd::prelude::*;

verus! {

/// Where a block lies in MIR: in its class's part, at `a` modulo `2^40`.
proof fn lemma_mir_at(h: HeapV, b: int, a: u64)
    requires 0 <= b < 64, h[b].lo <= a < h[b].end, h[b].end - h[b].lo <= 0x100_0000_0000,
    ensures
        heap_base() + b * 0x200_0000_0000 <= mir_at(h, b, a),
        mir_at(h, b, a) + (h[b].end - a) <= heap_base() + (b + 1) * 0x200_0000_0000,
        (mir_at(h, b, a) - a) % 0x100_0000_0000 == 0,
{
    let (lo, m) = (h[b].lo as int, 0x100_0000_0000int);
    assert(mir_at(h, b, a) - a == m * (0x40_0000 + 2 * b - lo / m)) by {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(lo, m);
        assert(m * (0x40_0000 + 2 * b - lo / m) == m * 0x40_0000 + m * (2 * b) - m * (lo / m)) by (nonlinear_arith);
    }
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic(0x40_0000 + 2 * b - lo / m, m);
    assert((m * (0x40_0000 + 2 * b - lo / m)) == (0x40_0000 + 2 * b - lo / m) * m) by (nonlinear_arith);
}

/// Two live blocks lie apart in MIR.
proof fn lemma_apart_there(h: HeapV, b: int, a: u64, d: int, c: u64)
    requires
        heap_inv(h), live(h, b, a), live(h, d, c), b != d || a != c,
        h[b].end - h[b].lo <= 0x100_0000_0000, h[d].end - h[d].lo <= 0x100_0000_0000,
    ensures mir_at(h, b, a) + blk(b) <= mir_at(h, d, c) || mir_at(h, d, c) + blk(d) <= mir_at(h, b, a),
{
    lemma_in_area(h, b, a);
    lemma_in_area(h, d, c);
    lemma_mir_at(h, b, a);
    lemma_mir_at(h, d, c);
    if b == d {
        if a < c { heap::model::lemma_apart(a as int, c as int, blk(b) as int); } else { heap::model::lemma_apart(c as int, a as int, blk(b) as int); }
    }
}

/// The same of two blocks of `mem`.
pub proof fn lemma_blocks_apart(mem: Mem, l: Lie, s: MState, hp: u64, i: nat, j: nat)
    requires housed(mem, l, s, hp), is_block(mem, l, i), is_block(mem, l, j), i != j,
    ensures ctmir::sem_heap::apart(mem.objs[i as int].addr, mem.objs[i as int].size, mem.objs[j as int].addr, mem.objs[j as int].size),
{
    let h = view(s, hp);
    let (o, u, a, c) = (mem.objs[i as int], mem.objs[j as int], (l.block)(i)->Some_0, (l.block)(j)->Some_0);
    assert((l.block)(i) != (l.block)(j));
    lemma_cls(o.size as u64, o.align as u64);
    lemma_cls(u.size as u64, u.align as u64);
    lemma_apart_there(h, cls(o), a, cls(u), c);
}

/// A live block ends in its area.
proof fn lemma_in_area(h: HeapV, b: int, a: u64)
    requires heap_inv(h), live(h, b, a),
    ensures blk(b) > 0, a + blk(b) <= h[b].end,
{
    lemma_pow2_pos((b + 1) as nat);
    assert(class_ok(b, h[b]));
    heap::model::lemma_apart(a as int, h[b].end as int, blk(b) as int);
}

/// A block of a power of two up to `2^40` is aligned in MIR as in the machine.
proof fn lemma_aligned(h: HeapV, b: int, a: u64, al: nat, k: nat)
    requires 0 <= b < 64, h[b].lo <= a < h[b].end, h[b].end - h[b].lo <= 0x100_0000_0000, al == pow2(k), k <= 40, a as nat % al == 0,
    ensures mir_at(h, b, a) % al as int == 0,
{
    let (x, m) = (mir_at(h, b, a), 0x100_0000_0000int);
    lemma_mir_at(h, b, a);
    lemma2_to64();
    lemma_pow2_pos(k);
    lemma_pow2_adds(20, 20);
    lemma_pow2_adds(k, (40 - k) as nat);
    let q = pow2((40 - k) as nat) as int;
    let (u, v) = ((x - a) / m, a as int / al as int);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x - a, m);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a as int, al as int);
    assert(x == al * (q * u + v)) by (nonlinear_arith) requires x - a == m * u, a == al * v, m == al * q;
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic(q * u + v, al as int);
    assert(al * (q * u + v) == (q * u + v) * al) by (nonlinear_arith);
}

/// **A block that the allocator hands out has room.** `s` is the machine before the request, `h2` the heap after it, `a` the answer.
pub proof fn thm_block_room(mem: Mem, l: Lie, s: MState, hp: u64, top: int, h2: HeapV, a: u64, size: u64, align: u64, k: nat)
    requires
        housed(mem, l, s, hp), low(mem, l, top), top <= heap_base(),
        size >= 1, align == pow2(k), a != 0,
        heap_inv(h2), same_areas(view(s, hp), h2), granted(view(s, hp), size, align, h2, a),
    ensures ({
        let x = mir_at(h2, cls_of(size, align), a);
        &&& x > 0 && room(mem, x as nat, size as nat, align as nat) && x % 4096 == a % 4096
    }),
{
    let (h, b) = (view(s, hp), cls_of(size, align));
    let x = mir_at(h2, b, a);
    lemma_pow2_pos(k);
    lemma_cls(size, align);
    assert(is_pow2(align));
    assert(h2[b].lo == h[b].lo && h2[b].end == h[b].end);
    lemma_in_area(h2, b, a);
    lemma_mir_at(h2, b, a);
    // an area has no room for more than `2^40`
    lemma2_to64_rest();
    if k > 40 { lemma_pow2_strictly_increases(40, k); assert(false); }
    lemma_aligned(h2, b, a, align as nat, k);
    assert(x % 4096 == a % 4096) by (nonlinear_arith) requires (x - a) % 0x100_0000_0000 == 0;
    assert(heap_base() + (b + 1) * 0x200_0000_0000 <= ctmir::sem_heap::HUSZ);
    assert forall|q: int| 0 <= q < mem.objs.len() && (#[trigger] mem.objs[q]).live && mem.objs[q].size > 0 && size > 0
        implies ctmir::sem_heap::apart(x as nat, size as nat, mem.objs[q].addr, mem.objs[q].size) by {
        let o = mem.objs[q];
        if is_block(mem, l, q as nat) {
            let (d, c) = (cls(o), (l.block)(q as nat)->Some_0);
            assert(live(h, d, c));
            lemma_cls(o.size as u64, o.align as u64);
            assert(live(h2, d, c) == live(h, d, c)) by { if d == b && c == a { assert(!live(h, b, a)); } }
            assert(h2[d].lo == h[d].lo && h2[d].end == h[d].end);
            assert(mir_at(h2, d, c) == mir_at(h, d, c));
            if d == b && c == a { assert(false); }
            lemma_apart_there(h2, b, a, d, c);
        }
    }
}

/// A block of the allocator lies from `heap_base` on.
pub proof fn lemma_block_high(kn: Known, mem: Mem, l: Lie, s: MState, k: nat)
    requires mem_rep(kn, mem, l, s), l.heap, is_block(mem, l, k),
    ensures mem.objs[k as int].addr >= heap_base(),
{
    let (h, o, c) = (view(s, kn.recs), mem.objs[k as int], (l.block)(k)->Some_0);
    assert(housed(mem, l, s, kn.recs));
    assert(live(h, cls(o), c));
    lemma_in_area(h, cls(o), c);
    lemma_mir_at(h, cls(o), c);
}

/// A local has room at any aligned address above `top` where the locals already placed leave it.
pub proof fn lemma_local_room(mem: Mem, l: Lie, s: MState, hp: u64, top: int, x: nat, n: nat, al: nat)
    requires
        l.heap ==> housed(mem, l, s, hp), low(mem, l, top), !l.heap ==> forall|k: nat| !is_block(mem, l, k),
        0 < x && top <= x && x + n <= heap_base(), al > 0 && x % al == 0,
    ensures room(mem, x, n, al),
{
    assert forall|q: int| 0 <= q < mem.objs.len() && (#[trigger] mem.objs[q]).live && mem.objs[q].size > 0 && n > 0
        implies ctmir::sem_heap::apart(x, n, mem.objs[q].addr, mem.objs[q].size) by {
        if is_block(mem, l, q as nat) {
            let (o, c) = (mem.objs[q], (l.block)(q as nat)->Some_0);
            let h = view(s, hp);
            assert(live(h, cls(o), c));
            lemma_in_area(h, cls(o), c);
            lemma_mir_at(h, cls(o), c);
        }
    }
}

} // verus!
