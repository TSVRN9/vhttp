//! **`__rust_realloc` and `__rust_alloc_zeroed` under the relation on memory** (docs/x86/calls.md §2.1, stage E7). MIR has them as one step; the image has code of
//! Rust's `alloc` crate, which asks the allocator, copies or fills, and gives the old block back. MIR kills the old block before it makes the new one, the
//! machine has both for a while: the memories meet again at the end.
//!
//! Between the calls the code writes its frame, `d` below: bytes of no object that is seen, and none the allocator may give out.
#[cfg(verus_keep_ghost)]
use crate::abi_val::{mem_rd, rd_le};
#[cfg(verus_keep_ghost)]
use crate::alloc_rep::{heap_ok, view};
#[cfg(verus_keep_ghost)]
use crate::ef_leaf::*;
#[cfg(verus_keep_ghost)]
use crate::ef_stir::*;
#[cfg(verus_keep_ghost)]
use crate::ef_wrote::*;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::*;
use crate::eff_abi::{Known, Lie};
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{blank, kill, obj_pv, room, word};
use ctmir::sem_eff::{EEnv, Er, Mem, Obj, AB, PV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::{block_of, heap_alloc, realloc, refused};
#[cfg(verus_keep_ghost)]
use heap::model::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

// ---- the frame ----

/// The bytes `d` are no object's that is seen, nor the allocator's to give or write.
pub open spec fn clear(kn: Known, mem: Mem, l: Lie, s: MState, d: spec_fn(int) -> bool) -> bool {
    forall|x: int| #[trigger] d(x) ==> (l.heap ==> !loose(s, kn.recs, x)) && forall|k: nat| #[trigger] seen(mem, l, k) ==> !within(extent(mem, l, k), x)
}

/// Between `s` and `u` no memory but bytes of `d` changed.
pub open spec fn aside(s: MState, u: MState, d: spec_fn(int) -> bool) -> bool {
    &&& u.wr == s.wr && u.mem.dom() == s.mem.dom()
    &&& forall|x: u64| s.mem.dom().contains(x) && #[trigger] u.mem[x] != s.mem[x] ==> d(x as int) && s.wr.contains(x)
}

/// Writes to the frame change nothing that MIR knows of.
#[verifier::spinoff_prover]
pub proof fn thm_aside(kn: Known, mem: Mem, l: Lie, s: MState, u: MState, d: spec_fn(int) -> bool)
    requires mem_rep(kn, mem, l, s), whole_objs(mem), clear(kn, mem, l, s, d), aside(s, u, d),
    ensures mem_rep(kn, mem, l, u), clear(kn, mem, l, u, d), l.heap ==> view(u, kn.recs) == view(s, kn.recs),
{
    hide(housed);
    hide(bytes_rep);
    hide(byte_rep);
    let hit = |j: nat, i: int| false;
    assert(l.heap ==> heap_ok(s, kn.recs)) by { reveal(housed); }
    assert forall|j: nat| #[trigger] seen(mem, l, j) implies obj_wrote(kn, mem, l, mem, s, u, j, hit) by {
        let (o, a) = (mem.objs[j as int], (l.at)(j)->Some_0 as int);
        lemma_extent(kn, mem, l, s, j);
        assert(obj_rep(kn, mem, l, o, a as nat, s));
        assert forall|i: int| 0 <= i < o.size implies u.mem[#[trigger] wrap(a + i)] == s.mem[wrap(a + i)] by {
            let x = wrap(a + i);
            assert(s.mem.dom().contains(wrap(a as u64 + i)));
            assert(within(extent(mem, l, j), x as int));
        }
    }
    assert forall|x: u64| s.mem.dom().contains(x) && #[trigger] u.mem[x] != s.mem[x] implies s.wr.contains(x) && (l.heap ==> !crate::alloc_rep::own(s, kn.recs, x as int)) by { assert(d(x as int)); }
    thm_wrote(kn, mem, l, mem, s, u, hit);
    if l.heap {
        assert forall|a: u64| #[trigger] crate::alloc_rep::own(s, kn.recs, a as int) implies u.mem[a] == s.mem[a] by {
            lemma_own_there(s, kn.recs, a);
            if u.mem[a] != s.mem[a] { assert(d(a as int)); }
        }
        lemma_own_same(s, u, kn.recs);
    }
}

// ---- filling an object ----

pub open spec fn with_bytes(mem: Mem, id: nat, bs: Seq<AB>) -> Mem { Mem { objs: mem.objs.update(id as int, Obj { bytes: bs, ..mem.objs[id as int] }), ..mem } }

/// The machine wrote object `id`, and nothing else; `bs` is what MIR has there now.
#[verifier::spinoff_prover]
pub proof fn thm_fill(kn: Known, mem: Mem, l: Lie, s: MState, t: MState, id: nat, bs: Seq<AB>)
    requires
        mem_rep(kn, mem, l, s), whole_objs(mem), seen(mem, l, id), mem.objs[id as int].wr, bs.len() == mem.objs[id as int].size, t.wr == s.wr, t.mem.dom() == s.mem.dom(),
        forall|x: u64| s.mem.dom().contains(x) && #[trigger] t.mem[x] != s.mem[x] ==> (l.at)(id)->Some_0 <= x < (l.at)(id)->Some_0 + mem.objs[id as int].size,
        bytes_rep(kn, mem, l, bs, mem.objs[id as int].addr, mem_rd(t.mem, (l.at)(id)->Some_0 as int)),
    ensures
        mem_rep(kn, with_bytes(mem, id, bs), l, t), whole_objs(with_bytes(mem, id, bs)), forall|top: int| #[trigger] low(mem, l, top) ==> low(with_bytes(mem, id, bs), l, top),
        forall|p: PV, x: nat| #[trigger] ptr_rep(kn, with_bytes(mem, id, bs), l, p, x) == ptr_rep(kn, mem, l, p, x),
        l.heap ==> view(t, kn.recs) == view(s, kn.recs) && heap_ok(t, kn.recs) && forall|y: int| #[trigger] loose(t, kn.recs, y) == loose(s, kn.recs, y),
{
    hide(housed);
    hide(byte_rep);
    hide(heap_ok);
    hide(crate::alloc_rep::own);
    let (mem2, hit, b) = (with_bytes(mem, id, bs), |j: nat, i: int| j == id, (l.at)(id)->Some_0 as int);
    assert(!frozen(mem, id));
    lemma_extent(kn, mem, l, s, id);
    assert forall|x: u64| s.mem.dom().contains(x) && #[trigger] t.mem[x] != s.mem[x] implies s.wr.contains(x) && (l.heap ==> !crate::alloc_rep::own(s, kn.recs, x as int)) by {
        assert(within(extent(mem, l, id), x as int));
        if l.heap { lemma_seen_tight(kn, mem, l, s, id, x as int); }
        assert(crate::state::writable(s, b as u64, mem.objs[id as int].size));
        assert(wrap(b as u64 + (x - b)) == x);
    }
    assert forall|j: nat| #[trigger] seen(mem, l, j) implies obj_wrote(kn, mem, l, mem2, s, t, j, hit) by {
        let (o, a) = (mem.objs[j as int], (l.at)(j)->Some_0 as int);
        lemma_extent(kn, mem, l, s, j);
        assert(obj_rep(kn, mem, l, o, a as nat, s));
        if j != id {
            assert forall|i: int| 0 <= i < o.size implies t.mem[#[trigger] wrap(a + i)] == s.mem[wrap(a + i)] by {
                let x = wrap(a + i);
                assert(s.mem.dom().contains(wrap(a as u64 + i)));
                if t.mem[x] != s.mem[x] { assert(within(extent(mem, l, j), x as int) && within(extent(mem, l, id), x as int) && off(extent(mem, l, j), extent(mem, l, id))); }
            }
        }
    }
    thm_wrote(kn, mem, l, mem2, s, t, hit);
    if l.heap {
        let hp = kn.recs;
        assert(heap_ok(s, hp)) by { reveal(housed); }
        assert forall|a: u64| #[trigger] crate::alloc_rep::own(s, hp, a as int) implies t.mem[a] == s.mem[a] by {
            lemma_own_there(s, hp, a);
        }
        lemma_own_same(s, t, hp);
    }
}

// ---- the new block and the frame ----

/// The frame is clear of the block a request was given.
proof fn lemma_clear_new(kn: Known, mem: Mem, l: Lie, s: MState, t: MState, n: u64, al: u64, x: nat, bytes: Seq<AB>, d: spec_fn(int) -> bool)
    requires
        mem_rep(kn, mem, l, s), l.heap, n >= 1, al >= 1, heap_call(s, t, kn.recs, Req::Alloc { size: n, align: al }), step(view(s, kn.recs), Req::Alloc { size: n, align: al }).1 != 0,
        clear(kn, mem, l, s, d),
    ensures clear(kn, with_obj(mem, x, n as nat, al as nat, bytes), lie_with(l, mem.objs.len(), step(view(s, kn.recs), Req::Alloc { size: n, align: al }).1), t, d),
{
    hide(loose);
    hide(heap_ok);
    hide(crate::alloc_rep::own);
    hide(view);
    hide(cls_of);
    hide(h_alloc);
    let (hp, id) = (kn.recs, mem.objs.len());
    assert(heap_ok(s, hp)) by { reveal(mem_rep); }
    let a = step(view(s, hp), Req::Alloc { size: n, align: al }).1;
    let (mem2, l2) = (with_obj(mem, x, n as nat, al as nat, bytes), lie_with(l, id, a));
    assert forall|y: int| #[trigger] d(y) implies !loose(t, hp, y) && forall|k: nat| #[trigger] seen(mem2, l2, k) ==> !within(extent(mem2, l2, k), y) by {
        if loose(t, hp, y) { lemma_loose_less(s, t, hp, n, al, y); }
        assert forall|k: nat| #[trigger] seen(mem2, l2, k) implies !within(extent(mem2, l2, k), y) by {
            if k == id {
                if within(extent(mem2, l2, k), y) { lemma_new_loose(s, hp, n, al, view(t, hp), a, y); }
            } else { assert(seen(mem, l, k)); assert(extent(mem2, l2, k) == extent(mem, l, k)); }
        }
    }
}

/// What the machine did for a request of `n` bytes: `s` to `u` its frame, `u` to `t` the allocator; then, if it was given the block `a`, its frame again up to
/// `v`, and `v` to `w` the block's bytes.
pub open spec fn got_block(hp: u64, s: MState, u: MState, t: MState, v: MState, w: MState, n: u64, al: u64, a: u64, d: spec_fn(int) -> bool) -> bool {
    &&& aside(s, u, d) && heap_call(u, t, hp, Req::Alloc { size: n, align: al }) && a == step(view(s, hp), Req::Alloc { size: n, align: al }).1 && a != 0
    &&& aside(t, v, d) && w.wr == v.wr && w.mem.dom() == v.mem.dom() && forall|x: u64| v.mem.dom().contains(x) && #[trigger] w.mem[x] != v.mem[x] ==> a <= x < a + n
}

/// The object made, with the bytes `bs`.
#[verifier::spinoff_prover]
proof fn lemma_made(kn: Known, mem: Mem, l: Lie, s: MState, u: MState, t: MState, v: MState, w: MState, top: int, n: u64, al: u64, k: nat, bs: Seq<AB>, a: u64, d: spec_fn(int) -> bool) -> (x: nat)
    requires
        mem_rep(kn, mem, l, s), l.heap, whole_objs(mem), low(mem, l, top), top <= heap_base(), n >= 1, al == pow2(k), clear(kn, mem, l, s, d),
        got_block(kn.recs, s, u, t, v, w, n, al, a, d), bs.len() == n, bytes_rep(kn, mem, l, bs, a as nat, mem_rd(w.mem, a as int)),
    ensures ({
        let (mem2, l2) = (with_obj(mem, x, n as nat, al as nat, bs), lie_with(l, mem.objs.len(), a));
        &&& x == mir_at(view(t, kn.recs), cls_of(n, al), a) && x > 0 && room(mem, x, n as nat, al as nat)
        &&& mem_rep(kn, mem2, l2, w) && whole_objs(mem2) && low(mem2, l2, top)
        &&& ptr_rep(kn, mem2, l2, obj_pv(x, mem.objs.len()), a as nat)
        &&& forall|p: PV, y: nat| #[trigger] ptr_rep(kn, mem, l, p, y) ==> ptr_rep(kn, mem2, l2, p, y)
        &&& view(w, kn.recs) == view(t, kn.recs)
    }),
{
    hide(mem_rep);
    hide(whole_objs);
    hide(low);
    hide(room);
    hide(clear);
    hide(ptr_rep);
    hide(cls_of);
    hide(h_alloc);
    hide(view);
    hide(heap_ok);
    hide(crate::alloc_rep::own);
    hide(mir_at);
    let (hp, id, un) = (kn.recs, mem.objs.len(), blank(n as nat));
    vstd::arithmetic::power2::lemma_pow2_pos(k);
    thm_aside(kn, mem, l, s, u, d);
    let x = mir_at(view(t, hp), cls_of(n, al), a);
    thm_alloc(kn, mem, l, u, t, top, n, al, k, un);
    let x = x as nat;
    let (m1, l2) = (with_obj(mem, x, n as nat, al as nat, un), lie_with(l, id, a));
    lemma_clear_new(kn, mem, l, u, t, n, al, x, un, d);
    thm_aside(kn, m1, l2, t, v, d);
    assert(seen(m1, l2, id));
    assert(x % 8 == a % 8) by { lemma_phase_of(kn, m1, l2, v, id); }
    assert(bytes_rep(kn, m1, l2, bs, x, mem_rd(w.mem, a as int))) by {
        crate::ef_mem::lemma_phase(kn, mem, l, bs, a as nat, x, mem_rd(w.mem, a as int));
        lemma_bytes_kept(kn, mem, l, m1, l2, bs, x, mem_rd(w.mem, a as int), mem_rd(w.mem, a as int));
    }
    thm_fill(kn, m1, l2, v, w, id, bs);
    assert(with_bytes(m1, id, bs) =~= with_obj(mem, x, n as nat, al as nat, bs)) by {
        assert(with_bytes(m1, id, bs).objs =~= with_obj(mem, x, n as nat, al as nat, bs).objs);
    }
    x
}

/// The answer that both sides give for a block.
pub open spec fn given(kn: Known, mem: Mem, l: Lie, mem2: Mem, l2: Lie, w: MState, top: int, x: nat, id: nat, a: u64) -> bool {
    &&& mem_rep(kn, mem2, l2, w) && l2.heap && whole_objs(mem2) && low(mem2, l2, top) && ptr_rep(kn, mem2, l2, obj_pv(x, id), a as nat)
    &&& forall|p: PV, y: nat| #[trigger] ptr_rep(kn, mem, l, p, y) ==> ptr_rep(kn, mem2, l2, p, y)
}

pub open spec fn zeros(n: nat) -> Seq<AB> { Seq::new(n, |_i: int| AB::By(0, None)) }

/// **`__rust_alloc_zeroed`, granted**: with the address of the block in `e.heap`, MIR's step makes the object the machine has.
#[verifier::spinoff_prover]
pub proof fn thm_zeroed(kn: Known, mem: Mem, l: Lie, s: MState, u: MState, t: MState, v: MState, w: MState, top: int, n: u64, al: u64, k: nat, a: u64, d: spec_fn(int) -> bool)
    -> (r: (nat, Mem, Lie))
    requires
        mem_rep(kn, mem, l, s), l.heap, whole_objs(mem), low(mem, l, top), top <= heap_base(), n >= 1, al == pow2(k), clear(kn, mem, l, s, d),
        got_block(kn.recs, s, u, t, v, w, n, al, a, d), forall|x: u64| a <= x < a + n ==> #[trigger] w.mem[x] == 0,
    ensures
        given(kn, mem, l, r.1, r.2, w, top, r.0, mem.objs.len(), a), stays(mem, l, r.1, r.2), r.1 != mem,
        forall|e: EEnv| (#[trigger] e.heap)(ctmir::sem_eff::mshape(mem), n as nat, al as nat) == Some(r.0) ==>
            heap_alloc(e, mem, n as nat, al as nat, zeros(n as nat)) == Ok::<(Mem, PV), Er>((r.1, obj_pv(r.0, mem.objs.len()))),
{
    hide(mem_rep);
    hide(heap_alloc);
    hide(room);
    hide(low);
    let bs = zeros(n as nat);
    vstd::arithmetic::power2::lemma_pow2_pos(k);
    assert(a + n <= u64::MAX) by { lemma_given_end(kn, mem, l, s, u, t, v, w, n, al, a, d); }
    assert forall|i: int| 0 <= i < bs.len() implies #[trigger] byte_rep(kn, mem, l, bs, a as nat, i, mem_rd(w.mem, a as int)) by { assert(w.mem[(a + i) as u64] == 0); assert(wrap(a + i) == a + i); }
    let x = lemma_made(kn, mem, l, s, u, t, v, w, top, n, al, k, bs, a, d);
    vstd::arithmetic::power2::lemma_pow2_pos(k);
    let mem2 = with_obj(mem, x, n as nat, al as nat, bs);
    assert(x + n <= u64::MAX) by { reveal(room); }
    lemma_stays_made(mem, l, x, n as nat, al as nat, bs, a);
    assert forall|e: EEnv| (#[trigger] e.heap)(ctmir::sem_eff::mshape(mem), n as nat, al as nat) == Some(x) implies
        heap_alloc(e, mem, n as nat, al as nat, bs) == Ok::<(Mem, PV), Er>((mem2, obj_pv(x, mem.objs.len()))) by { lemma_mir_alloc(e, mem, x, n as nat, al as nat, bs); }
    (x, mem2, lie_with(l, mem.objs.len(), a))
}

/// **`__rust_alloc`, granted**: the same with bytes of which MIR says nothing.
#[verifier::spinoff_prover]
pub proof fn thm_plain(kn: Known, mem: Mem, l: Lie, s: MState, u: MState, t: MState, g: MState, top: int, n: u64, al: u64, k: nat, a: u64, d: spec_fn(int) -> bool) -> (r: (nat, Mem, Lie))
    requires
        mem_rep(kn, mem, l, s), l.heap, whole_objs(mem), low(mem, l, top), top <= heap_base(), n >= 1, al == pow2(k), clear(kn, mem, l, s, d), got_block(kn.recs, s, u, t, g, g, n, al, a, d),
    ensures
        given(kn, mem, l, r.1, r.2, g, top, r.0, mem.objs.len(), a), stays(mem, l, r.1, r.2), r.1 != mem,
        forall|e: EEnv| (#[trigger] e.heap)(ctmir::sem_eff::mshape(mem), n as nat, al as nat) == Some(r.0) ==>
            heap_alloc(e, mem, n as nat, al as nat, blank(n as nat)) == Ok::<(Mem, PV), Er>((r.1, obj_pv(r.0, mem.objs.len()))),
{
    hide(mem_rep);
    hide(heap_alloc);
    hide(room);
    hide(low);
    let bs = blank(n as nat);
    vstd::arithmetic::power2::lemma_pow2_pos(k);
    assert forall|i: int| 0 <= i < bs.len() implies #[trigger] byte_rep(kn, mem, l, bs, a as nat, i, mem_rd(g.mem, a as int)) by {}
    let x = lemma_made(kn, mem, l, s, u, t, g, g, top, n, al, k, bs, a, d);
    let mem2 = with_obj(mem, x, n as nat, al as nat, bs);
    assert(x + n <= u64::MAX) by { reveal(room); }
    lemma_stays_made(mem, l, x, n as nat, al as nat, bs, a);
    assert forall|e: EEnv| (#[trigger] e.heap)(ctmir::sem_eff::mshape(mem), n as nat, al as nat) == Some(x) implies
        heap_alloc(e, mem, n as nat, al as nat, bs) == Ok::<(Mem, PV), Er>((mem2, obj_pv(x, mem.objs.len()))) by { lemma_mir_alloc(e, mem, x, n as nat, al as nat, bs); }
    (x, mem2, lie_with(l, mem.objs.len(), a))
}

/// A block that was given ends in the address space.
proof fn lemma_given_end(kn: Known, mem: Mem, l: Lie, s: MState, u: MState, t: MState, v: MState, w: MState, n: u64, al: u64, a: u64, d: spec_fn(int) -> bool)
    requires mem_rep(kn, mem, l, s), l.heap, whole_objs(mem), n >= 1, al >= 1, clear(kn, mem, l, s, d), got_block(kn.recs, s, u, t, v, w, n, al, a, d),
    ensures a + n <= u64::MAX, live(view(t, kn.recs), cls_of(n, al), a), heap_ok(t, kn.recs), heap_ok(u, kn.recs), view(u, kn.recs) == view(s, kn.recs),
{
    hide(heap_ok);
    hide(view);
    hide(clear);
    thm_aside(kn, mem, l, s, u, d);
    assert(heap_ok(u, kn.recs));
    lemma_new_block(u, t, kn.recs, n, al, a);
}

// ---- realloc ----

/// The bytes of a block of `n` bytes after `realloc` to `n2`.
pub open spec fn moved(old: Seq<AB>, n: nat, n2: nat) -> Seq<AB> { Seq::new(n2, |i: int| if i < n { old[i] } else { AB::Un }) }

/// The bytes that were copied stand for what they stood for; a pointer that the new size cuts is one no more.
proof fn lemma_moved(kn: Known, mem: Mem, l: Lie, old: Seq<AB>, n2: nat, ph: nat, f: spec_fn(int) -> u8, g: spec_fn(int) -> u8)
    requires bytes_rep(kn, mem, l, old, ph, f), forall|i: int| 0 <= i < old.len() && i < n2 ==> #[trigger] g(i) == f(i),
    ensures bytes_rep(kn, mem, l, moved(old, old.len(), n2), ph, g),
{
    hide(ptr_rep);
    let bs = moved(old, old.len(), n2);
    assert forall|i: int| 0 <= i < bs.len() implies #[trigger] byte_rep(kn, mem, l, bs, ph, i, g) by {
        if i < old.len() {
            assert(byte_rep(kn, mem, l, old, ph, i, f));
            assert(g(i) == f(i));
            if word_at(bs, ph, i) is Some {
                let j = word_of(ph, i);
                lemma_no_fresh(old, n2, ph, i);
                assert(bs.subrange(j, j + 8) =~= old.subrange(j, j + 8));
                lemma_rd_same(g, f, j, 8);
            }
        }
    }
}

/// A word that holds a pointer whole has none of the bytes added.
proof fn lemma_no_fresh(old: Seq<AB>, n2: nat, ph: nat, i: int)
    requires word_at(moved(old, old.len(), n2), ph, i) is Some, 0 <= i < old.len(), i < n2,
    ensures 0 <= word_of(ph, i), word_of(ph, i) + 8 <= old.len(), word_of(ph, i) + 8 <= n2,
{
    let (bs, j) = (moved(old, old.len(), n2), word_of(ph, i));
    if j + 8 > old.len() { assert(bs.subrange(j, j + 8)[7] == AB::Un); }
}

proof fn lemma_phase_of(kn: Known, mem: Mem, l: Lie, s: MState, id: nat)
    requires mem_rep(kn, mem, l, s), seen(mem, l, id),
    ensures mem.objs[id as int].addr % 8 == (l.at)(id)->Some_0 % 8,
{
    hide(housed);
    hide(bytes_rep);
    assert(obj_rep(kn, mem, l, mem.objs[id as int], (l.at)(id)->Some_0, s));
}

/// Every block begins at a multiple of 16.
proof fn lemma_block_even(h: HeapV, n: u64, al: u64, a: u64)
    requires live(h, cls_of(n, al), a), n >= 1, al >= 1,
    ensures a % 8 == 0,
{
    let b = cls_of(n, al);
    lemma_cls(n, al);
    vstd::arithmetic::power2::lemma2_to64();
    lemma_pow2_div(3, (b + 1) as nat);
    lemma_blk_pos(b);
    let (x, m) = (a as int, blk(b) as int);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x, m);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(m, 8);
    assert(x == 8 * ((m / 8) * (x / m))) by (nonlinear_arith) requires x == m * (x / m), m == 8 * (m / 8);
}

/// What the machine did to move block `p` of `n` bytes to `n2`: a new block, the old one's bytes, its frame up to `y`, and the old one back.
pub open spec fn moved_block(hp: u64, s: MState, u: MState, t: MState, v: MState, w: MState, y: MState, f: MState, p: u64, n: u64, al: u64, n2: u64, a: u64, d: spec_fn(int) -> bool) -> bool {
    &&& got_block(hp, s, u, t, v, w, n2, al, a, d) && forall|i: int| 0 <= i < n && i < n2 ==> #[trigger] w.mem[wrap(a + i)] == v.mem[wrap(p + i)]
    &&& aside(w, y, d) && heap_call(y, f, hp, Req::Free { ptr: p, size: n, align: al })
}

proof fn lemma_swap(mem: Mem, id: nat, x: nat, n: nat, al: nat, bs: Seq<AB>)
    requires id < mem.objs.len(), room(mem, x, n, al),
    ensures kill(with_obj(mem, x, n, al, bs), id) == with_obj(kill(mem, id), x, n, al, bs), room(kill(mem, id), x, n, al),
{
    assert(kill(with_obj(mem, x, n, al, bs), id).objs =~= with_obj(kill(mem, id), x, n, al, bs).objs);
    assert forall|q: int| 0 <= q < kill(mem, id).objs.len() && (#[trigger] kill(mem, id).objs[q]).live && kill(mem, id).objs[q].size > 0 && n > 0
        implies ctmir::sem_heap::apart(x, n, kill(mem, id).objs[q].addr, kill(mem, id).objs[q].size) by { assert(mem.objs[q].live && mem.objs[q].size > 0); }
}

/// The old block's bytes, from the start to when they are copied.
proof fn lemma_old_bytes(kn: Known, mem: Mem, l: Lie, s: MState, u: MState, t: MState, v: MState, w: MState, id: nat, n2: u64, al: u64, a: u64, d: spec_fn(int) -> bool)
    requires
        mem_rep(kn, mem, l, s), l.heap, whole_objs(mem), clear(kn, mem, l, s, d), n2 >= 1, al >= 1, got_block(kn.recs, s, u, t, v, w, n2, al, a, d), seen(mem, l, id),
    ensures bytes_rep(kn, mem, l, mem.objs[id as int].bytes, mem.objs[id as int].addr, mem_rd(v.mem, (l.at)(id)->Some_0 as int)),
{
    hide(housed);
    hide(bytes_rep);
    hide(heap_ok);
    hide(loose);
    hide(view);
    hide(ptr_rep);
    let (o, b, r) = (mem.objs[id as int], (l.at)(id)->Some_0 as int, Req::Alloc { size: n2, align: al });
    thm_aside(kn, mem, l, s, u, d);
    lemma_extent(kn, mem, l, s, id);
    assert(obj_rep(kn, mem, l, o, b as nat, u));
    assert forall|i: int| 0 <= i < o.bytes.len() implies #[trigger] mem_rd(u.mem, b)(i) == mem_rd(v.mem, b)(i) by {
        let x = wrap(b + i);
        assert(u.mem.dom().contains(wrap(b as u64 + i)));
        assert(within(extent(mem, l, id), x as int));
        lemma_seen_tight(kn, mem, l, u, id, x as int);
        assert(!crate::alloc_rep::own(u, kn.recs, x as int)) by { reveal(loose); }
        assert(t.mem[x] == u.mem[x]);
        if v.mem[x] != t.mem[x] { assert(d(x as int)); }
    }
    assert(ptrs_kept(kn, mem, l, mem, l));
    lemma_bytes_kept(kn, mem, l, mem, l, o.bytes, o.addr, mem_rd(u.mem, b), mem_rd(v.mem, b));
}

/// A block given back is not the frame's.
proof fn lemma_clear_freed(kn: Known, mem: Mem, l: Lie, y: MState, f: MState, id: nat, d: spec_fn(int) -> bool)
    requires
        mem_rep(kn, mem, l, y), clear(kn, mem, l, y, d), l.heap, is_block(mem, l, id), (l.at)(id) is Some,
        heap_call(y, f, kn.recs, Req::Free { ptr: (l.block)(id)->Some_0, size: mem.objs[id as int].size as u64, align: mem.objs[id as int].align as u64 }),
    ensures clear(kn, kill(mem, id), l, f, d),
{
    hide(heap_ok);
    hide(bytes_rep);
    hide(loose);
    hide(heap_call);
    let (hp, mem2, o, a) = (kn.recs, kill(mem, id), mem.objs[id as int], (l.block)(id)->Some_0);
    assert(seen(mem, l, id));
    assert(extent(mem, l, id) == (a as int, blk(cls(o)) as int));
    assert forall|x: int| #[trigger] d(x) implies !loose(f, hp, x) && forall|j: nat| #[trigger] seen(mem2, l, j) ==> !within(extent(mem2, l, j), x) by {
        assert(!within(extent(mem, l, id), x));
        if loose(f, hp, x) { lemma_loose_freed(y, f, hp, a, o.size as u64, o.align as u64, x); }
        assert forall|j: nat| #[trigger] seen(mem2, l, j) implies !within(extent(mem2, l, j), x) by { assert(seen(mem, l, j) && extent(mem2, l, j) == extent(mem, l, j)); }
    }
}

/// Nor is anything after a request that was refused.
proof fn lemma_clear_refused(kn: Known, mem: Mem, l: Lie, u: MState, t: MState, n: u64, al: u64, d: spec_fn(int) -> bool)
    requires mem_rep(kn, mem, l, u), clear(kn, mem, l, u, d), l.heap, n >= 1, al >= 1, heap_call(u, t, kn.recs, Req::Alloc { size: n, align: al }),
    ensures clear(kn, refused(mem), l, t, d),
{
    hide(heap_ok);
    hide(bytes_rep);
    hide(loose);
    hide(heap_call);
    assert(heap_ok(u, kn.recs));
    assert forall|x: int| #[trigger] d(x) implies !loose(t, kn.recs, x) && forall|j: nat| #[trigger] seen(refused(mem), l, j) ==> !within(extent(refused(mem), l, j), x) by {
        if loose(t, kn.recs, x) { lemma_loose_less(u, t, kn.recs, n, al, x); }
        assert forall|j: nat| #[trigger] seen(refused(mem), l, j) implies !within(extent(refused(mem), l, j), x) by { assert(seen(mem, l, j)); }
    }
}

/// **A request refused, in a function with a frame**: `s` to `u` and `t` to `g` are the frame's.
#[verifier::spinoff_prover]
pub proof fn thm_down(kn: Known, mem: Mem, l: Lie, s: MState, u: MState, t: MState, g: MState, top: int, n: u64, al: u64, d: spec_fn(int) -> bool)
    requires
        mem_rep(kn, mem, l, s), l.heap, whole_objs(mem), low(mem, l, top), clear(kn, mem, l, s, d), n >= 1, al >= 1, aside(s, u, d),
        heap_call(u, t, kn.recs, Req::Alloc { size: n, align: al }), step(view(s, kn.recs), Req::Alloc { size: n, align: al }).1 == 0, aside(t, g, d),
    ensures
        mem_rep(kn, refused(mem), l, g), whole_objs(refused(mem)), low(refused(mem), l, top),
        forall|p: PV, y: nat| #[trigger] ptr_rep(kn, mem, l, p, y) ==> ptr_rep(kn, refused(mem), l, p, y),
{
    hide(mem_rep);
    hide(clear);
    hide(heap_call);
    hide(view);
    hide(low);
    hide(ptr_rep);
    thm_aside(kn, mem, l, s, u, d);
    thm_refused(kn, mem, l, u, t, top, n, al);
    lemma_clear_refused(kn, mem, l, u, t, n, al, d);
    thm_aside(kn, refused(mem), l, t, g, d);
}

/// **A block given back**, between writes to the frame.
pub proof fn thm_gone(kn: Known, mem: Mem, l: Lie, s: MState, u: MState, t: MState, g: MState, top: int, id: nat, d: spec_fn(int) -> bool)
    requires
        mem_rep(kn, mem, l, s), l.heap, whole_objs(mem), low(mem, l, top), clear(kn, mem, l, s, d), is_block(mem, l, id), (l.at)(id) is Some, aside(s, u, d),
        heap_call(u, t, kn.recs, Req::Free { ptr: (l.block)(id)->Some_0, size: mem.objs[id as int].size as u64, align: mem.objs[id as int].align as u64 }), aside(t, g, d),
    ensures
        mem_rep(kn, kill(mem, id), l, g), whole_objs(kill(mem, id)), low(kill(mem, id), l, top),
        forall|p: PV, y: nat| #[trigger] ptr_rep(kn, mem, l, p, y) ==> ptr_rep(kn, kill(mem, id), l, p, y),
{
    hide(mem_rep);
    hide(clear);
    hide(heap_call);
    hide(view);
    hide(low);
    hide(ptr_rep);
    thm_aside(kn, mem, l, s, u, d);
    thm_free(kn, mem, l, u, t, top, id);
    lemma_clear_freed(kn, mem, l, u, t, id, d);
    thm_aside(kn, kill(mem, id), l, t, g, d);
}

/// The object is there, and so is the old one, until it is given back.
#[verifier::spinoff_prover]
proof fn lemma_given_back(kn: Known, mem: Mem, l: Lie, mem1: Mem, l1: Lie, w: MState, y: MState, f: MState, top: int, id: nat, x: nat, a: u64, d: spec_fn(int) -> bool)
    requires
        given(kn, mem, l, mem1, l1, w, top, x, mem.objs.len(), a), l1.heap, clear(kn, mem1, l1, w, d), aside(w, y, d), is_block(mem1, l1, id), (l1.at)(id) is Some,
        id < mem.objs.len(), mem1.objs.len() == mem.objs.len() + 1,
        heap_call(y, f, kn.recs, Req::Free { ptr: (l1.block)(id)->Some_0, size: mem1.objs[id as int].size as u64, align: mem1.objs[id as int].align as u64 }),
    ensures given(kn, mem, l, kill(mem1, id), l1, f, top, x, mem.objs.len(), a), clear(kn, kill(mem1, id), l1, f, d),
{
    hide(mem_rep);
    hide(whole_objs);
    hide(low);
    hide(clear);
    hide(heap_call);
    hide(ptr_rep);
    thm_aside(kn, mem1, l1, w, y, d);
    thm_free(kn, mem1, l1, y, f, top, id);
    lemma_clear_freed(kn, mem1, l1, y, f, id, d);
}

/// **`__rust_realloc`, granted**: with the new block's address in `e.heap`, MIR's step leaves what the machine has.
#[verifier::spinoff_prover]
pub proof fn thm_realloc(
    kn: Known, mem: Mem, l: Lie, s: MState, u: MState, t: MState, v: MState, w: MState, y: MState, f: MState, top: int, q: PV, p: u64, n: u64, al: u64, n2: u64, k: nat, a: u64, id: nat,
    d: spec_fn(int) -> bool,
) -> (r: (nat, Mem, Lie))
    requires
        mem_rep(kn, mem, l, s), l.heap, whole_objs(mem), low(mem, l, top), top <= heap_base(), n2 >= 1, al == pow2(k), clear(kn, mem, l, s, d),
        moved_block(kn.recs, s, u, t, v, w, y, f, p, n, al, n2, a, d),
        is_block(mem, l, id), (l.at)(id) == Some(p as nat), (l.block)(id) == Some(p), mem.objs[id as int].size == n, mem.objs[id as int].align == al,
    ensures
        given(kn, mem, l, r.1, r.2, f, top, r.0, mem.objs.len(), a), clear(kn, r.1, r.2, f, d), stays(mem, l, r.1, r.2), r.1 != mem,
        forall|e: EEnv| block_of(e, mem, q, n as nat, al as nat) == Ok::<nat, Er>(id) && (#[trigger] e.heap)(ctmir::sem_eff::mshape(kill(mem, id)), n2 as nat, al as nat) == Some(r.0) ==>
            realloc(e, mem, q, n as nat, al as nat, n2 as nat) == Ok::<(Mem, PV), Er>((r.1, obj_pv(r.0, mem.objs.len()))),
{
    hide(mem_rep);
    hide(clear);
    hide(heap_alloc);
    hide(block_of);
    hide(room);
    hide(low);
    hide(heap_call);
    hide(bytes_rep);
    hide(ptr_rep);
    hide(view);
    let (o, m2) = (mem.objs[id as int], mem.objs.len());
    vstd::arithmetic::power2::lemma_pow2_pos(k);
    assert(seen(mem, l, id));
    lemma_old_bytes(kn, mem, l, s, u, t, v, w, id, n2, al, a, d);
    let bs = moved(o.bytes, n as nat, n2 as nat);
    lemma_moved(kn, mem, l, o.bytes, n2 as nat, o.addr, mem_rd(v.mem, p as int), mem_rd(w.mem, a as int));
    assert(o.addr % 8 == a % 8) by {
        lemma_phase_of(kn, mem, l, s, id);
        lemma_block_live(kn, mem, l, s, id);
        lemma_block_even(view(s, kn.recs), n, al, p);
        lemma_given_end(kn, mem, l, s, u, t, v, w, n2, al, a, d);
        lemma_block_even(view(t, kn.recs), n2, al, a);
    }
    crate::ef_mem::lemma_phase(kn, mem, l, bs, o.addr, a as nat, mem_rd(w.mem, a as int));
    let x = lemma_made(kn, mem, l, s, u, t, v, w, top, n2, al, k, bs, a, d);
    let (mem1, l1) = (with_obj(mem, x, n2 as nat, al as nat, bs), lie_with(l, m2, a));
    lemma_clear_made(kn, mem, l, s, u, t, v, w, top, n2, al, k, x, bs, a, d);
    assert(is_block(mem1, l1, id) && mem1.objs[id as int] == o);
    lemma_given_back(kn, mem, l, mem1, l1, w, y, f, top, id, x, a, d);
    lemma_swap(mem, id, x, n2 as nat, al as nat, bs);
    let mem2 = kill(mem1, id);
    assert(x + n2 <= u64::MAX) by { reveal(room); }
    lemma_stays_moved(mem, l, x, n2 as nat, al as nat, bs, a, id);
    assert forall|e: EEnv| block_of(e, mem, q, n as nat, al as nat) == Ok::<nat, Er>(id) && (#[trigger] e.heap)(ctmir::sem_eff::mshape(kill(mem, id)), n2 as nat, al as nat) == Some(x) implies
        realloc(e, mem, q, n as nat, al as nat, n2 as nat) == Ok::<(Mem, PV), Er>((mem2, obj_pv(x, m2))) by {
        lemma_mir_alloc(e, kill(mem, id), x, n2 as nat, al as nat, bs);
        assert(Seq::new(n2 as nat, |i: int| if i < n { o.bytes[i] } else { AB::Un }) =~= bs);
    }
    (x, mem2, l1)
}

/// The frame is clear of both blocks once the bytes are in place.
#[verifier::spinoff_prover]
proof fn lemma_clear_made(kn: Known, mem: Mem, l: Lie, s: MState, u: MState, t: MState, v: MState, w: MState, top: int, n: u64, al: u64, k: nat, x: nat, bs: Seq<AB>, a: u64, d: spec_fn(int) -> bool)
    requires
        mem_rep(kn, mem, l, s), l.heap, whole_objs(mem), low(mem, l, top), top <= heap_base(), n >= 1, al == pow2(k), clear(kn, mem, l, s, d),
        got_block(kn.recs, s, u, t, v, w, n, al, a, d), bs.len() == n, mem_rep(kn, with_obj(mem, x, n as nat, al as nat, bs), lie_with(l, mem.objs.len(), a), w),
    ensures clear(kn, with_obj(mem, x, n as nat, al as nat, bs), lie_with(l, mem.objs.len(), a), w, d),
{
    hide(mem_rep);
    hide(loose);
    hide(heap_ok);
    hide(crate::alloc_rep::own);
    hide(view);
    hide(cls_of);
    hide(h_alloc);
    let (hp, id, un) = (kn.recs, mem.objs.len(), blank(n as nat));
    vstd::arithmetic::power2::lemma_pow2_pos(k);
    thm_aside(kn, mem, l, s, u, d);
    let c = cls_of(n, al);
    let x0 = mir_at(view(t, hp), c, a) as nat;
    thm_alloc(kn, mem, l, u, t, top, n, al, k, un);
    let (m1, l2) = (with_obj(mem, x0, n as nat, al as nat, un), lie_with(l, id, a));
    lemma_clear_new(kn, mem, l, u, t, n, al, x0, un, d);
    thm_aside(kn, m1, l2, t, v, d);
    assert(seen(m1, l2, id));
    assert forall|i: int| 0 <= i < un.len() implies #[trigger] byte_rep(kn, m1, l2, un, m1.objs[id as int].addr, i, mem_rd(w.mem, a as int)) by {}
    thm_fill(kn, m1, l2, v, w, id, un);
    let mem2 = with_obj(mem, x, n as nat, al as nat, bs);
    assert forall|j: nat| #[trigger] seen(mem2, l2, j) implies seen(m1, l2, j) && extent(mem2, l2, j) == extent(m1, l2, j) by {}
}

/// **`__rust_realloc`, refused**: the old block stays on both sides.
pub proof fn lemma_mir_refused(e: EEnv, mem: Mem, q: PV, n: nat, al: nat, n2: nat, id: nat)
    requires block_of(e, mem, q, n, al) == Ok::<nat, Er>(id), n2 > 0, al > 0, (e.heap)(ctmir::sem_eff::mshape(kill(mem, id)), n2, al) is None,
    ensures realloc(e, mem, q, n, al, n2) == Ok::<(Mem, PV), Er>((refused(mem), word(0))),
{
}

/// The allocator has the block.
pub proof fn lemma_block_live(kn: Known, mem: Mem, l: Lie, s: MState, id: nat)
    requires mem_rep(kn, mem, l, s), l.heap, is_block(mem, l, id),
    ensures
        mem.objs[id as int].size >= 1,
        live(view(s, kn.recs), cls_of(mem.objs[id as int].size as u64, mem.objs[id as int].align as u64), (l.block)(id)->Some_0),
{
    hide(heap_ok);
    hide(bytes_rep);
}

} // verus!
