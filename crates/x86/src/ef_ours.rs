//! **What is none of the allocator's** (docs/x86/calls.md §2.4). A cut may say what is in a place of the heap, as long as the allocator has not taken the bytes back. That depends on the machine's
//! memory alone (`ours`): it is so of every byte but the allocator's own and those of an area that are in no block handed out. A piece changes none of the allocator's bytes, so it is so of the same
//! bytes at its end as at its beginning, whatever objects die in MIR; giving a block back takes bytes away, and a new block brings its own, which were none before.
#[cfg(verus_keep_ghost)]
use crate::alloc_rep::heap_ok;
#[cfg(verus_keep_ghost)]
use crate::ef_leaf::{heap_call, lemma_seen_tight};
#[cfg(verus_keep_ghost)]
use crate::ef_seg::{on_copy, on_obj};
#[cfg(verus_keep_ghost)]
use crate::ef_wrote::{lemma_own_same, own_kept};
#[cfg(verus_keep_ghost)]
use crate::eff_abi::{loose, mem_rep, Known, Lie};
#[cfg(verus_keep_ghost)]
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::Mem;
use vstd::prelude::*;

verus! {

/// Some state with that memory: where the heap is, is a matter of the memory alone.
pub open spec fn of_mem(mm: Map<u64, u8>) -> MState { MState { mem: mm, ..arbitrary() } }

/// Byte `x` is none of the allocator's in the memory `mm`; if there is no `heap` yet, none is.
#[verifier::opaque]
pub open spec fn ours(kn: Known, heap: bool, mm: Map<u64, u8>, x: u64) -> bool { heap ==> !loose(of_mem(mm), kn.recs, x as int) }

/// The allocator has in `m2` what it has in `m1`.
pub open spec fn ours_same(kn: Known, heap: bool, m1: Map<u64, u8>, m2: Map<u64, u8>) -> bool { forall|x: u64| #[trigger] ours(kn, heap, m2, x) == ours(kn, heap, m1, x) }

/// What is ours after a step was before, with the same bytes, off the bytes `d`.
pub open spec fn lasting(kn: Known, m0: Map<u64, u8>, m1: Map<u64, u8>, d: spec_fn(int) -> bool) -> bool { forall|x: u64| #[trigger] ours(kn, true, m1, x) && m0.dom().contains(x) && !d(x as int) ==> ours(kn, true, m0, x) && m1[x] == m0[x] }

pub proof fn lemma_ours_is(kn: Known, heap: bool, s: MState, x: u64)
    ensures ours(kn, heap, s.mem, x) == (heap ==> !loose(s, kn.recs, x as int)),
{
    reveal(ours);
    let (o, hp) = (of_mem(s.mem), kn.recs);
    assert forall|b: int| 0 <= b < 64 implies #[trigger] crate::alloc_rep::view(o, hp)[b] == crate::alloc_rep::view(s, hp)[b] by { assert(crate::alloc_rep::class_v(o, hp, b).free =~= crate::alloc_rep::class_v(s, hp, b).free); }
    assert(crate::alloc_rep::view(o, hp) =~= crate::alloc_rep::view(s, hp));
    assert forall|b: int, a: int| #[trigger] crate::alloc_rep::in_stk(o, hp, b, a) == crate::alloc_rep::in_stk(s, hp, b, a) by {}
    assert(crate::alloc_rep::own(o, hp, x as int) == crate::alloc_rep::own(s, hp, x as int)) by {
        if crate::alloc_rep::own(o, hp, x as int) && !(hp <= x < hp + 4096) { let b = choose|b: int| 0 <= b < 64 && #[trigger] crate::alloc_rep::in_stk(o, hp, b, x as int); assert(crate::alloc_rep::in_stk(s, hp, b, x as int)); }
        if crate::alloc_rep::own(s, hp, x as int) && !(hp <= x < hp + 4096) { let b = choose|b: int| 0 <= b < 64 && #[trigger] crate::alloc_rep::in_stk(s, hp, b, x as int); assert(crate::alloc_rep::in_stk(o, hp, b, x as int)); }
    }
}

/// The objects that the machine has, and the image's copies of constants, are ours.
pub proof fn lemma_ours_objs(kn: Known, mem: Mem, l: Lie, s: MState)
    requires mem_rep(kn, mem, l, s),
    ensures forall|k: nat, x: u64| #[trigger] on_obj(mem, l, k, x) ==> ours(kn, l.heap, s.mem, x), forall|k: nat, a: nat, x: u64| #[trigger] on_copy(kn, mem, k, a, x) ==> ours(kn, l.heap, s.mem, x),
{
    hide(mem_rep);
    hide(loose);
    assert forall|k: nat, x: u64| #[trigger] on_obj(mem, l, k, x) implies ours(kn, l.heap, s.mem, x) by {
        lemma_ours_is(kn, l.heap, s, x);
        if l.heap { crate::ef_leaf::lemma_extent(kn, mem, l, s, k); lemma_seen_tight(kn, mem, l, s, k, x as int); }
    }
    assert forall|k: nat, a: nat, x: u64| #[trigger] on_copy(kn, mem, k, a, x) implies ours(kn, l.heap, s.mem, x) by {
        lemma_ours_is(kn, l.heap, s, x);
        if l.heap {
            crate::ef_call::lemma_copy_ro(kn, mem, l, s, k, a, x);
            assert(heap_ok(s, kn.recs)) by { reveal(mem_rep); }
            if loose(s, kn.recs, x as int) { lemma_loose_wr(s, kn.recs, x); }
        }
    }
}

/// What the allocator may write may be written.
pub proof fn lemma_loose_wr(s: MState, hp: u64, x: u64)
    requires heap_ok(s, hp), loose(s, hp, x as int),
    ensures s.wr.contains(x),
{
    use crate::alloc_rep::*;
    assert(rw_range(s, hp as int, 4096));
    if own(s, hp, x as int) {
        if !(hp <= x < hp + 4096) { let b = choose|b: int| 0 <= b < 64 && #[trigger] in_stk(s, hp, b, x as int); assert(cls_rep(s, hp, b)); assert(rw_range(s, rec_w(s, hp, b, 1) as int, stk_len(s, hp, b))); }
        assert(s.mem.dom().contains(x));
    } else {
        let b = choose|b: int| 0 <= b < 64 && (#[trigger] view(s, hp)[b]).lo <= x < view(s, hp)[b].end && !crate::eff_abi::in_block(view(s, hp), b, x as int);
        assert(cls_rep(s, hp, b));
        let (lo, end) = (rec_w(s, hp, b, 5), rec_w(s, hp, b, 3));
        assert(view(s, hp)[b].lo == lo && view(s, hp)[b].end == end);
        assert(rw_range(s, lo as int, end - lo));
        assert(s.mem.dom().contains(x));
    }
}

pub proof fn lemma_ours_kept(kn: Known, heap: bool, s: MState, t: MState)
    requires heap ==> heap_ok(s, kn.recs) && own_kept(s, t, kn.recs),
    ensures ours_same(kn, heap, s.mem, t.mem),
{
    if heap { lemma_own_same(s, t, kn.recs); }
    assert forall|x: u64| #[trigger] ours(kn, heap, t.mem, x) == ours(kn, heap, s.mem, x) by { lemma_ours_is(kn, heap, s, x); lemma_ours_is(kn, heap, t, x); }
}

/// The stack is ours.
pub proof fn lemma_ours_off(kn: Known, heap: bool, s: MState, x: u64)
    requires heap ==> !crate::alloc_rep::own(s, kn.recs, x as int) && !crate::ef_cut::areas(s, kn.recs, x as int),
    ensures ours(kn, heap, s.mem, x),
{
    lemma_ours_is(kn, heap, s, x);
}

// ---- a block given back ----

proof fn lemma_lasting_one(kn: Known, s: MState, t: MState, ptr: u64, size: u64, align: u64, d: spec_fn(int) -> bool)
    requires
        heap_ok(s, kn.recs), size >= 1, align >= 1, heap::model::live(crate::alloc_rep::view(s, kn.recs), heap::model::cls_of(size, align), ptr),
        heap_call(s, t, kn.recs, heap::model::Req::Free { ptr, size, align }),
    ensures lasting(kn, s.mem, t.mem, d),
{
    use crate::alloc_rep::*;
    let hp = kn.recs;
    let (h, h2) = (view(s, hp), view(t, hp));
    heap::model::theorem_free(h, ptr, size, align);
    assert forall|x: u64| #[trigger] ours(kn, true, t.mem, x) && s.mem.dom().contains(x) implies ours(kn, true, s.mem, x) && t.mem[x] == s.mem[x] by {
        lemma_ours_is(kn, true, s, x);
        lemma_ours_is(kn, true, t, x);
        if loose(s, hp, x as int) {
            if own(s, hp, x as int) { assert(own(t, hp, x as int)); } else {
                let b = choose|b: int| 0 <= b < 64 && (#[trigger] h[b]).lo <= x < h[b].end && !crate::eff_abi::in_block(h, b, x as int);
                assert(h2[b].lo == h[b].lo && h2[b].end == h[b].end);
                assert(crate::eff_abi::in_block(h2, b, x as int));
                let a = choose|a: u64| #[trigger] heap::model::live(h2, b, a) && a <= x < a + heap::model::blk(b);
                assert(heap::model::live(h, b, a));
            }
        }
        assert(!own(t, hp, x as int));
        assert(!own(s, hp, x as int));
    }
}

/// The same between writes to the frame `d`.
pub proof fn lemma_lasting_free(kn: Known, s: MState, u: MState, t: MState, g: MState, ptr: u64, size: u64, align: u64, d: spec_fn(int) -> bool)
    requires
        heap_ok(s, kn.recs), size >= 1, align >= 1, heap::model::live(crate::alloc_rep::view(s, kn.recs), heap::model::cls_of(size, align), ptr), crate::ef_stir::no_own(s, kn.recs, d),
        crate::ef_realloc::aside(s, u, d), heap_call(u, t, kn.recs, heap::model::Req::Free { ptr, size, align }), crate::ef_realloc::aside(t, g, d), crate::ef_stir::no_own(t, kn.recs, d), heap_ok(t, kn.recs),
    ensures lasting(kn, s.mem, g.mem, d),
{
    hide(heap_ok);
    hide(crate::alloc_rep::own);
    hide(crate::alloc_rep::view);
    hide(heap_call);
    lemma_ours_past(kn, s, u, d);
    lemma_lasting_one(kn, u, t, ptr, size, align, d);
    assert(t.mem.dom() == u.mem.dom()) by { reveal(heap_call); }
    lemma_ours_past(kn, t, g, d);
    assert forall|x: u64| #[trigger] ours(kn, true, g.mem, x) && s.mem.dom().contains(x) && !d(x as int) implies ours(kn, true, s.mem, x) && g.mem[x] == s.mem[x] by {
        assert(ours(kn, true, t.mem, x) && ours(kn, true, u.mem, x));
        assert(t.mem.dom().contains(x));
        assert(g.mem[x] == t.mem[x]);
        assert(t.mem[x] == u.mem[x]);
    }
}

// ---- a new block ----

/// What was none of the allocator's, off the bytes `d`, stays so with the same bytes, and the block of `z` bytes at `r` (0: there is none) meets none of it.
pub open spec fn grown(kn: Known, m0: Map<u64, u8>, m1: Map<u64, u8>, d: spec_fn(int) -> bool, r: u64, z: u64) -> bool {
    &&& r != 0 ==> r + z <= u64::MAX
    &&& forall|x: u64| #[trigger] ours(kn, true, m0, x) && m0.dom().contains(x) && !d(x as int) ==> ours(kn, true, m1, x) && m1[x] == m0[x] && !(r != 0 && r <= x < r + z)
}

/// A request, served or refused.
pub proof fn lemma_grown_one(kn: Known, s: MState, t: MState, d: spec_fn(int) -> bool, n: u64, al: u64)
    requires heap_ok(s, kn.recs), n >= 1, al >= 1, heap_call(s, t, kn.recs, heap::model::Req::Alloc { size: n, align: al }),
    ensures grown(kn, s.mem, t.mem, d, heap::model::step(crate::alloc_rep::view(s, kn.recs), heap::model::Req::Alloc { size: n, align: al }).1, n),
{
    use crate::alloc_rep::*;
    hide(heap_ok);
    hide(loose);
    hide(own);
    let hp = kn.recs;
    let q = heap::model::step(view(s, hp), heap::model::Req::Alloc { size: n, align: al });
    if q.1 != 0 { crate::ef_leaf::lemma_new_block(s, t, hp, n, al, q.1); }
    assert forall|x: u64| #[trigger] ours(kn, true, s.mem, x) && s.mem.dom().contains(x) && !d(x as int) implies ours(kn, true, t.mem, x) && t.mem[x] == s.mem[x] && !(q.1 != 0 && q.1 <= x < q.1 + n) by {
        lemma_ours_is(kn, true, s, x);
        lemma_ours_is(kn, true, t, x);
        assert(!own(s, hp, x as int)) by { reveal(loose); }
        if loose(t, hp, x as int) { crate::ef_leaf::lemma_loose_less(s, t, hp, n, al, x as int); }
        if q.1 != 0 && q.1 <= x < q.1 + n { crate::ef_leaf::lemma_new_loose(s, hp, n, al, q.0, q.1, x as int); }
    }
}

/// Writes that are none of the allocator's own bytes leave what is ours.
proof fn lemma_ours_past(kn: Known, s: MState, t: MState, e: spec_fn(int) -> bool)
    requires
        heap_ok(s, kn.recs), s.mem.dom() == t.mem.dom(), s.wr == t.wr, forall|x: int| #[trigger] e(x) ==> !crate::alloc_rep::own(s, kn.recs, x),
        forall|x: u64| s.mem.dom().contains(x) && #[trigger] t.mem[x] != s.mem[x] ==> e(x as int),
    ensures ours_same(kn, true, s.mem, t.mem), heap_ok(t, kn.recs), forall|x: int| crate::alloc_rep::own(t, kn.recs, x) == crate::alloc_rep::own(s, kn.recs, x), crate::alloc_rep::view(t, kn.recs) == crate::alloc_rep::view(s, kn.recs),
{
    hide(heap_ok);
    hide(crate::alloc_rep::own);
    assert forall|x: u64| #[trigger] crate::alloc_rep::own(s, kn.recs, x as int) implies t.mem[x] == s.mem[x] by { crate::ef_wrote::lemma_own_there(s, kn.recs, x); if t.mem[x] != s.mem[x] { assert(e(x as int)); } }
    lemma_own_same(s, t, kn.recs);
    lemma_ours_kept(kn, true, s, t);
}

/// `__rust_alloc_zeroed`: writes to its frame, a request, and writes to its frame and to the new block.
pub proof fn lemma_grown_zero(kn: Known, s: MState, u: MState, t: MState, v: MState, w: MState, d: spec_fn(int) -> bool, n: u64, al: u64, a: u64)
    requires heap_ok(s, kn.recs), n >= 1, al >= 1, crate::ef_stir::no_own(s, kn.recs, d), crate::ef_realloc::got_block(kn.recs, s, u, t, v, w, n, al, a, d),
    ensures grown(kn, s.mem, w.mem, d, a, n),
{
    hide(heap_ok);
    hide(crate::alloc_rep::own);
    hide(crate::alloc_rep::view);
    let hp = kn.recs;
    lemma_ours_past(kn, s, u, d);
    lemma_grown_one(kn, u, t, d, n, al);
    crate::ef_leaf::lemma_new_block(u, t, hp, n, al, a);
    assert forall|x: int| #[trigger] d(x) implies !crate::alloc_rep::own(t, hp, x) by { assert(crate::alloc_rep::own(t, hp, x) == crate::alloc_rep::own(u, hp, x)); }
    lemma_ours_past(kn, t, v, d);
    let e = |x: int| a <= x < a + n;
    assert forall|x: int| #[trigger] e(x) implies !crate::alloc_rep::own(v, hp, x) by { lemma_block_off(u, t, hp, n, al, a, x); assert(crate::alloc_rep::own(v, hp, x) == crate::alloc_rep::own(t, hp, x)); assert(crate::alloc_rep::own(t, hp, x) == crate::alloc_rep::own(u, hp, x)); }
    lemma_ours_past(kn, v, w, e);
    assert forall|x: u64| #[trigger] ours(kn, true, s.mem, x) && s.mem.dom().contains(x) && !d(x as int) implies ours(kn, true, w.mem, x) && w.mem[x] == s.mem[x] && !(a != 0 && a <= x < a + n) by {
        assert(ours(kn, true, u.mem, x));
        assert(u.mem[x] == s.mem[x]);
        assert(ours(kn, true, t.mem, x));
        assert(ours(kn, true, v.mem, x));
        assert(v.mem[x] == t.mem[x]);
        assert(w.mem[x] == v.mem[x]);
    }
}

/// A block just handed out is none of the allocator's own bytes.
proof fn lemma_block_off(u: MState, t: MState, hp: u64, n: u64, al: u64, a: u64, x: int)
    requires heap_ok(u, hp), n >= 1, al >= 1, heap_call(u, t, hp, heap::model::Req::Alloc { size: n, align: al }), a == heap::model::step(crate::alloc_rep::view(u, hp), heap::model::Req::Alloc { size: n, align: al }).1, a != 0, a <= x < a + n, x <= u64::MAX,
    ensures !crate::alloc_rep::own(u, hp, x),
{
    let (h, b) = (crate::alloc_rep::view(u, hp), heap::model::cls_of(n, al));
    heap::model::theorem_alloc(h, n, al);
    heap::model::lemma_cls(n, al);
    assert(h[b].lo <= x < h[b].end);
    assert(crate::ef_cut::areas(u, hp, x));
    crate::ef_stir::lemma_area_wr(u, hp, x as u64);
}

/// A request refused, between writes to the frame.
pub proof fn lemma_grown_down(kn: Known, s: MState, u: MState, t: MState, g: MState, d: spec_fn(int) -> bool, n: u64, al: u64)
    requires heap_ok(s, kn.recs), n >= 1, al >= 1, crate::ef_stir::no_own(s, kn.recs, d), crate::rt_re::turned_down(kn.recs, s, u, t, g, n, al, d),
    ensures grown(kn, s.mem, g.mem, d, 0, n),
{
    hide(heap_ok);
    hide(crate::alloc_rep::own);
    hide(crate::alloc_rep::view);
    let hp = kn.recs;
    lemma_ours_past(kn, s, u, d);
    lemma_grown_one(kn, u, t, d, n, al);
    assert forall|x: int| #[trigger] d(x) implies !crate::alloc_rep::own(t, hp, x) by { assert(crate::alloc_rep::own(t, hp, x) == crate::alloc_rep::own(u, hp, x)); }
    lemma_ours_past(kn, t, g, d);
    assert forall|x: u64| #[trigger] ours(kn, true, s.mem, x) && s.mem.dom().contains(x) && !d(x as int) implies ours(kn, true, g.mem, x) && g.mem[x] == s.mem[x] by {
        assert(ours(kn, true, u.mem, x));
        assert(ours(kn, true, t.mem, x));
    }
}

} // verus!
