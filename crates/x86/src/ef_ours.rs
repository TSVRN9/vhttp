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

/// What is ours after a step was before, with the same bytes.
pub open spec fn lasting(kn: Known, m0: Map<u64, u8>, m1: Map<u64, u8>) -> bool { forall|x: u64| #[trigger] ours(kn, true, m1, x) && m0.dom().contains(x) ==> ours(kn, true, m0, x) && m1[x] == m0[x] }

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
proof fn lemma_loose_wr(s: MState, hp: u64, x: u64)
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

pub proof fn lemma_lasting_free(kn: Known, s: MState, t: MState, ptr: u64, size: u64, align: u64)
    requires
        heap_ok(s, kn.recs), size >= 1, align >= 1, heap::model::live(crate::alloc_rep::view(s, kn.recs), heap::model::cls_of(size, align), ptr),
        heap_call(s, t, kn.recs, heap::model::Req::Free { ptr, size, align }),
    ensures lasting(kn, s.mem, t.mem),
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

} // verus!
