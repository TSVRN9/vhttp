//! **Writes keep the relation on memory** (docs/x86/calls.md §2.1): `thm_wrote`. Both sides change bytes of seen, writable objects, and each byte that MIR says was
//! written is what the machine has there. A store of a value, a copy, a fill and what the kernel delivers are all of this shape, and so is a store into the frame,
//! which MIR does not see.
#[cfg(verus_keep_ghost)]
use crate::abi_val::mem_rd;
#[cfg(verus_keep_ghost)]
use crate::alloc_heap::lemma_word_same;
#[cfg(verus_keep_ghost)]
use crate::alloc_rep::{class_v, cls_apart, cls_rep, heap_ok, in_stk, own, rec_w, rw_range, stk_len, view, word};
#[cfg(verus_keep_ghost)]
use crate::ef_leaf::*;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::*;
use crate::eff_abi::{Known, Lie};
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::{mapped, wrap, writable};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::prov_of;
use ctmir::sem_eff::{Mem, Obj, Prov, AB, PV};
#[cfg(verus_keep_ghost)]
use heap::model::*;
use vstd::prelude::*;

verus! {

// ---- the allocator does not notice ----

/// `t` has the allocator's bytes of `s`, and maps and may write what `s` does.
pub open spec fn own_kept(s: MState, t: MState, hp: u64) -> bool {
    &&& s.mem.dom().subset_of(t.mem.dom()) && s.wr.subset_of(t.wr)
    &&& forall|a: u64| #[trigger] own(s, hp, a as int) ==> t.mem[a] == s.mem[a]
}

pub proof fn lemma_rec_same(s: MState, t: MState, hp: u64, b: int, j: int)
    requires own_kept(s, t, hp), hp + 4096 <= u64::MAX, 0 <= b < 64, 0 <= j < 8,
    ensures rec_w(t, hp, b, j) == rec_w(s, hp, b, j),
{
    let c = hp + 64 * b + 8 * j;
    assert forall|x: u64| c <= x < c + 8 implies #[trigger] t.mem[x] == s.mem[x] by { assert(own(s, hp, x as int)); }
    lemma_word_same(s, t, c);
}

proof fn lemma_class_same(s: MState, t: MState, hp: u64, b: int)
    requires own_kept(s, t, hp), hp + 4096 <= u64::MAX, 0 <= b < 64, cls_rep(s, hp, b),
    ensures class_v(t, hp, b) == class_v(s, hp, b), cls_rep(t, hp, b), forall|a: int| #[trigger] in_stk(t, hp, b, a) == in_stk(s, hp, b, a),
{
    assert forall|j: int| 0 <= j < 8 implies #[trigger] rec_w(t, hp, b, j) == rec_w(s, hp, b, j) by { lemma_rec_same(s, t, hp, b, j); }
    let (stk, top, n) = (rec_w(s, hp, b, 1), rec_w(s, hp, b, 0), stk_len(s, hp, b));
    assert(stk_len(t, hp, b) == n);
    assert forall|i: int| 0 <= i < (top - stk) / 8 implies #[trigger] word(t, stk + 8 * i) == word(s, stk + 8 * i) by {
        let c = stk + 8 * i;
        assert forall|x: u64| c <= x < c + 8 implies #[trigger] t.mem[x] == s.mem[x] by { assert(in_stk(s, hp, b, x as int)); assert(own(s, hp, x as int)); }
        lemma_word_same(s, t, c);
    }
    assert(class_v(t, hp, b).free =~= class_v(s, hp, b).free);
    assert(rw_range(t, stk as int, n)) by { assert forall|x: u64| stk <= x < stk + n implies #[trigger] t.mem.dom().contains(x) && t.wr.contains(x) by { assert(s.mem.dom().contains(x)); } }
    let (lo, end) = (rec_w(s, hp, b, 5), rec_w(s, hp, b, 3));
    assert(rw_range(t, lo as int, end - lo)) by { assert forall|x: u64| lo <= x < end implies #[trigger] t.mem.dom().contains(x) && t.wr.contains(x) by { assert(s.mem.dom().contains(x)); } }
}

/// Where the allocator's bytes are as they were, so is its heap.
pub proof fn lemma_own_same(s: MState, t: MState, hp: u64)
    requires heap_ok(s, hp), own_kept(s, t, hp),
    ensures heap_ok(t, hp), view(t, hp) == view(s, hp), forall|a: int| #[trigger] own(t, hp, a) == own(s, hp, a), forall|a: int| #[trigger] loose(t, hp, a) == loose(s, hp, a),
{
    hide(class_v);
    hide(rec_w);
    hide(stk_len);
    hide(heap_inv);
    assert forall|b: int| 0 <= b < 64 implies #[trigger] cls_rep(t, hp, b) && class_v(t, hp, b) == class_v(s, hp, b) by { assert(cls_rep(s, hp, b)); lemma_class_same(s, t, hp, b); }
    assert(view(t, hp) =~= view(s, hp)) by { assert forall|b: int| 0 <= b < 64 implies view(t, hp)[b] == view(s, hp)[b] by { assert(cls_rep(t, hp, b)); } }
    assert forall|b: int, a: int| 0 <= b < 64 implies #[trigger] in_stk(t, hp, b, a) == in_stk(s, hp, b, a) by { assert(cls_rep(s, hp, b)); lemma_class_same(s, t, hp, b); }
    assert forall|a: int| #[trigger] own(t, hp, a) == own(s, hp, a) by {
        if own(s, hp, a) && !(hp <= a < hp + 4096) { let b = choose|b: int| 0 <= b < 64 && #[trigger] in_stk(s, hp, b, a); assert(in_stk(t, hp, b, a)); }
        if own(t, hp, a) && !(hp <= a < hp + 4096) { let b = choose|b: int| 0 <= b < 64 && #[trigger] in_stk(t, hp, b, a); assert(in_stk(s, hp, b, a)); }
    }
    assert forall|b: int, d: int| 0 <= b < 64 && 0 <= d < 64 implies #[trigger] cls_apart(t, hp, b, d) by {
        assert(cls_apart(s, hp, b, d));
        lemma_apart_same(s, t, hp, b, d);
    }
    assert(rw_range(t, hp as int, 4096)) by { assert forall|x: u64| hp <= x < hp + 4096 implies #[trigger] t.mem.dom().contains(x) && t.wr.contains(x) by { assert(s.mem.dom().contains(x)); } }
}

proof fn lemma_apart_same(s: MState, t: MState, hp: u64, b: int, d: int)
    requires own_kept(s, t, hp), hp + 4096 <= u64::MAX, 0 <= b < 64, 0 <= d < 64, cls_apart(s, hp, b, d),
    ensures cls_apart(t, hp, b, d),
{
    hide(rec_w);
    lemma_rec_same(s, t, hp, b, 1);
    lemma_rec_same(s, t, hp, b, 3);
    lemma_rec_same(s, t, hp, b, 5);
    lemma_rec_same(s, t, hp, d, 1);
    lemma_rec_same(s, t, hp, d, 3);
    lemma_rec_same(s, t, hp, d, 5);
}

// ---- the writes ----

/// `mem2` is `mem` but for the bytes of its objects.
pub open spec fn same_objs(mem: Mem, mem2: Mem) -> bool {
    &&& mem2.maps == mem.maps && mem2.objs.len() == mem.objs.len()
    &&& forall|j: int| 0 <= j < mem.objs.len() ==> (#[trigger] mem2.objs[j]) == (Obj { bytes: mem2.objs[j].bytes, ..mem.objs[j] }) && mem2.objs[j].bytes.len() == mem.objs[j].bytes.len()
    &&& forall|j: nat| #[trigger] frozen(mem, j) ==> mem2.objs[j as int] == mem.objs[j as int]
}

/// The bytes `hit` of object `j` were written, the others not: on both sides. What is left of a pointer that was cut in two has no meaning.
pub open spec fn obj_wrote(kn: Known, mem: Mem, l: Lie, mem2: Mem, s: MState, t: MState, j: nat, hit: spec_fn(nat, int) -> bool) -> bool {
    let (o, o2, a) = (mem.objs[j as int], mem2.objs[j as int], (l.at)(j)->Some_0 as int);
    forall|i: int| 0 <= i < o.size ==> if #[trigger] hit(j, i) { byte_rep(kn, mem, l, o2.bytes, o.addr, i, mem_rd(t.mem, a)) } else { o2.bytes[i] == o.bytes[i] && t.mem[wrap(a + i)] == s.mem[wrap(a + i)] }
}

/// The machine wrote what it may, `mem2` has it, and `hit` says which bytes of which object.
pub open spec fn wrote(kn: Known, mem: Mem, l: Lie, mem2: Mem, s: MState, t: MState, hit: spec_fn(nat, int) -> bool) -> bool {
    &&& t.wr == s.wr && t.mem.dom() == s.mem.dom() && same_objs(mem, mem2)
    &&& forall|j: nat| #[trigger] seen(mem, l, j) ==> obj_wrote(kn, mem, l, mem2, s, t, j, hit)
    &&& forall|x: u64| s.mem.dom().contains(x) && #[trigger] t.mem[x] != s.mem[x] ==> s.wr.contains(x) && (l.heap ==> !own(s, kn.recs, x as int))
}

proof fn lemma_ptrs_same(kn: Known, mem: Mem, l: Lie, mem2: Mem)
    requires same_objs(mem, mem2),
    ensures forall|p: PV, x: nat| #[trigger] ptr_rep(kn, mem2, l, p, x) == ptr_rep(kn, mem, l, p, x),
{
    assert forall|p: PV, x: nat| #[trigger] ptr_rep(kn, mem2, l, p, x) == ptr_rep(kn, mem, l, p, x) by {
        if let Some(Prov::Obj { id, .. }) = p.prov {
            if id < mem.objs.len() { assert(mem2.objs[id as int] == Obj { bytes: mem2.objs[id as int].bytes, ..mem.objs[id as int] }); assert(frozen(mem2, id) == frozen(mem, id)); }
        }
    }
}

/// A pointer of `bs2` of which a byte was written: the byte says what the word is.
#[verifier::spinoff_prover]
proof fn lemma_byte_hit(kn: Known, mem: Mem, l: Lie, bs2: Seq<AB>, ph: nat, i: int, k: int, g: spec_fn(int) -> u8)
    requires word_at(bs2, ph, i) is Some, word_of(ph, i) <= k < word_of(ph, i) + 8, byte_rep(kn, mem, l, bs2, ph, k, g), 0 <= i < bs2.len(), bs2[i] matches AB::By(_, Some(_)),
    ensures byte_rep(kn, mem, l, bs2, ph, i, g),
{
    hide(ptr_rep);
    let w = word_of(ph, i);
    let u = bs2.subrange(w, w + 8);
    assert(prov_of(u) is Some && u[0]->By_1 is Some);
    assert(word_of(ph, k) == w);
    assert(u[k - w] == bs2[k] && u[i - w] == bs2[i]);
    assert(bs2[k] is By && bs2[k]->By_1 is Some);
    assert(word_at(bs2, ph, k) == word_at(bs2, ph, i));
}

/// Byte `k` is as it was on both sides.
spec fn kept_at(bs: Seq<AB>, bs2: Seq<AB>, f: spec_fn(int) -> u8, g: spec_fn(int) -> u8, k: int) -> bool { bs2[k] == bs[k] && g(k) == f(k) }

/// A pointer of which none was written is the one that was there.
#[verifier::spinoff_prover]
proof fn lemma_byte_left(kn: Known, mem: Mem, l: Lie, bs: Seq<AB>, bs2: Seq<AB>, ph: nat, i: int, f: spec_fn(int) -> u8, g: spec_fn(int) -> u8)
    requires
        word_at(bs2, ph, i) is Some, 0 <= i < bs2.len(), bs2.len() == bs.len(), byte_rep(kn, mem, l, bs, ph, i, f), bs2[i] == bs[i], g(i) == f(i),
        forall|k: int| word_of(ph, i) <= k < word_of(ph, i) + 8 ==> #[trigger] kept_at(bs, bs2, f, g, k),
    ensures byte_rep(kn, mem, l, bs2, ph, i, g),
{
    hide(ptr_rep);
    let w = word_of(ph, i);
    assert(bs2.subrange(w, w + 8) =~= bs.subrange(w, w + 8)) by { assert forall|q: int| 0 <= q < 8 implies #[trigger] bs2.subrange(w, w + 8)[q] == bs.subrange(w, w + 8)[q] by { assert(kept_at(bs, bs2, f, g, w + q)); } }
    assert forall|k: int| w <= k < w + 8 implies #[trigger] f(k) == g(k) by { assert(kept_at(bs, bs2, f, g, k)); }
    lemma_rd_same(f, g, w, 8);
}

/// The words of `bs2`: an unwritten pointer is the one that was there.
#[verifier::spinoff_prover]
proof fn lemma_bytes_wrote(kn: Known, mem: Mem, l: Lie, mem2: Mem, s: MState, t: MState, j: nat, hit: spec_fn(nat, int) -> bool)
    requires
        same_objs(mem, mem2), j < mem.objs.len(), mem.objs[j as int].bytes.len() == mem.objs[j as int].size, obj_wrote(kn, mem, l, mem2, s, t, j, hit),
        bytes_rep(kn, mem, l, mem.objs[j as int].bytes, mem.objs[j as int].addr, mem_rd(s.mem, (l.at)(j)->Some_0 as int)),
    ensures bytes_rep(kn, mem2, l, mem2.objs[j as int].bytes, mem.objs[j as int].addr, mem_rd(t.mem, (l.at)(j)->Some_0 as int)),
{
    hide(ptr_rep);
    let (bs, bs2, a) = (mem.objs[j as int].bytes, mem2.objs[j as int].bytes, (l.at)(j)->Some_0 as int);
    let (f, g, ph) = (mem_rd(s.mem, a), mem_rd(t.mem, a), mem.objs[j as int].addr);
    lemma_ptrs_same(kn, mem, l, mem2);
    assert(bs2.len() == bs.len());
    assert forall|i: int| 0 <= i < bs2.len() implies #[trigger] byte_rep(kn, mem2, l, bs2, ph, i, g) by {
        assert(byte_rep(kn, mem, l, bs, ph, i, f));
        if !hit(j, i) {
            assert(bs2[i] == bs[i] && g(i) == f(i));
            if (bs2[i] matches AB::By(_, Some(_))) && word_at(bs2, ph, i) is Some {
                let w = word_of(ph, i);
                if exists|k: int| w <= k < w + 8 && #[trigger] hit(j, k) {
                    let k = choose|k: int| w <= k < w + 8 && #[trigger] hit(j, k);
                    lemma_byte_hit(kn, mem, l, bs2, ph, i, k, g);
                } else {
                    assert forall|k: int| w <= k < w + 8 implies #[trigger] kept_at(bs, bs2, f, g, k) by { assert(!hit(j, k)); }
                    lemma_byte_left(kn, mem, l, bs, bs2, ph, i, f, g);
                }
            }
        }
        assert(byte_rep(kn, mem, l, bs2, ph, i, g));
    }
}

proof fn lemma_wrote_placed(kn: Known, mem: Mem, l: Lie, mem2: Mem, s: MState, t: MState, j: nat, hit: spec_fn(nat, int) -> bool)
    requires mem_rep(kn, mem, l, s), whole_objs(mem), wrote(kn, mem, l, mem2, s, t, hit), seen(mem, l, j), l.heap ==> forall|a: int| #[trigger] loose(t, kn.recs, a) == loose(s, kn.recs, a),
    ensures placed(kn, mem2, l, t, j), extent(mem2, l, j) == extent(mem, l, j),
{
    hide(housed);
    hide(bytes_rep);
    hide(loose);
    hide(own);
    let (o, a) = (mem.objs[j as int], (l.at)(j)->Some_0);
    assert(placed(kn, mem, l, s, j));
    assert(mem2.objs[j as int] == Obj { bytes: mem2.objs[j as int].bytes, ..o });
    lemma_bytes_wrote(kn, mem, l, mem2, s, t, j, hit);
    assert(there(t, a as int, o.size as int)) by { assert forall|k: int| 0 <= k < o.size implies t.mem.dom().contains(#[trigger] wrap(a as u64 + k)) by { assert(s.mem.dom().contains(wrap(a as u64 + k))); } }
    if o.wr { assert forall|k: int| 0 <= k < o.size implies t.wr.contains(#[trigger] wrap(a as u64 + k)) by { assert(s.wr.contains(wrap(a as u64 + k))); } }
}

proof fn lemma_wrote_copy(kn: Known, mem: Mem, l: Lie, mem2: Mem, s: MState, t: MState, hit: spec_fn(nat, int) -> bool, j: nat, c: nat)
    requires mem_rep(kn, mem, l, s), whole_objs(mem), wrote(kn, mem, l, mem2, s, t, hit), kn.copy.contains((j, c)),
    ensures
        frozen(mem2, j), mem2.objs[j as int].live, obj_rep(kn, mem2, l, mem2.objs[j as int], c, t),
        forall|i: int| 0 <= i < mem2.objs[j as int].size ==> !t.wr.contains(#[trigger] wrap(c + i)),
{
    hide(housed);
    hide(bytes_rep);
    hide(ptr_rep);
    hide(own);
    let o = mem.objs[j as int];
    assert(frozen(mem, j) && obj_rep(kn, mem, l, o, c, s));
    lemma_ptrs_same(kn, mem, l, mem2);
    assert forall|x: u64| c <= x < c + o.size implies #[trigger] t.mem[x] == s.mem[x] by {
        assert(!s.wr.contains(wrap(c + (x - c))));
        assert(s.mem.dom().contains(wrap(c as u64 + (x - c))));
    }
    lemma_obj_kept(kn, mem, l, mem2, l, o, c, s, t);
}

/// **The memories after the writes are related**, and the same words stand for the same pointers.
#[verifier::spinoff_prover]
pub proof fn thm_wrote(kn: Known, mem: Mem, l: Lie, mem2: Mem, s: MState, t: MState, hit: spec_fn(nat, int) -> bool)
    requires mem_rep(kn, mem, l, s), whole_objs(mem), wrote(kn, mem, l, mem2, s, t, hit),
    ensures
        mem_rep(kn, mem2, l, t), whole_objs(mem2), forall|top: int| #[trigger] low(mem, l, top) ==> low(mem2, l, top),
        forall|p: PV, x: nat| #[trigger] ptr_rep(kn, mem2, l, p, x) == ptr_rep(kn, mem, l, p, x),
{
    hide(bytes_rep);
    hide(ptr_rep);
    hide(obj_wrote);
    hide(obj_rep);
    hide(loose);
    hide(own);
    hide(heap_ok);
    hide(view);
    let hp = kn.recs;
    lemma_ptrs_same(kn, mem, l, mem2);
    if l.heap {
        assert(heap_ok(s, hp));
        assert(own_kept(s, t, hp)) by { assert forall|a: u64| #[trigger] own(s, hp, a as int) implies t.mem[a] == s.mem[a] by { lemma_own_there(s, hp, a); } }
        lemma_own_same(s, t, hp);
    }
    assert forall|j: nat| #[trigger] seen(mem2, l, j) == seen(mem, l, j) by { if j < mem.objs.len() { assert(mem2.objs[j as int] == Obj { bytes: mem2.objs[j as int].bytes, ..mem.objs[j as int] }); } }
    assert forall|j: nat| #[trigger] is_block(mem2, l, j) == is_block(mem, l, j) by { if j < mem.objs.len() { assert(mem2.objs[j as int] == Obj { bytes: mem2.objs[j as int].bytes, ..mem.objs[j as int] }); } }
    assert forall|j: nat| #[trigger] seen(mem2, l, j) implies placed(kn, mem2, l, t, j) && extent(mem2, l, j) == extent(mem, l, j) by { assert(seen(mem, l, j)); lemma_wrote_placed(kn, mem, l, mem2, s, t, j, hit); }
    assert forall|i: nat, j: nat| #[trigger] seen(mem2, l, i) && #[trigger] seen(mem2, l, j) && i != j implies off(extent(mem2, l, i), extent(mem2, l, j)) by { assert(seen(mem, l, i) && seen(mem, l, j)); }
    assert forall|j: nat, c: nat| #[trigger] kn.copy.contains((j, c)) implies frozen(mem2, j) && mem2.objs[j as int].live && obj_rep(kn, mem2, l, mem2.objs[j as int], c, t)
        && forall|i: int| 0 <= i < mem2.objs[j as int].size ==> !t.wr.contains(#[trigger] wrap(c + i)) by { lemma_wrote_copy(kn, mem, l, mem2, s, t, hit, j, c); }
    assert forall|j: nat| (#[trigger] (l.at)(j)) is Some implies j < mem2.objs.len() && !frozen(mem2, j) by { assert(mem2.objs[j as int] == Obj { bytes: mem2.objs[j as int].bytes, ..mem.objs[j as int] }); assert(!frozen(mem, j)); }
    if l.heap {
        assert(housed(mem2, l, t, hp)) by {
            assert forall|j: nat| #[trigger] is_block(mem2, l, j) implies mem2.objs[j as int].size == mem.objs[j as int].size && mem2.objs[j as int].align == mem.objs[j as int].align && mem2.objs[j as int].addr == mem.objs[j as int].addr by {}
        }
    }
    assert forall|top: int| #[trigger] low(mem, l, top) implies low(mem2, l, top) by {
        assert forall|j: nat| j < mem2.objs.len() && (#[trigger] mem2.objs[j as int]).live && !is_block(mem2, l, j) implies mem2.objs[j as int].addr + mem2.objs[j as int].size <= top by {
            assert(!is_block(mem, l, j) && mem.objs[j as int].live);
        }
    }
}

/// The allocator's bytes are mapped.
pub proof fn lemma_own_there(s: MState, hp: u64, x: u64)
    requires heap_ok(s, hp), own(s, hp, x as int),
    ensures s.mem.dom().contains(x), s.wr.contains(x),
{
    assert(x as int as u64 == x);
    if hp <= x < hp + 4096 { assert(s.mem.dom().contains(x)); } else {
        let b = choose|b: int| 0 <= b < 64 && #[trigger] in_stk(s, hp, b, x as int);
        assert(cls_rep(s, hp, b));
        assert(rw_range(s, rec_w(s, hp, b, 1) as int, stk_len(s, hp, b)));
        assert(s.mem.dom().contains(x));
    }
}

} // verus!
