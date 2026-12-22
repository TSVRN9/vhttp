//! `alloc_rep::heap_ok` from what start-up does: the records that `heap::setup` writes, over regions that the kernel mapped
//! apart (`lemma_setup`). With it, an entry state for each of the two routines, so that their rows are not empty. Proofs only.
#[cfg(verus_keep_ghost)]
use crate::alloc::*;
#[cfg(verus_keep_ghost)]
use crate::alloc_heap::*;
#[cfg(verus_keep_ghost)]
use crate::alloc_rep::*;
use crate::elf::*;
#[cfg(verus_keep_ghost)]
use crate::mem_img::*;
use crate::state::*;
#[cfg(verus_keep_ghost)]
use heap::model::*;
#[cfg(verus_keep_ghost)]
use heap::setup::*;
use vstd::prelude::*;

verus! {

/// Region `r` of a class is mapped, writable and off the records.
pub open spec fn reg_there(s: MState, hp: u64, r: (u64, nat)) -> bool {
    r.1 > 0 ==> rw_range(s, r.0 as int, r.1 as int) && off(hp as int, 4096, r.0 as int, r.1 as int)
}

/// **Start-up**: records written by `set_class` (or left zero) at `hp`, over mapped regions that meet neither each other nor
/// the records, are a heap from which nothing was requested.
#[verifier::spinoff_prover]
pub proof fn lemma_setup(s: MState, hp: u64, w: Seq<u64>, rs: Seq<(u64, nat)>)
    requires
        w.len() == 512, rs.len() == 64, rw_range(s, hp as int, 4096),
        forall|b: int, j: int| 0 <= b < 64 && 0 <= j < 8 ==> #[trigger] rec_w(s, hp, b, j) == rw(w, b, j),
        forall|b: int| 0 <= b < 64 ==> reg_ok(w, b, #[trigger] rs[b]),
        forall|b: int| 0 <= b < 64 ==> reg_there(s, hp, #[trigger] rs[b]),
        forall|b: int, d: int| 0 <= b < d < 64 && rs[b].1 > 0 && rs[d].1 > 0 ==>
            (#[trigger] rs[b]).0 + rs[b].1 <= (#[trigger] rs[d]).0 || rs[d].0 + rs[d].1 <= rs[b].0,
    ensures heap_ok(s, hp), view(s, hp) == fresh_v(w), fresh(view(s, hp)),
{
    hide(rec_w);
    hide(heap_inv);
    lemma_fresh(w, rs);
    assert forall|b: int| 0 <= b < 64 implies #[trigger] rec_w(s, hp, b, 0) == rec_w(s, hp, b, 1) && cls_rep(s, hp, b)
        && (rs[b].1 == 0 ==> stk_len(s, hp, b) == 0 && rec_w(s, hp, b, 3) == rec_w(s, hp, b, 5))
        && (rs[b].1 > 0 ==> rec_w(s, hp, b, 1) == rs[b].0 && 0 <= stk_len(s, hp, b) && rs[b].0 + stk_len(s, hp, b) <= rec_w(s, hp, b, 5)
            && rec_w(s, hp, b, 5) <= rec_w(s, hp, b, 3) <= rs[b].0 + rs[b].1) by {
        lemma_blk_pos(b);
        let k = blk(b) as int;
        assert(reg_ok(w, b, rs[b]) && reg_there(s, hp, rs[b]));
        assert(rec_w(s, hp, b, 0) == rw(w, b, 0) && rec_w(s, hp, b, 1) == rw(w, b, 1) && rec_w(s, hp, b, 3) == rw(w, b, 3));
        assert(rec_w(s, hp, b, 4) == rw(w, b, 4) && rec_w(s, hp, b, 5) == rw(w, b, 5));
        if rs[b].1 == 0 {
            assert(rw(w, b, 0) == 0 && rw(w, b, 1) == 0 && rw(w, b, 3) == 0 && rw(w, b, 5) == 0);
            assert(0int / k == 0) by { vstd::arithmetic::div_mod::lemma_div_basics(k); }
            assert(stk_len(s, hp, b) == 0);
            assert(cls_rep(s, hp, b));
        } else {
            let cap = choose|cap: nat| #[trigger] rec_set(w, b, rs[b].0, rs[b].1, cap);
            assert(cap * k >= 0) by (nonlinear_arith) requires k > 0, cap >= 0;
            vstd::arithmetic::div_mod::lemma_div_by_multiple(cap as int, k);
            assert(stk_len(s, hp, b) == 8 * cap);
            let (p, lo, end) = (rs[b].0, rw(w, b, 5), rw(w, b, 3));
            assert(rw_range(s, p as int, 8 * cap as int));
            assert(rw_range(s, lo as int, end - lo));
            assert(cls_rep(s, hp, b));
        }
    }
    assert forall|b: int, d: int| 0 <= b < 64 && 0 <= d < 64 implies #[trigger] cls_apart(s, hp, b, d) by {
        assert(rec_w(s, hp, b, 0) == rec_w(s, hp, b, 1) && rec_w(s, hp, d, 0) == rec_w(s, hp, d, 1));
        let (x, y) = if b < d { (rs[b], rs[d]) } else { (rs[d], rs[b]) };
    }
    assert forall|b: int| 0 <= b < 64 implies class_v(s, hp, b) == #[trigger] fresh_v(w)[b] by {
        assert(rec_w(s, hp, b, 0) == rec_w(s, hp, b, 1));
        assert(rec_w(s, hp, b, 2) == rw(w, b, 2) && rec_w(s, hp, b, 3) == rw(w, b, 3) && rec_w(s, hp, b, 5) == rw(w, b, 5));
        assert(class_v(s, hp, b).free =~= Seq::empty());
    }
    assert(view(s, hp) =~= fresh_v(w));
    assert forall|b: int| 0 <= b < 64 implies #[trigger] cls_rep(s, hp, b) by {
        assert(rec_w(s, hp, b, 0) == rec_w(s, hp, b, 1));
    }
}

// ---- an entry state ----

/// Where the witness heap lies: above any image `low` accepts.
pub open spec fn top_hp() -> u64 { 0x4000_0000_0000 }

/// Every segment ends below 2^46: true of a position-independent executable, whose segments start near 0.
pub open spec fn low(img: Image) -> bool {
    forall|k: int| 0 <= k < img.segs@.len() ==> (#[trigger] img.segs@[k]).vaddr + img.segs@[k].memsz <= top_hp()
}

pub fn low_x(img: &Image) -> (r: bool)
    ensures r == low(*img),
{
    let mut k: usize = 0;
    while k < img.segs.len()
        invariant
            k <= img.segs@.len(),
            forall|i: int| 0 <= i < k ==> (#[trigger] img.segs@[i]).vaddr + img.segs@[i].memsz <= top_hp(),
        decreases img.segs@.len() - k,
    {
        let g = &img.segs[k];
        if g.memsz > 0x4000_0000_0000 || g.vaddr > 0x4000_0000_0000 - g.memsz {
            assert(!(img.segs@[k as int].vaddr + img.segs@[k as int].memsz <= top_hp()));
            return false;
        }
        k += 1;
    }
    true
}

/// `s` with the first `k` words of `w` at `a`.
pub open spec fn words_put(s: MState, a: u64, w: Seq<u64>, k: nat) -> MState
    decreases k,
{
    if k == 0 { s } else {
        let q = words_put(s, a, w, (k - 1) as nat);
        MState { mem: put_bytes(q.mem, (a + 8 * (k - 1)) as u64, 8, w[k - 1] as nat), ..q }
    }
}

proof fn lemma_words_put(s: MState, a: u64, w: Seq<u64>, k: nat)
    requires k <= w.len(), rw_range(s, a as int, 8 * w.len() as int),
    ensures ({
        let q = words_put(s, a, w, k);
        &&& q == (MState { mem: q.mem, ..s }) && q.mem.dom() == s.mem.dom()
        &&& forall|i: int| 0 <= i < k ==> #[trigger] word(q, a + 8 * i) == w[i]
        &&& forall|x: u64| !(a <= x < a + 8 * k) ==> #[trigger] q.mem[x] == s.mem[x]
    }),
    decreases k,
{
    if k > 0 {
        let q0 = words_put(s, a, w, (k - 1) as nat);
        lemma_words_put(s, a, w, (k - 1) as nat);
        let q = words_put(s, a, w, k);
        let c = (a + 8 * (k - 1)) as u64;
        lemma_rw_part(s, a as int, 8 * w.len() as int, 8 * (k - 1), 8);
        lemma_word_put(q0, q, c, w[k - 1]);
        assert forall|i: int| 0 <= i < k implies #[trigger] word(q, a + 8 * i) == w[i] by {
            if i < k - 1 {
                assert(word(q0, a + 8 * i) == w[i]);
                lemma_word_same(q0, q, a + 8 * i);
            }
        }
    }
}

/// The records of a heap with one block, of 16 bytes: class 3, its region 4096 bytes past the records.
pub open spec fn wit_recs() -> Seq<u64> {
    let p = (top_hp() + 4096) as u64;
    Seq::new(512, |i: int| if i == 24 || i == 25 { p } else if i == 26 || i == 29 { (p + 16) as u64 } else if i == 27 { (p + 32) as u64 }
        else if i == 28 { 16 } else { 0 })
}

/// The entry state: `state0`, the request `(1, 1)` in the registers of `f`, that heap, and for `Free` its block handed out.
pub open spec fn wit(img: Image, sym: u64, f: AllocFn) -> MState {
    let s0 = state0(img, sym);
    let hp = top_hp();
    let g = if f is Alloc { s0.gpr.update(7, hp).update(6, 1).update(2, 1) }
        else { s0.gpr.update(7, hp).update(6, (hp + 4096 + 16) as u64).update(2, 1).update(1, 1) };
    let s1 = words_put(MState { gpr: g, ..s0 }, hp, wit_recs(), 512);
    if f is Alloc { s1 } else { MState { mem: put_bytes(s1.mem, (hp + 64 * 3 + 16) as u64, 8, (hp + 4096 + 32) as nat), ..s1 } }
}

proof fn lemma_cls_one()
    ensures cls_of(1, 1) == 3, blk(3) == 16,
{
    assert(0u64 | 0u64 | 15u64 == 15u64) by (bit_vector);
    assert(top_bit(15) == 3) by (compute_only);
    vstd::arithmetic::power2::lemma2_to64();
}

/// `loaded` does not look at the registers or above the image.
proof fn lemma_loaded_high(img: Image, s: MState, t: MState)
    requires
        loaded(img, 0, s), low(img), t.mem.dom() == s.mem.dom(), t.wr == s.wr,
        forall|x: u64| x < top_hp() ==> #[trigger] t.mem[x] == s.mem[x],
    ensures loaded(img, 0, t),
{
    assert forall|k: int, a: u64| 0 <= k < img.segs@.len() && #[trigger] seg_hit(img.segs@[k], 0, a as int) implies {
        let g = img.segs@[k];
        &&& t.mem.dom().contains(a)
        &&& t.wr.contains(a) <==> stays_w(img, 0, g, a as int)
        &&& !stays_w(img, 0, g, a as int) ==>
            t.mem[a] == rel_byte(img.rels@, 0, a as int, file_byte(g, 0, a as int), img.rels@.len())
    } by {
        assert(a < top_hp());
    }
}

/// The witness heap with nothing handed out.
#[verifier::spinoff_prover]
proof fn lemma_wit_heap(s: MState, hp: u64)
    requires
        hp == top_hp(), rw_range(s, hp as int, 8192),
        forall|i: int| 0 <= i < 512 ==> #[trigger] word(s, hp + 8 * i) == wit_recs()[i],
    ensures heap_ok(s, hp), fresh(view(s, hp)),
{
    hide(word);
    let w = wit_recs();
    let p = (hp + 4096) as u64;
    let rs = Seq::new(64, |b: int| if b == 3 { (p, 48nat) } else { (0u64, 0nat) });
    lemma_cls_one();
    assert(rw_range(s, hp as int, 4096));
    assert forall|b: int, j: int| 0 <= b < 64 && 0 <= j < 8 implies #[trigger] rec_w(s, hp, b, j) == rw(w, b, j) by {
        assert(word(s, hp + 8 * (8 * b + j)) == w[8 * b + j]);
    }
    assert forall|b: int| 0 <= b < 64 implies reg_ok(w, b, #[trigger] rs[b]) by {
        if b == 3 {
            assert(rs[3] == (p, 48nat));
            let (r, cap) = ((p, 48nat), 1nat);
            assert(rec_set(w, 3, r.0, r.1, cap));
            assert(reg_ok(w, 3, r));
        } else {
            assert(rs[b] == (0u64, 0nat));
            assert(rec_zero(w, b));
            assert(reg_ok(w, b, (0u64, 0nat)));
        }
    }
    assert forall|b: int| 0 <= b < 64 implies reg_there(s, hp, #[trigger] rs[b]) by {
        if b == 3 {
            assert(rs[3] == (p, 48nat));
            assert(rw_range(s, p as int, 48));
            assert(reg_there(s, hp, (p, 48nat)));
        } else {
            assert(rs[b] == (0u64, 0nat));
        }
    }
    lemma_setup(s, hp, w, rs);
}

/// `wit` is an entry state of `f`.
#[verifier::spinoff_prover]
pub proof fn lemma_wit(img: Image, sym: u64, f: AllocFn)
    requires img_ok(img), low(img),
    ensures loaded(img, 0, wit(img, sym, f)), alloc_pre(f, wit(img, sym, f)), wit(img, sym, f).rip == sym,
{
    hide(loaded);
    hide(heap_ok);
    hide(view);
    hide(word);
    hide(cls_of);
    hide(live);
    broadcast use vstd::set_lib::full_set_properties;
    broadcast use vstd::set::group_set_lemmas;
    lemma_state0(img, sym);
    let s0 = state0(img, sym);
    let hp = top_hp();
    let g = if f is Alloc { s0.gpr.update(7, hp).update(6, 1).update(2, 1) }
        else { s0.gpr.update(7, hp).update(6, (hp + 4096 + 16) as u64).update(2, 1).update(1, 1) };
    let s = MState { gpr: g, ..s0 };
    assert forall|x: u64| hp <= x implies s.mem.dom().contains(x) && #[trigger] s.wr.contains(x) by {
        assert(!hit(img, x));
    }
    lemma_words_put(s, hp, wit_recs(), 512);
    let s1 = words_put(s, hp, wit_recs(), 512);
    assert(rw_range(s1, hp as int, 8192));
    lemma_wit_heap(s1, hp);
    lemma_cls_one();
    let t = wit(img, sym, f);
    let b = 3int;
    assert(own_low(s1, hp)) by {
        reveal(heap_ok);
        reveal(word);
        lemma_own_low(s1, hp);
    }
    if f is Alloc {
        lemma_loaded_high(img, s0, s1);
        assert forall|k: int| 0 <= k < 8 implies !own(s1, hp, #[trigger] wrap(0u64 + k) as int) by {}
    } else {
        let p = (hp + 4096) as u64;
        assert(rec_w(s1, hp, 3, 0) == p && rec_w(s1, hp, 3, 1) == p && rec_w(s1, hp, 3, 2) == p + 16 && rec_w(s1, hp, 3, 3) == p + 32
            && rec_w(s1, hp, 3, 4) == 16) by {
            let w = wit_recs();
            assert(word(s1, hp + 8 * 24) == w[24] && word(s1, hp + 8 * 25) == w[25] && word(s1, hp + 8 * 26) == w[26]
                && word(s1, hp + 8 * 27) == w[27] && word(s1, hp + 8 * 28) == w[28]);
        }
        lemma_word_put(s1, t, (hp + 64 * 3 + 16) as u64, (p + 32) as u64);
        lemma_bump(s1, t, hp, 1, 1);
        assert(heap_inv(view(s1, hp))) by { reveal(heap_ok); }
        theorem_alloc(view(s1, hp), 1, 1);
        lemma_loaded_high(img, s0, t);
        assert forall|k: int| 0 <= k < 8 implies !own(t, hp, #[trigger] wrap(0u64 + k) as int) by {
            assert(!own(s1, hp, wrap(0u64 + k) as int));
        }
    }
}

/// The witness heap's own bytes are all at or above the records.
pub open spec fn own_low(s: MState, hp: u64) -> bool { forall|a: int| a < hp ==> !#[trigger] own(s, hp, a) }

proof fn lemma_own_low(s: MState, hp: u64)
    requires
        hp == top_hp(), forall|i: int| 0 <= i < 512 ==> #[trigger] word(s, hp + 8 * i) == wit_recs()[i],
    ensures own_low(s, hp),
{
    lemma_cls_one();
    assert forall|a: int| a < hp implies !#[trigger] own(s, hp, a) by {
        assert forall|b: int| 0 <= b < 64 implies !#[trigger] in_stk(s, hp, b, a) by {
            assert(word(s, hp + 8 * (8 * b + 1)) == wit_recs()[8 * b + 1]);
            assert(word(s, hp + 8 * (8 * b + 3)) == wit_recs()[8 * b + 3]);
            assert(word(s, hp + 8 * (8 * b + 5)) == wit_recs()[8 * b + 5]);
            lemma_blk_pos(b);
            if b != 3 { assert(0int / blk(b) as int == 0) by { vstd::arithmetic::div_mod::lemma_div_basics(blk(b) as int); } }
        }
    }
}

} // verus!
