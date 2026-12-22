//! What the allocator's stores do to the heap in memory (`alloc_rep`): one word of a record or of a stack changes and
//! everything else `view` reads stays. Proofs only.
#[cfg(verus_keep_ghost)]
use crate::alloc_rep::*;
#[cfg(verus_keep_ghost)]
use crate::mem_run::{lemma_le_max, lemma_le_same, lemma_put_frame};
use crate::state::*;
use heap::model::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

// ---- words ----

/// Reading back `n` stored bytes.
pub proof fn lemma_put_get(m: Map<u64, u8>, a: u64, n: nat, v: nat)
    requires a + n <= u64::MAX, v < pow2(8 * n), forall|k: int| 0 <= k < n ==> m.dom().contains(#[trigger] wrap(a + k)),
    ensures le_bytes(put_bytes(m, a, n, v), a, n) == v,
    decreases n,
{
    vstd::arithmetic::power2::lemma2_to64();
    if n > 0 {
        let m1 = m.insert(a, (v % 0x100) as u8);
        assert(wrap(a + 0) == a);
        assert(m1.dom() =~= m.dom());
        assert forall|k: int| 0 <= k < n - 1 implies m1.dom().contains(#[trigger] wrap(wrap(a + 1) + k)) by {
            assert(wrap(wrap(a + 1) + k) == wrap(a + (k + 1)));
        }
        vstd::arithmetic::power2::lemma_pow2_adds(8, (8 * (n - 1)) as nat);
        assert(v / 0x100 < pow2((8 * (n - 1)) as nat)) by (nonlinear_arith)
            requires v < 0x100 * pow2((8 * (n - 1)) as nat);
        lemma_put_get(m1, wrap(a + 1), (n - 1) as nat, v / 0x100);
        lemma_put_frame(m1, wrap(a + 1), (n - 1) as nat, v / 0x100);
        let r = put_bytes(m, a, n, v);
        assert(r == put_bytes(m1, wrap(a + 1), (n - 1) as nat, v / 0x100));
        assert(r[a] == m1[a]);
        assert(le_bytes(r, a, n) == r[a] as nat + 0x100 * le_bytes(r, wrap(a + 1), (n - 1) as nat));
    } else {
        assert(pow2(0) == 1);
    }
}

/// `s2` is `s` with the word `v` at `a`.
pub open spec fn word_put(s: MState, s2: MState, a: int, v: u64) -> bool {
    &&& s2.mem.dom() == s.mem.dom() && s2.wr == s.wr
    &&& word(s2, a) == v
    &&& forall|x: u64| !(a <= x < a + 8) ==> #[trigger] s2.mem[x] == s.mem[x]
}

pub proof fn lemma_word_put(s: MState, s2: MState, a: u64, v: u64)
    requires rw_range(s, a as int, 8), s2.mem == put_bytes(s.mem, a, 8, v as nat), s2.wr == s.wr,
    ensures word_put(s, s2, a as int, v),
{
    vstd::arithmetic::power2::lemma2_to64();
    assert(pow2(64) == 0x1_0000_0000_0000_0000);
    lemma_put_frame(s.mem, a, 8, v as nat);
    lemma_put_get(s.mem, a, 8, v as nat);
}

pub proof fn lemma_word_same(s: MState, s2: MState, c: int)
    requires 0 <= c, c + 8 <= u64::MAX, forall|x: u64| c <= x < c + 8 ==> #[trigger] s2.mem[x] == s.mem[x],
    ensures word(s2, c) == word(s, c),
{
    assert forall|k: int| 0 <= k < 8 implies s.mem[#[trigger] wrap(c as u64 + k)] == s2.mem[wrap(c as u64 + k)] by {}
    lemma_le_same(s.mem, s2.mem, c as u64, 8);
}

pub proof fn lemma_rw_part(s: MState, a: int, n: int, i: int, k: int)
    requires rw_range(s, a, n), 0 <= a, 0 <= i, 0 <= k, i + k <= n,
    ensures
        rw_range(s, a + i, k),
        mapped(s, (a + i) as u64, k as nat), writable(s, (a + i) as u64, k as nat),
{
    assert forall|j: int| 0 <= j < k implies s.mem.dom().contains(#[trigger] wrap((a + i) as u64 + j)) && s.wr.contains(wrap((a + i) as u64 + j)) by {
        assert(wrap((a + i) as u64 + j) == a + i + j);
    }
}

// ---- one class's record changes ----

/// Of all records only words 0 and 2 of class `b` differ, now `top2` and `bump2`; the stack slots below the new top are
/// as they were, but for slot `k` of class `b`.
pub open spec fn changed(s: MState, s2: MState, hp: u64, b: int, top2: u64, bump2: u64, k: int) -> bool {
    &&& s2.mem.dom() == s.mem.dom() && s2.wr == s.wr
    &&& forall|d: int, j: int| 0 <= d < 64 && 0 <= j < 8 ==> #[trigger] rec_w(s2, hp, d, j)
        == if d == b && j == 0 { top2 } else if d == b && j == 2 { bump2 } else { rec_w(s, hp, d, j) }
    &&& forall|d: int, i: int| 0 <= d < 64 && 0 <= 8 * i < stk_len(s, hp, d) && !(d == b && i == k) ==>
        #[trigger] word(s2, rec_w(s, hp, d, 1) + 8 * i) == word(s, rec_w(s, hp, d, 1) + 8 * i)
}

/// `heap_ok` after such a change, given what the heap now is.
#[verifier::spinoff_prover]
pub proof fn lemma_kept(s: MState, s2: MState, hp: u64, b: int, top2: u64, bump2: u64, k: int)
    requires
        heap_ok(s, hp), 0 <= b < 64, changed(s, s2, hp, b, top2, bump2, k),
        rec_w(s, hp, b, 1) <= top2 <= rec_w(s, hp, b, 1) + stk_len(s, hp, b), (top2 - rec_w(s, hp, b, 1)) % 8 == 0,
        heap_inv(view(s2, hp)),
    ensures heap_ok(s2, hp), forall|a: int| #[trigger] own(s2, hp, a) == own(s, hp, a),
{
    hide(heap_inv);
    hide(word);
    hide(rec_w);
    assert forall|d: int| 0 <= d < 64 implies #[trigger] stk_len(s2, hp, d) == stk_len(s, hp, d) by {
        assert(rec_w(s2, hp, d, 3) == rec_w(s, hp, d, 3) && rec_w(s2, hp, d, 5) == rec_w(s, hp, d, 5));
    }
    assert forall|d: int| 0 <= d < 64 implies #[trigger] cls_rep(s2, hp, d) by {
        assert(cls_rep(s, hp, d));
        assert(rec_w(s2, hp, d, 0) == if d == b { top2 } else { rec_w(s, hp, d, 0) });
        assert(rec_w(s2, hp, d, 1) == rec_w(s, hp, d, 1));
        assert(rec_w(s2, hp, d, 3) == rec_w(s, hp, d, 3));
        assert(rec_w(s2, hp, d, 4) == rec_w(s, hp, d, 4));
        assert(rec_w(s2, hp, d, 5) == rec_w(s, hp, d, 5));
        assert(stk_len(s2, hp, d) == stk_len(s, hp, d));
    }
    assert forall|c: int, d: int| 0 <= c < 64 && 0 <= d < 64 implies #[trigger] cls_apart(s2, hp, c, d) by {
        assert(cls_apart(s, hp, c, d));
        assert(rec_w(s2, hp, c, 1) == rec_w(s, hp, c, 1) && rec_w(s2, hp, d, 1) == rec_w(s, hp, d, 1));
        assert(rec_w(s2, hp, d, 3) == rec_w(s, hp, d, 3) && rec_w(s2, hp, d, 5) == rec_w(s, hp, d, 5));
        assert(stk_len(s2, hp, d) == stk_len(s, hp, d) && stk_len(s2, hp, c) == stk_len(s, hp, c));
    }
    assert forall|a: int| #[trigger] own(s2, hp, a) == own(s, hp, a) by {
        assert forall|d: int| 0 <= d < 64 implies #[trigger] in_stk(s2, hp, d, a) == in_stk(s, hp, d, a) by {
            assert(rec_w(s2, hp, d, 1) == rec_w(s, hp, d, 1));
            assert(stk_len(s2, hp, d) == stk_len(s, hp, d));
        }
        if own(s, hp, a) && !(hp <= a < hp + 4096) {
            let d = choose|d: int| 0 <= d < 64 && #[trigger] in_stk(s, hp, d, a);
            assert(in_stk(s2, hp, d, a));
        }
    }
}

/// The number of words on class `b`'s stack.
pub open spec fn depth(s: MState, hp: u64, b: int) -> int { (rec_w(s, hp, b, 0) - rec_w(s, hp, b, 1)) / 8 }

/// The other classes' views, and the parts of `b`'s that no store reaches.
#[verifier::spinoff_prover]
proof fn lemma_view_other(s: MState, s2: MState, hp: u64, b: int, top2: u64, bump2: u64, k: int, c2: ClassV)
    requires
        heap_ok(s, hp), 0 <= b < 64, changed(s, s2, hp, b, top2, bump2, k), class_v(s2, hp, b) == c2,
    ensures view(s2, hp) == view(s, hp).update(b, c2),
{
    hide(heap_inv);
    hide(word);
    hide(rec_w);
    hide(stk_len);
    assert forall|d: int| 0 <= d < 64 && d != b implies class_v(s2, hp, d) == #[trigger] class_v(s, hp, d) by {
        assert(cls_rep(s, hp, d));
        assert(rec_w(s2, hp, d, 0) == rec_w(s, hp, d, 0) && rec_w(s2, hp, d, 1) == rec_w(s, hp, d, 1));
        assert(rec_w(s2, hp, d, 2) == rec_w(s, hp, d, 2) && rec_w(s2, hp, d, 3) == rec_w(s, hp, d, 3));
        assert(rec_w(s2, hp, d, 5) == rec_w(s, hp, d, 5));
        let stk = rec_w(s, hp, d, 1);
        assert forall|i: int| 0 <= i < depth(s, hp, d) implies #[trigger] word(s2, stk + 8 * i) == word(s, stk + 8 * i) by {}
        assert(class_v(s2, hp, d).free =~= class_v(s, hp, d).free);
    }
    assert(view(s2, hp) =~= view(s, hp).update(b, c2));
}

/// A store into class `b`'s record, word 0 or 2.
#[verifier::spinoff_prover]
pub proof fn lemma_rec_store(s: MState, s2: MState, hp: u64, b: int, j0: int, v: u64)
    requires heap_ok(s, hp), 0 <= b < 64, j0 == 0 || j0 == 2, word_put(s, s2, hp + 64 * b + 8 * j0, v),
    ensures
        changed(s, s2, hp, b, if j0 == 0 { v } else { rec_w(s, hp, b, 0) }, if j0 == 2 { v } else { rec_w(s, hp, b, 2) }, -1),
{
    hide(heap_inv);
    hide(word);
    let a = hp + 64 * b + 8 * j0;
    assert forall|d: int, j: int| 0 <= d < 64 && 0 <= j < 8 implies #[trigger] rec_w(s2, hp, d, j)
        == if d == b && j == j0 { v } else { rec_w(s, hp, d, j) } by {
        if !(d == b && j == j0) { lemma_word_same(s, s2, hp + 64 * d + 8 * j); }
    }
    assert forall|d: int, i: int| 0 <= d < 64 && 0 <= 8 * i < stk_len(s, hp, d) implies
        #[trigger] word(s2, rec_w(s, hp, d, 1) + 8 * i) == word(s, rec_w(s, hp, d, 1) + 8 * i) by {
        assert(cls_rep(s, hp, d));
        lemma_word_same(s, s2, rec_w(s, hp, d, 1) + 8 * i);
    }
}

/// **Pop**: word 0 of class `b` down by 8.
#[verifier::spinoff_prover]
pub proof fn lemma_pop(s: MState, s2: MState, hp: u64, size: u64, align: u64)
    requires ({
        let b = cls_of(size, align);
        &&& heap_ok(s, hp) && size >= 1 && align >= 1
        &&& rec_w(s, hp, b, 0) != rec_w(s, hp, b, 1)
        &&& word_put(s, s2, hp + 64 * b, (rec_w(s, hp, b, 0) - 8) as u64)
    }),
    ensures
        heap_ok(s2, hp), forall|a: int| #[trigger] own(s2, hp, a) == own(s, hp, a),
        view(s2, hp) == h_alloc(view(s, hp), size, align).0,
        word(s, rec_w(s, hp, cls_of(size, align), 0) - 8) == h_alloc(view(s, hp), size, align).1,
{
    hide(heap_inv);
    hide(word);
    hide(cls_of);
    let b = cls_of(size, align);
    lemma_cls(size, align);
    let (top, stk) = (rec_w(s, hp, b, 0), rec_w(s, hp, b, 1));
    assert(cls_rep(s, hp, b));
    let top2 = (top - 8) as u64;
    lemma_rec_store(s, s2, hp, b, 0, top2);
    let c = class_v(s, hp, b);
    let n = depth(s, hp, b);
    assert(top == stk + 8 * n && n >= 1);
    let c2 = ClassV { free: c.free.drop_last(), ..c };
    assert(class_v(s2, hp, b) == c2) by {
        let x = class_v(s2, hp, b);
        assert(rec_w(s2, hp, b, 0) == top2 && rec_w(s2, hp, b, 1) == stk);
        assert(rec_w(s2, hp, b, 2) == c.bump && rec_w(s2, hp, b, 3) == c.end && rec_w(s2, hp, b, 5) == c.lo);
        assert forall|i: int| 0 <= i < n - 1 implies #[trigger] word(s2, stk + 8 * i) == word(s, stk + 8 * i) by {}
        assert(x.free =~= c2.free);
    }
    lemma_view_other(s, s2, hp, b, top2, c.bump, -1, c2);
    assert(view(s, hp)[b] == c);
    assert(c.free.last() == word(s, stk + 8 * (n - 1)));
    theorem_alloc(view(s, hp), size, align);
    lemma_kept(s, s2, hp, b, top2, c.bump, -1);
}

/// **Bump**: with an empty stack, word 2 up by one block.
#[verifier::spinoff_prover]
pub proof fn lemma_bump(s: MState, s2: MState, hp: u64, size: u64, align: u64)
    requires ({
        let b = cls_of(size, align);
        &&& heap_ok(s, hp) && size >= 1 && align >= 1
        &&& rec_w(s, hp, b, 0) == rec_w(s, hp, b, 1)
        &&& rec_w(s, hp, b, 2) != rec_w(s, hp, b, 3)
        &&& word_put(s, s2, hp + 64 * b + 16, wrap(rec_w(s, hp, b, 4) + rec_w(s, hp, b, 2)))
    }),
    ensures
        heap_ok(s2, hp), forall|a: int| #[trigger] own(s2, hp, a) == own(s, hp, a),
        view(s2, hp) == h_alloc(view(s, hp), size, align).0,
        rec_w(s, hp, cls_of(size, align), 2) == h_alloc(view(s, hp), size, align).1,
{
    hide(heap_inv);
    hide(word);
    hide(cls_of);
    let b = cls_of(size, align);
    lemma_cls(size, align);
    let h = view(s, hp);
    let c = class_v(s, hp, b);
    assert(h[b] == c);
    assert(cls_rep(s, hp, b));
    assert(c.free.len() == 0);
    theorem_alloc(h, size, align);
    assert(class_ok(b, c)) by { reveal(heap_inv); assert(class_ok(b, h[b])); }
    let v = (c.bump + blk(b)) as u64;
    assert(c.bump > 0);
    assert(wrap(rec_w(s, hp, b, 4) + c.bump) == v);
    lemma_rec_store(s, s2, hp, b, 2, v);
    let c2 = ClassV { bump: v, ..c };
    assert(class_v(s2, hp, b) == c2) by {
        assert(rec_w(s2, hp, b, 0) == rec_w(s, hp, b, 0) && rec_w(s2, hp, b, 1) == rec_w(s, hp, b, 1));
        assert(rec_w(s2, hp, b, 2) == v && rec_w(s2, hp, b, 3) == c.end && rec_w(s2, hp, b, 5) == c.lo);
        assert(class_v(s2, hp, b).free =~= c2.free);
    }
    lemma_view_other(s, s2, hp, b, rec_w(s, hp, b, 0), v, -1, c2);
    lemma_kept(s, s2, hp, b, rec_w(s, hp, b, 0), v, -1);
}

/// With an empty stack and no unused block the heap refuses.
pub proof fn lemma_none(s: MState, hp: u64, size: u64, align: u64)
    requires ({
        let b = cls_of(size, align);
        &&& heap_ok(s, hp) && size >= 1 && align >= 1
        &&& rec_w(s, hp, b, 0) == rec_w(s, hp, b, 1) && rec_w(s, hp, b, 2) == rec_w(s, hp, b, 3)
    }),
    ensures h_alloc(view(s, hp), size, align) == (view(s, hp), 0u64),
{
    lemma_cls(size, align);
    assert(view(s, hp)[cls_of(size, align)] == class_v(s, hp, cls_of(size, align)));
}

/// The stack has room for one address more while a block is live.
#[verifier::spinoff_prover]
pub proof fn lemma_push_room(s: MState, hp: u64, ptr: u64, size: u64, align: u64)
    requires heap_ok(s, hp), size >= 1, align >= 1, live(view(s, hp), cls_of(size, align), ptr),
    ensures ({
        let b = cls_of(size, align);
        &&& rec_w(s, hp, b, 0) + 8 <= rec_w(s, hp, b, 1) + stk_len(s, hp, b)
        &&& rw_range(s, rec_w(s, hp, b, 0) as int, 8)
        &&& in_stk(s, hp, b, rec_w(s, hp, b, 0) as int)
        &&& off(hp as int, 4096, rec_w(s, hp, b, 0) as int, 8)
    }),
{
    hide(heap_inv);
    hide(word);
    hide(cls_of);
    hide(live);
    let b = cls_of(size, align);
    lemma_cls(size, align);
    let h = view(s, hp);
    assert(h[b] == class_v(s, hp, b));
    assert(cls_rep(s, hp, b));
    theorem_room(h, b, ptr);
    lemma_blk_pos(b);
    let (n, w, k) = (depth(s, hp, b), h[b].end - h[b].lo, blk(b) as int);
    assert(h[b].free.len() == n);
    vstd::arithmetic::div_mod::lemma_div_is_ordered((n + 1) * k, w, k);
    vstd::arithmetic::div_mod::lemma_div_multiples_vanish(n + 1, k);
    assert((n + 1) * k == k * (n + 1)) by (nonlinear_arith);
    lemma_rw_part(s, rec_w(s, hp, b, 1) as int, stk_len(s, hp, b), 8 * n, 8);
}

/// **Push**: the address in the slot past the top, then word 0 up by 8.
#[verifier::spinoff_prover]
pub proof fn lemma_push_free(s: MState, s1: MState, s2: MState, hp: u64, ptr: u64, size: u64, align: u64)
    requires ({
        let b = cls_of(size, align);
        &&& heap_ok(s, hp) && size >= 1 && align >= 1 && live(view(s, hp), b, ptr)
        &&& word_put(s, s1, rec_w(s, hp, b, 0) as int, ptr)
        &&& word_put(s1, s2, hp + 64 * b, wrap(rec_w(s, hp, b, 0) + 8))
    }),
    ensures
        heap_ok(s2, hp), forall|a: int| #[trigger] own(s2, hp, a) == own(s, hp, a),
        view(s2, hp) == h_free(view(s, hp), ptr, size, align),
{
    hide(heap_inv);
    hide(word);
    hide(cls_of);
    let b = cls_of(size, align);
    lemma_cls(size, align);
    lemma_push_room(s, hp, ptr, size, align);
    let (top, stk) = (rec_w(s, hp, b, 0), rec_w(s, hp, b, 1));
    let n = depth(s, hp, b);
    assert(cls_rep(s, hp, b));
    assert(top == stk + 8 * n);
    let top2 = (top + 8) as u64;
    let c = class_v(s, hp, b);
    assert(changed(s, s2, hp, b, top2, c.bump, n)) by {
        assert forall|d: int, j: int| 0 <= d < 64 && 0 <= j < 8 implies #[trigger] rec_w(s2, hp, d, j)
            == if d == b && j == 0 { top2 } else { rec_w(s, hp, d, j) } by {
            lemma_word_same(s, s1, hp + 64 * d + 8 * j);
            if !(d == b && j == 0) { lemma_word_same(s1, s2, hp + 64 * d + 8 * j); }
        }
        assert forall|d: int, i: int| 0 <= d < 64 && 0 <= 8 * i < stk_len(s, hp, d) && !(d == b && i == n) implies
            #[trigger] word(s2, rec_w(s, hp, d, 1) + 8 * i) == word(s, rec_w(s, hp, d, 1) + 8 * i) by {
            assert(cls_rep(s, hp, d));
            assert(cls_apart(s, hp, b, d));
            assert(stk_len(s, hp, d) % 8 == 0);
            lemma_word_same(s, s1, rec_w(s, hp, d, 1) + 8 * i);
            lemma_word_same(s1, s2, rec_w(s, hp, d, 1) + 8 * i);
        }
    }
    let c2 = ClassV { free: c.free.push(ptr), ..c };
    assert(class_v(s2, hp, b) == c2) by {
        assert(rec_w(s2, hp, b, 0) == top2 && rec_w(s2, hp, b, 1) == stk);
        assert(rec_w(s2, hp, b, 2) == c.bump && rec_w(s2, hp, b, 3) == c.end && rec_w(s2, hp, b, 5) == c.lo);
        assert(word(s2, stk + 8 * n) == ptr) by { lemma_word_same(s1, s2, top as int); }
        assert forall|i: int| 0 <= i < n implies #[trigger] word(s2, stk + 8 * i) == word(s, stk + 8 * i) by {}
        assert(class_v(s2, hp, b).free =~= c2.free);
    }
    lemma_view_other(s, s2, hp, b, top2, c.bump, n, c2);
    assert(view(s, hp)[b] == c);
    theorem_free(view(s, hp), ptr, size, align);
    lemma_kept(s, s2, hp, b, top2, c.bump, n);
}

} // verus!
