//! The heap as a value. A request's address, and whether it fails, is `answer(h0, history, request)`: a function of the
//! areas reserved at start-up (`h0`) and of the requests and frees before it. No byte of a block is an argument.
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma2_to64, lemma_pow2_adds, lemma_pow2_pos, lemma_pow2_strictly_increases, pow2};
use vstd::prelude::*;

verus! {

pub open spec fn two64() -> int { 0x1_0000_0000_0000_0000 }

/// The number of size classes. Class `b` has blocks of `2^(b+1)` bytes; classes 0 to 2 are never used.
pub open spec fn ncls() -> int { 64 }

pub open spec fn blk(b: int) -> nat { pow2((b + 1) as nat) }

/// One class: its blocks lie in `[lo, end)`; those from `bump` on were never handed out; `free` holds the freed ones, the
/// next to be handed out last.
#[verifier::ext_equal]
pub struct ClassV { pub lo: u64, pub end: u64, pub bump: u64, pub free: Seq<u64> }

pub type HeapV = Seq<ClassV>;

// ---- size classes ----

/// The index of the highest set bit; 0 for 0.
pub open spec fn top_bit(x: nat) -> nat
    decreases x,
{
    if x <= 1 { 0 } else { 1 + top_bit(x / 2) }
}

/// Its highest bit names the class of a request (`size` and `align` at least 1): blocks are at least 16 bytes.
pub open spec fn need(size: u64, align: u64) -> u64 { (size - 1) as u64 | (align - 1) as u64 | 15 }

pub open spec fn cls_of(size: u64, align: u64) -> int { top_bit(need(size, align) as nat) as int }

pub proof fn lemma_top_bit(x: nat)
    requires x > 0,
    ensures pow2(top_bit(x)) <= x < pow2(top_bit(x) + 1),
    decreases x,
{
    lemma2_to64();
    if x > 1 {
        lemma_top_bit(x / 2);
        let k = top_bit(x / 2);
        lemma_pow2_adds(1, k);
        lemma_pow2_adds(1, k + 1);
    }
}

pub proof fn lemma_top_bit_is(x: nat, k: nat)
    requires pow2(k) <= x < pow2(k + 1),
    ensures top_bit(x) == k,
{
    lemma_pow2_pos(k);
    lemma_top_bit(x);
    let t = top_bit(x);
    if t < k {
        if t + 1 < k { lemma_pow2_strictly_increases(t + 1, k); }
    } else if k < t {
        if k + 1 < t { lemma_pow2_strictly_increases(k + 1, t); }
    }
}

/// `2^k` divides `2^m` for `k <= m`.
pub proof fn lemma_pow2_div(k: nat, m: nat)
    requires k <= m,
    ensures pow2(k) > 0, pow2(m) % pow2(k) == 0,
{
    lemma_pow2_pos(k);
    lemma_pow2_adds(k, (m - k) as nat);
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic(pow2((m - k) as nat) as int, pow2(k) as int);
    assert(pow2((m - k) as nat) * pow2(k) == pow2(k) * pow2((m - k) as nat)) by (nonlinear_arith);
}

pub open spec fn is_pow2(a: u64) -> bool { exists|k: nat| #[trigger] pow2(k) == a }

/// A class is one of 3 to 63; its blocks hold `size` bytes, and its block size is a multiple of `align`.
#[verifier::spinoff_prover]
pub proof fn lemma_cls(size: u64, align: u64)
    requires size >= 1, align >= 1,
    ensures
        3 <= cls_of(size, align) < 64,
        size <= blk(cls_of(size, align)),
        align <= blk(cls_of(size, align)),
        is_pow2(align) ==> blk(cls_of(size, align)) % align as nat == 0,
{
    let (x, y) = ((size - 1) as u64, (align - 1) as u64);
    let v = need(size, align);
    assert((x | y | 15) >= x && (x | y | 15) >= y && (x | y | 15) >= 15) by (bit_vector);
    lemma2_to64();
    lemma_top_bit(v as nat);
    let b = top_bit(v as nat);
    if b < 3 {
        if b + 1 < 4 { lemma_pow2_strictly_increases(b + 1, 4); }
    }
    if b >= 64 {
        if b > 64 { lemma_pow2_strictly_increases(64, b); }
    }
    if is_pow2(align) {
        let k = choose|k: nat| #[trigger] pow2(k) == align;
        if k > b + 1 { lemma_pow2_strictly_increases(b + 1, k); }
        lemma_pow2_div(k, b + 1);
    }
}

// ---- the transition function ----

pub enum Req { Alloc { size: u64, align: u64 }, Free { ptr: u64, size: u64, align: u64 } }

/// Takes the block freed last, else the next one never used, else fails with 0.
pub open spec fn h_alloc(h: HeapV, size: u64, align: u64) -> (HeapV, u64) {
    let b = cls_of(size, align);
    let c = h[b];
    if c.free.len() > 0 {
        (h.update(b, ClassV { free: c.free.drop_last(), ..c }), c.free.last())
    } else if c.bump != c.end {
        (h.update(b, ClassV { bump: (c.bump + blk(b)) as u64, ..c }), c.bump)
    } else {
        (h, 0)
    }
}

pub open spec fn h_free(h: HeapV, ptr: u64, size: u64, align: u64) -> HeapV {
    let b = cls_of(size, align);
    h.update(b, ClassV { free: h[b].free.push(ptr), ..h[b] })
}

/// The heap after a request, and the address it gets (0: it fails; a free gets 0).
pub open spec fn step(h: HeapV, r: Req) -> (HeapV, u64) {
    match r {
        Req::Alloc { size, align } => h_alloc(h, size, align),
        Req::Free { ptr, size, align } => (h_free(h, ptr, size, align), 0),
    }
}

/// The heap after the requests `rs`, in order, from `h0`.
pub open spec fn replay(h0: HeapV, rs: Seq<Req>) -> HeapV
    decreases rs.len(),
{
    if rs.len() == 0 { h0 } else { step(replay(h0, rs.drop_last()), rs.last()).0 }
}

/// **The address `r` gets after the history `rs`**, 0 for a failure.
pub open spec fn answer(h0: HeapV, rs: Seq<Req>, r: Req) -> u64 { step(replay(h0, rs), r).1 }

/// One more request.
pub proof fn lemma_replay_push(h0: HeapV, rs: Seq<Req>, r: Req)
    ensures replay(h0, rs.push(r)) == step(replay(h0, rs), r).0,
{
    assert(rs.push(r).drop_last() =~= rs);
}

// ---- the invariant ----

/// `a` is the address of a block of class `b` that was handed out and not freed since.
pub open spec fn live(h: HeapV, b: int, a: u64) -> bool {
    0 <= b < 64 && h[b].lo <= a < h[b].bump && a as nat % blk(b) == 0 && !h[b].free.contains(a)
}

pub open spec fn class_ok(b: int, c: ClassV) -> bool {
    &&& c.lo <= c.bump <= c.end
    &&& c.lo < c.end ==> c.lo > 0
    &&& c.lo as nat % blk(b) == 0 && c.bump as nat % blk(b) == 0 && c.end as nat % blk(b) == 0
    &&& c.free.no_duplicates()
    &&& forall|i: int| 0 <= i < c.free.len() ==> c.lo <= #[trigger] c.free[i] < c.bump && c.free[i] as nat % blk(b) == 0
}

/// Every class is whole and no two areas meet.
pub open spec fn heap_inv(h: HeapV) -> bool {
    &&& h.len() == 64
    &&& forall|b: int| 0 <= b < 64 ==> class_ok(b, #[trigger] h[b])
    &&& forall|b: int, d: int| 0 <= b < 64 && 0 <= d < 64 && b != d ==>
        (#[trigger] h[b]).end <= (#[trigger] h[d]).lo || h[d].end <= h[b].lo || h[b].lo == h[b].end || h[d].lo == h[d].end
}

/// The areas are where they were.
pub open spec fn same_areas(h: HeapV, h2: HeapV) -> bool {
    h2.len() == h.len() && forall|b: int| 0 <= b < h.len() ==> (#[trigger] h2[b]).lo == h[b].lo && h2[b].end == h[b].end
}

/// A heap from which nothing was requested yet.
pub open spec fn fresh(h: HeapV) -> bool {
    heap_inv(h) && forall|b: int| 0 <= b < 64 ==> (#[trigger] h[b]).bump == h[b].lo && h[b].free.len() == 0
}

/// Two multiples of `n` are equal or at least `n` apart.
pub proof fn lemma_apart(a: int, c: int, n: int)
    requires n > 0, a % n == 0, c % n == 0, a < c,
    ensures a + n <= c,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a, n);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(c, n);
    let (x, y) = (a / n, c / n);
    assert(n * x == x * n && n * y == y * n && (x + 1) * n == x * n + n) by (nonlinear_arith);
    if y <= x { vstd::arithmetic::mul::lemma_mul_inequality(y, x, n); }
    vstd::arithmetic::mul::lemma_mul_inequality(x + 1, y, n);
}

pub proof fn lemma_add_mod(a: int, n: int)
    requires n > 0, a % n == 0,
    ensures (a + n) % n == 0,
{
    vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(a, n);
}

pub proof fn lemma_blk_pos(b: int)
    requires 0 <= b,
    ensures blk(b) > 0,
{
    lemma_pow2_pos((b + 1) as nat);
}

/// **An allocation**: a block that was not live is now, inside the class's area, `size` bytes long, aligned; every other
/// block is live exactly as before; the areas stay. It fails only when the class has none left.
#[verifier::spinoff_prover]
pub proof fn theorem_alloc(h: HeapV, size: u64, align: u64)
    requires heap_inv(h), size >= 1, align >= 1,
    ensures ({
        let b = cls_of(size, align);
        let (h2, a) = h_alloc(h, size, align);
        &&& heap_inv(h2) && same_areas(h, h2)
        &&& a == 0 <==> h[b].free.len() == 0 && h[b].bump == h[b].end
        &&& a == 0 ==> h2 == h
        &&& a != 0 ==> {
            &&& live(h2, b, a) && !live(h, b, a)
            &&& h[b].lo <= a && a + size <= a + blk(b) <= h[b].end
            &&& is_pow2(align) ==> a % align == 0
        }
        &&& forall|d: int, x: u64| !(a != 0 && d == b && x == a) ==> #[trigger] live(h2, d, x) == live(h, d, x)
    }),
{
    lemma_cls(size, align);
    let b = cls_of(size, align);
    let c = h[b];
    let (h2, a) = h_alloc(h, size, align);
    lemma_blk_pos(b);
    assert(class_ok(b, c));
    let n = blk(b) as int;
    if c.free.len() > 0 {
        let k = c.free.len() - 1;
        let f = c.free.drop_last();
        assert(c.free[k] == a);
        assert(c.free.contains(a));
        lemma_apart(a as int, c.bump as int, n);
        assert forall|i: int| 0 <= i < f.len() implies c.lo <= #[trigger] f[i] < c.bump && f[i] as nat % blk(b) == 0 by {
            assert(f[i] == c.free[i]);
        }
        assert forall|x: u64| #[trigger] c.free.contains(x) == (f.contains(x) || x == a) by {
            if c.free.contains(x) {
                let i = choose|i: int| 0 <= i < c.free.len() && c.free[i] == x;
                if i < k { assert(f[i] == x); }
            }
            if f.contains(x) {
                let i = choose|i: int| 0 <= i < f.len() && f[i] == x;
                assert(c.free[i] == x);
            }
        }
        assert(!f.contains(a)) by {
            if f.contains(a) {
                let i = choose|i: int| 0 <= i < f.len() && f[i] == a;
                assert(c.free[i] == a && i != k);
            }
        }
        assert(class_ok(b, h2[b]));
    } else if c.bump != c.end {
        lemma_apart(c.bump as int, c.end as int, n);
        lemma_add_mod(c.bump as int, n);
        assert(class_ok(b, h2[b]));
        assert forall|x: u64| x != a implies #[trigger] live(h2, b, x) == live(h, b, x) by {
            if live(h2, b, x) && x >= c.bump { lemma_apart(a as int, x as int, n); }
        }
    }
    if a != 0 && is_pow2(align) {
        let k = choose|k: nat| #[trigger] pow2(k) == align;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(a as int, n);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n, align as int);
        let (q, m) = (a as int / n, n / align as int);
        assert(a as int == align * (m * q)) by (nonlinear_arith)
            requires a as int == n * q, n == align * m;
        vstd::arithmetic::div_mod::lemma_mod_multiples_basic(m * q, align as int);
        assert((m * q) * align == align * (m * q)) by (nonlinear_arith);
    }
    assert forall|d: int, x: u64| !(a != 0 && d == b && x == a) implies #[trigger] live(h2, d, x) == live(h, d, x) by {
        if d != b && 0 <= d < 64 { assert(h2[d] == h[d]); }
    }
    assert forall|d: int| 0 <= d < 64 implies class_ok(d, #[trigger] h2[d]) by {
        if d != b { assert(h2[d] == h[d]); }
    }
}

/// **A free** of a live block: it is not live any more, and every other block is as before.
#[verifier::spinoff_prover]
pub proof fn theorem_free(h: HeapV, ptr: u64, size: u64, align: u64)
    requires heap_inv(h), size >= 1, align >= 1, live(h, cls_of(size, align), ptr),
    ensures ({
        let b = cls_of(size, align);
        let h2 = h_free(h, ptr, size, align);
        &&& heap_inv(h2) && same_areas(h, h2)
        &&& !live(h2, b, ptr)
        &&& forall|d: int, x: u64| !(d == b && x == ptr) ==> #[trigger] live(h2, d, x) == live(h, d, x)
    }),
{
    lemma_cls(size, align);
    let b = cls_of(size, align);
    let c = h[b];
    let h2 = h_free(h, ptr, size, align);
    let f = h2[b].free;
    assert(f[c.free.len() as int] == ptr);
    assert forall|x: u64| #[trigger] f.contains(x) == (c.free.contains(x) || x == ptr) by {
        if c.free.contains(x) {
            let i = choose|i: int| 0 <= i < c.free.len() && c.free[i] == x;
            assert(f[i] == x);
        }
    }
    assert(class_ok(b, h2[b])) by {
        assert forall|i: int, j: int| 0 <= i < f.len() && 0 <= j < f.len() && i != j implies f[i] != f[j] by {
            if i < c.free.len() { assert(c.free.contains(f[i])); }
            if j < c.free.len() { assert(c.free.contains(f[j])); }
        }
    }
    assert forall|d: int, x: u64| !(d == b && x == ptr) implies #[trigger] live(h2, d, x) == live(h, d, x) by {
        if d != b && 0 <= d < 64 { assert(h2[d] == h[d]); }
    }
    assert forall|d: int| 0 <= d < 64 implies class_ok(d, #[trigger] h2[d]) by {
        if d != b { assert(h2[d] == h[d]); }
    }
}

/// **Live blocks are disjoint**, and each lies in its class's area.
pub proof fn theorem_disjoint(h: HeapV, b: int, a: u64, d: int, x: u64)
    requires heap_inv(h), live(h, b, a), live(h, d, x),
    ensures
        h[b].lo <= a && a + blk(b) <= h[b].end,
        b != d || a != x ==> a + blk(b) <= x || x + blk(d) <= a,
{
    lemma_blk_pos(b);
    lemma_blk_pos(d);
    assert(class_ok(b, h[b]) && class_ok(d, h[d]));
    lemma_apart(a as int, h[b].bump as int, blk(b) as int);
    lemma_apart(x as int, h[d].bump as int, blk(d) as int);
    if b == d {
        if a < x { lemma_apart(a as int, x as int, blk(b) as int); }
        if x < a { lemma_apart(x as int, a as int, blk(b) as int); }
    }
}

/// What the caller of an allocation knows of the block at `a`: it is live and was not, holds `size` bytes, is aligned and
/// meets no block that was live before; a null `a` means that the class has none left, and changes nothing.
pub open spec fn granted(h: HeapV, size: u64, align: u64, h2: HeapV, a: u64) -> bool {
    let b = cls_of(size, align);
    &&& a == 0 ==> h2 == h && h[b].free.len() == 0 && h[b].bump == h[b].end
    &&& a != 0 ==> {
        &&& live(h2, b, a) && !live(h, b, a) && size <= blk(b) && a + blk(b) <= u64::MAX
        &&& is_pow2(align) ==> a % align == 0
        &&& forall|d: int, x: u64| #[trigger] live(h, d, x) ==> a + blk(b) <= x || x + blk(d) <= a
    }
    &&& forall|d: int, x: u64| !(a != 0 && d == b && x == a) ==> #[trigger] live(h2, d, x) == live(h, d, x)
}

/// What the caller of a free knows: that block is not live any more, and every other is as before.
pub open spec fn returned(h: HeapV, ptr: u64, size: u64, align: u64, h2: HeapV) -> bool {
    let b = cls_of(size, align);
    &&& !live(h2, b, ptr)
    &&& forall|d: int, x: u64| !(d == b && x == ptr) ==> #[trigger] live(h2, d, x) == live(h, d, x)
}

/// `granted` or `returned`, by the request.
pub open spec fn served(h: HeapV, r: Req, h2: HeapV, a: u64) -> bool {
    match r {
        Req::Alloc { size, align } => granted(h, size, align, h2, a),
        Req::Free { ptr, size, align } => returned(h, ptr, size, align, h2),
    }
}

/// **Every request is served**: the allocator's whole promise to its caller, `x86::alloc::alloc_post`'s last clause.
pub proof fn theorem_served(h: HeapV, r: Req)
    requires
        heap_inv(h),
        match r {
            Req::Alloc { size, align } => size >= 1 && align >= 1,
            Req::Free { ptr, size, align } => size >= 1 && align >= 1 && live(h, cls_of(size, align), ptr),
        },
    ensures heap_inv(step(h, r).0), served(h, r, step(h, r).0, step(h, r).1), r is Free ==> forall|a: u64| #[trigger] served(h, r, step(h, r).0, a),
{
    match r {
        Req::Alloc { size, align } => {
            theorem_alloc(h, size, align);
            lemma_cls(size, align);
            let (h2, a) = h_alloc(h, size, align);
            let b = cls_of(size, align);
            if a != 0 {
                assert forall|d: int, x: u64| #[trigger] live(h, d, x) implies a + blk(b) <= x || x + blk(d) <= a by {
                    assert(!(d == b && x == a));
                    assert(live(h2, d, x));
                    theorem_disjoint(h2, b, a, d, x);
                }
            }
        },
        Req::Free { ptr, size, align } => theorem_free(h, ptr, size, align),
    }
}

/// Fewer blocks are free than were handed out while one is live: a free finds room on the stack.
#[verifier::spinoff_prover]
pub proof fn theorem_room(h: HeapV, b: int, a: u64)
    requires heap_inv(h), live(h, b, a),
    ensures (h[b].free.len() + 1) * blk(b) <= h[b].end - h[b].lo,
{
    let c = h[b];
    let n = blk(b) as int;
    lemma_blk_pos(b);
    assert(class_ok(b, c));
    // the indices of the free blocks and of `a`, all different and below the number handed out
    let m = (c.bump - c.lo) / n;
    vstd::arithmetic::div_mod::lemma_small_mod(0, n as nat);
    vstd::arithmetic::div_mod::lemma_sub_mod_noop(c.bump as int, c.lo as int, n);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(c.bump - c.lo, n);
    let g = c.free.push(a);
    let ix = Seq::new(g.len(), |i: int| (g[i] - c.lo) / n);
    assert forall|i: int| 0 <= i < g.len() implies 0 <= #[trigger] ix[i] < m && g[i] == c.lo + n * ix[i] by {
        if i < c.free.len() { assert(g[i] == c.free[i]); }
        assert(c.lo <= g[i] < c.bump && g[i] as nat % blk(b) == 0);
        vstd::arithmetic::div_mod::lemma_sub_mod_noop(g[i] as int, c.lo as int, n);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(g[i] - c.lo, n);
        let x = ix[i];
        assert(g[i] - c.lo == n * x);
        assert(0 <= x < m) by (nonlinear_arith)
            requires 0 <= n * x < n * m, n > 0;
    }
    assert(ix.no_duplicates()) by {
        assert forall|i: int, j: int| 0 <= i < ix.len() && 0 <= j < ix.len() && i != j implies ix[i] != ix[j] by {
            if ix[i] == ix[j] {
                assert(g[i] == g[j]);
                if i < c.free.len() && j < c.free.len() { assert(c.free[i] == c.free[j]); }
                else if i < c.free.len() { assert(c.free.contains(a)); }
                else { assert(c.free.contains(a)); }
            }
        }
    }
    lemma_pigeon(ix, m as nat);
    assert((c.free.len() + 1) * n <= m * n) by (nonlinear_arith)
        requires c.free.len() + 1 <= m, n > 0;
    assert(m * n == n * m) by (nonlinear_arith);
}

/// Different numbers below `m` are at most `m`.
proof fn lemma_pigeon(s: Seq<int>, m: nat)
    requires s.no_duplicates(), forall|i: int| 0 <= i < s.len() ==> 0 <= #[trigger] s[i] < m,
    ensures s.len() <= m,
{
    s.unique_seq_to_set();
    let all = vstd::set_lib::set_int_range(0, m as int);
    vstd::set_lib::lemma_int_range(0, m as int);
    assert(s.to_set().subset_of(all)) by {
        assert forall|x: int| #[trigger] s.to_set().contains(x) implies all.contains(x) by {
            let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
            assert(0 <= s[i] < m);
        }
    }
    vstd::set_lib::lemma_len_subset(s.to_set(), all);
}

// ---- histories ----

/// Requests as Rust's allocation API makes them: sizes and alignments at least 1, and only live blocks freed.
pub open spec fn valid(h0: HeapV, rs: Seq<Req>) -> bool
    decreases rs.len(),
{
    rs.len() == 0 || valid(h0, rs.drop_last()) && match rs.last() {
        Req::Alloc { size, align } => size >= 1 && align >= 1,
        Req::Free { ptr, size, align } => size >= 1 && align >= 1 && live(replay(h0, rs.drop_last()), cls_of(size, align), ptr),
    }
}

/// The invariant holds, and the areas stay, after every valid history.
pub proof fn theorem_history(h0: HeapV, rs: Seq<Req>)
    requires heap_inv(h0), valid(h0, rs),
    ensures heap_inv(replay(h0, rs)), same_areas(h0, replay(h0, rs)),
    decreases rs.len(),
{
    if rs.len() > 0 {
        theorem_history(h0, rs.drop_last());
        let h = replay(h0, rs.drop_last());
        match rs.last() {
            Req::Alloc { size, align } => theorem_alloc(h, size, align),
            Req::Free { ptr, size, align } => theorem_free(h, ptr, size, align),
        }
    }
}

} // verus!
