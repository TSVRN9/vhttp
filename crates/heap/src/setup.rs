//! The records of the 64 classes, 8 words each, as the entry points' machine code reads them (`x86::alloc_rep`), and
//! their set-up at start-up from one reserved region per class: the free stack first, then the area. Safe code on an
//! array: it touches no block.
use crate::model::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma2_to64, lemma_pow2_adds, lemma_pow2_strictly_increases, pow2};
use vstd::prelude::*;

verus! {

/// The words of a record: the address past the top of the free stack and that of its bottom, the first block never handed
/// out, the area's end, the block size, the area's start; the last two are 0.
pub const TOP: usize = 0;
pub const STK: usize = 1;
pub const BUMP: usize = 2;
pub const END: usize = 3;
pub const BLK: usize = 4;
pub const LO: usize = 5;
pub const WORDS: usize = 512;

pub open spec fn rw(w: Seq<u64>, b: int, j: int) -> u64 { w[8 * b + j] }

/// Class `b`'s record has no blocks.
pub open spec fn rec_zero(w: Seq<u64>, b: int) -> bool { forall|i: int| 8 * b <= i < 8 * b + 8 ==> #[trigger] w[i] == 0 }

/// Class `b`'s record puts `cap` blocks and a stack for as many addresses into `[p, p + n)`, nothing handed out yet.
pub open spec fn rec_set(w: Seq<u64>, b: int, p: u64, n: nat, cap: nat) -> bool {
    let (lo, end) = (rw(w, b, 5), rw(w, b, 3));
    &&& p > 0 && p % 8 == 0
    &&& rw(w, b, 0) == p && rw(w, b, 1) == p
    &&& rw(w, b, 2) == lo
    &&& rw(w, b, 4) == blk(b)
    &&& p + 8 * cap <= lo
    &&& end == lo + cap * blk(b)
    &&& end <= p + n <= u64::MAX
    &&& lo as nat % blk(b) == 0
}

/// What class `b` reserves for blocks of `2^lg` bytes together: the stack, the area, and room to align the area.
pub open spec fn map_len(b: int, lg: int) -> nat { 8 * pow2((lg - b - 1) as nat) + pow2(lg as nat) + blk(b) }

pub open spec fn lg_ok(b: int, lg: int) -> bool { 3 <= b < lg <= 40 }

fn p2(k: u32) -> (r: u64)
    requires k < 64,
    ensures r == pow2(k as nat), r > 0,
{
    proof {
        vstd::arithmetic::power2::lemma_pow2_pos(k as nat);
        lemma2_to64();
        lemma_pow2_strictly_increases(k as nat, 64);
        vstd::bits::lemma_u64_shl_is_mul(1, k as u64);
    }
    1u64 << k
}

/// The size of the mapping to ask for, 0 for a pair that is not `lg_ok`.
pub fn map_len_x(b: usize, lg: u32) -> (r: u64)
    ensures
        lg_ok(b as int, lg as int) ==> r == map_len(b as int, lg as int) && 0 < r < 0x400_0000_0000,
        !lg_ok(b as int, lg as int) ==> r == 0,
{
    if b < 3 || lg > 40 || b >= lg as usize {
        return 0;
    }
    let b = b as u32;
    proof { lemma_lens(b as int, lg as int); }
    8 * p2(lg - b - 1) + p2(lg) + p2(b + 1)
}

proof fn lemma_lens(b: int, lg: int)
    requires lg_ok(b, lg),
    ensures
        pow2((lg - b - 1) as nat) <= 0x10_0000_0000, 0 < pow2(lg as nat) <= 0x100_0000_0000, 16 <= blk(b) <= 0x100_0000_0000,
        pow2((lg - b - 1) as nat) * blk(b) == pow2(lg as nat),
{
    lemma2_to64();
    vstd::arithmetic::power2::lemma2_to64_rest();
    assert(pow2(36) == 0x10_0000_0000 && pow2(40) == 0x100_0000_0000);
    if lg - b - 1 < 36 { lemma_pow2_strictly_increases((lg - b - 1) as nat, 36); }
    if lg < 40 { lemma_pow2_strictly_increases(lg as nat, 40); }
    if b + 1 < 40 { lemma_pow2_strictly_increases((b + 1) as nat, 40); }
    if 4 < b + 1 { lemma_pow2_strictly_increases(4, (b + 1) as nat); }
    vstd::arithmetic::power2::lemma_pow2_pos(lg as nat);
    lemma_pow2_adds((lg - b - 1) as nat, (b + 1) as nat);
}

/// Writes class `b`'s record for the mapping at `p` of `map_len(b, lg)` bytes. Refuses, changing nothing, an address that
/// is 0, not a multiple of 8, or too high.
pub fn set_class(w: &mut [u64; 512], b: usize, lg: u32, p: u64) -> (r: bool)
    ensures
        r ==> lg_ok(b as int, lg as int) && rec_set(final(w)@, b as int, p, map_len(b as int, lg as int), pow2((lg - b - 1) as nat)),
        !r ==> final(w)@ == old(w)@,
        forall|i: int| 0 <= i < 512 && !(8 * b <= i < 8 * b + 8) ==> #[trigger] final(w)@[i] == old(w)@[i],
{
    if b < 3 || lg > 40 || b >= lg as usize || p == 0 || p % 8 != 0 || p >= 0x8000_0000_0000 {
        return false;
    }
    proof { lemma_lens(b as int, lg as int); }
    let cap = p2(lg - b as u32 - 1);
    let k = p2(b as u32 + 1);
    let t = p + 8 * cap;
    let m = t % k;
    let lo = if m == 0 { t } else { t + (k - m) };
    proof {
        if m != 0 {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(t as int, k as int);
            let q = t as int / k as int;
            assert(lo == k * (q + 1)) by (nonlinear_arith)
                requires t == k * q + m, lo == t + (k - m);
            vstd::arithmetic::div_mod::lemma_mod_multiples_basic(q + 1, k as int);
            assert((q + 1) * k == k * (q + 1)) by (nonlinear_arith);
        }
    }
    let end = lo + p2(lg);
    let i = 8 * b;
    w[i + TOP] = p;
    w[i + STK] = p;
    w[i + BUMP] = lo;
    w[i + END] = end;
    w[i + BLK] = k;
    w[i + LO] = lo;
    true
}

/// Whether a block for `(old, align)` serves `(new, align)` too: both sizes have the same class.
pub fn same_class(old: u64, new: u64, align: u64) -> (r: bool)
    ensures r ==> old >= 1 && new >= 1 && align >= 1 && cls_of(old, align) == cls_of(new, align),
{
    if old == 0 || new == 0 || align == 0 {
        return false;
    }
    let (x, y) = ((old - 1) | (align - 1) | 15, (new - 1) | (align - 1) | 15);
    let r = (x ^ y) < (x & y);
    proof {
        if r {
            let (ghost_o, ghost_n, ghost_a) = ((old - 1) as u64, (new - 1) as u64, (align - 1) as u64);
            assert((ghost_o | ghost_a | 15) >= 15) by (bit_vector);
            assert((ghost_n | ghost_a | 15) >= 15) by (bit_vector);
            lemma_same_top(x, y);
        }
    }
    r
}

/// The highest bits agree when the differing bits are below them.
proof fn lemma_same_top(x: u64, y: u64)
    requires x > 0, y > 0, (x ^ y) < (x & y),
    ensures top_bit(x as nat) == top_bit(y as nat),
{
    let k = top_bit(x as nat);
    lemma_top_bit(x as nat);
    lemma2_to64();
    if k >= 64 {
        if k > 64 { lemma_pow2_strictly_increases(64, k); }
        assert(false);
    }
    let s = k as u64;
    vstd::bits::lemma_u64_shr_is_div(x, s);
    vstd::bits::lemma_u64_shr_is_div(y, s);
    let p = pow2(k) as int;
    lemma_pow2_adds(1, k);
    assert(x as int / p == 1) by (nonlinear_arith)
        requires p <= x < 2 * p, p > 0;
    assert(x >> s == 1);
    assert(y >> s == 1) by (bit_vector)
        requires x >> s == 1, (x ^ y) < (x & y), s < 64;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(y as int, p);
    vstd::arithmetic::div_mod::lemma_mod_bound(y as int, p);
    assert(p <= y < 2 * p) by (nonlinear_arith)
        requires y as int == p * 1 + y as int % p, 0 <= y as int % p < p;
    lemma_top_bit_is(y as nat, k);
}

/// The areas and stacks that records written by `set_class` describe, as a heap: `x86::alloc_rep` shows the entry
/// points' invariant from it.
pub open spec fn fresh_v(w: Seq<u64>) -> HeapV {
    Seq::new(64, |b: int| ClassV { lo: rw(w, b, 5), end: rw(w, b, 3), bump: rw(w, b, 2), free: Seq::empty() })
}

/// Class `b`'s region: `(0, 0)` for one with no blocks.
pub open spec fn reg_ok(w: Seq<u64>, b: int, r: (u64, nat)) -> bool {
    if r.1 == 0 { rec_zero(w, b) } else { exists|cap: nat| #[trigger] rec_set(w, b, r.0, r.1, cap) }
}

/// Records set from regions that do not meet are a heap from which nothing was requested.
#[verifier::spinoff_prover]
pub proof fn lemma_fresh(w: Seq<u64>, rs: Seq<(u64, nat)>)
    requires
        w.len() == 512, rs.len() == 64,
        forall|b: int| 0 <= b < 64 ==> reg_ok(w, b, #[trigger] rs[b]),
        forall|b: int, d: int| 0 <= b < d < 64 && rs[b].1 > 0 && rs[d].1 > 0 ==>
            (#[trigger] rs[b]).0 + rs[b].1 <= (#[trigger] rs[d]).0 || rs[d].0 + rs[d].1 <= rs[b].0,
    ensures fresh(fresh_v(w)),
{
    let h = fresh_v(w);
    assert forall|b: int| 0 <= b < 64 implies class_ok(b, #[trigger] h[b])
        && (rs[b].1 == 0 ==> h[b].lo == h[b].end) && (rs[b].1 > 0 ==> rs[b].0 <= h[b].lo && h[b].end <= rs[b].0 + rs[b].1) by {
        assert(reg_ok(w, b, rs[b]));
        lemma_blk_pos(b);
        let n = blk(b) as int;
        if rs[b].1 == 0 {
            assert(rw(w, b, 5) == 0 && rw(w, b, 3) == 0 && rw(w, b, 2) == 0);
            vstd::arithmetic::div_mod::lemma_small_mod(0, blk(b));
        } else {
            let cap = choose|cap: nat| #[trigger] rec_set(w, b, rs[b].0, rs[b].1, cap);
            assert(cap * n >= 0) by (nonlinear_arith) requires n > 0, cap >= 0;
            vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(cap as int, h[b].lo as int, n);
            assert(n * cap == cap * n) by (nonlinear_arith);
        }
    }
    assert forall|b: int, d: int| 0 <= b < 64 && 0 <= d < 64 && b != d implies
        (#[trigger] h[b]).end <= (#[trigger] h[d]).lo || h[d].end <= h[b].lo || h[b].lo == h[b].end || h[d].lo == h[d].end by {
        let (x, y) = if b < d { (rs[b], rs[d]) } else { (rs[d], rs[b]) };
    }
}

} // verus!
