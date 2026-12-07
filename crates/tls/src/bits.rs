//! Bit facts for the negotiation masks (9b5 P5): a mask is a subset of another iff `a & !b == 0`, and a one-bit mask
//! meets another iff the bit is set.
use vstd::prelude::*;
#[allow(unused_imports)]
use crate::ch_machine::*;

verus! {

/// The low `n` bits.
pub open spec fn low(n: nat) -> u64 {
    if n >= 64 {
        0xffff_ffff_ffff_ffffu64
    } else {
        !(0xffff_ffff_ffff_ffffu64 << (n as u64))
    }
}

/// Every bit of `a` below `n` is a bit of `b`.
pub open spec fn sub_below(a: u64, b: u64, n: nat) -> bool {
    forall|j: nat| j < n ==> (#[trigger] bit(a, j) ==> bit(b, j))
}

proof fn bv_low_step(c: u64, a: u64, b: u64, n: u64)
    by (bit_vector)
    requires
        n < 63,
        c == a & !b,
    ensures
        (c & !(0xffff_ffff_ffff_ffffu64 << (n + 1)) == 0) == ((c & !(0xffff_ffff_ffff_ffffu64 << n)) == 0 && !((a >> n) & 1 == 1 && (b >> n)
            & 1 != 1)),
{
}

proof fn bv_low_last(c: u64, a: u64, b: u64)
    by (bit_vector)
    requires
        c == a & !b,
    ensures
        (c & 0xffff_ffff_ffff_ffffu64 == 0) == ((c & !(0xffff_ffff_ffff_ffffu64 << 63u64)) == 0 && !((a >> 63u64) & 1 == 1 && (b
            >> 63u64) & 1 != 1)),
{
}

proof fn bv_low_zero(c: u64)
    by (bit_vector)
    ensures
        c & !(0xffff_ffff_ffff_ffffu64 << 0u64) == 0,
{
}

proof fn lemma_sub_below(a: u64, b: u64, n: nat)
    requires
        n <= 64,
    ensures
        ((a & !b) & low(n) == 0) == sub_below(a, b, n),
    decreases n,
{
    let c = a & !b;
    if n == 0 {
        bv_low_zero(c);
    } else {
        let m = (n - 1) as nat;
        lemma_sub_below(a, b, m);
        if n < 64 {
            bv_low_step(c, a, b, m as u64);
        } else {
            bv_low_last(c, a, b);
        }
        if sub_below(a, b, m) && !(bit(a, m) && !bit(b, m)) {
            assert forall|j: nat| j < n implies (#[trigger] bit(a, j) ==> bit(b, j)) by {
                if j < m {
                    assert(bit(a, j) ==> bit(b, j));
                }
            }
        }
        if sub_below(a, b, n) {
            assert(bit(a, m) ==> bit(b, m));
            assert forall|j: nat| j < m implies (#[trigger] bit(a, j) ==> bit(b, j)) by {
                assert(j < n);
            }
        }
    }
}

proof fn bv_all(c: u64)
    by (bit_vector)
    ensures
        c & 0xffff_ffff_ffff_ffffu64 == c,
{
}

/// `a`'s bits are among `b`'s.
pub proof fn lemma_sub_mask(a: u64, b: u64)
    ensures
        (a & !b == 0) == sub_below(a, b, 64),
{
    lemma_sub_below(a, b, 64);
    bv_all(a & !b);
}

proof fn bv_one_bit(a: u64, j: u64)
    by (bit_vector)
    requires
        j < 64,
    ensures
        ((a & (1u64 << j)) != 0) == ((a >> j) & 1 == 1),
{
}

/// A one-bit mask meets `a` iff that bit of `a` is set.
pub proof fn lemma_one_bit(a: u64, j: nat)
    requires
        j < 64,
    ensures
        ((a & (1u64 << (j as u64))) != 0) == bit(a, j),
{
    bv_one_bit(a, j as u64);
}

proof fn bv_zero_bits(c: u64)
    by (bit_vector)
    ensures
        (c & !0u64 == 0) == (c == 0),
{
}

/// A mask is zero iff it has no bit.
pub proof fn lemma_zero_mask(a: u64)
    ensures
        (a == 0) == (forall|j: nat| j < 64 ==> !#[trigger] bit(a, j)),
{
    lemma_sub_mask(a, 0);
    bv_zero_bits(a);
    lemma_bit_zero_all();
}

proof fn lemma_bit_zero_all()
    ensures
        forall|j: nat| j < 64 ==> !#[trigger] bit(0u64, j),
{
    assert forall|j: nat| j < 64 implies !#[trigger] bit(0u64, j) by {
        lemma_bit_zero(j as u64);
    }
}

/// `mask_add` sets no bit at or above `d`'s length.
pub proof fn lemma_mask_add_hi(d: Seq<u16>, m: u64, x: u16, j: nat)
    requires
        d_ok(d),
        d.len() <= j < 64,
    ensures
        bit(mask_add(d, m, x), j) == bit(m, j),
{
    lemma_idx16(d, x);
    if let Some(i) = idx16(d, x) {
        lemma_bit_or(m, i as u64, j as u64);
    }
}

} // verus!
