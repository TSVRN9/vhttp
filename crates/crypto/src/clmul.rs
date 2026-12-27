//! GF(2^128) multiplication for GHASH (SP 800-38D §6.3) from integer multiplications: carry-less products of 64-bit
//! words by multiplying operands whose bits are four apart ("multiplication with holes"), one Karatsuba level for 128
//! bits, then one reduction. Proved equal to Algorithm 1 (`gcm::gf128_mul`). No branch and no index on the operands.
#[allow(unused_imports)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::gcm::{gf128_loop, gf128_mul};

verus! {

// ---------------------------------------------------------------- the carry-less product
// Every bit_vector lemma here shifts by a constant: a variable shift of 128 bits is beyond the solver's limit.

/// The carry-less (GF(2)[x]) product of the low `n` bits of `a` by `b`.
pub open spec fn cl(a: u128, b: u128, n: nat) -> u128
    decreases n,
{
    if n == 0 {
        0
    } else {
        (if a & 1 == 1 {
            b
        } else {
            0
        }) ^ (cl(a >> 1, b, (n - 1) as nat) << 1)
    }
}

/// 2^n.
spec fn pw(n: nat) -> nat
    decreases n,
{
    if n == 0 {
        1
    } else {
        2 * pw((n - 1) as nat)
    }
}

proof fn lemma_pw()
    ensures
        pw(4) == 16,
        pw(60) == 0x1000_0000_0000_0000,
        pw(61) == 0x2000_0000_0000_0000,
        pw(62) == 0x4000_0000_0000_0000,
        pw(63) == 0x8000_0000_0000_0000,
        pw(64) == 0x1_0000_0000_0000_0000,
        pw(127) == 0x8000_0000_0000_0000_0000_0000_0000_0000,
{
    assert(pw(4) == 16) by (compute_only);
    assert(pw(60) == 0x1000_0000_0000_0000) by (compute_only);
    assert(pw(61) == 0x2000_0000_0000_0000) by (compute_only);
    assert(pw(62) == 0x4000_0000_0000_0000) by (compute_only);
    assert(pw(63) == 0x8000_0000_0000_0000) by (compute_only);
    assert(pw(64) == 0x1_0000_0000_0000_0000) by (compute_only);
    assert(pw(127) == 0x8000_0000_0000_0000_0000_0000_0000_0000) by (compute_only);
}

proof fn lemma_pw_mono(m: nat, n: nat)
    requires
        m <= n,
    ensures
        0 < pw(m) <= pw(n),
    decreases n,
{
    if m < n {
        lemma_pw_mono(m, (n - 1) as nat);
    } else if n > 0 {
        lemma_pw_mono((m - 1) as nat, (n - 1) as nat);
    }
}

proof fn bv_shr1(a: u128) by (bit_vector)
    ensures
        a >> 1 == a / 2,
{
}

proof fn bv_xor_basic(p: u128, q: u128, s: u128, t: u128) by (bit_vector)
    ensures
        (p ^ q) ^ (s ^ t) == (p ^ s) ^ (q ^ t),
        (p ^ q) ^ s == p ^ (q ^ s),
        p ^ 0 == p,
        0 ^ p == p,
        p ^ p == 0,
{
}

proof fn bv_horner_xor_a(a: u128, c: u128, b: u128, u: u128, v: u128) by (bit_vector)
    ensures
        (if (a ^ c) & 1 == 1 {
            b
        } else {
            0u128
        }) ^ ((u ^ v) << 1) == ((if a & 1 == 1 {
            b
        } else {
            0u128
        }) ^ (u << 1)) ^ ((if c & 1 == 1 {
            b
        } else {
            0u128
        }) ^ (v << 1)),
        (a ^ c) >> 1 == (a >> 1) ^ (c >> 1),
{
}

proof fn lemma_cl_xor_a(a: u128, c: u128, b: u128, n: nat)
    ensures
        cl(a ^ c, b, n) == cl(a, b, n) ^ cl(c, b, n),
    decreases n,
{
    if n == 0 {
        bv_xor_basic(0, 0, 0, 0);
    } else {
        let k = (n - 1) as nat;
        lemma_cl_xor_a(a >> 1, c >> 1, b, k);
        bv_horner_xor_a(a, c, b, cl(a >> 1, b, k), cl(c >> 1, b, k));
    }
}

proof fn bv_horner_xor_b(a: u128, b: u128, d: u128, u: u128, v: u128) by (bit_vector)
    ensures
        (if a & 1 == 1 {
            b ^ d
        } else {
            0u128
        }) ^ ((u ^ v) << 1) == ((if a & 1 == 1 {
            b
        } else {
            0u128
        }) ^ (u << 1)) ^ ((if a & 1 == 1 {
            d
        } else {
            0u128
        }) ^ (v << 1)),
{
}

proof fn lemma_cl_xor_b(a: u128, b: u128, d: u128, n: nat)
    ensures
        cl(a, b ^ d, n) == cl(a, b, n) ^ cl(a, d, n),
    decreases n,
{
    if n == 0 {
        bv_xor_basic(0, 0, 0, 0);
    } else {
        let k = (n - 1) as nat;
        lemma_cl_xor_b(a >> 1, b, d, k);
        bv_horner_xor_b(a, b, d, cl(a >> 1, b, k), cl(a >> 1, d, k));
    }
}

proof fn bv_zero() by (bit_vector)
    ensures
        0u128 & 1 == 0,
        0u128 >> 1 == 0,
        0u128 << 1 == 0,
        0u128 ^ 0u128 == 0,
{
}

proof fn lemma_cl_zero(b: u128, n: nat)
    ensures
        cl(0, b, n) == 0,
    decreases n,
{
    if n > 0 {
        bv_zero();
        lemma_cl_zero(b, (n - 1) as nat);
    }
}

// Bits of `a` from `m` on are zero, so a longer product is the same.
proof fn lemma_cl_stable(a: u128, b: u128, m: nat, n: nat)
    requires
        m <= n,
        a < pw(m),
    ensures
        cl(a, b, n) == cl(a, b, m),
    decreases m,
{
    if m == 0 {
        lemma_cl_zero(b, n);
        lemma_cl_zero(b, m);
    } else {
        bv_shr1(a);
        lemma_cl_stable(a >> 1, b, (m - 1) as nat, (n - 1) as nat);
    }
}

proof fn bv_shl1_a(a: u128, b: u128, u: u128) by (bit_vector)
    requires
        a < 0x8000_0000_0000_0000_0000_0000_0000_0000u128,
    ensures
        (a << 1) & 1 == 0,
        (a << 1) >> 1 == a,
        a << 1 == mul(a, 2),
        0u128 ^ u == u,
{
}

// Shifting the left operand by one shifts the product.
proof fn lemma_cl_shl_a(a: u128, b: u128, n: nat)
    requires
        a < 0x8000_0000_0000_0000_0000_0000_0000_0000u128,
    ensures
        cl(a << 1, b, n + 1) == cl(a, b, n) << 1,
{
    bv_shl1_a(a, b, cl(a, b, n) << 1);
}

proof fn bv_horner_shl_b(a: u128, b: u128, u: u128) by (bit_vector)
    ensures
        (if a & 1 == 1 {
            b << 1
        } else {
            0u128
        }) ^ ((u << 1) << 1) == ((if a & 1 == 1 {
            b
        } else {
            0u128
        }) ^ (u << 1)) << 1,
{
}

// Shifting the right operand by one shifts the product.
proof fn lemma_cl_shl_b(a: u128, b: u128, n: nat)
    ensures
        cl(a, b << 1, n) == cl(a, b, n) << 1,
    decreases n,
{
    if n == 0 {
        bv_zero();
    } else {
        let k = (n - 1) as nat;
        lemma_cl_shl_b(a >> 1, b, k);
        bv_horner_shl_b(a, b, cl(a >> 1, b, k));
    }
}

// ---------------------------------------------------------------- multiplication with holes

/// Every nibble of `x` is at most `n`: no carry leaves a nibble in a sum of such numbers while the bounds add to 15.
spec fn nib_le(x: u128, n: nat) -> bool
    decreases x,
{
    x == 0 || (x % 16 <= n && nib_le(x / 16, n))
}

proof fn bv_parity_step(x: u128, y: u128) by (bit_vector)
    requires
        add(x & 0xf, y & 0xf) <= 15,
        add(x, y) / 16 == add(x / 16, y / 16),
        add(x, y) & 0xf == add(x & 0xf, y & 0xf),
        add(x / 16, y / 16) & 0x1111_1111_1111_1111_1111_1111_1111_1111 == ((x / 16)
            & 0x1111_1111_1111_1111_1111_1111_1111_1111) ^ ((y / 16) & 0x1111_1111_1111_1111_1111_1111_1111_1111),
    ensures
        add(x, y) & 0x1111_1111_1111_1111_1111_1111_1111_1111 == (x & 0x1111_1111_1111_1111_1111_1111_1111_1111) ^ (
        y & 0x1111_1111_1111_1111_1111_1111_1111_1111),
{
}

proof fn bv_mod16(x: u128) by (bit_vector)
    ensures
        x & 0xf == x % 16,
{
}

proof fn bv_zero_mask() by (bit_vector)
    ensures
        0u128 & 0x1111_1111_1111_1111_1111_1111_1111_1111 == 0,
        0u128 ^ 0u128 == 0,
{
}

// Adding without a carry between nibbles: the bounds add, and the low bit of each nibble is the xor.
proof fn lemma_nib_add(x: u128, y: u128, m: nat, n: nat)
    requires
        nib_le(x, m),
        nib_le(y, n),
        m + n <= 15,
        x + y <= u128::MAX,
    ensures
        nib_le((x + y) as u128, m + n),
        ((x + y) as u128) & 0x1111_1111_1111_1111_1111_1111_1111_1111 == (x & 0x1111_1111_1111_1111_1111_1111_1111_1111)
            ^ (y & 0x1111_1111_1111_1111_1111_1111_1111_1111),
    decreases x + y,
{
    let z = (x + y) as u128;
    if x == 0 && y == 0 {
        bv_zero_mask();
    } else {
        assert(x % 16 <= m && nib_le(x / 16, m));
        assert(y % 16 <= n && nib_le(y / 16, n));
        lemma_nib_add(x / 16, y / 16, m, n);
        assert(z / 16 == x / 16 + y / 16);
        assert(z % 16 == x % 16 + y % 16);
        bv_mod16(x);
        bv_mod16(y);
        bv_mod16(z);
        bv_parity_step(x, y);
    }
}

proof fn bv_align(a: u128) by (bit_vector)
    requires
        a & !0x1111_1111_1111_1111_1111_1111_1111_1111u128 == 0,
    ensures
        a & 0xf <= 1,
        a & 0xf == a & 1,
        (a >> 4) & !0x1111_1111_1111_1111_1111_1111_1111_1111u128 == 0,
        a >> 4 == a / 16,
        a == add(mul(a >> 4, 16), a & 1),
        a >> 4 <= 0x0fff_ffff_ffff_ffff_ffff_ffff_ffff_ffff,
        (a >> 1) & 1 == 0,
        ((a >> 1) >> 1) & 1 == 0,
        (((a >> 1) >> 1) >> 1) & 1 == 0,
        (((a >> 1) >> 1) >> 1) >> 1 == a >> 4,
{
}

proof fn bv_low_nib(t: u128) by (bit_vector)
    requires
        t & 0xf <= 1,
        (t / 16) & 0x1111_1111_1111_1111_1111_1111_1111_1111 == t / 16,
    ensures
        t & 0x1111_1111_1111_1111_1111_1111_1111_1111 == t,
{
}

// A number with bits only at multiples of four has nibbles of at most one.
proof fn lemma_aligned_nib(b: u128)
    requires
        b & !0x1111_1111_1111_1111_1111_1111_1111_1111u128 == 0,
    ensures
        nib_le(b, 1),
    decreases b,
{
    if b != 0 {
        bv_align(b);
        bv_mod16(b);
        lemma_aligned_nib(b / 16);
    }
}

proof fn bv_drop_zero(u: u128, t: u128) by (bit_vector)
    ensures
        0u128 ^ (u << 1) == u << 1,
        (((u << 1) << 1) << 1) << 1 == u << 4,
        t ^ (u << 4) == (u << 4) ^ t,
{
}

// Bits 1..4 of an aligned operand are zero: four steps of the product are one.
proof fn lemma_cl_nibble(a: u128, b: u128, n: nat)
    requires
        a & !0x1111_1111_1111_1111_1111_1111_1111_1111u128 == 0,
    ensures
        cl(a, b, n + 4) == (if a & 1 == 1 {
            b
        } else {
            0
        }) ^ (cl(a >> 4, b, n) << 4),
{
    bv_align(a);
    let a1 = a >> 1;
    let a2 = a1 >> 1;
    let a3 = a2 >> 1;
    let c = cl(a >> 4, b, n);
    bv_drop_zero(c, 0);
    assert(cl(a3, b, n + 1) == c << 1) by {
        bv_drop_zero(c, 0);
    }
    assert(cl(a2, b, n + 2) == (c << 1) << 1) by {
        bv_drop_zero(c << 1, 0);
    }
    assert(cl(a1, b, n + 3) == ((c << 1) << 1) << 1) by {
        bv_drop_zero((c << 1) << 1, 0);
    }
}

proof fn bv_shift_mask(p: u128) by (bit_vector)
    requires
        p < 0x0100_0000_0000_0000_0000_0000_0000_0000u128,
    ensures
        mul(p, 16) == p << 4,
        (p << 4) & 0x1111_1111_1111_1111_1111_1111_1111_1111 == (p & 0x1111_1111_1111_1111_1111_1111_1111_1111) << 4,
{
}

// The integer product of two aligned operands, the left one below 2^(4j) with j <= 15, has nibbles of at most j (no
// carry is lost), and the low bit of each nibble is the carry-less product.
proof fn lemma_holes_prefix(a: u128, b: u128, j: nat)
    requires
        a & !0x1111_1111_1111_1111_1111_1111_1111_1111u128 == 0,
        b & !0x1111_1111_1111_1111_1111_1111_1111_1111u128 == 0,
        a < pw(4 * j),
        b < 0x1_0000_0000_0000_0000u128,
        j <= 15,
    ensures
        a * b < pw(4 * j) * 0x1_0000_0000_0000_0000,
        a * b < 0x1000_0000_0000_0000_0000_0000_0000_0000,
        nib_le((a * b) as u128, j),
        ((a * b) as u128) & 0x1111_1111_1111_1111_1111_1111_1111_1111 == cl(a, b, 4 * j),
    decreases j,
{
    lemma_pw();
    lemma_pw_mono(4 * j, 60);
    assert(a * b < pw(4 * j) * 0x1_0000_0000_0000_0000 && a * b < 0x1000_0000_0000_0000_0000_0000_0000_0000)
        by (nonlinear_arith)
        requires
            0 <= a < pw(4 * j),
            pw(4 * j) <= 0x1000_0000_0000_0000,
            0 <= b < 0x1_0000_0000_0000_0000,
    ;
    if j == 0 {
        assert(a == 0);
        assert(a * b == 0) by (nonlinear_arith)
            requires
                a == 0,
        ;
        bv_zero_mask();
    } else {
        let i = (j - 1) as nat;
        let h = a >> 4;
        bv_align(a);
        assert(pw(4 * j) == 16 * pw(4 * i)) by {
            reveal_with_fuel(pw, 5);
        }
        assert(h < pw(4 * i));
        lemma_holes_prefix(h, b, i);
        lemma_pw_mono(4 * i, 56);
        assert(pw(56) == 0x0100_0000_0000_0000) by (compute_only);
        let p = (h * b) as u128;
        assert(p < 0x0100_0000_0000_0000_0000_0000_0000_0000u128) by (nonlinear_arith)
            requires
                p == h * b,
                0 <= h < 0x0100_0000_0000_0000,
                0 <= b < 0x1_0000_0000_0000_0000,
        ;
        let e = a & 1;
        assert(e == 0 || e == 1) by (bit_vector)
            requires
                e == a & 1,
        ;
        let t: u128 = if e == 1 { b } else { 0u128 };
        assert(a * b == p * 16 + t) by (nonlinear_arith)
            requires
                a == h * 16 + e,
                p == h * b,
                e == 1 ==> t == b,
                e == 0 ==> t == 0,
                e == 0 || e == 1,
        ;
        bv_shift_mask(p);
        let q = (p * 16) as u128;
        assert(q == p << 4);
        assert(q / 16 == p && q % 16 == 0);
        assert(nib_le(q, i));
        if e == 1 {
            lemma_aligned_nib(b);
        }
        assert(nib_le(t, 1));
        lemma_nib_add(q, t, i, 1);
        lemma_nib_one(t);
        lemma_cl_nibble(a, b, 4 * i);
        assert(4 * i + 4 == 4 * j);
        bv_drop_zero(cl(h, b, 4 * i), t);
    }
}

proof fn lemma_nib_one(t: u128)
    requires
        nib_le(t, 1),
    ensures
        t & 0x1111_1111_1111_1111_1111_1111_1111_1111 == t,
    decreases t,
{
    if t == 0 {
        bv_zero_mask();
    } else {
        lemma_nib_one(t / 16);
        bv_mod16(t);
        bv_low_nib(t);
    }
}

proof fn bv_aligned_top(a: u128, b: u128) by (bit_vector)
    requires
        a & !0x1111_1111_1111_1111_1111_1111_1111_1111u128 == 0,
        b & !0x1111_1111_1111_1111_1111_1111_1111_1111u128 == 0,
        a < 0x1000_0000_0000_0000u128,
        b < 0x1_0000_0000_0000_0000u128,
    ensures
        a < 0x0200_0000_0000_0000u128,
        b < 0x2000_0000_0000_0000u128,
{
}

proof fn lemma_holes(a: u128, b: u128)
    requires
        a & !0x1111_1111_1111_1111_1111_1111_1111_1111u128 == 0,
        b & !0x1111_1111_1111_1111_1111_1111_1111_1111u128 == 0,
        a < 0x1000_0000_0000_0000u128,
        b < 0x1_0000_0000_0000_0000u128,
    ensures
        a * b < 0x0100_0000_0000_0000_0000_0000_0000_0000,
        ((a * b) as u128) & 0x1111_1111_1111_1111_1111_1111_1111_1111 == cl(a, b, 64),
{
    bv_aligned_top(a, b);
    assert(a * b < 0x0100_0000_0000_0000_0000_0000_0000_0000) by (nonlinear_arith)
        requires
            0 <= a < 0x0200_0000_0000_0000,
            0 <= b < 0x2000_0000_0000_0000,
    ;
    lemma_pw();
    lemma_holes_prefix(a, b, 15);
    lemma_cl_stable(a, b, 60, 64);
}

// ---------------------------------------------------------------- 64 bits from sixteen products

// The classes of one operand: bits `r mod 4` of the low 60, moved down by `r`; and of all 64 for the other operand.
proof fn bv_classes(a: u64) by (bit_vector)
    ensures
        (a as u128) & 0x0fff_ffff_ffff_ffff == (((a as u128) & 0x0111_1111_1111_1111) << 0) ^ (((((a as u128)
            & 0x0fff_ffff_ffff_ffff) >> 1) & 0x1111_1111_1111_1111) << 1) ^ (((((a as u128) & 0x0fff_ffff_ffff_ffff)
            >> 2) & 0x1111_1111_1111_1111) << 2) ^ (((((a as u128) & 0x0fff_ffff_ffff_ffff) >> 3)
            & 0x1111_1111_1111_1111) << 3),
        (a as u128) == (((a as u128) & 0x1111_1111_1111_1111) << 0) ^ (((((a as u128) >> 1) & 0x1111_1111_1111_1111))
            << 1) ^ (((((a as u128) >> 2) & 0x1111_1111_1111_1111)) << 2) ^ (((((a as u128) >> 3)
            & 0x1111_1111_1111_1111)) << 3),
{
}

/// Class `r` of `a`'s low 60 bits, moved down to the multiples of four.
spec fn ca(a: u64, r: u128) -> u128 {
    (((a as u128) & 0x0fff_ffff_ffff_ffff) >> r) & 0x1111_1111_1111_1111
}

/// Class `s` of `b`, moved down to the multiples of four.
spec fn cb(b: u64, s: u128) -> u128 {
    ((b as u128) >> s) & 0x1111_1111_1111_1111
}

proof fn bv_class_bounds(a: u64, r: u128) by (bit_vector)
    requires
        r < 4,
    ensures
        ((((a as u128) & 0x0fff_ffff_ffff_ffff) >> r) & 0x1111_1111_1111_1111)
            & !0x1111_1111_1111_1111_1111_1111_1111_1111u128 == 0,
        (((a as u128) >> r) & 0x1111_1111_1111_1111) & !0x1111_1111_1111_1111_1111_1111_1111_1111u128 == 0,
        (((a as u128) & 0x0fff_ffff_ffff_ffff) >> r) & 0x1111_1111_1111_1111 < 0x1000_0000_0000_0000,
        ((a as u128) >> r) & 0x1111_1111_1111_1111 < 0x1_0000_0000_0000_0000,
        ((((a as u128) & 0x0fff_ffff_ffff_ffff) >> r) & 0x1111_1111_1111_1111) >> sub(64, r) == 0,
{
}

// The word the code multiplies is the class moved back up.
proof fn bv_class_word(a: u64, r: u64) by (bit_vector)
    requires
        r < 4,
    ensures
        (((a & 0x0fff_ffff_ffff_ffff) & (0x1111_1111_1111_1111u64 << r)) as u128) == ((((a as u128)
            & 0x0fff_ffff_ffff_ffff) >> (r as u128)) & 0x1111_1111_1111_1111) << (r as u128),
        ((a & (0x1111_1111_1111_1111u64 << r)) as u128) == (((a as u128) >> (r as u128)) & 0x1111_1111_1111_1111) << (
        r as u128),
{
}

// A class word is the class times 2^r, and its product by `b`'s the product of the classes shifted.
proof fn lemma_shl_small(x: u128, r: u128)
    requires
        x < 0x1_0000_0000_0000_0000u128,
        r < 4,
    ensures
        x << r == x * (if r == 0 { 1int } else if r == 1 { 2 } else if r == 2 { 4 } else { 8 }),
{
    assert(x << 0u128 == x) by (bit_vector);
    assert(x < 0x1_0000_0000_0000_0000u128 ==> x << 1u128 == mul(x, 2) && x << 2u128 == mul(x, 4) && x << 3u128 == mul(x, 8))
        by (bit_vector);
}

proof fn lemma_prod_shift(p: u128, t: u128, k: u128)
    requires
        p < 0x0100_0000_0000_0000_0000_0000_0000_0000u128,
        t <= 6,
        k == t % 4,
    ensures
        (p << t) & (0x1111_1111_1111_1111_1111_1111_1111_1111u128 << k) == (p
            & 0x1111_1111_1111_1111_1111_1111_1111_1111u128) << t,
        p << t == p * (if t == 0 { 1int } else if t == 1 { 2 } else if t == 2 { 4 } else if t == 3 { 8 } else if t == 4 {
            16
        } else if t == 5 { 32 } else { 64 }),
{
    let m = 0x1111_1111_1111_1111_1111_1111_1111_1111u128;
    assert(p < 0x0100_0000_0000_0000_0000_0000_0000_0000u128 ==> (p << 0u128) & (0x1111_1111_1111_1111_1111_1111_1111_1111u128 << 0u128) == (p
        & 0x1111_1111_1111_1111_1111_1111_1111_1111u128) << 0u128 && p << 0u128 == p) by (bit_vector);
    assert(p < 0x0100_0000_0000_0000_0000_0000_0000_0000u128 ==> (p << 1u128) & (0x1111_1111_1111_1111_1111_1111_1111_1111u128 << 1u128) == (p
        & 0x1111_1111_1111_1111_1111_1111_1111_1111u128) << 1u128 && p << 1u128 == mul(p, 2)) by (bit_vector);
    assert(p < 0x0100_0000_0000_0000_0000_0000_0000_0000u128 ==> (p << 2u128) & (0x1111_1111_1111_1111_1111_1111_1111_1111u128 << 2u128) == (p
        & 0x1111_1111_1111_1111_1111_1111_1111_1111u128) << 2u128 && p << 2u128 == mul(p, 4)) by (bit_vector);
    assert(p < 0x0100_0000_0000_0000_0000_0000_0000_0000u128 ==> (p << 3u128) & (0x1111_1111_1111_1111_1111_1111_1111_1111u128 << 3u128) == (p
        & 0x1111_1111_1111_1111_1111_1111_1111_1111u128) << 3u128 && p << 3u128 == mul(p, 8)) by (bit_vector);
    assert(p < 0x0100_0000_0000_0000_0000_0000_0000_0000u128 ==> (p << 4u128) & (0x1111_1111_1111_1111_1111_1111_1111_1111u128 << 0u128) == (p
        & 0x1111_1111_1111_1111_1111_1111_1111_1111u128) << 4u128 && p << 4u128 == mul(p, 16)) by (bit_vector);
    assert(p < 0x0100_0000_0000_0000_0000_0000_0000_0000u128 ==> (p << 5u128) & (0x1111_1111_1111_1111_1111_1111_1111_1111u128 << 1u128) == (p
        & 0x1111_1111_1111_1111_1111_1111_1111_1111u128) << 5u128 && p << 5u128 == mul(p, 32)) by (bit_vector);
    assert(p < 0x0100_0000_0000_0000_0000_0000_0000_0000u128 ==> (p << 6u128) & (0x1111_1111_1111_1111_1111_1111_1111_1111u128 << 2u128) == (p
        & 0x1111_1111_1111_1111_1111_1111_1111_1111u128) << 6u128 && p << 6u128 == mul(p, 64)) by (bit_vector);
}

proof fn lemma_shl_sum(c: u128, r: u128, s: u128)
    requires
        r < 4,
        s < 4,
    ensures
        ({
            let c1 = if r == 0 { c } else if r == 1 { c << 1 } else if r == 2 { (c << 1) << 1 } else { ((c << 1) << 1) << 1 };
            let c2 = if s == 0 { c1 } else if s == 1 { c1 << 1 } else if s == 2 { (c1 << 1) << 1 } else {
                ((c1 << 1) << 1) << 1
            };
            c2 == c << add(r, s)
        }),
{
    assert(c << 0u128 == c && c << 1u128 == c << 1u128 && c << 2u128 == (c << 1) << 1 && c << 3u128 == ((c << 1) << 1)
        << 1) by (bit_vector);
    assert(c << 4u128 == (((c << 1) << 1) << 1) << 1 && c << 5u128 == ((((c << 1) << 1) << 1) << 1) << 1 && c << 6u128
        == (((((c << 1) << 1) << 1) << 1) << 1) << 1) by (bit_vector);
}

// cl(x << r, y << s) == cl(x, y) << (r + s) for classes x below 2^60 and r, s < 4.
proof fn lemma_cl_shift(x: u128, y: u128, r: u128, s: u128)
    requires
        x < 0x1000_0000_0000_0000u128,
        r < 4,
        s < 4,
    ensures
        cl(x << r, y << s, 64) == cl(x, y, 64) << add(r, s),
{
    lemma_pw();
    lemma_shl_small(x, r);
    assert(x << 0u128 == x) by (bit_vector);
    assert(x < 0x1000_0000_0000_0000u128 ==> x << 1u128 == mul(x, 2) && x << 2u128 == (x << 1) << 1 && x << 3u128 == ((x
        << 1) << 1) << 1 && (x << 1) < 0x8000_0000_0000_0000_0000_0000_0000_0000u128 && ((x << 1) << 1)
        < 0x8000_0000_0000_0000_0000_0000_0000_0000u128) by (bit_vector);
    lemma_cl_stable(x, y, 60, 64);
    lemma_cl_stable(x, y, 60, 63);
    lemma_cl_stable(x, y, 60, 62);
    lemma_cl_stable(x, y, 60, 61);
    // the left operand
    let c = cl(x, y, 64);
    let c1 = if r == 0 { c } else if r == 1 { c << 1 } else if r == 2 { (c << 1) << 1 } else { ((c << 1) << 1) << 1 };
    if r == 1 {
        lemma_cl_shl_a(x, y, 63);
    } else if r == 2 {
        lemma_cl_shl_a(x, y, 62);
        lemma_cl_shl_a(x << 1, y, 63);
    } else if r == 3 {
        lemma_cl_shl_a(x, y, 61);
        lemma_cl_shl_a(x << 1, y, 62);
        lemma_cl_shl_a((x << 1) << 1, y, 63);
    }
    assert(cl(x << r, y, 64) == c1);
    // the right operand
    let xr = x << r;
    assert(y << 0u128 == y && y << 2u128 == (y << 1) << 1 && y << 3u128 == ((y << 1) << 1) << 1) by (bit_vector);
    if s >= 1 {
        lemma_cl_shl_b(xr, y, 64);
    }
    if s >= 2 {
        lemma_cl_shl_b(xr, y << 1, 64);
    }
    if s >= 3 {
        lemma_cl_shl_b(xr, (y << 1) << 1, 64);
    }
    lemma_shl_sum(c, r, s);
}

// One of the sixteen products: the integer product of two class words, masked to its class, is the carry-less product
// of the two classes in their places.
proof fn lemma_one(a: u64, b: u64, r: u128, s: u128, k: u128, xr: u64, ys: u64)
    requires
        r < 4,
        s < 4,
        k < 4,
        (r + s) % 4 == k,
        xr as u128 == ca(a, r) << r,
        ys as u128 == cb(b, s) << s,
    ensures
        (xr as u128) * (ys as u128) <= u128::MAX,
        (((xr as u128) * (ys as u128)) as u128) & (0x1111_1111_1111_1111_1111_1111_1111_1111u128 << k) == cl(
            ca(a, r) << r,
            cb(b, s) << s,
            64,
        ),
{
    let x = ca(a, r);
    let y = cb(b, s);
    bv_class_bounds(a, r);
    bv_class_bounds(b, s);
    lemma_holes(x, y);
    let p = (x * y) as u128;
    let t: u128 = (r + s) as u128;
    lemma_shl_small(x, r);
    lemma_shl_small(y, s);
    lemma_prod_shift(p, t, k);
    let w: int = if r == 0 { 1int } else if r == 1 { 2 } else if r == 2 { 4 } else { 8 };
    let v: int = if s == 0 { 1int } else if s == 1 { 2 } else if s == 2 { 4 } else { 8 };
    let z: int = if t == 0 { 1int } else if t == 1 { 2 } else if t == 2 { 4 } else if t == 3 { 8 } else if t == 4 {
        16
    } else if t == 5 { 32 } else { 64 };
    assert(w * v == z);
    assert((x * w) * (y * v) == p * z) by (nonlinear_arith)
        requires
            p == x * y,
            w * v == z,
    ;
    assert((xr as u128) * (ys as u128) == p << t);
    lemma_cl_shift(x, y, r, s);
    assert(add(r, s) == t);
}

/// The carry-less product of class `r` of `a`'s low 60 bits by class `s` of `b`.
spec fn part(a: u64, b: u64, r: u128, s: u128) -> u128 {
    cl(ca(a, r) << r, cb(b, s) << s, 64)
}

proof fn bv_mask_xor4(p: u128, q: u128, s: u128, t: u128, m: u128) by (bit_vector)
    ensures
        (p ^ q ^ s ^ t) & m == (p & m) ^ (q & m) ^ (s & m) ^ (t & m),
{
}

proof fn bv_swap(a: u128, b: u128, c: u128, d: u128) by (bit_vector)
    ensures
        (a ^ b) ^ (c ^ d) == (a ^ c) ^ (b ^ d),
{
}

// Two rows of four added column by column.
proof fn lemma_columns(a: u128, b: u128, c: u128, d: u128, e: u128, f: u128, g: u128, h: u128)
    ensures
        (a ^ b ^ c ^ d) ^ (e ^ f ^ g ^ h) == (a ^ e) ^ (b ^ f) ^ (c ^ g) ^ (d ^ h),
{
    bv_swap(a ^ b ^ c, d, e ^ f ^ g, h);
    bv_swap(a ^ b, c, e ^ f, g);
    bv_swap(a, b, e, f);
}

proof fn bv_rotate(a: u128, b: u128, c: u128, d: u128) by (bit_vector)
    ensures
        a ^ b ^ c ^ d == b ^ c ^ d ^ a,
        a ^ b ^ c ^ d == c ^ d ^ a ^ b,
        a ^ b ^ c ^ d == d ^ a ^ b ^ c,
{
}

// Four rows by class, regrouped into four columns: the xor of sixteen in another order.
proof fn lemma_regroup(p: spec_fn(u128, u128) -> u128)
    ensures
        (p(0, 0) ^ p(1, 3) ^ p(2, 2) ^ p(3, 1)) ^ (p(0, 1) ^ p(1, 0) ^ p(2, 3) ^ p(3, 2)) ^ (p(0, 2) ^ p(1, 1) ^ p(2, 0)
            ^ p(3, 3)) ^ (p(0, 3) ^ p(1, 2) ^ p(2, 1) ^ p(3, 0)) == (p(0, 0) ^ p(0, 1) ^ p(0, 2) ^ p(0, 3)) ^ (p(1, 0)
            ^ p(1, 1) ^ p(1, 2) ^ p(1, 3)) ^ (p(2, 0) ^ p(2, 1) ^ p(2, 2) ^ p(2, 3)) ^ (p(3, 0) ^ p(3, 1) ^ p(3, 2)
            ^ p(3, 3)),
{
    let (a, b, c, d) = (p(0, 0), p(0, 1), p(0, 2), p(0, 3));
    let (e, f, g, h) = (p(1, 1), p(1, 2), p(1, 3), p(1, 0));
    let (i, j, k, l) = (p(2, 2), p(2, 3), p(2, 0), p(2, 1));
    let (m, n, o, q) = (p(3, 3), p(3, 0), p(3, 1), p(3, 2));
    // rows, each rotated so that its entry s stands in column (row + s) % 4
    bv_rotate(p(1, 0), p(1, 1), p(1, 2), p(1, 3));
    bv_rotate(p(2, 0), p(2, 1), p(2, 2), p(2, 3));
    bv_rotate(p(3, 0), p(3, 1), p(3, 2), p(3, 3));
    let r0 = a ^ b ^ c ^ d;
    let r1 = h ^ e ^ f ^ g;
    let r2 = k ^ l ^ i ^ j;
    let r3 = n ^ o ^ q ^ m;
    // columns
    lemma_columns(a, b, c, d, g, h, e, f);
    lemma_columns(a ^ g, b ^ h, c ^ e, d ^ f, i, j, k, l);
    lemma_columns(a ^ g ^ i, b ^ h ^ j, c ^ e ^ k, d ^ f ^ l, o, q, m, n);
}

proof fn lemma_split4_b(x: u128, b: u64)
    ensures
        cl(x, b as u128, 64) == cl(x, cb(b, 0) << 0, 64) ^ cl(x, cb(b, 1) << 1, 64) ^ cl(x, cb(b, 2) << 2, 64) ^ cl(
            x,
            cb(b, 3) << 3,
            64,
        ),
{
    let y0 = cb(b, 0) << 0;
    let y1 = cb(b, 1) << 1;
    let y2 = cb(b, 2) << 2;
    let y3 = cb(b, 3) << 3;
    bv_classes(b);
    assert((b as u128) >> 0u128 == b as u128) by (bit_vector);
    assert(b as u128 == y0 ^ y1 ^ y2 ^ y3);
    lemma_cl_xor_b(x, y0 ^ y1 ^ y2, y3, 64);
    lemma_cl_xor_b(x, y0 ^ y1, y2, 64);
    lemma_cl_xor_b(x, y0, y1, 64);
}

proof fn lemma_split4_a(a: u64, y: u128)
    ensures
        cl((a as u128) & 0x0fff_ffff_ffff_ffff, y, 64) == cl(ca(a, 0) << 0, y, 64) ^ cl(ca(a, 1) << 1, y, 64) ^ cl(
            ca(a, 2) << 2,
            y,
            64,
        ) ^ cl(ca(a, 3) << 3, y, 64),
{
    let x0 = ca(a, 0) << 0;
    let x1 = ca(a, 1) << 1;
    let x2 = ca(a, 2) << 2;
    let x3 = ca(a, 3) << 3;
    bv_classes(a);
    assert((((a as u128) & 0x0fff_ffff_ffff_ffff) >> 0u128) & 0x1111_1111_1111_1111 == (a as u128)
        & 0x0111_1111_1111_1111) by (bit_vector);
    assert((a as u128) & 0x0fff_ffff_ffff_ffff == x0 ^ x1 ^ x2 ^ x3);
    lemma_cl_xor_a(x0 ^ x1 ^ x2, x3, y, 64);
    lemma_cl_xor_a(x0 ^ x1, x2, y, 64);
    lemma_cl_xor_a(x0, x1, y, 64);
}

// The sixteen class products are the product of the low 60 bits of `a` by `b`.
proof fn lemma_sixteen(a: u64, b: u64)
    ensures
        cl((a as u128) & 0x0fff_ffff_ffff_ffff, b as u128, 64) == (part(a, b, 0, 0) ^ part(a, b, 1, 3) ^ part(a, b, 2, 2)
            ^ part(a, b, 3, 1)) ^ (part(a, b, 0, 1) ^ part(a, b, 1, 0) ^ part(a, b, 2, 3) ^ part(a, b, 3, 2)) ^ (part(
            a,
            b,
            0,
            2,
        ) ^ part(a, b, 1, 1) ^ part(a, b, 2, 0) ^ part(a, b, 3, 3)) ^ (part(a, b, 0, 3) ^ part(a, b, 1, 2) ^ part(
            a,
            b,
            2,
            1,
        ) ^ part(a, b, 3, 0)),
{
    lemma_split4_a(a, b as u128);
    lemma_split4_b(ca(a, 0) << 0, b);
    lemma_split4_b(ca(a, 1) << 1, b);
    lemma_split4_b(ca(a, 2) << 2, b);
    lemma_split4_b(ca(a, 3) << 3, b);
    lemma_regroup(|r: u128, t: u128| part(a, b, r, t));
}

// The four bits of `a` the holes leave out, one masked shift each.
proof fn bv_top_split(a: u64) by (bit_vector)
    ensures
        a as u128 == ((a as u128) & 0x0fff_ffff_ffff_ffff) ^ ((((a as u128) >> 60) & 1) << 60) ^ ((((a as u128) >> 61)
            & 1) << 61) ^ ((((a as u128) >> 62) & 1) << 62) ^ ((((a as u128) >> 63) & 1) << 63),
{
}

// cl(2^k, b) = b << k, for the four bits the holes leave out.
proof fn lemma_cl_high_bit(b: u128)
    requires
        b < 0x1_0000_0000_0000_0000u128,
    ensures
        cl(0, b, 64) == 0,
        cl(1u128 << 60, b, 64) == b << 60,
        cl(1u128 << 61, b, 64) == b << 61,
        cl(1u128 << 62, b, 64) == b << 62,
        cl(1u128 << 63, b, 64) == b << 63,
{
    lemma_pw();
    lemma_cl_zero(b, 64);
    bv_one();
    assert(pw(1) == 2) by (compute_only);
    lemma_cl_stable(1, b, 1, 4);
    bv_nibbles_up(b);
    assert(cl(1, b, 1) == b) by {
        reveal_with_fuel(cl, 2);
        bv_one_step(b);
    }
    // 2^60 is fifteen nibbles up: one nibble at a time
    lemma_cl_up4(1, b, 4);
    lemma_cl_up4(1u128 << 4, b, 8);
    lemma_cl_up4(1u128 << 8, b, 12);
    lemma_cl_up4(1u128 << 12, b, 16);
    lemma_cl_up4(1u128 << 16, b, 20);
    lemma_cl_up4(1u128 << 20, b, 24);
    lemma_cl_up4(1u128 << 24, b, 28);
    lemma_cl_up4(1u128 << 28, b, 32);
    lemma_cl_up4(1u128 << 32, b, 36);
    lemma_cl_up4(1u128 << 36, b, 40);
    lemma_cl_up4(1u128 << 40, b, 44);
    lemma_cl_up4(1u128 << 44, b, 48);
    lemma_cl_up4(1u128 << 48, b, 52);
    lemma_cl_up4(1u128 << 52, b, 56);
    lemma_cl_up4(1u128 << 56, b, 60);
    bv_nibbles_up(b);
    // 2^60 at 64 bits, then one bit at a time
    assert(1u128 << 60 == 0x1000_0000_0000_0000u128 && 1u128 << 61 == 0x2000_0000_0000_0000u128 && 1u128 << 62
        == 0x4000_0000_0000_0000u128) by (bit_vector);
    assert(cl(1u128 << 60, b, 64) == b << 60);
    assert(cl(1u128 << 60, b, 63) == b << 60) by {
        lemma_cl_stable(1u128 << 60, b, 61, 63);
        lemma_cl_stable(1u128 << 60, b, 61, 64);
    }
    assert(cl(1u128 << 61, b, 64) == b << 61) by {
        lemma_cl_shl_a(1u128 << 60, b, 63);
    }
    assert(cl(1u128 << 61, b, 63) == b << 61) by {
        lemma_cl_stable(1u128 << 61, b, 62, 63);
        lemma_cl_stable(1u128 << 61, b, 62, 64);
    }
    assert(cl(1u128 << 62, b, 64) == b << 62) by {
        lemma_cl_shl_a(1u128 << 61, b, 63);
    }
    assert(cl(1u128 << 62, b, 63) == b << 62) by {
        lemma_cl_stable(1u128 << 62, b, 63, 64);
    }
    assert(cl(1u128 << 63, b, 64) == b << 63) by {
        lemma_cl_shl_a(1u128 << 62, b, 63);
    }
}

proof fn bv_one() by (bit_vector)
    ensures
        1u128 >> 1 == 0,
        1u128 & 1 == 1,
        1u128 << 4 < 0x20,
{
}

proof fn bv_one_step(b: u128) by (bit_vector)
    ensures
        b ^ (0u128 << 1) == b,
{
}

// The powers 2^4, 2^8, .. 2^60 and their aligned form.
proof fn bv_nibbles_up(b: u128) by (bit_vector)
    ensures
        1u128 & !0x1111_1111_1111_1111u128 == 0,
        (1u128 << 4) & !0x1111_1111_1111_1111u128 == 0,
        (1u128 << 8) & !0x1111_1111_1111_1111u128 == 0,
        (1u128 << 12) & !0x1111_1111_1111_1111u128 == 0,
        (1u128 << 16) & !0x1111_1111_1111_1111u128 == 0,
        (1u128 << 20) & !0x1111_1111_1111_1111u128 == 0,
        (1u128 << 24) & !0x1111_1111_1111_1111u128 == 0,
        (1u128 << 28) & !0x1111_1111_1111_1111u128 == 0,
        (1u128 << 32) & !0x1111_1111_1111_1111u128 == 0,
        (1u128 << 36) & !0x1111_1111_1111_1111u128 == 0,
        (1u128 << 40) & !0x1111_1111_1111_1111u128 == 0,
        (1u128 << 44) & !0x1111_1111_1111_1111u128 == 0,
        (1u128 << 48) & !0x1111_1111_1111_1111u128 == 0,
        (1u128 << 52) & !0x1111_1111_1111_1111u128 == 0,
        (1u128 << 56) & !0x1111_1111_1111_1111u128 == 0,
        1u128 <= 0x0100_0000_0000_0000u128,
        (1u128 << 4) <= 0x0100_0000_0000_0000u128,
        (1u128 << 8) <= 0x0100_0000_0000_0000u128,
        (1u128 << 12) <= 0x0100_0000_0000_0000u128,
        (1u128 << 16) <= 0x0100_0000_0000_0000u128,
        (1u128 << 20) <= 0x0100_0000_0000_0000u128,
        (1u128 << 24) <= 0x0100_0000_0000_0000u128,
        (1u128 << 28) <= 0x0100_0000_0000_0000u128,
        (1u128 << 32) <= 0x0100_0000_0000_0000u128,
        (1u128 << 36) <= 0x0100_0000_0000_0000u128,
        (1u128 << 40) <= 0x0100_0000_0000_0000u128,
        (1u128 << 44) <= 0x0100_0000_0000_0000u128,
        (1u128 << 48) <= 0x0100_0000_0000_0000u128,
        (1u128 << 52) <= 0x0100_0000_0000_0000u128,
        (1u128 << 56) <= 0x0100_0000_0000_0000u128,
        1u128 << 4 == 0x10,
        (1u128 << 4) << 4 == 1u128 << 8,
        (1u128 << 8) << 4 == 1u128 << 12,
        (1u128 << 12) << 4 == 1u128 << 16,
        (1u128 << 16) << 4 == 1u128 << 20,
        (1u128 << 20) << 4 == 1u128 << 24,
        (1u128 << 24) << 4 == 1u128 << 28,
        (1u128 << 28) << 4 == 1u128 << 32,
        (1u128 << 32) << 4 == 1u128 << 36,
        (1u128 << 36) << 4 == 1u128 << 40,
        (1u128 << 40) << 4 == 1u128 << 44,
        (1u128 << 44) << 4 == 1u128 << 48,
        (1u128 << 48) << 4 == 1u128 << 52,
        (1u128 << 52) << 4 == 1u128 << 56,
        (1u128 << 56) << 4 == 1u128 << 60,
        (1u128 << 60) << 1 == 1u128 << 61,
        (1u128 << 61) << 1 == 1u128 << 62,
        (1u128 << 62) << 1 == 1u128 << 63,
        (b << 4) << 4 == b << 8,
        (b << 8) << 4 == b << 12,
        (b << 12) << 4 == b << 16,
        (b << 16) << 4 == b << 20,
        (b << 20) << 4 == b << 24,
        (b << 24) << 4 == b << 28,
        (b << 28) << 4 == b << 32,
        (b << 32) << 4 == b << 36,
        (b << 36) << 4 == b << 40,
        (b << 40) << 4 == b << 44,
        (b << 44) << 4 == b << 48,
        (b << 48) << 4 == b << 52,
        (b << 52) << 4 == b << 56,
        (b << 56) << 4 == b << 60,
        (b << 60) << 1 == b << 61,
        (b << 61) << 1 == b << 62,
        (b << 62) << 1 == b << 63,
{
}

proof fn bv_up4(x: u128, u: u128) by (bit_vector)
    requires
        x <= 0x0100_0000_0000_0000u128,
        x & !0x1111_1111_1111_1111u128 == 0,
    ensures
        (x << 4) & !0x1111_1111_1111_1111_1111_1111_1111_1111u128 == 0,
        (x << 4) & 1 == 0,
        (x << 4) >> 4 == x,
        0u128 ^ (u << 4) == u << 4,
{
}

// Moving an aligned left operand up a nibble moves the product up a nibble.
proof fn lemma_cl_up4(x: u128, b: u128, n: nat)
    requires
        x <= 0x0100_0000_0000_0000u128,
        x & !0x1111_1111_1111_1111u128 == 0,
    ensures
        cl(x << 4, b, n + 4) == cl(x, b, n) << 4,
{
    bv_up4(x, cl(x, b, n));
    lemma_cl_nibble(x << 4, b, n);
}

proof fn bv_top_bits(a: u64) by (bit_vector)
    ensures
        a as u128 == ((a as u128) & 0x0fff_ffff_ffff_ffff) ^ (if (a >> 60) & 1 == 1 {
            1u128 << 60
        } else {
            0u128
        }) ^ (if (a >> 61) & 1 == 1 {
            1u128 << 61
        } else {
            0u128
        }) ^ (if (a >> 62) & 1 == 1 {
            1u128 << 62
        } else {
            0u128
        }) ^ (if (a >> 63) & 1 == 1 {
            1u128 << 63
        } else {
            0u128
        }),
{
}

// The masked shift that stands for one of the top bits.
spec fn top(a: u64, b: u64, k: u64) -> u128 {
    ((b as u128) * (((a >> k) & 1) as u128)) as u128
}

proof fn lemma_top_one(a: u64, b: u64, k: u64)
    requires
        k < 64,
    ensures
        (b as u128) * (((a >> k) & 1) as u128) <= u128::MAX,
        top(a, b, k) == if (a >> k) & 1 == 1 { b as u128 } else { 0u128 },
{
    let e = (a >> k) & 1;
    assert(e == 0 || e == 1) by (bit_vector)
        requires
            e == (a >> k) & 1,
    ;
    assert((b as u128) * (e as u128) == if e == 1 { b as u128 } else { 0u128 }) by (nonlinear_arith)
        requires
            e == 0 || e == 1,
    ;
}

proof fn bv_shl_zero() by (bit_vector)
    ensures
        0u128 << 60 == 0,
        0u128 << 61 == 0,
        0u128 << 62 == 0,
        0u128 << 63 == 0,
{
}

proof fn lemma_top(a: u64, b: u64, lo: u128)
    requires
        lo == cl((a as u128) & 0x0fff_ffff_ffff_ffff, b as u128, 64),
    ensures
        lo ^ (top(a, b, 60) << 60) ^ (top(a, b, 61) << 61) ^ (top(a, b, 62) << 62) ^ (top(a, b, 63) << 63) == cl(
            a as u128,
            b as u128,
            64,
        ),
{
    let l = (a as u128) & 0x0fff_ffff_ffff_ffff;
    let e0: u128 = if (a >> 60) & 1 == 1 { 1u128 << 60 } else { 0u128 };
    let e1: u128 = if (a >> 61) & 1 == 1 { 1u128 << 61 } else { 0u128 };
    let e2: u128 = if (a >> 62) & 1 == 1 { 1u128 << 62 } else { 0u128 };
    let e3: u128 = if (a >> 63) & 1 == 1 { 1u128 << 63 } else { 0u128 };
    let bb = b as u128;
    lemma_top_one(a, b, 60);
    lemma_top_one(a, b, 61);
    lemma_top_one(a, b, 62);
    lemma_top_one(a, b, 63);
    lemma_cl_high_bit(bb);
    bv_shl_zero();
    bv_top_bits(a);
    lemma_cl_xor_a(l ^ e0 ^ e1 ^ e2, e3, bb, 64);
    lemma_cl_xor_a(l ^ e0 ^ e1, e2, bb, 64);
    lemma_cl_xor_a(l ^ e0, e1, bb, 64);
    lemma_cl_xor_a(l, e0, bb, 64);
}

/// The carry-less product of two 64-bit words.
#[verifier::spinoff_prover]
#[ct::secret(a, b)]
fn clmul64(a: u64, b: u64) -> (r: u128)
    ensures
        r == cl(a as u128, b as u128, 64),
{
    let al = a & 0x0fff_ffff_ffff_ffff;
    let x0 = al & 0x1111_1111_1111_1111;
    let x1 = al & 0x2222_2222_2222_2222;
    let x2 = al & 0x4444_4444_4444_4444;
    let x3 = al & 0x8888_8888_8888_8888;
    let y0 = b & 0x1111_1111_1111_1111;
    let y1 = b & 0x2222_2222_2222_2222;
    let y2 = b & 0x4444_4444_4444_4444;
    let y3 = b & 0x8888_8888_8888_8888;
    proof {
        assert(0x1111_1111_1111_1111u64 << 0u64 == 0x1111_1111_1111_1111u64) by (bit_vector);
        assert(0x1111_1111_1111_1111u64 << 1u64 == 0x2222_2222_2222_2222u64) by (bit_vector);
        assert(0x1111_1111_1111_1111u64 << 2u64 == 0x4444_4444_4444_4444u64) by (bit_vector);
        assert(0x1111_1111_1111_1111u64 << 3u64 == 0x8888_8888_8888_8888u64) by (bit_vector);
        bv_class_word(a, 0);
        bv_class_word(a, 1);
        bv_class_word(a, 2);
        bv_class_word(a, 3);
        bv_class_word(b, 0);
        bv_class_word(b, 1);
        bv_class_word(b, 2);
        bv_class_word(b, 3);
        lemma_one(a, b, 0, 0, 0, x0, y0);
        lemma_one(a, b, 1, 3, 0, x1, y3);
        lemma_one(a, b, 2, 2, 0, x2, y2);
        lemma_one(a, b, 3, 1, 0, x3, y1);
        lemma_one(a, b, 0, 1, 1, x0, y1);
        lemma_one(a, b, 1, 0, 1, x1, y0);
        lemma_one(a, b, 2, 3, 1, x2, y3);
        lemma_one(a, b, 3, 2, 1, x3, y2);
        lemma_one(a, b, 0, 2, 2, x0, y2);
        lemma_one(a, b, 1, 1, 2, x1, y1);
        lemma_one(a, b, 2, 0, 2, x2, y0);
        lemma_one(a, b, 3, 3, 2, x3, y3);
        lemma_one(a, b, 0, 3, 3, x0, y3);
        lemma_one(a, b, 1, 2, 3, x1, y2);
        lemma_one(a, b, 2, 1, 3, x2, y1);
        lemma_one(a, b, 3, 0, 3, x3, y0);
        lemma_top_one(a, b, 60);
        lemma_top_one(a, b, 61);
        lemma_top_one(a, b, 62);
        lemma_top_one(a, b, 63);
    }
    let z0 = (x0 as u128) * (y0 as u128) ^ (x1 as u128) * (y3 as u128) ^ (x2 as u128) * (y2 as u128) ^ (x3 as u128) * (
    y1 as u128);
    let z1 = (x0 as u128) * (y1 as u128) ^ (x1 as u128) * (y0 as u128) ^ (x2 as u128) * (y3 as u128) ^ (x3 as u128) * (
    y2 as u128);
    let z2 = (x0 as u128) * (y2 as u128) ^ (x1 as u128) * (y1 as u128) ^ (x2 as u128) * (y0 as u128) ^ (x3 as u128) * (
    y3 as u128);
    let z3 = (x0 as u128) * (y3 as u128) ^ (x1 as u128) * (y2 as u128) ^ (x2 as u128) * (y1 as u128) ^ (x3 as u128) * (
    y0 as u128);
    let w0 = z0 & 0x1111_1111_1111_1111_1111_1111_1111_1111;
    let w1 = z1 & 0x2222_2222_2222_2222_2222_2222_2222_2222;
    let w2 = z2 & 0x4444_4444_4444_4444_4444_4444_4444_4444;
    let w3 = z3 & 0x8888_8888_8888_8888_8888_8888_8888_8888;
    let lo = w0 ^ w1 ^ w2 ^ w3;
    proof {
        let m = 0x1111_1111_1111_1111_1111_1111_1111_1111u128;
        assert(m << 0u128 == 0x1111_1111_1111_1111_1111_1111_1111_1111u128
            && m << 1u128 == 0x2222_2222_2222_2222_2222_2222_2222_2222u128
            && m << 2u128 == 0x4444_4444_4444_4444_4444_4444_4444_4444u128
            && m << 3u128 == 0x8888_8888_8888_8888_8888_8888_8888_8888u128) by (bit_vector)
            requires
                m == 0x1111_1111_1111_1111_1111_1111_1111_1111u128,
        ;
        bv_mask_xor4(
            ((x0 as u128) * (y0 as u128)) as u128,
            ((x1 as u128) * (y3 as u128)) as u128,
            ((x2 as u128) * (y2 as u128)) as u128,
            ((x3 as u128) * (y1 as u128)) as u128,
            m << 0,
        );
        bv_mask_xor4(
            ((x0 as u128) * (y1 as u128)) as u128,
            ((x1 as u128) * (y0 as u128)) as u128,
            ((x2 as u128) * (y3 as u128)) as u128,
            ((x3 as u128) * (y2 as u128)) as u128,
            m << 1,
        );
        bv_mask_xor4(
            ((x0 as u128) * (y2 as u128)) as u128,
            ((x1 as u128) * (y1 as u128)) as u128,
            ((x2 as u128) * (y0 as u128)) as u128,
            ((x3 as u128) * (y3 as u128)) as u128,
            m << 2,
        );
        bv_mask_xor4(
            ((x0 as u128) * (y3 as u128)) as u128,
            ((x1 as u128) * (y2 as u128)) as u128,
            ((x2 as u128) * (y1 as u128)) as u128,
            ((x3 as u128) * (y0 as u128)) as u128,
            m << 3,
        );
        lemma_sixteen(a, b);
        assert(lo == cl((a as u128) & 0x0fff_ffff_ffff_ffff, b as u128, 64));
        lemma_top(a, b, lo);
    }
    let bb = b as u128;
    lo ^ ((bb * (((a >> 60) & 1) as u128)) << 60) ^ ((bb * (((a >> 61) & 1) as u128)) << 61) ^ ((bb * (((a >> 62)
        & 1) as u128)) << 62) ^ ((bb * (((a >> 63) & 1) as u128)) << 63)
}

// ---------------------------------------------------------------- 128 bits and the reduction

/// 256 bits as (high, low).
spec fn wxor(p: (u128, u128), q: (u128, u128)) -> (u128, u128) {
    (p.0 ^ q.0, p.1 ^ q.1)
}

spec fn shl1(p: (u128, u128)) -> (u128, u128) {
    ((p.0 << 1) | (p.1 >> 127), p.1 << 1)
}

spec fn shr1(p: (u128, u128)) -> (u128, u128) {
    (p.0 >> 1, (p.1 >> 1) | (p.0 << 127))
}

/// `p << n` in 256 bits.
spec fn shln(p: (u128, u128), n: nat) -> (u128, u128)
    decreases n,
{
    if n == 0 {
        p
    } else {
        shl1(shln(p, (n - 1) as nat))
    }
}

/// `x >> n`.
spec fn shrn(x: u128, n: nat) -> u128
    decreases n,
{
    if n == 0 {
        x
    } else {
        shrn(x >> 1, (n - 1) as nat)
    }
}

/// `y` in 256 bits, or zero.
spec fn wsel(c: bool, y: u128) -> (u128, u128) {
    if c {
        (0, y)
    } else {
        (0, 0)
    }
}

/// The 256-bit carry-less product of the low `n` bits of `x` by `y`.
spec fn wcl(x: u128, y: u128, n: nat) -> (u128, u128)
    decreases n,
{
    if n == 0 {
        (0, 0)
    } else {
        wxor(wsel(x & 1 == 1, y), shl1(wcl(x >> 1, y, (n - 1) as nat)))
    }
}

/// The 256-bit value (high, low), high part for x^0..x^127 and low part for x^128.., reduced by
/// x^128 = 1 + x + x^2 + x^7 (SP 800-38D §6.3, R).
spec fn red(p: (u128, u128)) -> u128 {
    let d = p.1 ^ (p.1 << 127) ^ (p.1 << 126) ^ (p.1 << 121);
    p.0 ^ d ^ (d >> 1) ^ (d >> 2) ^ (d >> 7)
}

/// SP 800-38D §6.3 Algorithm 1 step 4: V times x.
spec fn mulx(v: u128) -> u128 {
    if v & 1 == 1 {
        (v >> 1) ^ (0xE1u128 << 120u128)
    } else {
        v >> 1
    }
}

proof fn bv_red_xor(h: u128, l: u128, g: u128, m: u128) by (bit_vector)
    ensures
        ({
            let d = (l ^ m) ^ ((l ^ m) << 127) ^ ((l ^ m) << 126) ^ ((l ^ m) << 121);
            let e = l ^ (l << 127) ^ (l << 126) ^ (l << 121);
            let f = m ^ (m << 127) ^ (m << 126) ^ (m << 121);
            (h ^ g) ^ d ^ (d >> 1) ^ (d >> 2) ^ (d >> 7) == (h ^ e ^ (e >> 1) ^ (e >> 2) ^ (e >> 7)) ^ (g ^ f ^ (f >> 1)
                ^ (f >> 2) ^ (f >> 7))
        }),
{
}

proof fn lemma_red_xor(p: (u128, u128), q: (u128, u128))
    ensures
        red(wxor(p, q)) == red(p) ^ red(q),
{
    bv_red_xor(p.0, p.1, q.0, q.1);
}

proof fn bv_red_high(y: u128) by (bit_vector)
    ensures
        ({
            let d = 0u128 ^ (0u128 << 127) ^ (0u128 << 126) ^ (0u128 << 121);
            y ^ d ^ (d >> 1) ^ (d >> 2) ^ (d >> 7) == y
        }),
{
}

proof fn bv_red_shr(h: u128, l: u128) by (bit_vector)
    requires
        l & 1 == 0,
    ensures
        ({
            let l2 = (l >> 1) | (h << 127);
            let d = l2 ^ (l2 << 127) ^ (l2 << 126) ^ (l2 << 121);
            let e = l ^ (l << 127) ^ (l << 126) ^ (l << 121);
            let v = h ^ e ^ (e >> 1) ^ (e >> 2) ^ (e >> 7);
            (h >> 1) ^ d ^ (d >> 1) ^ (d >> 2) ^ (d >> 7) == (if v & 1 == 1 {
                (v >> 1) ^ (0xE1u128 << 120)
            } else {
                v >> 1
            })
        }),
{
}

proof fn bv_shl1_xor(h: u128, l: u128, g: u128, m: u128) by (bit_vector)
    ensures
        (((h ^ g) << 1) | ((l ^ m) >> 127)) == ((h << 1) | (l >> 127)) ^ ((g << 1) | (m >> 127)),
        (l ^ m) << 1 == (l << 1) ^ (m << 1),
        ((0u128 << 1) | (0u128 >> 127)) == 0,
        0u128 << 1 == 0,
{
}

proof fn lemma_shln_xor(p: (u128, u128), q: (u128, u128), n: nat)
    ensures
        shln(wxor(p, q), n) == wxor(shln(p, n), shln(q, n)),
        shl1(wxor(p, q)) == wxor(shl1(p), shl1(q)),
    decreases n,
{
    bv_shl1_xor(p.0, p.1, q.0, q.1);
    if n > 0 {
        let k = (n - 1) as nat;
        lemma_shln_xor(p, q, k);
        let a = shln(p, k);
        let b = shln(q, k);
        bv_shl1_xor(a.0, a.1, b.0, b.1);
    }
}

proof fn lemma_shln_zero(n: nat)
    ensures
        shln((0, 0), n) == (0u128, 0u128),
    decreases n,
{
    if n > 0 {
        lemma_shln_zero((n - 1) as nat);
        bv_shl1_xor(0, 0, 0, 0);
    }
}

proof fn lemma_shln_add(p: (u128, u128), m: nat, n: nat)
    ensures
        shln(p, m + n) == shln(shln(p, m), n),
    decreases n,
{
    if n > 0 {
        lemma_shln_add(p, m, (n - 1) as nat);
        assert(m + n - 1 == m + (n - 1));
    }
}

proof fn lemma_wxor(p: (u128, u128), q: (u128, u128), r: (u128, u128))
    ensures
        wxor(wxor(p, q), r) == wxor(p, wxor(q, r)),
        wxor(p, (0, 0)) == p,
        wxor((0, 0), p) == p,
{
    bv_xor_basic(p.0, q.0, r.0, 0);
    bv_xor_basic(p.1, q.1, r.1, 0);
}

// The product splits at any bit of x.
proof fn lemma_wcl_split(x: u128, y: u128, m: nat, n: nat)
    ensures
        wcl(x, y, m + n) == wxor(wcl(x, y, m), shln(wcl(shrn(x, m), y, n), m)),
    decreases m,
{
    if m == 0 {
        lemma_wxor(wcl(x, y, n), (0, 0), (0, 0));
    } else {
        let k = (m - 1) as nat;
        lemma_wcl_split(x >> 1, y, k, n);
        assert((m + n - 1) as nat == k + n);
        let s = wsel(x & 1 == 1, y);
        let a = wcl(x >> 1, y, k);
        let w = wcl(shrn(x, m), y, n);
        lemma_shln_xor(a, shln(w, k), 0);
        lemma_wxor(s, shl1(a), shl1(shln(w, k)));
    }
}

proof fn lemma_shrn(x: u128, n: nat)
    requires
        n < 128,
    ensures
        shrn(x, n) == x >> (n as u128),
{
    lemma_shrn_div(x, n);
    lemma_pw_pow2(n);
    vstd::bits::lemma_u128_shr_is_div(x, n as u128);
}

proof fn lemma_shrn_div(x: u128, n: nat)
    ensures
        shrn(x, n) as int == (x as int) / (pw(n) as int),
    decreases n,
{
    if n == 0 {
        vstd::arithmetic::div_mod::lemma_div_basics(x as int);
    } else {
        let k = (n - 1) as nat;
        lemma_shrn_div(x >> 1, k);
        bv_shr1(x);
        lemma_pw_mono(0, k);
        vstd::arithmetic::div_mod::lemma_div_denominator(x as int, 2, pw(k) as int);
    }
}

proof fn lemma_pw_pow2(n: nat)
    ensures
        pw(n) == vstd::arithmetic::power2::pow2(n),
    decreases n,
{
    if n == 0 {
        vstd::arithmetic::power2::lemma2_to64();
    } else {
        lemma_pw_pow2((n - 1) as nat);
        vstd::arithmetic::power2::lemma_pow2_unfold(n);
    }
}

/// `p << c`, 0 < c < 128, by two words.
spec fn closed(p: (u128, u128), c: u128) -> (u128, u128) {
    ((p.0 << c) | (p.1 >> sub(128, c)), p.1 << c)
}

proof fn bv_double(h: u128, l: u128) by (bit_vector)
    ensures
        ((h << 2) | (l >> 126)) == ((((h << 1) | (l >> 127)) << 1) | ((l << 1) >> 127)),
        l << 2 == (l << 1) << 1,
        ((h << 4) | (l >> 124)) == ((((h << 2) | (l >> 126)) << 2) | ((l << 2) >> 126)),
        l << 4 == (l << 2) << 2,
        ((h << 8) | (l >> 120)) == ((((h << 4) | (l >> 124)) << 4) | ((l << 4) >> 124)),
        l << 8 == (l << 4) << 4,
        ((h << 16) | (l >> 112)) == ((((h << 8) | (l >> 120)) << 8) | ((l << 8) >> 120)),
        l << 16 == (l << 8) << 8,
        ((h << 32) | (l >> 96)) == ((((h << 16) | (l >> 112)) << 16) | ((l << 16) >> 112)),
        l << 32 == (l << 16) << 16,
        ((h << 64) | (l >> 64)) == ((((h << 32) | (l >> 96)) << 32) | ((l << 32) >> 96)),
        l << 64 == (l << 32) << 32,
{
}

// shl1 sixty-four times, by doubling.
proof fn lemma_shln64(p: (u128, u128))
    ensures
        shln(p, 64) == (((p.0 << 64) | (p.1 >> 64)), p.1 << 64),
{
    assert forall|q: (u128, u128)| #[trigger] shln(q, 2) == (((q.0 << 2) | (q.1 >> 126)), q.1 << 2) by {
        reveal_with_fuel(shln, 3);
        bv_double(q.0, q.1);
    }
    assert forall|q: (u128, u128)| #[trigger] shln(q, 4) == (((q.0 << 4) | (q.1 >> 124)), q.1 << 4) by {
        lemma_shln_add(q, 2, 2);
        let m = shln(q, 2);
        assert(shln(m, 2) == (((m.0 << 2) | (m.1 >> 126)), m.1 << 2));
        bv_double(q.0, q.1);
    }
    assert forall|q: (u128, u128)| #[trigger] shln(q, 8) == (((q.0 << 8) | (q.1 >> 120)), q.1 << 8) by {
        lemma_shln_add(q, 4, 4);
        let m = shln(q, 4);
        assert(shln(m, 4) == (((m.0 << 4) | (m.1 >> 124)), m.1 << 4));
        bv_double(q.0, q.1);
    }
    assert forall|q: (u128, u128)| #[trigger] shln(q, 16) == (((q.0 << 16) | (q.1 >> 112)), q.1 << 16) by {
        lemma_shln_add(q, 8, 8);
        let m = shln(q, 8);
        assert(shln(m, 8) == (((m.0 << 8) | (m.1 >> 120)), m.1 << 8));
        bv_double(q.0, q.1);
    }
    assert forall|q: (u128, u128)| #[trigger] shln(q, 32) == (((q.0 << 32) | (q.1 >> 96)), q.1 << 32) by {
        lemma_shln_add(q, 16, 16);
        let m = shln(q, 16);
        assert(shln(m, 16) == (((m.0 << 16) | (m.1 >> 112)), m.1 << 16));
        bv_double(q.0, q.1);
    }
    lemma_shln_add(p, 32, 32);
    let m = shln(p, 32);
    assert(shln(m, 32) == (((m.0 << 32) | (m.1 >> 96)), m.1 << 32));
    bv_double(p.0, p.1);
}

proof fn bv_low_in_wide(y: u128) by (bit_vector)
    ensures
        ((0u128 << 64) | (y >> 64)) == y >> 64,
        (((y >> 64) << 64) | ((y << 64) >> 64)) == y,
        (y << 64) << 64 == 0,
        y >> 64 < 0x1_0000_0000_0000_0000u128,
{
}

// y in the low half, shifted 128 places, is y in the high half.
proof fn lemma_shln128(y: u128)
    ensures
        shln((0, y), 128) == (y, 0u128),
{
    lemma_shln_add((0, y), 64, 64);
    lemma_shln64((0, y));
    lemma_shln64(shln((0, y), 64));
    bv_low_in_wide(y);
}

proof fn bv_pow2_double(m: u128) by (bit_vector)
    requires
        m & sub(m, 1) == 0,
        0 < m <= 0x4000_0000_0000_0000_0000_0000_0000_0000u128,
    ensures
        mul(m, 2) & sub(mul(m, 2), 1) == 0,
{
}

proof fn lemma_pow2_word(n: nat)
    requires
        n <= 127,
    ensures
        0 < pw(n) <= 0x8000_0000_0000_0000_0000_0000_0000_0000,
        (pw(n) as u128) & sub(pw(n) as u128, 1) == 0,
    decreases n,
{
    lemma_pw();
    lemma_pw_mono(n, 127);
    if n == 0 {
        assert(1u128 & sub(1u128, 1) == 0) by (bit_vector);
    } else {
        let k = (n - 1) as nat;
        lemma_pow2_word(k);
        lemma_pw_mono(k, 126);
        assert(pw(126) == 0x4000_0000_0000_0000_0000_0000_0000_0000) by (compute_only);
        bv_pow2_double(pw(k) as u128);
    }
}

proof fn bv_shl1_bound(h: u128, l: u128, m: u128) by (bit_vector)
    requires
        h < m,
        0 < m <= 0x4000_0000_0000_0000_0000_0000_0000_0000u128,
        m & sub(m, 1) == 0,
    ensures
        ((h << 1) | (l >> 127)) < mul(m, 2),
{
}

// After n <= 127 places the high half of y is below 2^n: nothing has left the 256 bits.
proof fn lemma_shln_high(y: u128, n: nat)
    requires
        n <= 127,
    ensures
        shln((0, y), n).0 < pw(n),
    decreases n,
{
    if n > 0 {
        let k = (n - 1) as nat;
        lemma_shln_high(y, k);
        lemma_pow2_word(k);
        lemma_pw_mono(k, 126);
        assert(pw(126) == 0x4000_0000_0000_0000_0000_0000_0000_0000) by (compute_only);
        let p = shln((0, y), k);
        bv_shl1_bound(p.0, p.1, pw(k) as u128);
    } else {
        assert(pw(0) == 1) by (compute_only);
    }
}

proof fn bv_shr_shl(h: u128, l: u128) by (bit_vector)
    requires
        h < 0x8000_0000_0000_0000_0000_0000_0000_0000u128,
    ensures
        ((h << 1) | (l >> 127)) >> 1 == h,
        ((l << 1) >> 1) | (((h << 1) | (l >> 127)) << 127) == l,
        (l << 1) & 1 == 0,
{
}

// Algorithm 1's V before step i is y shifted 128 - i places, reduced: its step 4 takes it to the next.
proof fn lemma_v_next(y: u128, i: nat)
    requires
        i < 127,
    ensures
        red(shln((0, y), (127 - i) as nat)) == mulx(red(shln((0, y), (128 - i) as nat))),
{
    let q = shln((0, y), (127 - i) as nat);
    let p = shln((0, y), (128 - i) as nat);
    assert(p == shl1(q));
    lemma_shln_high(y, (127 - i) as nat);
    lemma_pw();
    lemma_pw_mono((127 - i) as nat, 127);
    bv_shr_shl(q.0, q.1);
    assert(q == shr1(p));
    bv_red_shr(p.0, p.1);
}

proof fn bv_xor_move(z: u128, a: u128, b: u128) by (bit_vector)
    ensures
        z ^ 0 == z,
        (z ^ a) ^ b == z ^ (b ^ a),
{
}

// Algorithm 1 from step `i` adds to Z the reduced product of the low 128 - i bits of x.
proof fn lemma_loop(x: u128, y: u128, z: u128, i: nat)
    requires
        i <= 128,
    ensures
        gf128_loop(x, z, red(shln((0, y), (128 - i) as nat)), i) == z ^ red(shl1(wcl(x, y, (128 - i) as nat))),
    decreases 128 - i,
{
    let n = (128 - i) as nat;
    if i == 128 {
        bv_shl1_xor(0, 0, 0, 0);
        bv_red_high(0);
        bv_xor_move(z, 0, 0);
    } else {
        let k = (n - 1) as nat;
        let v = red(shln((0, y), n));
        let c = (x >> (k as u128)) & 1 == 1;
        let w = wcl(x, y, k);
        // the top bit of the n
        lemma_wcl_split(x, y, k, 1);
        lemma_shrn(x, k);
        let t = wsel(c, y);
        assert(wcl(shrn(x, k), y, 1) == t) by {
            reveal_with_fuel(wcl, 2);
            bv_shl1_xor(0, 0, 0, 0);
            lemma_wxor(wsel(shrn(x, k) & 1 == 1, y), (0, 0), (0, 0));
        }
        let tk = shln(t, k);
        assert(wcl(x, y, n) == wxor(w, tk));
        lemma_shln_xor(w, tk, 0);
        lemma_red_xor(shl1(w), shl1(tk));
        assert(red(shl1(tk)) == (if c { v } else { 0u128 })) by {
            if !c {
                lemma_shln_zero(k);
                bv_shl1_xor(0, 0, 0, 0);
                bv_red_high(0);
            }
        }
        let z2 = if c { z ^ v } else { z };
        assert((127 - i) as u128 == k as u128);
        assert(gf128_loop(x, z, v, i) == gf128_loop(x, z2, mulx(v), i + 1));
        if i < 127 {
            lemma_v_next(y, i);
            lemma_loop(x, y, z2, i + 1);
            assert((128 - (i + 1)) as nat == (127 - i) as nat);
            assert(k == (127 - i) as nat);
        } else {
            assert(gf128_loop(x, z2, mulx(v), 128) == z2);
            assert(k == 0);
            bv_shl1_xor(0, 0, 0, 0);
            bv_red_high(0);
        }
        bv_xor_move(z, v, red(shl1(w)));
        bv_xor_move(red(shl1(w)), 0, 0);
    }
}

proof fn bv_xor_below(u: u128, v: u128, m: u128) by (bit_vector)
    requires
        u < m,
        v < m,
        m & sub(m, 1) == 0,
    ensures
        u ^ v < m,
{
}

proof fn bv_shl1_lt(u: u128, m: u128) by (bit_vector)
    requires
        u < m,
        m <= 0x4000_0000_0000_0000_0000_0000_0000_0000u128,
    ensures
        u << 1 == mul(u, 2),
{
}

// The degree of a product: n bits by a word of 64 stay below 2^(63 + n), so never reach bit 127.
proof fn lemma_cl_bound(a: u128, b: u128, n: nat)
    requires
        1 <= n <= 64,
        b < 0x1_0000_0000_0000_0000u128,
    ensures
        cl(a, b, n) < pw(63 + n),
    decreases n,
{
    lemma_pw();
    lemma_pow2_word(63 + n);
    lemma_pw_mono(64, 63 + n);
    let s: u128 = if a & 1 == 1 { b } else { 0u128 };
    let u = cl(a >> 1, b, (n - 1) as nat);
    let m = pw(63 + n) as u128;
    if n == 1 {
        bv_zero();
        assert(u == 0);
        assert(u << 1 == 0);
    } else {
        lemma_cl_bound(a >> 1, b, (n - 1) as nat);
        lemma_pw_mono(62 + n, 126);
        assert(pw(126) == 0x4000_0000_0000_0000_0000_0000_0000_0000) by (compute_only);
        bv_shl1_lt(u, pw(62 + n) as u128);
        assert(pw(63 + n) == 2 * pw(62 + n));
    }
    bv_xor_below(s, u << 1, m);
}

proof fn bv_halves_step(c: u128, d: u128, s: u128, t: u128) by (bit_vector)
    requires
        c < 0x8000_0000_0000_0000_0000_0000_0000_0000u128,
        d < 0x8000_0000_0000_0000_0000_0000_0000_0000u128,
        t < 0x1_0000_0000_0000_0000u128,
    ensures
        ({
            let h = d >> 64;
            let l = c ^ (d << 64);
            &&& 0u128 ^ ((h << 1) | (l >> 127)) == (t ^ (d << 1)) >> 64
            &&& (s ^ (t << 64)) ^ (l << 1) == (s ^ (c << 1)) ^ ((t ^ (d << 1)) << 64)
        }),
{
}

// A product by a word of at most 64 bits against the two halves of y.
proof fn lemma_wcl_halves(a: u128, yl: u128, yh: u128, n: nat)
    requires
        n <= 64,
        yl < 0x1_0000_0000_0000_0000u128,
        yh < 0x1_0000_0000_0000_0000u128,
    ensures
        wcl(a, yl ^ (yh << 64), n) == ((cl(a, yh, n) >> 64), cl(a, yl, n) ^ (cl(a, yh, n) << 64)),
    decreases n,
{
    let y = yl ^ (yh << 64);
    if n == 0 {
        assert(0u128 >> 64 == 0 && 0u128 ^ (0u128 << 64) == 0) by (bit_vector);
    } else {
        let k = (n - 1) as nat;
        let a1 = a >> 1;
        lemma_wcl_halves(a1, yl, yh, k);
        let c = cl(a1, yl, k);
        let d = cl(a1, yh, k);
        lemma_pw();
        if k > 0 {
            lemma_cl_bound(a1, yl, k);
            lemma_cl_bound(a1, yh, k);
            lemma_pw_mono(63 + k, 127);
        } else {
            assert(c == 0 && d == 0);
        }
        let s: u128 = if a & 1 == 1 { yl } else { 0u128 };
        let t: u128 = if a & 1 == 1 { yh } else { 0u128 };
        bv_halves_step(c, d, s, t);
        assert(0u128 << 64 == 0 && 0u128 ^ (0u128 << 64) == 0) by (bit_vector);
        assert(wsel(a & 1 == 1, y) == (0u128, s ^ (t << 64)));
    }
}

proof fn bv_halves(x: u128) by (bit_vector)
    ensures
        ((x as u64) as u128) ^ ((((x >> 64) as u64) as u128) << 64) == x,
        ((x as u64) as u128) < 0x1_0000_0000_0000_0000u128,
        (((x >> 64) as u64) as u128) < 0x1_0000_0000_0000_0000u128,
        (((x >> 64) as u64) as u128) == x >> 64,
        (((x as u64) ^ ((x >> 64) as u64)) as u128) == ((x as u64) as u128) ^ (((x >> 64) as u64) as u128),
        x & 1 == ((x as u64) as u128) & 1,
{
}

// The bits of x above the low n do not count.
proof fn lemma_wcl_low(x: u128, xl: u128, y: u128, n: nat)
    requires
        n <= 64,
        xl == (x as u64) as u128,
    ensures
        wcl(x, y, n) == wcl(xl, y, n),
{
    lemma_wcl_mask(x, xl, y, n);
}

spec fn same_low(x: u128, z: u128, n: nat) -> bool
    decreases n,
{
    n == 0 || (x & 1 == z & 1 && same_low(x >> 1, z >> 1, (n - 1) as nat))
}

proof fn lemma_wcl_same(x: u128, z: u128, y: u128, n: nat)
    requires
        same_low(x, z, n),
    ensures
        wcl(x, y, n) == wcl(z, y, n),
    decreases n,
{
    if n > 0 {
        lemma_wcl_same(x >> 1, z >> 1, y, (n - 1) as nat);
        assert((x & 1 == 1) == (z & 1 == 1));
    }
}

proof fn bv_low_mask_step(x: u128, z: u128, m: u128) by (bit_vector)
    requires
        x & m == z,
        z <= m,
        m & add(m, 1) == 0,
        m < 0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffffu128,
    ensures
        m > 0 ==> x & 1 == z & 1,
        (x >> 1) & (m >> 1) == z >> 1,
        z >> 1 <= m >> 1,
        (m >> 1) & add(m >> 1, 1) == 0,
        m >> 1 == m / 2,
{
}

proof fn lemma_same_low(x: u128, z: u128, m: u128, n: nat)
    requires
        x & m == z,
        z <= m,
        m & add(m, 1) == 0,
        m < 0xffff_ffff_ffff_ffff_ffff_ffff_ffff_ffffu128,
        m >= pw(n) - 1,
    ensures
        same_low(x, z, n),
    decreases n,
{
    if n > 0 {
        lemma_pw_mono(0, (n - 1) as nat);
        bv_low_mask_step(x, z, m);
        lemma_same_low(x >> 1, z >> 1, m >> 1, (n - 1) as nat);
    }
}

proof fn lemma_wcl_mask(x: u128, xl: u128, y: u128, n: nat)
    requires
        n <= 64,
        xl == (x as u64) as u128,
    ensures
        wcl(x, y, n) == wcl(xl, y, n),
{
    let m = 0xffff_ffff_ffff_ffffu128;
    assert(x & 0xffff_ffff_ffff_ffffu128 == (x as u64) as u128 && ((x as u64) as u128) <= 0xffff_ffff_ffff_ffffu128
        && 0xffff_ffff_ffff_ffffu128 & add(0xffff_ffff_ffff_ffffu128, 1) == 0) by (bit_vector);
    lemma_pw();
    lemma_pw_mono(n, 64);
    lemma_same_low(x, xl, m, n);
    lemma_wcl_same(x, xl, y, n);
}

proof fn bv_karatsuba(ll: u128, lh: u128, hl: u128, hh: u128) by (bit_vector)
    ensures
        ({
            let ph = hh >> 64;
            let pl = hl ^ (hh << 64);
            &&& (lh >> 64) ^ ((ph << 64) | (pl >> 64)) == hh ^ ((lh ^ hl) >> 64)
            &&& (ll ^ (lh << 64)) ^ (pl << 64) == ll ^ ((lh ^ hl) << 64)
        }),
        ((ll ^ lh) ^ (hl ^ hh)) ^ ll ^ hh == lh ^ hl,
{
}

// One Karatsuba level: three 64-bit products give the 256-bit product.
proof fn lemma_karatsuba(x: u128, y: u128, ll: u128, hh: u128, mm: u128)
    requires
        ll == cl((x as u64) as u128, (y as u64) as u128, 64),
        hh == cl(((x >> 64) as u64) as u128, ((y >> 64) as u64) as u128, 64),
        mm == cl(
            ((x as u64) ^ ((x >> 64) as u64)) as u128,
            ((y as u64) ^ ((y >> 64) as u64)) as u128,
            64,
        ),
    ensures
        wcl(x, y, 128) == (hh ^ ((mm ^ ll ^ hh) >> 64), ll ^ ((mm ^ ll ^ hh) << 64)),
{
    let xl = (x as u64) as u128;
    let xh = ((x >> 64) as u64) as u128;
    let yl = (y as u64) as u128;
    let yh = ((y >> 64) as u64) as u128;
    bv_halves(x);
    bv_halves(y);
    let lh = cl(xl, yh, 64);
    let hl = cl(xh, yl, 64);
    // the middle product
    lemma_cl_xor_a(xl, xh, yl ^ yh, 64);
    lemma_cl_xor_b(xl, yl, yh, 64);
    lemma_cl_xor_b(xh, yl, yh, 64);
    bv_karatsuba(ll, lh, hl, hh);
    assert(mm ^ ll ^ hh == lh ^ hl);
    // the two halves of x
    lemma_wcl_split(x, y, 64, 64);
    lemma_shrn(x, 64);
    lemma_wcl_low(x, xl, y, 64);
    lemma_wcl_halves(xl, yl, yh, 64);
    lemma_wcl_halves(xh, yl, yh, 64);
    lemma_shln64(wcl(xh, y, 64));
}

/// SP 800-38D §6.3: x . y in GF(2^128).
#[ct::secret(x, y)]
pub(crate) fn gmul(x: u128, y: u128) -> (r: u128)
    ensures
        r == gf128_mul(x, y),
{
    let xl = x as u64;
    let xh = (x >> 64) as u64;
    let yl = y as u64;
    let yh = (y >> 64) as u64;
    let ll = clmul64(xl, yl);
    let hh = clmul64(xh, yh);
    let mm = clmul64(xl ^ xh, yl ^ yh) ^ ll ^ hh;
    let lo = ll ^ (mm << 64);
    let hi = hh ^ (mm >> 64);
    // SP 800-38D §6.3: GCM's bit order is reflected, so the product is one place to the right of the 255 bits.
    let h = (hi << 1) | (lo >> 127);
    let l = lo << 1;
    let d = l ^ (l << 127) ^ (l << 126) ^ (l << 121);
    let r = h ^ d ^ (d >> 1) ^ (d >> 2) ^ (d >> 7);
    proof {
        lemma_karatsuba(x, y, ll, hh, clmul_mid(x, y));
        assert(mm == clmul_mid(x, y) ^ ll ^ hh);
        assert(wcl(x, y, 128) == (hi, lo));
        assert(r == red(shl1(wcl(x, y, 128))));
        lemma_loop(x, y, 0, 0);
        lemma_shln128(y);
        assert(red((y, 0)) == y) by {
            bv_red_high(y);
        }
        assert(0u128 ^ r == r) by (bit_vector);
    }
    r
}

spec fn clmul_mid(x: u128, y: u128) -> u128 {
    cl(((x as u64) ^ ((x >> 64) as u64)) as u128, ((y as u64) ^ ((y >> 64) as u64)) as u128, 64)
}

} // verus!
