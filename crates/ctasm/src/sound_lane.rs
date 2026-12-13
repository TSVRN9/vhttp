//! Byte-lane facts the soundness proof (`sound`) reads: lane masks bit by bit, a value's bytes and a memory word's
//! bytes.
#[cfg(verus_keep_ghost)]
use crate::elf::byte_of;
#[cfg(verus_keep_ghost)]
use crate::seed::{pow256, read64, wrap};
#[cfg(verus_keep_ghost)]
use crate::sem::MState;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::{bit16, bit8, mk8, on8};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{lemma_breakdown, lemma_mod_mod};
use vstd::prelude::*;

verus! {

pub proof fn lemma_pow256_pos(n: nat)
    ensures pow256(n) > 0,
    decreases n,
{
    if n > 0 { lemma_pow256_pos((n - 1) as nat); }
}

pub proof fn lemma_pow256_add(a: nat, b: nat)
    ensures pow256(a + b) == pow256(a) * pow256(b),
    decreases a,
{
    if a > 0 {
        lemma_pow256_add((a - 1) as nat, b);
        assert(pow256(a + b) == 256 * pow256((a - 1 + b) as nat));
        assert(256 * (pow256((a - 1) as nat) * pow256(b)) == (256 * pow256((a - 1) as nat)) * pow256(b)) by (nonlinear_arith);
    }
}

/// Values equal modulo `256^n` agree on their low `n` bytes.
pub proof fn lemma_byte_mod(x1: int, x2: int, n: nat, j: int)
    requires 0 <= x1, 0 <= x2, x1 % pow256(n) == x2 % pow256(n), 0 <= j < n,
    ensures byte_of(x1, j) == byte_of(x2, j),
{
    let c = pow256(j as nat);
    let d = pow256((j + 1) as nat);
    let q = pow256((n - (j + 1)) as nat);
    lemma_pow256_pos(j as nat);
    lemma_pow256_pos((n - (j + 1)) as nat);
    lemma_pow256_add((j + 1) as nat, (n - (j + 1)) as nat);
    assert(d == c * 256);
    lemma_mod_mod(x1, d, q);
    lemma_mod_mod(x2, d, q);
    lemma_mod_mod(x1, c, 256);
    lemma_mod_mod(x2, c, 256);
    lemma_breakdown(x1, c, 256);
    lemma_breakdown(x2, c, 256);
    let t1 = (x1 / c) % 256;
    let t2 = (x2 / c) % 256;
    assert(c * t1 == c * t2);
    assert(t1 == t2) by (nonlinear_arith) requires c * t1 == c * t2, c > 0;
}

/// The digits of a little-endian word.
pub proof fn lemma_digits(v: u64, m0: u8, m1: u8, m2: u8, m3: u8, m4: u8, m5: u8, m6: u8, m7: u8)
    requires
        v == (m0 as u64) + (m1 as u64) * 0x100 + (m2 as u64) * 0x1_0000 + (m3 as u64) * 0x100_0000
            + (m4 as u64) * 0x1_0000_0000 + (m5 as u64) * 0x100_0000_0000 + (m6 as u64) * 0x1_0000_0000_0000
            + (m7 as u64) * 0x100_0000_0000_0000,
    ensures
        v % 0x100 == m0 as u64, (v / 0x100) % 0x100 == m1 as u64, (v / 0x1_0000) % 0x100 == m2 as u64,
        (v / 0x100_0000) % 0x100 == m3 as u64, (v / 0x1_0000_0000) % 0x100 == m4 as u64,
        (v / 0x100_0000_0000) % 0x100 == m5 as u64, (v / 0x1_0000_0000_0000) % 0x100 == m6 as u64,
        (v / 0x100_0000_0000_0000) % 0x100 == m7 as u64,
{
    assert(v == (m0 as u64) + (m1 as u64) * 0x100 + (m2 as u64) * 0x1_0000 + (m3 as u64) * 0x100_0000
            + (m4 as u64) * 0x1_0000_0000 + (m5 as u64) * 0x100_0000_0000 + (m6 as u64) * 0x1_0000_0000_0000
            + (m7 as u64) * 0x100_0000_0000_0000 ==> (
        v % 0x100 == m0 as u64 && (v / 0x100) % 0x100 == m1 as u64 && (v / 0x1_0000) % 0x100 == m2 as u64
        && (v / 0x100_0000) % 0x100 == m3 as u64 && (v / 0x1_0000_0000) % 0x100 == m4 as u64
        && (v / 0x100_0000_0000) % 0x100 == m5 as u64 && (v / 0x1_0000_0000_0000) % 0x100 == m6 as u64
        && (v / 0x100_0000_0000_0000) % 0x100 == m7 as u64)) by (bit_vector);
}

/// Byte `j` of the word `read64` gives is the byte at `a + j`.
pub proof fn lemma_read64_byte(s: MState, a: u64, j: int)
    requires read64(s, a) is Some, 0 <= j < 8,
    ensures byte_of(read64(s, a)->Some_0 as int, j) == s.mem[wrap(a + j)],
{
    let v = read64(s, a)->Some_0;
    lemma_digits(v, s.mem[wrap(a + 0)], s.mem[wrap(a + 1)], s.mem[wrap(a + 2)], s.mem[wrap(a + 3)], s.mem[wrap(a + 4)],
        s.mem[wrap(a + 5)], s.mem[wrap(a + 6)], s.mem[wrap(a + 7)]);
    reveal_with_fuel(pow256, 9);
}

/// Equal words have equal bytes, and words with equal bytes are equal.
pub proof fn lemma_read64_eq(s1: MState, s2: MState, a1: u64, a2: u64, j: int)
    requires read64(s1, a1) == read64(s2, a2), read64(s1, a1) is Some, 0 <= j < 8,
    ensures s1.mem[wrap(a1 + j)] == s2.mem[wrap(a2 + j)],
{
    lemma_read64_byte(s1, a1, j);
    lemma_read64_byte(s2, a2, j);
}

/// Lane `j` of a mask built lane by lane.
pub proof fn lemma_bit8_mk8(f: spec_fn(int) -> bool, j: int)
    requires 0 <= j < 8,
    ensures bit8(mk8(f), j) == f(j),
{
    let (b0, b1, b2, b3, b4, b5, b6, b7) = (f(0), f(1), f(2), f(3), f(4), f(5), f(6), f(7));
    let m = on8(b0, 0) | on8(b1, 1) | on8(b2, 2) | on8(b3, 3) | on8(b4, 4) | on8(b5, 5) | on8(b6, 6) | on8(b7, 7);
    assert(mk8(f) == m);
    let k = j as u8;
    let (c0, c1, c2, c3, c4, c5, c6, c7) = (on8(b0, 0), on8(b1, 1), on8(b2, 2), on8(b3, 3), on8(b4, 4), on8(b5, 5), on8(b6, 6), on8(b7, 7));
    assert(c0 == if b0 { 1u8 << 0u8 } else { 0u8 });
    assert(c1 == if b1 { 1u8 << 1u8 } else { 0u8 });
    assert(c2 == if b2 { 1u8 << 2u8 } else { 0u8 });
    assert(c3 == if b3 { 1u8 << 3u8 } else { 0u8 });
    assert(c4 == if b4 { 1u8 << 4u8 } else { 0u8 });
    assert(c5 == if b5 { 1u8 << 5u8 } else { 0u8 });
    assert(c6 == if b6 { 1u8 << 6u8 } else { 0u8 });
    assert(c7 == if b7 { 1u8 << 7u8 } else { 0u8 });
    assert((c0 == if b0 { 1u8 << 0u8 } else { 0u8 }) && (c1 == if b1 { 1u8 << 1u8 } else { 0u8 })
        && (c2 == if b2 { 1u8 << 2u8 } else { 0u8 }) && (c3 == if b3 { 1u8 << 3u8 } else { 0u8 })
        && (c4 == if b4 { 1u8 << 4u8 } else { 0u8 }) && (c5 == if b5 { 1u8 << 5u8 } else { 0u8 })
        && (c6 == if b6 { 1u8 << 6u8 } else { 0u8 }) && (c7 == if b7 { 1u8 << 7u8 } else { 0u8 }) && k < 8
        ==> ((((c0 | c1 | c2 | c3 | c4 | c5 | c6 | c7) >> k) & 1u8 == 1u8) == (
            (k == 0 && b0) || (k == 1 && b1) || (k == 2 && b2) || (k == 3 && b3) || (k == 4 && b4) || (k == 5 && b5)
            || (k == 6 && b6) || (k == 7 && b7)))) by (bit_vector);
}

/// Lane `j` of `x & !y`.
pub proof fn lemma_bit8_andnot(x: u8, y: u8, j: int)
    requires 0 <= j < 8,
    ensures bit8(x & !y, j) == (bit8(x, j) && !bit8(y, j)),
{
    let k = j as u8;
    assert(k < 8 ==> ((((x & !y) >> k) & 1u8 == 1u8) == (((x >> k) & 1u8 == 1u8) && !((y >> k) & 1u8 == 1u8)))) by (bit_vector);
}

/// Every lane of `0xff` (`0xffff`) is secret, none of 0.
pub proof fn lemma_bit8_ends(j: int)
    requires 0 <= j < 8,
    ensures bit8(0xffu8, j), !bit8(0u8, j),
{
    let k = j as u8;
    assert(k < 8 ==> (0xffu8 >> k) & 1u8 == 1u8 && (0u8 >> k) & 1u8 != 1u8) by (bit_vector);
}

pub proof fn lemma_bit16_ff(j: int)
    requires 0 <= j < 16,
    ensures bit16(0xffffu16, j),
{
    let k = j as u16;
    assert(k < 16 ==> (0xffffu16 >> k) & 1u16 == 1u16) by (bit_vector);
}

/// `read64`, opaque: its body brings eight wrapped addresses and their `%` arithmetic.
#[verifier::opaque]
pub open spec fn rd64(s: MState, a: u64) -> Option<u64> { read64(s, a) }

pub proof fn lemma_rd64(s: MState, a: u64)
    ensures rd64(s, a) == read64(s, a),
{
    reveal(rd64);
}

/// Equal words have equal bytes.
pub proof fn lemma_rd64_eq(s1: MState, s2: MState, a: u64, j: int)
    requires rd64(s1, a) == rd64(s2, a), rd64(s1, a) is Some, 0 <= j < 8,
    ensures s1.mem[wrap(a + j)] == s2.mem[wrap(a + j)],
{
    reveal(rd64);
    lemma_read64_eq(s1, s2, a, a, j);
}

/// Words equal modulo `256^n` have equal bytes below `n`.
pub proof fn lemma_rd64_mod(s1: MState, s2: MState, a: u64, n: nat, j: int)
    requires rd64(s1, a) is Some, rd64(s2, a) is Some, 0 <= j < 8, j < n,
        (rd64(s1, a)->Some_0 as int) % pow256(n) == (rd64(s2, a)->Some_0 as int) % pow256(n),
    ensures s1.mem[wrap(a + j)] == s2.mem[wrap(a + j)],
{
    reveal(rd64);
    lemma_byte_mod(read64(s1, a)->Some_0 as int, read64(s2, a)->Some_0 as int, n, j);
    lemma_read64_byte(s1, a, j);
    lemma_read64_byte(s2, a, j);
}

/// No wrap below 2^64.
pub proof fn lemma_wrap_id(x: int)
    requires 0 <= x < 0x1_0000_0000_0000_0000int,
    ensures wrap(x) == x,
{
    vstd::arithmetic::div_mod::lemma_small_mod(x as nat, 0x1_0000_0000_0000_0000nat);
}

} // verus!
