//! The SSE group's lane arithmetic (B3e): two 128-bit values whose public bytes agree give results whose public bytes
//! agree, for each `sem_sse` operation and the mask `judge_sse` gives it. Bytes are `elf::byte_of` of the value; a
//! lane of `8 * eb` bits is `eb` bytes (`pack`/`lane` of `sem_sse` are over `pow2`).
#[cfg(verus_keep_ghost)]
use crate::elf::byte_of;
#[cfg(verus_keep_ghost)]
use crate::judge_sse::{elem16, ps_mask, sse_mask, unpack16};
#[cfg(verus_keep_ghost)]
use crate::seed::pow256;
#[cfg(verus_keep_ghost)]
use crate::sem_sse::{lane, pack, ps_val, sel, sse_val, sxn, unpack, usat8};
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::sound::lanes16_eq;
#[cfg(verus_keep_ghost)]
use crate::sound_bytes::{lemma_byte_trunc, lemma_low_eq};
#[cfg(verus_keep_ghost)]
use crate::sound_lane::{lemma_byte_mod, lemma_pow256_add, lemma_pow256_pos};
#[cfg(verus_keep_ghost)]
use crate::taint_ops::{bit16, low16, mk16, on16};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{
    lemma_div_denominator, lemma_div_multiples_vanish_fancy, lemma_mod_multiples_vanish, lemma_small_mod,
};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma2_to64, lemma_pow2_adds, pow2};
use vstd::prelude::*;

verus! {

// ---- bytes and powers ----

/// `2^(8n) = 256^n`.
pub proof fn lemma_p2(n: nat)
    ensures pow2(8 * n) == pow256(n),
    decreases n,
{
    lemma2_to64();
    if n > 0 {
        lemma_p2((n - 1) as nat);
        lemma_pow2_adds(8 * (n - 1) as nat, 8);
        assert(8 * n == 8 * (n - 1) as nat + 8);
    }
}

/// `256^16 = 2^128`.
pub proof fn lemma_pow256_16()
    ensures pow256(16) == 0x1_0000_0000_0000_0000_0000_0000_0000_0000int,
{
    reveal_with_fuel(pow256, 17);
}

/// Byte `j` of `a + b * 256^c` (`a < 256^c`): `a`'s below `c`, `b`'s above.
pub proof fn lemma_byte_add(a: int, b: int, c: nat, j: int)
    requires 0 <= a < pow256(c), 0 <= b, 0 <= j,
    ensures byte_of(a + b * pow256(c), j) == if j < c { byte_of(a, j) } else { byte_of(b, j - c) },
{
    let p = pow256(c);
    lemma_pow256_pos(c);
    assert(a + b * p == p * b + a) by (nonlinear_arith);
    if j < c {
        lemma_mod_multiples_vanish(b, a, p);
        lemma_byte_mod(a + b * p, a, c, j);
    } else {
        lemma_pow256_pos((j - c) as nat);
        lemma_pow256_add(c, (j - c) as nat);
        lemma_div_denominator(p * b + a, p, pow256((j - c) as nat));
        lemma_div_multiples_vanish_fancy(b, a, p);
    }
}

/// `pack` is below 2^(bw n).
pub proof fn lemma_pack_lt(bw: nat, n: nat, f: spec_fn(nat) -> nat)
    ensures pack(bw, n, f) < pow2(bw * n),
    decreases n,
{
    reveal_with_fuel(pack, 2);
    lemma2_to64();
    if n == 0 {
        assert(bw * n == 0);
    } else {
        let m = pow2(bw * (n - 1) as nat) as int;
        let q = pow2(bw) as int;
        lemma_pack_lt(bw, (n - 1) as nat, f);
        vstd::arithmetic::power2::lemma_pow2_pos(bw);
        vstd::arithmetic::power2::lemma_pow2_pos(bw * (n - 1) as nat);
        lemma_pow2_adds(bw, bw * (n - 1) as nat);
        assert(bw * n == bw + bw * (n - 1) as nat) by (nonlinear_arith) requires n >= 1;
        assert(pow2(bw * n) as int == q * m);
        let t = (f((n - 1) as nat) % pow2(bw)) as int;
        vstd::arithmetic::div_mod::lemma_mod_bound(f((n - 1) as nat) as int, q);
        assert(t * m <= (q - 1) * m) by (nonlinear_arith) requires t <= q - 1, m > 0;
        assert((q - 1) * m + m == q * m) by (nonlinear_arith);
        assert(pack(bw, n, f) as int == pack(bw, (n - 1) as nat, f) as int + t * m);
    }
}

/// Lanes that agree below `n` give equal packs.
pub proof fn lemma_pack_ext(bw: nat, n: nat, f: spec_fn(nat) -> nat, g: spec_fn(nat) -> nat)
    requires forall|j: nat| j < n ==> #[trigger] f(j) % pow2(bw) == g(j) % pow2(bw),
    ensures pack(bw, n, f) == pack(bw, n, g),
    decreases n,
{
    if n > 0 {
        lemma_pack_ext(bw, (n - 1) as nat, f, g);
        assert(f((n - 1) as nat) % pow2(bw) == g((n - 1) as nat) % pow2(bw));
    }
}

/// Byte `m` of lane `k` of a pack of `eb`-byte lanes is byte `m` of `f(k)`.
pub proof fn lemma_pack_byte(eb: nat, n: nat, f: spec_fn(nat) -> nat, k: nat, m: nat)
    requires 1 <= eb, k < n, m < eb,
    ensures byte_of(pack(8 * eb, n, f) as int, (k * eb + m) as int) == byte_of(f(k) as int, m as int),
    decreases n,
{
    reveal_with_fuel(pack, 2);
    vstd::arithmetic::power2::lemma_pow2_pos(8 * eb);
    let c = eb * (n - 1) as nat;
    let a = pack(8 * eb, (n - 1) as nat, f);
    let t = f((n - 1) as nat) % pow2(8 * eb);
    lemma_p2(c);
    lemma_p2(eb);
    assert(8 * eb * (n - 1) as nat == 8 * c) by (nonlinear_arith) requires c == eb * (n - 1) as nat;
    lemma_pack_lt(8 * eb, (n - 1) as nat, f);
    assert(pow2(8 * eb * (n - 1) as nat) == pow256(c));
    assert(pack(8 * eb, n, f) == a + t * pow2((8 * eb * (n - 1) as nat) as nat));
    assert(pow2((8 * eb * (n - 1) as nat) as nat) as int == pow256(c));
    let x2 = pow2((8 * eb * (n - 1) as nat) as nat);
    assert((t as int) * (x2 as int) == (t as int) * pow256(c));
    assert(((a + t * x2) as int) == a as int + (t as int) * (x2 as int)) by (nonlinear_arith);
    assert(pack(8 * eb, n, f) as int == a as int + (t as int) * (x2 as int));
    assert(pack(8 * eb, n, f) as int == a as int + (t as int) * pow256(c));
    let j = (k * eb + m) as int;
    assert(a as int <= x2 as int && (x2 as int) == pow256(c));
    assert(a < x2);
    lemma_byte_add(a as int, t as int, c, j);
    if k == n - 1 {
        assert(k * eb == c) by (nonlinear_arith) requires k == n - 1, c == eb * (n - 1) as nat;
        assert(j >= c);
        assert(j - c == m);
        lemma_byte_trunc(f(k) as int, eb, m as int);
        assert(t as int == f(k) as int % pow256(eb));
    } else {
        assert((k + 1) * eb <= (n - 1) as nat * eb) by (nonlinear_arith) requires k + 1 <= n - 1;
        assert((k + 1) * eb == k * eb + eb) by (nonlinear_arith);
        assert((n - 1) as nat * eb == c) by (nonlinear_arith) requires c == eb * (n - 1) as nat;
        assert(j < c);
        lemma_pack_byte(eb, (n - 1) as nat, f, k, m);
    }
}

/// Byte `j` is byte `m` of lane `k` of `eb`-byte lanes.
pub proof fn lemma_split(j: int, eb: nat) -> (km: (nat, nat))
    requires 0 <= j, 1 <= eb,
    ensures km.0 * eb + km.1 == j, km.1 < eb,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(j, eb as int);
    vstd::arithmetic::div_mod::lemma_mod_bound(j, eb as int);
    vstd::arithmetic::div_mod::lemma_div_pos_is_pos(j, eb as int);
    let k = (j / eb as int) as nat;
    let m = (j % eb as int) as nat;
    assert(k * eb == eb * k) by (nonlinear_arith);
    (k, m)
}

/// Two packs of 16 bytes whose lanes agree on the bytes `m` marks public agree on those bytes.
pub proof fn lemma_pack_pub(eb: nat, bw: nat, n: nat, f1: spec_fn(nat) -> nat, f2: spec_fn(nat) -> nat, mk: u16)
    requires 1 <= eb, bw == 8 * eb, n * eb == 16,
        forall|k: nat, m: nat| #![trigger byte_of(f1(k) as int, m as int)] k < n && m < eb && !bit16(mk, (k * eb + m) as int)
            ==> byte_of(f1(k) as int, m as int) == byte_of(f2(k) as int, m as int),
    ensures lanes16_eq(mk, pack(bw, n, f1) as u128, pack(bw, n, f2) as u128),
{
    lemma_pack_lt(8 * eb, n, f1);
    lemma_pack_lt(8 * eb, n, f2);
    assert(8 * eb * n == 128) by (nonlinear_arith) requires n * eb == 16;
    lemma_p2(16);
    lemma_pow256_16();
    assert forall|j: int| #![trigger byte_of(pack(bw, n, f1) as u128 as int, j)] 0 <= j < 16 && !bit16(mk, j)
        implies byte_of(pack(bw, n, f1) as u128 as int, j) == byte_of(pack(bw, n, f2) as u128 as int, j) by {
        let (k, m) = lemma_split(j, eb);
        assert(k < n) by (nonlinear_arith) requires j < 16, n * eb == 16, k * eb + m == j, eb >= 1;
        lemma_pack_byte(eb, n, f1, k, m);
        lemma_pack_byte(eb, n, f2, k, m);
    }
}


/// Byte `m` of `x / 256^c` is byte `c + m` of `x`.
pub proof fn lemma_byte_div(x: int, c: nat, m: nat)
    requires 0 <= x,
    ensures byte_of(x / pow256(c), m as int) == byte_of(x, (c + m) as int),
{
    lemma_pow256_pos(c);
    lemma_pow256_pos(m);
    lemma_pow256_add(c, m);
    lemma_div_denominator(x, pow256(c), pow256(m));
}

/// Lane `k` of `eb`-byte lanes, as an integer.
pub proof fn lemma_lane_int(x: u128, eb: nat, k: nat)
    requires 1 <= eb,
    ensures lane(x, 8 * eb, k) as int == (x as int / pow256(k * eb)) % pow256(eb), lane(x, 8 * eb, k) < pow256(eb),
{
    lemma_p2(k * eb);
    lemma_p2(eb);
    assert(8 * eb * k == 8 * (k * eb)) by (nonlinear_arith);
    lemma_pow256_pos(eb);
    lemma_pow256_pos(k * eb);
    vstd::arithmetic::div_mod::lemma_mod_bound(x as int / pow256(k * eb), pow256(eb));
}

/// Byte `m` of lane `k` of `eb`-byte lanes is byte `k * eb + m` of `x`.
pub proof fn lemma_lane_byte(x: u128, eb: nat, k: nat, m: nat)
    requires 1 <= eb, m < eb,
    ensures byte_of(lane(x, 8 * eb, k) as int, m as int) == byte_of(x as int, (k * eb + m) as int),
{
    lemma_lane_int(x, eb, k);
    let y = x as int / pow256(k * eb);
    lemma_pow256_pos(k * eb);
    vstd::arithmetic::div_mod::lemma_div_pos_is_pos(x as int, pow256(k * eb));
    lemma_byte_trunc(y, eb, m as int);
    lemma_byte_div(x as int, k * eb, m);
}

/// Lanes whose bytes agree are equal.
pub proof fn lemma_lane_eq(x1: u128, x2: u128, eb: nat, k: nat)
    requires 1 <= eb, forall|m: nat| m < eb ==> #[trigger] byte_of(x1 as int, (k * eb + m) as int) == byte_of(x2 as int, (k * eb + m) as int),
    ensures lane(x1, 8 * eb, k) == lane(x2, 8 * eb, k),
{
    lemma_lane_int(x1, eb, k);
    lemma_lane_int(x2, eb, k);
    let (l1, l2) = (lane(x1, 8 * eb, k) as int, lane(x2, 8 * eb, k) as int);
    assert forall|i: int| 0 <= i < eb implies #[trigger] byte_of(l1, i) == byte_of(l2, i) by {
        lemma_lane_byte(x1, eb, k, i as nat);
        lemma_lane_byte(x2, eb, k, i as nat);
    }
    lemma_low_eq(l1, l2, eb);
    lemma_small_mod(l1 as nat, pow256(eb) as nat);
    lemma_small_mod(l2 as nat, pow256(eb) as nat);
}

// ---- lane masks ----

pub proof fn lemma_bit16_g0(b0: bool, b1: bool, b2: bool, b3: bool, j: int)
    requires 0 <= j < 16,
    ensures bit16(on16(b0, 0) | on16(b1, 1) | on16(b2, 2) | on16(b3, 3), j) == ((j == 0 && b0) || (j == 1 && b1) || (j == 2 && b2) || (j == 3 && b3)),
{
    let k = j as u16;
    let c0 = on16(b0, 0); let c1 = on16(b1, 1); let c2 = on16(b2, 2); let c3 = on16(b3, 3);
    assert((c0 == if b0 { 1u16 << 0u16 } else { 0u16 }) && (c1 == if b1 { 1u16 << 1u16 } else { 0u16 }) && (c2 == if b2 { 1u16 << 2u16 } else { 0u16 }) && (c3 == if b3 { 1u16 << 3u16 } else { 0u16 }) && k < 16 ==> ((((c0 | c1 | c2 | c3) >> k) & 1u16 == 1u16) == ((k == 0 && b0) || (k == 1 && b1) || (k == 2 && b2) || (k == 3 && b3)))) by (bit_vector);
}

pub proof fn lemma_bit16_g1(b4: bool, b5: bool, b6: bool, b7: bool, j: int)
    requires 0 <= j < 16,
    ensures bit16(on16(b4, 4) | on16(b5, 5) | on16(b6, 6) | on16(b7, 7), j) == ((j == 4 && b4) || (j == 5 && b5) || (j == 6 && b6) || (j == 7 && b7)),
{
    let k = j as u16;
    let c4 = on16(b4, 4); let c5 = on16(b5, 5); let c6 = on16(b6, 6); let c7 = on16(b7, 7);
    assert((c4 == if b4 { 1u16 << 4u16 } else { 0u16 }) && (c5 == if b5 { 1u16 << 5u16 } else { 0u16 }) && (c6 == if b6 { 1u16 << 6u16 } else { 0u16 }) && (c7 == if b7 { 1u16 << 7u16 } else { 0u16 }) && k < 16 ==> ((((c4 | c5 | c6 | c7) >> k) & 1u16 == 1u16) == ((k == 4 && b4) || (k == 5 && b5) || (k == 6 && b6) || (k == 7 && b7)))) by (bit_vector);
}

pub proof fn lemma_bit16_g2(b8: bool, b9: bool, b10: bool, b11: bool, j: int)
    requires 0 <= j < 16,
    ensures bit16(on16(b8, 8) | on16(b9, 9) | on16(b10, 10) | on16(b11, 11), j) == ((j == 8 && b8) || (j == 9 && b9) || (j == 10 && b10) || (j == 11 && b11)),
{
    let k = j as u16;
    let c8 = on16(b8, 8); let c9 = on16(b9, 9); let c10 = on16(b10, 10); let c11 = on16(b11, 11);
    assert((c8 == if b8 { 1u16 << 8u16 } else { 0u16 }) && (c9 == if b9 { 1u16 << 9u16 } else { 0u16 }) && (c10 == if b10 { 1u16 << 10u16 } else { 0u16 }) && (c11 == if b11 { 1u16 << 11u16 } else { 0u16 }) && k < 16 ==> ((((c8 | c9 | c10 | c11) >> k) & 1u16 == 1u16) == ((k == 8 && b8) || (k == 9 && b9) || (k == 10 && b10) || (k == 11 && b11)))) by (bit_vector);
}

pub proof fn lemma_bit16_g3(b12: bool, b13: bool, b14: bool, b15: bool, j: int)
    requires 0 <= j < 16,
    ensures bit16(on16(b12, 12) | on16(b13, 13) | on16(b14, 14) | on16(b15, 15), j) == ((j == 12 && b12) || (j == 13 && b13) || (j == 14 && b14) || (j == 15 && b15)),
{
    let k = j as u16;
    let c12 = on16(b12, 12); let c13 = on16(b13, 13); let c14 = on16(b14, 14); let c15 = on16(b15, 15);
    assert((c12 == if b12 { 1u16 << 12u16 } else { 0u16 }) && (c13 == if b13 { 1u16 << 13u16 } else { 0u16 }) && (c14 == if b14 { 1u16 << 14u16 } else { 0u16 }) && (c15 == if b15 { 1u16 << 15u16 } else { 0u16 }) && k < 16 ==> ((((c12 | c13 | c14 | c15) >> k) & 1u16 == 1u16) == ((k == 12 && b12) || (k == 13 && b13) || (k == 14 && b14) || (k == 15 && b15)))) by (bit_vector);
}

pub proof fn lemma_pick(f: spec_fn(int) -> bool, j: int)
    requires 0 <= j < 16,
    ensures ((j == 0 && f(0)) || (j == 1 && f(1)) || (j == 2 && f(2)) || (j == 3 && f(3)) || (j == 4 && f(4)) || (j == 5 && f(5)) || (j == 6 && f(6)) || (j == 7 && f(7)) || (j == 8 && f(8)) || (j == 9 && f(9)) || (j == 10 && f(10)) || (j == 11 && f(11)) || (j == 12 && f(12)) || (j == 13 && f(13)) || (j == 14 && f(14)) || (j == 15 && f(15))) == f(j),
{
    if j == 0 { assert(((j == 0 && f(0)) || (j == 1 && f(1)) || (j == 2 && f(2)) || (j == 3 && f(3)) || (j == 4 && f(4)) || (j == 5 && f(5)) || (j == 6 && f(6)) || (j == 7 && f(7)) || (j == 8 && f(8)) || (j == 9 && f(9)) || (j == 10 && f(10)) || (j == 11 && f(11)) || (j == 12 && f(12)) || (j == 13 && f(13)) || (j == 14 && f(14)) || (j == 15 && f(15))) == f(0)); }
    else if j == 1 { assert(((j == 0 && f(0)) || (j == 1 && f(1)) || (j == 2 && f(2)) || (j == 3 && f(3)) || (j == 4 && f(4)) || (j == 5 && f(5)) || (j == 6 && f(6)) || (j == 7 && f(7)) || (j == 8 && f(8)) || (j == 9 && f(9)) || (j == 10 && f(10)) || (j == 11 && f(11)) || (j == 12 && f(12)) || (j == 13 && f(13)) || (j == 14 && f(14)) || (j == 15 && f(15))) == f(1)); }
    else if j == 2 { assert(((j == 0 && f(0)) || (j == 1 && f(1)) || (j == 2 && f(2)) || (j == 3 && f(3)) || (j == 4 && f(4)) || (j == 5 && f(5)) || (j == 6 && f(6)) || (j == 7 && f(7)) || (j == 8 && f(8)) || (j == 9 && f(9)) || (j == 10 && f(10)) || (j == 11 && f(11)) || (j == 12 && f(12)) || (j == 13 && f(13)) || (j == 14 && f(14)) || (j == 15 && f(15))) == f(2)); }
    else if j == 3 { assert(((j == 0 && f(0)) || (j == 1 && f(1)) || (j == 2 && f(2)) || (j == 3 && f(3)) || (j == 4 && f(4)) || (j == 5 && f(5)) || (j == 6 && f(6)) || (j == 7 && f(7)) || (j == 8 && f(8)) || (j == 9 && f(9)) || (j == 10 && f(10)) || (j == 11 && f(11)) || (j == 12 && f(12)) || (j == 13 && f(13)) || (j == 14 && f(14)) || (j == 15 && f(15))) == f(3)); }
    else if j == 4 { assert(((j == 0 && f(0)) || (j == 1 && f(1)) || (j == 2 && f(2)) || (j == 3 && f(3)) || (j == 4 && f(4)) || (j == 5 && f(5)) || (j == 6 && f(6)) || (j == 7 && f(7)) || (j == 8 && f(8)) || (j == 9 && f(9)) || (j == 10 && f(10)) || (j == 11 && f(11)) || (j == 12 && f(12)) || (j == 13 && f(13)) || (j == 14 && f(14)) || (j == 15 && f(15))) == f(4)); }
    else if j == 5 { assert(((j == 0 && f(0)) || (j == 1 && f(1)) || (j == 2 && f(2)) || (j == 3 && f(3)) || (j == 4 && f(4)) || (j == 5 && f(5)) || (j == 6 && f(6)) || (j == 7 && f(7)) || (j == 8 && f(8)) || (j == 9 && f(9)) || (j == 10 && f(10)) || (j == 11 && f(11)) || (j == 12 && f(12)) || (j == 13 && f(13)) || (j == 14 && f(14)) || (j == 15 && f(15))) == f(5)); }
    else if j == 6 { assert(((j == 0 && f(0)) || (j == 1 && f(1)) || (j == 2 && f(2)) || (j == 3 && f(3)) || (j == 4 && f(4)) || (j == 5 && f(5)) || (j == 6 && f(6)) || (j == 7 && f(7)) || (j == 8 && f(8)) || (j == 9 && f(9)) || (j == 10 && f(10)) || (j == 11 && f(11)) || (j == 12 && f(12)) || (j == 13 && f(13)) || (j == 14 && f(14)) || (j == 15 && f(15))) == f(6)); }
    else if j == 7 { assert(((j == 0 && f(0)) || (j == 1 && f(1)) || (j == 2 && f(2)) || (j == 3 && f(3)) || (j == 4 && f(4)) || (j == 5 && f(5)) || (j == 6 && f(6)) || (j == 7 && f(7)) || (j == 8 && f(8)) || (j == 9 && f(9)) || (j == 10 && f(10)) || (j == 11 && f(11)) || (j == 12 && f(12)) || (j == 13 && f(13)) || (j == 14 && f(14)) || (j == 15 && f(15))) == f(7)); }
    else if j == 8 { assert(((j == 0 && f(0)) || (j == 1 && f(1)) || (j == 2 && f(2)) || (j == 3 && f(3)) || (j == 4 && f(4)) || (j == 5 && f(5)) || (j == 6 && f(6)) || (j == 7 && f(7)) || (j == 8 && f(8)) || (j == 9 && f(9)) || (j == 10 && f(10)) || (j == 11 && f(11)) || (j == 12 && f(12)) || (j == 13 && f(13)) || (j == 14 && f(14)) || (j == 15 && f(15))) == f(8)); }
    else if j == 9 { assert(((j == 0 && f(0)) || (j == 1 && f(1)) || (j == 2 && f(2)) || (j == 3 && f(3)) || (j == 4 && f(4)) || (j == 5 && f(5)) || (j == 6 && f(6)) || (j == 7 && f(7)) || (j == 8 && f(8)) || (j == 9 && f(9)) || (j == 10 && f(10)) || (j == 11 && f(11)) || (j == 12 && f(12)) || (j == 13 && f(13)) || (j == 14 && f(14)) || (j == 15 && f(15))) == f(9)); }
    else if j == 10 { assert(((j == 0 && f(0)) || (j == 1 && f(1)) || (j == 2 && f(2)) || (j == 3 && f(3)) || (j == 4 && f(4)) || (j == 5 && f(5)) || (j == 6 && f(6)) || (j == 7 && f(7)) || (j == 8 && f(8)) || (j == 9 && f(9)) || (j == 10 && f(10)) || (j == 11 && f(11)) || (j == 12 && f(12)) || (j == 13 && f(13)) || (j == 14 && f(14)) || (j == 15 && f(15))) == f(10)); }
    else if j == 11 { assert(((j == 0 && f(0)) || (j == 1 && f(1)) || (j == 2 && f(2)) || (j == 3 && f(3)) || (j == 4 && f(4)) || (j == 5 && f(5)) || (j == 6 && f(6)) || (j == 7 && f(7)) || (j == 8 && f(8)) || (j == 9 && f(9)) || (j == 10 && f(10)) || (j == 11 && f(11)) || (j == 12 && f(12)) || (j == 13 && f(13)) || (j == 14 && f(14)) || (j == 15 && f(15))) == f(11)); }
    else if j == 12 { assert(((j == 0 && f(0)) || (j == 1 && f(1)) || (j == 2 && f(2)) || (j == 3 && f(3)) || (j == 4 && f(4)) || (j == 5 && f(5)) || (j == 6 && f(6)) || (j == 7 && f(7)) || (j == 8 && f(8)) || (j == 9 && f(9)) || (j == 10 && f(10)) || (j == 11 && f(11)) || (j == 12 && f(12)) || (j == 13 && f(13)) || (j == 14 && f(14)) || (j == 15 && f(15))) == f(12)); }
    else if j == 13 { assert(((j == 0 && f(0)) || (j == 1 && f(1)) || (j == 2 && f(2)) || (j == 3 && f(3)) || (j == 4 && f(4)) || (j == 5 && f(5)) || (j == 6 && f(6)) || (j == 7 && f(7)) || (j == 8 && f(8)) || (j == 9 && f(9)) || (j == 10 && f(10)) || (j == 11 && f(11)) || (j == 12 && f(12)) || (j == 13 && f(13)) || (j == 14 && f(14)) || (j == 15 && f(15))) == f(13)); }
    else if j == 14 { assert(((j == 0 && f(0)) || (j == 1 && f(1)) || (j == 2 && f(2)) || (j == 3 && f(3)) || (j == 4 && f(4)) || (j == 5 && f(5)) || (j == 6 && f(6)) || (j == 7 && f(7)) || (j == 8 && f(8)) || (j == 9 && f(9)) || (j == 10 && f(10)) || (j == 11 && f(11)) || (j == 12 && f(12)) || (j == 13 && f(13)) || (j == 14 && f(14)) || (j == 15 && f(15))) == f(14)); }
    else if j == 15 { assert(((j == 0 && f(0)) || (j == 1 && f(1)) || (j == 2 && f(2)) || (j == 3 && f(3)) || (j == 4 && f(4)) || (j == 5 && f(5)) || (j == 6 && f(6)) || (j == 7 && f(7)) || (j == 8 && f(8)) || (j == 9 && f(9)) || (j == 10 && f(10)) || (j == 11 && f(11)) || (j == 12 && f(12)) || (j == 13 && f(13)) || (j == 14 && f(14)) || (j == 15 && f(15))) == f(15)); }
}

proof fn assert_bit_assoc(c0: u16, c1: u16, c2: u16, c3: u16, c4: u16, c5: u16, c6: u16, c7: u16, c8: u16, c9: u16, c10: u16, c11: u16, c12: u16, c13: u16, c14: u16, c15: u16)
    ensures (c0 | c1 | c2 | c3 | c4 | c5 | c6 | c7 | c8 | c9 | c10 | c11 | c12 | c13 | c14 | c15) == ((c0 | c1 | c2 | c3) | (c4 | c5 | c6 | c7) | (c8 | c9 | c10 | c11) | (c12 | c13 | c14 | c15)),
{
    assert((c0 | c1 | c2 | c3 | c4 | c5 | c6 | c7 | c8 | c9 | c10 | c11 | c12 | c13 | c14 | c15) == ((c0 | c1 | c2 | c3) | (c4 | c5 | c6 | c7) | (c8 | c9 | c10 | c11) | (c12 | c13 | c14 | c15))) by (bit_vector);
}

#[verifier::spinoff_prover]
pub proof fn lemma_bit16_mk16(f: spec_fn(int) -> bool, j: int)
    requires 0 <= j < 16,
    ensures bit16(mk16(f), j) == f(j),
{
    lemma_bit16_g0(f(0), f(1), f(2), f(3), j);
    lemma_bit16_g1(f(4), f(5), f(6), f(7), j);
    lemma_bit16_g2(f(8), f(9), f(10), f(11), j);
    lemma_bit16_g3(f(12), f(13), f(14), f(15), j);
    let g0 = on16(f(0), 0) | on16(f(1), 1) | on16(f(2), 2) | on16(f(3), 3);
    let g1 = on16(f(4), 4) | on16(f(5), 5) | on16(f(6), 6) | on16(f(7), 7);
    let g2 = on16(f(8), 8) | on16(f(9), 9) | on16(f(10), 10) | on16(f(11), 11);
    let g3 = on16(f(12), 12) | on16(f(13), 13) | on16(f(14), 14) | on16(f(15), 15);
    lemma_bit16_or(g0, g1, j);
    lemma_bit16_or(g0 | g1, g2, j);
    lemma_bit16_or(g0 | g1 | g2, g3, j);
    assert_bit_assoc(
        on16(f(0), 0), on16(f(1), 1), on16(f(2), 2), on16(f(3), 3), on16(f(4), 4), on16(f(5), 5), on16(f(6), 6), on16(f(7), 7), on16(f(8), 8), on16(f(9), 9), on16(f(10), 10), on16(f(11), 11), on16(f(12), 12), on16(f(13), 13), on16(f(14), 14), on16(f(15), 15));
    assert(mk16(f) == g0 | g1 | g2 | g3);
    lemma_pick(f, j);
}

/// Lane `j` of `a | b`.
pub proof fn lemma_bit16_or(a: u16, b: u16, j: int)
    requires 0 <= j < 16,
    ensures bit16(a | b, j) == (bit16(a, j) || bit16(b, j)),
{
    let k = j as u16;
    assert(k < 16 ==> ((((a | b) >> k) & 1u16 == 1u16) == (((a >> k) & 1u16 == 1u16) || ((b >> k) & 1u16 == 1u16)))) by (bit_vector);
}

// ---- bitwise operations ----

/// Byte `j` of `x`, as a shift.
pub proof fn lemma_byte_sh(x: u128, j: int)
    requires 0 <= j < 16,
    ensures byte_of(x as int, j) == (((x >> ((8 * j) as u128)) & 0xffu128) as u8),
{
    lemma_p2(j as nat);
    vstd::bits::lemma_u128_shr_is_div(x, (8 * j) as u128);
    let v = x >> ((8 * j) as u128);
    assert(v & 0xffu128 == v % 256u128) by (bit_vector);
    assert(pow2((8 * j) as nat) == pow256(j as nat));
}

pub proof fn lemma_byte_xor(d: u128, s: u128, j: int)
    requires 0 <= j < 16,
    ensures byte_of((d ^ s) as int, j) == (byte_of(d as int, j) ^ byte_of(s as int, j)),
{
    lemma_byte_sh(d, j);
    lemma_byte_sh(s, j);
    lemma_byte_sh(d ^ s, j);
    let k = (8 * j) as u128;
    assert(k < 128 ==> ((((d ^ s) >> k) & 0xffu128) as u8) == ((((d >> k) & 0xffu128) as u8) ^ (((s >> k) & 0xffu128) as u8))) by (bit_vector);
}

pub proof fn lemma_byte_and(d: u128, s: u128, j: int)
    requires 0 <= j < 16,
    ensures byte_of((d & s) as int, j) == (byte_of(d as int, j) & byte_of(s as int, j)),
{
    lemma_byte_sh(d, j);
    lemma_byte_sh(s, j);
    lemma_byte_sh(d & s, j);
    let k = (8 * j) as u128;
    assert(k < 128 ==> ((((d & s) >> k) & 0xffu128) as u8) == ((((d >> k) & 0xffu128) as u8) & (((s >> k) & 0xffu128) as u8))) by (bit_vector);
}

pub proof fn lemma_byte_or(d: u128, s: u128, j: int)
    requires 0 <= j < 16,
    ensures byte_of((d | s) as int, j) == (byte_of(d as int, j) | byte_of(s as int, j)),
{
    lemma_byte_sh(d, j);
    lemma_byte_sh(s, j);
    lemma_byte_sh(d | s, j);
    let k = (8 * j) as u128;
    assert(k < 128 ==> ((((d | s) >> k) & 0xffu128) as u8) == ((((d >> k) & 0xffu128) as u8) | (((s >> k) & 0xffu128) as u8))) by (bit_vector);
}

pub proof fn lemma_byte_andn(d: u128, s: u128, j: int)
    requires 0 <= j < 16,
    ensures byte_of(((!d) & s) as int, j) == ((!byte_of(d as int, j)) & byte_of(s as int, j)),
{
    lemma_byte_sh(d, j);
    lemma_byte_sh(s, j);
    lemma_byte_sh((!d) & s, j);
    let k = (8 * j) as u128;
    assert(k < 128 ==> (((((!d) & s) >> k) & 0xffu128) as u8) == ((!(((d >> k) & 0xffu128) as u8)) & (((s >> k) & 0xffu128) as u8))) by (bit_vector);
}

/// The bytes `dm | sm` leaves public are the bytes of both operands.
pub proof fn lemma_pub_or(dm: u16, sm: u16, d1: u128, d2: u128, s1: u128, s2: u128, j: int)
    requires 0 <= j < 16, lanes16_eq(dm, d1, d2), lanes16_eq(sm, s1, s2), !bit16(dm | sm, j),
    ensures byte_of(d1 as int, j) == byte_of(d2 as int, j), byte_of(s1 as int, j) == byte_of(s2 as int, j),
{
    lemma_bit16_or(dm, sm, j);
}

/// The bitwise operations' results.
pub open spec fn bit_val(op: Sse, d: u128, s: u128) -> u128 {
    match op { Sse::Pand => d & s, Sse::Pandn => (!d) & s, Sse::Por => d | s, _ => d ^ s }
}

pub open spec fn byte_bit(op: Sse, x: u8, y: u8) -> u8 {
    match op { Sse::Pand => x & y, Sse::Pandn => (!x) & y, Sse::Por => x | y, _ => x ^ y }
}

proof fn lemma_byte_bit(op: Sse, d: u128, s: u128, j: int)
    requires 0 <= j < 16,
    ensures byte_of(bit_val(op, d, s) as int, j) == byte_bit(op, byte_of(d as int, j), byte_of(s as int, j)),
{
    match op {
        Sse::Pand => lemma_byte_and(d, s, j),
        Sse::Pandn => lemma_byte_andn(d, s, j),
        Sse::Por => lemma_byte_or(d, s, j),
        _ => lemma_byte_xor(d, s, j),
    }
}

/// PXOR/XORPS/XORPD, PAND, PANDN, POR.
#[verifier::spinoff_prover]
pub proof fn lemma_ops_bit(op: Sse, d1: u128, d2: u128, s1: u128, s2: u128, dm: u16, sm: u16, imm: u8, same: bool)
    requires lanes16_eq(dm, d1, d2), lanes16_eq(sm, s1, s2), sse_mask(op, dm, sm, imm, same) is Some,
        same ==> (d1 == s1 && d2 == s2 && dm == sm),
        op is Pxor || op is Xorps || op is Xorpd || op is Pand || op is Pandn || op is Por,
    ensures sse_val(op, d1, s1, imm) == Some(bit_val(op, d1, s1)), sse_val(op, d2, s2, imm) == Some(bit_val(op, d2, s2)),
        lanes16_eq(sse_mask(op, dm, sm, imm, same)->Some_0, bit_val(op, d1, s1), bit_val(op, d2, s2)),
{
    assert forall|j: int| #![trigger byte_of(bit_val(op, d1, s1) as int, j)] 0 <= j < 16
        && !bit16(sse_mask(op, dm, sm, imm, same)->Some_0, j)
        implies byte_of(bit_val(op, d1, s1) as int, j) == byte_of(bit_val(op, d2, s2) as int, j) by {
        if same && (op is Pxor || op is Xorps || op is Xorpd) {
            assert((d1 ^ s1) == 0u128 && (d2 ^ s2) == 0u128) by (bit_vector) requires d1 == s1, d2 == s2;
        } else {
            lemma_pub_or(dm, sm, d1, d2, s1, s2, j);
            lemma_byte_bit(op, d1, s1, j);
            lemma_byte_bit(op, d2, s2, j);
        }
    }
}


// ---- element and lane facts ----

/// Lane `j` of `elem16(m, b)`: some lane of its `b`-byte block is secret in `m`.
pub proof fn lemma_elem16(m: u16, b: int, j: int)
    requires 0 <= j < 16, b > 0,
    ensures bit16(elem16(m, b), j) == exists|k: int| (j / b) * b <= k < (j / b) * b + b && #[trigger] bit16(m, k),
{
    lemma_bit16_mk16(|j: int| exists|k: int| (j / b) * b <= k < (j / b) * b + b && #[trigger] bit16(m, k), j);
}

/// Block arithmetic: byte `m` of block `k` of `b`-byte blocks.
pub proof fn lemma_blk(k: int, m: int, b: int)
    requires 0 <= m < b,
    ensures (k * b + m) / b == k, (k * b + m) % b == m,
{
    assert(k * b == b * k) by (nonlinear_arith);
    lemma_div_multiples_vanish_fancy(k, m, b);
    lemma_mod_multiples_vanish(k, m, b);
    lemma_small_mod(m as nat, b as nat);
}

/// A byte of a lane outside the secret blocks of `elem16(M, eb)`: the whole lane is public.
pub proof fn lemma_lane_pub(mm: u16, dm: u16, d1: u128, d2: u128, eb: nat, k: nat, m: nat)
    requires 1 <= eb, m < eb, (k + 1) * eb <= 16, lanes16_eq(dm, d1, d2),
        forall|j: int| 0 <= j < 16 && bit16(dm, j) ==> #[trigger] bit16(mm, j),
        !bit16(elem16(mm, eb as int), (k * eb + m) as int),
    ensures lane(d1, 8 * eb, k) == lane(d2, 8 * eb, k),
{
    assert((k + 1) * eb == k * eb + eb) by (nonlinear_arith);
    lemma_blk(k as int, m as int, eb as int);
    lemma_elem16(mm, eb as int, (k * eb + m) as int);
    assert forall|i: nat| i < eb implies #[trigger] byte_of(d1 as int, (k * eb + i) as int) == byte_of(d2 as int, (k * eb + i) as int) by {
        let kk = (k * eb + i) as int;
        assert((k * eb) as int <= kk < (k * eb) as int + eb);
        assert(!bit16(mm, kk));
        assert(!bit16(dm, kk));
    }
    lemma_lane_eq(d1, d2, eb, k);
}

/// PCMPEQB.
#[verifier::spinoff_prover]
pub proof fn lemma_pcmpeqb(d1: u128, d2: u128, s1: u128, s2: u128, dm: u16, sm: u16, imm: u8, same: bool)
    requires lanes16_eq(dm, d1, d2), lanes16_eq(sm, s1, s2), same ==> (d1 == s1 && d2 == s2),
    ensures sse_val(Sse::Pcmpeqb, d1, s1, imm) is Some, sse_val(Sse::Pcmpeqb, d2, s2, imm) is Some,
        lanes16_eq(if same { 0u16 } else { dm | sm }, sse_val(Sse::Pcmpeqb, d1, s1, imm)->Some_0, sse_val(Sse::Pcmpeqb, d2, s2, imm)->Some_0),
{
    let f1 = |j: nat| if lane(d1, 8, j) == lane(s1, 8, j) { 255 } else { 0 };
    let f2 = |j: nat| if lane(d2, 8, j) == lane(s2, 8, j) { 255 } else { 0 };
    let mk = if same { 0u16 } else { dm | sm };
    assert forall|k: nat, m: nat| #![trigger byte_of(f1(k) as int, m as int)] k < 16 && m < 1 && !bit16(mk, (k * 1 + m) as int)
        implies byte_of(f1(k) as int, m as int) == byte_of(f2(k) as int, m as int) by {
        if !same {
            lemma_pub_or(dm, sm, d1, d2, s1, s2, k as int);
            lemma_lane_eq(d1, d2, 1, k);
            lemma_lane_eq(s1, s2, 1, k);
        }
    }
    lemma_pack_pub(1, 8, 16, f1, f2, mk);
}

/// PCMPEQD.
#[verifier::spinoff_prover]
pub proof fn lemma_pcmpeqd(d1: u128, d2: u128, s1: u128, s2: u128, dm: u16, sm: u16, imm: u8, same: bool)
    requires lanes16_eq(dm, d1, d2), lanes16_eq(sm, s1, s2), same ==> (d1 == s1 && d2 == s2),
    ensures sse_val(Sse::Pcmpeqd, d1, s1, imm) is Some, sse_val(Sse::Pcmpeqd, d2, s2, imm) is Some,
        lanes16_eq(if same { 0u16 } else { elem16(dm | sm, 4) }, sse_val(Sse::Pcmpeqd, d1, s1, imm)->Some_0,
            sse_val(Sse::Pcmpeqd, d2, s2, imm)->Some_0),
{
    let f1 = |j: nat| if lane(d1, 32, j) == lane(s1, 32, j) { 0xffff_ffff } else { 0 };
    let f2 = |j: nat| if lane(d2, 32, j) == lane(s2, 32, j) { 0xffff_ffff } else { 0 };
    let mm = dm | sm;
    let mk = if same { 0u16 } else { elem16(mm, 4) };
    assert forall|j: int| 0 <= j < 16 && bit16(dm, j) implies #[trigger] bit16(mm, j) by { lemma_bit16_or(dm, sm, j); }
    assert forall|j: int| 0 <= j < 16 && bit16(sm, j) implies #[trigger] bit16(mm, j) by { lemma_bit16_or(dm, sm, j); }
    assert forall|k: nat, m: nat| #![trigger byte_of(f1(k) as int, m as int)] k < 4 && m < 4 && !bit16(mk, (k * 4 + m) as int)
        implies byte_of(f1(k) as int, m as int) == byte_of(f2(k) as int, m as int) by {
        if !same {
            lemma_lane_pub(mm, dm, d1, d2, 4, k, m);
            lemma_lane_pub(mm, sm, s1, s2, 4, k, m);
        }
    }
    lemma_pack_pub(4, 32, 4, f1, f2, mk);
}

/// PCMPGTB.
#[verifier::spinoff_prover]
pub proof fn lemma_pcmpgtb(d1: u128, d2: u128, s1: u128, s2: u128, dm: u16, sm: u16, imm: u8)
    requires lanes16_eq(dm, d1, d2), lanes16_eq(sm, s1, s2),
    ensures sse_val(Sse::Pcmpgtb, d1, s1, imm) is Some, sse_val(Sse::Pcmpgtb, d2, s2, imm) is Some,
        lanes16_eq(dm | sm, sse_val(Sse::Pcmpgtb, d1, s1, imm)->Some_0, sse_val(Sse::Pcmpgtb, d2, s2, imm)->Some_0),
{
    let f1 = |j: nat| if sxn(8, lane(d1, 8, j)) > sxn(8, lane(s1, 8, j)) { 255 } else { 0 };
    let f2 = |j: nat| if sxn(8, lane(d2, 8, j)) > sxn(8, lane(s2, 8, j)) { 255 } else { 0 };
    assert forall|k: nat, m: nat| #![trigger byte_of(f1(k) as int, m as int)] k < 16 && m < 1 && !bit16(dm | sm, (k * 1 + m) as int)
        implies byte_of(f1(k) as int, m as int) == byte_of(f2(k) as int, m as int) by {
        lemma_pub_or(dm, sm, d1, d2, s1, s2, k as int);
        lemma_lane_eq(d1, d2, 1, k);
        lemma_lane_eq(s1, s2, 1, k);
    }
    lemma_pack_pub(1, 8, 16, f1, f2, dm | sm);
}

/// PADDB.
#[verifier::spinoff_prover]
pub proof fn lemma_paddb(d1: u128, d2: u128, s1: u128, s2: u128, dm: u16, sm: u16, imm: u8)
    requires lanes16_eq(dm, d1, d2), lanes16_eq(sm, s1, s2),
    ensures sse_val(Sse::Paddb, d1, s1, imm) is Some, sse_val(Sse::Paddb, d2, s2, imm) is Some,
        lanes16_eq(dm | sm, sse_val(Sse::Paddb, d1, s1, imm)->Some_0, sse_val(Sse::Paddb, d2, s2, imm)->Some_0),
{
    let f1 = |j: nat| lane(d1, 8, j) + lane(s1, 8, j);
    let f2 = |j: nat| lane(d2, 8, j) + lane(s2, 8, j);
    assert forall|k: nat, m: nat| #![trigger byte_of(f1(k) as int, m as int)] k < 16 && m < 1 && !bit16(dm | sm, (k * 1 + m) as int)
        implies byte_of(f1(k) as int, m as int) == byte_of(f2(k) as int, m as int) by {
        lemma_pub_or(dm, sm, d1, d2, s1, s2, k as int);
        lemma_lane_eq(d1, d2, 1, k);
        lemma_lane_eq(s1, s2, 1, k);
    }
    lemma_pack_pub(1, 8, 16, f1, f2, dm | sm);
}

/// PADDQ.
#[verifier::spinoff_prover]
pub proof fn lemma_paddq(d1: u128, d2: u128, s1: u128, s2: u128, dm: u16, sm: u16, imm: u8)
    requires lanes16_eq(dm, d1, d2), lanes16_eq(sm, s1, s2),
    ensures sse_val(Sse::Paddq, d1, s1, imm) is Some, sse_val(Sse::Paddq, d2, s2, imm) is Some,
        lanes16_eq(elem16(dm | sm, 8), sse_val(Sse::Paddq, d1, s1, imm)->Some_0, sse_val(Sse::Paddq, d2, s2, imm)->Some_0),
{
    let f1 = |j: nat| lane(d1, 64, j) + lane(s1, 64, j);
    let f2 = |j: nat| lane(d2, 64, j) + lane(s2, 64, j);
    let mm = dm | sm;
    assert forall|j: int| 0 <= j < 16 && bit16(dm, j) implies #[trigger] bit16(mm, j) by { lemma_bit16_or(dm, sm, j); }
    assert forall|j: int| 0 <= j < 16 && bit16(sm, j) implies #[trigger] bit16(mm, j) by { lemma_bit16_or(dm, sm, j); }
    assert forall|k: nat, m: nat| #![trigger byte_of(f1(k) as int, m as int)] k < 2 && m < 8 && !bit16(elem16(mm, 8), (k * 8 + m) as int)
        implies byte_of(f1(k) as int, m as int) == byte_of(f2(k) as int, m as int) by {
        lemma_lane_pub(mm, dm, d1, d2, 8, k, m);
        lemma_lane_pub(mm, sm, s1, s2, 8, k, m);
    }
    lemma_pack_pub(8, 64, 2, f1, f2, elem16(mm, 8));
}

/// PACKUSWB.
#[verifier::spinoff_prover]
pub proof fn lemma_packuswb(d1: u128, d2: u128, s1: u128, s2: u128, dm: u16, sm: u16, imm: u8)
    requires lanes16_eq(dm, d1, d2), lanes16_eq(sm, s1, s2),
    ensures sse_val(Sse::Packuswb, d1, s1, imm) is Some, sse_val(Sse::Packuswb, d2, s2, imm) is Some,
        lanes16_eq(sse_mask(Sse::Packuswb, dm, sm, imm, false)->Some_0, sse_val(Sse::Packuswb, d1, s1, imm)->Some_0,
            sse_val(Sse::Packuswb, d2, s2, imm)->Some_0),
{
    let f1 = |j: nat| if j < 8 { usat8(sxn(16, lane(d1, 16, j))) } else { usat8(sxn(16, lane(s1, 16, (j - 8) as nat))) };
    let f2 = |j: nat| if j < 8 { usat8(sxn(16, lane(d2, 16, j))) } else { usat8(sxn(16, lane(s2, 16, (j - 8) as nat))) };
    let mk = sse_mask(Sse::Packuswb, dm, sm, 0, false)->Some_0;
    assert forall|k: nat, m: nat| #![trigger byte_of(f1(k) as int, m as int)] k < 16 && m < 1 && !bit16(mk, (k * 1 + m) as int)
        implies byte_of(f1(k) as int, m as int) == byte_of(f2(k) as int, m as int) by {
        lemma_bit16_mk16(|j: int| if j < 8 { bit16(dm, 2 * j) || bit16(dm, 2 * j + 1) }
            else { bit16(sm, 2 * (j - 8)) || bit16(sm, 2 * (j - 8) + 1) }, k as int);
        if k < 8 {
            assert forall|i: nat| i < 2 implies #[trigger] byte_of(d1 as int, (k * 2 + i) as int) == byte_of(d2 as int, (k * 2 + i) as int) by {}
            lemma_lane_eq(d1, d2, 2, k);
        } else {
            let k8 = (k - 8) as nat;
            assert forall|i: nat| i < 2 implies #[trigger] byte_of(s1 as int, (k8 * 2 + i) as int) == byte_of(s2 as int, (k8 * 2 + i) as int) by {}
            lemma_lane_eq(s1, s2, 2, k8);
        }
    }
    lemma_pack_pub(1, 8, 16, f1, f2, mk);
}

/// A 2-bit selector.
pub proof fn lemma_sel_lt(imm: u8, j: nat)
    ensures sel(imm, j) < 4,
{
    vstd::arithmetic::power2::lemma_pow2_pos(2 * j);
}

/// PSHUFD.
#[verifier::spinoff_prover]
pub proof fn lemma_pshufd(d1: u128, d2: u128, s1: u128, s2: u128, dm: u16, sm: u16, imm: u8)
    requires lanes16_eq(dm, d1, d2), lanes16_eq(sm, s1, s2),
    ensures sse_val(Sse::Pshufd, d1, s1, imm) is Some, sse_val(Sse::Pshufd, d2, s2, imm) is Some,
        lanes16_eq(sse_mask(Sse::Pshufd, dm, sm, imm, false)->Some_0, sse_val(Sse::Pshufd, d1, s1, imm)->Some_0,
            sse_val(Sse::Pshufd, d2, s2, imm)->Some_0),
{
    let f1 = |j: nat| lane(s1, 32, sel(imm, j));
    let f2 = |j: nat| lane(s2, 32, sel(imm, j));
    let mk = sse_mask(Sse::Pshufd, dm, sm, imm, false)->Some_0;
    assert forall|k: nat, m: nat| #![trigger byte_of(f1(k) as int, m as int)] k < 4 && m < 4 && !bit16(mk, (k * 4 + m) as int)
        implies byte_of(f1(k) as int, m as int) == byte_of(f2(k) as int, m as int) by {
        let lj = (k * 4 + m) as int;
        lemma_bit16_mk16(|j: int| bit16(sm, 4 * sel(imm, (j / 4) as nat) as int + j % 4), lj);
        lemma_blk(k as int, m as int, 4);
        lemma_sel_lt(imm, k);
        let q = sel(imm, k);
        lemma_lane_byte(s1, 4, q, m);
        lemma_lane_byte(s2, 4, q, m);
        assert(0 <= q * 4 + m < 16);
    }
    lemma_pack_pub(4, 32, 4, f1, f2, mk);
}

/// PSHUFLW.
#[verifier::spinoff_prover]
pub proof fn lemma_pshuflw(d1: u128, d2: u128, s1: u128, s2: u128, dm: u16, sm: u16, imm: u8)
    requires lanes16_eq(dm, d1, d2), lanes16_eq(sm, s1, s2),
    ensures sse_val(Sse::Pshuflw, d1, s1, imm) is Some, sse_val(Sse::Pshuflw, d2, s2, imm) is Some,
        lanes16_eq(sse_mask(Sse::Pshuflw, dm, sm, imm, false)->Some_0, sse_val(Sse::Pshuflw, d1, s1, imm)->Some_0,
            sse_val(Sse::Pshuflw, d2, s2, imm)->Some_0),
{
    let f1 = |j: nat| if j < 4 { lane(s1, 16, sel(imm, j)) } else { lane(s1, 16, j) };
    let f2 = |j: nat| if j < 4 { lane(s2, 16, sel(imm, j)) } else { lane(s2, 16, j) };
    let mk = sse_mask(Sse::Pshuflw, dm, sm, imm, false)->Some_0;
    assert forall|k: nat, m: nat| #![trigger byte_of(f1(k) as int, m as int)] k < 8 && m < 2 && !bit16(mk, (k * 2 + m) as int)
        implies byte_of(f1(k) as int, m as int) == byte_of(f2(k) as int, m as int) by {
        let lj = (k * 2 + m) as int;
        lemma_bit16_mk16(|j: int| if j < 8 { bit16(sm, 2 * sel(imm, (j / 2) as nat) as int + j % 2) } else { bit16(sm, j) }, lj);
        lemma_blk(k as int, m as int, 2);
        lemma_sel_lt(imm, k);
        if k < 4 {
            let q = sel(imm, k);
            lemma_lane_byte(s1, 2, q, m);
            lemma_lane_byte(s2, 2, q, m);
        } else {
            lemma_lane_byte(s1, 2, k, m);
            lemma_lane_byte(s2, 2, k, m);
        }
    }
    lemma_pack_pub(2, 16, 8, f1, f2, mk);
}

/// PSHUFHW.
#[verifier::spinoff_prover]
pub proof fn lemma_pshufhw(d1: u128, d2: u128, s1: u128, s2: u128, dm: u16, sm: u16, imm: u8)
    requires lanes16_eq(dm, d1, d2), lanes16_eq(sm, s1, s2),
    ensures sse_val(Sse::Pshufhw, d1, s1, imm) is Some, sse_val(Sse::Pshufhw, d2, s2, imm) is Some,
        lanes16_eq(sse_mask(Sse::Pshufhw, dm, sm, imm, false)->Some_0, sse_val(Sse::Pshufhw, d1, s1, imm)->Some_0,
            sse_val(Sse::Pshufhw, d2, s2, imm)->Some_0),
{
    let f1 = |j: nat| if j >= 4 { lane(s1, 16, 4 + sel(imm, (j - 4) as nat)) } else { lane(s1, 16, j) };
    let f2 = |j: nat| if j >= 4 { lane(s2, 16, 4 + sel(imm, (j - 4) as nat)) } else { lane(s2, 16, j) };
    let mk = sse_mask(Sse::Pshufhw, dm, sm, imm, false)->Some_0;
    assert forall|k: nat, m: nat| #![trigger byte_of(f1(k) as int, m as int)] k < 8 && m < 2 && !bit16(mk, (k * 2 + m) as int)
        implies byte_of(f1(k) as int, m as int) == byte_of(f2(k) as int, m as int) by {
        let lj = (k * 2 + m) as int;
        lemma_bit16_mk16(|j: int| if j >= 8 { bit16(sm, 8 + 2 * sel(imm, ((j - 8) / 2) as nat) as int + j % 2) } else { bit16(sm, j) }, lj);
        lemma_blk(k as int, m as int, 2);
        if k >= 4 {
            let k4 = (k - 4) as nat;
            assert(lj - 8 == (k4 * 2 + m) as int);
            lemma_blk(k4 as int, m as int, 2);
            lemma_sel_lt(imm, k4);
            let q = 4 + sel(imm, k4);
            lemma_lane_byte(s1, 2, q, m);
            lemma_lane_byte(s2, 2, q, m);
            assert((8 + 2 * sel(imm, k4) + m) == q * 2 + m);
        } else {
            lemma_lane_byte(s1, 2, k, m);
            lemma_lane_byte(s2, 2, k, m);
        }
    }
    lemma_pack_pub(2, 16, 8, f1, f2, mk);
}

// ---- unpack ----

pub proof fn lemma_half(eb: nat)
    requires eb == 1 || eb == 2 || eb == 4 || eb == 8,
    ensures (128nat / (8 * eb)) * eb == 16, (128nat / (8 * eb)) / 2 == 8nat / eb, (128nat / (8 * eb)) % 2 == 0,
{
    if eb == 1 { assert(128nat / 8 == 16) by (compute); } else if eb == 2 { assert(128nat / 16 == 8) by (compute); }
    else if eb == 4 { assert(128nat / 32 == 4) by (compute); } else { assert(128nat / 64 == 2) by (compute); }
}

pub proof fn lemma_unpack_mask(hi: bool, eb: int, dm: u16, sm: u16, lj: int)
    requires 0 <= lj < 16,
    ensures bit16(unpack16(hi, eb, dm, sm), lj) == ({
        let j = lj / eb;
        let k = j / 2 + if hi { 8int / eb } else { 0int };
        if j % 2 == 0 { bit16(dm, k * eb + lj % eb) } else { bit16(sm, k * eb + lj % eb) }
    }),
{
    lemma_bit16_mk16(|lj: int| {
        let j = lj / eb;
        let k = j / 2 + if hi { 8int / eb } else { 0int };
        if j % 2 == 0 { bit16(dm, k * eb + lj % eb) } else { bit16(sm, k * eb + lj % eb) }
    }, lj);
}

/// The lane function of PUNPCK on `eb`-byte lanes: even slots from `d`, odd from `s`.
pub open spec fn unpack_f(hi: bool, eb: nat, d: u128, s: u128) -> spec_fn(nat) -> nat {
    |j: nat| {
        let k = j / 2 + if hi { (128nat / (8 * eb)) / 2 } else { 0 };
        if j % 2 == 0 { lane(d, 8 * eb, k) } else { lane(s, 8 * eb, k) }
    }
}

/// One byte of one lane: the minimal-requires step of `lemma_unpack`.
#[verifier::spinoff_prover]
pub proof fn lemma_unpack_byte(hi: bool, eb: nat, d1: u128, d2: u128, s1: u128, s2: u128, dm: u16, sm: u16, k: nat, m: nat)
    requires eb == 1 || eb == 2 || eb == 4 || eb == 8, lanes16_eq(dm, d1, d2), lanes16_eq(sm, s1, s2),
        k < 128nat / (8 * eb), m < eb, !bit16(unpack16(hi, eb as int, dm, sm), (k * eb + m) as int),
    ensures byte_of(unpack_f(hi, eb, d1, s1)(k) as int, m as int) == byte_of(unpack_f(hi, eb, d2, s2)(k) as int, m as int),
{
    lemma_half(eb);
    let n = 128nat / (8 * eb);
    let lj = (k * eb + m) as int;
    assert((k + 1) * eb <= n * eb) by (nonlinear_arith) requires k + 1 <= n, eb >= 1;
    lemma_unpack_mask(hi, eb as int, dm, sm, lj);
    lemma_blk(k as int, m as int, eb as int);
    let kk = k / 2 + if hi { n / 2 } else { 0 };
    assert(kk < n);
    assert((kk + 1) * eb <= n * eb) by (nonlinear_arith) requires kk + 1 <= n, eb >= 1;
    assert((kk + 1) * eb == kk * eb + eb) by (nonlinear_arith);
    lemma_lane_byte(d1, eb, kk, m);
    lemma_lane_byte(d2, eb, kk, m);
    lemma_lane_byte(s1, eb, kk, m);
    lemma_lane_byte(s2, eb, kk, m);
}

/// PUNPCKL*/PUNPCKH* on `eb`-byte lanes.
#[verifier::spinoff_prover]
pub proof fn lemma_unpack(hi: bool, eb: nat, d1: u128, d2: u128, s1: u128, s2: u128, dm: u16, sm: u16)
    requires eb == 1 || eb == 2 || eb == 4 || eb == 8, lanes16_eq(dm, d1, d2), lanes16_eq(sm, s1, s2),
    ensures lanes16_eq(unpack16(hi, eb as int, dm, sm), unpack(hi, 8 * eb, d1, s1), unpack(hi, 8 * eb, d2, s2)),
{
    lemma_half(eb);
    let bw = 8 * eb;
    let n = 128nat / bw;
    let f1 = unpack_f(hi, eb, d1, s1);
    let f2 = unpack_f(hi, eb, d2, s2);
    let mk = unpack16(hi, eb as int, dm, sm);
    assert forall|k: nat, m: nat| #![trigger byte_of(f1(k) as int, m as int)] k < n && m < eb && !bit16(mk, (k * eb + m) as int)
        implies byte_of(f1(k) as int, m as int) == byte_of(f2(k) as int, m as int) by {
        lemma_unpack_byte(hi, eb, d1, d2, s1, s2, dm, sm, k, m);
    }
    lemma_pack_pub(eb, bw, n, f1, f2, mk);
}

// ---- shifts by an immediate ----

/// PSSLL* by element.
#[verifier::spinoff_prover]
pub proof fn lemma_ps_sll(b: u8, d1: u128, d2: u128, dm: u16, c: nat)
    requires b == 2 || b == 4 || b == 8, lanes16_eq(dm, d1, d2),
    ensures ps_val(PsKind::Sll(b), d1, c) is Some, ps_val(PsKind::Sll(b), d2, c) is Some,
        lanes16_eq(elem16(dm, b as int), ps_val(PsKind::Sll(b), d1, c)->Some_0, ps_val(PsKind::Sll(b), d2, c)->Some_0),
{
    let eb = b as nat;
    lemma_half(eb);
    let bw = b as nat * 8;
    let n = 128nat / bw;
    assert(bw == 8 * eb);
    let f1 = |j: nat| lane(d1, b as nat * 8, j) * pow2(c);
    let f2 = |j: nat| lane(d2, b as nat * 8, j) * pow2(c);
    assert forall|k: nat, m: nat| #![trigger byte_of(f1(k) as int, m as int)] k < n && m < eb && !bit16(elem16(dm, b as int), (k * eb + m) as int)
        implies byte_of(f1(k) as int, m as int) == byte_of(f2(k) as int, m as int) by {
        assert((k + 1) * eb <= n * eb) by (nonlinear_arith) requires k + 1 <= n, eb >= 1;
        lemma_lane_pub(dm, dm, d1, d2, eb, k, m);
        assert(lane(d1, b as nat * 8, k) == lane(d2, b as nat * 8, k));
    }
    lemma_pack_pub(eb, bw, n, f1, f2, elem16(dm, b as int));
}

/// PSSRL* by element.
#[verifier::spinoff_prover]
pub proof fn lemma_ps_srl(b: u8, d1: u128, d2: u128, dm: u16, c: nat)
    requires b == 2 || b == 4 || b == 8, lanes16_eq(dm, d1, d2),
    ensures ps_val(PsKind::Srl(b), d1, c) is Some, ps_val(PsKind::Srl(b), d2, c) is Some,
        lanes16_eq(elem16(dm, b as int), ps_val(PsKind::Srl(b), d1, c)->Some_0, ps_val(PsKind::Srl(b), d2, c)->Some_0),
{
    let eb = b as nat;
    lemma_half(eb);
    let bw = b as nat * 8;
    let n = 128nat / bw;
    assert(bw == 8 * eb);
    let f1 = |j: nat| lane(d1, b as nat * 8, j) / pow2(c);
    let f2 = |j: nat| lane(d2, b as nat * 8, j) / pow2(c);
    assert forall|k: nat, m: nat| #![trigger byte_of(f1(k) as int, m as int)] k < n && m < eb && !bit16(elem16(dm, b as int), (k * eb + m) as int)
        implies byte_of(f1(k) as int, m as int) == byte_of(f2(k) as int, m as int) by {
        assert((k + 1) * eb <= n * eb) by (nonlinear_arith) requires k + 1 <= n, eb >= 1;
        lemma_lane_pub(dm, dm, d1, d2, eb, k, m);
        assert(lane(d1, b as nat * 8, k) == lane(d2, b as nat * 8, k));
    }
    lemma_pack_pub(eb, bw, n, f1, f2, elem16(dm, b as int));
}

/// PSRAW/PSRAD.
#[verifier::spinoff_prover]
pub proof fn lemma_ps_sra(b: u8, d1: u128, d2: u128, dm: u16, c: nat)
    requires b == 2 || b == 4, lanes16_eq(dm, d1, d2),
    ensures ps_val(PsKind::Sra(b), d1, c) is Some, ps_val(PsKind::Sra(b), d2, c) is Some,
        lanes16_eq(elem16(dm, b as int), ps_val(PsKind::Sra(b), d1, c)->Some_0, ps_val(PsKind::Sra(b), d2, c)->Some_0),
{
    let eb = b as nat;
    lemma_half(eb);
    let bw = b as nat * 8;
    let n = 128nat / bw;
    assert(bw == 8 * eb);
    let mm: nat = if c < bw { c } else { (bw - 1) as nat };
    let f1 = |j: nat| ((sxn(bw, lane(d1, bw, j)) / pow2(mm) as int) % pow2(bw) as int) as nat;
    let f2 = |j: nat| ((sxn(bw, lane(d2, bw, j)) / pow2(mm) as int) % pow2(bw) as int) as nat;
    assert forall|k: nat, m: nat| #![trigger byte_of(f1(k) as int, m as int)] k < n && m < eb && !bit16(elem16(dm, b as int), (k * eb + m) as int)
        implies byte_of(f1(k) as int, m as int) == byte_of(f2(k) as int, m as int) by {
        assert((k + 1) * eb <= n * eb) by (nonlinear_arith) requires k + 1 <= n, eb >= 1;
        lemma_lane_pub(dm, dm, d1, d2, eb, k, m);
    }
    lemma_pack_pub(eb, bw, n, f1, f2, elem16(dm, b as int));
}

/// A byte of `d` shifted up by `c` bytes (`PSLLDQ`).
pub proof fn lemma_byte_slldq(d: u128, c: nat, j: int)
    requires 0 <= j < 16,
    ensures ({
        let r = ((d as nat * pow2(8 * c)) % pow2(128)) as u128;
        byte_of(r as int, j) == if c <= j { byte_of(d as int, j - c) } else { 0u8 }
    }),
{
    lemma_p2(16);
    lemma_pow256_16();
    lemma_pow256_pos(16);
    let m = pow2(128);
    assert(m as int == pow256(16));
    if c >= 16 {
        lemma_p2(c);
        lemma_pow2_adds(128, (8 * c - 128) as nat);
        let q = pow2((8 * c - 128) as nat);
        assert(pow2(8 * c) == m * q);
        assert(d as nat * (m * q) == m * (d as nat * q)) by (nonlinear_arith);
        lemma_mod_multiples_vanish((d as nat * q) as int, 0, m as int);
        crate::sound_bytes::lemma_byte_zero(j);
    } else {
        lemma_p2(c);
        let x = d as int * pow256(c);
        vstd::arithmetic::div_mod::lemma_mod_bound(x, pow256(16));
        lemma_byte_trunc(x, 16, j);
        lemma_pow256_pos(c);
        lemma_byte_add(0, d as int, c, j);
        crate::sound_bytes::lemma_byte_zero(j);
        assert(0 + d as int * pow256(c) == x);
    }
}

/// A byte of `d` shifted down by `c` bytes (`PSRLDQ`).
pub proof fn lemma_byte_srldq(d: u128, c: nat, j: int)
    requires 0 <= j < 16,
    ensures ({
        let r = (d as nat / pow2(8 * c)) as u128;
        byte_of(r as int, j) == if j + c < 16 { byte_of(d as int, j + c) } else { 0u8 }
    }),
{
    lemma_p2(16);
    lemma_pow256_16();
    lemma_p2(c);
    lemma_pow256_pos(c);
    crate::sound_bytes::lemma_byte_zero(j);
    if c >= 16 {
        lemma_pow256_pos((c - 16) as nat);
        lemma_pow256_add(16, (c - 16) as nat);
        assert((d as int) < pow256(c)) by (nonlinear_arith) requires (d as int) < pow256(16), pow256(c) == pow256(16) * pow256((c - 16) as nat), pow256((c - 16) as nat) >= 1;
        assert((d as int) / pow256(c) == 0) by (nonlinear_arith) requires 0 <= (d as int) < pow256(c), pow256(c) > 0;
    } else {
        lemma_byte_div(d as int, c, j as nat);
        if j + c >= 16 {
            lemma_small_mod(d as nat, pow256(16) as nat);
            lemma_byte_trunc(d as int, 16, j + c);
        }
    }
}

/// PSLLDQ.
pub proof fn lemma_slldq(d1: u128, d2: u128, dm: u16, c: nat)
    requires lanes16_eq(dm, d1, d2),
    ensures ps_val(PsKind::Slldq, d1, c) is Some, ps_val(PsKind::Slldq, d2, c) is Some,
        lanes16_eq(ps_mask(PsKind::Slldq, dm, c as int)->Some_0, ps_val(PsKind::Slldq, d1, c)->Some_0, ps_val(PsKind::Slldq, d2, c)->Some_0),
{
    assert forall|j: int| #![trigger byte_of(ps_val(PsKind::Slldq, d1, c)->Some_0 as int, j)] 0 <= j < 16
        && !bit16(ps_mask(PsKind::Slldq, dm, c as int)->Some_0, j)
        implies byte_of(ps_val(PsKind::Slldq, d1, c)->Some_0 as int, j) == byte_of(ps_val(PsKind::Slldq, d2, c)->Some_0 as int, j) by {
        lemma_bit16_mk16(|j: int| c as int <= j && bit16(dm, j - c), j);
        lemma_byte_slldq(d1, c, j);
        lemma_byte_slldq(d2, c, j);
    }
}

/// PSRLDQ.
pub proof fn lemma_srldq(d1: u128, d2: u128, dm: u16, c: nat)
    requires lanes16_eq(dm, d1, d2),
    ensures ps_val(PsKind::Srldq, d1, c) is Some, ps_val(PsKind::Srldq, d2, c) is Some,
        lanes16_eq(ps_mask(PsKind::Srldq, dm, c as int)->Some_0, ps_val(PsKind::Srldq, d1, c)->Some_0, ps_val(PsKind::Srldq, d2, c)->Some_0),
{
    assert forall|j: int| #![trigger byte_of(ps_val(PsKind::Srldq, d1, c)->Some_0 as int, j)] 0 <= j < 16
        && !bit16(ps_mask(PsKind::Srldq, dm, c as int)->Some_0, j)
        implies byte_of(ps_val(PsKind::Srldq, d1, c)->Some_0 as int, j) == byte_of(ps_val(PsKind::Srldq, d2, c)->Some_0 as int, j) by {
        lemma_bit16_mk16(|j: int| j + c < 16 && bit16(dm, j + c), j);
        lemma_byte_srldq(d1, c, j);
        lemma_byte_srldq(d2, c, j);
    }
}

/// PSLL*/PSRL*/PSRA*/PSLLDQ/PSRLDQ by an immediate.
pub proof fn lemma_ps_lanes(k: PsKind, d1: u128, d2: u128, dm: u16, c: nat)
    requires lanes16_eq(dm, d1, d2), ps_mask(k, dm, c as int) is Some,
    ensures ps_val(k, d1, c) is Some, ps_val(k, d2, c) is Some,
        lanes16_eq(ps_mask(k, dm, c as int)->Some_0, ps_val(k, d1, c)->Some_0, ps_val(k, d2, c)->Some_0),
{
    match k {
        PsKind::Sll(b) => lemma_ps_sll(b, d1, d2, dm, c),
        PsKind::Srl(b) => lemma_ps_srl(b, d1, d2, dm, c),
        PsKind::Sra(b) => lemma_ps_sra(b, d1, d2, dm, c),
        PsKind::Slldq => lemma_slldq(d1, d2, dm, c),
        PsKind::Srldq => lemma_srldq(d1, d2, dm, c),
    }
}

// ---- the register-register operations ----

/// `sse_val` and `sse_mask`: two registers whose public lanes agree give results whose public lanes agree.
pub proof fn lemma_sse_lanes(op: Sse, d1: u128, d2: u128, s1: u128, s2: u128, dm: u16, sm: u16, imm: u8, same: bool)
    requires lanes16_eq(dm, d1, d2), lanes16_eq(sm, s1, s2), sse_mask(op, dm, sm, imm, same) is Some,
        same ==> (d1 == s1 && d2 == s2 && dm == sm),
    ensures sse_val(op, d1, s1, imm) is Some, sse_val(op, d2, s2, imm) is Some,
        lanes16_eq(sse_mask(op, dm, sm, imm, same)->Some_0, sse_val(op, d1, s1, imm)->Some_0, sse_val(op, d2, s2, imm)->Some_0),
{
    match op {
        Sse::Pxor | Sse::Xorps | Sse::Xorpd | Sse::Pand | Sse::Pandn | Sse::Por =>
            lemma_ops_bit(op, d1, d2, s1, s2, dm, sm, imm, same),
        Sse::Pcmpeqb => lemma_pcmpeqb(d1, d2, s1, s2, dm, sm, imm, same),
        Sse::Pcmpeqd => lemma_pcmpeqd(d1, d2, s1, s2, dm, sm, imm, same),
        Sse::Pcmpgtb => lemma_pcmpgtb(d1, d2, s1, s2, dm, sm, imm),
        Sse::Paddb => lemma_paddb(d1, d2, s1, s2, dm, sm, imm),
        Sse::Paddq => lemma_paddq(d1, d2, s1, s2, dm, sm, imm),
        Sse::Packuswb => lemma_packuswb(d1, d2, s1, s2, dm, sm, imm),
        Sse::Pshufd => lemma_pshufd(d1, d2, s1, s2, dm, sm, imm),
        Sse::Pshuflw => lemma_pshuflw(d1, d2, s1, s2, dm, sm, imm),
        Sse::Pshufhw => lemma_pshufhw(d1, d2, s1, s2, dm, sm, imm),
        Sse::Punpcklbw => lemma_unpack(false, 1, d1, d2, s1, s2, dm, sm),
        Sse::Punpcklwd => lemma_unpack(false, 2, d1, d2, s1, s2, dm, sm),
        Sse::Punpckldq => lemma_unpack(false, 4, d1, d2, s1, s2, dm, sm),
        Sse::Punpcklqdq => lemma_unpack(false, 8, d1, d2, s1, s2, dm, sm),
        Sse::Punpckhbw => lemma_unpack(true, 1, d1, d2, s1, s2, dm, sm),
        Sse::Punpckhdq => lemma_unpack(true, 4, d1, d2, s1, s2, dm, sm),
        _ => {},
    }
}

// ---- narrow readings ----

pub proof fn lemma_bit16_and(a: u16, b: u16, j: int)
    requires 0 <= j < 16,
    ensures bit16(a & b, j) == (bit16(a, j) && bit16(b, j)),
{
    let k = j as u16;
    assert(k < 16 ==> ((((a & b) >> k) & 1u16 == 1u16) == (((a >> k) & 1u16 == 1u16) && ((b >> k) & 1u16 == 1u16)))) by (bit_vector);
}

/// Lane `j` of `low16(n)` is `j < n`.
pub proof fn lemma_low16(n: nat, j: int)
    requires 0 <= j < 16,
    ensures bit16(low16(n), j) == (j < n),
{
    lemma_bit16_mk16(|k: int| k < n, j);
}

/// The low `n` bytes of an XMM register keep the lanes of the register that lie below `n`.
pub proof fn lemma_xlow_lanes(m: u16, x1: u128, x2: u128, n: nat)
    requires n <= 16, lanes16_eq(m, x1, x2),
    ensures lanes16_eq(m & low16(n), (x1 as nat % pow2(8 * n)) as u128, (x2 as nat % pow2(8 * n)) as u128),
{
    lemma_p2(n);
    lemma_pow256_pos(n);
    assert forall|j: int| #![trigger byte_of((x1 as nat % pow2(8 * n)) as u128 as int, j)] 0 <= j < 16 && !bit16(m & low16(n), j)
        implies byte_of((x1 as nat % pow2(8 * n)) as u128 as int, j) == byte_of((x2 as nat % pow2(8 * n)) as u128 as int, j) by {
        lemma_bit16_and(m, low16(n), j);
        lemma_low16(n, j);
        lemma_pow256_le16_(n);
        vstd::arithmetic::div_mod::lemma_mod_bound(x1 as int, pow256(n));
        vstd::arithmetic::div_mod::lemma_mod_bound(x2 as int, pow256(n));
        lemma_byte_trunc(x1 as int, n, j);
        lemma_byte_trunc(x2 as int, n, j);
    }
}

pub proof fn lemma_pow256_le16_(n: nat)
    requires n <= 16,
    ensures pow256(n) <= 0x1_0000_0000_0000_0000_0000_0000_0000_0000int,
{
    lemma_pow256_16();
    lemma_pow256_pos((16 - n) as nat);
    lemma_pow256_add(n, (16 - n) as nat);
    lemma_pow256_pos(n);
    assert(pow256(n) <= pow256(n) * pow256((16 - n) as nat)) by (nonlinear_arith) requires pow256((16 - n) as nat) >= 1, pow256(n) > 0;
}

/// A byte lane of a GPR's lanes, widened.
pub proof fn lemma_bit16_u8(m: u8, j: int)
    requires 0 <= j < 16,
    ensures bit16(m as u16, j) == (j < 8 && crate::taint_ops::bit8(m, j)),
{
    let k = j as u16;
    let kk = j as u8;
    assert(k < 16 ==> ((((m as u16) >> k) & 1u16 == 1u16) == (k < 8 && ((m >> (k as u8)) & 1u8 == 1u8)))) by (bit_vector);
}

/// MOVD/MOVQ from a GPR: the low `n <= 8` bytes, zero-extended.
pub proof fn lemma_gpr_xmm_lanes(sec: u8, g1: u64, g2: u64, n: nat)
    requires n <= 8, crate::sound::lanes_eq(sec, g1, g2),
    ensures lanes16_eq((sec as u16) & low16(n), (g1 as nat % pow2(8 * n)) as u128, (g2 as nat % pow2(8 * n)) as u128),
{
    lemma_p2(n);
    lemma_pow256_pos(n);
    assert forall|j: int| #![trigger byte_of((g1 as nat % pow2(8 * n)) as u128 as int, j)] 0 <= j < 16 && !bit16((sec as u16) & low16(n), j)
        implies byte_of((g1 as nat % pow2(8 * n)) as u128 as int, j) == byte_of((g2 as nat % pow2(8 * n)) as u128 as int, j) by {
        lemma_bit16_and(sec as u16, low16(n), j);
        lemma_low16(n, j);
        lemma_bit16_u8(sec, j);
        lemma_pow256_le16_(n);
        vstd::arithmetic::div_mod::lemma_mod_bound(g1 as int, pow256(n));
        vstd::arithmetic::div_mod::lemma_mod_bound(g2 as int, pow256(n));
        lemma_byte_trunc(g1 as int, n, j);
        lemma_byte_trunc(g2 as int, n, j);
    }
}

/// `low16` of 4 and 8 as masks of a byte.
pub proof fn lemma_low16_val(n: nat)
    requires n == 4 || n == 8,
    ensures low16(n) == if n == 4 { 0x000fu16 } else { 0x00ffu16 },
{
    assert(low16(4) == 0x000fu16) by (compute_only);
    assert(low16(8) == 0x00ffu16) by (compute_only);
}

// ---- MOVSD, PINSRW, PMOVMSKB ----

/// MOVSD register to register: the low 8 bytes replaced.
pub proof fn lemma_merge128(d: u128, low: nat, j: int)
    requires 0 <= j < 16, low < pow256(8),
    ensures ({
        let r = (d as nat - d as nat % pow2(64) + low) as u128;
        byte_of(r as int, j) == if j < 8 { byte_of(low as int, j) } else { byte_of(d as int, j) }
    }),
{
    lemma_p2(8);
    let p = pow256(8);
    lemma_pow256_pos(8);
    lemma_pow256_16();
    lemma_pow256_add(8, 8);
    let q = d as int / p;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(d as int, p);
    vstd::arithmetic::div_mod::lemma_mod_bound(d as int, p);
    assert(d as int - d as int % p == p * q);
    assert(q * p == p * q) by (nonlinear_arith);
    // d < 2^128 = p * p, so q < p and low + q * p < p * p
    assert(q < p) by (nonlinear_arith) requires (d as int) < p * p, d as int == p * q + d as int % p, d as int % p >= 0, p > 0;
    assert(low + q * p < pow256(16)) by (nonlinear_arith) requires q < p, low < p, p > 0, pow256(16) == p * p;
    lemma_byte_add(low as int, q, 8, j);
    if j >= 8 {
        lemma_byte_div(d as int, 8, (j - 8) as nat);
    }
}

/// PINSRW's result.
pub open spec fn ins_val(d: u128, k: nat, v: nat) -> u128 { (d as nat - lane(d, 16, k) * pow2(16 * k) + v * pow2(16 * k)) as u128 }

/// PINSRW: word `k` replaced by the low two bytes `v`, the others kept.
pub proof fn lemma_pinsrw_byte(d: u128, k: nat, v: nat, j: int)
    requires 0 <= j < 16, k < 8, v < 65536,
    ensures byte_of(ins_val(d, k, v) as int, j) == if j == 2 * k { byte_of(v as int, 0) } else if j == 2 * k + 1 { byte_of(v as int, 1) }
        else { byte_of(d as int, j) },
{
    lemma_p2(2 * k);
    lemma_p2(2);
    lemma_lane_int(d, 2, k);
    let p = pow256(2 * k);
    let q = pow256(2 * k + 2);
    lemma_pow256_pos(2 * k);
    lemma_pow256_pos(2 * k + 2);
    lemma_pow256_add(2 * k, 2);
    assert(pow256(2) == 65536) by { reveal_with_fuel(pow256, 3); }
    assert(q == p * 65536);
    assert(16 * k == 8 * (2 * k));
    let dd = d as int;
    let dlo = dd % p;
    let ln = (dd / p) % 65536;
    let dhi = dd / q;
    assert(k * 2 == 2 * k);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(dd, p);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(dd / p, 65536);
    vstd::arithmetic::div_mod::lemma_div_denominator(dd, p, 65536);
    vstd::arithmetic::div_mod::lemma_mod_bound(dd, p);
    vstd::arithmetic::div_mod::lemma_mod_bound(dd / p, 65536);
    vstd::arithmetic::div_mod::lemma_div_pos_is_pos(dd, p);
    let bb = v as int + 65536 * dhi;
    assert(dd == dlo + p * ln + q * dhi) by (nonlinear_arith)
        requires dd == p * (dd / p) + dlo, dd / p == 65536 * ((dd / p) / 65536) + ln, (dd / p) / 65536 == dhi, q == p * 65536;
    assert(ins_val(d, k, v) as int == dlo + bb * p || true);
    // the value
    let val = dd - ln * p + v as int * p;
    assert(val == dlo + bb * p) by (nonlinear_arith)
        requires val == dd - ln * p + v as int * p, dd == dlo + p * ln + q * dhi, q == p * 65536, bb == v as int + 65536 * dhi;
    // fits 128 bits
    lemma_pow256_16();
    let r = pow256((16 - (2 * k + 2)) as nat);
    lemma_pow256_pos((16 - (2 * k + 2)) as nat);
    lemma_pow256_add(2 * k + 2, (16 - (2 * k + 2)) as nat);
    assert(dhi < r) by (nonlinear_arith) requires dd < q * r, q * dhi <= dd, q > 0, dd >= 0;
    assert(val < pow256(16)) by (nonlinear_arith)
        requires val == dlo + bb * p, dlo < p, dhi < r, v < 65536, q == p * 65536, pow256(16) == q * r, p > 0, bb == v as int + 65536 * dhi;
    assert(ins_val(d, k, v) as int == val);
    lemma_byte_add(dlo, bb, 2 * k, j);
    if j < 2 * k {
        lemma_mod_twice_(dd, p);
        lemma_byte_mod(dlo, dd, 2 * k, j);
    } else {
        lemma_pow256_pos(2);
        lemma_byte_add(v as int, dhi, 2, j - 2 * k);
        assert(bb == v as int + dhi * pow256(2));
        if j - 2 * k >= 2 {
            lemma_byte_div(dd, 2 * k + 2, (j - 2 * k - 2) as nat);
        }
    }
}

pub proof fn lemma_mod_twice_(x: int, p: int)
    requires p > 0,
    ensures (x % p) % p == x % p,
{
    vstd::arithmetic::div_mod::lemma_mod_twice(x, p);
}

pub proof fn lemma_cast_add_mul(a: nat, t: nat, x: nat)
    ensures (a + t * x) as int == a as int + (t as int) * (x as int),
{
    assert(((a + t * x) as int) == a as int + (t as int) * (x as int)) by (nonlinear_arith);
}

pub proof fn lemma_cast_mul(p: nat, q: nat)
    ensures (p * q) as int == (p as int) * (q as int),
{
    assert(((p * q) as int) == (p as int) * (q as int)) by (nonlinear_arith);
}

/// `pack` splits at `a`.
pub proof fn lemma_pack_split(bw: nat, a: nat, b: nat, f: spec_fn(nat) -> nat)
    ensures pack(bw, a + b, f) == pack(bw, a, f) + pow2(bw * a) * pack(bw, b, |j: nat| f(a + j)),
    decreases b,
{
    reveal_with_fuel(pack, 2);
    lemma2_to64();
    if b == 0 {
        assert(a + b == a);
        assert(pack(bw, b, |j: nat| f(a + j)) == 0);
        assert(pow2(bw * a) * 0 == 0);
    } else {
        lemma_pack_split(bw, a, (b - 1) as nat, f);
        let f2 = |j: nat| f(a + j);
        vstd::arithmetic::power2::lemma_pow2_pos(bw * a);
        vstd::arithmetic::power2::lemma_pow2_pos(bw * (b - 1) as nat);
        lemma_pow2_adds(bw * a, bw * (b - 1) as nat);
        assert(bw * (a + (b - 1) as nat) == bw * a + bw * (b - 1) as nat) by (nonlinear_arith);
        let t = f(a + (b - 1) as nat) % pow2(bw);
        assert(f2((b - 1) as nat) % pow2(bw) == t);
        assert(pack(bw, a + b, f) == pack(bw, (a + b - 1) as nat, f) + t * pow2(bw * (a + b - 1) as nat));
        assert(pack(bw, b, f2) == pack(bw, (b - 1) as nat, f2) + t * pow2(bw * (b - 1) as nat));
        let (pa, pb, pb1) = (pow2(bw * a) as int, pow2(bw * (b - 1) as nat) as int, pack(bw, (b - 1) as nat, f2) as int);
        assert(pow2(bw * (a + b - 1) as nat) as int == pa * pb);
        assert((pack(bw, (a + b - 1) as nat, f) + t * pow2(bw * (a + b - 1) as nat)) as int
            == pack(bw, a, f) as int + pa * (pb1 + t as int * pb)) by (nonlinear_arith)
            requires pack(bw, (a + b - 1) as nat, f) as int == pack(bw, a, f) as int + pa * pb1,
                pow2(bw * (a + b - 1) as nat) as int == pa * pb;
        lemma_cast_add_mul(pack(bw, (b - 1) as nat, f2), t, pow2(bw * (b - 1) as nat));
        assert(pack(bw, b, f2) as int == pb1 + (t as int) * pb);
        assert(pack(bw, a + b, f) as int == pack(bw, a, f) as int + pa * (pack(bw, b, f2) as int));
        lemma_cast_mul(pow2(bw * a), pack(bw, b, f2));
        assert(pack(bw, b, f2) == pack(bw, b, |j: nat| f(a + j)));
        assert(pack(bw, a + b, f) as int == (pack(bw, a, f) + pow2(bw * a) * pack(bw, b, f2)) as int);
    }
}

/// PMOVMSKB's byte-sign mask as a function of the register.
pub open spec fn msk_val(x: u128) -> nat { pack(1, 16, |j: nat| if lane(x, 8, j) >= 128 { 1 } else { 0 }) }

/// The secret lanes of PMOVMSKB's result.
pub open spec fn msk_sec(m: u16) -> u8 { (if m & 0x00ffu16 != 0 { 1u8 } else { 0u8 }) | (if m & 0xff00u16 != 0 { 2u8 } else { 0u8 }) }

pub proof fn lemma_msk_bits(m: u16, j: int)
    requires 0 <= j < 8,
    ensures crate::taint_ops::bit8(msk_sec(m), j) == ((j == 0 && m & 0x00ffu16 != 0) || (j == 1 && m & 0xff00u16 != 0)),
{
    let k = j as u8;
    assert(k < 8 ==> (((((if m & 0x00ffu16 != 0u16 { 1u8 } else { 0u8 }) | (if m & 0xff00u16 != 0u16 { 2u8 } else { 0u8 })) >> k) & 1u8 == 1u8)
        == ((k == 0 && m & 0x00ffu16 != 0u16) || (k == 1 && m & 0xff00u16 != 0u16)))) by (bit_vector);
}

pub proof fn lemma_msk_pub(m: u16, i: int)
    requires 0 <= i < 8,
    ensures (m & 0x00ffu16 == 0u16 ==> !bit16(m, i)), (m & 0xff00u16 == 0u16 ==> !bit16(m, i + 8)),
{
    let k = i as u16;
    assert(k < 8 ==> (m & 0x00ffu16 == 0u16 ==> ((m >> k) & 1u16 != 1u16))) by (bit_vector);
    assert(k < 8 ==> (m & 0xff00u16 == 0u16 ==> ((m >> (k + 8)) & 1u16 != 1u16))) by (bit_vector);
}

/// PMOVMSKB: a 16-bit result whose public bytes agree.
#[verifier::spinoff_prover]
pub proof fn lemma_movmsk(m: u16, x1: u128, x2: u128)
    requires lanes16_eq(m, x1, x2),
    ensures msk_val(x1) < 65536, msk_val(x2) < 65536, crate::sound::lanes_eq(msk_sec(m), msk_val(x1) as u64, msk_val(x2) as u64),
{
    lemma2_to64();
    let g1 = |j: nat| if lane(x1, 8, j) >= 128 { 1nat } else { 0nat };
    let g2 = |j: nat| if lane(x2, 8, j) >= 128 { 1nat } else { 0nat };
    let h1 = |j: nat| g1(8 + j);
    let h2 = |j: nat| g2(8 + j);
    lemma_pack_split(1, 8, 8, g1);
    lemma_pack_split(1, 8, 8, g2);
    lemma_pack_lt(1, 8, g1);
    lemma_pack_lt(1, 8, g2);
    lemma_pack_lt(1, 8, h1);
    lemma_pack_lt(1, 8, h2);
    let (c1, c2, d1, d2) = (pack(1, 8, g1), pack(1, 8, g2), pack(1, 8, h1), pack(1, 8, h2));
    assert(pow2(1 * 8) == 256);
    assert(msk_val(x1) == c1 + 256 * d1 && msk_val(x2) == c2 + 256 * d2);
    if m & 0x00ffu16 == 0u16 {
        assert forall|j: nat| j < 8 implies #[trigger] g1(j) % pow2(1) == g2(j) % pow2(1) by {
            lemma_msk_pub(m, j as int);
            assert forall|i: nat| i < 1 implies #[trigger] byte_of(x1 as int, (j * 1 + i) as int) == byte_of(x2 as int, (j * 1 + i) as int) by {}
            lemma_lane_eq(x1, x2, 1, j);
        }
        lemma_pack_ext(1, 8, g1, g2);
    }
    if m & 0xff00u16 == 0u16 {
        assert forall|j: nat| j < 8 implies #[trigger] h1(j) % pow2(1) == h2(j) % pow2(1) by {
            lemma_msk_pub(m, j as int);
            assert forall|i: nat| i < 1 implies #[trigger] byte_of(x1 as int, ((8 + j) * 1 + i) as int) == byte_of(x2 as int, ((8 + j) * 1 + i) as int) by {}
            lemma_lane_eq(x1, x2, 1, 8 + j);
        }
        lemma_pack_ext(1, 8, h1, h2);
    }
    assert(pow256(1) == 256) by { reveal_with_fuel(pow256, 2); }
    assert forall|j: int| #![trigger byte_of(msk_val(x1) as u64 as int, j)] 0 <= j < 8 && !crate::taint_ops::bit8(msk_sec(m), j)
        implies byte_of(msk_val(x1) as u64 as int, j) == byte_of(msk_val(x2) as u64 as int, j) by {
        lemma_msk_bits(m, j);
        crate::sound_bytes::lemma_byte_cons(c1 as int, d1 as int, j);
        crate::sound_bytes::lemma_byte_cons(c2 as int, d2 as int, j);
        if j >= 2 {
            lemma_byte_trunc(d1 as int, 1, j - 1);
            lemma_byte_trunc(d2 as int, 1, j - 1);
            lemma_small_mod(d1, 256);
            lemma_small_mod(d2, 256);
        }
    }
}

} // verus!
