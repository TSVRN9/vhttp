//! BT, BTS, BTR, BTC (B3d): the bit tests as bit operations on a 64-bit value: the new value and the tested bit, and
//! their lanes.
#[cfg(verus_keep_ghost)]
use crate::elf::byte_of;
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::seed::pow256;
#[cfg(verus_keep_ghost)]
use crate::sem_core::{bit, wmod};
#[cfg(verus_keep_ghost)]
use crate::sem_flag::{bit_clr, bit_new, bit_set};
#[cfg(verus_keep_ghost)]
use crate::sound::lanes_eq;
#[cfg(verus_keep_ghost)]
use crate::sound_alu_mov_val::{lemma_and_lanes_alu_mov, lemma_or_lanes_alu_mov, lemma_xor_lanes_alu_mov};
#[cfg(verus_keep_ghost)]
use crate::sound_saf_gen::lemma_lanes_refl;
#[cfg(verus_keep_ghost)]
use crate::sound_saf_math::lemma_p2_p256;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
#[cfg(verus_keep_ghost)]
use vstd::bits::{lemma_u64_pow2_no_overflow, lemma_u64_shl_is_mul, lemma_u64_shr_is_div};
use vstd::prelude::*;

verus! {

/// `x` after `op` on the bit selected by the single-bit mask `m`.
pub open spec fn bn(op: BitOp, x: u64, m: u64) -> u64 {
    match op {
        BitOp::Bt => x,
        BitOp::Bts => x | m,
        BitOp::Btr => x & !m,
        BitOp::Btc => x ^ m,
    }
}

/// `1 << idx` is `2^idx`.
pub proof fn lemma_mask_pow(idx: nat)
    requires idx < 64,
    ensures (1u64 << (idx as u64)) as nat == pow2(idx), (1u64 << (idx as u64)) != 0u64,
{
    lemma_u64_pow2_no_overflow(idx);
    lemma_u64_shl_is_mul(1u64, idx as u64);
    vstd::arithmetic::power2::lemma_pow2_pos(idx);
}

/// The tested bit and the new value, as bit operations.
#[verifier::spinoff_prover]
pub proof fn lemma_bit_bv(op: BitOp, x: u64, idx: nat)
    requires idx < 64,
    ensures
        bit(x as nat, idx) == (x & (1u64 << (idx as u64)) != 0u64),
        bit_new(op, x as nat, idx) == bn(op, x, 1u64 << (idx as u64)) as nat,
{
    let k = idx as u64;
    let m = 1u64 << k;
    lemma_mask_pow(idx);
    lemma_u64_shr_is_div(x, k);
    assert(((x >> k) % 2 == 1u64) == (x & (1u64 << k) != 0u64)) by (bit_vector) requires k < 64u64;
    assert(bit(x as nat, idx) == ((x >> k) % 2 == 1u64));
    let c = x & m != 0u64;
    assert(x & (1u64 << k) != 0u64 ==> (x & (1u64 << k)) == (1u64 << k)) by (bit_vector) requires k < 64u64;
    assert(!c ==> (x & m) == 0u64);
    let (xn, mn) = (x as nat, m as nat);
    if !c {
        assert(x | m == x ^ m) by (bit_vector) requires (x & m) == 0u64;
        assert(((x | m) as u128) == (x as u128) + (m as u128)) by (bit_vector) requires (x & m) == 0u64;
        assert(((x ^ m) as u128) == (x as u128) + (m as u128)) by (bit_vector) requires (x & m) == 0u64;
        assert((x | m) as nat == xn + mn);
        assert((x ^ m) as nat == xn + mn);
        assert((x & !m) == x) by (bit_vector) requires (x & m) == 0u64;
    } else {
        assert((x | m) == x) by (bit_vector) requires (x & m) == m;
        assert(((x & !m) as u128) + (m as u128) == (x as u128)) by (bit_vector) requires (x & m) == m;
        assert((x ^ m) == (x & !m)) by (bit_vector) requires (x & m) == m;
        assert((x & !m) as nat + mn == xn);
    }
    assert(bit(xn, idx) == c);
    assert(mn == pow2(idx));
    assert(bit_set(xn, idx) == if c { xn } else { xn + mn });
    assert(bit_clr(xn, idx) == if c { (xn - mn) as nat } else { xn });
    assert(bit_set(xn, idx) == (x | m) as nat);
    assert(bit_clr(xn, idx) == (x & !m) as nat);
    assert(bit_new(op, xn, idx) == bn(op, x, m) as nat);
}

/// The new value is below the width.
#[verifier::spinoff_prover]
pub proof fn lemma_bn_lt(op: BitOp, w: Width, x: u64, idx: nat)
    requires w == Width::W2 || w == Width::W4 || w == Width::W8, (x as nat) < wmod(w), idx < 64,
        idx < (if w == Width::W2 { 16nat } else if w == Width::W4 { 32nat } else { 64nat }),
    ensures (bn(op, x, 1u64 << (idx as u64)) as nat) < wmod(w),
{
    let k = idx as u64;
    let m = 1u64 << k;
    match w {
        Width::W2 => {
            assert(x < 0x1_0000u64 && k < 16u64 ==> (x | (1u64 << k)) < 0x1_0000u64) by (bit_vector);
            assert(x < 0x1_0000u64 ==> (x & !(1u64 << k)) < 0x1_0000u64) by (bit_vector);
            assert(x < 0x1_0000u64 && k < 16u64 ==> (x ^ (1u64 << k)) < 0x1_0000u64) by (bit_vector);
        },
        Width::W4 => {
            assert(x < 0x1_0000_0000u64 && k < 32u64 ==> (x | (1u64 << k)) < 0x1_0000_0000u64) by (bit_vector);
            assert(x < 0x1_0000_0000u64 ==> (x & !(1u64 << k)) < 0x1_0000_0000u64) by (bit_vector);
            assert(x < 0x1_0000_0000u64 && k < 32u64 ==> (x ^ (1u64 << k)) < 0x1_0000_0000u64) by (bit_vector);
        },
        _ => {},
    }
}

/// An operation with a mask both runs share keeps the public lanes.
pub proof fn lemma_bn_lanes(op: BitOp, m: u8, x1: u64, x2: u64, c: u64)
    requires lanes_eq(m, x1, x2),
    ensures lanes_eq(m, bn(op, x1, c), bn(op, x2, c)),
{
    lemma_lanes_refl(0u8, c);
    lemma_lanes_refl(0u8, !c);
    assert((m | 0u8) == m) by (bit_vector);
    match op {
        BitOp::Bt => {},
        BitOp::Bts => lemma_or_lanes_alu_mov(m, 0u8, x1, x2, c, c),
        BitOp::Btr => lemma_and_lanes_alu_mov(m, 0u8, x1, x2, !c, !c),
        BitOp::Btc => lemma_xor_lanes_alu_mov(m, 0u8, x1, x2, c, c),
    }
}

/// Bit `k` of `x` is bit `k % 8` of its byte `k / 8`.
#[verifier::spinoff_prover]
pub proof fn lemma_bit_byte(x: u64, k: nat)
    requires k < 64,
    ensures (x & (1u64 << (k as u64)) != 0u64)
        == (((byte_of(x as int, (k / 8) as int) as u64) >> ((k % 8) as u64)) & 1u64 == 1u64),
{
    let j = k / 8;
    let kk = k % 8;
    lemma_p2_p256(j);
    lemma_u64_shr_is_div(x, (8 * j) as u64);
    let jj = j as u64;
    let q: u64 = x >> (8u64 * jj);
    let bj: u64 = byte_of(x as int, j as int) as u64;
    assert(q as nat == x as nat / pow256(j) as nat);
    assert(bj == q % 256u64) by {
        assert(byte_of(x as int, j as int) == ((x as int / pow256(j)) % 256) as u8);
    }
    let kk64 = kk as u64;
    assert(jj < 8u64 && kk64 < 8u64 && bj == ((x >> (8u64 * jj)) % 256u64) ==> ((x & (1u64 << (8u64 * jj + kk64)) != 0u64)
        == (((bj >> kk64) & 1u64) == 1u64))) by (bit_vector);
}

} // verus!
