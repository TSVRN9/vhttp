//! NOT and BSWAP (B3d): the value and lane facts of two runs.
#[cfg(verus_keep_ghost)]
use crate::elf::byte_of;
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::seed::pow256;
#[cfg(verus_keep_ghost)]
use crate::sem::Flags;
#[cfg(verus_keep_ghost)]
use crate::sem_arith::bsw;
#[cfg(verus_keep_ghost)]
use crate::sem_core::wmod;
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::sound_alu_mov_val::{lemma_mask_lanes_alu_mov, lemma_xor_lanes_alu_mov};
#[cfg(verus_keep_ghost)]
use crate::sound_bytes::{lemma_byte_cons, lemma_byte_trunc, lemma_wmod_pow};
#[cfg(verus_keep_ghost)]
use crate::sound_lane::{lemma_bit8_mk8, lemma_byte_mod, lemma_pow256_pos};
#[cfg(verus_keep_ghost)]
use crate::sound_saf_gen::lemma_lanes_refl;
#[cfg(verus_keep_ghost)]
use crate::sound_saf_math::lemma_p2_p256;
#[cfg(verus_keep_ghost)]
use crate::sound_saf_unarith::*;
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::mul::lemma_mul_is_commutative;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// `m - 1 - x` is `x` xor `m - 1` below a width's modulus.
pub proof fn lemma_not_xor(w: Width, x: u64)
    requires w != Width::W16, (x as nat) < wmod(w),
    ensures ((wmod(w) - 1 - x as nat) as u64) == (x ^ ((wmod(w) - 1) as u64)),
{
    match w {
        Width::W1 => { assert(x <= 255u64 ==> (255u64 - x) == (x ^ 255u64)) by (bit_vector); },
        Width::W2 => { assert(x <= 65535u64 ==> (65535u64 - x) == (x ^ 65535u64)) by (bit_vector); },
        Width::W4 => { assert(x <= 4294967295u64 ==> (4294967295u64 - x) == (x ^ 4294967295u64)) by (bit_vector); },
        _ => { assert((18446744073709551615u64 - x) == (x ^ 18446744073709551615u64)) by (bit_vector); },
    }
}

/// NOT, two runs: values, lanes.
pub proof fn lemma_not_pure2(f: Frame, w: Width, p: AbsVal, x1: u64, x2: u64, f1: Flags, f2: Flags)
    requires w != Width::W16, (x1 as nat) < wmod(w), (x2 as nat) < wmod(w), lanes_eq(p.sec, x1, x2),
    ensures ({
        let v = un_v(Unary::Not, w, p);
        let (r1, r2) = (un_r(Unary::Not, w, x1, f1, true), un_r(Unary::Not, w, x2, f2, true));
        &&& val_ok(f, v, r1) && val_ok(f, v, r2) && (r1 as nat) < wmod(w) && (r2 as nat) < wmod(w)
        &&& lanes_eq(v.sec, r1, r2)
    }),
{
    lemma_wmod_pow(w);
    lemma_small_mod(x1 as nat, wmod(w));
    lemma_small_mod(x2 as nat, wmod(w));
    let c = (wmod(w) - 1) as u64;
    lemma_not_xor(w, x1);
    lemma_not_xor(w, x2);
    lemma_lanes_refl(0u8, c);
    lemma_xor_lanes_alu_mov(p.sec, 0u8, x1, x2, c, c);
    let s = p.sec;
    assert((s | 0u8) == s) by (bit_vector);
    let (r1, r2) = (un_r(Unary::Not, w, x1, f1, true), un_r(Unary::Not, w, x2, f2, true));
    assert(r1 == (x1 ^ c) && r2 == (x2 ^ c));
    lemma_mask_lanes_alu_mov(s, w, r1, r2);
}

/// `bsw` is below `256^n`, and byte `j` of it is byte `n - 1 - j` of the source.
pub proof fn lemma_bsw_byte(x: nat, n: nat)
    ensures bsw(x, n) < pow256(n),
        forall|j: int| 0 <= j < n ==> #[trigger] byte_of(bsw(x, n) as int, j) == byte_of(x as int, n - 1 - j),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_bsw_byte(x / 256, m);
        lemma_p2_p256(m);
        lemma_pow256_pos(m);
        let pp = pow256(m);
        let c = x % 256;
        let b = bsw(x / 256, m);
        assert(bsw(x, n) == c * pow2(((n - 1) * 8) as nat) + b);
        assert(pow2((8 * m) as nat) as int == pp);
        lemma_mul_is_commutative(c as int, pp);
        assert(bsw(x, n) as int == pp * (c as int) + b as int);
        assert(pow256(n) == 256 * pp);
        assert(bsw(x, n) < pow256(n)) by (nonlinear_arith)
            requires bsw(x, n) as int == pp * (c as int) + b as int, c < 256, b < pp, pp > 0, pow256(n) == 256 * pp;
        assert forall|j: int| 0 <= j < n implies #[trigger] byte_of(bsw(x, n) as int, j) == byte_of(x as int, n - 1 - j) by {
            lemma_byte_cons(c as int, (x / 256) as int, n - 1 - j);
            assert(x as int == c as int + 256 * ((x / 256) as int));
            if j == n - 1 {
                lemma_div_multiples_vanish_fancy(c as int, b as int, pp);
                assert(byte_of(bsw(x, n) as int, j) == c as u8) by {
                    lemma_small_mod(c, 256);
                }
                assert(byte_of(x as int, 0) == c as u8) by {
                    lemma_byte_cons(c as int, (x / 256) as int, 0);
                }
            } else {
                lemma_mod_multiples_vanish(c as int, b as int, pp);
                lemma_small_mod(b, pp as nat);
                lemma_byte_mod(bsw(x, n) as int, b as int, m, j);
            }
        }
    }
}

/// BSWAP, two runs: the lanes.
pub proof fn lemma_bsw_pure2(f: Frame, w: Width, p: AbsVal, x1: u64, x2: u64, f1: Flags, f2: Flags)
    requires w == Width::W4 || w == Width::W8, (x1 as nat) < wmod(w), (x2 as nat) < wmod(w), lanes_eq(p.sec, x1, x2),
    ensures ({
        let v = un_v(Unary::Bswap, w, p);
        let (r1, r2) = (un_r(Unary::Bswap, w, x1, f1, true), un_r(Unary::Bswap, w, x2, f2, true));
        &&& val_ok(f, v, r1) && val_ok(f, v, r2) && (r1 as nat) < wmod(w) && (r2 as nat) < wmod(w)
        &&& lanes_eq(v.sec, r1, r2)
    }),
{
    lemma_wmod_pow(w);
    let n = width_bytes(w);
    lemma_bsw_byte(x1 as nat, n);
    lemma_bsw_byte(x2 as nat, n);
    lemma_small_mod(x1 as nat, wmod(w));
    lemma_small_mod(x2 as nat, wmod(w));
    let (r1, r2) = (un_r(Unary::Bswap, w, x1, f1, true), un_r(Unary::Bswap, w, x2, f2, true));
    assert(r1 as int == bsw(x1 as nat, n) as int);
    assert(r2 as int == bsw(x2 as nat, n) as int);
    assert forall|j: int| #![trigger byte_of(r1 as int, j)] 0 <= j < 8 && !bit8(bsw_sec(w, p.sec), j)
        implies byte_of(r1 as int, j) == byte_of(r2 as int, j) by {
        lemma_bit8_mk8(|j: int| j < width_bytes(w) as int && bit8(p.sec, width_bytes(w) as int - 1 - j), j);
        if j < n {
            assert(!bit8(p.sec, n - 1 - j));
        } else {
            lemma_byte_trunc(r1 as int, n, j);
            lemma_byte_trunc(r2 as int, n, j);
            lemma_small_mod(r1 as nat, pow256(n) as nat);
            lemma_small_mod(r2 as nat, pow256(n) as nat);
        }
    }
}

} // verus!
