//! Shifts and signs on `u64` for `tv_term`: the machine operations against `pow2` and the signed reading.
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, wrap};
#[cfg(verus_keep_ghost)]
use crate::tv_term::{bmod, s64};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::*;
use vstd::prelude::*;

verus! {

pub fn mul_x(a: u64, b: u64) -> (r: u64)
    ensures r == wrap(a * b),
{
    assert(a * b <= 0xffff_ffff_ffff_ffff * 0xffff_ffff_ffff_ffff) by (nonlinear_arith)
        requires a <= 0xffff_ffff_ffff_ffff, b <= 0xffff_ffff_ffff_ffff;
    ((a as u128 * b as u128) % 0x1_0000_0000_0000_0000) as u64
}

pub fn pow2_x(k: u64) -> (r: u64)
    requires k < 64,
    ensures r == pow2(k as nat), r > 0,
{
    let mut i: u64 = 0;
    let mut p: u64 = 1;
    proof { lemma2_to64(); }
    while i < k
        invariant i <= k < 64, p == pow2(i as nat), p > 0,
        decreases k - i,
    {
        proof {
            lemma_pow2_unfold((i + 1) as nat);
            lemma2_to64_rest();
            lemma2_to64();
            if i + 1 < 63 { lemma_pow2_strictly_increases((i + 1) as nat, 63); }
        }
        p = p * 2;
        i += 1;
    }
    p
}

pub fn shl_x(a: u64, k: u64) -> (r: u64)
    requires k < 64,
    ensures r == wrap(a * pow2(k as nat)),
{
    mul_x(a, pow2_x(k))
}

pub fn shr_x(a: u64, k: u64) -> (r: u64)
    requires k < 64,
    ensures r == (a as nat / pow2(k as nat)) as u64,
{
    let p = pow2_x(k);
    a / p
}

/// Flipping the sign bit turns the signed order into the unsigned one.
pub proof fn lemma_s64(a: u64)
    ensures (a ^ 0x8000_0000_0000_0000) as int == s64(a) + 0x8000_0000_0000_0000,
{
    assert(a >= 0x8000_0000_0000_0000 ==> (a ^ 0x8000_0000_0000_0000) == sub(a, 0x8000_0000_0000_0000)) by (bit_vector);
    assert(a < 0x8000_0000_0000_0000 ==> (a ^ 0x8000_0000_0000_0000) == add(a, 0x8000_0000_0000_0000)) by (bit_vector);
}

pub proof fn lemma_mul_assoc(u: u64, d: u64, c: u64)
    ensures wrap(wrap(u * d) * c) == wrap(u * wrap(d * c)),
{
    let m = 0x1_0000_0000_0000_0000int;
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left(u * d, c as int, m);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_right(u as int, d * c, m);
    assert((u * d) * c == u * (d * c)) by (nonlinear_arith);
}

/// A sum wraps once.
#[verifier::spinoff_prover]
pub proof fn lemma_wrap_in(x: int, y: int)
    ensures wrap(wrap(x) + y) == wrap(x + y), wrap(x + wrap(y)) == wrap(x + y),
{
    let m = 0x1_0000_0000_0000_0000int;
    assert(wrap(x) == x % m && wrap(y) == y % m);
    vstd::arithmetic::div_mod::lemma_add_mod_noop_right(y, x, m);
    vstd::arithmetic::div_mod::lemma_add_mod_noop_right(x, y, m);
}

pub proof fn lemma_add_assoc(u: u64, d: u64, c: u64)
    ensures wrap(wrap(u + d) + c) == wrap(u + wrap(d + c)),
{
    hide(wrap);
    lemma_wrap_in(u + d, c as int);
    lemma_wrap_in(u as int, d + c);
}

pub proof fn lemma_add_swap(u: u64, d: u64, c: u64)
    ensures wrap(wrap(u + d) + c) == wrap(wrap(u + c) + d),
{
    hide(wrap);
    lemma_wrap_in(u + d, c as int);
    lemma_wrap_in(u + c, d as int);
}

pub proof fn lemma_pow2_u64(k: nat)
    requires k < 64,
    ensures 0 < pow2(k) <= u64::MAX,
{
    lemma2_to64();
    lemma2_to64_rest();
    if k < 63 { lemma_pow2_strictly_increases(k, 63); }
    lemma_pow2_pos(k);
}

pub proof fn lemma_shr_le(a: u64, k: nat)
    ensures a as nat / pow2(k) <= a, (a as nat / pow2(k)) as u64 <= a,
{
    lemma_pow2_pos(k);
    vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(a as int, 1, pow2(k) as int);
    assert(a as int / 1 == a);
}

/// A load of `n` bytes is below `256^n`.
pub proof fn lemma_le_bmod(m: Map<u64, u8>, a: u64, n: u8)
    ensures
        (n == 1 || n == 2 || n == 4 || n == 8) ==> le_bytes(m, a, n as nat) < bmod(n),
        (le_bytes(m, a, n as nat) as u64) <= bmod(n) - 1,
{
    if n == 1 || n == 2 || n == 4 || n == 8 {
        crate::xops::lemma_le_bound(m, a, n as nat);
        lemma2_to64();
    }
}

/// The same for any number of bytes.
pub proof fn lemma_le_top(m: Map<u64, u8>, a: u64, n: u8)
    ensures le_bytes(m, a, n as nat) as u64 <= crate::tv_term::load_top(n),
{
    lemma_le_bmod(m, a, n);
    if n == 3 || n == 5 || n == 6 || n == 7 {
        crate::xops::lemma_le_bound(m, a, n as nat);
        lemma2_to64();
        vstd::arithmetic::power2::lemma2_to64_rest();
    }
}

} // verus!
