//! Number facts of the shift, arithmetic and flag-reader group (B3d): powers of two against powers of 256, the
//! bounds of rotates and double shifts, and the byte lanes of a left or right shift.
#[cfg(verus_keep_ghost)]
use crate::elf::byte_of;
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::seed::pow256;
#[cfg(verus_keep_ghost)]
use crate::sem_core::{shift_count, shift_val, shd_val, wbits, wmod};
#[cfg(verus_keep_ghost)]
use crate::sound::lanes_eq;
#[cfg(verus_keep_ghost)]
use crate::sound_bytes::{lemma_byte_cons, lemma_byte_trunc, lemma_lanes_low, lemma_pfx_bit, lemma_wmod_pow};
#[cfg(verus_keep_ghost)]
use crate::sound_lane::{lemma_byte_mod, lemma_pow256_add, lemma_pow256_pos};
#[cfg(verus_keep_ghost)]
use crate::taint_ops::{bit8, pfx8, sfx8, wmask};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma2_to64, lemma_pow2_adds, lemma_pow2_pos, pow2};
use vstd::prelude::*;

verus! {

/// `2^(8k)` is `256^k`.
pub proof fn lemma_p2_p256(k: nat)
    ensures pow2(8 * k) as int == pow256(k),
    decreases k,
{
    if k > 0 {
        lemma_p2_p256((k - 1) as nat);
        lemma2_to64();
        lemma_pow2_adds((8 * (k - 1)) as nat, 8);
        assert(8 * k == 8 * (k - 1) + 8);
        assert(pow256(k) == 256 * pow256((k - 1) as nat));
        assert(pow2(8) == 256);
        assert(pow2(8 * k) as int == pow2((8 * (k - 1)) as nat) as int * 256);
    } else {
        lemma2_to64();
        assert(pow256(0) == 1);
    }
}

/// A `w`-wide value's modulus is `2^bits` and at most `2^64`.
pub proof fn lemma_wmod_p2(w: Width)
    requires w != Width::W16,
    ensures wmod(w) as int == pow2(wbits(w)) as int, wmod(w) <= 0x1_0000_0000_0000_0000nat, wmod(w) > 0,
{
    lemma_wmod_pow(w);
    lemma_p2_p256(width_bytes(w));
}

/// A rotate or double shift's two parts fit the width: `(a * 2^k) mod 2^n + b / 2^(n-k) < 2^n`.
pub proof fn lemma_rotl_lt(w: Width, a: nat, b: nat, k: nat)
    requires w != Width::W16, a < wmod(w), b < wmod(w), k <= wbits(w),
    ensures (a * pow2(k)) % wmod(w) + b / pow2((wbits(w) - k) as nat) < wmod(w),
{
    lemma_wmod_p2(w);
    let n = wbits(w);
    let (p, q) = (pow2(k) as int, pow2((n - k) as nat) as int);
    lemma_pow2_adds(k, (n - k) as nat);
    lemma_pow2_pos(k);
    lemma_pow2_pos((n - k) as nat);
    assert(pow2(n) as int == p * q);
    lemma_truncate_middle(a as int, p, q);
    assert((p * a as int) % (p * q) == p * (a as int % q));
    assert(a as int % q < q) by { lemma_mod_bound(a as int, q); }
    assert(p * (a as int % q) <= p * q - p) by (nonlinear_arith)
        requires a as int % q < q, p > 0, q > 0;
    assert(wmod(w) as int == p * q);
    lemma_div_by_multiple_is_strongly_ordered(b as int, p * q, p, q);
    assert((a * pow2(k)) as int == p * (a as int)) by (nonlinear_arith) requires p == pow2(k) as int;
    assert((a * pow2(k)) as int % (p * q) == p * (a as int % q));
    lemma_div_by_multiple(p, q);
    assert(b as int / q < p);
    assert((a * pow2(k)) as int % (p * q) + b as int / q < p * q);
}

/// `x <= hi < m / d` keeps `x * d` at most `hi * d`, below `m` (`sh_range`'s left shift).
pub proof fn lemma_mul_below(x: int, hi: int, d: int, m: int)
    requires 0 <= x <= hi, hi < m / d, 0 < d, 0 < m,
    ensures 0 <= x * d <= hi * d, hi * d < m,
{
    vstd::arithmetic::mul::lemma_mul_inequality(x, hi, d);
    vstd::arithmetic::mul::lemma_mul_inequality(hi + 1, m / d, d);
    lemma_fundamental_div_mod(m, d);
    lemma_mod_bound(m, d);
    assert(0 <= x * d) by (nonlinear_arith) requires 0 <= x, 0 < d;
    assert((hi + 1) * d == hi * d + d) by (nonlinear_arith);
    assert((m / d) * d == d * (m / d)) by (nonlinear_arith);
}

/// `shift_val` and `shd_val` stay below the width's modulus.
pub proof fn lemma_shift_lt(op: Shift, w: Width, v: u64, cnt: nat, cf: bool)
    requires w != Width::W16,
    ensures shift_val(op, w, v, cnt, cf) < wmod(w),
{
    lemma_wmod_p2(w);
    let x = v as nat % wmod(w);
    let n = wbits(w);
    let t = shift_count(w, cnt);
    lemma_mod_bound(v as int, wmod(w) as int);
    match op {
        Shift::Shl => { lemma_mod_bound((x * pow2(t)) as int, wmod(w) as int); },
        Shift::Shr => { lemma_pow2_pos(t); lemma_div_nonincreasing(x as int, pow2(t) as int); },
        Shift::Sar => { lemma_mod_bound(crate::sem_core::sx(w, x) / pow2(t) as int, wmod(w) as int); },
        Shift::Rol => {
            assert(n > 0 && t % n < n);
            lemma_rotl_lt(w, x, x, t % n);
        },
        Shift::Ror => {
            assert(n > 0 && t % n < n);
            lemma_rotl_lt(w, x, x, (n - t % n) as nat);
            assert((n - (n - t % n)) as nat == t % n);
        },
        Shift::Rcl | Shift::Rcr => {
            lemma_mod_bound(crate::sem_core::rcl_ext(w, crate::sem_core::rc_ext(w, x, cf), if op is Rcl { crate::sem_core::rc_count(w, cnt) } else { (n + 1 - crate::sem_core::rc_count(w, cnt)) as nat }) as int, wmod(w) as int);
        },
    }
}

pub proof fn lemma_shd_lt(left: bool, w: Width, v: u64, src: u64, cnt: nat)
    requires w != Width::W16, shd_val(left, w, v, src, cnt) is Some,
    ensures shd_val(left, w, v, src, cnt)->Some_0 < wmod(w),
{
    lemma_wmod_p2(w);
    let x = v as nat % wmod(w);
    let y = src as nat % wmod(w);
    let n = wbits(w);
    let t = shift_count(w, cnt);
    lemma_mod_bound(v as int, wmod(w) as int);
    lemma_mod_bound(src as int, wmod(w) as int);
    if left {
        lemma_rotl_lt(w, x, y, t);
    } else {
        lemma_rotl_lt(w, y, x, (n - t) as nat);
        assert((n - (n - t)) as nat == t);
    }
}

// ---- lanes of shifts ----

/// Byte `j` of `z * 256^q`: `z`'s byte `j - q`, 0 below.
pub proof fn lemma_shift_byte(z: nat, q: nat, j: int)
    requires 0 <= j,
    ensures byte_of((z * pow256(q)) as int, j) == if j < q { 0u8 } else { byte_of(z as int, j - q) },
    decreases q,
{
    if q > 0 {
        let l = z * pow256((q - 1) as nat);
        assert(pow256(q) == 256 * pow256((q - 1) as nat));
        assert(z * pow256(q) == 256 * l) by (nonlinear_arith) requires pow256(q) == 256 * pow256((q - 1) as nat), l == z * pow256((q - 1) as nat);
        lemma_pow256_pos((q - 1) as nat);
        assert(l >= 0) by (nonlinear_arith) requires l == z * pow256((q - 1) as nat), pow256((q - 1) as nat) > 0;
        lemma_byte_cons(0, l as int, j);
        if j > 0 {
            lemma_shift_byte(z, (q - 1) as nat, j - 1);
        }
    } else {
        assert(pow256(0) == 1);
    }
}

/// `m << q` (8 bits) has lane `j` set iff `m` has lane `j - q`.
pub proof fn lemma_bit8_shl(m: u8, q: int, j: int)
    requires 0 <= q <= j < 8,
    ensures bit8(m << (q as u8), j) == bit8(m, j - q),
{
    let (qq, jj, kk) = (q as u8, j as u8, (j - q) as u8);
    assert(qq <= jj && jj < 8 && kk == jj - qq ==> ((((m << qq) >> jj) & 1u8 == 1u8) == (((m >> kk) & 1u8 == 1u8)))) by (bit_vector);
}

/// `m >> q` (8 bits) has lane `j` set iff `m` has lane `j + q`.
pub proof fn lemma_bit8_shr(m: u8, q: int, j: int)
    requires 0 <= q, 0 <= j, j + q < 8,
    ensures bit8(m >> (q as u8), j) == bit8(m, j + q),
{
    let (qq, jj, kk) = (q as u8, j as u8, (j + q) as u8);
    assert(qq < 8 && jj < 8 && kk == jj + qq && kk < 8 ==> ((((m >> qq) >> jj) & 1u8 == 1u8) == (((m >> kk) & 1u8 == 1u8)))) by (bit_vector);
}

/// A lane public in `sfx8(m)` has every lane at or above it public in `m`.
pub proof fn lemma_sfx_bit(m: u8, j: int, i: int)
    requires 0 <= j <= i < 8, !bit8(sfx8(m), j),
    ensures !bit8(m, i),
{
    let (jj, ii) = (j as u8, i as u8);
    assert(jj <= ii && ii < 8 ==> ((((m | (m >> 1u8) | (m >> 2u8) | (m >> 3u8) | (m >> 4u8) | (m >> 5u8) | (m >> 6u8)
        | (m >> 7u8)) >> jj) & 1u8 != 1u8) ==> ((m >> ii) & 1u8 != 1u8))) by (bit_vector);
}

/// Values below 2^64 whose bytes from `l` up agree have equal quotients by `256^l`.
pub proof fn lemma_hi_eq(x1: int, x2: int, l: nat)
    requires 0 <= x1 < pow256(8), 0 <= x2 < pow256(8), l <= 8,
        forall|i: int| l <= i < 8 ==> byte_of(x1, i) == byte_of(x2, i),
    ensures x1 / pow256(l) == x2 / pow256(l),
    decreases 8 - l,
{
    lemma_pow256_pos(l);
    if l == 8 {
        lemma_basic_div(x1, pow256(8));
        lemma_basic_div(x2, pow256(8));
    } else {
        lemma_hi_eq(x1, x2, l + 1);
        assert(pow256(l + 1) == 256 * pow256(l));
        lemma_div_denominator(x1, pow256(l), 256);
        lemma_div_denominator(x2, pow256(l), 256);
        assert(pow256(l) * 256 == pow256(l + 1));
        let (u1, u2) = (x1 / pow256(l), x2 / pow256(l));
        assert(byte_of(x1, l as int) == (u1 % 256) as u8);
        assert(byte_of(x2, l as int) == (u2 % 256) as u8);
        lemma_fundamental_div_mod(u1, 256);
        lemma_fundamental_div_mod(u2, 256);
    }
}

/// A left shift by `t` (below 64): the lanes of `sh_sec` agree.
pub proof fn lemma_shl_lanes(m: u8, w: Width, x1: u64, x2: u64, t: nat)
    requires w != Width::W16, x1 < wmod(w), x2 < wmod(w), lanes_eq(m, x1, x2), t < 64,
    ensures lanes_eq((pfx8(m) << ((t / 8) as u8)) & wmask(w), (((x1 as nat * pow2(t)) % wmod(w)) as u64), (((x2 as nat * pow2(t)) % wmod(w)) as u64)),
{
    lemma_wmod_pow(w);
    lemma_wmod_p2(w);
    let n = width_bytes(w);
    let (q, r8) = (t / 8, t % 8);
    lemma_pow2_adds((8 * q) as nat, r8);
    lemma_p2_p256(q);
    assert(8 * q + r8 == t);
    let c = pow2(r8);
    assert(pow2(t) as int == pow256(q) * c as int);
    let (y1, y2) = (x1 as nat * c, x2 as nat * c);
    assert forall|j: int| #![trigger byte_of((((x1 as nat * pow2(t)) % wmod(w)) as u64) as int, j)] 0 <= j < 8
        && !bit8((pfx8(m) << ((t / 8) as u8)) & wmask(w), j) implies
        byte_of((((x1 as nat * pow2(t)) % wmod(w)) as u64) as int, j) == byte_of((((x2 as nat * pow2(t)) % wmod(w)) as u64) as int, j) by {
        crate::sound_bytes::lemma_bit8_wmask(pfx8(m) << ((t / 8) as u8), w, j);
        let z1 = x1 as nat * pow2(t);
        let z2 = x2 as nat * pow2(t);
        let (pp, cc) = (pow256(q), c as int);
        assert(pow2(t) as int == pp * cc);
        assert(z1 as int == (x1 as int * cc) * pp) by (nonlinear_arith) requires pow2(t) as int == pp * cc, z1 == x1 as nat * pow2(t);
        assert(z2 as int == (x2 as int * cc) * pp) by (nonlinear_arith) requires pow2(t) as int == pp * cc, z2 == x2 as nat * pow2(t);
        assert(y1 as int == x1 as int * cc) by (nonlinear_arith) requires y1 == x1 as nat * c, cc == c as int;
        assert(y2 as int == x2 as int * cc) by (nonlinear_arith) requires y2 == x2 as nat * c, cc == c as int;
        lemma_byte_trunc(z1 as int, n, j);
        lemma_byte_trunc(z2 as int, n, j);
        assert(((z1 % wmod(w)) as u64) as int == z1 as int % pow256(n));
        assert(((z2 % wmod(w)) as u64) as int == z2 as int % pow256(n));
        if j < n {
            lemma_shift_byte(y1, q, j);
            lemma_shift_byte(y2, q, j);
        }
        if j < n && j >= q {
            lemma_bit8_shl(pfx8(m), q as int, j);
            lemma_pfx_bit(m, j - q, 0);
            assert forall|i: int| 0 <= i <= j - q implies !#[trigger] bit8(m, i) by { lemma_pfx_bit(m, j - q, i); }
            lemma_lanes_low(m, x1, x2, j - q);
            let k = (j - q + 1) as nat;
            lemma_pow256_pos(k);
            lemma_mul_mod_noop_left(x1 as int, c as int, pow256(k));
            lemma_mul_mod_noop_left(x2 as int, c as int, pow256(k));
            assert((y1 as int) % pow256(k) == (y2 as int) % pow256(k));
            lemma_byte_mod(y1 as int, y2 as int, k, j - q);
        }
    }
}

/// The byte `j` of `x >> t` is the byte of `x / 256^(q+j)` shifted by `t mod 8`.
pub proof fn lemma_shr_byte(x: int, t: nat, j: int)
    requires 0 <= x, 0 <= j,
    ensures byte_of(x / pow2(t) as int, j) == (((x / pow256((t / 8 + j) as nat)) / pow2(t % 8) as int) % 256) as u8,
{
    let (q, r8) = (t / 8, t % 8);
    lemma_pow2_adds((8 * q) as nat, r8);
    lemma_p2_p256(q);
    assert(8 * q + r8 == t);
    lemma_pow2_pos(t);
    lemma_pow2_pos(r8);
    lemma_pow256_pos(j as nat);
    lemma_pow256_pos(q);
    lemma_pow256_add(q, j as nat);
    lemma_div_denominator(x, pow2(t) as int, pow256(j as nat));
    let (pp, cc, pj) = (pow256(q), pow2(r8) as int, pow256(j as nat));
    assert(pow2(t) as int == pp * cc);
    assert(pow2(t) as int * pj == pow256((q + j as nat) as nat) * cc) by (nonlinear_arith)
        requires pow2(t) as int == pp * cc, pow256((q + j as nat) as nat) == pp * pj;
    lemma_pow256_pos((q + j as nat) as nat);
    lemma_div_denominator(x, pow256((q + j as nat) as nat), cc);
}

/// A right shift by `t` (below 64): the lanes of `sh_sec` agree.
pub proof fn lemma_shr_lanes(m: u8, w: Width, x1: u64, x2: u64, t: nat)
    requires w != Width::W16, x1 < wmod(w), x2 < wmod(w), lanes_eq(m, x1, x2), t < 64,
    ensures lanes_eq((sfx8(m) >> ((t / 8) as u8)) & wmask(w), ((x1 as nat / pow2(t)) as u64), ((x2 as nat / pow2(t)) as u64)),
{
    lemma_wmod_pow(w);
    lemma_wmod_p2(w);
    let n = width_bytes(w);
    let q = t / 8;
    lemma_pow2_pos(t);
    lemma_div_nonincreasing(x1 as int, pow2(t) as int);
    lemma_div_nonincreasing(x2 as int, pow2(t) as int);
    lemma_pow256_8_saf();
    assert forall|j: int| #![trigger byte_of(((x1 as nat / pow2(t)) as u64) as int, j)] 0 <= j < 8
        && !bit8((sfx8(m) >> ((t / 8) as u8)) & wmask(w), j) implies
        byte_of(((x1 as nat / pow2(t)) as u64) as int, j) == byte_of(((x2 as nat / pow2(t)) as u64) as int, j) by {
        crate::sound_bytes::lemma_bit8_wmask(sfx8(m) >> ((t / 8) as u8), w, j);
        let (r1, r2) = (x1 as int / pow2(t) as int, x2 as int / pow2(t) as int);
        lemma_byte_trunc(r1, n, j);
        lemma_byte_trunc(r2, n, j);
        lemma_small_mod(r1 as nat, pow256(n) as nat);
        lemma_small_mod(r2 as nat, pow256(n) as nat);
        if j < n {
            lemma_shr_byte(x1 as int, t, j);
            lemma_shr_byte(x2 as int, t, j);
            let l = (q + j as nat) as nat;
            lemma_pow256_pos(l);
            if l >= 8 {
                lemma_pow256_add(8, (l - 8) as nat);
                lemma_pow256_pos((l - 8) as nat);
                lemma_pow256_pos(8);
                assert(8 + (l - 8) as nat == l);
                assert(pow256(l) == pow256(8) * pow256((l - 8) as nat));
                assert(pow256(l) >= pow256(8)) by (nonlinear_arith) requires pow256(l) == pow256(8) * pow256((l - 8) as nat), pow256((l - 8) as nat) >= 1, pow256(8) > 0;
                lemma_basic_div(x1 as int, pow256(l));
                lemma_basic_div(x2 as int, pow256(l));
            } else {
                lemma_bit8_shr(sfx8(m), q as int, j);
                assert forall|i: int| l <= i < 8 implies byte_of(x1 as int, i) == byte_of(x2 as int, i) by {
                    lemma_sfx_bit(m, l as int, i);
                }
                lemma_hi_eq(x1 as int, x2 as int, l);
            }
        }
    }
}

pub proof fn lemma_pow256_8_saf()
    ensures pow256(8) == 0x1_0000_0000_0000_0000int,
{
    crate::sound_bytes::lemma_pow256_8();
}

} // verus!
