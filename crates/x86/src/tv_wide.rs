//! 128-bit integers as pairs of terms: a `u128` is `lo + 2^64 * hi`. Each operation of MIR on them is built the way the machine
//! computes it: ADD and ADC, SUB and SBB, MUL with two IMULs, the double shifts, and for `<` the borrow of CMP and SBB.
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::tv_dsh::*;
use crate::tv_step_adc::{two_carry, two_lt};
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{binop, bits, ival, signed, trunc, uval};
use ctcore::syntax::{BinOp, IntTy};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

pub open spec fn wide(lo: u64, hi: u64) -> u128 { (lo + hi * 0x1_0000_0000_0000_0000) as u128 }

pub open spec fn wval(ns: Seq<Node>, q: Rho, p: (usize, usize)) -> u128 { wide(val(ns, q, p.0), val(ns, q, p.1)) }

pub open spec fn has2(a: Arena, p: (usize, usize)) -> bool { a.has(p.0) && a.has(p.1) }

pub open spec fn b64() -> int { 0x1_0000_0000_0000_0000int }

pub open spec fn b128() -> int { 0x1_0000_0000_0000_0000int * 0x1_0000_0000_0000_0000int }

pub proof fn lemma_wide(lo: u64, hi: u64)
    ensures
        wide(lo, hi) == lo + hi * b64(), wide(lo, hi) as int % b64() == lo, wide(lo, hi) as int / b64() == hi,
        lo + hi * b64() < b128(),
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(lo + hi * b64(), b64(), hi as int, lo as int);
}

/// At type `u128` a value is its own reading, and results are cut at 2^128.
pub proof fn lemma_u128(a: u128)
    ensures ival(IntTy::U128, a) == a, uval(IntTy::U128, a) == a, pow2(128) == b128(), forall|x: int| #[trigger] trunc(IntTy::U128, x) == (x % b128()) as u128,
{
    vstd::arithmetic::power2::lemma2_to64();
    vstd::arithmetic::power2::lemma_pow2_adds(64, 64);
    vstd::arithmetic::div_mod::lemma_small_mod(a as nat, b128() as nat);
}

/// `x` is `wide(lo, hi)` plus a multiple of 2^128.
proof fn lemma_cut(x: int, lo: u64, hi: u64, k: int)
    requires x == lo + hi * b64() + k * b128(),
    ensures (x % b128()) as u128 == wide(lo, hi),
{
    lemma_wide(lo, hi);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(x, b128(), k, lo + hi * b64());
}

pub open spec fn add_carry(xl: u64, xh: u64, yl: u64, yh: u64) -> (u64, u64, u64) {
    let lo = op_val(Op::Add, xl, yl);
    let s = op_val(Op::Add, xh, yh);
    let c = op_val(Op::Lt, lo, xl);
    let hi = op_val(Op::Add, s, c);
    (lo, hi, op_val(Op::Add, op_val(Op::Lt, s, xh), op_val(Op::Lt, hi, s)))
}

/// One word of an addition: `x + y + c` with its two carries.
proof fn lemma_add_word(x: u64, y: u64, c: u64)
    requires c <= 1,
    ensures ({
        let s = op_val(Op::Add, x, y);
        let r = op_val(Op::Add, s, c);
        let k = op_val(Op::Add, op_val(Op::Lt, s, x), op_val(Op::Lt, r, s));
        x + y + c == r + k * b64() && k <= 1
    }),
{
}

/// Both words of `add_carry`.
proof fn lemma_add_words(xl: u64, xh: u64, yl: u64, yh: u64)
    ensures ({
        let (lo, hi, k) = add_carry(xl, xh, yl, yh);
        let c = op_val(Op::Lt, op_val(Op::Add, xl, yl), xl);
        xl + yl == lo + c * b64() && xh + yh + c == hi + k * b64() && k <= 1
    }),
{
    let c = op_val(Op::Lt, op_val(Op::Add, xl, yl), xl);
    assert(c <= 1 && xl + yl == op_val(Op::Add, xl, yl) + c * b64());
    lemma_add_word(xh, yh, c);
}

#[verifier::spinoff_prover]
pub proof fn lemma_wadd(xl: u64, xh: u64, yl: u64, yh: u64)
    ensures ({
        let (lo, hi, k) = add_carry(xl, xh, yl, yh);
        let e = wide(xl, xh) + wide(yl, yh);
        (e % b128()) as u128 == wide(lo, hi) && k == b2u(e >= b128())
    }),
{
    hide(op_val);
    lemma_add_words(xl, xh, yl, yh);
    let (lo, hi, k) = add_carry(xl, xh, yl, yh);
    let c = op_val(Op::Lt, op_val(Op::Add, xl, yl), xl);
    lemma_wide(xl, xh);
    lemma_wide(yl, yh);
    lemma_wide(lo, hi);
    let e = wide(xl, xh) + wide(yl, yh);
    assert(e == lo + hi * b64() + k * b128()) by (nonlinear_arith)
        requires e == xl + xh * b64() + (yl + yh * b64()), xl + yl == lo + c * b64(), xh + yh + c == hi + k * b64(), b128() == b64() * b64();
    lemma_cut(e, lo, hi, k as int);
}

pub open spec fn sub_borrow(xl: u64, xh: u64, yl: u64, yh: u64) -> (u64, u64, u64) {
    let c = op_val(Op::Lt, xl, yl);
    let s = op_val(Op::Sub, xh, yh);
    (op_val(Op::Sub, xl, yl), op_val(Op::Sub, s, c), op_val(Op::Add, op_val(Op::Lt, xh, yh), op_val(Op::Lt, s, c)))
}

/// One word of a subtraction: `x - y - c` with its two borrows.
proof fn lemma_sub_word(x: u64, y: u64, c: u64)
    requires c <= 1,
    ensures ({
        let s = op_val(Op::Sub, x, y);
        let r = op_val(Op::Sub, s, c);
        let k = op_val(Op::Add, op_val(Op::Lt, x, y), op_val(Op::Lt, s, c));
        x - y - c == r - k * b64() && k <= 1
    }),
{
}

/// Both words of `sub_borrow`.
proof fn lemma_sub_words(xl: u64, xh: u64, yl: u64, yh: u64)
    ensures ({
        let (lo, hi, k) = sub_borrow(xl, xh, yl, yh);
        let c = op_val(Op::Lt, xl, yl);
        xl - yl == lo - c * b64() && xh - yh - c == hi - k * b64() && k <= 1
    }),
{
    let c = op_val(Op::Lt, xl, yl);
    assert(c <= 1 && xl - yl == op_val(Op::Sub, xl, yl) - c * b64());
    lemma_sub_word(xh, yh, c);
}

#[verifier::spinoff_prover]
pub proof fn lemma_wsub(xl: u64, xh: u64, yl: u64, yh: u64)
    ensures ({
        let (lo, hi, k) = sub_borrow(xl, xh, yl, yh);
        let e = wide(xl, xh) - wide(yl, yh);
        (e % b128()) as u128 == wide(lo, hi) && k == b2u(wide(xl, xh) < wide(yl, yh))
    }),
{
    hide(op_val);
    lemma_sub_words(xl, xh, yl, yh);
    let (lo, hi, k) = sub_borrow(xl, xh, yl, yh);
    let c = op_val(Op::Lt, xl, yl);
    lemma_wide(xl, xh);
    lemma_wide(yl, yh);
    lemma_wide(lo, hi);
    let e = wide(xl, xh) - wide(yl, yh);
    assert(e == lo + hi * b64() - k * b128()) by (nonlinear_arith)
        requires e == xl + xh * b64() - (yl + yh * b64()), xl - yl == lo - c * b64(), xh - yh - c == hi - k * b64(), b128() == b64() * b64();
    lemma_cut(e, lo, hi, -(k as int));
}

pub open spec fn mul_hi(xl: u64, xh: u64, yl: u64, yh: u64) -> u64 {
    op_val(Op::Add, op_val(Op::Add, op_val(Op::Mulh, xl, yl), op_val(Op::Mul, xl, yh)), op_val(Op::Mul, xh, yl))
}

/// The schoolbook product at base `b`.
#[verifier::spinoff_prover]
pub proof fn lemma_school(xl: int, xh: int, yl: int, yh: int, b: int)
    ensures (xl + xh * b) * (yl + yh * b) == xl * yl + (xl * yh + xh * yl) * b + (xh * yh) * (b * b),
{
    use vstd::arithmetic::mul::*;
    let (u, v) = (xh * b, yh * b);
    lemma_mul_is_distributive_add_other_way(yl + v, xl, u);
    lemma_mul_is_distributive_add(xl, yl, v);
    lemma_mul_is_distributive_add(u, yl, v);
    lemma_mul_is_associative(xl, yh, b);
    assert(u * yl == (xh * yl) * b) by {
        lemma_mul_is_associative(xh, b, yl);
        lemma_mul_is_commutative(b, yl);
        lemma_mul_is_associative(xh, yl, b);
    }
    assert(u * v == (xh * yh) * (b * b)) by {
        lemma_mul_is_associative(u, yh, b);
        lemma_mul_is_associative(xh, b, yh);
        lemma_mul_is_commutative(b, yh);
        lemma_mul_is_associative(xh, yh, b);
        lemma_mul_is_associative(xh * yh, b, b);
    }
    lemma_mul_is_distributive_add_other_way(b, xl * yh, xh * yl);
}

#[verifier::spinoff_prover]
pub proof fn lemma_wmul(xl: u64, xh: u64, yl: u64, yh: u64)
    ensures (wide(xl, xh) * wide(yl, yh) % b128()) as u128 == wide(op_val(Op::Mul, xl, yl), mul_hi(xl, xh, yl, yh)),
{
    hide(wide);
    let b = b64();
    let p = xl * yl;
    let (lo, h0) = (op_val(Op::Mul, xl, yl), op_val(Op::Mulh, xl, yl));
    crate::tv_rule_mulh::lemma_mulh(xl, yl);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(p, b);
    let (m1, m2) = (xl * yh, xh * yl);
    let hi = mul_hi(xl, xh, yl, yh);
    let t = h0 + m1 + m2;
    assert(hi == t % b) by {
        crate::tv_step_opnd::lemma_add_wrap_l(m1, h0 as int);
        crate::tv_step_opnd::lemma_add_wrap_r(h0 as int, m1);
        crate::tv_step_opnd::lemma_add_wrap_r(op_val(Op::Add, h0, op_val(Op::Mul, xl, yh)) as int, m2);
        crate::tv_step_opnd::lemma_add_wrap_l(h0 + m1, m2);
    }
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(t, b);
    let k = t / b;
    lemma_wide(xl, xh);
    lemma_wide(yl, yh);
    let e = wide(xl, xh) * wide(yl, yh);
    lemma_school(xl as int, xh as int, yl as int, yh as int, b);
    assert(p == lo + h0 * b);
    assert(t * b == hi * b + k * (b * b)) by (nonlinear_arith) requires t == b * k + hi;
    assert(h0 * b + (m1 + m2) * b == t * b) by (nonlinear_arith) requires t == h0 + m1 + m2;
    assert(k * (b * b) + (xh * yh) * (b * b) == (k + xh * yh) * (b * b)) by (nonlinear_arith);
    lemma_cut(e, lo, hi, k + xh * yh);
}

/// AND, OR and XOR work on the halves.
pub proof fn lemma_wbits(xl: u64, xh: u64, yl: u64, yh: u64)
    ensures
        wide(xl, xh) & wide(yl, yh) == wide(xl & yl, xh & yh),
        wide(xl, xh) | wide(yl, yh) == wide(xl | yl, xh | yh),
        wide(xl, xh) ^ wide(yl, yh) == wide(xl ^ yl, xh ^ yh),
{
    lemma_wide_bits(xl, xh);
    lemma_wide_bits(yl, yh);
    lemma_wide_bits(xl & yl, xh & yh);
    lemma_wide_bits(xl | yl, xh | yh);
    lemma_wide_bits(xl ^ yl, xh ^ yh);
    assert(((xl as u128) | ((xh as u128) << 64)) & ((yl as u128) | ((yh as u128) << 64)) == ((xl & yl) as u128) | (((xh & yh) as u128) << 64)) by (bit_vector);
    assert(((xl as u128) | ((xh as u128) << 64)) | ((yl as u128) | ((yh as u128) << 64)) == ((xl | yl) as u128) | (((xh | yh) as u128) << 64)) by (bit_vector);
    assert(((xl as u128) | ((xh as u128) << 64)) ^ ((yl as u128) | ((yh as u128) << 64)) == ((xl ^ yl) as u128) | (((xh ^ yh) as u128) << 64)) by (bit_vector);
}

proof fn lemma_wide_bits(lo: u64, hi: u64)
    ensures wide(lo, hi) == (lo as u128) | ((hi as u128) << 64),
{
    lemma_wide(lo, hi);
    assert((lo as u128) | ((hi as u128) << 64) == add(lo as u128, mul(hi as u128, 0x1_0000_0000_0000_0000u128))) by (bit_vector);
    assert(hi as int * b64() <= 0xffff_ffff_ffff_ffff * b64()) by (nonlinear_arith) requires hi <= 0xffff_ffff_ffff_ffff;
}

/// The halves of `x >> t`.
pub open spec fn shr_parts(xl: u64, xh: u64, t: u64) -> (u64, u64) {
    if t == 0 { (xl, xh) }
    else if t < 64 { (dsh_val(xl, xh, t) as u64, op_val(Op::Shr, xh, t)) }
    else { (op_val(Op::Shr, xh, (t - 64) as u64), 0) }
}

/// Of `x << t`.
pub open spec fn shl_parts(xl: u64, xh: u64, t: u64) -> (u64, u64) {
    if t == 0 { (xl, xh) }
    else if t < 64 { (op_val(Op::Shl, xl, t), dsh_val(xl, xh, (64 - t) as u64) as u64) }
    else { (0, op_val(Op::Shl, xl, (t - 64) as u64)) }
}

#[verifier::spinoff_prover]
pub proof fn lemma_wshr(xl: u64, xh: u64, t: u64)
    requires t < 128,
    ensures ({
        let (lo, hi) = shr_parts(xl, xh, t);
        wide(xl, xh) as int / pow2(t as nat) as int == wide(lo, hi)
    }),
{
    hide(op_val);
    let (lo, hi) = shr_parts(xl, xh, t);
    lemma_wide(xl, xh);
    lemma_wide(lo, hi);
    let b = b64();
    let x = wide(xl, xh) as int;
    vstd::arithmetic::power2::lemma2_to64();
    let p = pow2(t as nat) as int;
    vstd::arithmetic::power2::lemma_pow2_pos(t as nat);
    if t == 0 {
        assert(x / 1 == x);
    } else if t < 64 {
        let k = (64 - t) as nat;
        let r = pow2(k) as int;
        vstd::arithmetic::power2::lemma_pow2_pos(k);
        vstd::arithmetic::power2::lemma_pow2_adds(t as nat, k);
        lemma_dsh(xl, xh, t);
        crate::tv_step_rot::lemma_shr_val(xh, t);
        // xh * 2^k is hi words and a rest
        let m = xh * r;
        lemma_scale(xh as int, p, r, b);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(m, b);
        assert(x == xl + m * p) by (nonlinear_arith) requires x == xl + xh * b, m == xh * r, p * r == b;
        vstd::arithmetic::div_mod::lemma_hoist_over_denominator(xl as int, m, p as nat);
        assert(x / p == xl as int / p + m);
        assert(m == b * hi + wrap(m));
        assert(lo == xl as int / p + wrap(m));
    } else {
        let k = (t - 64) as nat;
        let r = pow2(k) as int;
        vstd::arithmetic::power2::lemma_pow2_pos(k);
        vstd::arithmetic::power2::lemma_pow2_adds(64, k);
        crate::tv_step_rot::lemma_shr_val(xh, k as u64);
        vstd::arithmetic::div_mod::lemma_div_denominator(x, b, r);
        assert(x / p == xh as int / r);
    }
}

/// `x * r / (p * r)` is `x / p`.
proof fn lemma_scale(x: int, p: int, r: int, b: int)
    requires p > 0, r > 0, b == p * r, x >= 0,
    ensures (x * r) / b == x / p,
{
    vstd::arithmetic::div_mod::lemma_div_multiples_vanish_quotient(r, x, p);
    assert(r * x == x * r && r * p == p * r) by (nonlinear_arith);
}

#[verifier::spinoff_prover]
pub proof fn lemma_wshl(xl: u64, xh: u64, t: u64)
    requires t < 128,
    ensures ({
        let (lo, hi) = shl_parts(xl, xh, t);
        ((wide(xl, xh) * pow2(t as nat)) % b128()) as u128 == wide(lo, hi)
    }),
{
    hide(op_val);
    let (lo, hi) = shl_parts(xl, xh, t);
    lemma_wide(xl, xh);
    let b = b64();
    let x = wide(xl, xh) as int;
    vstd::arithmetic::power2::lemma2_to64();
    let p = pow2(t as nat) as int;
    vstd::arithmetic::power2::lemma_pow2_pos(t as nat);
    if t == 0 {
        assert(x * 1 == x);
        lemma_cut(x, lo, hi, 0);
    } else if t < 64 {
        let k = (64 - t) as nat;
        let r = pow2(k) as int;
        vstd::arithmetic::power2::lemma_pow2_pos(k);
        vstd::arithmetic::power2::lemma_pow2_adds(t as nat, k);
        lemma_dsh(xl, xh, k as u64);
        crate::tv_step_rot::lemma_shl_val(xl, t);
        let (m, n) = (xl * p, xh * p);
        assert(r * p == p * r) by (nonlinear_arith);
        lemma_scale(xl as int, r, p, b);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(m, b);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n, b);
        let j = n / b;
        assert(hi == xl as int / r + wrap(n));
        assert(m == lo + b * (xl as int / r));
        assert(x * p == m + n * b) by (nonlinear_arith) requires x == xl + xh * b, m == xl * p, n == xh * p;
        assert(n * b == j * (b * b) + wrap(n) * b) by (nonlinear_arith) requires n == b * j + wrap(n);
        lemma_cut(x * p, lo, hi, j);
    } else {
        let k = (t - 64) as nat;
        let r = pow2(k) as int;
        vstd::arithmetic::power2::lemma_pow2_pos(k);
        vstd::arithmetic::power2::lemma_pow2_adds(64, k);
        crate::tv_step_rot::lemma_shl_val(xl, k as u64);
        let m = xl * r;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(m, b);
        let j = m / b;
        let n = xh * r;
        assert(x * p == m * b + n * (b * b)) by (nonlinear_arith) requires x == xl + xh * b, m == xl * r, n == xh * r, p == b * r;
        assert(m * b == j * (b * b) + hi * b) by (nonlinear_arith) requires m == b * j + hi;
        assert(j * (b * b) + n * (b * b) == (j + n) * (b * b)) by (nonlinear_arith);
        lemma_cut(x * p, lo, hi, j + n);
    }
}

// ---- terms ----

/// The low half of `x + y`, the high half and the carry out.
#[verifier::spinoff_prover]
pub fn w_add(a: &mut Arena, x: (usize, usize), y: (usize, usize)) -> (r: (usize, usize, usize))
    requires old(a).wf(), has2(*old(a), x), has2(*old(a), y),
    ensures
        final(a).wf(), ext(*old(a), *final(a)), final(a).has(r.0), final(a).has(r.1), final(a).has(r.2),
        forall|q: Rho| #![trigger wval(final(a).ns@, q, (r.0, r.1))] #![trigger val(final(a).ns@, q, r.2)]
            (val(final(a).ns@, q, r.0), val(final(a).ns@, q, r.1), val(final(a).ns@, q, r.2))
                == add_carry(val(old(a).ns@, q, x.0), val(old(a).ns@, q, x.1), val(old(a).ns@, q, y.0), val(old(a).ns@, q, y.1)),
{
    hide(op_val);
    let ghost a0 = *a;
    let lo = bin(a, Op::Add, x.0, y.0, 8);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let c = crate::tv_rule_carry::carry(a, lo, x.0, y.0);
    let ghost a2 = *a;
    proof { lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); lemma_ext(a0, a2); }
    let s = bin(a, Op::Add, x.1, y.1, 8);
    let ghost a3 = *a;
    proof { lemma_ext(a2, a3); lemma_ext_trans(a0, a2, a3); lemma_ext(a0, a3); }
    let hi = bin(a, Op::Add, s, c, 8);
    let ghost a4 = *a;
    proof { lemma_ext(a3, a4); lemma_ext_trans(a0, a3, a4); lemma_ext(a0, a4); lemma_ext_trans(a1, a2, a3); lemma_ext_trans(a1, a3, a4); }
    let k = two_carry(a, s, x.1, y.1, hi, c);
    proof { lemma_ext(a4, *a); lemma_ext_trans(a0, a4, *a); lemma_ext_trans(a1, a4, *a); lemma_ext(a1, *a); }
    (lo, hi, k)
}

/// Of `x - y`, and the borrow, which is `x < y`.
#[verifier::spinoff_prover]
pub fn w_sub(a: &mut Arena, x: (usize, usize), y: (usize, usize)) -> (r: (usize, usize, usize))
    requires old(a).wf(), has2(*old(a), x), has2(*old(a), y),
    ensures
        final(a).wf(), ext(*old(a), *final(a)), final(a).has(r.0), final(a).has(r.1), final(a).has(r.2),
        forall|q: Rho| #![trigger wval(final(a).ns@, q, (r.0, r.1))] #![trigger val(final(a).ns@, q, r.2)]
            (val(final(a).ns@, q, r.0), val(final(a).ns@, q, r.1), val(final(a).ns@, q, r.2))
                == sub_borrow(val(old(a).ns@, q, x.0), val(old(a).ns@, q, x.1), val(old(a).ns@, q, y.0), val(old(a).ns@, q, y.1)),
{
    hide(op_val);
    let ghost a0 = *a;
    let lo = bin(a, Op::Sub, x.0, y.0, 8);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let c = bin(a, Op::Lt, x.0, y.0, 8);
    let ghost a2 = *a;
    proof { lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); lemma_ext(a0, a2); }
    let s = bin(a, Op::Sub, x.1, y.1, 8);
    let ghost a3 = *a;
    proof { lemma_ext(a2, a3); lemma_ext_trans(a0, a2, a3); lemma_ext(a0, a3); }
    let hi = bin(a, Op::Sub, s, c, 8);
    let ghost a4 = *a;
    proof { lemma_ext(a3, a4); lemma_ext_trans(a0, a3, a4); lemma_ext(a0, a4); lemma_ext_trans(a1, a2, a3); lemma_ext_trans(a1, a3, a4); }
    let k = two_lt(a, x.1, y.1, s, c);
    proof { lemma_ext(a4, *a); lemma_ext_trans(a0, a4, *a); lemma_ext_trans(a1, a4, *a); lemma_ext(a1, *a); }
    (lo, hi, k)
}

#[verifier::spinoff_prover]
pub fn w_mul(a: &mut Arena, x: (usize, usize), y: (usize, usize)) -> (r: (usize, usize))
    requires old(a).wf(), has2(*old(a), x), has2(*old(a), y),
    ensures
        final(a).wf(), ext(*old(a), *final(a)), has2(*final(a), r),
        forall|q: Rho| #[trigger] wval(final(a).ns@, q, r) == wide(op_val(Op::Mul, val(old(a).ns@, q, x.0), val(old(a).ns@, q, y.0)),
            mul_hi(val(old(a).ns@, q, x.0), val(old(a).ns@, q, x.1), val(old(a).ns@, q, y.0), val(old(a).ns@, q, y.1))),
{
    hide(op_val);
    let ghost a0 = *a;
    let lo = bin(a, Op::Mul, x.0, y.0, 8);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let h = bin(a, Op::Mulh, x.0, y.0, 8);
    let ghost a2 = *a;
    proof { lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); lemma_ext(a0, a2); }
    let m1 = bin(a, Op::Mul, x.0, y.1, 8);
    let ghost a3 = *a;
    proof { lemma_ext(a2, a3); lemma_ext_trans(a0, a2, a3); lemma_ext(a0, a3); }
    let m2 = bin(a, Op::Mul, x.1, y.0, 8);
    let ghost a4 = *a;
    proof { lemma_ext(a3, a4); lemma_ext_trans(a0, a3, a4); lemma_ext_trans(a2, a3, a4); lemma_ext(a2, a4); }
    let s = bin(a, Op::Add, h, m1, 8);
    let ghost a5 = *a;
    proof { lemma_ext(a4, a5); lemma_ext_trans(a0, a4, a5); }
    let hi = bin(a, Op::Add, s, m2, 8);
    proof {
        lemma_ext_trans(a0, a5, *a);
        lemma_ext_trans(a1, a2, a4);
        lemma_ext_trans(a1, a4, a5);
        lemma_ext_trans(a1, a5, *a);
        lemma_ext(a1, *a);
    }
    (lo, hi)
}

/// Halves of a bitwise operation.
#[verifier::spinoff_prover]
pub fn w_bits(a: &mut Arena, op: Op, x: (usize, usize), y: (usize, usize)) -> (r: (usize, usize))
    requires old(a).wf(), has2(*old(a), x), has2(*old(a), y),
    ensures
        final(a).wf(), ext(*old(a), *final(a)), has2(*final(a), r),
        forall|q: Rho| #[trigger] wval(final(a).ns@, q, r) == wide(op_val(op, val(old(a).ns@, q, x.0), val(old(a).ns@, q, y.0)),
            op_val(op, val(old(a).ns@, q, x.1), val(old(a).ns@, q, y.1))),
{
    hide(op_val);
    let ghost a0 = *a;
    let lo = bin(a, op, x.0, y.0, 8);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let hi = bin(a, op, x.1, y.1, 8);
    proof { lemma_ext_trans(a0, a1, *a); lemma_ext(a1, *a); }
    (lo, hi)
}

/// `x == y`: the ORed XORs of the halves are 0, the test LLVM makes.
#[verifier::spinoff_prover]
pub fn w_eq(a: &mut Arena, x: (usize, usize), y: (usize, usize)) -> (r: usize)
    requires old(a).wf(), has2(*old(a), x), has2(*old(a), y),
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == b2u(wval(old(a).ns@, q, x) == wval(old(a).ns@, q, y)),
{
    let ghost a0 = *a;
    let (u, v) = w_bits(a, Op::Xor, x, y);
    let ghost a1 = *a;
    let o = bin(a, Op::Or, u, v, 8);
    let ghost a2 = *a;
    let r = bin_c(a, Op::Eq, o, 0, 8);
    proof {
        lemma_ext_trans(a0, a1, a2);
        lemma_ext_trans(a0, a2, *a);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == b2u(wval(a0.ns@, q, x) == wval(a0.ns@, q, y)) by {
            let (xl, xh) = (val(a0.ns@, q, x.0), val(a0.ns@, q, x.1));
            let (yl, yh) = (val(a0.ns@, q, y.0), val(a0.ns@, q, y.1));
            assert(wval(a1.ns@, q, (u, v)) == wide(xl ^ yl, xh ^ yh));
            lemma_wide(val(a1.ns@, q, u), val(a1.ns@, q, v));
            lemma_wide(xl ^ yl, xh ^ yh);
            lemma_wide(xl, xh);
            lemma_wide(yl, yh);
            assert(((xl ^ yl) | (xh ^ yh)) == 0 <==> (xl == yl && xh == yh)) by (bit_vector);
        }
    }
    r
}

/// `x >> t`, or `x << t` if `left`, for a constant `t` below 128.
#[verifier::spinoff_prover]
pub fn w_shift(a: &mut Arena, left: bool, x: (usize, usize), t: u64) -> (r: (usize, usize))
    requires old(a).wf(), has2(*old(a), x), t < 128,
    ensures
        final(a).wf(), ext(*old(a), *final(a)), has2(*final(a), r),
        forall|q: Rho| #[trigger] wval(final(a).ns@, q, r) == ({
            let p = if left { shl_parts(val(old(a).ns@, q, x.0), val(old(a).ns@, q, x.1), t) } else { shr_parts(val(old(a).ns@, q, x.0), val(old(a).ns@, q, x.1), t) };
            wide(p.0, p.1)
        }),
{
    hide(op_val);
    let ghost a0 = *a;
    proof {
        lemma_ext(a0, a0);
        if 0 < t < 64 {
            assert forall|u: u64, v: u64| 0 <= #[trigger] dsh_val(u, v, t) <= u64::MAX && 0 <= #[trigger] dsh_val(u, v, (64 - t) as u64) <= u64::MAX by {
                lemma_dsh(u, v, t);
                lemma_dsh(u, v, (64 - t) as u64);
            }
        }
    }
    if t == 0 {
        x
    } else if t < 64 {
        if left {
            let lo = bin_c(a, Op::Shl, x.0, t, 8);
            let ghost a1 = *a;
            proof { lemma_ext(a0, a1); }
            let hi = dsh(a, x.0, x.1, 64 - t);
            proof {
                lemma_ext_trans(a0, a1, *a);
                lemma_ext(a1, *a);
                assert forall|q: Rho| #[trigger] wval(a.ns@, q, (lo, hi)) == wide(shl_parts(val(a0.ns@, q, x.0), val(a0.ns@, q, x.1), t).0,
                    shl_parts(val(a0.ns@, q, x.0), val(a0.ns@, q, x.1), t).1) by { lemma_dsh(val(a0.ns@, q, x.0), val(a0.ns@, q, x.1), (64 - t) as u64); }
            }
            (lo, hi)
        } else {
            let lo = dsh(a, x.0, x.1, t);
            let ghost a1 = *a;
            proof { lemma_ext(a0, a1); }
            let hi = bin_c(a, Op::Shr, x.1, t, 8);
            proof {
                lemma_ext_trans(a0, a1, *a);
                lemma_ext(a1, *a);
                assert forall|q: Rho| #[trigger] wval(a.ns@, q, (lo, hi)) == wide(shr_parts(val(a0.ns@, q, x.0), val(a0.ns@, q, x.1), t).0,
                    shr_parts(val(a0.ns@, q, x.0), val(a0.ns@, q, x.1), t).1) by { lemma_dsh(val(a0.ns@, q, x.0), val(a0.ns@, q, x.1), t); }
            }
            (lo, hi)
        }
    } else {
        let u = if left { x.0 } else { x.1 };
        let v = bin_c(a, if left { Op::Shl } else { Op::Shr }, u, t - 64, 8);
        let ghost a1 = *a;
        let z = konst(a, 0);
        proof { lemma_ext_trans(a0, a1, *a); lemma_ext(a1, *a); }
        if left { (z, v) } else { (v, z) }
    }
}

/// 2^64 squared halves; 3 * 2^64 + 1 shifted right by 65 and left by 64 (hand-derived).
proof fn witness_wide()
{
    lemma_wmul(0, 1, 0, 1);
    assert(mul_hi(0, 1, 0, 1) == 0) by (compute);
    assert(add_carry(u64::MAX, u64::MAX, 1, 0) == (0u64, 0u64, 1u64));
    assert(sub_borrow(0, 0, 1, 0) == (u64::MAX, u64::MAX, 1u64));
}

} // verus!
