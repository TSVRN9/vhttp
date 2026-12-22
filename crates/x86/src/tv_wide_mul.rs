//! The overflow of a `u128` `*`, as LLVM computes it: both high halves are not 0, or a product of a high and a low half leaves its word, or the
//! sum that makes the high half carries.
use crate::tv_rule_carry::carry;
use crate::tv_term::*;
use crate::tv_wide::*;
use vstd::prelude::*;

verus! {

pub open spec fn mul_mid(xl: u64, xh: u64, yl: u64, yh: u64) -> u64 { op_val(Op::Add, op_val(Op::Mul, xh, yl), op_val(Op::Mul, xl, yh)) }

pub open spec fn mul_flag(xl: u64, xh: u64, yl: u64, yh: u64) -> bool {
    let h = op_val(Op::Mulh, xl, yl);
    let s = mul_mid(xl, xh, yl, yh);
    ||| xh != 0 && yh != 0
    ||| op_val(Op::Mulh, xh, yl) != 0
    ||| op_val(Op::Mulh, xl, yh) != 0
    ||| op_val(Op::Lt, op_val(Op::Add, h, s), h) != 0
}

/// The high half of a product and its low half.
proof fn lemma_two(x: u64, y: u64)
    ensures x * y == op_val(Op::Mul, x, y) + op_val(Op::Mulh, x, y) * b64(), x * y >= 0,
{
    crate::tv_rule_mulh::lemma_mulh(x, y);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x * y, b64());
    assert(x * y >= 0) by (nonlinear_arith);
}

/// The same over the integers: `m1` and `m2` the cross products, `h`, `lo` the word product's halves, `c` the high one.
#[verifier::spinoff_prover]
proof fn lemma_ints(xh: int, yh: int, m1: int, m2: int, c: int, h: int, lo: int, b: int)
    requires
        0 <= lo < b, 0 <= h < b, m1 >= 0, m2 >= 0, xh >= 0, yh >= 0, c == xh * yh, xh == 0 ==> m1 == 0, yh == 0 ==> m2 == 0,
    ensures
        xh != 0 && yh != 0 || h + m1 + m2 >= b <==> lo + (h + m1 + m2) * b + c * (b * b) >= b * b,
        xh == 0 || yh == 0 ==> m1 == 0 || m2 == 0,
{
    let t = h + m1 + m2;
    if xh != 0 && yh != 0 {
        assert(c >= 1) by (nonlinear_arith) requires c == xh * yh, xh >= 1, yh >= 1;
        assert(b * b > 0) by (nonlinear_arith) requires b > 0;
        assert(c * (b * b) >= b * b) by (nonlinear_arith) requires c >= 1, b * b > 0;
        assert(t * b >= 0) by (nonlinear_arith) requires t >= 0, b > 0;
    } else {
        assert(c == 0) by (nonlinear_arith) requires c == xh * yh, xh == 0 || yh == 0;
        assert(c * (b * b) == 0) by (nonlinear_arith) requires c == 0;
        if t >= b {
            assert(t * b >= b * b) by (nonlinear_arith) requires t >= b, b > 0;
        } else {
            assert(t * b <= (b - 1) * b) by (nonlinear_arith) requires t <= b - 1, b > 0;
            assert((b - 1) * b == b * b - b) by (nonlinear_arith);
        }
    }
}

/// One sum of words: its carry.
proof fn lemma_sum(x: u64, y: u64)
    ensures
        op_val(Op::Add, x, y) == (if x + y >= b64() { x + y - b64() } else { x + y }), op_val(Op::Add, x, y) == op_val(Op::Add, y, x),
        op_val(Op::Lt, op_val(Op::Add, x, y), x) != 0 <==> x + y >= b64(),
{
}

/// Sums of words that wrap.
proof fn lemma_mid(h: u64, l1: u64, l2: u64)
    ensures
        op_val(Op::Add, h, op_val(Op::Add, l1, l2)) == op_val(Op::Add, op_val(Op::Add, h, l2), l1),
        l1 == 0 || l2 == 0 ==> (op_val(Op::Lt, op_val(Op::Add, h, op_val(Op::Add, l1, l2)), h) != 0 <==> h + l1 + l2 >= b64()),
{
    hide(op_val);
    lemma_sum(l1, l2);
    lemma_sum(h, l2);
    lemma_sum(h, op_val(Op::Add, l1, l2));
    lemma_sum(op_val(Op::Add, h, l2), l1);
}

/// The wide product, by halves.
#[verifier::spinoff_prover]
proof fn lemma_wide_product(xl: u64, xh: u64, yl: u64, yh: u64)
    ensures
        wide(xl, xh) * wide(yl, yh) == op_val(Op::Mul, xl, yl) + (op_val(Op::Mulh, xl, yl) + xh * yl + xl * yh) * b64() + (xh * yh) * (b64() * b64()),
{
    hide(op_val);
    hide(wide);
    lemma_two(xl, yl);
    lemma_wide(xl, xh);
    lemma_wide(yl, yh);
    let b = b64();
    lemma_school(xl as int, xh as int, yl as int, yh as int, b);
    let h = op_val(Op::Mulh, xl, yl) as int;
    let (p, r) = (xl * yh, xh * yl);
    assert(h * b + (p + r) * b == (h + r + p) * b) by (nonlinear_arith);
}

#[verifier::spinoff_prover]
pub proof fn lemma_mul_flag(xl: u64, xh: u64, yl: u64, yh: u64)
    ensures
        mul_flag(xl, xh, yl, yh) == (wide(xl, xh) * wide(yl, yh) >= b128()),
        op_val(Op::Add, op_val(Op::Mulh, xl, yl), mul_mid(xl, xh, yl, yh)) == mul_hi(xl, xh, yl, yh),
{
    hide(op_val);
    hide(wide);
    let b = b64();
    let (m1, m2) = (xh * yl, xl * yh);
    let (h, lo) = (op_val(Op::Mulh, xl, yl), op_val(Op::Mul, xl, yl));
    let (l1, l2) = (op_val(Op::Mul, xh, yl), op_val(Op::Mul, xl, yh));
    let (h1, h2) = (op_val(Op::Mulh, xh, yl), op_val(Op::Mulh, xl, yh));
    lemma_two(xh, yl);
    lemma_two(xl, yh);
    lemma_wide_product(xl, xh, yl, yh);
    lemma_mid(h, l1, l2);
    assert(xh == 0 ==> m1 == 0) by (nonlinear_arith) requires m1 == xh * yl;
    assert(yh == 0 ==> m2 == 0) by (nonlinear_arith) requires m2 == xl * yh;
    lemma_ints(xh as int, yh as int, m1, m2, xh * yh, h as int, lo as int, b);
    assert(h1 == 0 ==> m1 == l1);
    assert(h2 == 0 ==> m2 == l2);
    assert(h1 != 0 ==> m1 >= b);
    assert(h2 != 0 ==> m2 >= b);
}

/// `x != 0`.
fn nz(a: &mut Arena, x: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(x),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == b2u(val(old(a).ns@, q, x) != 0),
{
    let ghost a0 = *a;
    let z = bin_c(a, Op::Eq, x, 0, 8);
    let ghost a1 = *a;
    let r = bin_c(a, Op::Eq, z, 0, 8);
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == b2u(val(a0.ns@, q, x) != 0) by { assert(val(a1.ns@, q, z) == b2u(val(a0.ns@, q, x) == 0)); }
    }
    r
}

/// `Mulh(x, y) != 0`.
fn over(a: &mut Arena, x: usize, y: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(x), old(a).has(y),
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == b2u(op_val(Op::Mulh, val(old(a).ns@, q, x), val(old(a).ns@, q, y)) != 0),
{
    hide(op_val);
    let ghost a0 = *a;
    let h = bin(a, Op::Mulh, x, y, 8);
    let ghost a1 = *a;
    let r = nz(a, h);
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == b2u(op_val(Op::Mulh, val(a0.ns@, q, x), val(a0.ns@, q, y)) != 0) by {
            assert(val(a1.ns@, q, h) == op_val(Op::Mulh, val(a0.ns@, q, x), val(a0.ns@, q, y)));
        }
    }
    r
}

/// `x && y` or `x || y` of truth terms.
fn both(a: &mut Arena, or: bool, x: usize, y: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(x), old(a).has(y),
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho, u: bool, v: bool| #![trigger val(final(a).ns@, q, r), b2u(u), b2u(v)]
            val(old(a).ns@, q, x) == b2u(u) && val(old(a).ns@, q, y) == b2u(v) ==> val(final(a).ns@, q, r) == b2u(if or { u || v } else { u && v }),
{
    let r = bin(a, if or { Op::Or } else { Op::And }, x, y, 8);
    proof {
        assert(0u64 & 0 == 0 && 0u64 & 1 == 0 && 1u64 & 0 == 0 && 1u64 & 1 == 1 && 0u64 | 0 == 0 && 0u64 | 1 == 1 && 1u64 | 0 == 1 && 1u64 | 1 == 1) by (bit_vector);
    }
    r
}

/// The carry of the sum that makes the high half.
#[verifier::spinoff_prover]
fn hi_carry(a: &mut Arena, x: (usize, usize), y: (usize, usize)) -> (r: usize)
    requires old(a).wf(), has2(*old(a), x), has2(*old(a), y),
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == ({
            let h = op_val(Op::Mulh, val(old(a).ns@, q, x.0), val(old(a).ns@, q, y.0));
            op_val(Op::Lt, op_val(Op::Add, h, mul_mid(val(old(a).ns@, q, x.0), val(old(a).ns@, q, x.1), val(old(a).ns@, q, y.0), val(old(a).ns@, q, y.1))), h)
        }),
{
    hide(op_val);
    let ghost a0 = *a;
    let h = bin(a, Op::Mulh, x.0, y.0, 8);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let m1 = bin(a, Op::Mul, x.1, y.0, 8);
    let ghost a2 = *a;
    proof { lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); }
    let m2 = bin(a, Op::Mul, x.0, y.1, 8);
    let ghost a3 = *a;
    proof { lemma_ext(a2, a3); lemma_ext_trans(a0, a2, a3); }
    let m = bin(a, Op::Add, m1, m2, 8);
    let ghost a4 = *a;
    proof { lemma_ext(a3, a4); lemma_ext_trans(a0, a3, a4); }
    let s = bin(a, Op::Add, h, m, 8);
    let ghost a5 = *a;
    proof { lemma_ext(a4, a5); lemma_ext_trans(a0, a4, a5); }
    let r = carry(a, s, h, m);
    proof {
        lemma_ext_trans(a0, a5, *a);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == ({
            let h = op_val(Op::Mulh, val(a0.ns@, q, x.0), val(a0.ns@, q, y.0));
            op_val(Op::Lt, op_val(Op::Add, h, mul_mid(val(a0.ns@, q, x.0), val(a0.ns@, q, x.1), val(a0.ns@, q, y.0), val(a0.ns@, q, y.1))), h)
        }) by {
            assert(a1.has(h) && a2.has(h) && a3.has(h) && a4.has(h) && a2.has(m1) && a4.has(m));
            assert(val(a5.ns@, q, h) == val(a1.ns@, q, h) && val(a4.ns@, q, h) == val(a1.ns@, q, h));
            assert(val(a3.ns@, q, m1) == val(a2.ns@, q, m1));
            assert(val(a4.ns@, q, m) == mul_mid(val(a0.ns@, q, x.0), val(a0.ns@, q, x.1), val(a0.ns@, q, y.0), val(a0.ns@, q, y.1)));
            assert(val(a5.ns@, q, m) == val(a4.ns@, q, m));
        }
    }
    r
}

/// Whether `x * y` leaves 128 bits.
#[verifier::spinoff_prover]
pub fn w_mul_over(a: &mut Arena, x: (usize, usize), y: (usize, usize)) -> (r: usize)
    requires old(a).wf(), has2(*old(a), x), has2(*old(a), y),
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == b2u(wval(old(a).ns@, q, x) * wval(old(a).ns@, q, y) >= b128()),
{
    hide(op_val);
    hide(b2u);
    let ghost a0 = *a;
    let p = nz(a, x.1);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let s = nz(a, y.1);
    let ghost a2 = *a;
    proof { lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); }
    let t1 = both(a, false, p, s);
    let ghost a3 = *a;
    proof { lemma_ext(a2, a3); lemma_ext_trans(a0, a2, a3); }
    let o1 = over(a, x.1, y.0);
    let ghost a4 = *a;
    proof { lemma_ext(a3, a4); lemma_ext_trans(a0, a3, a4); }
    let o2 = over(a, x.0, y.1);
    let ghost a5 = *a;
    proof { lemma_ext(a4, a5); lemma_ext_trans(a0, a4, a5); }
    let t2 = both(a, true, o1, o2);
    let ghost a6 = *a;
    proof { lemma_ext(a5, a6); lemma_ext_trans(a0, a5, a6); }
    let t3 = both(a, true, t1, t2);
    let ghost a7 = *a;
    proof { lemma_ext(a6, a7); lemma_ext_trans(a0, a6, a7); }
    let c = hi_carry(a, x, y);
    let ghost a8 = *a;
    proof { lemma_ext(a7, a8); lemma_ext_trans(a0, a7, a8); }
    let r = both(a, true, c, t3);
    proof {
        lemma_ext_trans(a0, a8, *a);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == b2u(wval(a0.ns@, q, x) * wval(a0.ns@, q, y) >= b128()) by {
            let (xl, xh, yl, yh) = (val(a0.ns@, q, x.0), val(a0.ns@, q, x.1), val(a0.ns@, q, y.0), val(a0.ns@, q, y.1));
            lemma_mul_flag(xl, xh, yl, yh);
            let (b1, b2) = (xh != 0, yh != 0);
            let (b3, b4) = (op_val(Op::Mulh, xh, yl) != 0, op_val(Op::Mulh, xl, yh) != 0);
            let h = op_val(Op::Mulh, xl, yl);
            let cv = op_val(Op::Lt, op_val(Op::Add, h, mul_mid(xl, xh, yl, yh)), h);
            let b5 = cv != 0;
            assert(cv == b2u(b5)) by { reveal(op_val); reveal(b2u); }
            assert(val(a1.ns@, q, p) == b2u(b1));
            assert(val(a2.ns@, q, p) == b2u(b1) && val(a2.ns@, q, s) == b2u(b2));
            assert(val(a3.ns@, q, t1) == b2u(b1 && b2));
            assert(val(a6.ns@, q, t1) == b2u(b1 && b2)) by { assert(a3.has(t1) && a4.has(t1) && a5.has(t1)); }
            assert(val(a4.ns@, q, o1) == b2u(b3));
            assert(val(a5.ns@, q, o1) == b2u(b3) && val(a5.ns@, q, o2) == b2u(b4)) by { assert(a4.has(o1)); }
            assert(val(a6.ns@, q, t2) == b2u(b3 || b4));
            assert(val(a7.ns@, q, t3) == b2u((b1 && b2) || (b3 || b4)));
            assert(val(a8.ns@, q, t3) == val(a7.ns@, q, t3)) by { assert(a7.has(t3)); }
            assert(val(a8.ns@, q, c) == b2u(b5));
            assert(val(a.ns@, q, r) == b2u(b5 || ((b1 && b2) || (b3 || b4))));
        }
    }
    r
}

} // verus!
