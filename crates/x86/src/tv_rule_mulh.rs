//! The rule of `Mulh`, the high word of a product: 0 when the operands' bounds multiply to at most a word.
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

pub fn mulh_x(a: u64, b: u64) -> (r: u64)
    ensures r as int == (a * b) / 0x1_0000_0000_0000_0000,
{
    proof { lemma_mulh(a, b); }
    ((a as u128 * b as u128) / 0x1_0000_0000_0000_0000) as u64
}

/// The product fits 128 bits, its high half a word.
pub proof fn lemma_mulh(a: u64, b: u64)
    ensures 0 <= a * b <= 0xffff_ffff_ffff_ffff * 0xffff_ffff_ffff_ffff, 0 <= (a * b) / 0x1_0000_0000_0000_0000 <= u64::MAX,
{
    assert(0 <= a * b <= 0xffff_ffff_ffff_ffff * 0xffff_ffff_ffff_ffff) by (nonlinear_arith)
        requires 0 <= a <= 0xffff_ffff_ffff_ffff, 0 <= b <= 0xffff_ffff_ffff_ffff;
}

pub fn r_mulh(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    if !op_eq(op, Op::Mulh) {
        return None;
    }
    let (u, v) = (ub(a, x, 8), ub(a, y, 8));
    if u.checked_mul(v).is_none() {
        return None;
    }
    proof {
        assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::C(0)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by {
            let (c, d) = (val(a.ns@, q, x), val(a.ns@, q, y));
            assert(c <= u && d <= v);
            vstd::arithmetic::mul::lemma_mul_upper_bound(c as int, u as int, d as int, v as int);
            vstd::arithmetic::mul::lemma_mul_nonnegative(c as int, d as int);
            vstd::arithmetic::div_mod::lemma_basic_div(c * d, 0x1_0000_0000_0000_0000);
        }
    }
    Some(Rw::C(0))
}

} // verus!
