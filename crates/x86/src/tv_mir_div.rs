//! `/` and `%` of an unsigned integer up to 64 bits, by a constant or a variable: the terms of `tv_div_term`, which a power of two makes a
//! shift or a mask. MIR has no value for a divisor of 0 (its assert precedes the operator), so none is given one. Refused: a signed operand,
//! `%` by the constant 0.
use crate::tv_div_term::{t_quot, t_rem};
use crate::tv_mir_int::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{binop, bits, signed, Frame, Val};
use ctcore::syntax::{BinOp, IntTy};
#[cfg(verus_keep_ghost)]
use ctmir::mir;
#[cfg(verus_keep_ghost)]
use ctmir::mir::{Body, MirCrate, Operand, Rvalue};
#[cfg(verus_keep_ghost)]
use ctmir::sem::{eval_op, eval_rv, int_ty, op_ty};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// `ctcore`'s `/` and `%` on unsigned operands.
proof fn lemma_div(rem: bool, it: IntTy, w: u8, u: u64, v: u64)
    requires w_ok(w), bits(it) == w, !signed(it), v as nat % md(w) != 0,
    ensures ({
        let (p, c) = (u as nat % md(w), v as nat % md(w));
        binop(div_op(rem), it, u as u128, v as u128) == if rem { p % c } else { p / c }
    }),
{
    reveal(binop);
    vstd::arithmetic::power2::lemma2_to64();
    let m = md(w) as int;
    assert(pow2(bits(it)) == m);
    let (p, c) = (u as int % m, v as int % m);
    vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(p, 1, c);
    vstd::arithmetic::div_mod::lemma_div_pos_is_pos(p, c);
    vstd::arithmetic::div_mod::lemma_mod_bound(p, c);
    vstd::arithmetic::div_mod::lemma_small_mod((p / c) as nat, m as nat);
    vstd::arithmetic::div_mod::lemma_small_mod((p % c) as nat, m as nat);
}

pub open spec fn div_op(rem: bool) -> BinOp { if rem { BinOp::Rem } else { BinOp::Div } }

/// `/` by anything, 0 for a divisor of 0 as in `ctcore`, and `%` by a constant other than 0.
#[verifier::spinoff_prover]
pub fn t_div(a: &mut Arena, rem: bool, sg: bool, Ghost(it): Ghost<IntTy>, Ghost(w): Ghost<u8>, x: usize, y: usize) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(x), old(a).has(y), w_ok(w), bits(it) == w, sg == signed(it),
    ensures
        final(a).wf() && ext(*old(a), *final(a)),
        r matches Some(t) ==> final(a).has(t) && forall|q: Rho, u: u64, v: u64|
            val(old(a).ns@, q, x) == u as nat % md(w) && val(old(a).ns@, q, y) == v as nat % md(w)
            ==> #[trigger] binop(div_op(rem), it, u as u128, v as u128) == #[trigger] val(final(a).ns@, q, t),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    if sg { return None; }
    if rem {
        match as_const(a, y) { Some(c) => if c == 0 { return None; }, None => return None }
        proof { lemma_node_const(*a, y, a.ns@[y as int]->Const_0); }
    }
    let t = if rem { t_rem(a, x, y) } else { t_quot(a, x, y) };
    proof {
        assert forall|q: Rho, u: u64, v: u64| val(a0.ns@, q, x) == u as nat % md(w) && val(a0.ns@, q, y) == v as nat % md(w)
            implies #[trigger] binop(div_op(rem), it, u as u128, v as u128) == #[trigger] val(a.ns@, q, t) by {
            if v as nat % md(w) == 0 { lemma_div0(rem, it, w, u, v); } else { lemma_div(rem, it, w, u, v); }
        }
    }
    Some(t)
}

/// `ctcore`'s value for a divisor of 0.
proof fn lemma_div0(rem: bool, it: IntTy, w: u8, u: u64, v: u64)
    requires w_ok(w), bits(it) == w, !signed(it), v as nat % md(w) == 0,
    ensures binop(div_op(rem), it, u as u128, v as u128) == 0,
{
    reveal(binop);
    vstd::arithmetic::power2::lemma2_to64();
    assert(pow2(bits(it)) == md(w));
}

/// `t_binop` where a `%` that is evaluated has a divisor other than 0, which `ctmir`'s `bin_ok` demands: also `%` by a variable.
#[verifier::spinoff_prover]
pub fn t_bin_nz(a: &mut Arena, op: &BinOp, it: &IntTy, w: u8, x: usize, y: usize) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(x), old(a).has(y), w_ok(w), bits(*it) == w,
    ensures
        final(a).wf() && ext(*old(a), *final(a)),
        r matches Some(t) ==> final(a).has(t) && forall|q: Rho, u: u64, v: u64|
            val(old(a).ns@, q, x) == u as nat % md(w) && val(old(a).ns@, q, y) == v as nat % md(w) && (op is Rem ==> v as nat % md(w) != 0)
            ==> #[trigger] binop(*op, *it, u as u128, v as u128) == #[trigger] val(final(a).ns@, q, t),
{
    let ghost a0 = *a;
    if !matches!(op, BinOp::Rem) || is_signed(it) { return t_binop(a, op, it, w, x, y); }
    let t = t_rem(a, x, y);
    proof {
        assert forall|q: Rho, u: u64, v: u64| val(a0.ns@, q, x) == u as nat % md(w) && val(a0.ns@, q, y) == v as nat % md(w) && v as nat % md(w) != 0
            implies #[trigger] binop(*op, *it, u as u128, v as u128) == #[trigger] val(a.ns@, q, t) by { lemma_div(true, *it, w, u, v); }
    }
    Some(t)
}

/// The divisor of a `/` or `%` that has a value.
pub proof fn lemma_rv_nz(m: MirCrate, b: Body, fr: Frame, op: mir::BinOp, x: Operand, y: Operand, it: IntTy, w: u8, v: u64)
    requires
        w_ok(w), bits(it) == w, op is Rem || op is Div, op_ty(m, b, x) matches Some(t) && int_ty(m, t) == Some(it),
        eval_op(m, fr, y) matches Some((z, e, k)) ==> z == Val::Int(v as u128),
        eval_rv(m, b, fr, Rvalue::BinaryOp(op, x, y)) is Some,
    ensures v as nat % md(w) != 0,
{
    hide(eval_op);
    vstd::arithmetic::power2::lemma2_to64();
    assert(pow2(bits(it)) == md(w));
    vstd::arithmetic::power2::lemma_pow2_pos((bits(it) - 1) as nat);
}

} // verus!
