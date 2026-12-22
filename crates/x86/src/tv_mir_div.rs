//! `/` and `%` of an unsigned integer by a power of two: the shift and the mask LLVM makes of them. Refused: a signed operand, a divisor
//! that is not a constant power of two.
use crate::tv_mir_int::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{binop, bits, signed};
use ctcore::syntax::{BinOp, IntTy};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// `k` with `c == 2^k`.
fn log2(c: u64) -> (r: Option<u64>)
    ensures r matches Some(k) ==> k < 64 && c == pow2(k as nat),
{
    let mut k: u64 = 0;
    let mut p: u64 = 1;
    proof { vstd::arithmetic::power2::lemma2_to64(); }
    while k < 63 && p != c
        invariant k <= 63, p == pow2(k as nat),
        decreases 63 - k,
    {
        proof {
            vstd::arithmetic::power2::lemma_pow2_unfold((k + 1) as nat);
            vstd::bits::lemma_u64_pow2_no_overflow((k + 1) as nat);
        }
        p = p * 2;
        k += 1;
    }
    if p == c { Some(k) } else { None }
}

/// `x / 2^k` and `x % 2^k` as terms' values.
proof fn lemma_pow2_ops(x: u64, k: u64, c: u64)
    requires k < 64, c == pow2(k as nat),
    ensures op_val(Op::Shr, x, k) == x as nat / c as nat, op_val(Op::And, x, (c - 1) as u64) == x as nat % c as nat,
{
    crate::tv_step_rot::lemma_shr_val(x, k);
    vstd::bits::lemma_u64_low_bits_mask_is_mod(x, k as nat);
    vstd::arithmetic::power2::lemma_pow2_pos(k as nat);
    let m = vstd::bits::low_bits_mask(k as nat);
    assert(m == pow2(k as nat) - 1) by { reveal(vstd::bits::low_bits_mask); }
    assert(m as u64 == (c - 1) as u64);
    assert(x & (c - 1) as u64 == x % c);
}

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

#[verifier::spinoff_prover]
pub fn t_div(a: &mut Arena, rem: bool, sg: bool, Ghost(it): Ghost<IntTy>, Ghost(w): Ghost<u8>, x: usize, y: usize) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(x), old(a).has(y), w_ok(w), bits(it) == w, sg == signed(it),
    ensures
        final(a).wf() && ext(*old(a), *final(a)),
        r matches Some(t) ==> final(a).has(t) && forall|q: Rho, u: u64, v: u64|
            val(old(a).ns@, q, x) == u as nat % md(w) && val(old(a).ns@, q, y) == v as nat % md(w)
            ==> #[trigger] binop(div_op(rem), it, u as u128, v as u128) == #[trigger] val(final(a).ns@, q, t),
{
    hide(op_val);
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    if sg { return None; }
    let c = as_const(a, y)?;
    let k = log2(c)?;
    proof { vstd::arithmetic::power2::lemma_pow2_pos(k as nat); }
    let t = if rem { bin_c(a, Op::And, x, c - 1, 8) } else { bin_c(a, Op::Shr, x, k, 8) };
    proof {
        assert forall|q: Rho, u: u64, v: u64| val(a0.ns@, q, x) == u as nat % md(w) && val(a0.ns@, q, y) == v as nat % md(w)
            implies #[trigger] binop(div_op(rem), it, u as u128, v as u128) == #[trigger] val(a.ns@, q, t) by {
            assert(val(a0.ns@, q, y) == c);
            lemma_pow2_ops(val(a0.ns@, q, x), k, c);
            lemma_div(rem, it, w, u, v);
        }
    }
    Some(t)
}

} // verus!
