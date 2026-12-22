//! `<<` and `>>` of a `u128` by a word that is not known, as LLVM computes them: both halves shifted by the count mod 64 (`tv_dshv`), then bit
//! 6 of the count says whether they move by a word. MIR takes the count mod 128 (`ShlUnchecked` and `ShrUnchecked` have no other).
use crate::tv_dshv::*;
use crate::tv_select::select;
use crate::tv_term::*;
use crate::tv_wide::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{binop, bits, ival, trunc, uval};
use ctcore::syntax::{BinOp, IntTy};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// The halves, by the count's low six bits `c` and whether bit 6 is set.
pub open spec fn shv_parts(left: bool, xl: u64, xh: u64, c: u64, far: bool) -> (u64, u64) {
    if left {
        let l = op_val(Op::Shl, xl, c);
        if far { (0, l) } else { (l, dshv_val(true, xh, xl, c)) }
    } else {
        let h = op_val(Op::Shr, xh, c);
        if far { (h, 0) } else { (dshv_val(false, xl, xh, c), h) }
    }
}

pub open spec fn sh_of(left: bool) -> BinOp { if left { BinOp::Shl } else { BinOp::Shr } }

proof fn lemma_split(n: u64)
    ensures n & 63 < 64, n & 64 == 0 || n & 64 == 64, n % 128 == (n & 63) + (n & 64), n % 128 < 128,
{
    assert(n & 63 < 64 && (n & 64 == 0 || n & 64 == 64) && n % 128 == add(n & 63, n & 64)) by (bit_vector);
}

/// `binop` at a word's count.
#[verifier::spinoff_prover]
proof fn lemma_shv_binop(left: bool, u: u128, n: u64)
    ensures
        left ==> binop(sh_of(left), IntTy::U128, u, n as u128) == ((u * pow2((n % 128) as nat)) % b128()) as u128,
        !left ==> binop(sh_of(left), IntTy::U128, u, n as u128) == (u as int / pow2((n % 128) as nat) as int) as u128,
{
    reveal(binop);
    lemma_u128(u);
    lemma_u128(n as u128);
    let p = pow2((n % 128) as nat) as int;
    vstd::arithmetic::power2::lemma_pow2_pos((n % 128) as nat);
    vstd::arithmetic::div_mod::lemma_div_pos_is_pos(u as int, p);
    vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(u as int, 1, p);
    vstd::arithmetic::div_mod::lemma_div_basics(u as int);
    vstd::arithmetic::div_mod::lemma_small_mod((u as int / p) as nat, b128() as nat);
}

#[verifier::spinoff_prover]
pub proof fn lemma_shv(left: bool, xl: u64, xh: u64, n: u64)
    ensures ({
        let (lo, hi) = shv_parts(left, xl, xh, n & 63, n & 64 != 0);
        binop(sh_of(left), IntTy::U128, wide(xl, xh), n as u128) == wide(lo, hi)
    }),
{
    hide(crate::tv_dsh::dsh_val);
    let c = n & 63;
    let t = (n % 128) as u64;
    lemma_split(n);
    lemma_shv_binop(left, wide(xl, xh), n);
    vstd::arithmetic::power2::lemma2_to64();
    assert(xl * 1 == xl && xh * 1 == xh);
    assert(xh as int / 1 == xh);
    vstd::arithmetic::div_mod::lemma_small_mod(xl as nat, b64() as nat);
    if left {
        lemma_wshl(xl, xh, t);
        assert(shl_parts(xl, xh, t) == shv_parts(left, xl, xh, c, n & 64 != 0));
    } else {
        lemma_wshr(xl, xh, t);
        assert(shr_parts(xl, xh, t) == shv_parts(left, xl, xh, c, n & 64 != 0));
    }
}

/// The halves of `x << n` or `x >> n`.
#[verifier::spinoff_prover]
pub fn w_shv(a: &mut Arena, left: bool, x: (usize, usize), n: usize) -> (r: (usize, usize))
    requires old(a).wf(), has2(*old(a), x), old(a).has(n),
    ensures
        final(a).wf(), ext(*old(a), *final(a)), has2(*final(a), r),
        forall|q: Rho| #[trigger] wval(final(a).ns@, q, r) == binop(sh_of(left), IntTy::U128, wval(old(a).ns@, q, x), val(old(a).ns@, q, n) as u128),
{
    hide(op_val);
    hide(dshv_val);
    let ghost a0 = *a;
    let c = bin_c(a, Op::And, n, 63, 8);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let g = bin_c(a, Op::And, n, 64, 8);
    let ghost a2 = *a;
    proof { lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); }
    let z = bin_c(a, Op::Eq, g, 0, 8);
    let ghost a3 = *a;
    proof { lemma_ext(a2, a3); lemma_ext_trans(a0, a2, a3); }
    // `out` leaves the word whose neighbour it brings bits to
    let (near, out) = if left { (x.1, x.0) } else { (x.0, x.1) };
    let u = dshv(a, left, near, out, c);
    let ghost a4 = *a;
    proof { lemma_ext(a3, a4); lemma_ext_trans(a0, a3, a4); }
    let v = bin(a, if left { Op::Shl } else { Op::Shr }, out, c, 8);
    let ghost a5 = *a;
    proof { lemma_ext(a4, a5); lemma_ext_trans(a0, a4, a5); }
    let o = konst(a, 0);
    let ghost a6 = *a;
    proof { lemma_ext(a5, a6); lemma_ext_trans(a0, a5, a6); }
    let s = select(a, z, u, v);
    let ghost a7 = *a;
    proof { lemma_ext(a6, a7); lemma_ext_trans(a0, a6, a7); }
    let e = select(a, z, v, o);
    let r = if left { (e, s) } else { (s, e) };
    proof {
        lemma_ext(a7, *a);
        lemma_ext_trans(a0, a7, *a);
        assert forall|q: Rho| #[trigger] wval(a.ns@, q, r) == binop(sh_of(left), IntTy::U128, wval(a0.ns@, q, x), val(a0.ns@, q, n) as u128) by {
            let (xl, xh, k) = (val(a0.ns@, q, x.0), val(a0.ns@, q, x.1), val(a0.ns@, q, n));
            lemma_split(k);
            lemma_shv(left, xl, xh, k);
            assert(val(a1.ns@, q, c) == k & 63) by { reveal(op_val); }
            assert(val(a2.ns@, q, g) == k & 64) by { reveal(op_val); }
            let near0 = (k & 64) == 0;
            assert(val(a3.ns@, q, z) == b2u(near0)) by { reveal(op_val); }
            assert(val(a3.ns@, q, c) == k & 63) by { assert(a1.has(c) && a2.has(c)); }
            assert(val(a4.ns@, q, c) == k & 63 && val(a4.ns@, q, z) == b2u(near0));
            assert(val(a6.ns@, q, z) == b2u(near0) && val(a7.ns@, q, z) == b2u(near0)) by { assert(a4.has(z) && a5.has(z) && a6.has(z)); }
            assert(val(a4.ns@, q, out) == val(a0.ns@, q, out) && val(a3.ns@, q, out) == val(a0.ns@, q, out) && val(a3.ns@, q, near) == val(a0.ns@, q, near));
            let uv = dshv_val(left, val(a0.ns@, q, near), val(a0.ns@, q, out), k & 63);
            let vv = op_val(if left { Op::Shl } else { Op::Shr }, val(a0.ns@, q, out), k & 63);
            assert(val(a4.ns@, q, u) == uv);
            assert(val(a6.ns@, q, u) == uv) by { assert(a4.has(u) && a5.has(u)); }
            assert(val(a5.ns@, q, v) == vv);
            assert(val(a6.ns@, q, v) == vv && val(a7.ns@, q, v) == vv) by { assert(a5.has(v) && a6.has(v)); }
            assert(val(a6.ns@, q, o) == 0 && val(a7.ns@, q, o) == 0) by { assert(a6.has(o)); }
            assert(val(a7.ns@, q, s) == if near0 { uv } else { vv });
            assert(val(a.ns@, q, s) == val(a7.ns@, q, s)) by { assert(a7.has(s)); }
            assert(val(a.ns@, q, e) == if near0 { vv } else { 0 });
        }
    }
    r
}

} // verus!
