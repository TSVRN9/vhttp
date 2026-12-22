//! The word a double shift by a count that is not known makes, for SHLD, SHRD, ROL and ROR by CL and for MIR's shifts of a 128-bit integer
//! by a variable. `t` is below 64: `(x << t) | ((y >> 1) >> (63 - t))`, and mirrored to the right. The shift by one first makes a count of 0
//! bring in no bit, where `y >> (64 - t)` would bring in all.
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::tv_dsh::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// `x` shifted by `t`, the bits of `y` brought in; `x` for 0.
pub open spec fn dshv_val(left: bool, x: u64, y: u64, t: u64) -> u64 {
    if t == 0 { x } else if left { dsh_val(y, x, (64 - t) as u64) as u64 } else { dsh_val(x, y, t) as u64 }
}

pub proof fn lemma_shl_bits(x: u64, t: u64)
    requires t < 64,
    ensures op_val(Op::Shl, x, t) == x << t, op_val(Op::Shr, x, t) == x >> t,
{
    crate::tv_step_rot::lemma_shl_val(x, t);
    crate::tv_step_rot::lemma_shr_val(x, t);
    vstd::bits::lemma_u64_shr_is_div(x, t);
    if t > 0 { crate::tv_step_rot::lemma_shl64(x, t); } else {
        vstd::arithmetic::power2::lemma2_to64();
        assert(x << 0u64 == x) by (bit_vector);
        vstd::arithmetic::div_mod::lemma_small_mod(x as nat, 0x1_0000_0000_0000_0000);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_dshv(left: bool, x: u64, y: u64, t: u64)
    requires t < 64,
    ensures
        t ^ 63 < 64,
        left ==> op_val(Op::Or, op_val(Op::Shl, x, t), op_val(Op::Shr, op_val(Op::Shr, y, 1), t ^ 63)) == dshv_val(left, x, y, t),
        !left ==> op_val(Op::Or, op_val(Op::Shr, x, t), op_val(Op::Shl, op_val(Op::Shl, y, 1), t ^ 63)) == dshv_val(left, x, y, t),
{
    hide(dsh_val);
    let s = t ^ 63;
    let k = sub(64, t);
    assert(t < 64 ==> (t ^ 63) < 64) by (bit_vector);
    lemma_shl_bits(x, t);
    lemma_shl_bits(y, 1);
    lemma_shl_bits(y >> 1, s);
    lemma_shl_bits(y << 1, s);
    if t == 0 {
        assert((x << t) | ((y >> 1) >> s) == x && (x >> t) | ((y << 1) << s) == x) by (bit_vector) requires t == 0, s == t ^ 63;
    } else {
        assert((y >> 1) >> s == y >> k && (y << 1) << s == y << k) by (bit_vector) requires 0 < t < 64, s == t ^ 63, k == sub(64, t);
        lemma_shl_bits(y, k);
        if left { lemma_dsh(y, x, k); } else { lemma_dsh(x, y, t); }
    }
}

/// The term of `dshv_val`, the count a term below 64.
#[verifier::spinoff_prover]
pub fn dshv(a: &mut Arena, left: bool, x: usize, y: usize, t: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(x), old(a).has(y), old(a).has(t),
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho| val(old(a).ns@, q, t) < 64 ==>
            #[trigger] val(final(a).ns@, q, r) == dshv_val(left, val(old(a).ns@, q, x), val(old(a).ns@, q, y), val(old(a).ns@, q, t)),
{
    hide(op_val);
    let ghost a0 = *a;
    let u = bin(a, if left { Op::Shl } else { Op::Shr }, x, t, 8);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let h = bin_c(a, if left { Op::Shr } else { Op::Shl }, y, 1, 8);
    let ghost a2 = *a;
    proof { lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); }
    let s = bin_c(a, Op::Xor, t, 63, 8);
    let ghost a3 = *a;
    proof { lemma_ext(a2, a3); lemma_ext_trans(a0, a2, a3); }
    let v = bin(a, if left { Op::Shr } else { Op::Shl }, h, s, 8);
    let ghost a4 = *a;
    proof { lemma_ext(a3, a4); lemma_ext_trans(a0, a3, a4); }
    let r = bin(a, Op::Or, u, v, 8);
    proof {
        lemma_ext_trans(a0, a4, *a);
        assert forall|q: Rho| val(a0.ns@, q, t) < 64 implies
            #[trigger] val(a.ns@, q, r) == dshv_val(left, val(a0.ns@, q, x), val(a0.ns@, q, y), val(a0.ns@, q, t)) by {
            let c = val(a0.ns@, q, t);
            lemma_dshv(left, val(a0.ns@, q, x), val(a0.ns@, q, y), c);
            assert(val(a3.ns@, q, s) == c ^ 63) by { reveal(op_val); }
            assert(val(a4.ns@, q, u) == val(a1.ns@, q, u)) by { assert(a1.has(u) && a2.has(u) && a3.has(u)); }
            assert(val(a3.ns@, q, h) == val(a2.ns@, q, h));
        }
    }
    r
}

/// All ones but bit 0, rotated left, is all ones but bit `t`: what LLVM makes of `!(1 << t)`.
#[verifier::spinoff_prover]
pub proof fn lemma_hole(t: u64)
    requires t < 64,
    ensures
        op_val(Op::Xor, op_val(Op::Shl, 1, t), 0xffff_ffff_ffff_ffff) == dshv_val(true, 0xffff_ffff_ffff_fffe, 0xffff_ffff_ffff_fffe, t),
{
    let x = 0xffff_ffff_ffff_fffeu64;
    lemma_dshv(true, x, x, t);
    let s = t ^ 63;
    lemma_shl_bits(x, t);
    lemma_shl_bits(x, 1);
    lemma_shl_bits(x >> 1, s);
    lemma_shl_bits(1, t);
    assert((x << t) | ((x >> 1) >> s) == (1u64 << t) ^ 0xffff_ffff_ffff_ffff) by (bit_vector) requires x == 0xffff_ffff_ffff_fffeu64, t < 64, s == t ^ 63;
}

} // verus!
