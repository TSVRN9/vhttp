//! The word a double shift makes: `x >> t` with the low `t` bits of `y` above it. SHRD, SHLD and the constant shifts of MIR's 128-bit
//! integers build it here.
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// `x / 2^t + y * 2^(64 - t)`, cut to a word, for `0 < t < 64`.
pub open spec fn dsh_val(x: u64, y: u64, t: u64) -> int { x as int / pow2(t as nat) as int + wrap(y * pow2((64 - t) as nat)) }

/// The two parts do not overlap, so OR adds them.
#[verifier::spinoff_prover]
pub proof fn lemma_dsh(x: u64, y: u64, t: u64)
    requires 0 < t < 64,
    ensures
        op_val(Op::Or, op_val(Op::Shr, x, t), op_val(Op::Shl, y, (64 - t) as u64)) == dsh_val(x, y, t),
        op_val(Op::Or, op_val(Op::Shl, y, (64 - t) as u64), op_val(Op::Shr, x, t)) == dsh_val(x, y, t),
        0 <= dsh_val(x, y, t) <= u64::MAX,
{
    let k = (64 - t) as u64;
    crate::tv_step_rot::lemma_shl64(y, k);
    crate::tv_step_rot::lemma_shl_val(y, k);
    crate::tv_step_rot::lemma_shr_val(x, t);
    vstd::bits::lemma_u64_shr_is_div(x, t);
    let (u, v) = (x >> t, y << k);
    assert(u | v == add(u, v) && v | u == u | v && u <= sub(0xffff_ffff_ffff_ffff, v)) by (bit_vector)
        requires 0 < t < 64, k == sub(64, t), u == x >> t, v == y << k;
}

/// The term of `dsh_val`.
#[verifier::spinoff_prover]
pub fn dsh(a: &mut Arena, x: usize, y: usize, t: u64) -> (r: usize)
    requires old(a).wf(), old(a).has(x), old(a).has(y), 0 < t < 64,
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == dsh_val(val(old(a).ns@, q, x), val(old(a).ns@, q, y), t),
{
    hide(op_val);
    let ghost a0 = *a;
    let u = bin_c(a, Op::Shr, x, t, 8);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let v = bin_c(a, Op::Shl, y, 64 - t, 8);
    let ghost a2 = *a;
    proof { lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); }
    let r = bin(a, Op::Or, u, v, 8);
    proof {
        lemma_ext_trans(a0, a2, *a);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == dsh_val(val(a0.ns@, q, x), val(a0.ns@, q, y), t) by {
            lemma_dsh(val(a0.ns@, q, x), val(a0.ns@, q, y), t);
        }
    }
    r
}

} // verus!
