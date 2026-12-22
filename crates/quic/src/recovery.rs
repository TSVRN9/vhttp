//! RFC 9002 loss detection and congestion control (`RecoveryApi`, fill QREC): the connection's recovery is
//! `spaces::RecSpaces` (QC-6b), with its `state::Recovery` per path and its sent-record stores per space.
use vstd::prelude::*;

pub mod lost;
pub mod path_state;
pub mod pc;
pub mod slots;
pub mod state;
pub mod api_impl;
pub mod spaces;

verus! {

/// `x + y`, saturating.
pub open spec fn sat_add(x: u64, y: u64) -> u64 {
    if x + y > u64::MAX {
        u64::MAX
    } else {
        (x + y) as u64
    }
}

/// `v << n`, saturating: `n` saturating doublings.
pub open spec fn sat_shl(v: u64, n: nat) -> u64
    decreases n,
{
    if n == 0 {
        v
    } else {
        sat_add(sat_shl(v, (n - 1) as nat), sat_shl(v, (n - 1) as nat))
    }
}

/// `sat_shl` is the shift by `n`, clamped.
proof fn lemma_shl_pow2(v: u64, n: nat)
    ensures
        sat_shl(v, n) as int == if v * vstd::arithmetic::power2::pow2(n) <= u64::MAX {
            v * vstd::arithmetic::power2::pow2(n)
        } else {
            u64::MAX as int
        },
    decreases n,
{
    use vstd::arithmetic::power2::*;
    if n == 0 {
        lemma2_to64();
        assert(v * pow2(0) == v) by (nonlinear_arith)
            requires
                pow2(0) == 1,
        ;
    } else {
        lemma_shl_pow2(v, (n - 1) as nat);
        lemma_pow2_unfold(n);
        assert(v * pow2(n) == 2 * (v * pow2((n - 1) as nat))) by (nonlinear_arith)
            requires
                pow2(n) == 2 * pow2((n - 1) as nat),
        ;
    }
}

/// `sat_shl` in one shift (the PTO backoff, RFC 9002 §6.2.1).
pub fn shl_sat(v: u64, n: u32) -> (r: u64)
    requires
        n <= 64,
    ensures
        r == sat_shl(v, n as nat),
{
    proof {
        use vstd::arithmetic::power2::*;
        lemma_shl_pow2(v, n as nat);
        lemma2_to64();
        if n < 64 {
            let p = pow2(n as nat) as int;
            lemma_pow2_strictly_increases(n as nat, 64);
            lemma_pow2_pos(n as nat);
            vstd::bits::lemma_u64_shr_is_div(u64::MAX, n as u64);
            assert(v <= u64::MAX as int / p <==> v * p <= u64::MAX) by (nonlinear_arith)
                requires
                    p > 0,
            ;
            if v * p <= u64::MAX {
                vstd::bits::lemma_u64_shl_is_mul(v, n as u64);
            }
        } else {
            assert(v * pow2(64) > u64::MAX || v == 0) by (nonlinear_arith)
                requires
                    pow2(64) == 0x1_0000_0000_0000_0000,
            ;
        }
    }
    if v == 0 {
        0
    } else if n >= 64 || v > u64::MAX >> (n as u64) {
        u64::MAX
    } else {
        v << (n as u64)
    }
}

pub proof fn lemma_shl_grows(v: u64, a: nat, b: nat)
    requires
        a <= b,
    ensures
        sat_shl(v, a) <= sat_shl(v, b),
    decreases b - a,
{
    if a < b {
        lemma_shl_grows(v, a, (b - 1) as nat);
    }
}

} // verus!
