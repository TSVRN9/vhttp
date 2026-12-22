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

#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_bound};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma2_to64, lemma2_to64_rest, lemma_pow2_pos, lemma_pow2_strictly_increases, lemma_pow2_unfold, pow2};
#[cfg(verus_keep_ghost)]
use vstd::bits::{lemma_u64_shl_is_mul, lemma_u64_shr_is_div};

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

/// `sat_shl` is the shift, `u64::MAX` when it overflows.
proof fn lemma_sat_shl(v: u64, n: nat)
    ensures
        sat_shl(v, n) == if v * pow2(n) > u64::MAX { u64::MAX as int } else { v * pow2(n) },
    decreases n,
{
    if n == 0 {
        lemma2_to64();
    } else {
        let m = (n - 1) as nat;
        lemma_sat_shl(v, m);
        lemma_pow2_unfold(n);
        assert(v * pow2(n) == 2 * (v * pow2(m))) by (nonlinear_arith)
            requires
                pow2(n) == 2 * pow2(m),
        ;
    }
}

/// `sat_shl`, with no loop.
pub fn shl_sat(v: u64, n: u32) -> (r: u64)
    ensures
        r == sat_shl(v, n as nat),
{
    proof {
        lemma_sat_shl(v, n as nat);
    }
    if v == 0 {
        return 0;
    }
    if n >= 64 {
        proof {
            lemma2_to64_rest();
            if n > 64 {
                lemma_pow2_strictly_increases(64, n as nat);
            }
            assert(v * pow2(n as nat) >= pow2(n as nat)) by (nonlinear_arith)
                requires
                    v >= 1,
            ;
        }
        return u64::MAX;
    }
    let ghost p = pow2(n as nat) as int;
    proof {
        lemma_pow2_pos(n as nat);
        lemma_u64_shr_is_div(u64::MAX, n as u64);
        lemma_fundamental_div_mod(u64::MAX as int, p);
        lemma_mod_bound(u64::MAX as int, p);
    }
    if v > (u64::MAX >> n) {
        proof {
            let q = u64::MAX as int / p;
            assert(v * p > u64::MAX) by (nonlinear_arith)
                requires
                    v >= q + 1,
                    u64::MAX == p * q + u64::MAX as int % p,
                    u64::MAX as int % p < p,
                    p > 0,
            ;
        }
        u64::MAX
    } else {
        proof {
            let q = u64::MAX as int / p;
            assert(v * p <= u64::MAX) by (nonlinear_arith)
                requires
                    v <= q,
                    u64::MAX == p * q + u64::MAX as int % p,
                    u64::MAX as int % p >= 0,
                    p > 0,
            ;
            lemma_u64_shl_is_mul(v, n as u64);
        }
        v << n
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
