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
#[cfg(verus_keep_ghost)]
pub mod riding;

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
