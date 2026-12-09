//! The judgement (docs/design/ct-asm.md §6.2, CTASM-R7): `cert_ok` holds when the certificate is an inductive
//! invariant of the root's code under its seed and every reachable instruction meets the control, memory and
//! variable-time rules. `check_cert` decides it. The judgement task proves `theorem_cert_ct`:
//! `cert_ok(img, sym, seed, cert) ==> ct_asm(img, sym, seed, cert.depth)` (no bodiless proof fn is declared before
//! the proof exists).
use crate::elf::Image;
use crate::seed::Seed;
use crate::taint::Cert;
use vstd::prelude::*;

verus! {

// SC-STUB: sc-ct-asm
pub open spec fn cert_ok(img: Image, sym: u64, seed: Seed, cert: Cert) -> bool { false }

/// Validate `cert` for the root at `sym`.
// SC-STUB: sc-ct-asm
pub fn check_cert(img: &Image, sym: u64, seed: &Seed, cert: &Cert) -> (r: bool)
    ensures r ==> cert_ok(*img, sym, *seed, *cert),
{
    false
}

} // verus!
