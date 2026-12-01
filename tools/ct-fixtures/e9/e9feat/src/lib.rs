//! Feature-gated code (carryover fd6-feature-cfg): `feature` predicates are allowed, and the run is refused unless
//! the shipped compile's feature values equal every Verus-configuration compile's (`Features`) and are not the dev-only
//! `test-support` (`DevFeature`). scripts/ct-check.sh dumps it with `--features x` (and with none, and with
//! `test-support`) and records it the same three ways.
#![allow(unused)]
use vstd::prelude::*;

verus! {

#[cfg(feature = "x")]
#[inline(never)]
pub fn gated(a: u8) -> u8 { a }

#[inline(never)]
#[cfg_attr(feature = "x", allow(unused_variables))]
pub fn kept(a: u8) -> u8 {
    let k: bool = cfg!(feature = "x");
    a
}

} // verus!
