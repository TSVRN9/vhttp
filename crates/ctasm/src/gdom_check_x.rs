//! CT-ASM GDOM (docs/design/ct-asm.md §16.8, fill G1): the exec checks of a witness's sums (L2, L3, j2).
use crate::gdom::*;
use vstd::prelude::*;

verus! {

/// `farkas_ok`, in checked i128 arithmetic (an overflow rejects).
// SC-STUB: sc-ct-asm
pub fn farkas_x(p: &PremX, w: &FWit, g: &LFX) -> (r: bool)
    ensures r ==> farkas_ok(p@, *w, g@),
{
    false
}

/// `farkas_dead`.
// SC-STUB: sc-ct-asm
pub fn dead_x(p: &PremX, w: &FWit) -> (r: bool)
    ensures r ==> farkas_dead(p@, *w),
{
    false
}

/// `cwit_ok`.
// SC-STUB: sc-ct-asm
pub fn cwit_x(p: &PremX, w: &CWit, c: &LCX) -> (r: bool)
    ensures r ==> cwit_ok(p@, *w, c@),
{
    false
}

/// `j2_prem` (`None`: rejected).
// SC-STUB: sc-ct-asm
pub fn j2_prem_x(p: PremX, d: &Option<Vec<(EV, i128)>>, w: &Option<J2>) -> (r: Option<PremX>)
    ensures r matches Some(q) ==> q@ == j2_prem(p@, ne_view(*d), *w),
{
    None
}

} // verus!
