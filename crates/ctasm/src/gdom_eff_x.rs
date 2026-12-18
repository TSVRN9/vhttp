//! CT-ASM GDOM (docs/design/ct-asm.md §16.8, fill G2): the exec premise builders of the frame, exact effects and
//! remainders (`p_frame`, `p_xfer`, `p_rem`). `None` rejects the edge.
use crate::elf::Image;
use crate::gdom::*;
use crate::isa::Instr;
use crate::seed::Seed;
use crate::taint::*;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::gdom_prem::*;
#[cfg(verus_keep_ghost)]
use crate::judge::env;

verus! {

// SC-STUB: sc-ct-asm
pub fn p_frame_x(img: &Image, seed: &Seed, depth: u64, i: Instr, pc: u64, n: u64, a: &AbsState, b: &AbsState) -> (r: Option<PremX>)
    ensures r matches Some(p) ==> p@ == p_frame(env(*img, *seed, depth as nat), i, pc, n as nat, a@, b@),
{
    None
}

// SC-STUB: sc-ct-asm
pub fn p_xfer_x(img: &Image, seed: &Seed, depth: u64, i: Instr, pc: u64, n: u64, a: &AbsState, b: &AbsState) -> (r: Option<PremX>)
    ensures r matches Some(p) ==> p@ == p_xfer(env(*img, *seed, depth as nat), i, pc, n as nat, a@, b@),
{
    None
}

// SC-STUB: sc-ct-asm
pub fn p_rem_x(i: Instr, a: &AbsState, b: &AbsState) -> (r: Option<PremX>)
    ensures r matches Some(p) ==> p@ == p_rem(i, a@, b@),
{
    None
}

} // verus!
