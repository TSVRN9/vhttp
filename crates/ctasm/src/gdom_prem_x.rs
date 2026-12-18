//! CT-ASM GDOM (docs/design/ct-asm.md §16.8, fill G4): `gprem`'s exec form, the parts of G2 and G3 concatenated.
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
pub fn gprem_x(img: &Image, seed: &Seed, depth: u64, i: Instr, pc: u64, n: u64, a: &AbsState, g: &GRel, j: usize, b: &AbsState) -> (r: Option<PremX>)
    ensures r matches Some(p) ==> p@ == gprem(env(*img, *seed, depth as nat), i, pc, n as nat, a@, g@, j as int, b@),
{
    None
}

} // verus!
