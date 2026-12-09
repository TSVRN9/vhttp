//! Inference (docs/design/ct-asm.md §6.3, §8, §9): the worklist fixpoint that builds a root's certificate, with
//! context-sensitive call re-analysis, loop widening and an explicit fuel. Unproved beyond termination and memory
//! safety: `judge::check_cert` validates whatever it returns. `Err` names the pc and the rule that failed, or fuel.
use crate::elf::Image;
use crate::seed::Seed;
use crate::taint::Cert;
use ctmir::pipeline::cat;
use vstd::prelude::*;

verus! {

// SC-STUB: sc-ct-asm
pub fn infer(img: &Image, sym: u64, seed: &Seed, fuel: u64) -> (r: Result<Cert, Vec<u8>>) {
    Err(cat(b"ctasm: infer not implemented (sc-ct-asm)", b""))
}

} // verus!
