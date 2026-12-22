//! Instruction group `alu` (docs/x86/design.md §3-4): ADD OR ADC SBB AND SUB XOR CMP TEST (00-3D, 80/81/83, 84/85,
//! A8/A9). AST: `Alu`.
//! Source to move: phase ctasm's sem_alu, decode_alu (18ce0032).
use crate::isa::*;
#[allow(unused_imports)]
use crate::prim::*;
#[cfg(verus_keep_ghost)]
use crate::state::*;
use crate::xstate::XState;
use vstd::prelude::*;

verus! {

/// The instruction whose opcode byte is `bs[n]`, after the prefixes `p`, and its whole length; `None` outside the rows.
// SC-STUB: cl-x86-alu
pub open spec fn dec_alu(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    None
}

// SC-STUB: cl-x86-alu
pub fn dec_alu_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> dec_alu(s@, p, n as nat) == Some((i, l as nat)) && n < l <= s@.len(),
{
    None
}

/// The effect of `i` on `s`, whose `rip` is already the next instruction's address, and its `Rd`/`Wr` events in
/// order; `fs` is the FS base. `None` is a fault, an undefined value read, or an `i` of another group.
// SC-STUB: cl-x86-alu
pub open spec fn exec_alu(fs: u64, i: Instr, s: MState) -> Option<(MState, Seq<Leak>)> {
    None
}

/// `exec_alu` run on a concrete state: what the differential test compares with the CPU.
// SC-STUB: cl-x86-alu
pub fn exec_alu_x(fs: u64, i: &Instr, s: &mut XState) -> (r: bool)
    requires old(s).wf(),
    ensures
        final(s).wf(),
        match exec_alu(fs, *i, old(s)@) { Some((s2, _)) => r && final(s)@ == s2, None => !r },
{
    false
}

} // verus!
