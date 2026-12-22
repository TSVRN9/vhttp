//! Instruction group `shift` (docs/x86/design.md §3-4): SHL SHR SAR ROL ROR RCL RCR SHLD SHRD (C0/C1, D0-D3, 0F
//! A4/A5/AC/AD), counts masked and flags undefined as the SDM says. AST: `Sh`, `Shd`.
//! Source to move: phase ctasm's sem_shift, sem_core (the shift helpers), decode_shift (18ce0032).
use crate::isa::*;
#[allow(unused_imports)]
use crate::prim::*;
#[cfg(verus_keep_ghost)]
use crate::state::*;
use crate::xstate::XState;
use vstd::prelude::*;

verus! {

/// The instruction whose opcode byte is `bs[n]`, after the prefixes `p`, and its whole length; `None` outside the rows.
// SC-STUB: cl-x86-shift
pub open spec fn dec_shift(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    None
}

// SC-STUB: cl-x86-shift
pub fn dec_shift_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> dec_shift(s@, p, n as nat) == Some((i, l as nat)) && n < l <= s@.len(),
{
    None
}

/// The effect of `i` on `s`, whose `rip` is already the next instruction's address, and its `Rd`/`Wr` events in
/// order; `fs` is the FS base. `None` is a fault, an undefined value read, or an `i` of another group.
// SC-STUB: cl-x86-shift
pub open spec fn exec_shift(fs: u64, i: Instr, s: MState) -> Option<(MState, Seq<Leak>)> {
    None
}

/// `exec_shift` run on a concrete state: what the differential test compares with the CPU.
// SC-STUB: cl-x86-shift
pub fn exec_shift_x(fs: u64, i: &Instr, s: &mut XState) -> (r: bool)
    requires old(s).wf(),
    ensures
        final(s).wf(),
        match exec_shift(fs, *i, old(s)@) { Some((s2, _)) => r && final(s)@ == s2, None => !r },
{
    false
}

} // verus!
