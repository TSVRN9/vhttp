//! Instruction group `flag` (docs/x86/design.md §3-4): SETcc, CMOVcc, BT/BTS/BTR/BTC, BSF, BSR, TZCNT (0F 40-4F, 0F
//! 90-9F, 0F A3/AB/B3/BA/BB, 0F BC/BD). BSF/BSR of 0 is `None`: the SDM leaves the destination undefined. F3 0F BC
//! is TZCNT only on a CPU with BMI1 and BSF on another; the two agree on a nonzero source but for the flags (design
//! §3), so `exec_flag` gives TZCNT of 0 `None` as well and only the flags both define. AST: `Bit`, `Setcc`, `Cmov`,
//! `Scan`.
//! Source to move: phase ctasm's sem_flag, decode_flag; `Scan` is new (18ce0032).
use crate::isa::*;
#[allow(unused_imports)]
use crate::prim::*;
#[cfg(verus_keep_ghost)]
use crate::state::*;
use crate::xstate::XState;
use vstd::prelude::*;

verus! {

/// The instruction whose opcode byte is `bs[n]`, after the prefixes `p`, and its whole length; `None` outside the rows.
// SC-STUB: cl-x86-flag
pub open spec fn dec_flag(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    None
}

// SC-STUB: cl-x86-flag
pub fn dec_flag_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> dec_flag(s@, p, n as nat) == Some((i, l as nat)) && n < l <= s@.len(),
{
    None
}

/// The effect of `i` on `s`, whose `rip` is already the next instruction's address, and its `Rd`/`Wr` events in
/// order; `fs` is the FS base. `None` is a fault, an undefined value read, or an `i` of another group.
// SC-STUB: cl-x86-flag
pub open spec fn exec_flag(fs: u64, i: Instr, s: MState) -> Option<(MState, Seq<Leak>)> {
    None
}

/// `exec_flag` run on a concrete state: what the differential test compares with the CPU.
// SC-STUB: cl-x86-flag
pub fn exec_flag_x(fs: u64, i: &Instr, s: &mut XState) -> (r: bool)
    requires old(s).wf(),
    ensures
        final(s).wf(),
        match exec_flag(fs, *i, old(s)@) { Some((s2, _)) => r && final(s)@ == s2, None => !r },
{
    false
}

} // verus!
