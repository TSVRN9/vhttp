//! Instruction group `ctl` (docs/x86/design.md §3-4): PUSH, POP, CALL, JMP, Jcc, RET, UD2, SYSCALL, NOP, PAUSE, ENDBR64
//! (50-5F, 68, 6A, 70-7F, 8F /0, 90, C3, E8, E9, EB, FF /2 /4 /6, 0F 05, 0F 0B, 0F 1E FA, 0F 1F, 0F 80-8F). Direct targets
//! are relative to the next instruction in `dec_ctl` and absolute in `exec_ctl`. UD2 is `None`, and
//! so is SYSCALL, whose effect `step::run` takes from the environment. AST: `Push`, `Pop`, `Call`, `Jmp`, `Jcc`,
//! `Ret`, `Ud2`, `Syscall`, `Nop`.
//! Source to move: phase ctasm's sem_ctl, decode_ctl (18ce0032).
use crate::isa::*;
#[allow(unused_imports)]
use crate::prim::*;
#[cfg(verus_keep_ghost)]
use crate::state::*;
use crate::xstate::XState;
use vstd::prelude::*;

verus! {

/// The instruction whose opcode byte is `bs[n]`, after the prefixes `p`, and its whole length; `None` outside the rows.
// SC-STUB: cl-x86-ctl
pub open spec fn dec_ctl(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    None
}

// SC-STUB: cl-x86-ctl
pub fn dec_ctl_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> dec_ctl(s@, p, n as nat) == Some((i, l as nat)) && n < l <= s@.len(),
{
    None
}

/// The effect of `i` on `s`, whose `rip` is already the next instruction's address, and its `Rd`/`Wr` events in
/// order; `fs` is the FS base. `None` is a fault, an undefined value read, or an `i` of another group.
// SC-STUB: cl-x86-ctl
pub open spec fn exec_ctl(fs: u64, i: Instr, s: MState) -> Option<(MState, Seq<Leak>)> {
    None
}

/// `exec_ctl` run on a concrete state: what the differential test compares with the CPU.
// SC-STUB: cl-x86-ctl
pub fn exec_ctl_x(fs: u64, i: &Instr, s: &mut XState) -> (r: bool)
    requires old(s).wf(),
    ensures
        final(s).wf(),
        match exec_ctl(fs, *i, old(s)@) { Some((s2, _)) => r && final(s)@ == s2, None => !r },
{
    false
}

} // verus!
