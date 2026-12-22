//! Instruction group `mov` (docs/x86/design.md §3-4): MOV, MOVZX, MOVSX, MOVSXD, LEA, XCHG (63, 86-8B, 8D, 90+r,
//! B0-BF, C6/C7 /0, 0F B6/B7/BE/BF). MOV alone reads `Opnd::MemFs`, at `fs` plus the effective address; XCHG with
//! memory is implicitly locked (SDM Vol. 3A §9.1.2.1), which a single thread cannot see. AST: `Mov`, `Movx`, `Lea`,
//! `Xchg`.
//! Source to move: phase ctasm's sem_mov, decode_mov (18ce0032).
use crate::isa::*;
#[allow(unused_imports)]
use crate::prim::*;
#[cfg(verus_keep_ghost)]
use crate::state::*;
use crate::xstate::XState;
use vstd::prelude::*;

verus! {

/// The instruction whose opcode byte is `bs[n]`, after the prefixes `p`, and its whole length; `None` outside the rows.
// SC-STUB: cl-x86-mov
pub open spec fn dec_mov(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    None
}

// SC-STUB: cl-x86-mov
pub fn dec_mov_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> dec_mov(s@, p, n as nat) == Some((i, l as nat)) && n < l <= s@.len(),
{
    None
}

/// The effect of `i` on `s`, whose `rip` is already the next instruction's address, and its `Rd`/`Wr` events in
/// order; `fs` is the FS base. `None` is a fault, an undefined value read, or an `i` of another group.
// SC-STUB: cl-x86-mov
pub open spec fn exec_mov(fs: u64, i: Instr, s: MState) -> Option<(MState, Seq<Leak>)> {
    None
}

/// `exec_mov` run on a concrete state: what the differential test compares with the CPU.
// SC-STUB: cl-x86-mov
pub fn exec_mov_x(fs: u64, i: &Instr, s: &mut XState) -> (r: bool)
    requires old(s).wf(),
    ensures
        final(s).wf(),
        match exec_mov(fs, *i, old(s)@) { Some((s2, _)) => r && final(s)@ == s2, None => !r },
{
    false
}

} // verus!
