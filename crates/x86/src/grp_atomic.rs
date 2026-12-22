//! Instruction group `atomic` (docs/x86/design.md §3-4): LOCK ALU, INC, DEC, XADD, CMPXCHG on memory (F0 with 00-3D,
//! 80/81/83, FE/FF /0 /1, 0F B0/B1, 0F C0/C1). One thread runs, so each is its unlocked read-modify-write (SDM Vol.
//! 3A §9.1.2); CMPXCHG writes its destination on both outcomes. AST: `Atomic`.
//! Source to move: none, the group is new.
use crate::isa::*;
#[allow(unused_imports)]
use crate::prim::*;
#[cfg(verus_keep_ghost)]
use crate::state::*;
use crate::xstate::XState;
use vstd::prelude::*;

verus! {

/// The instruction whose opcode byte is `bs[n]`, after the prefixes `p`, and its whole length; `None` outside the rows.
// SC-STUB: cl-x86-atomic
pub open spec fn dec_atomic(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    None
}

// SC-STUB: cl-x86-atomic
pub fn dec_atomic_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> dec_atomic(s@, p, n as nat) == Some((i, l as nat)) && n < l <= s@.len(),
{
    None
}

/// The effect of `i` on `s`, whose `rip` is already the next instruction's address, and its `Rd`/`Wr` events in
/// order; `fs` is the FS base. `None` is a fault, an undefined value read, or an `i` of another group.
// SC-STUB: cl-x86-atomic
pub open spec fn exec_atomic(fs: u64, i: Instr, s: MState) -> Option<(MState, Seq<Leak>)> {
    None
}

/// `exec_atomic` run on a concrete state: what the differential test compares with the CPU.
// SC-STUB: cl-x86-atomic
pub fn exec_atomic_x(fs: u64, i: &Instr, s: &mut XState) -> (r: bool)
    requires old(s).wf(),
    ensures
        final(s).wf(),
        match exec_atomic(fs, *i, old(s)@) { Some((s2, _)) => r && final(s)@ == s2, None => !r },
{
    false
}

} // verus!
