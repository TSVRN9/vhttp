//! Instruction group `str` (docs/x86/design.md §3-4): REP MOVS and REP STOS (F3 A4/A5/AA/AB), one step over `rcx`
//! elements, element by element so that overlap reads earlier writes, upwards when DF is clear and downwards from `rsi`
//! and `rdi` when it is set (SDM Vol. 2, MOVS, STOS, REP); CLD and STD (FC, FD). AST: `RepMovs`, `RepStos`, `Cld`, `Std`.
//! Source to move: phase ctasm's sem_str, decode_str (18ce0032), which has the forward direction only.
use crate::isa::*;
#[allow(unused_imports)]
use crate::prim::*;
#[cfg(verus_keep_ghost)]
use crate::state::*;
use crate::xstate::XState;
use vstd::prelude::*;

verus! {

/// The instruction whose opcode byte is `bs[n]`, after the prefixes `p`, and its whole length; `None` outside the rows.
// SC-STUB: cl-x86-str
pub open spec fn dec_str(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    None
}

// SC-STUB: cl-x86-str
pub fn dec_str_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> dec_str(s@, p, n as nat) == Some((i, l as nat)) && n < l <= s@.len(),
{
    None
}

/// The effect of `i` on `s`, whose `rip` is already the next instruction's address, and its `Rd`/`Wr` events in
/// order; `fs` is the FS base. `None` is a fault, an undefined value read, or an `i` of another group.
// SC-STUB: cl-x86-str
pub open spec fn exec_str(fs: u64, i: Instr, s: MState) -> Option<(MState, Seq<Leak>)> {
    None
}

/// `exec_str` run on a concrete state: what the differential test compares with the CPU.
// SC-STUB: cl-x86-str
pub fn exec_str_x(fs: u64, i: &Instr, s: &mut XState) -> (r: bool)
    requires old(s).wf(),
    ensures
        final(s).wf(),
        match exec_str(fs, *i, old(s)@) { Some((s2, _)) => r && final(s)@ == s2, None => !r },
{
    false
}

} // verus!
