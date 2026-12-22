//! Instruction group `arith` (docs/x86/design.md §3-4): NOT NEG INC DEC BSWAP MUL IMUL DIV IDIV CBW/CWDE/CDQE
//! CWD/CDQ/CQO (69, 6B, 98, 99, F6/F7 /2-/7, FE/FF /0 /1, 0F AF, 0F C8+r). DIV and IDIV are `None` on #DE. AST:
//! `Un`, `MulDiv`, `Imul`, `Conv`, `Cwd`.
//! Source to move: phase ctasm's sem_arith, decode_arith; DIV, IDIV, `Conv` and `Cwd` are new (18ce0032).
use crate::isa::*;
#[allow(unused_imports)]
use crate::prim::*;
#[cfg(verus_keep_ghost)]
use crate::state::*;
use crate::xstate::XState;
use vstd::prelude::*;

verus! {

/// The instruction whose opcode byte is `bs[n]`, after the prefixes `p`, and its whole length; `None` outside the rows.
// SC-STUB: cl-x86-arith
pub open spec fn dec_arith(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    None
}

// SC-STUB: cl-x86-arith
pub fn dec_arith_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> dec_arith(s@, p, n as nat) == Some((i, l as nat)) && n < l <= s@.len(),
{
    None
}

/// The effect of `i` on `s`, whose `rip` is already the next instruction's address, and its `Rd`/`Wr` events in
/// order; `fs` is the FS base. `None` is a fault, an undefined value read, or an `i` of another group.
// SC-STUB: cl-x86-arith
pub open spec fn exec_arith(fs: u64, i: Instr, s: MState) -> Option<(MState, Seq<Leak>)> {
    None
}

/// `exec_arith` run on a concrete state: what the differential test compares with the CPU.
// SC-STUB: cl-x86-arith
pub fn exec_arith_x(fs: u64, i: &Instr, s: &mut XState) -> (r: bool)
    requires old(s).wf(),
    ensures
        final(s).wf(),
        match exec_arith(fs, *i, old(s)@) { Some((s2, _)) => r && final(s)@ == s2, None => !r },
{
    false
}

} // verus!
