//! Instruction group `sse` (docs/x86/design.md §3-4): the SSE and SSE2 moves, logic, integer lanes, shuffles and
//! masks of `isa::Sse`. No row computes on floating-point values, and an aligned form at an unaligned address is
//! `None` (#GP). AST: `Sse`.
//! Source to move: phase ctasm's sem_sse, decode_sse; the last row of `isa::Sse` is new (18ce0032).
use crate::grp_sse_dec::*;
use crate::isa::*;
#[allow(unused_imports)]
use crate::prim::*;
#[cfg(verus_keep_ghost)]
use crate::state::*;
use crate::xstate::XState;
use vstd::prelude::*;

verus! {

/// The instruction whose opcode byte is `bs[n]`, after the prefixes `p`, and its whole length; `None` outside the rows.
pub open spec fn dec_sse(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> { dec_sse_at(bs, p, n) }

pub fn dec_sse_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> dec_sse(s@, p, n as nat) == Some((i, l as nat)) && n < l <= s@.len(),
{
    dec_sse_at_x(s, p, n)
}

/// The effect of `i` on `s`, whose `rip` is already the next instruction's address, and its `Rd`/`Wr` events in
/// order; `fs` is the FS base. `None` is a fault, an undefined value read, or an `i` of another group.
// SC-STUB: cl-x86-sse
pub open spec fn exec_sse(fs: u64, i: Instr, s: MState) -> Option<(MState, Seq<Leak>)> {
    None
}

/// `exec_sse` run on a concrete state: what the differential test compares with the CPU.
// SC-STUB: cl-x86-sse
pub fn exec_sse_x(fs: u64, i: &Instr, s: &mut XState) -> (r: bool)
    requires old(s).wf(),
    ensures
        final(s).wf(),
        match exec_sse(fs, *i, old(s)@) { Some((s2, _)) => r && final(s)@ == s2, None => !r },
{
    false
}

} // verus!
