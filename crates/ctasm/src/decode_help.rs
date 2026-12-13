//! Helpers shared by the A4/A5 decode groups (shift, arith, flag, sse, str): the operand width a prefix set selects,
//! which legacy prefixes a row tolerates, and the condition-code numbering. Specs with exec mirrors, as in
//! `decode_core`.
use crate::decode_core::*;
use crate::decode_ops::*;
use crate::isa::*;
use vstd::prelude::*;

verus! {

/// The width of a row that has a byte form (`byte`) and a `v` form: opcode bit 0 clear selects the byte form.
pub open spec fn sz_w(p: Pfx, byte: bool) -> Width { if byte { Width::W1 } else { opsz(p) } }

/// A byte row takes no legacy prefix; a `v` row takes 66 only (F3, F2 and 2E would be other instructions or
/// padding the subset does not read, so they reject).
pub open spec fn row_ok(p: Pfx, byte: bool) -> bool {
    if byte { !p.opsize && !p.rep && !p.repne && !p.cs } else { !p.rep && !p.repne && !p.cs }
}

/// A mod-11 r/m the SSE rows name: `Opnd::Reg(g)` is `xmm(g)` (A0 ruling R3), a memory operand is itself.
pub open spec fn xmm_of(o: Opnd) -> Opnd {
    match o { Opnd::Reg(g) => Opnd::Xmm(gpr_index(g) as u8), _ => o }
}

pub fn sz_w_x(p: Pfx, byte: bool) -> (w: Width)
    ensures w == sz_w(p, byte),
{
    if byte { Width::W1 } else { opsz_x(p) }
}

pub fn row_ok_x(p: Pfx, byte: bool) -> (r: bool)
    ensures r == row_ok(p, byte),
{
    if byte { !p.opsize && !p.rep && !p.repne && !p.cs } else { !p.rep && !p.repne && !p.cs }
}

pub fn xmm_of_x(o: Opnd) -> (r: Opnd)
    ensures r == xmm_of(o),
{
    match o {
        Opnd::Reg(g) => Opnd::Xmm(match g {
            Gpr::Rax => 0u8, Gpr::Rcx => 1, Gpr::Rdx => 2, Gpr::Rbx => 3, Gpr::Rsp => 4, Gpr::Rbp => 5, Gpr::Rsi => 6,
            Gpr::Rdi => 7, Gpr::R8 => 8, Gpr::R9 => 9, Gpr::R10 => 10, Gpr::R11 => 11, Gpr::R12 => 12, Gpr::R13 => 13,
            Gpr::R14 => 14, Gpr::R15 => 15,
        }),
        _ => o,
    }
}

/// `rebase` is the identity off the direct-target forms (the five A4/A5 groups have none).
pub open spec fn no_target(i: Instr) -> bool {
    !(i is Call) && !(i is Jmp) && !(i is Jcc)
}

} // verus!
