//! Helpers shared by the A4/A5 decode groups (shift, arith, flag, sse, str): the operand width a prefix set selects,
//! which legacy prefixes a row tolerates, and the condition-code numbering. Specs with exec mirrors, as in
//! `decode_core`.
use crate::decode_core::*;
use crate::isa::*;
use vstd::prelude::*;

verus! {

/// The `v` operand size of SDM Vol. 2 §2.2.1.2 / Table 2-4 (REX.W wins over 66): 8, else 2 under 66, else 4.
pub open spec fn vw(p: Pfx) -> Width {
    if rex_bit(p, 3) == 1u8 { Width::W8 } else if p.opsize { Width::W2 } else { Width::W4 }
}

/// The width of a row that has a byte form (`byte`) and a `v` form: opcode bit 0 clear selects the byte form.
pub open spec fn sz_w(p: Pfx, byte: bool) -> Width { if byte { Width::W1 } else { vw(p) } }

/// A byte row takes no legacy prefix; a `v` row takes 66 only (F3, F2 and 2E would be other instructions or
/// padding the subset does not read, so they reject).
pub open spec fn row_ok(p: Pfx, byte: bool) -> bool {
    if byte { !p.opsize && !p.rep && !p.repne && !p.cs } else { !p.rep && !p.repne && !p.cs }
}

/// The width of the immediate of an `Iz` operand (SDM Vol. 2 §3.1.1.2): 16 bits under a 16-bit operand, else 32 (sign-
/// extended to 64 for REX.W); `Ib` operands are read at `W1` by the row.
pub open spec fn imm_w(w: Width) -> Width {
    if w == Width::W1 { Width::W1 } else if w == Width::W2 { Width::W2 } else { Width::W4 }
}

/// A mod-11 r/m the SSE rows name: `Opnd::Reg(g)` is `xmm(g)` (A0 ruling R3), a memory operand is itself.
pub open spec fn xmm_of(o: Opnd) -> Opnd {
    match o { Opnd::Reg(g) => Opnd::Xmm(gpr_index(g) as u8), _ => o }
}

/// The condition code `tttn` (SDM Vol. 1 Appendix B, Table B-1), low four opcode bits.
pub open spec fn cond_of(n: u8) -> Cond {
    match n % 16 {
        0 => Cond::O, 1 => Cond::No, 2 => Cond::B, 3 => Cond::Ae, 4 => Cond::E, 5 => Cond::Ne, 6 => Cond::Be,
        7 => Cond::A, 8 => Cond::S, 9 => Cond::Ns, 10 => Cond::P, 11 => Cond::Np, 12 => Cond::L, 13 => Cond::Ge,
        14 => Cond::Le, _ => Cond::G,
    }
}

pub fn vw_x(p: Pfx) -> (w: Width)
    ensures w == vw(p),
{
    if rex_bit_x(p, 3) == 1u8 { Width::W8 } else if p.opsize { Width::W2 } else { Width::W4 }
}

pub fn sz_w_x(p: Pfx, byte: bool) -> (w: Width)
    ensures w == sz_w(p, byte),
{
    if byte { Width::W1 } else { vw_x(p) }
}

pub fn row_ok_x(p: Pfx, byte: bool) -> (r: bool)
    ensures r == row_ok(p, byte),
{
    if byte { !p.opsize && !p.rep && !p.repne && !p.cs } else { !p.rep && !p.repne && !p.cs }
}

pub fn imm_w_x(w: Width) -> (r: Width)
    ensures r == imm_w(w),
{
    match w { Width::W1 => Width::W1, Width::W2 => Width::W2, _ => Width::W4 }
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

pub fn cond_of_x(n: u8) -> (c: Cond)
    ensures c == cond_of(n),
{
    match n % 16 {
        0 => Cond::O, 1 => Cond::No, 2 => Cond::B, 3 => Cond::Ae, 4 => Cond::E, 5 => Cond::Ne, 6 => Cond::Be,
        7 => Cond::A, 8 => Cond::S, 9 => Cond::Ns, 10 => Cond::P, 11 => Cond::Np, 12 => Cond::L, 13 => Cond::Ge,
        14 => Cond::Le, _ => Cond::G,
    }
}

/// `rebase` is the identity off the direct-target forms (the five A4/A5 groups have none).
pub open spec fn no_target(i: Instr) -> bool {
    !(i is Call) && !(i is Jmp) && !(i is Jcc)
}

} // verus!
