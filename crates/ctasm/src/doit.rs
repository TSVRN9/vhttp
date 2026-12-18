//! The variable-time table (docs/design/ct-asm.md §5.4, CTASM-R4): `doit(i)` holds when `i` is on Intel's Data
//! Operand Independent Timing list, transcribed from "Data Operand Independent Timing Instructions" (Intel, document
//! ID 768547, "Table 1: Documented Data Operand Independent Timing Instructions", page updated 2/23/2026; the policy
//! page is "Data Operand Independent Timing Instruction Set Architecture (ISA) Guidance", ID 768873, updated
//! 11/13/2026). An instruction off the list leaks its data operands (`sem::Leak::Vt`), so the judgement rejects it on
//! a secret operand. That the list holds on the CPU (with DOITM set) is premise P-CPU, not this spec.
//! A form is true only if the table names its mnemonic and opcode; everything else is false, the conservative
//! direction. Off the table (so false): XCHG, NOP, UD2, JMP, Jcc, CALL, RET, DIV, IDIV, RCL, RCR, BSF, BSR, XADD,
//! SSE MOVSD (the table's MOVSD and MOVSQ are the string forms, opcode A5), MOVUPD, XORPD, PSRAQ, `rep movsq` and
//! `rep stosq` (the table names REP_MOVSB/D/W and REP_STOSB/D/W only).
#[cfg(verus_keep_ghost)]
use crate::isa::*;
use vstd::prelude::*;

verus! {

/// `Sse` rows by mnemonic. `PsImm` is decided by its kind (`doit_ps`).
pub open spec fn doit_sse(op: Sse, ps: PsKind) -> bool {
    match op {
        Sse::Movd | Sse::Movq | Sse::Movaps | Sse::Movups | Sse::Movdqa | Sse::Movdqu => true, // MOVD, MOVQ, MOVAPS, MOVUPS, MOVDQA, MOVDQU
        Sse::Pxor | Sse::Pand | Sse::Pandn | Sse::Por | Sse::Xorps => true, // PXOR, PAND, PANDN, POR, XORPS
        Sse::Punpcklbw | Sse::Punpcklwd | Sse::Punpckldq | Sse::Punpcklqdq | Sse::Punpckhbw | Sse::Punpckhdq => true, // PUNPCK*
        Sse::Pcmpeqb | Sse::Pcmpeqd | Sse::Pcmpgtb | Sse::Packuswb | Sse::Paddb | Sse::Paddq => true, // PCMPEQD, PCMPEQB, PCMPGTB, PACKUSWB, PADDB, PADDQ
        Sse::Pshufd | Sse::Pshuflw | Sse::Pshufhw | Sse::Pinsrw | Sse::Pmovmskb => true, // PSHUFD, PSHUFLW, PSHUFHW, PINSRW, PMOVMSKB
        Sse::PsImm => doit_ps(ps),
        Sse::Movsd | Sse::Movupd | Sse::Xorpd => false, // not named (MOVSD is the string form; no MOVUPD, XORPD)
    }
}

/// PSLLW/D/Q, PSRLW/D/Q, PSRAW/D, PSLLDQ, PSRLDQ are named; PSRAQ is not.
pub open spec fn doit_ps(ps: PsKind) -> bool {
    match ps {
        PsKind::Sll(n) | PsKind::Srl(n) => n == 2 || n == 4 || n == 8, // PSLLW/D/Q, PSRLW/D/Q
        PsKind::Sra(n) => n == 2 || n == 4,                            // PSRAW, PSRAD
        PsKind::Slldq | PsKind::Srldq => true,                         // PSLLDQ, PSRLDQ
    }
}

pub open spec fn doit(i: Instr) -> bool {
    match i {
        Instr::Alu { .. } => true,    // ADC, ADD, AND, CMP, OR, SBB, SUB, TEST, XOR
        Instr::Mov { .. } => true,    // MOV
        Instr::Movx { .. } => true,   // MOVSX, MOVSXD, MOVZX
        Instr::Lea { .. } => true,    // LEA
        Instr::Sh { op, .. } => !(op is Rcl || op is Rcr), // ROL, ROR, SAR, SHL, SHR (no RCL, RCR)
        Instr::Shd { .. } => true,    // SHLD, SHRD
        Instr::Un { .. } => true,     // NOT, NEG, INC, DEC, BSWAP
        Instr::MulDiv { op, .. } => op is Mul || op is Imul, // MUL, IMUL (no DIV, IDIV)
        Instr::Imul { .. } => true,   // IMUL
        Instr::Bit { .. } => true,    // BT, BTC, BTR, BTS
        Instr::Setcc { .. } => true,  // SETB .. SETZ (all 16 conditions)
        Instr::Cmov { .. } => true,   // CMOVB .. CMOVZ (all 16 conditions)
        Instr::Push { .. } => true,   // PUSH
        Instr::Pop { .. } => true,    // POP
        Instr::Sse { op, ps, .. } => doit_sse(op, ps),
        Instr::RepMovs { w } => !(w is W8 || w is W16), // REP_MOVSB, REP_MOVSD, REP_MOVSW (no REP_MOVSQ)
        Instr::RepStos { w } => !(w is W8 || w is W16), // REP_STOSB, REP_STOSD, REP_STOSW (no REP_STOSQ)
        Instr::Xchg { .. } | Instr::Call { .. } | Instr::Jmp { .. } | Instr::Jcc { .. } | Instr::Ret | Instr::Ud2
            | Instr::Nop => false,
    }
}

/// Spec sanity witness: DIV and IDIV are off the list, MUL, ADD and a SHLD are on it, RCL is off.
proof fn witness_doit()
    ensures
        !doit(Instr::MulDiv { op: MulDiv::Div, w: Width::W8, src: Opnd::Reg(Gpr::Rcx) }),
        !doit(Instr::MulDiv { op: MulDiv::Idiv, w: Width::W4, src: Opnd::Reg(Gpr::Rcx) }),
        doit(Instr::MulDiv { op: MulDiv::Mul, w: Width::W8, src: Opnd::Reg(Gpr::Rcx) }),
        doit(Instr::Alu { op: Alu::Add, w: Width::W8, dst: Opnd::Reg(Gpr::Rax), src: Opnd::Imm(1) }),
        !doit(Instr::Sh { op: Shift::Rcl, w: Width::W8, dst: Opnd::Reg(Gpr::Rax), count: Count::One }),
        !doit(Instr::RepMovs { w: Width::W8 }),
{
}

} // verus!
