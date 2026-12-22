//! The leakage model's variable-time part (docs/x86/design.md §5): which instructions' latency may depend on their
//! data (`doit`), and the data they then leak (`data_operands`). Together with `state::Leak`'s addresses this is all
//! that P-CPU says timing depends on. Both are phase ctasm's `doit` and `sem_data` (18ce0032), extended to the new forms.
//! `doit(i)` transcribes Intel's "Data Operand Independent Timing Instructions" (document 768547, Table 1): true only
//! when the table names the mnemonic and opcode. `mov` from memory leaks its address through `Rd`, not here.
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::state::*;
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
        _ => false, // the last row of `isa::Sse`, not yet read against the table: false is the safe side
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
        Instr::Sh { op, count, .. } => !(op is Rcl || op is Rcr || count is Cl), // ROL, ROR, SAR, SHL, SHR (no RCL, RCR); see `data_operands` on CL
        Instr::Shd { count, .. } => !(count is Cl), // SHLD, SHRD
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
        Instr::RepStos { .. } => false, // leaves the table (Intel document 370550-001 §3.1.3)
        Instr::Xchg { .. } | Instr::Call { .. } | Instr::Jmp { .. } | Instr::Jcc { .. } | Instr::Ret | Instr::Ud2
            | Instr::Nop | Instr::Syscall => false,
        Instr::Scan { .. } | Instr::Conv { .. } | Instr::Cwd { .. } | Instr::Atomic { .. } => false, // BSF, BSR, XADD are off the table; the others are not yet read against it
    }
}

/// The value of `o` at width `w`; 0 when it cannot be read (the step faults then, and the leak is moot).
pub open spec fn rv(s: MState, o: Opnd, w: Width) -> u64 {
    match read_opnd(s, o, w, s.rip) { Some((v, _)) => v, None => 0 }
}

pub open spec fn xv(s: MState, o: Opnd) -> Seq<u64> {
    match o {
        Opnd::Xmm(y) => seq![(s.xmm[y as int] as nat % 0x1_0000_0000_0000_0000) as u64, (s.xmm[y as int] as nat / 0x1_0000_0000_0000_0000) as u64],
        _ => seq![rv(s, o, Width::W8)],
    }
}

pub open spec fn count_of(s: MState, c: Count) -> u64 {
    match c { Count::Imm(k) => k as u64, Count::Cl => (s.gpr[1] as nat % 256) as u64, Count::One => 1 }
}

/// A `Jcc`'s direction as its data operand: 1 taken, 0 not taken (an undefined flag faults the step, so 0 is moot).
pub open spec fn jcc_dir(b: Option<bool>) -> u64 { if b == Some(true) { 1 } else { 0 } }

pub open spec fn data_operands(i: Instr, s: MState) -> Seq<u64> {
    match i {
        Instr::Alu { w, dst, src, .. } => seq![rv(s, dst, w), rv(s, src, w)],
        Instr::Mov { w, src, .. } => seq![rv(s, src, w)],
        Instr::Movx { src_w, src, .. } => seq![rv(s, src, src_w)],
        Instr::Lea { m, .. } => seq![
            match m.base { Some(r) => s.gpr[gpr_index(r) as int], None => 0 },
            match m.index { Some(r) => s.gpr[gpr_index(r) as int], None => 0 }],
        // A zero count in CL may time differently from a nonzero one, the shifted value may not (Intel document
        // 370550-001 §3.1.3): the count alone leaks, as `ctcore`'s `Shamt` does.
        Instr::Sh { op, w, dst, count } => if op is Rcl || op is Rcr { seq![rv(s, dst, w), count_of(s, count)] } else { seq![count_of(s, count)] },
        Instr::Shd { count, .. } => seq![count_of(s, count)],
        Instr::Un { w, dst, .. } => seq![rv(s, dst, w)],
        Instr::MulDiv { w, src, .. } => seq![s.gpr[0], s.gpr[2], rv(s, src, w)],
        Instr::Imul { w, dst, src, imm } => seq![rv(s, Opnd::Reg(dst), w), rv(s, src, w)],
        Instr::Bit { w, dst, bit, .. } => seq![rv(s, dst, w), rv(s, bit, w)],
        Instr::Cmov { w, dst, src, .. } => seq![rv(s, Opnd::Reg(dst), w), rv(s, src, w)],
        Instr::Xchg { w, a, b } => seq![rv(s, a, w), rv(s, Opnd::Reg(b), w)],
        Instr::Push { src } => seq![rv(s, src, Width::W8)],
        Instr::Call { t: Target::Ind(o) } | Instr::Jmp { t: Target::Ind(o) } => seq![rv(s, o, Width::W8)],
        Instr::Sse { dst, src, .. } => xv(s, dst) + xv(s, src),
        Instr::RepMovs { .. } => seq![s.gpr[1]],
        Instr::RepStos { .. } => seq![s.gpr[0], s.gpr[1]],
        // the branch's direction, which the predictor records even when the target is the fall-through
        Instr::Jcc { c, .. } => seq![jcc_dir(cond(c, s.flags))],
        Instr::Scan { w, src, .. } => seq![rv(s, src, w)],
        Instr::Conv { .. } | Instr::Cwd { .. } => seq![s.gpr[0]],
        Instr::Atomic { op, w, dst, src } => seq![rv(s, Opnd::Mem(dst), w), if op is Un { 0 } else { rv(s, src, w) }, s.gpr[0]],
        _ => seq![],
    }
}

} // verus!
