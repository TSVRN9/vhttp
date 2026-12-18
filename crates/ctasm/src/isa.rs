//! The x86-64 instruction AST for the decoded subset (docs/design/ct-asm.md §2.3, the measured census). Trusted as
//! part of the claim's statement (premise v): each variant is an Intel SDM instruction form, and `decode::encodes`
//! ties it to its bytes. Nothing outside this AST is decoded: a byte sequence without an `Instr` is a reject.
use vstd::prelude::*;

verus! {

/// General-purpose registers in encoding order (SDM Vol. 2 Table 2-2 with REX.B/R/X: 0-7 then r8-r15).
#[derive(PartialEq, Eq, Clone, Copy)]
pub enum Gpr { Rax, Rcx, Rdx, Rbx, Rsp, Rbp, Rsi, Rdi, R8, R9, R10, R11, R12, R13, R14, R15 }

/// Operand width in bytes: 1, 2, 4, 8 (GPR forms) or 16 (XMM forms).
#[derive(PartialEq, Eq, Clone, Copy)]
pub enum Width { W1, W2, W4, W8, W16 }

/// Condition codes in `tttn` order (SDM Vol. 1 Appendix B, Table B-1).
#[derive(PartialEq, Eq, Clone, Copy)]
pub enum Cond { O, No, B, Ae, E, Ne, Be, A, S, Ns, P, Np, L, Ge, Le, G }

/// A memory operand: `[base + index * scale + disp]`, or `[rip_next + disp]` when `rip` (the address of the next
/// instruction, SDM Vol. 2 §2.2.1.6). `scale` is 1, 2, 4 or 8. No segment override is decoded (`fs`/`gs` are rejects).
#[derive(PartialEq, Eq, Clone, Copy)]
pub struct Mem { pub base: Option<Gpr>, pub index: Option<Gpr>, pub scale: u8, pub disp: i64, pub rip: bool }

/// A general operand. `Imm` holds the immediate sign-extended to 64 bits as the encoding prescribes; `Xmm` is
/// xmm0-xmm15. `RegH(g)` is the legacy high-byte register `ah`/`ch`/`dh`/`bh`, bits 8-15 of `g` = rax/rcx/rdx/rbx: a
/// byte operand numbered 4-7 with no REX prefix (SDM Vol. 2 §2.2.1.2, Table 3-1), decoded only where `decode`'s rows
/// say so.
#[derive(PartialEq, Eq, Clone, Copy)]
pub enum Opnd { Reg(Gpr), Mem(Mem), Imm(i64), Xmm(u8), RegH(Gpr) }

/// Two-operand ALU forms (opcode rows 00-3D, 80/81/83 /0-/7, 84/85/A8 for `Test`).
#[derive(PartialEq, Eq, Clone, Copy)]
pub enum Alu { Add, Or, Adc, Sbb, And, Sub, Xor, Cmp, Test }

/// Shift and rotate forms (C0/C1/D0/D1/D3 /0-/7).
#[derive(PartialEq, Eq, Clone, Copy)]
pub enum Shift { Rol, Ror, Rcl, Rcr, Shl, Shr, Sar }

/// Shift counts: an immediate, `cl`, or the implicit 1 of D0/D1.
#[derive(PartialEq, Eq, Clone, Copy)]
pub enum Count { Imm(u8), Cl, One }

/// One-operand forms: F6/F7 /2 /3, FE/FF /0 /1, 0F C8+r.
#[derive(PartialEq, Eq, Clone, Copy)]
pub enum Unary { Not, Neg, Inc, Dec, Bswap }

/// F6/F7 /4-/7: `rdx:rax` forms. `Div` and `Idiv` are decoded so their rejection is a judgement, not a decode gap.
#[derive(PartialEq, Eq, Clone, Copy)]
pub enum MulDiv { Mul, Imul, Div, Idiv }

/// The bit-test family (0F A3 and 0F BA /4 only in the census; BTS/BTR/BTC decoded for the same reason as `Div`).
#[derive(PartialEq, Eq, Clone, Copy)]
pub enum BitOp { Bt, Bts, Btr, Btc }

/// SSE2 forms of the census (the 0F 10-0F FC rows with their 66/F2/F3 prefixes). `Mov*` carry their alignment
/// semantics in `sem`; shifts by immediate are `PsImm` with the SDM's /r group and lane width.
#[derive(PartialEq, Eq, Clone, Copy)]
pub enum Sse {
    Movd, Movq, Movaps, Movups, Movdqa, Movdqu, Movsd, Movupd,
    Pxor, Pand, Pandn, Por, Xorps, Xorpd,
    Punpcklbw, Punpcklwd, Punpckldq, Punpcklqdq, Punpckhbw, Punpckhdq,
    Pcmpeqb, Pcmpeqd, Pcmpgtb, Packuswb, Paddb, Paddq,
    Pshufd, Pshuflw, Pshufhw, Pinsrw, Pmovmskb,
    PsImm,
}

/// `PsImm`'s kind: logical left/right or arithmetic right, by lane width 2, 4, 8 bytes, or the whole-register byte
/// shifts (66 0F 73 /7 /3).
#[derive(PartialEq, Eq, Clone, Copy)]
pub enum PsKind { Sll(u8), Srl(u8), Sra(u8), Slldq, Srldq }

/// A transfer target: a direct target (already resolved to the absolute next-relative address) or an operand.
#[derive(PartialEq, Eq, Clone, Copy)]
pub enum Target { Direct(u64), Ind(Opnd) }

#[derive(PartialEq, Eq, Clone, Copy)]
pub enum Instr {
    Alu { op: Alu, w: Width, dst: Opnd, src: Opnd },
    Mov { w: Width, dst: Opnd, src: Opnd },
    /// MOVZX/MOVSX (0F B6/B7, 63 not in the census): `src_w` < `w`.
    Movx { signed: bool, w: Width, src_w: Width, dst: Gpr, src: Opnd },
    Lea { w: Width, dst: Gpr, m: Mem },
    Sh { op: Shift, w: Width, dst: Opnd, count: Count },
    /// SHLD/SHRD (0F A4/A5/AC/AD).
    Shd { left: bool, w: Width, dst: Opnd, src: Gpr, count: Count },
    Un { op: Unary, w: Width, dst: Opnd },
    MulDiv { op: MulDiv, w: Width, src: Opnd },
    /// IMUL r, r/m (0F AF) and IMUL r, r/m, imm (69/6B).
    Imul { w: Width, dst: Gpr, src: Opnd, imm: Option<i64> },
    Bit { op: BitOp, w: Width, dst: Opnd, bit: Opnd },
    Setcc { c: Cond, dst: Opnd },
    Cmov { c: Cond, w: Width, dst: Gpr, src: Opnd },
    Xchg { w: Width, a: Opnd, b: Gpr },
    Push { src: Opnd },
    Pop { dst: Opnd },
    Call { t: Target },
    Jmp { t: Target },
    Jcc { c: Cond, t: u64 },
    Ret,
    Ud2,
    /// 90, 0F 1F /0 and their prefixed multi-byte forms.
    Nop,
    Sse { op: Sse, ps: PsKind, dst: Opnd, src: Opnd, imm: u8 },
    /// F3 A4/A5/AA/AB with REX.W: `rep movs`/`rep stos` of element width `w` (CTASM-R18's in-image mem*).
    RepMovs { w: Width },
    RepStos { w: Width },
}

pub open spec fn width_bytes(w: Width) -> nat {
    match w { Width::W1 => 1, Width::W2 => 2, Width::W4 => 4, Width::W8 => 8, Width::W16 => 16 }
}

pub open spec fn gpr_index(r: Gpr) -> nat {
    match r {
        Gpr::Rax => 0, Gpr::Rcx => 1, Gpr::Rdx => 2, Gpr::Rbx => 3, Gpr::Rsp => 4, Gpr::Rbp => 5, Gpr::Rsi => 6,
        Gpr::Rdi => 7, Gpr::R8 => 8, Gpr::R9 => 9, Gpr::R10 => 10, Gpr::R11 => 11, Gpr::R12 => 12, Gpr::R13 => 13,
        Gpr::R14 => 14, Gpr::R15 => 15,
    }
}

} // verus!
