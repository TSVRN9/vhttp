//! The move decode group (docs/design/ct-asm.md §2.3, §5.2): 88/89/8A/8B, 8D (lea), B0-BF, C6/C7 /0, 0F B6/B7/BE/BF
//! (movzx, movsx), 86/87 and 90+r (xchg). Same shape as `decode_alu`: `dec_mov` reads one SDM row per arm and
//! `encodes_mov(i, bs)` says `bs` is exactly one such instruction. F2/F3/2E prefixes are refused; 66 and REX.W choose
//! the operand size. `90` alone is the control group's `nop`: here it is `xchg r8, rax` only with REX.B.
use crate::decode::*;
use crate::decode_core::*;
use crate::decode_ops::*;
use crate::isa::*;
use vstd::prelude::*;

verus! {

/// `mov r/m, r` (88, 89: `to_rm`) or `mov r, r/m` (8A, 8B), and `xchg r/m, r` (86, 87) share the shape of an ALU row.
pub open spec fn mov_row(bs: Seq<u8>, p: Pfx, n: nat, w: Width, to_rm: bool) -> Option<(Instr, nat)> {
    match mrm(bs, n + 1, p, w, true) {
        Some((reg, rm, end)) => {
            let r = Opnd::Reg(gpr_of(reg));
            Some((if to_rm { Instr::Mov { w, dst: rm, src: r } } else { Instr::Mov { w, dst: r, src: rm } }, end))
        },
        None => None,
    }
}

pub open spec fn xchg_row(bs: Seq<u8>, p: Pfx, n: nat, w: Width) -> Option<(Instr, nat)> {
    match mrm(bs, n + 1, p, w, true) {
        Some((reg, rm, end)) => Some((Instr::Xchg { w, a: rm, b: gpr_of(reg) }, end)),
        None => None,
    }
}

/// `lea r, m` (8D /r): the r/m operand must be memory (mod 11 is #UD).
pub open spec fn lea_row(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    match mrm(bs, n + 1, p, opsz(p), false) {
        Some((reg, Opnd::Mem(m), end)) => Some((Instr::Lea { w: opsz(p), dst: gpr_of(reg), m }, end)),
        _ => None,
    }
}

/// The register of the `+rd` opcodes (B0-BF, 90-97), REX.B extended.
pub open spec fn plus_reg(p: Pfx, o: u8) -> Gpr { gpr_of((o & 7) | (rex_bit(p, 0) << 3u8)) }

/// `mov r8, imm8` (B0+rb) and `mov r, imm` (B8+rd: imm16 with 66, imm32, and imm64 under REX.W).
pub open spec fn movi_row(bs: Seq<u8>, p: Pfx, n: nat, o: u8) -> Option<(Instr, nat)> {
    let w = wsel(p, 1u8 - (o >> 3) + 1u8 - 1u8 + (o >> 3) * 0u8);
    arbitrary()
}
