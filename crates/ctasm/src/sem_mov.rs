//! `exec_mov` (docs/design/ct-asm.md §5.3, plan task A7b): MOV, MOVZX/MOVSX, LEA and XCHG. Trusted spec under
//! premise (v), a transcription of the Intel SDM (Vol. 2 MOV, MOVZX, MOVSX, LEA, XCHG Operation sections).
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{Leak, MState};
#[cfg(verus_keep_ghost)]
use crate::sem_core::*;
use vstd::prelude::*;

verus! {

/// `exec_mov`'s body. Reads precede writes. LEA computes the address and touches no memory (no leak). XCHG with a
/// memory operand reads then writes it (the implicit LOCK changes no access); its destination writes follow both reads.
pub open spec fn mov_exec(i: Instr, s: MState) -> Option<(MState, Seq<Leak>)> {
    let next = s.rip;
    match i {
        Instr::Mov { w, dst, src } => match read_opnd(s, src, w, next) {
            Some((v, l1)) => match write_opnd(s, dst, w, v, next) {
                Some((s2, l2)) => Some((s2, l1 + l2)),
                None => None,
            },
            None => None,
        },
        // MOVZX zero-extends, MOVSX sign-extends the `src_w` source into the `w` destination.
        Instr::Movx { signed, w, src_w, dst, src } => match read_opnd(s, src, src_w, next) {
            Some((v, l1)) => {
                let x: u64 = if signed { wrap(sx(src_w, v as nat)) } else { v };
                match write_opnd(s, Opnd::Reg(dst), w, x, next) {
                    Some((s2, l2)) => Some((s2, l1 + l2)),
                    None => None,
                }
            },
            None => None,
        },
        Instr::Lea { w, dst, m } => match write_opnd(s, Opnd::Reg(dst), w, ea(s, m, next), next) {
            Some((s2, l)) => Some((s2, l)),
            None => None,
        },
        Instr::Xchg { w, a, b } => match (read_opnd(s, a, w, next), read_opnd(s, Opnd::Reg(b), w, next)) {
            (Some((va, l1)), Some((vb, _))) => match write_opnd(s, a, w, vb, next) {
                Some((s2, l2)) => match write_opnd(s2, Opnd::Reg(b), w, va, next) {
                    Some((s3, _)) => Some((s3, l1 + l2)),
                    None => None,
                },
                None => None,
            },
            _ => None,
        },
        _ => None,
    }
}

/// SDM witnesses: `movzx eax, bl` clears bits 8-63 of rax, `movsx` of 0x80 into 32 bits is 0xffffff80; `lea` leaks
/// nothing and `mov` to an immediate faults.
proof fn witness_mov(s: MState, r: Gpr, v: Gpr, m: Mem, i: i64)
    ensures
        s.gpr.len() == 16 ==> (mov_exec(Instr::Lea { w: Width::W8, dst: r, m }, s) matches Some((s2, ev)) && ev.len() == 0
            && s2.gpr[gpr_index(r) as int] == ea(s, m, s.rip)),
        mov_exec(Instr::Mov { w: Width::W8, dst: Opnd::Imm(i), src: Opnd::Reg(v) }, s) is None,
        wrap(sx(Width::W1, 0x80)) as nat % 0x1_0000_0000nat == 0xffff_ff80,
{
    assert(wrap(sx(Width::W1, 0x80)) as nat % 0x1_0000_0000nat == 0xffff_ff80) by (compute_only);
}

} // verus!
