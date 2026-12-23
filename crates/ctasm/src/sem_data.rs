//! The data operands a non-DOIT instruction leaks (docs/design/ct-asm.md §5.4, plan Task A7d): `sem::data_operands`.
//! The values the instruction computes on (not the address registers, which `Rd`/`Wr` already carry); an XMM operand
//! is its low then high 64 bits. Called with the state whose `rip` is the next instruction (as `exec_*` get it), so a
//! RIP-relative operand reads the right address.
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{Ctx, Flags, Leak, MState};
#[cfg(verus_keep_ghost)]
use crate::sem_core::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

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
        Instr::Sh { w, dst, count, .. } => seq![rv(s, dst, w), count_of(s, count)],
        Instr::Shd { w, dst, src, count, .. } => seq![rv(s, dst, w), rv(s, Opnd::Reg(src), w), count_of(s, count)],
        Instr::Un { w, dst, .. } => seq![rv(s, dst, w)],
        Instr::MulDiv { w, src, .. } => seq![s.gpr[0], rv(s, src, w)],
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
        _ => seq![],
    }
}

/// `Setcc`, `Pop`, direct `call`/`jmp`, `Ret`, `Ud2` and `Nop` have no data operand; an ALU form has two; a `Jcc` has
/// its direction.
proof fn witness_data(s: MState)
    ensures
        data_operands(Instr::Nop, s) == Seq::<u64>::empty(),
        data_operands(Instr::Alu { op: Alu::Add, w: Width::W8, dst: Opnd::Reg(Gpr::Rax), src: Opnd::Imm(5) }, s).len() == 2,
        cond(Cond::E, s.flags) == Some(true) ==> data_operands(Instr::Jcc { c: Cond::E, t: 0 }, s) == seq![1u64],
        cond(Cond::E, s.flags) == Some(false) ==> data_operands(Instr::Jcc { c: Cond::E, t: 0 }, s) == seq![0u64],
{
}

} // verus!
