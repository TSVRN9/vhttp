//! N1 flag facts past `post_data` (docs/design/ct-asm.md §15.2 N1, CT-ASM NUM-F). `post` hands each data
//! instruction's state to `fin`, which sets the flags' origin and narrows a CMOVcc or SETcc result by the old one:
//! - the origin is `post_alu`'s own `cmp`/`test` record, else the result or slot fact the instruction sets (`gen`),
//!   else the old fact where the instruction writes neither the flags nor what the fact names (`keeps`);
//! - CMOVcc's value is the join of its two operands, each refined on its own edge (`judge_ctl::refine`, the `jcc`
//!   edge refinement applied per operand); SETcc's is the constant the fact decides.
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge_ctl::refine;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::*;
#[cfg(verus_keep_ghost)]
use crate::sem_core::{shift_count, wmod};
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::*;
use vstd::prelude::*;

verus! {

/// The register a fact compares (the one its refinement always cuts); `rsp`, whose range no refinement empties, for a
/// slot compared with an immediate, so such a fact decides no condition (`dead`).
pub open spec fn fact_reg(c: CmpFact) -> Gpr {
    match c { CmpFact::Cmp { a, .. } | CmpFact::Test { a, .. } | CmpFact::Res { a, .. } | CmpFact::Slot { a, .. } | CmpFact::Car { a, .. } => a,
        CmpFact::SlotImm { .. } => Gpr::Rsp }
}

/// The fact names register `r`.
pub open spec fn names(c: CmpFact, r: Gpr) -> bool {
    match c { CmpFact::Cmp { a, b, .. } | CmpFact::Car { a, b, .. } => a == r || b == Opnd::Reg(r), _ => fact_reg(c) == r }
}

/// `i` writes neither the flags nor a register `c` names, nor (for a slot fact) memory: `c` still holds after it.
pub open spec fn keeps(i: Instr, c: CmpFact) -> bool {
    match i {
        Instr::Mov { dst: Opnd::Reg(r), .. } | Instr::Setcc { dst: Opnd::Reg(r), .. } => !names(c, r),
        Instr::Movx { dst: r, .. } | Instr::Lea { dst: r, .. } | Instr::Cmov { dst: r, .. } => !names(c, r),
        Instr::Mov { dst: Opnd::Mem(_), .. } | Instr::Setcc { dst: Opnd::Mem(_), .. } => !(c is Slot || c is SlotImm),
        _ => false,
    }
}

/// The stack offset of an 8-byte read of `m` that `acc` places at one exact stack offset.
pub open spec fn slot_off(e: Env, a: AbsSt, m: Mem, next: u64) -> Option<i128> {
    match acc(e, a, m, next, 8, false) {
        Some((Region::Stack, rg)) => if rg.lo == rg.hi { Some(rg.lo) } else { None },
        _ => None,
    }
}

/// The ALU ops whose ZF is their result's.
pub open spec fn res_alu(op: Alu) -> bool { op is Add || op is Sub || op is And || op is Or || op is Xor }

/// A shift count whose masked value is not 0 (a masked count of 0 leaves the flags as they were).
pub open spec fn sh_nz(w: Width, c: Count) -> bool {
    match c { Count::Imm(k) => shift_count(w, k as nat) != 0, Count::One => true, Count::Cl => false }
}

/// The fact `i` sets beyond `post_alu`'s `fact`: a 64-bit ADD or SUB of a register and another register or an
/// immediate into it (`Car`: ZF and CF, C1); a 32- or 64-bit ADD, SUB, AND, OR, XOR, INC, DEC or NEG, or SHL or
/// SHR by a nonzero constant count, into a register (`Res`: ZF is the result's), or a 64-bit `cmp` of a register
/// with an exact stack slot (`Slot`), or of such a slot with an immediate (`SlotImm`).
pub open spec fn gen(e: Env, a: AbsSt, i: Instr, next: u64) -> Option<CmpFact> {
    match i {
        Instr::Alu { op, w, dst: Opnd::Reg(r), src } =>
            if (op is Add || op is Sub) && w == Width::W8 && (src matches Opnd::Imm(_) || (src matches Opnd::Reg(y) && y != r)) {
                Some(CmpFact::Car { a: r, b: src, sub: op is Sub })
            } else if res_alu(op) && (w == Width::W4 || w == Width::W8) {
                Some(CmpFact::Res { w, a: r })
            } else if op is Cmp && w == Width::W8 {
                match src {
                    Opnd::Mem(m) => match slot_off(e, a, m, next) { Some(o) => Some(CmpFact::Slot { a: r, o, swap: false }), None => None },
                    _ => None,
                }
            } else { None },
        Instr::Alu { op, w, dst: Opnd::Mem(m), src: Opnd::Imm(k) } =>
            if op is Cmp && w == Width::W8 {
                match slot_off(e, a, m, next) { Some(o) => Some(CmpFact::SlotImm { o, k }), None => None }
            } else { None },
        Instr::Alu { op, w, dst: Opnd::Mem(m), src: Opnd::Reg(x) } =>
            if op is Cmp && w == Width::W8 {
                match slot_off(e, a, m, next) { Some(o) => Some(CmpFact::Slot { a: x, o, swap: true }), None => None }
            } else { None },
        Instr::Un { op, w, dst: Opnd::Reg(r) } =>
            if (op is Inc || op is Dec || op is Neg) && (w == Width::W4 || w == Width::W8) { Some(CmpFact::Res { w, a: r }) } else { None },
        Instr::Sh { op, w, dst: Opnd::Reg(r), count } =>
            if (op is Shl || op is Shr) && (w == Width::W4 || w == Width::W8) && sh_nz(w, count) { Some(CmpFact::Res { w, a: r }) } else { None },
        _ => None,
    }
}

/// The flags' origin after `i`: `post_alu`'s record `c1`, else what `i` sets, else the old fact if `i` keeps it, else
/// a carry fact's ZF part (`Res`) if `i` keeps that.
pub open spec fn fin_cmp(e: Env, a: AbsSt, i: Instr, next: u64, c1: Option<CmpFact>) -> Option<CmpFact> {
    if c1 is Some {
        c1
    } else if gen(e, a, i, next) is Some {
        gen(e, a, i, next)
    } else if a.cmp is Some && keeps(i, a.cmp->Some_0) {
        a.cmp
    } else if a.cmp is Some && a.cmp->Some_0 is Car && keeps(i, CmpFact::Res { w: Width::W8, a: a.cmp->Some_0->Car_a }) {
        Some(CmpFact::Res { w: Width::W8, a: a.cmp->Some_0->Car_a })
    } else {
        None
    }
}

/// `v` is a number in `[0, 2^(8w))`: its `w`-wide reading is itself.
pub open spec fn nat_in(v: AbsVal, w: Width) -> bool {
    v.kind is Num && 0 <= v.range.lo <= v.range.hi && v.range.hi < wmod(w)
}

/// CMOVcc `dst, y` (32 or 64 bits): `y` refined on the taken edge joined with `dst` refined on the other, when both
/// are such numbers; else `v1`, `post_data`'s value. Its lanes stay `v1`'s.
pub open spec fn cmov_ref(a: AbsSt, c: Cond, w: Width, dst: Gpr, y: Gpr, v1: AbsVal) -> AbsVal {
    let vt = gpr(refine(a, c, true), y);
    let vf = gpr(refine(a, c, false), dst);
    if (w == Width::W4 || w == Width::W8) && nat_in(vt, w) && nat_in(vf, w) {
        AbsVal { sec: v1.sec, kind: Kind::Num, range: join_range(vt.range, vf.range) }
    } else {
        v1
    }
}

/// An edge's refinement emptied the fact's register: no run takes that edge.
pub open spec fn dead(a: AbsSt, c: CmpFact) -> bool {
    let v = gpr(a, fact_reg(c));
    (v.kind is Num || v.kind is Ptr) && v.range.lo > v.range.hi
}

/// The value of condition `c` the fact decides: `Some(b)` when the edge `!b` is dead.
pub open spec fn decided(a: AbsSt, c: Cond) -> Option<bool> {
    match a.cmp {
        Some(fc) => if dead(refine(a, c, true), fc) {
            Some(false)
        } else if dead(refine(a, c, false), fc) {
            Some(true)
        } else {
            None
        },
        None => None,
    }
}

/// SETcc into register `r` whose old value is below 256: the constant the fact decides; else `v1`. Its lanes stay
/// `v1`'s.
pub open spec fn setcc_ref(a: AbsSt, c: Cond, r: Gpr, v1: AbsVal) -> AbsVal {
    let old = gpr(a, r);
    match decided(a, c) {
        Some(b) => if old.kind is Num && 0 <= old.range.lo && old.range.hi < 256 {
            let k: i128 = if b { 1 } else { 0 };
            AbsVal { sec: v1.sec, kind: Kind::Num, range: Range { lo: k, hi: k, lt: None } }
        } else {
            v1
        },
        None => v1,
    }
}

/// `post`'s data successor: `a1` (`post_data` on `a` with the origin cleared) with the flags' origin set and a
/// CMOVcc or SETcc result refined.
#[verifier::opaque]
pub open spec fn fin(e: Env, i: Instr, next: u64, a: AbsSt, a1: AbsSt) -> AbsSt {
    let a2 = AbsSt { cmp: fin_cmp(e, a, i, next, a1.cmp), ..a1 };
    match i {
        Instr::Alu { .. } | Instr::Un { .. } | Instr::Sh { .. } | Instr::Mov { .. } | Instr::Movx { .. } | Instr::Lea { .. } => a2,
        Instr::Cmov { c, w, dst, src } => match src {
            Opnd::Reg(y) => if a1.gpr.len() == 16 { set_gpr(a2, dst, cmov_ref(a, c, w, dst, y, gpr(a1, dst))) } else { a2 },
            _ => a2,
        },
        Instr::Setcc { c, dst } => match dst {
            Opnd::Reg(r) => if a1.gpr.len() == 16 { set_gpr(a2, r, setcc_ref(a, c, r, gpr(a1, r))) } else { a2 },
            _ => a2,
        },
        _ => a1,
    }
}

} // verus!
