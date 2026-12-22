//! Instruction group `atomic` (docs/x86/design.md §3-4): LOCK ALU, INC, DEC, XADD, CMPXCHG on memory (F0 with 00-3D,
//! 80/81/83, FE/FF /0 /1, 0F B0/B1, 0F C0/C1). One thread runs, so each is its unlocked read-modify-write (SDM Vol.
//! 3A §9.1.2); CMPXCHG writes its destination on both outcomes. AST: `Atomic`.
//! The group is new.
use crate::grp_alu::*;
use crate::grp_arith::*;
use crate::isa::*;
use crate::prim::*;
use crate::prim_ops::*;
#[cfg(verus_keep_ghost)]
use crate::state::*;
use crate::xops::*;
use crate::xstate::XState;
use vstd::prelude::*;

verus! {

// ---- decoder ----

/// The locked form of an unlocked instruction on memory (SDM Vol. 2 LOCK: ADD, ADC, AND, OR, SBB, SUB, XOR, INC, DEC with a memory
/// destination; any other is #UD).
pub open spec fn lock_of(i: Instr) -> Option<Instr> {
    match i {
        Instr::Alu { op, w, dst: Opnd::Mem(m), src } => if op is Cmp || op is Test { None } else {
            Some(Instr::Atomic { op: LockOp::Alu(op), w, dst: m, src })
        },
        Instr::Un { op, w, dst: Opnd::Mem(m) } => if op is Inc || op is Dec {
            Some(Instr::Atomic { op: LockOp::Un(op), w, dst: m, src: Opnd::Imm(0) })
        } else { None },
        _ => None,
    }
}

/// `p` without LOCK, as the unlocked rows read it.
pub open spec fn unlock(p: Pfx) -> Pfx { Pfx { lock: false, ..p } }

/// F0 before an ALU row or FE/FF /0 /1; 0F B0/B1 /r CMPXCHG r/m, r; 0F C0/C1 /r XADD r/m, r (SDM Vol. 2 CMPXCHG, XADD).
pub open spec fn dec_atomic(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    if n >= bs.len() || !p.lock || !row_ok(unlock(p), false) {
        None
    } else {
        let o = bs[n as int];
        if o == 0x0f {
            if n + 1 >= bs.len() { None } else {
                let o2 = bs[(n + 1) as int];
                if o2 == 0xb0 || o2 == 0xb1 || o2 == 0xc0 || o2 == 0xc1 {
                    match mrm(bs, n + 2, p, wsel(p, o2), true) {
                        Some((reg, Opnd::Mem(m), end)) => Some((Instr::Atomic { op: if o2 >= 0xc0 { LockOp::Xadd } else { LockOp::Cmpxchg },
                            w: wsel(p, o2), dst: m, src: Opnd::Reg(gpr_of(reg)) }, end)),
                        _ => None,
                    }
                } else { None }
            }
        } else {
            match if o == 0xfe || o == 0xff { dec_arith(bs, unlock(p), n) } else { dec_alu(bs, unlock(p), n) } {
                Some((i, end)) => match lock_of(i) { Some(j) => Some((j, end)), None => None },
                None => None,
            }
        }
    }
}

fn lock_of_x(i: Instr) -> (r: Option<Instr>)
    ensures r == lock_of(i),
{
    match i {
        Instr::Alu { op, w, dst: Opnd::Mem(m), src } => if matches!(op, Alu::Cmp | Alu::Test) { None } else {
            Some(Instr::Atomic { op: LockOp::Alu(op), w, dst: m, src })
        },
        Instr::Un { op, w, dst: Opnd::Mem(m) } => if matches!(op, Unary::Inc | Unary::Dec) {
            Some(Instr::Atomic { op: LockOp::Un(op), w, dst: m, src: Opnd::Imm(0) })
        } else { None },
        _ => None,
    }
}

pub fn dec_atomic_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> dec_atomic(s@, p, n as nat) == Some((i, l as nat)) && n < l <= s@.len(),
{
    let len = s.len();
    let q = Pfx { opsize: p.opsize, rep: p.rep, repne: p.repne, cs: p.cs, lock: false, fs: p.fs, rex: p.rex };
    if !p.lock || !row_ok_x(q, false) {
        return None;
    }
    let o = s[n];
    if o == 0x0f {
        if n + 1 >= len {
            return None;
        }
        let o2 = s[n + 1];
        if o2 == 0xb0 || o2 == 0xb1 || o2 == 0xc0 || o2 == 0xc1 {
            let w = wsel_x(p, o2);
            match mrm_x(s, n + 2, p, w, true) {
                Some((reg, Opnd::Mem(m), end)) => Some((Instr::Atomic { op: if o2 >= 0xc0 { LockOp::Xadd } else { LockOp::Cmpxchg }, w, dst: m,
                    src: Opnd::Reg(gpr_of_x(reg)) }, end)),
                _ => None,
            }
        } else { None }
    } else {
        match if o == 0xfe || o == 0xff { dec_arith_x(s, q, n) } else { dec_alu_x(s, q, n) } {
            Some((i, end)) => match lock_of_x(i) { Some(j) => Some((j, end)), None => None },
            None => None,
        }
    }
}

// ---- effect ----

/// One thread runs, so a locked form is its unlocked one. XADD: the sum goes to memory, the old value to the register, flags as
/// ADD. CMPXCHG: `rax` at `w` is compared with memory, flags as CMP; equal stores `src`, else memory goes to `rax` and is written
/// back unchanged (SDM Vol. 2 XADD, CMPXCHG, Operation).
pub open spec fn exec_atomic(fs: u64, i: Instr, s: MState) -> Option<(MState, Seq<Leak>)> {
    match i {
        Instr::Atomic { op: LockOp::Alu(op), w, dst, src } => if op is Cmp || op is Test || !(src is Imm || src is Reg) { None } else {
            exec_alu(fs, Instr::Alu { op, w, dst: Opnd::Mem(dst), src }, s)
        },
        Instr::Atomic { op: LockOp::Un(op), w, dst, .. } => if op is Inc || op is Dec {
            exec_arith(fs, Instr::Un { op, w, dst: Opnd::Mem(dst) }, s)
        } else { None },
        Instr::Atomic { op: LockOp::Xadd, w, dst, src: Opnd::Reg(r) } =>
            match (read_opnd(s, Opnd::Mem(dst), w, s.rip), read_opnd(s, Opnd::Reg(r), w, s.rip)) {
                (Some((d, l1)), Some((v, _))) => match write_opnd(s, Opnd::Mem(dst), w, alu_val(Alu::Add, w, d, v, false), s.rip) {
                    Some((s2, l2)) => match write_opnd(s2, Opnd::Reg(r), w, d, s.rip) {
                        Some((s3, _)) => Some((with_flags(s3, flags_add(w, d, v, false)), l1 + l2)),
                        None => None,
                    },
                    None => None,
                },
                _ => None,
            },
        Instr::Atomic { op: LockOp::Cmpxchg, w, dst, src: Opnd::Reg(r) } =>
            match (read_opnd(s, Opnd::Mem(dst), w, s.rip), read_opnd(s, Opnd::Reg(Gpr::Rax), w, s.rip), read_opnd(s, Opnd::Reg(r), w, s.rip)) {
                (Some((d, l1)), Some((a, _)), Some((v, _))) => match write_opnd(s, Opnd::Mem(dst), w, if a == d { v } else { d }, s.rip) {
                    Some((s2, l2)) => {
                        let f = flags_sub(w, a, d, false);
                        if a == d { Some((with_flags(s2, f), l1 + l2)) } else {
                            match write_opnd(s2, Opnd::Reg(Gpr::Rax), w, d, s.rip) {
                                Some((s3, _)) => Some((with_flags(s3, f), l1 + l2)),
                                None => None,
                            }
                        }
                    },
                    None => None,
                },
                _ => None,
            },
        _ => None,
    }
}

fn xadd_x(fs: u64, w: Width, dst: Mem, r: Gpr, s: &mut XState) -> (ok: bool)
    requires old(s).wf(),
    ensures
        final(s).wf(),
        match exec_atomic(fs, Instr::Atomic { op: LockOp::Xadd, w, dst, src: Opnd::Reg(r) }, old(s)@) {
            Some((s2, _)) => ok && final(s)@ == s2, None => !ok },
{
    let next = s.rip;
    let d = match Ops::read_opnd_x(s, Opnd::Mem(dst), w, next) { Some(v) => v, None => return false };
    let v = match Ops::read_opnd_x(s, Opnd::Reg(r), w, next) { Some(v) => v, None => return false };
    let t = alu_val_x(Alu::Add, w, d, v, false);
    if !Ops::write_opnd_x(s, Opnd::Mem(dst), w, t, next) || !Ops::write_opnd_x(s, Opnd::Reg(r), w, d, next) {
        return false;
    }
    s.flags = Ops::flags_add_x(w, d, v, false);
    true
}

fn cmpxchg_x(fs: u64, w: Width, dst: Mem, r: Gpr, s: &mut XState) -> (ok: bool)
    requires old(s).wf(),
    ensures
        final(s).wf(),
        match exec_atomic(fs, Instr::Atomic { op: LockOp::Cmpxchg, w, dst, src: Opnd::Reg(r) }, old(s)@) {
            Some((s2, _)) => ok && final(s)@ == s2, None => !ok },
{
    let next = s.rip;
    let d = match Ops::read_opnd_x(s, Opnd::Mem(dst), w, next) { Some(v) => v, None => return false };
    let a = match Ops::read_opnd_x(s, Opnd::Reg(Gpr::Rax), w, next) { Some(v) => v, None => return false };
    let v = match Ops::read_opnd_x(s, Opnd::Reg(r), w, next) { Some(v) => v, None => return false };
    if !Ops::write_opnd_x(s, Opnd::Mem(dst), w, if a == d { v } else { d }, next) {
        return false;
    }
    if a != d && !Ops::write_opnd_x(s, Opnd::Reg(Gpr::Rax), w, d, next) {
        return false;
    }
    s.flags = Ops::flags_sub_x(w, a, d, false);
    true
}

/// `exec_atomic` run on a concrete state: what the differential test compares with the CPU.
pub fn exec_atomic_x(fs: u64, i: &Instr, s: &mut XState) -> (r: bool)
    requires old(s).wf(),
    ensures
        final(s).wf(),
        match exec_atomic(fs, *i, old(s)@) { Some((s2, _)) => r && final(s)@ == s2, None => !r },
{
    match i {
        Instr::Atomic { op: LockOp::Alu(op), w, dst, src } => {
            if matches!(op, Alu::Cmp | Alu::Test) || !matches!(src, Opnd::Imm(_) | Opnd::Reg(_)) {
                return false;
            }
            exec_alu_x(fs, &Instr::Alu { op: *op, w: *w, dst: Opnd::Mem(*dst), src: *src }, s)
        },
        Instr::Atomic { op: LockOp::Un(op), w, dst, .. } => {
            if !matches!(op, Unary::Inc | Unary::Dec) {
                return false;
            }
            exec_arith_x(fs, &Instr::Un { op: *op, w: *w, dst: Opnd::Mem(*dst) }, s)
        },
        Instr::Atomic { op: LockOp::Xadd, w, dst, src: Opnd::Reg(r) } => xadd_x(fs, *w, *dst, *r, s),
        Instr::Atomic { op: LockOp::Cmpxchg, w, dst, src: Opnd::Reg(r) } => cmpxchg_x(fs, *w, *dst, *r, s),
        _ => false,
    }
}

// ---- witnesses ----

/// `lock cmpxchg [rdi], ecx`, `lock xadd [rdi], ecx`, `lock or [rdi], ecx` by SDM Vol. 2; a register destination, `lock cmp` and
/// `lock or ecx, [rdi]` are #UD and refused.
proof fn witness_atomic() {
    assert(dec_atomic(seq![0xf0u8, 0x0fu8, 0xb1u8, 0x0fu8], Pfx { lock: true, ..no_pfx() }, 1) == Some((Instr::Atomic { op: LockOp::Cmpxchg,
        w: Width::W4, dst: Mem { base: Some(Gpr::Rdi), index: None, scale: 1, disp: 0, rip: false }, src: Opnd::Reg(Gpr::Rcx) }, 4nat)))
        by (compute);
    assert(dec_atomic(seq![0xf0u8, 0x0fu8, 0xc1u8, 0x0fu8], Pfx { lock: true, ..no_pfx() }, 1) == Some((Instr::Atomic { op: LockOp::Xadd,
        w: Width::W4, dst: Mem { base: Some(Gpr::Rdi), index: None, scale: 1, disp: 0, rip: false }, src: Opnd::Reg(Gpr::Rcx) }, 4nat)))
        by (compute);
    assert(dec_atomic(seq![0xf0u8, 0x09u8, 0x0fu8], Pfx { lock: true, ..no_pfx() }, 1) == Some((Instr::Atomic { op: LockOp::Alu(Alu::Or),
        w: Width::W4, dst: Mem { base: Some(Gpr::Rdi), index: None, scale: 1, disp: 0, rip: false }, src: Opnd::Reg(Gpr::Rcx) }, 3nat)))
        by (compute);
    assert(dec_atomic(seq![0xf0u8, 0x0fu8, 0xb1u8, 0xc8u8], Pfx { lock: true, ..no_pfx() }, 1) is None) by (compute);
    assert(dec_atomic(seq![0xf0u8, 0x39u8, 0x0fu8], Pfx { lock: true, ..no_pfx() }, 1) is None) by (compute);
    assert(dec_atomic(seq![0xf0u8, 0x0bu8, 0x0fu8], Pfx { lock: true, ..no_pfx() }, 1) is None) by (compute);
}

} // verus!
