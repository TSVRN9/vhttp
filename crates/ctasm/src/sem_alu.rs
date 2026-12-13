//! `exec_alu` (docs/design/ct-asm.md §5.3, plan task A7a): the two-operand ALU forms ADD, OR, ADC, SBB, AND, SUB, XOR,
//! CMP and TEST. Trusted spec under premise (v), a transcription of the Intel SDM (Vol. 2, each mnemonic's Operation
//! and Flags Affected); the operand and flag primitives are `sem_core`'s.
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{Flags, Leak, MState};
#[cfg(verus_keep_ghost)]
use crate::sem_core::*;
use vstd::prelude::*;

verus! {

/// `s` with its flags replaced.
pub open spec fn with_flags(s: MState, f: Flags) -> MState {
    MState { rip: s.rip, gpr: s.gpr, xmm: s.xmm, flags: f, mem: s.mem, wr: s.wr }
}

/// The `w`-wide result of `a op b` with carry/borrow in `c` (SDM Vol. 2 ADD, ADC, SUB, SBB, CMP as SUB, AND, OR, XOR,
/// TEST as AND).
pub open spec fn alu_val(op: Alu, w: Width, a: u64, b: u64, c: bool) -> u64 {
    let m = wmod(w);
    let x = a as nat % m;
    let y = b as nat % m;
    let ci: int = if c { 1 } else { 0 };
    match op {
        Alu::Add => ((x + y) % m) as u64,
        Alu::Adc => (((x + y) as int + ci) % m as int) as u64,
        Alu::Sub | Alu::Cmp => ((x as int - y as int) % m as int) as u64,
        Alu::Sbb => ((x as int - y as int - ci) % m as int) as u64,
        Alu::And | Alu::Test => ((a & b) as nat % m) as u64,
        Alu::Or => ((a | b) as nat % m) as u64,
        Alu::Xor => ((a ^ b) as nat % m) as u64,
    }
}

/// The flags of `a op b` (result `r`) per each mnemonic's Flags Affected: arithmetic via `flags_add`/`flags_sub`,
/// logic via `flags_logic` (CF, OF cleared, AF undefined).
pub open spec fn alu_flags(op: Alu, w: Width, a: u64, b: u64, c: bool, r: u64) -> Flags {
    match op {
        Alu::Add => flags_add(w, a, b, false),
        Alu::Adc => flags_add(w, a, b, c),
        Alu::Sub | Alu::Cmp => flags_sub(w, a, b, false),
        Alu::Sbb => flags_sub(w, a, b, c),
        _ => flags_logic(w, r),
    }
}

/// `exec_alu`'s body. Reads (destination, then source) precede the write; ADC/SBB fault on an undefined CF
/// (CTASM-R22); CMP and TEST write nothing.
pub open spec fn alu_exec(i: Instr, s: MState) -> Option<(MState, Seq<Leak>)> {
    match i {
        Instr::Alu { op, w, dst, src } => {
            let next = s.rip;
            match (read_opnd(s, dst, w, next), read_opnd(s, src, w, next)) {
                (Some((a, l1)), Some((b, l2))) => {
                    let carry: Option<bool> = match op { Alu::Adc | Alu::Sbb => s.flags.cf, _ => Some(false) };
                    match carry {
                        None => None,
                        Some(c) => {
                            let r = alu_val(op, w, a, b, c);
                            let f = alu_flags(op, w, a, b, c, r);
                            if op == Alu::Cmp || op == Alu::Test {
                                Some((with_flags(s, f), l1 + l2))
                            } else {
                                match write_opnd(s, dst, w, r, next) {
                                    Some((s2, l3)) => Some((with_flags(s2, f), l1 + l2 + l3)),
                                    None => None,
                                }
                            }
                        },
                    }
                },
                _ => None,
            }
        },
        _ => None,
    }
}

/// SDM witnesses: ADC on an undefined CF faults; `cmp rax, rax` (64-bit) changes no register and sets ZF, clears CF;
/// `add eax, 1` on 0xffffffff gives 0 with CF and ZF set and zero-extends into rax; `xor` leaves AF undefined.
proof fn witness_alu(s: MState, a: Gpr, b: Gpr)
    ensures
        s.flags.cf is None ==> alu_exec(Instr::Alu { op: Alu::Adc, w: Width::W8, dst: Opnd::Reg(a), src: Opnd::Reg(b) }, s) is None,
        s.flags.cf is None ==> alu_exec(Instr::Alu { op: Alu::Sbb, w: Width::W1, dst: Opnd::Reg(a), src: Opnd::Reg(b) }, s) is None,
        s.gpr.len() == 16 ==> (alu_exec(Instr::Alu { op: Alu::Cmp, w: Width::W8, dst: Opnd::Reg(a), src: Opnd::Reg(a) }, s)
            matches Some((s2, ev)) && s2.gpr == s.gpr && ev.len() == 0 && s2.flags.zf == Some(true) && s2.flags.cf == Some(false)),
        alu_val(Alu::Add, Width::W4, 0xffff_ffff, 1, false) == 0,
        alu_flags(Alu::Add, Width::W4, 0xffff_ffff, 1, false, 0).cf == Some(true),
        alu_flags(Alu::Add, Width::W4, 0xffff_ffff, 1, false, 0).zf == Some(true),
        alu_flags(Alu::Xor, Width::W8, 5, 3, false, 6).af is None,
        alu_val(Alu::Sub, Width::W1, 0, 1, false) == 0xff,
{
    assert(0xffff_ffffu64 as nat % 0x1_0000_0000nat == 0xffff_ffffnat) by (compute_only);
    assert(alu_flags(Alu::Add, Width::W4, 0xffff_ffff, 1, false, 0).cf == Some(true)
        && alu_flags(Alu::Add, Width::W4, 0xffff_ffff, 1, false, 0).zf == Some(true)
        && alu_val(Alu::Add, Width::W4, 0xffff_ffff, 1, false) == 0
        && alu_val(Alu::Sub, Width::W1, 0, 1, false) == 0xff) by (compute_only);
}

} // verus!
