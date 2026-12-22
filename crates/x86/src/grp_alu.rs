//! Instruction group `alu` (docs/x86/design.md §3-4): ADD OR ADC SBB AND SUB XOR CMP TEST (00-3D, 80/81/83, 84/85,
//! A8/A9). AST: `Alu`.
//! Bodies from phase ctasm's sem_alu, decode_alu (18ce0032).
use crate::isa::*;
use crate::prim::*;
use crate::prim_ops::*;
use crate::state::Flags;
#[cfg(verus_keep_ghost)]
use crate::state::*;
use crate::xops::*;
use crate::xstate::XState;
use vstd::prelude::*;

verus! {

// ---- decoder ----

/// The `op` of the 00-3D rows and the /digit of the 80-83 group (SDM Vol. 2 ADD, OR, ADC, SBB, AND, SUB, XOR, CMP).
pub open spec fn alu_of(k: u8) -> Alu {
    match k {
        0 => Alu::Add, 1 => Alu::Or, 2 => Alu::Adc, 3 => Alu::Sbb, 4 => Alu::And, 5 => Alu::Sub, 6 => Alu::Xor,
        _ => Alu::Cmp,
    }
}

/// `op r/m, r` (`to_rm`, SDM opcode column "/r" of 00, 01, 08, .. 84, 85) or `op r, r/m` (02, 03, ..).
pub open spec fn rm_row(bs: Seq<u8>, p: Pfx, n: nat, op: Alu, w: Width, to_rm: bool) -> Option<(Instr, nat)> {
    match mrm(bs, n + 1, p, w, true) {
        Some((reg, rm, end)) => {
            let r = Opnd::Reg(gpr_of(reg));
            Some((if to_rm { Instr::Alu { op, w, dst: rm, src: r } } else { Instr::Alu { op, w, dst: r, src: rm } }, end))
        },
        None => None,
    }
}

/// `op al, imm8` (04, 0C, .., A8) and `op rax|eax|ax, imm` (05, 0D, .., A9): the accumulator form.
pub open spec fn acc_row(bs: Seq<u8>, n: nat, op: Alu, w: Width) -> Option<(Instr, nat)> {
    match imm(bs, n + 1, iz_w(w)) {
        Some((v, l)) => Some((Instr::Alu { op, w, dst: Opnd::Reg(Gpr::Rax), src: Opnd::Imm(v) }, n + 1 + l)),
        None => None,
    }
}

/// `op r/m, imm` (80 /d ib, 81 /d iz, 83 /d ib sign-extended): the immediate follows the ModRM operand.
pub open spec fn grp1_row(bs: Seq<u8>, p: Pfx, n: nat, w: Width, iw: Width) -> Option<(Instr, nat)> {
    match mrm(bs, n + 1, p, w, false) {
        Some((reg, rm, end)) => match imm(bs, end, iw) {
            Some((v, l)) => Some((Instr::Alu { op: alu_of(reg % 8), w, dst: rm, src: Opnd::Imm(v) }, end + l)),
            None => None,
        },
        None => None,
    }
}

/// `test r/m, imm` (F6 /0 ib, F7 /0 iz; SDM Vol. 2 TEST). /1 is not in the SDM and refused.
pub open spec fn testi_row(bs: Seq<u8>, p: Pfx, n: nat, w: Width) -> Option<(Instr, nat)> {
    match mrm(bs, n + 1, p, w, false) {
        Some((reg, rm, end)) => if reg % 8 != 0 { None } else {
            match imm(bs, end, iz_w(w)) {
                Some((v, l)) => Some((Instr::Alu { op: Alu::Test, w, dst: rm, src: Opnd::Imm(v) }, end + l)),
                None => None,
            }
        },
        None => None,
    }
}

/// The ALU instruction whose opcode byte is `bs[n]`, after prefixes `p`: the instruction and the index after it.
pub open spec fn dec_alu(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    if n >= bs.len() || !row_ok(p, false) {
        None
    } else {
        let o = bs[n as int];
        if o < 0x40 && o & 7 < 4 {
            rm_row(bs, p, n, alu_of(o >> 3), wsel(p, o), o & 7 < 2)
        } else if o < 0x40 && o & 7 < 6 {
            acc_row(bs, n, alu_of(o >> 3), wsel(p, o))
        } else if o == 0x80 || o == 0x81 || o == 0x83 {
            grp1_row(bs, p, n, wsel(p, o), if o == 0x83 { Width::W1 } else { iz_w(wsel(p, o)) })
        } else if o == 0x84 || o == 0x85 {
            rm_row(bs, p, n, Alu::Test, wsel(p, o), true)
        } else if o == 0xf6 || o == 0xf7 {
            testi_row(bs, p, n, wsel(p, o))
        } else if o == 0xa8 || o == 0xa9 {
            acc_row(bs, n, Alu::Test, wsel(p, o))
        } else {
            None
        }
    }
}

fn rm_row_x(s: &[u8], p: Pfx, n: usize, op: Alu, w: Width, to_rm: bool) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> rm_row(s@, p, n as nat, op, w, to_rm) == Some((i, l as nat)) && n < l <= s@.len(),
{
    let len = s.len();
    match mrm_x(s, n + 1, p, w, true) {
        Some((reg, rm, end)) => {
            let r = Opnd::Reg(gpr_of_x(reg));
            Some((if to_rm { Instr::Alu { op, w, dst: rm, src: r } } else { Instr::Alu { op, w, dst: r, src: rm } }, end))
        },
        None => None,
    }
}

fn acc_row_x(s: &[u8], n: usize, op: Alu, w: Width) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> acc_row(s@, n as nat, op, w) == Some((i, l as nat)) && n < l <= s@.len(),
{
    let len = s.len();
    match imm_x(s, n + 1, iz_w_x(w)) {
        Some((v, l)) => Some((Instr::Alu { op, w, dst: Opnd::Reg(Gpr::Rax), src: Opnd::Imm(v) }, n + 1 + l)),
        None => None,
    }
}

fn grp1_row_x(s: &[u8], p: Pfx, n: usize, w: Width, iw: Width) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> grp1_row(s@, p, n as nat, w, iw) == Some((i, l as nat)) && n < l <= s@.len(),
{
    let len = s.len();
    match mrm_x(s, n + 1, p, w, false) {
        Some((reg, rm, end)) => match imm_x(s, end, iw) {
            Some((v, l)) => Some((Instr::Alu { op: alu_of_x(reg % 8), w, dst: rm, src: Opnd::Imm(v) }, end + l)),
            None => None,
        },
        None => None,
    }
}

fn alu_of_x(k: u8) -> (a: Alu)
    ensures a == alu_of(k),
{
    match k {
        0 => Alu::Add, 1 => Alu::Or, 2 => Alu::Adc, 3 => Alu::Sbb, 4 => Alu::And, 5 => Alu::Sub, 6 => Alu::Xor,
        _ => Alu::Cmp,
    }
}

fn testi_row_x(s: &[u8], p: Pfx, n: usize, w: Width) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> testi_row(s@, p, n as nat, w) == Some((i, l as nat)) && n < l <= s@.len(),
{
    let len = s.len();
    match mrm_x(s, n + 1, p, w, false) {
        Some((reg, rm, end)) => if reg % 8 != 0 { None } else {
            match imm_x(s, end, iz_w_x(w)) {
                Some((v, l)) => Some((Instr::Alu { op: Alu::Test, w, dst: rm, src: Opnd::Imm(v) }, end + l)),
                None => None,
            }
        },
        None => None,
    }
}

/// The ALU instruction at `s[n]` (opcode offset, prefixes `p`), as `dec_alu` reads it.
pub fn dec_alu_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> dec_alu(s@, p, n as nat) == Some((i, l as nat)) && n < l <= s@.len(),
{
    if !row_ok_x(p, false) {
        return None;
    }
    let o = s[n];
    let w = wsel_x(p, o);
    let len = s.len();
    if o < 0x40 && o & 7 < 4 {
        rm_row_x(s, p, n, alu_of_x(o >> 3), w, o & 7 < 2)
    } else if o < 0x40 && o & 7 < 6 {
        acc_row_x(s, n, alu_of_x(o >> 3), w)
    } else if o == 0x80 || o == 0x81 || o == 0x83 {
        grp1_row_x(s, p, n, w, if o == 0x83 { Width::W1 } else { iz_w_x(w) })
    } else if o == 0x84 || o == 0x85 {
        rm_row_x(s, p, n, Alu::Test, w, true)
    } else if o == 0xf6 || o == 0xf7 {
        testi_row_x(s, p, n, w)
    } else if o == 0xa8 || o == 0xa9 {
        acc_row_x(s, n, Alu::Test, w)
    } else {
        None
    }
}

// ---- effect ----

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

/// Reads (destination, then source) precede the write; ADC/SBB fault on an undefined CF
/// (D1); CMP and TEST write nothing.
pub open spec fn exec_alu(fs: u64, i: Instr, s: MState) -> Option<(MState, Seq<Leak>)> {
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

pub fn alu_val_x(op: Alu, w: Width, a: u64, b: u64, c: bool) -> (r: u64)
    requires !(w is W16),
    ensures r == alu_val(op, w, a, b, c),
{
    let m = wmod_x(w);
    let x = a as u128 % m;
    let y = b as u128 % m;
    let ci: u128 = if c { 1 } else { 0 };
    match op {
        Alu::Add => ((x + y) % m) as u64,
        Alu::Adc => ((x + y + ci) % m) as u64,
        Alu::Sub | Alu::Cmp => sub_mod_x(w, x, y, 0) as u64,
        Alu::Sbb => sub_mod_x(w, x, y, ci) as u64,
        Alu::And | Alu::Test => trunc_x(w, a & b),
        Alu::Or => trunc_x(w, a | b),
        Alu::Xor => trunc_x(w, a ^ b),
    }
}

pub fn alu_flags_x(op: Alu, w: Width, a: u64, b: u64, c: bool, r: u64) -> (f: Flags)
    requires !(w is W16),
    ensures f == alu_flags(op, w, a, b, c, r),
{
    match op {
        Alu::Add => Ops::flags_add_x(w, a, b, false),
        Alu::Adc => Ops::flags_add_x(w, a, b, c),
        Alu::Sub | Alu::Cmp => Ops::flags_sub_x(w, a, b, false),
        Alu::Sbb => Ops::flags_sub_x(w, a, b, c),
        _ => Ops::flags_logic_x(w, r),
    }
}

/// `exec_alu` run on a concrete state: what the differential test compares with the CPU.
pub fn exec_alu_x(fs: u64, i: &Instr, s: &mut XState) -> (r: bool)
    requires old(s).wf(),
    ensures
        final(s).wf(),
        match exec_alu(fs, *i, old(s)@) { Some((s2, _)) => r && final(s)@ == s2, None => !r },
{
    match i {
        Instr::Alu { op, w, dst, src } => {
            let (op, w, dst, src) = (*op, *w, *dst, *src);
            let next = s.rip;
            let a = match Ops::read_opnd_x(s, dst, w, next) { Some(a) => a, None => return false };
            let b = match Ops::read_opnd_x(s, src, w, next) { Some(b) => b, None => return false };
            let c = match op {
                Alu::Adc | Alu::Sbb => match s.flags.cf { Some(c) => c, None => return false },
                _ => false,
            };
            let r = alu_val_x(op, w, a, b, c);
            let f = alu_flags_x(op, w, a, b, c, r);
            if !matches!(op, Alu::Cmp | Alu::Test) && !Ops::write_opnd_x(s, dst, w, r, next) {
                return false;
            }
            s.flags = f;
            true
        },
        _ => false,
    }
}

// ---- witnesses ----

/// Encodings read by hand from SDM Vol. 2, and results: `add rax, rbx`, `cmp ax, -2`, `test al, 1` in both forms, `and eax, -16`;
/// `add al, ah` and an F3 prefix are refused. 32-bit wrap sets CF and ZF; `0 - 1` at one byte is 0xff.
proof fn witness_alu() {
    assert(dec_alu(seq![0x48u8, 0x01u8, 0xd8u8], Pfx { rex: Some(0x48u8), ..no_pfx() }, 1) == Some((Instr::Alu { op: Alu::Add, w: Width::W8,
        dst: Opnd::Reg(Gpr::Rax), src: Opnd::Reg(Gpr::Rbx) }, 3nat))) by (compute);
    assert(dec_alu(seq![0x66u8, 0x3du8, 0xfeu8, 0xffu8], Pfx { opsize: true, ..no_pfx() }, 1) == Some((Instr::Alu { op: Alu::Cmp, w: Width::W2,
        dst: Opnd::Reg(Gpr::Rax), src: Opnd::Imm(-2i64) }, 4nat))) by (compute);
    assert(dec_alu(seq![0xa8u8, 0x01u8], no_pfx(), 0) == Some((Instr::Alu { op: Alu::Test, w: Width::W1, dst: Opnd::Reg(Gpr::Rax),
        src: Opnd::Imm(1i64) }, 2nat))) by (compute);
    assert(dec_alu(seq![0xf6u8, 0xc3u8, 0x01u8], no_pfx(), 0) == Some((Instr::Alu { op: Alu::Test, w: Width::W1, dst: Opnd::Reg(Gpr::Rbx),
        src: Opnd::Imm(1i64) }, 3nat))) by (compute);
    assert(dec_alu(seq![0x83u8, 0xe0u8, 0xf0u8], no_pfx(), 0) == Some((Instr::Alu { op: Alu::And, w: Width::W4, dst: Opnd::Reg(Gpr::Rax),
        src: Opnd::Imm(-16i64) }, 3nat))) by (compute);
    assert(dec_alu(seq![0x00u8, 0xe0u8], no_pfx(), 0) is None) by (compute);
    assert(dec_alu(seq![0xf3u8, 0x01u8, 0xd8u8], Pfx { rep: true, ..no_pfx() }, 1) is None) by (compute);
    assert(alu_flags(Alu::Add, Width::W4, 0xffff_ffff, 1, false, 0).cf == Some(true)
        && alu_flags(Alu::Add, Width::W4, 0xffff_ffff, 1, false, 0).zf == Some(true)
        && alu_val(Alu::Add, Width::W4, 0xffff_ffff, 1, false) == 0
        && alu_val(Alu::Sub, Width::W1, 0, 1, false) == 0xff) by (compute_only);
}

} // verus!
