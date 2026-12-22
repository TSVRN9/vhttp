//! Instruction group `shift` (docs/x86/design.md §3-4): SHL SHR SAR ROL ROR RCL RCR SHLD SHRD (C0/C1, D0-D3, 0F
//! A4/A5/AC/AD), counts masked and flags undefined as the SDM says. AST: `Sh`, `Shd`. The values and flags are
//! `grp_shift_val`'s; the rows and the semantics are phase ctasm's `decode_shift` and `sem_shift` (18ce0032). An
//! RCL/RCR with an undefined CF, and an undefined SHLD/SHRD result, fault. A shift by a masked count of 0 still writes
//! its destination (so a 32-bit register destination zero-extends) and leaves every flag as it was.
#[cfg(verus_keep_ghost)]
use crate::grp_shift_val::*;
use crate::grp_shift_val::{flags_shd_x, flags_shift_x, shd_val_x, shift_val_x};
use crate::isa::*;
use crate::prim::*;
use crate::prim_ops::*;
#[cfg(verus_keep_ghost)]
use crate::state::*;
use crate::xops::*;
use crate::xstate::XState;
use vstd::prelude::*;

verus! {

/// The /digit of the shift group (SDM Vol. 2 SAL/SAR/SHL/SHR, ROL/ROR, RCL/RCR: /4 SHL, /5 SHR, /7 SAR, no /6).
pub open spec fn shift_of(reg: u8) -> Option<Shift> {
    match reg % 8 {
        0 => Some(Shift::Rol), 1 => Some(Shift::Ror), 2 => Some(Shift::Rcl), 3 => Some(Shift::Rcr),
        4 => Some(Shift::Shl), 5 => Some(Shift::Shr), 7 => Some(Shift::Sar), _ => None,
    }
}

/// C0 /d ib, C1 /d ib (count imm8), D0 /d, D1 /d (count 1), D2 /d, D3 /d (count CL): r/m8 for even opcodes, r/m `v`
/// for odd ones (SDM Vol. 2 RCL/RCR/ROL/ROR and SAL/SAR/SHL/SHR, opcode tables). The opcode is at `bs[n]`.
pub open spec fn sh_at(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    let op = bs[n as int];
    let byte = op % 2 == 0;
    let w = sz_w(p, byte);
    if !row_ok(p, byte) {
        None
    } else {
        match mrm(bs, n + 1, p, w, false) {
            None => None,
            Some((reg, o, e)) => match shift_of(reg) {
                None => None,
                Some(sop) => if op == 0xc0 || op == 0xc1 {
                    if e < bs.len() { Some((Instr::Sh { op: sop, w, dst: o, count: Count::Imm(bs[e as int]) }, e + 1)) } else { None }
                } else if op == 0xd0 || op == 0xd1 {
                    Some((Instr::Sh { op: sop, w, dst: o, count: Count::One }, e))
                } else {
                    Some((Instr::Sh { op: sop, w, dst: o, count: Count::Cl }, e))
                },
            },
        }
    }
}

/// 0F A4 /r ib SHLD r/m, r, imm8; 0F A5 /r SHLD r/m, r, CL; 0F AC /r ib SHRD imm8; 0F AD /r SHRD CL (SDM Vol. 2 SHLD,
/// SHRD). The `0F` is at `bs[n]`.
pub open spec fn shd_at(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    if n + 1 >= bs.len() {
        None
    } else {
        let op = bs[(n + 1) as int];
        if !(op == 0xa4 || op == 0xa5 || op == 0xac || op == 0xad) || !row_ok(p, false) {
            None
        } else {
            match mrm(bs, n + 2, p, opsz(p), true) {
                None => None,
                Some((reg, o, e)) => {
                    let left = op == 0xa4 || op == 0xa5;
                    if op == 0xa4 || op == 0xac {
                        if e < bs.len() {
                            Some((Instr::Shd { left, w: opsz(p), dst: o, src: gpr_of(reg), count: Count::Imm(bs[e as int]) },
                                e + 1))
                        } else {
                            None
                        }
                    } else {
                        Some((Instr::Shd { left, w: opsz(p), dst: o, src: gpr_of(reg), count: Count::Cl }, e))
                    }
                },
            }
        }
    }
}

/// The instruction whose opcode byte is `bs[n]`, after the prefixes `p`, and its whole length; `None` outside the rows.
pub open spec fn dec_shift(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    if n >= bs.len() {
        None
    } else {
        let op = bs[n as int];
        if op == 0xc0 || op == 0xc1 || op == 0xd0 || op == 0xd1 || op == 0xd2 || op == 0xd3 {
            sh_at(bs, p, n)
        } else if op == 0x0f {
            shd_at(bs, p, n)
        } else {
            None
        }
    }
}

fn shift_of_x(reg: u8) -> (r: Option<Shift>)
    ensures r == shift_of(reg),
{
    match reg % 8 {
        0 => Some(Shift::Rol), 1 => Some(Shift::Ror), 2 => Some(Shift::Rcl), 3 => Some(Shift::Rcr),
        4 => Some(Shift::Shl), 5 => Some(Shift::Shr), 7 => Some(Shift::Sar), _ => None,
    }
}

fn sh_at_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> sh_at(s@, p, n as nat) == Some((i, l as nat)) && n < l <= s@.len(),
{
    let len = s.len();
    let op = s[n];
    let byte = op % 2 == 0;
    let w = sz_w_x(p, byte);
    if !row_ok_x(p, byte) {
        return None;
    }
    match mrm_x(s, n + 1, p, w, false) {
        None => None,
        Some((reg, o, e)) => match shift_of_x(reg) {
            None => None,
            Some(sop) => if op == 0xc0 || op == 0xc1 {
                if e < len { Some((Instr::Sh { op: sop, w, dst: o, count: Count::Imm(s[e]) }, e + 1)) } else { None }
            } else if op == 0xd0 || op == 0xd1 {
                Some((Instr::Sh { op: sop, w, dst: o, count: Count::One }, e))
            } else {
                Some((Instr::Sh { op: sop, w, dst: o, count: Count::Cl }, e))
            },
        },
    }
}

fn shd_at_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> shd_at(s@, p, n as nat) == Some((i, l as nat)) && n < l <= s@.len(),
{
    let len = s.len();
    if n + 1 >= len {
        return None;
    }
    let op = s[n + 1];
    if !(op == 0xa4 || op == 0xa5 || op == 0xac || op == 0xad) || !row_ok_x(p, false) {
        return None;
    }
    let w = opsz_x(p);
    match mrm_x(s, n + 2, p, w, true) {
        None => None,
        Some((reg, o, e)) => {
            let left = op == 0xa4 || op == 0xa5;
            if op == 0xa4 || op == 0xac {
                if e < len {
                    Some((Instr::Shd { left, w, dst: o, src: gpr_of_x(reg), count: Count::Imm(s[e]) }, e + 1))
                } else {
                    None
                }
            } else {
                Some((Instr::Shd { left, w, dst: o, src: gpr_of_x(reg), count: Count::Cl }, e))
            }
        },
    }
}

pub fn dec_shift_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> dec_shift(s@, p, n as nat) == Some((i, l as nat)) && n < l <= s@.len(),
{
    let op = s[n];
    if op == 0xc0 || op == 0xc1 || op == 0xd0 || op == 0xd1 || op == 0xd2 || op == 0xd3 {
        sh_at_x(s, p, n)
    } else if op == 0x0f {
        shd_at_x(s, p, n)
    } else {
        None
    }
}

/// SHL SHR SAR ROL ROR RCL RCR.
pub open spec fn exec_sh(op: Shift, w: Width, dst: Opnd, count: Count, s: MState) -> Option<(MState, Seq<Leak>)> {
    let cnt = count_val(s, count);
    if (op == Shift::Rcl || op == Shift::Rcr) && s.flags.cf is None {
        None
    } else {
        match read_opnd(s, dst, w, s.rip) {
            None => None,
            Some((v, rl)) => match write_opnd(s, dst, w, shift_val(op, w, v, cnt, s.flags.cf == Some(true)), s.rip) {
                None => None,
                Some((s2, wl)) => Some((with_flags(s2, flags_shift(op, w, v, cnt, s.flags)), rl + wl)),
            },
        }
    }
}

/// SHLD SHRD.
pub open spec fn exec_shd(left: bool, w: Width, dst: Opnd, src: Gpr, count: Count, s: MState) -> Option<(MState, Seq<Leak>)> {
    let cnt = count_val(s, count);
    match (read_opnd(s, dst, w, s.rip), read_opnd(s, Opnd::Reg(src), w, s.rip)) {
        (Some((v, rl)), Some((y, _))) => match shd_val(left, w, v, y, cnt) {
            None => None,
            Some(r) => match write_opnd(s, dst, w, r, s.rip) {
                None => None,
                Some((s2, wl)) => Some((with_flags(s2, flags_shd(left, w, v, y, cnt, s.flags)), rl + wl)),
            },
        },
        _ => None,
    }
}

/// The effect of `i` on `s`, whose `rip` is already the next instruction's address, and its `Rd`/`Wr` events in
/// order; `fs` is the FS base. `None` is a fault, an undefined value read, or an `i` of another group.
pub open spec fn exec_shift(fs: u64, i: Instr, s: MState) -> Option<(MState, Seq<Leak>)> {
    match i {
        Instr::Sh { op, w, dst, count } => exec_sh(op, w, dst, count, s),
        Instr::Shd { left, w, dst, src, count } => exec_shd(left, w, dst, src, count, s),
        _ => None,
    }
}

fn count_x(s: &XState, c: Count) -> (r: u64)
    requires s.wf(),
    ensures r == count_val(s@, c),
{
    match c { Count::Imm(k) => k as u64, Count::Cl => s.gpr[1] % 256, Count::One => 1 }
}

fn sh_x(op: Shift, w: Width, dst: Opnd, count: Count, s: &mut XState) -> (r: bool)
    requires old(s).wf(),
    ensures
        final(s).wf(),
        match exec_sh(op, w, dst, count, old(s)@) { Some((s2, _)) => r && final(s)@ == s2, None => !r },
{
    hide(read_opnd);
    hide(write_opnd);
    hide(shift_val);
    hide(flags_shift);
    if matches!(w, Width::W16) {
        proof { reveal(read_opnd); }
        return false;
    }
    let rip = s.rip;
    let f = s.flags;
    let cnt = count_x(s, count);
    if matches!(op, Shift::Rcl | Shift::Rcr) && f.cf.is_none() {
        return false;
    }
    let v = match Ops::read_opnd_x(s, dst, w, rip) { Some(v) => v, None => return false };
    let cf = match f.cf { Some(c) => c, None => false };
    assert(cf == (f.cf == Some(true)));
    let r = shift_val_x(op, w, v, cnt, cf);
    if !Ops::write_opnd_x(s, dst, w, r, rip) {
        return false;
    }
    s.flags = flags_shift_x(op, w, v, cnt, f);
    true
}

fn shd_x(left: bool, w: Width, dst: Opnd, src: Gpr, count: Count, s: &mut XState) -> (r: bool)
    requires old(s).wf(),
    ensures
        final(s).wf(),
        match exec_shd(left, w, dst, src, count, old(s)@) { Some((s2, _)) => r && final(s)@ == s2, None => !r },
{
    hide(read_opnd);
    hide(write_opnd);
    hide(shd_val);
    hide(flags_shd);
    if matches!(w, Width::W16) {
        proof { reveal(read_opnd); }
        return false;
    }
    let rip = s.rip;
    let f = s.flags;
    let cnt = count_x(s, count);
    let v = match Ops::read_opnd_x(s, dst, w, rip) { Some(v) => v, None => return false };
    let y = match Ops::read_opnd_x(s, Opnd::Reg(src), w, rip) { Some(y) => y, None => return false };
    let r = match shd_val_x(left, w, v, y, cnt) { Some(r) => r, None => return false };
    if !Ops::write_opnd_x(s, dst, w, r, rip) {
        return false;
    }
    s.flags = flags_shd_x(left, w, v, y, cnt, f);
    true
}

/// `exec_shift` run on a concrete state: what the differential test compares with the CPU.
pub fn exec_shift_x(fs: u64, i: &Instr, s: &mut XState) -> (r: bool)
    requires old(s).wf(),
    ensures
        final(s).wf(),
        match exec_shift(fs, *i, old(s)@) { Some((s2, _)) => r && final(s)@ == s2, None => !r },
{
    match *i {
        Instr::Sh { op, w, dst, count } => sh_x(op, w, dst, count, s),
        Instr::Shd { left, w, dst, src, count } => shd_x(left, w, dst, src, count, s),
        _ => false,
    }
}

// ---- witnesses ----

/// SDM rows on concrete bytes: `shl rax, 4` (48 c1 e0 04), `shr eax, 1` (d1 e8), `shld edx, eax, cl` (0f a5 c2);
/// /6 and `shl ah, 1` (no REX: ah) reject.
proof fn witness_dec_shift() {
    assert(dec_shift(seq![0x48u8, 0xc1u8, 0xe0u8, 0x04u8], Pfx { opsize: false, rep: false, repne: false, cs: false,
        lock: false, fs: false, rex: Some(0x48u8) }, 1) == Some((
        Instr::Sh { op: Shift::Shl, w: Width::W8, dst: Opnd::Reg(Gpr::Rax), count: Count::Imm(4) }, 4nat))) by (compute);
    assert(dec_shift(seq![0xd1u8, 0xe8u8], no_pfx(), 0) == Some((
        Instr::Sh { op: Shift::Shr, w: Width::W4, dst: Opnd::Reg(Gpr::Rax), count: Count::One }, 2nat))) by (compute);
    assert(dec_shift(seq![0x0fu8, 0xa5u8, 0xc2u8], no_pfx(), 0) == Some((
        Instr::Shd { left: true, w: Width::W4, dst: Opnd::Reg(Gpr::Rdx), src: Gpr::Rax, count: Count::Cl }, 3nat))) by (compute);
    assert(dec_shift(seq![0xd1u8, 0xf0u8], no_pfx(), 0) is None) by (compute);
    assert(dec_shift(seq![0xd0u8, 0xe4u8], no_pfx(), 0) is None) by (compute);
}

/// `rcl $1, %rax` on an undefined CF faults; `shl $0, %rax` leaves the flags as they were.
proof fn witness_shift(s: MState)
    ensures
        s.flags.cf is None ==> exec_shift(0, Instr::Sh { op: Shift::Rcl, w: Width::W8, dst: Opnd::Reg(Gpr::Rax),
            count: Count::One }, s) is None,
        s.gpr.len() == 16 ==> match exec_shift(0, Instr::Sh { op: Shift::Shl, w: Width::W8, dst: Opnd::Reg(Gpr::Rax),
            count: Count::Imm(0) }, s) {
            Some((s2, lk)) => s2.flags == s.flags && lk == Seq::<Leak>::empty(),
            None => false,
        },
{
    if s.gpr.len() == 16 {
        assert(Seq::<Leak>::empty() + Seq::<Leak>::empty() =~= Seq::<Leak>::empty());
    }
}

} // verus!
