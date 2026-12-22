//! Instruction group `flag` (docs/x86/design.md §3-4): SETcc, CMOVcc, BT/BTS/BTR/BTC, BSF, BSR, TZCNT (0F 40-4F, 0F
//! 90-9F, 0F A3/AB/B3/BA/BB, 0F BC/BD). BSF/BSR of 0 is `None`: the SDM leaves the destination undefined. F3 0F BC
//! is TZCNT only on a CPU with BMI1 and BSF on another; the two agree on a nonzero source but for the flags (design
//! §3), so `exec_flag` gives TZCNT of 0 `None` as well and only the flags both define. AST: `Bit`, `Setcc`, `Cmov`,
//! `Scan`.
//! Bodies from phase ctasm's sem_flag, decode_flag; `Scan` is new (18ce0032).
use crate::isa::*;
use crate::prim::*;
use crate::prim_ops::*;
use crate::state::Flags;
#[cfg(verus_keep_ghost)]
use crate::state::*;
use crate::xops::*;
use crate::xstate::XState;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma2_to64, lemma_pow2_adds, pow2};
use vstd::prelude::*;

verus! {

// ---- decoder ----

/// The bit-test operation of the opcode's or /digit's low two bits (SDM Vol. 2 BT, BTS, BTR, BTC).
pub open spec fn bit_of(n: u8) -> BitOp {
    if n % 4 == 0 { BitOp::Bt } else if n % 4 == 1 { BitOp::Bts } else if n % 4 == 2 { BitOp::Btr } else { BitOp::Btc }
}

/// The two-byte rows, the `0F` at `bs[n]`:
/// - 0F 40+cc /r CMOVcc r, r/m (SDM Vol. 2 CMOVcc).
/// - 0F 90+cc SETcc r/m8 (the reg field is unused).
/// - 0F A3 BT r/m, r; AB BTS; B3 BTR; BB BTC.
/// - 0F BC /r BSF, 0F BD /r BSR, F3 0F BC /r TZCNT. F3 0F BD is LZCNT or BSR by the CPU, with different results: refused.
/// - 0F BA /4 BT r/m, imm8; /5 BTS; /6 BTR; /7 BTC (the bit offset is the unsigned imm8).
pub open spec fn dec_flag(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    if n + 1 >= bs.len() || bs[n as int] != 0x0f {
        None
    } else {
        let op = bs[(n + 1) as int];
        if 0x40 <= op && op <= 0x4f {
            if !row_ok(p, false) {
                None
            } else {
                match modrm(bs, n + 2, p) {
                    None => None,
                    Some((reg, o, l)) => Some((Instr::Cmov { c: cond_of(op), w: opsz(p), dst: gpr_of(reg), src: o }, n + 2 + l)),
                }
            }
        } else if 0x90 <= op && op <= 0x9f {
            if !row_ok(p, true) {
                None
            } else {
                match modrm(bs, n + 2, p) {
                    None => None,
                    Some((reg, o, l)) => if byte_reg_ok(p, o) {
                        Some((Instr::Setcc { c: cond_of(op), dst: o }, n + 2 + l))
                    } else {
                        None
                    },
                }
            }
        } else if op == 0xa3 || op == 0xab || op == 0xb3 || op == 0xbb {
            if !row_ok(p, false) {
                None
            } else {
                match modrm(bs, n + 2, p) {
                    None => None,
                    Some((reg, o, l)) => Some((Instr::Bit { op: bit_of(op >> 3u8), w: opsz(p), dst: o,
                        bit: Opnd::Reg(gpr_of(reg)) }, n + 2 + l)),
                }
            }
        } else if op == 0xba {
            if !row_ok(p, false) {
                None
            } else {
                match modrm(bs, n + 2, p) {
                    None => None,
                    Some((reg, o, l)) => {
                        let e = n + 2 + l;
                        if reg % 8 >= 4 && e < bs.len() {
                            Some((Instr::Bit { op: bit_of(reg % 8), w: opsz(p), dst: o, bit: Opnd::Imm(bs[e as int] as i64) },
                                e + 1))
                        } else {
                            None
                        }
                    },
                }
            }
        } else if op == 0xbc || op == 0xbd {
            if p.repne || p.cs || p.fs || p.lock || (p.rep && op == 0xbd) {
                None
            } else {
                match modrm(bs, n + 2, p) {
                    None => None,
                    Some((reg, o, l)) => Some((Instr::Scan { op: if op == 0xbd { ScanOp::Bsr } else if p.rep { ScanOp::Tzcnt } else { ScanOp::Bsf },
                        w: opsz(p), dst: gpr_of(reg), src: o }, n + 2 + l)),
                }
            }
        } else {
            None
        }
    }
}

fn bit_of_x(n: u8) -> (r: BitOp)
    ensures r == bit_of(n),
{
    if n % 4 == 0 { BitOp::Bt } else if n % 4 == 1 { BitOp::Bts } else if n % 4 == 2 { BitOp::Btr } else { BitOp::Btc }
}

pub fn dec_flag_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> dec_flag(s@, p, n as nat) == Some((i, l as nat)) && n < l <= s@.len(),
{
    let len = s.len();
    if n + 1 >= s.len() || s[n] != 0x0f {
        return None;
    }
    let op = s[n + 1];
    if 0x40 <= op && op <= 0x4f {
        if !row_ok_x(p, false) {
            None
        } else {
            match modrm_x(s, n + 2, p) {
                None => None,
                Some((reg, o, l)) => Some((Instr::Cmov { c: cond_of_x(op), w: opsz_x(p), dst: gpr_of_x(reg), src: o }, n + 2 + l)),
            }
        }
    } else if 0x90 <= op && op <= 0x9f {
        if !row_ok_x(p, true) {
            None
        } else {
            match modrm_x(s, n + 2, p) {
                None => None,
                Some((reg, o, l)) => if byte_reg_ok_x(p, o) {
                    Some((Instr::Setcc { c: cond_of_x(op), dst: o }, n + 2 + l))
                } else {
                    None
                },
            }
        }
    } else if op == 0xa3 || op == 0xab || op == 0xb3 || op == 0xbb {
        if !row_ok_x(p, false) {
            None
        } else {
            match modrm_x(s, n + 2, p) {
                None => None,
                Some((reg, o, l)) => Some((Instr::Bit { op: bit_of_x(op >> 3u8), w: opsz_x(p), dst: o,
                    bit: Opnd::Reg(gpr_of_x(reg)) }, n + 2 + l)),
            }
        }
    } else if op == 0xba {
        if !row_ok_x(p, false) {
            None
        } else {
            match modrm_x(s, n + 2, p) {
                None => None,
                Some((reg, o, l)) => {
                    let e = n + 2 + l;
                    if reg % 8 >= 4 && e < s.len() {
                        Some((Instr::Bit { op: bit_of_x(reg % 8), w: opsz_x(p), dst: o, bit: Opnd::Imm(s[e] as i64) }, e + 1))
                    } else {
                        None
                    }
                },
            }
        }
    } else if op == 0xbc || op == 0xbd {
        if p.repne || p.cs || p.fs || p.lock || (p.rep && op == 0xbd) {
            None
        } else {
            match modrm_x(s, n + 2, p) {
                None => None,
                Some((reg, o, l)) => Some((Instr::Scan { op: if op == 0xbd { ScanOp::Bsr } else if p.rep { ScanOp::Tzcnt } else { ScanOp::Bsf },
                    w: opsz_x(p), dst: gpr_of_x(reg), src: o }, n + 2 + l)),
            }
        }
    } else {
        None
    }
}

// ---- effect ----

pub open spec fn bit_set(x: nat, k: nat) -> nat { if bit(x, k) { x } else { x + pow2(k) } }

pub open spec fn bit_clr(x: nat, k: nat) -> nat { if bit(x, k) { (x - pow2(k)) as nat } else { x } }

/// `x` after `op` on bit `k`.
pub open spec fn bit_new(op: BitOp, x: nat, k: nat) -> nat {
    match op {
        BitOp::Bt => x,
        BitOp::Bts => bit_set(x, k),
        BitOp::Btr => bit_clr(x, k),
        BitOp::Btc => if bit(x, k) { bit_clr(x, k) } else { bit_set(x, k) },
    }
}

/// The (operand-sized word offset, bit index) a bit operand selects: an imm8 is taken modulo the size; a register
/// offset is signed and, against memory, reaches `off div size` words away (SDM Vol. 2 BT).
pub open spec fn bit_loc(s: MState, w: Width, bo: Opnd, mem_dst: bool) -> Option<(int, nat)> {
    let n = wbits(w) as int;
    match bo {
        Opnd::Imm(k) => Some((0, ((k as int % 256) % n) as nat)),
        Opnd::Reg(r) => {
            let off = sx(w, s.gpr[gpr_index(r) as int] as nat);
            Some((if mem_dst { off / n } else { 0 }, (off % n) as nat))
        },
        _ => None,
    }
}

/// BT's flags: CF the bit, ZF unchanged, OF SF AF PF undefined.
pub open spec fn bt_flags(f: Flags, c: bool) -> Flags {
    Flags { cf: Some(c), pf: None, af: None, zf: f.zf, sf: None, of: None }
}

/// The least set bit of `x`, `x` nonzero (SDM Vol. 2 BSF, TZCNT).
pub open spec fn low_bit(x: nat) -> nat
    decreases x,
{
    if x == 0 || x % 2 == 1 { 0 } else { 1 + low_bit(x / 2) }
}

/// The greatest set bit of `x`, `x` nonzero (SDM Vol. 2 BSR).
pub open spec fn high_bit(x: nat) -> nat
    decreases x,
{
    if x <= 1 { 0 } else { 1 + high_bit(x / 2) }
}

/// The flags of a scan of a nonzero source with result `r` (SDM Vol. 2 BSF, BSR: ZF cleared, the rest undefined). For the
/// bytes of TZCNT only what a CPU with BMI1 (ZF = result is 0) and one without (BSF) agree on (design D2).
pub open spec fn scan_flags(op: ScanOp, r: nat) -> Flags {
    Flags { cf: None, pf: None, af: None, zf: if op is Tzcnt && r == 0 { None } else { Some(false) }, sf: None, of: None }
}

pub open spec fn exec_flag(fs: u64, i: Instr, s: MState) -> Option<(MState, Seq<Leak>)> {
    match i {
        Instr::Bit { op, w, dst, bit: bo } => {
            if w == Width::W1 || w == Width::W16 {
                None
            } else {
                match bit_loc(s, w, bo, dst is Mem) {
                    None => None,
                    Some((word, k)) => match dst {
                        Opnd::Reg(_) => match read_opnd(s, dst, w, s.rip) {
                            None => None,
                            Some((v, rl)) => {
                                let c = bit(v as nat, k);
                                if op == BitOp::Bt {
                                    Some((with_flags(s, bt_flags(s.flags, c)), rl))
                                } else {
                                    match write_opnd(s, dst, w, bit_new(op, v as nat, k) as u64, s.rip) {
                                        None => None,
                                        Some((s2, wl)) => Some((with_flags(s2, bt_flags(s.flags, c)), rl + wl)),
                                    }
                                }
                            },
                        },
                        Opnd::Mem(m) => {
                            let a = wrap(ea(s, m, s.rip) as int + word * width_bytes(w) as int);
                            let nb = width_bytes(w);
                            match read_mem(s, a, nb) {
                                None => None,
                                Some(x) => {
                                    let c = bit(x, k);
                                    if op == BitOp::Bt {
                                        Some((with_flags(s, bt_flags(s.flags, c)), seq![Leak::Rd(a, nb)]))
                                    } else {
                                        match write_mem(s, a, nb, bit_new(op, x, k)) {
                                            None => None,
                                            Some(s2) => Some((with_flags(s2, bt_flags(s.flags, c)),
                                                seq![Leak::Rd(a, nb), Leak::Wr(a, nb)])),
                                        }
                                    }
                                },
                            }
                        },
                        _ => None,
                    },
                }
            }
        },
        Instr::Setcc { c, dst } => match cond(c, s.flags) {
            None => None,
            Some(b) => write_opnd(s, dst, Width::W1, if b { 1 } else { 0 }, s.rip),
        },
        // CMOVcc reads its source whatever the condition; a false 32-bit move still zero-extends the destination.
        Instr::Cmov { c, w, dst, src } => match (cond(c, s.flags), read_opnd(s, src, w, s.rip)) {
            (Some(b), Some((v, rl))) => {
                let old = (s.gpr[gpr_index(dst) as int] as nat % wmod(w)) as u64;
                match write_opnd(s, Opnd::Reg(dst), w, if b { v } else { old }, s.rip) {
                    None => None,
                    Some((s2, wl)) => Some((s2, rl + wl)),
                }
            },
            _ => None,
        },
        // The source is read at `w`; a zero source leaves the destination undefined: a fault (design D2).
        Instr::Scan { op, w, dst, src } => match read_opnd(s, src, w, s.rip) {
            None => None,
            Some((v, rl)) => if v == 0 { None } else {
                let r = if op is Bsr { high_bit(v as nat) } else { low_bit(v as nat) };
                match write_opnd(s, Opnd::Reg(dst), w, r as u64, s.rip) {
                    None => None,
                    Some((s2, wl)) => Some((with_flags(s2, scan_flags(op, r)), rl + wl)),
                }
            },
        },
        _ => None,
    }
}

fn bit_x(x: u64, k: u64) -> (r: bool)
    requires k < 64,
    ensures r == bit(x as nat, k as nat),
{
    proof { vstd::bits::lemma_u64_shr_is_div(x, k); }
    (x >> k) % 2 == 1
}

fn bit_new_x(op: BitOp, x: u64, k: u64) -> (r: u64)
    requires k < 64,
    ensures r == bit_new(op, x as nat, k as nat),
{
    let c = bit_x(x, k);
    let m = 1u64 << k;
    proof {
        vstd::bits::lemma_u64_pow2_no_overflow(k as nat);
        vstd::bits::lemma_u64_shl_is_mul(1, k);
        vstd::bits::lemma_u64_shr_is_div(x, k);
        assert((x >> k) % 2 == 1 ==> x >= 1u64 << k) by (bit_vector) requires k < 64;
        assert((x >> k) % 2 == 0 ==> x <= 0xffff_ffff_ffff_ffffu64 - (1u64 << k)) by (bit_vector) requires k < 64;
    }
    match op {
        BitOp::Bt => x,
        BitOp::Bts => if c { x } else { x + m },
        BitOp::Btr => if c { x - m } else { x },
        BitOp::Btc => if c { x - m } else { x + m },
    }
}

/// `bit_loc`, the word offset already in bytes.
fn bit_loc_x(s: &XState, w: Width, bo: Opnd, mem_dst: bool) -> (r: Option<(i64, u64)>)
    requires w is W2 || w is W4 || w is W8,
    ensures
        match bit_loc(s@, w, bo, mem_dst) {
            Some((d, k)) => r matches Some((b, j)) && b == d * width_bytes(w) && j == k && k < wbits(w) <= 64,
            None => r is None,
        },
{
    let (nb, n, q) = match w { Width::W2 => (2u64, 16u64, 0x800_0000_0000_0000u64), Width::W4 => (4, 32, 0x400_0000_0000_0000),
        _ => (8, 64, 0x200_0000_0000_0000) };
    match bo {
        Opnd::Imm(k) => {
            let u = add_wrap_imm(k, Width::W1);
            Some((0, (u % 256) % n))
        },
        Opnd::Reg(r) => {
            let off = sx_x(w, s.gpr[Ops::gpr_index_x(r)]);
            let u = (off + 0x8000_0000_0000_0000) as u64;
            proof {
                assert(u as int == off as int + q as int * n as int);
                vstd::arithmetic::div_mod::lemma_hoist_over_denominator(off as int, q as int, n as nat);
                vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(q as int, off as int, n as int);
            }
            let d = (u / n) as i64 - q as i64;
            assert(-0x4000_0000_0000_0000 <= d * nb <= 0x4000_0000_0000_0000) by (nonlinear_arith)
                requires -0x800_0000_0000_0000 <= d <= 0x800_0000_0000_0000, 2 <= nb <= 8;
            Some((if mem_dst { d * nb as i64 } else { 0 }, u % n))
        },
        _ => None,
    }
}

/// The index loops of the scans: `y` is what is left of `x` after `k` halvings.
fn low_bit_x(x: u64) -> (r: u64)
    requires x != 0,
    ensures r == low_bit(x as nat), r < 64,
{
    let mut y = x;
    let mut k: u64 = 0;
    proof { lemma2_to64(); }
    while y % 2 == 0
        invariant y != 0, k < 64, y < pow2((64 - k) as nat), low_bit(x as nat) == k + low_bit(y as nat),
        decreases y,
    {
        proof { lemma2_to64(); lemma_pow2_adds(1, (63 - k) as nat); }
        y = y / 2;
        k = k + 1;
    }
    k
}

fn high_bit_x(x: u64) -> (r: u64)
    requires x != 0,
    ensures r == high_bit(x as nat), r < 64,
{
    let mut y = x;
    let mut k: u64 = 0;
    proof { lemma2_to64(); }
    while y > 1
        invariant y != 0, k < 64, y < pow2((64 - k) as nat), high_bit(x as nat) == k + high_bit(y as nat),
        decreases y,
    {
        proof { lemma2_to64(); lemma_pow2_adds(1, (63 - k) as nat); }
        y = y / 2;
        k = k + 1;
    }
    k
}

fn bt_flags_x(f: Flags, c: bool) -> (r: Flags)
    ensures r == bt_flags(f, c),
{
    Flags { cf: Some(c), pf: None, af: None, zf: f.zf, sf: None, of: None }
}

fn exec_bit_x(fs: u64, op: BitOp, w: Width, dst: Opnd, bo: Opnd, s: &mut XState) -> (r: bool)
    requires old(s).wf(),
    ensures
        final(s).wf(),
        match exec_flag(fs, Instr::Bit { op, w, dst, bit: bo }, old(s)@) { Some((s2, _)) => r && final(s)@ == s2, None => !r },
{
    if matches!(w, Width::W1 | Width::W16) {
        return false;
    }
    let next = s.rip;
    let f = s.flags;
    let (d, k) = match bit_loc_x(s, w, bo, matches!(dst, Opnd::Mem(_))) { Some(v) => v, None => return false };
    match dst {
        Opnd::Reg(_) => {
            let v = match Ops::read_opnd_x(s, dst, w, next) { Some(v) => v, None => return false };
            if !matches!(op, BitOp::Bt) && !Ops::write_opnd_x(s, dst, w, bit_new_x(op, v, k), next) {
                return false;
            }
            s.flags = bt_flags_x(f, bit_x(v, k));
            true
        },
        Opnd::Mem(m) => {
            let a = add_wrap(Ops::ea_x(s, m, next) as u128, d);
            let nb = Ops::width_bytes_x(w);
            let v = match Ops::read_mem_x(s, a, nb) { Some(v) => v, None => return false };
            proof { lemma_le_bound(s@.mem, a, width_bytes(w)); lemma_wmod_pow2(w); }
            let v = v as u64;
            if !matches!(op, BitOp::Bt) && !Ops::write_mem_x(s, a, nb, bit_new_x(op, v, k) as u128) {
                return false;
            }
            s.flags = bt_flags_x(f, bit_x(v, k));
            true
        },
        _ => false,
    }
}

/// `exec_flag` run on a concrete state: what the differential test compares with the CPU.
pub fn exec_flag_x(fs: u64, i: &Instr, s: &mut XState) -> (r: bool)
    requires old(s).wf(),
    ensures
        final(s).wf(),
        match exec_flag(fs, *i, old(s)@) { Some((s2, _)) => r && final(s)@ == s2, None => !r },
{
    let next = s.rip;
    match i {
        Instr::Bit { op, w, dst, bit } => exec_bit_x(fs, *op, *w, *dst, *bit, s),
        Instr::Setcc { c, dst } => match Ops::cond_x(*c, s.flags) {
            Some(b) => Ops::write_opnd_x(s, *dst, Width::W1, if b { 1 } else { 0 }, next),
            None => false,
        },
        Instr::Cmov { c, w, dst, src } => {
            let b = match Ops::cond_x(*c, s.flags) { Some(b) => b, None => return false };
            let v = match Ops::read_opnd_x(s, *src, *w, next) { Some(v) => v, None => return false };
            let x = if b { v } else { trunc_x(*w, s.gpr[Ops::gpr_index_x(*dst)]) };
            Ops::write_opnd_x(s, Opnd::Reg(*dst), *w, x, next)
        },
        Instr::Scan { op, w, dst, src } => {
            let v = match Ops::read_opnd_x(s, *src, *w, next) { Some(v) => v, None => return false };
            if v == 0 {
                return false;
            }
            let r = if matches!(op, ScanOp::Bsr) { high_bit_x(v) } else { low_bit_x(v) };
            if !Ops::write_opnd_x(s, Opnd::Reg(*dst), *w, r, next) {
                return false;
            }
            s.flags = Flags { cf: None, pf: None, af: None, zf: if matches!(op, ScanOp::Tzcnt) && r == 0 { None } else { Some(false) }, sf: None,
                of: None };
            true
        },
        _ => false,
    }
}

// ---- witnesses ----

/// Encodings read by hand from SDM Vol. 2: `bt r12, rax`, `setb al`, `cmovae eax, ebx`, `bts eax, 5`, `tzcnt ecx, eax`, `bsr rcx, rax`;
/// `0f ba /3`, `setb ah` and LZCNT are refused. `btr` of bit 2 of 5 is 1; the scans of 0x50 give 4 and 6.
proof fn witness_flag() {
    assert(dec_flag(seq![0x49u8, 0x0fu8, 0xa3u8, 0xc4u8], Pfx { rex: Some(0x49u8), ..no_pfx() }, 1) == Some((Instr::Bit { op: BitOp::Bt,
        w: Width::W8, dst: Opnd::Reg(Gpr::R12), bit: Opnd::Reg(Gpr::Rax) }, 4nat))) by (compute);
    assert(dec_flag(seq![0x0fu8, 0x92u8, 0xc0u8], no_pfx(), 0) == Some((Instr::Setcc { c: Cond::B, dst: Opnd::Reg(Gpr::Rax) }, 3nat)))
        by (compute);
    assert(dec_flag(seq![0x0fu8, 0x43u8, 0xc3u8], no_pfx(), 0) == Some((Instr::Cmov { c: Cond::Ae, w: Width::W4, dst: Gpr::Rax,
        src: Opnd::Reg(Gpr::Rbx) }, 3nat))) by (compute);
    assert(dec_flag(seq![0x0fu8, 0xbau8, 0xe8u8, 0x05u8], no_pfx(), 0) == Some((Instr::Bit { op: BitOp::Bts, w: Width::W4,
        dst: Opnd::Reg(Gpr::Rax), bit: Opnd::Imm(5i64) }, 4nat))) by (compute);
    assert(dec_flag(seq![0xf3u8, 0x0fu8, 0xbcu8, 0xc8u8], Pfx { rep: true, ..no_pfx() }, 1) == Some((Instr::Scan { op: ScanOp::Tzcnt,
        w: Width::W4, dst: Gpr::Rcx, src: Opnd::Reg(Gpr::Rax) }, 4nat))) by (compute);
    assert(dec_flag(seq![0x48u8, 0x0fu8, 0xbdu8, 0xc8u8], Pfx { rex: Some(0x48u8), ..no_pfx() }, 1) == Some((Instr::Scan { op: ScanOp::Bsr,
        w: Width::W8, dst: Gpr::Rcx, src: Opnd::Reg(Gpr::Rax) }, 4nat))) by (compute);
    assert(dec_flag(seq![0xf3u8, 0x0fu8, 0xbdu8, 0xc8u8], Pfx { rep: true, ..no_pfx() }, 1) is None) by (compute);
    assert(dec_flag(seq![0x0fu8, 0xbau8, 0xd8u8, 0x05u8], no_pfx(), 0) is None) by (compute);
    assert(dec_flag(seq![0x0fu8, 0x92u8, 0xc4u8], no_pfx(), 0) is None) by (compute);
    reveal(vstd::arithmetic::power::pow);
    assert(bit_new(BitOp::Btr, 5, 2) == 1 && low_bit(0x50) == 4 && high_bit(0x50) == 6) by (compute_only);
}

} // verus!
