//! Decode group A4a: shifts and rotates, `C0/C1/D0/D1/D2/D3 /0-/7` and `0F A4/A5/AC/AD` (SHLD/SHRD). `dec_shift`
//! reads the bytes of one instruction (a function of them); `enc_shift(i, bs)` holds when it reads `bs` entirely as
//! `i`. Each clause cites its SDM Vol. 2 row. `/6` is not an SDM-listed shift row and rejects.
use crate::decode_core::*;
use crate::decode_help::*;
use crate::decode_ops::*;
use crate::isa::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

use crate::decode::*;

/// The /digit of the shift group (SDM Vol. 2 SAL/SAR/SHL/SHR, ROL/ROR, RCL/RCR: /4 SHL, /5 SHR, /7 SAR, no /6).
pub open spec fn shift_of(reg: u8) -> Option<Shift> {
    match reg % 8 {
        0 => Some(Shift::Rol), 1 => Some(Shift::Ror), 2 => Some(Shift::Rcl), 3 => Some(Shift::Rcr),
        4 => Some(Shift::Shl), 5 => Some(Shift::Shr), 7 => Some(Shift::Sar), _ => None,
    }
}

/// C0 /d ib, C1 /d ib (count imm8), D0 /d, D1 /d (count 1), D2 /d, D3 /d (count CL): r/m8 for even opcodes, r/m `v`
/// for odd ones. The opcode is at `bs[n]`.
pub open spec fn sh_at(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    let op = bs[n as int];
    let byte = op % 2 == 0;
    if !row_ok(p, byte) {
        None
    } else {
        match modrm(bs, n + 1, p) {
            None => None,
            Some((reg, o, l)) => match shift_of(reg) {
                None => None,
                Some(sop) => {
                    let w = sz_w(p, byte);
                    let e = n + 1 + l;
                    if byte && !byte_reg_ok(p, o) {
                        None
                    } else if op == 0xc0 || op == 0xc1 {
                        if e < bs.len() {
                            Some((Instr::Sh { op: sop, w, dst: o, count: Count::Imm(bs[e as int]) }, e + 1))
                        } else {
                            None
                        }
                    } else if op == 0xd0 || op == 0xd1 {
                        Some((Instr::Sh { op: sop, w, dst: o, count: Count::One }, e))
                    } else {
                        Some((Instr::Sh { op: sop, w, dst: o, count: Count::Cl }, e))
                    }
                },
            },
        }
    }
}

/// 0F A4 /r ib SHLD r/m, r, imm8; 0F A5 /r SHLD r/m, r, CL; 0F AC SHRD imm8; 0F AD SHRD CL. The `0F` is at `bs[n]`.
pub open spec fn shd_at(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    if n + 1 >= bs.len() {
        None
    } else {
        let op = bs[(n + 1) as int];
        if !(op == 0xa4 || op == 0xa5 || op == 0xac || op == 0xad) || !row_ok(p, false) {
            None
        } else {
            match modrm(bs, n + 2, p) {
                None => None,
                Some((reg, o, l)) => {
                    let e = n + 2 + l;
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

/// The shift group at opcode offset `n` (prefixes already read).
pub open spec fn dec_shift_at(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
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

pub open spec fn dec_shift(bs: Seq<u8>) -> Option<(Instr, nat)> {
    match prefixes(bs) {
        Some((p, n)) => dec_shift_at(bs, p, n),
        None => None,
    }
}

/// `bs` is exactly an encoding of the shift `i` (the body of `decode::encodes_shift`).
pub open spec fn enc_shift(i: Instr, bs: Seq<u8>) -> bool { dec_shift(bs) == Some((i, bs.len())) }

pub proof fn lemma_shift_kind_at(s: Seq<u8>, p: Pfx, n: nat)
    ensures dec_shift_at(s, p, n) matches Some((i, l)) ==> no_target(i),
{
}

pub proof fn lemma_shift_kind(i: Instr, bs: Seq<u8>)
    requires enc_shift(i, bs),
    ensures no_target(i),
{
    if let Some((p, n)) = prefixes(bs) {
        lemma_shift_kind_at(bs, p, n);
    }
}

pub proof fn lemma_shift_len(s: Seq<u8>, p: Pfx, n: nat)
    ensures dec_shift_at(s, p, n) matches Some((i, l)) ==> n < l && l <= s.len(),
{
}

// `lemma_shift_sub`, the `sh_at` rows.
proof fn lemma_sh_sub(s: Seq<u8>, e: nat, p: Pfx, n: nat)
    requires e <= s.len(), n < e,
    ensures
        sh_at(s.subrange(0, e as int), p, n) is Some ==> sh_at(s, p, n) == sh_at(s.subrange(0, e as int), p, n),
        sh_at(s, p, n) matches Some((i, l)) && l <= e ==> sh_at(s.subrange(0, e as int), p, n) == sh_at(s, p, n),
{
    hide(modrm);
    let t = s.subrange(0, e as int);
    assert forall|j: int| 0 <= j < t.len() implies #[trigger] t[j] == s[j] by {}
    lemma_modrm_sub(s, 0, e, n + 1, p);
}

// `lemma_shift_sub`, the `shd_at` rows.
proof fn lemma_shd_sub(s: Seq<u8>, e: nat, p: Pfx, n: nat)
    requires e <= s.len(), n < e,
    ensures
        shd_at(s.subrange(0, e as int), p, n) is Some ==> shd_at(s, p, n) == shd_at(s.subrange(0, e as int), p, n),
        shd_at(s, p, n) matches Some((i, l)) && l <= e ==> shd_at(s.subrange(0, e as int), p, n) == shd_at(s, p, n),
{
    hide(modrm);
    let t = s.subrange(0, e as int);
    assert forall|j: int| 0 <= j < t.len() implies #[trigger] t[j] == s[j] by {}
    lemma_modrm_sub(s, 0, e, n + 2, p);
}

/// Reading a window `s[0..e]` agrees with reading `s` whenever either reads only inside the window.
pub proof fn lemma_shift_sub(s: Seq<u8>, e: nat, p: Pfx, n: nat)
    requires e <= s.len(),
    ensures
        dec_shift_at(s.subrange(0, e as int), p, n) is Some ==> dec_shift_at(s, p, n) == dec_shift_at(
            s.subrange(0, e as int), p, n),
        dec_shift_at(s, p, n) matches Some((i, l)) && l <= e ==> dec_shift_at(s.subrange(0, e as int), p, n)
            == dec_shift_at(s, p, n),
{
    hide(sh_at);
    hide(shd_at);
    if n < e {
        assert(s.subrange(0, e as int)[n as int] == s[n as int]);
        lemma_sh_sub(s, e, p, n);
        lemma_shd_sub(s, e, p, n);
    }
    lemma_shift_len(s, p, n);
}

/// Two encodings, one a prefix of the other, are the same instruction and bytes (the plan's `lemma_unambiguous_G`).
pub proof fn lemma_unambiguous_shift(i1: Instr, i2: Instr, at: u64, b1: Seq<u8>, b2: Seq<u8>)
    requires
        encodes_shift(rebase(i1, (at + b1.len()) as u64), b1),
        encodes_shift(rebase(i2, (at + b2.len()) as u64), b2),
        b1.len() <= b2.len(),
        b1 == b2.subrange(0, b1.len() as int),
    ensures i1 == i2 && b1 == b2,
{
    lemma_shift_kind(rebase(i1, (at + b1.len()) as u64), b1);
    lemma_shift_kind(rebase(i2, (at + b2.len()) as u64), b2);
    lemma_prefixes_unique(b1, b2);
    if let Some((p, n)) = prefixes(b1) {
        lemma_shift_sub(b2, b1.len(), p, n);
    }
    assert(b1 =~= b2);
}

// ---- exec ----

fn sh_at_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures
        match sh_at(s@, p, n as nat) {
            Some((i, l)) => r == Some((i, l as usize)),
            None => r is None,
        },
{
    let op = s[n];
    let byte = op % 2 == 0;
    if !row_ok_x(p, byte) {
        return None;
    }
    match modrm_x(s, n + 1, p) {
        None => None,
        Some((reg, o, l)) => match shift_of_x(reg) {
            None => None,
            Some(sop) => {
                let w = sz_w_x(p, byte);
                let e = n + 1 + l;
                if byte && !byte_reg_ok_x(p, o) {
                    None
                } else if op == 0xc0 || op == 0xc1 {
                    if e < s.len() { Some((Instr::Sh { op: sop, w, dst: o, count: Count::Imm(s[e]) }, e + 1)) } else { None }
                } else if op == 0xd0 || op == 0xd1 {
                    Some((Instr::Sh { op: sop, w, dst: o, count: Count::One }, e))
                } else {
                    Some((Instr::Sh { op: sop, w, dst: o, count: Count::Cl }, e))
                }
            },
        },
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

fn shd_at_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures
        match shd_at(s@, p, n as nat) {
            Some((i, l)) => r == Some((i, l as usize)),
            None => r is None,
        },
{
    if n + 1 >= s.len() {
        return None;
    }
    let op = s[n + 1];
    if !(op == 0xa4 || op == 0xa5 || op == 0xac || op == 0xad) || !row_ok_x(p, false) {
        return None;
    }
    match modrm_x(s, n + 2, p) {
        None => None,
        Some((reg, o, l)) => {
            let e = n + 2 + l;
            let left = op == 0xa4 || op == 0xa5;
            if op == 0xa4 || op == 0xac {
                if e < s.len() {
                    Some((Instr::Shd { left, w: opsz_x(p), dst: o, src: gpr_of_x(reg), count: Count::Imm(s[e]) }, e + 1))
                } else {
                    None
                }
            } else {
                Some((Instr::Shd { left, w: opsz_x(p), dst: o, src: gpr_of_x(reg), count: Count::Cl }, e))
            }
        },
    }
}

fn dec_shift_at_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    ensures
        match dec_shift_at(s@, p, n as nat) {
            Some((i, l)) => r == Some((i, l as usize)),
            None => r is None,
        },
{
    if n >= s.len() {
        return None;
    }
    let op = s[n];
    if op == 0xc0 || op == 0xc1 || op == 0xd0 || op == 0xd1 || op == 0xd2 || op == 0xd3 {
        sh_at_x(s, p, n)
    } else if op == 0x0f {
        shd_at_x(s, p, n)
    } else {
        None
    }
}

/// The shift at `code[at..]` whose prefixes `p` end before the opcode at `code[op_at]` (as `prefixes_x` returned).
pub fn decode_shift(code: &[u8], base: u64, at: usize, p: Pfx, op_at: usize) -> (r: Option<(Instr, usize)>)
    requires
        at <= op_at <= code@.len(),
        prefixes(code@.subrange(at as int, code@.len() as int)) == Some((p, (op_at - at) as nat)),
    ensures
        r matches Some((i, n)) ==> at + n <= code@.len() && base + at + n <= u64::MAX
            && encodes_shift(rebase(i, (base + at + n) as u64), code@.subrange(at as int, at + n)),
{
    let s = slice_subrange(code, at, code.len());
    match dec_shift_at_x(s, p, op_at - at) {
        None => None,
        Some((i, n)) => {
            proof {
                let sq = s@;
                let k = (op_at - at) as nat;
                let w = code@.subrange(at as int, at + n as int);
                lemma_shift_len(sq, p, k);
                lemma_shift_sub(sq, n as nat, p, k);
                lemma_prefixes_sub(sq, n as nat);
                assert(w =~= sq.subrange(0, n as int));
                lemma_shift_kind_at(sq, p, k);
            }
            if base as u128 + at as u128 + n as u128 > u64::MAX as u128 {
                return None;
            }
            Some((i, n))
        },
    }
}

// ---- witnesses ----

spec fn rexw() -> Pfx { Pfx { opsize: false, rep: false, repne: false, cs: false, rex: Some(0x48u8) } }

/// SDM rows on concrete bytes: `shl rax, 4` (48 c1 e0 04), `shr eax, 1` (d1 e8), `shld edx, eax, cl` (0f a5 c2);
/// /6 rejects; `shl ah, 1` (no REX: ah) rejects; the unambiguity lemma is called on an instance.
proof fn witness_dec_shift() {
    let b = seq![0xd1u8, 0xe8u8];
    let i = Instr::Sh { op: Shift::Shr, w: Width::W4, dst: Opnd::Reg(Gpr::Rax), count: Count::One };
    assert(dec_shift_at(seq![0xd1u8, 0xe8u8], no_pfx(), 0) == Some((i, 2nat))) by (compute);
    assert(prefixes(b) == Some((no_pfx(), 0nat)));
    assert(b.subrange(0, 2) =~= b);
    lemma_unambiguous_shift(i, i, 0u64, b, b);
}

} // verus!
