//! Decode group A4c: flag readers and bit tests, `0F 40-4F` (CMOVcc), `0F 90-9F` (SETcc), `0F A3/AB/B3/BB` (BT/BTS/
//! BTR/BTC r/m, r) and `0F BA /4-/7 ib`. See `decode_shift` for the structure.
use crate::decode::*;
use crate::decode_core::*;
use crate::decode_help::*;
use crate::decode_ops::*;
use crate::isa::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

pub open spec fn bit_of(n: u8) -> BitOp {
    if n % 4 == 0 { BitOp::Bt } else if n % 4 == 1 { BitOp::Bts } else if n % 4 == 2 { BitOp::Btr } else { BitOp::Btc }
}

/// The two-byte rows, the `0F` at `bs[n]`:
/// - 0F 40+cc /r CMOVcc r, r/m (SDM Vol. 2 CMOVcc).
/// - 0F 90+cc SETcc r/m8 (the reg field is unused).
/// - 0F A3 BT r/m, r; AB BTS; B3 BTR; BB BTC.
/// - 0F BA /4 BT r/m, imm8; /5 BTS; /6 BTR; /7 BTC (the bit offset is the unsigned imm8).
pub open spec fn dec_flag_at(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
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
        } else {
            None
        }
    }
}

pub open spec fn dec_flag(bs: Seq<u8>) -> Option<(Instr, nat)> {
    match prefixes(bs) {
        Some((p, n)) => dec_flag_at(bs, p, n),
        None => None,
    }
}

pub open spec fn enc_flag(i: Instr, bs: Seq<u8>) -> bool { dec_flag(bs) == Some((i, bs.len())) }

pub proof fn lemma_flag_kind_at(s: Seq<u8>, p: Pfx, n: nat)
    ensures dec_flag_at(s, p, n) matches Some((i, l)) ==> no_target(i),
{
}

pub proof fn lemma_flag_kind(i: Instr, bs: Seq<u8>)
    requires enc_flag(i, bs),
    ensures no_target(i),
{
    if let Some((p, n)) = prefixes(bs) {
        lemma_flag_kind_at(bs, p, n);
    }
}

pub proof fn lemma_flag_len(s: Seq<u8>, p: Pfx, n: nat)
    ensures dec_flag_at(s, p, n) matches Some((i, l)) ==> n < l && l <= s.len(),
{
}

pub proof fn lemma_flag_sub(s: Seq<u8>, e: nat, p: Pfx, n: nat)
    requires e <= s.len(),
    ensures
        dec_flag_at(s.subrange(0, e as int), p, n) is Some ==> dec_flag_at(s, p, n) == dec_flag_at(
            s.subrange(0, e as int), p, n),
        dec_flag_at(s, p, n) matches Some((i, l)) && l <= e ==> dec_flag_at(s.subrange(0, e as int), p, n)
            == dec_flag_at(s, p, n),
{
    let t = s.subrange(0, e as int);
    assert forall|j: int| 0 <= j < t.len() implies #[trigger] t[j] == s[j] by {}
    lemma_modrm_sub(s, 0, e, n + 2, p);
}

pub proof fn lemma_unambiguous_flag(i1: Instr, i2: Instr, at: u64, b1: Seq<u8>, b2: Seq<u8>)
    requires
        encodes_flag(rebase(i1, (at + b1.len()) as u64), b1),
        encodes_flag(rebase(i2, (at + b2.len()) as u64), b2),
        b1.len() <= b2.len(),
        b1 == b2.subrange(0, b1.len() as int),
    ensures i1 == i2 && b1 == b2,
{
    lemma_flag_kind(rebase(i1, (at + b1.len()) as u64), b1);
    lemma_flag_kind(rebase(i2, (at + b2.len()) as u64), b2);
    lemma_prefixes_unique(b1, b2);
    if let Some((p, n)) = prefixes(b1) {
        lemma_flag_sub(b2, b1.len(), p, n);
    }
    assert(b1 =~= b2);
}

// ---- exec ----

fn bit_of_x(n: u8) -> (r: BitOp)
    ensures r == bit_of(n),
{
    if n % 4 == 0 { BitOp::Bt } else if n % 4 == 1 { BitOp::Bts } else if n % 4 == 2 { BitOp::Btr } else { BitOp::Btc }
}

fn dec_flag_at_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    ensures
        match dec_flag_at(s@, p, n as nat) {
            Some((i, l)) => r == Some((i, l as usize)),
            None => r is None,
        },
{
    if n >= s.len() || n + 1 >= s.len() || s[n] != 0x0f {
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
    } else {
        None
    }
}

/// `decode_flag`'s encoding fact (split from it for its rlimit): the row `dec_flag_at` read at `code[at..]` is one
/// flag instruction of length `n`, with no target for `rebase` to move.
proof fn lemma_dec_flag_enc(code: Seq<u8>, at: nat, p: Pfx, k: nat, i: Instr, n: nat, nb: u64)
    requires
        at <= code.len(),
        prefixes(code.subrange(at as int, code.len() as int)) == Some((p, k)),
        dec_flag_at(code.subrange(at as int, code.len() as int), p, k) == Some((i, n)),
    ensures at + n <= code.len(), encodes_flag(rebase(i, nb), code.subrange(at as int, (at + n) as int)),
{
    let sq = code.subrange(at as int, code.len() as int);
    let w = code.subrange(at as int, (at + n) as int);
    lemma_flag_len(sq, p, k);
    lemma_flag_sub(sq, n, p, k);
    lemma_prefixes_sub(sq, n);
    assert(w =~= sq.subrange(0, n as int));
    lemma_flag_kind_at(sq, p, k);
}

/// The flag instruction at `code[at..]` whose prefixes `p` end before the opcode at `code[op_at]`.
pub fn decode_flag(code: &[u8], base: u64, at: usize, p: Pfx, op_at: usize) -> (r: Option<(Instr, usize)>)
    requires
        at <= op_at <= code@.len(),
        prefixes(code@.subrange(at as int, code@.len() as int)) == Some((p, (op_at - at) as nat)),
    ensures
        r matches Some((i, n)) ==> at + n <= code@.len() && base + at + n <= u64::MAX
            && encodes_flag(rebase(i, (base + at + n) as u64), code@.subrange(at as int, at + n)),
{
    let s = slice_subrange(code, at, code.len());
    match dec_flag_at_x(s, p, op_at - at) {
        None => None,
        Some((i, n)) => {
            proof { lemma_flag_len(s@, p, (op_at - at) as nat); }
            if base as u128 + at as u128 + n as u128 > u64::MAX as u128 {
                return None;
            }
            proof { lemma_dec_flag_enc(code@, at as nat, p, (op_at - at) as nat, i, n as nat, (base + at + n) as u64); }
            Some((i, n))
        },
    }
}

// ---- witnesses ----

/// SDM rows on concrete bytes: `bt r12, rax` (49 0f a3 c4, the census row of the CT must-fail fixture), `setb al`
/// (0f 92 c0), `cmovae eax, ebx` (0f 43 c3), `bt eax, 5` (0f ba e0 05), `bts` via `/5`; `0f ba /3` and `setb ah` (no
/// REX) reject; the unambiguity lemma is called on an instance.
proof fn witness_dec_flag_a() {
    assert(dec_flag_at(seq![0x49u8, 0x0fu8, 0xa3u8, 0xc4u8], Pfx { opsize: false, rep: false, repne: false, cs: false,
        rex: Some(0x49u8) }, 1) == Some((Instr::Bit { op: BitOp::Bt, w: Width::W8, dst: Opnd::Reg(Gpr::R12),
        bit: Opnd::Reg(Gpr::Rax) }, 4nat))) by (compute);
    assert(dec_flag_at(seq![0x0fu8, 0x92u8, 0xc0u8], no_pfx(), 0) == Some((
        Instr::Setcc { c: Cond::B, dst: Opnd::Reg(Gpr::Rax) }, 3nat))) by (compute);
    assert(dec_flag_at(seq![0x0fu8, 0x43u8, 0xc3u8], no_pfx(), 0) == Some((
        Instr::Cmov { c: Cond::Ae, w: Width::W4, dst: Gpr::Rax, src: Opnd::Reg(Gpr::Rbx) }, 3nat))) by (compute);
}

proof fn witness_dec_flag_b() {
    assert(dec_flag_at(seq![0x0fu8, 0xbau8, 0xe0u8, 0x05u8], no_pfx(), 0) == Some((
        Instr::Bit { op: BitOp::Bt, w: Width::W4, dst: Opnd::Reg(Gpr::Rax), bit: Opnd::Imm(5i64) }, 4nat))) by (compute);
    assert(dec_flag_at(seq![0x0fu8, 0xbau8, 0xe8u8, 0x05u8], no_pfx(), 0) == Some((
        Instr::Bit { op: BitOp::Bts, w: Width::W4, dst: Opnd::Reg(Gpr::Rax), bit: Opnd::Imm(5i64) }, 4nat))) by (compute);
}

proof fn witness_dec_flag_c() {
    assert(dec_flag_at(seq![0x0fu8, 0xbau8, 0xd8u8, 0x05u8], no_pfx(), 0) is None) by (compute);
    assert(dec_flag_at(seq![0x0fu8, 0x92u8, 0xc4u8], no_pfx(), 0) is None) by (compute);
}

proof fn witness_dec_flag() {
    witness_dec_flag_a();
    witness_dec_flag_b();
    witness_dec_flag_c();
    let b = seq![0x0fu8, 0x92u8, 0xc0u8];
    let i = Instr::Setcc { c: Cond::B, dst: Opnd::Reg(Gpr::Rax) };
    assert(dec_flag_at(seq![0x0fu8, 0x92u8, 0xc0u8], no_pfx(), 0) == Some((i, 3nat))) by (compute);
    assert(prefixes(b) == Some((no_pfx(), 0nat)));
    assert(b.subrange(0, 3) =~= b);
    lemma_unambiguous_flag(i, i, 0u64, b, b);
}

} // verus!
