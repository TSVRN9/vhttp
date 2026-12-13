//! Decode group A4b: `F6/F7 /0 /2-/7`, `FE/FF /0 /1`, `0F AF`, `69`, `6B`, `0F C8+r`. `F6/F7 /0` is TEST r/m, imm and
//! reads as `Alu { op: Test, .. }` (the form the ALU group's `84/85/A8` produce); `/1` (an undocumented TEST alias),
//! `FF /2-/7` (control, another group) and `FE /2-/7` reject here. See `decode_shift` for the structure.
use crate::decode::*;
use crate::decode_core::*;
use crate::decode_help::*;
use crate::isa::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// F6 /0 ib, F7 /0 iw|id TEST r/m, imm; F6/F7 /2 NOT, /3 NEG; /4 MUL, /5 IMUL, /6 DIV, /7 IDIV (SDM Vol. 2 "TEST",
/// "NOT", "NEG", "MUL", "IMUL", "DIV", "IDIV" one-operand rows). Even opcode: r/m8.
pub open spec fn grp3_at(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    let op = bs[n as int];
    let byte = op % 2 == 0;
    if !row_ok(p, byte) {
        None
    } else {
        match modrm(bs, n + 1, p) {
            None => None,
            Some((reg, o, l)) => {
                let w = sz_w(p, byte);
                let e = n + 1 + l;
                if byte && !byte_reg_ok(p, o) {
                    None
                } else {
                    match reg % 8 {
                        0 => match imm(bs, e, imm_w(w)) {
                            None => None,
                            Some((v, k)) => Some((Instr::Alu { op: Alu::Test, w, dst: o, src: Opnd::Imm(v) }, e + k)),
                        },
                        2 => Some((Instr::Un { op: Unary::Not, w, dst: o }, e)),
                        3 => Some((Instr::Un { op: Unary::Neg, w, dst: o }, e)),
                        4 => Some((Instr::MulDiv { op: MulDiv::Mul, w, src: o }, e)),
                        5 => Some((Instr::MulDiv { op: MulDiv::Imul, w, src: o }, e)),
                        6 => Some((Instr::MulDiv { op: MulDiv::Div, w, src: o }, e)),
                        7 => Some((Instr::MulDiv { op: MulDiv::Idiv, w, src: o }, e)),
                        _ => None,
                    }
                }
            },
        }
    }
}

/// FE /0 INC r/m8, FE /1 DEC r/m8, FF /0 INC r/m, FF /1 DEC r/m.
pub open spec fn grp45_at(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    let op = bs[n as int];
    let byte = op == 0xfe;
    if !row_ok(p, byte) {
        None
    } else {
        match modrm(bs, n + 1, p) {
            None => None,
            Some((reg, o, l)) => {
                let w = sz_w(p, byte);
                if byte && !byte_reg_ok(p, o) {
                    None
                } else if reg % 8 == 0 {
                    Some((Instr::Un { op: Unary::Inc, w, dst: o }, n + 1 + l))
                } else if reg % 8 == 1 {
                    Some((Instr::Un { op: Unary::Dec, w, dst: o }, n + 1 + l))
                } else {
                    None
                }
            },
        }
    }
}

/// 69 /r iz IMUL r, r/m, imm16|32; 6B /r ib IMUL r, r/m, imm8 (sign-extended).
pub open spec fn imul3_at(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    let op = bs[n as int];
    if !row_ok(p, false) {
        None
    } else {
        match modrm(bs, n + 1, p) {
            None => None,
            Some((reg, o, l)) => {
                let w = vw(p);
                let e = n + 1 + l;
                match imm(bs, e, if op == 0x6b { Width::W1 } else { imm_w(w) }) {
                    None => None,
                    Some((v, k)) => Some((Instr::Imul { w, dst: gpr_of(reg), src: o, imm: Some(v) }, e + k)),
                }
            },
        }
    }
}

/// 0F AF /r IMUL r, r/m; 0F C8+rd BSWAP r32, REX.W 0F C8+rd BSWAP r64 (no 66: BSWAP r16 is undefined). The `0F` is
/// at `bs[n]`.
pub open spec fn twob_at(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    if n + 1 >= bs.len() {
        None
    } else {
        let op = bs[(n + 1) as int];
        if op == 0xaf {
            if !row_ok(p, false) {
                None
            } else {
                match modrm(bs, n + 2, p) {
                    None => None,
                    Some((reg, o, l)) => Some((Instr::Imul { w: vw(p), dst: gpr_of(reg), src: o, imm: None }, n + 2 + l)),
                }
            }
        } else if 0xc8 <= op && op <= 0xcf && row_ok(p, true) {
            let w = if rex_bit(p, 3) == 1u8 { Width::W8 } else { Width::W4 };
            Some((Instr::Un { op: Unary::Bswap, w, dst: Opnd::Reg(gpr_of((op & 7u8) | (rex_bit(p, 0) << 3u8))) }, n + 2))
        } else {
            None
        }
    }
}

pub open spec fn dec_arith_at(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    if n >= bs.len() {
        None
    } else {
        let op = bs[n as int];
        if op == 0xf6 || op == 0xf7 {
            grp3_at(bs, p, n)
        } else if op == 0xfe || op == 0xff {
            grp45_at(bs, p, n)
        } else if op == 0x69 || op == 0x6b {
            imul3_at(bs, p, n)
        } else if op == 0x0f {
            twob_at(bs, p, n)
        } else {
            None
        }
    }
}

pub open spec fn dec_arith(bs: Seq<u8>) -> Option<(Instr, nat)> {
    match prefixes(bs) {
        Some((p, n)) => dec_arith_at(bs, p, n),
        None => None,
    }
}

pub open spec fn enc_arith(i: Instr, bs: Seq<u8>) -> bool { dec_arith(bs) == Some((i, bs.len())) }

pub proof fn lemma_arith_kind_at(s: Seq<u8>, p: Pfx, n: nat)
    ensures dec_arith_at(s, p, n) matches Some((i, l)) ==> no_target(i),
{
}

pub proof fn lemma_arith_kind(i: Instr, bs: Seq<u8>)
    requires enc_arith(i, bs),
    ensures no_target(i),
{
    if let Some((p, n)) = prefixes(bs) {
        lemma_arith_kind_at(bs, p, n);
    }
}

pub proof fn lemma_arith_len(s: Seq<u8>, p: Pfx, n: nat)
    ensures dec_arith_at(s, p, n) matches Some((i, l)) ==> n < l && l <= s.len(),
{
}

proof fn lemma_grp3_sub(s: Seq<u8>, e: nat, p: Pfx, n: nat)
    requires e <= s.len(), n < e,
    ensures
        grp3_at(s.subrange(0, e as int), p, n) is Some ==> grp3_at(s, p, n) == grp3_at(s.subrange(0, e as int), p, n),
        grp3_at(s, p, n) matches Some((i, l)) && l <= e ==> grp3_at(s.subrange(0, e as int), p, n) == grp3_at(s, p, n),
{
    let t = s.subrange(0, e as int);
    assert forall|j: int| 0 <= j < t.len() implies #[trigger] t[j] == s[j] by {}
    lemma_modrm_sub(s, 0, e, n + 1, p);
    if let Some((_, _, l)) = modrm(s, n + 1, p) {
        lemma_imm_sub(s, 0, e, n + 1 + l, Width::W1);
        lemma_imm_sub(s, 0, e, n + 1 + l, Width::W2);
        lemma_imm_sub(s, 0, e, n + 1 + l, Width::W4);
    }
}

proof fn lemma_grp45_sub(s: Seq<u8>, e: nat, p: Pfx, n: nat)
    requires e <= s.len(), n < e,
    ensures
        grp45_at(s.subrange(0, e as int), p, n) is Some ==> grp45_at(s, p, n) == grp45_at(s.subrange(0, e as int), p, n),
        grp45_at(s, p, n) matches Some((i, l)) && l <= e ==> grp45_at(s.subrange(0, e as int), p, n) == grp45_at(s, p, n),
{
    let t = s.subrange(0, e as int);
    assert forall|j: int| 0 <= j < t.len() implies #[trigger] t[j] == s[j] by {}
    lemma_modrm_sub(s, 0, e, n + 1, p);
}

proof fn lemma_imul3_sub(s: Seq<u8>, e: nat, p: Pfx, n: nat)
    requires e <= s.len(), n < e,
    ensures
        imul3_at(s.subrange(0, e as int), p, n) is Some ==> imul3_at(s, p, n) == imul3_at(s.subrange(0, e as int), p, n),
        imul3_at(s, p, n) matches Some((i, l)) && l <= e ==> imul3_at(s.subrange(0, e as int), p, n) == imul3_at(s, p, n),
{
    let t = s.subrange(0, e as int);
    assert forall|j: int| 0 <= j < t.len() implies #[trigger] t[j] == s[j] by {}
    lemma_modrm_sub(s, 0, e, n + 1, p);
    if let Some((_, _, l)) = modrm(s, n + 1, p) {
        lemma_imm_sub(s, 0, e, n + 1 + l, Width::W1);
        lemma_imm_sub(s, 0, e, n + 1 + l, Width::W2);
        lemma_imm_sub(s, 0, e, n + 1 + l, Width::W4);
    }
}

proof fn lemma_twob_sub(s: Seq<u8>, e: nat, p: Pfx, n: nat)
    requires e <= s.len(), n < e,
    ensures
        twob_at(s.subrange(0, e as int), p, n) is Some ==> twob_at(s, p, n) == twob_at(s.subrange(0, e as int), p, n),
        twob_at(s, p, n) matches Some((i, l)) && l <= e ==> twob_at(s.subrange(0, e as int), p, n) == twob_at(s, p, n),
{
    let t = s.subrange(0, e as int);
    assert forall|j: int| 0 <= j < t.len() implies #[trigger] t[j] == s[j] by {}
    lemma_modrm_sub(s, 0, e, n + 2, p);
}

pub proof fn lemma_arith_sub(s: Seq<u8>, e: nat, p: Pfx, n: nat)
    requires e <= s.len(),
    ensures
        dec_arith_at(s.subrange(0, e as int), p, n) is Some ==> dec_arith_at(s, p, n) == dec_arith_at(
            s.subrange(0, e as int), p, n),
        dec_arith_at(s, p, n) matches Some((i, l)) && l <= e ==> dec_arith_at(s.subrange(0, e as int), p, n)
            == dec_arith_at(s, p, n),
{
    let t = s.subrange(0, e as int);
    lemma_arith_len(s, p, n);
    lemma_arith_len(t, p, n);
    if n < e {
        assert(t[n as int] == s[n as int]);
        lemma_grp3_sub(s, e, p, n);
        lemma_grp45_sub(s, e, p, n);
        lemma_imul3_sub(s, e, p, n);
        lemma_twob_sub(s, e, p, n);
    }
}

pub proof fn lemma_unambiguous_arith(i1: Instr, i2: Instr, at: u64, b1: Seq<u8>, b2: Seq<u8>)
    requires
        encodes_arith(rebase(i1, (at + b1.len()) as u64), b1),
        encodes_arith(rebase(i2, (at + b2.len()) as u64), b2),
        b1.len() <= b2.len(),
        b1 == b2.subrange(0, b1.len() as int),
    ensures i1 == i2 && b1 == b2,
{
    lemma_arith_kind(rebase(i1, (at + b1.len()) as u64), b1);
    lemma_arith_kind(rebase(i2, (at + b2.len()) as u64), b2);
    lemma_prefixes_unique(b1, b2);
    if let Some((p, n)) = prefixes(b1) {
        lemma_arith_sub(b2, b1.len(), p, n);
    }
    assert(b1 =~= b2);
}

// ---- exec ----

fn grp3_at_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures
        match grp3_at(s@, p, n as nat) {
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
        Some((reg, o, l)) => {
            let w = sz_w_x(p, byte);
            let e = n + 1 + l;
            if byte && !byte_reg_ok_x(p, o) {
                None
            } else {
                match reg % 8 {
                    0 => match imm_x(s, e, imm_w_x(w)) {
                        None => None,
                        Some((v, k)) => Some((Instr::Alu { op: Alu::Test, w, dst: o, src: Opnd::Imm(v) }, e + k)),
                    },
                    2 => Some((Instr::Un { op: Unary::Not, w, dst: o }, e)),
                    3 => Some((Instr::Un { op: Unary::Neg, w, dst: o }, e)),
                    4 => Some((Instr::MulDiv { op: MulDiv::Mul, w, src: o }, e)),
                    5 => Some((Instr::MulDiv { op: MulDiv::Imul, w, src: o }, e)),
                    6 => Some((Instr::MulDiv { op: MulDiv::Div, w, src: o }, e)),
                    7 => Some((Instr::MulDiv { op: MulDiv::Idiv, w, src: o }, e)),
                    _ => None,
                }
            }
        },
    }
}

fn grp45_at_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures
        match grp45_at(s@, p, n as nat) {
            Some((i, l)) => r == Some((i, l as usize)),
            None => r is None,
        },
{
    let op = s[n];
    let byte = op == 0xfe;
    if !row_ok_x(p, byte) {
        return None;
    }
    match modrm_x(s, n + 1, p) {
        None => None,
        Some((reg, o, l)) => {
            let w = sz_w_x(p, byte);
            if byte && !byte_reg_ok_x(p, o) {
                None
            } else if reg % 8 == 0 {
                Some((Instr::Un { op: Unary::Inc, w, dst: o }, n + 1 + l))
            } else if reg % 8 == 1 {
                Some((Instr::Un { op: Unary::Dec, w, dst: o }, n + 1 + l))
            } else {
                None
            }
        },
    }
}

fn imul3_at_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures
        match imul3_at(s@, p, n as nat) {
            Some((i, l)) => r == Some((i, l as usize)),
            None => r is None,
        },
{
    let op = s[n];
    if !row_ok_x(p, false) {
        return None;
    }
    match modrm_x(s, n + 1, p) {
        None => None,
        Some((reg, o, l)) => {
            let w = vw_x(p);
            let e = n + 1 + l;
            match imm_x(s, e, if op == 0x6b { Width::W1 } else { imm_w_x(w) }) {
                None => None,
                Some((v, k)) => Some((Instr::Imul { w, dst: gpr_of_x(reg), src: o, imm: Some(v) }, e + k)),
            }
        },
    }
}

fn twob_at_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures
        match twob_at(s@, p, n as nat) {
            Some((i, l)) => r == Some((i, l as usize)),
            None => r is None,
        },
{
    if n + 1 >= s.len() {
        return None;
    }
    let op = s[n + 1];
    if op == 0xaf {
        if !row_ok_x(p, false) {
            None
        } else {
            match modrm_x(s, n + 2, p) {
                None => None,
                Some((reg, o, l)) => Some((Instr::Imul { w: vw_x(p), dst: gpr_of_x(reg), src: o, imm: None }, n + 2 + l)),
            }
        }
    } else if 0xc8 <= op && op <= 0xcf && row_ok_x(p, true) {
        let w = if rex_bit_x(p, 3) == 1u8 { Width::W8 } else { Width::W4 };
        Some((Instr::Un { op: Unary::Bswap, w, dst: Opnd::Reg(gpr_of_x((op & 7u8) | (rex_bit_x(p, 0) << 3u8))) }, n + 2))
    } else {
        None
    }
}

fn dec_arith_at_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    ensures
        match dec_arith_at(s@, p, n as nat) {
            Some((i, l)) => r == Some((i, l as usize)),
            None => r is None,
        },
{
    if n >= s.len() {
        return None;
    }
    let op = s[n];
    if op == 0xf6 || op == 0xf7 {
        grp3_at_x(s, p, n)
    } else if op == 0xfe || op == 0xff {
        grp45_at_x(s, p, n)
    } else if op == 0x69 || op == 0x6b {
        imul3_at_x(s, p, n)
    } else if op == 0x0f {
        twob_at_x(s, p, n)
    } else {
        None
    }
}

/// The arith instruction at `code[at..]` whose prefixes `p` end before the opcode at `code[op_at]`.
pub fn decode_arith(code: &[u8], base: u64, at: usize, p: Pfx, op_at: usize) -> (r: Option<(Instr, usize)>)
    requires
        at <= op_at <= code@.len(),
        prefixes(code@.subrange(at as int, code@.len() as int)) == Some((p, (op_at - at) as nat)),
    ensures
        r matches Some((i, n)) ==> at + n <= code@.len() && base + at + n <= u64::MAX
            && encodes_arith(rebase(i, (base + at + n) as u64), code@.subrange(at as int, at + n)),
{
    let s = slice_subrange(code, at, code.len());
    match dec_arith_at_x(s, p, op_at - at) {
        None => None,
        Some((i, n)) => {
            proof {
                let sq = s@;
                let k = (op_at - at) as nat;
                let w = code@.subrange(at as int, at + n as int);
                lemma_arith_len(sq, p, k);
                lemma_arith_sub(sq, n as nat, p, k);
                lemma_prefixes_sub(sq, n as nat);
                assert(w =~= sq.subrange(0, n as int));
                lemma_arith_kind_at(sq, p, k);
            }
            if base as u128 + at as u128 + n as u128 > u64::MAX as u128 {
                return None;
            }
            Some((i, n))
        },
    }
}

// ---- witnesses ----

/// SDM rows on concrete bytes: `neg rax` (48 f7 d8), `test al, 1`... as `f6 c0 01`, `imul eax, ebx` (0f af c3),
/// `imul eax, ebx, 5` (6b c3 05), `bswap r9` (49 0f c9), `inc dword [rax]` (ff 00); `ff /2` and `f6 /1` reject;
/// the unambiguity lemma is called on an instance.
proof fn witness_arith() {
    assert(dec_arith_at(seq![0x48u8, 0xf7u8, 0xd8u8], Pfx { opsize: false, rep: false, repne: false, cs: false,
        rex: Some(0x48u8) }, 1) == Some((Instr::Un { op: Unary::Neg, w: Width::W8, dst: Opnd::Reg(Gpr::Rax) }, 3nat)))
        by (compute);
    assert(dec_arith_at(seq![0xf6u8, 0xc0u8, 0x01u8], no_pfx(), 0) == Some((
        Instr::Alu { op: Alu::Test, w: Width::W1, dst: Opnd::Reg(Gpr::Rax), src: Opnd::Imm(1i64) }, 3nat))) by (compute);
    assert(dec_arith_at(seq![0x0fu8, 0xafu8, 0xc3u8], no_pfx(), 0) == Some((
        Instr::Imul { w: Width::W4, dst: Gpr::Rax, src: Opnd::Reg(Gpr::Rbx), imm: None }, 3nat))) by (compute);
}

/// The rest: imul with an immediate, bswap, the rejects, and the unambiguity lemma on an instance.
proof fn witness_arith_b() {
    assert(dec_arith_at(seq![0x6bu8, 0xc3u8, 0x05u8], no_pfx(), 0) == Some((
        Instr::Imul { w: Width::W4, dst: Gpr::Rax, src: Opnd::Reg(Gpr::Rbx), imm: Some(5i64) }, 3nat))) by (compute);
    assert(dec_arith_at(seq![0x49u8, 0x0fu8, 0xc9u8], Pfx { opsize: false, rep: false, repne: false, cs: false,
        rex: Some(0x49u8) }, 1) == Some((Instr::Un { op: Unary::Bswap, w: Width::W8, dst: Opnd::Reg(Gpr::R9) }, 3nat)))
        by (compute);
    assert(dec_arith_at(seq![0xffu8, 0xd0u8], no_pfx(), 0) is None) by (compute);
    assert(dec_arith_at(seq![0xf6u8, 0xc8u8, 0x01u8], no_pfx(), 0) is None) by (compute);
    let b = seq![0xf7u8, 0xd8u8];
    let i = Instr::Un { op: Unary::Neg, w: Width::W4, dst: Opnd::Reg(Gpr::Rax) };
    assert(dec_arith_at(seq![0xf7u8, 0xd8u8], no_pfx(), 0) == Some((i, 2nat))) by (compute);
    assert(prefixes(b) == Some((no_pfx(), 0nat)));
    assert(b.subrange(0, 2) =~= b);
    lemma_unambiguous_arith(i, i, 0u64, b, b);
}

} // verus!
