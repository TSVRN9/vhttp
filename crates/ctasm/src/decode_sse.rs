//! Decode group A5b: the SSE2 rows of the census (SDM Vol. 2, the 0F 10 to 0F FC rows with their 66/F2/F3 mandatory
//! prefixes). Conventions the semantics read: `dst`/`src` are `Opnd::Xmm` (mod 11 r/m is `xmm(r/m)`), memory, or a GPR
//! (MOVD/MOVQ with a GPR, PMOVMSKB's result, PINSRW's source); `ps` is `Sll(0)` and `imm` 0 where the form has none;
//! a PSLL/PSRL/PSRA by immediate (`PsImm`) has `dst == src == xmm(r/m)` and `imm` the count. REX.W rejects except on
//! MOVD/MOVQ 6E/7E (it selects MOVQ); a row with a prefix set other than its own rejects.
use crate::decode::*;
use crate::decode_core::*;
use crate::decode_help::*;
use crate::decode_ops::*;
use crate::isa::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// The mandatory-prefix class of `p`: 0 none, 1 = 66, 2 = F3, 3 = F2; None for a combination or a CS override.
pub open spec fn mp(p: Pfx) -> Option<u8> {
    if p.cs {
        None
    } else if !p.opsize && !p.rep && !p.repne {
        Some(0u8)
    } else if p.opsize && !p.rep && !p.repne {
        Some(1u8)
    } else if !p.opsize && p.rep && !p.repne {
        Some(2u8)
    } else if !p.opsize && !p.rep && p.repne {
        Some(3u8)
    } else {
        None
    }
}

/// The `0F op` rows: prefix class `m` and second opcode byte to the operation and its operand form (0: xmm, xmm/m;
/// 1: xmm/m, xmm; 2: xmm, xmm/m, imm8; 3: xmm, r/m GPR; 4: r/m GPR, xmm; 5: r32, xmm; 6: xmm, r/m GPR, imm8).
pub open spec fn sse_tab(m: u8, op: u8) -> Option<(Sse, u8)> {
    if m == 0 {
        // NP 0F 10 MOVUPS load, 11 store; 28 MOVAPS load, 29 store; 57 XORPS
        if op == 0x10 { Some((Sse::Movups, 0u8)) } else if op == 0x11 { Some((Sse::Movups, 1u8)) }
        else if op == 0x28 { Some((Sse::Movaps, 0u8)) } else if op == 0x29 { Some((Sse::Movaps, 1u8)) }
        else if op == 0x57 { Some((Sse::Xorps, 0u8)) } else { None }
    } else if m == 1 {
        // 66 0F 10/11 MOVUPD; 57 XORPD; 6E MOVD/MOVQ xmm, r/m; 7E MOVD/MOVQ r/m, xmm; 6F/7F MOVDQA; D6 MOVQ xmm/m64, xmm;
        // D7 PMOVMSKB; C4 PINSRW; 60 PUNPCKLBW; 61 PUNPCKLWD; 62 PUNPCKLDQ; 64 PCMPGTB; 67 PACKUSWB; 68 PUNPCKHBW;
        // 6A PUNPCKHDQ; 6C PUNPCKLQDQ; 70 PSHUFD; 74 PCMPEQB; DB PAND; DF PANDN; EB POR; EF PXOR; FC PADDB; D4 PADDQ
        if op == 0x10 { Some((Sse::Movupd, 0u8)) } else if op == 0x11 { Some((Sse::Movupd, 1u8)) }
        else if op == 0x57 { Some((Sse::Xorpd, 0u8)) }
        else if op == 0x6e { Some((Sse::Movd, 3u8)) } else if op == 0x7e { Some((Sse::Movd, 4u8)) }
        else if op == 0x6f { Some((Sse::Movdqa, 0u8)) } else if op == 0x7f { Some((Sse::Movdqa, 1u8)) }
        else if op == 0xd6 { Some((Sse::Movq, 1u8)) } else if op == 0xd7 { Some((Sse::Pmovmskb, 5u8)) }
        else if op == 0xc4 { Some((Sse::Pinsrw, 6u8)) }
        else if op == 0x60 { Some((Sse::Punpcklbw, 0u8)) } else if op == 0x61 { Some((Sse::Punpcklwd, 0u8)) }
        else if op == 0x62 { Some((Sse::Punpckldq, 0u8)) } else if op == 0x64 { Some((Sse::Pcmpgtb, 0u8)) }
        else if op == 0x67 { Some((Sse::Packuswb, 0u8)) } else if op == 0x68 { Some((Sse::Punpckhbw, 0u8)) }
        else if op == 0x6a { Some((Sse::Punpckhdq, 0u8)) } else if op == 0x6c { Some((Sse::Punpcklqdq, 0u8)) }
        else if op == 0x70 { Some((Sse::Pshufd, 2u8)) } else if op == 0x74 { Some((Sse::Pcmpeqb, 0u8)) } else if op == 0x76 { Some((Sse::Pcmpeqd, 0u8)) }
        else if op == 0xdb { Some((Sse::Pand, 0u8)) } else if op == 0xdf { Some((Sse::Pandn, 0u8)) }
        else if op == 0xeb { Some((Sse::Por, 0u8)) } else if op == 0xef { Some((Sse::Pxor, 0u8)) }
        else if op == 0xfc { Some((Sse::Paddb, 0u8)) } else if op == 0xd4 { Some((Sse::Paddq, 0u8)) } else { None }
    } else if m == 2 {
        // F3 0F 6F/7F MOVDQU; 7E MOVQ xmm, xmm/m64; 70 PSHUFHW
        if op == 0x6f { Some((Sse::Movdqu, 0u8)) } else if op == 0x7f { Some((Sse::Movdqu, 1u8)) }
        else if op == 0x7e { Some((Sse::Movq, 0u8)) } else if op == 0x70 { Some((Sse::Pshufhw, 2u8)) } else { None }
    } else {
        // F2 0F 10/11 MOVSD; 70 PSHUFLW
        if op == 0x10 { Some((Sse::Movsd, 0u8)) } else if op == 0x11 { Some((Sse::Movsd, 1u8)) }
        else if op == 0x70 { Some((Sse::Pshuflw, 2u8)) } else { None }
    }
}

/// 66 0F 71 /2 PSRLW /4 PSRAW /6 PSLLW; 72 /2 PSRLD /4 PSRAD /6 PSLLD; 73 /2 PSRLQ /3 PSRLDQ /6 PSLLQ /7 PSLLDQ.
pub open spec fn ps_of(op: u8, digit: u8) -> Option<PsKind> {
    let w: u8 = if op == 0x71 { 2u8 } else if op == 0x72 { 4u8 } else { 8u8 };
    if digit == 2 { Some(PsKind::Srl(w)) }
    else if digit == 4 && op != 0x73 { Some(PsKind::Sra(w)) }
    else if digit == 6 { Some(PsKind::Sll(w)) }
    else if digit == 3 && op == 0x73 { Some(PsKind::Srldq) }
    else if digit == 7 && op == 0x73 { Some(PsKind::Slldq) }
    else { None }
}

pub open spec fn sse_i(op: Sse, d: Opnd, s: Opnd, imm: u8) -> Instr {
    Instr::Sse { op, ps: PsKind::Sll(0u8), dst: d, src: s, imm }
}

/// The SSE rows with the `0F` at `bs[n]`.
pub open spec fn dec_sse_at(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    if n + 1 >= bs.len() || bs[n as int] != 0x0f {
        None
    } else {
        let op = bs[(n + 1) as int];
        match mp(p) {
            None => None,
            Some(m) => match modrm(bs, n + 2, p) {
                None => None,
                Some((reg, o, l)) => {
                    let e = n + 2 + l;
                    let x = xmm_of(o);
                    let r = Opnd::Xmm(reg);
                    if m == 1 && (op == 0x71 || op == 0x72 || op == 0x73) {
                        match (o, ps_of(op, reg % 8)) {
                            (Opnd::Reg(_), Some(k)) => if e < bs.len() && rex_bit(p, 3) == 0u8 && rex_bit(p, 2) == 0u8 {
                                Some((Instr::Sse { op: Sse::PsImm, ps: k, dst: x, src: x, imm: bs[e as int] }, e + 1))
                            } else {
                                None
                            },
                            _ => None,
                        }
                    } else {
                        match sse_tab(m, op) {
                            None => None,
                            Some((sop, form)) => {
                                let movdq = m == 1 && (op == 0x6e || op == 0x7e);
                                if rex_bit(p, 3) == 1u8 && !movdq {
                                    None
                                } else if form == 0 {
                                    Some((sse_i(sop, r, x, 0u8), e))
                                } else if form == 1 {
                                    Some((sse_i(sop, x, r, 0u8), e))
                                } else if form == 2 {
                                    if e < bs.len() { Some((sse_i(sop, r, x, bs[e as int]), e + 1)) } else { None }
                                } else if form == 3 || form == 4 {
                                    let sq = if rex_bit(p, 3) == 1u8 { Sse::Movq } else { Sse::Movd };
                                    if form == 3 { Some((sse_i(sq, r, o, 0u8), e)) } else { Some((sse_i(sq, o, r, 0u8), e)) }
                                } else if form == 5 {
                                    if o is Reg { Some((sse_i(sop, Opnd::Reg(gpr_of(reg)), x, 0u8), e)) } else { None }
                                } else {
                                    if e < bs.len() { Some((sse_i(sop, r, o, bs[e as int]), e + 1)) } else { None }
                                }
                            },
                        }
                    }
                },
            },
        }
    }
}

pub open spec fn dec_sse(bs: Seq<u8>) -> Option<(Instr, nat)> {
    match prefixes(bs) {
        Some((p, n)) => dec_sse_at(bs, p, n),
        None => None,
    }
}

pub open spec fn enc_sse(i: Instr, bs: Seq<u8>) -> bool { dec_sse(bs) == Some((i, bs.len())) }

pub proof fn lemma_sse_kind_at(s: Seq<u8>, p: Pfx, n: nat)
    ensures dec_sse_at(s, p, n) matches Some((i, l)) ==> no_target(i),
{
}

pub proof fn lemma_sse_kind(i: Instr, bs: Seq<u8>)
    requires enc_sse(i, bs),
    ensures no_target(i),
{
    if let Some((p, n)) = prefixes(bs) {
        lemma_sse_kind_at(bs, p, n);
    }
}

pub proof fn lemma_sse_len(s: Seq<u8>, p: Pfx, n: nat)
    ensures dec_sse_at(s, p, n) matches Some((i, l)) ==> n < l && l <= s.len(),
{
}

pub proof fn lemma_sse_sub(s: Seq<u8>, e: nat, p: Pfx, n: nat)
    requires e <= s.len(),
    ensures
        dec_sse_at(s.subrange(0, e as int), p, n) is Some ==> dec_sse_at(s, p, n) == dec_sse_at(
            s.subrange(0, e as int), p, n),
        dec_sse_at(s, p, n) matches Some((i, l)) && l <= e ==> dec_sse_at(s.subrange(0, e as int), p, n)
            == dec_sse_at(s, p, n),
{
    let t = s.subrange(0, e as int);
    assert forall|j: int| 0 <= j < t.len() implies #[trigger] t[j] == s[j] by {}
    lemma_modrm_sub(s, 0, e, n + 2, p);
}

pub proof fn lemma_unambiguous_sse(i1: Instr, i2: Instr, at: u64, b1: Seq<u8>, b2: Seq<u8>)
    requires
        encodes_sse(rebase(i1, (at + b1.len()) as u64), b1),
        encodes_sse(rebase(i2, (at + b2.len()) as u64), b2),
        b1.len() <= b2.len(),
        b1 == b2.subrange(0, b1.len() as int),
    ensures i1 == i2 && b1 == b2,
{
    lemma_sse_kind(rebase(i1, (at + b1.len()) as u64), b1);
    lemma_sse_kind(rebase(i2, (at + b2.len()) as u64), b2);
    lemma_prefixes_unique(b1, b2);
    if let Some((p, n)) = prefixes(b1) {
        lemma_sse_sub(b2, b1.len(), p, n);
    }
    assert(b1 =~= b2);
}

// ---- exec ----

fn mp_x(p: Pfx) -> (r: Option<u8>)
    ensures r == mp(p),
{
    if p.cs {
        None
    } else if !p.opsize && !p.rep && !p.repne {
        Some(0u8)
    } else if p.opsize && !p.rep && !p.repne {
        Some(1u8)
    } else if !p.opsize && p.rep && !p.repne {
        Some(2u8)
    } else if !p.opsize && !p.rep && p.repne {
        Some(3u8)
    } else {
        None
    }
}

fn sse_tab_x(m: u8, op: u8) -> (r: Option<(Sse, u8)>)
    ensures r == sse_tab(m, op),
{
    if m == 0 {
        if op == 0x10 { Some((Sse::Movups, 0u8)) } else if op == 0x11 { Some((Sse::Movups, 1u8)) }
        else if op == 0x28 { Some((Sse::Movaps, 0u8)) } else if op == 0x29 { Some((Sse::Movaps, 1u8)) }
        else if op == 0x57 { Some((Sse::Xorps, 0u8)) } else { None }
    } else if m == 1 {
        if op == 0x10 { Some((Sse::Movupd, 0u8)) } else if op == 0x11 { Some((Sse::Movupd, 1u8)) }
        else if op == 0x57 { Some((Sse::Xorpd, 0u8)) }
        else if op == 0x6e { Some((Sse::Movd, 3u8)) } else if op == 0x7e { Some((Sse::Movd, 4u8)) }
        else if op == 0x6f { Some((Sse::Movdqa, 0u8)) } else if op == 0x7f { Some((Sse::Movdqa, 1u8)) }
        else if op == 0xd6 { Some((Sse::Movq, 1u8)) } else if op == 0xd7 { Some((Sse::Pmovmskb, 5u8)) }
        else if op == 0xc4 { Some((Sse::Pinsrw, 6u8)) }
        else if op == 0x60 { Some((Sse::Punpcklbw, 0u8)) } else if op == 0x61 { Some((Sse::Punpcklwd, 0u8)) }
        else if op == 0x62 { Some((Sse::Punpckldq, 0u8)) } else if op == 0x64 { Some((Sse::Pcmpgtb, 0u8)) }
        else if op == 0x67 { Some((Sse::Packuswb, 0u8)) } else if op == 0x68 { Some((Sse::Punpckhbw, 0u8)) }
        else if op == 0x6a { Some((Sse::Punpckhdq, 0u8)) } else if op == 0x6c { Some((Sse::Punpcklqdq, 0u8)) }
        else if op == 0x70 { Some((Sse::Pshufd, 2u8)) } else if op == 0x74 { Some((Sse::Pcmpeqb, 0u8)) } else if op == 0x76 { Some((Sse::Pcmpeqd, 0u8)) }
        else if op == 0xdb { Some((Sse::Pand, 0u8)) } else if op == 0xdf { Some((Sse::Pandn, 0u8)) }
        else if op == 0xeb { Some((Sse::Por, 0u8)) } else if op == 0xef { Some((Sse::Pxor, 0u8)) }
        else if op == 0xfc { Some((Sse::Paddb, 0u8)) } else if op == 0xd4 { Some((Sse::Paddq, 0u8)) } else { None }
    } else if m == 2 {
        if op == 0x6f { Some((Sse::Movdqu, 0u8)) } else if op == 0x7f { Some((Sse::Movdqu, 1u8)) }
        else if op == 0x7e { Some((Sse::Movq, 0u8)) } else if op == 0x70 { Some((Sse::Pshufhw, 2u8)) } else { None }
    } else {
        if op == 0x10 { Some((Sse::Movsd, 0u8)) } else if op == 0x11 { Some((Sse::Movsd, 1u8)) }
        else if op == 0x70 { Some((Sse::Pshuflw, 2u8)) } else { None }
    }
}

fn ps_of_x(op: u8, digit: u8) -> (r: Option<PsKind>)
    ensures r == ps_of(op, digit),
{
    let w: u8 = if op == 0x71 { 2u8 } else if op == 0x72 { 4u8 } else { 8u8 };
    if digit == 2 { Some(PsKind::Srl(w)) }
    else if digit == 4 && op != 0x73 { Some(PsKind::Sra(w)) }
    else if digit == 6 { Some(PsKind::Sll(w)) }
    else if digit == 3 && op == 0x73 { Some(PsKind::Srldq) }
    else if digit == 7 && op == 0x73 { Some(PsKind::Slldq) }
    else { None }
}

fn sse_i_x(op: Sse, d: Opnd, s: Opnd, imm: u8) -> (r: Instr)
    ensures r == sse_i(op, d, s, imm),
{
    Instr::Sse { op, ps: PsKind::Sll(0u8), dst: d, src: s, imm }
}

fn dec_sse_at_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    ensures
        match dec_sse_at(s@, p, n as nat) {
            Some((i, l)) => r == Some((i, l as usize)),
            None => r is None,
        },
{
    if n >= s.len() || n + 1 >= s.len() || s[n] != 0x0f {
        return None;
    }
    let op = s[n + 1];
    let m = match mp_x(p) { None => return None, Some(m) => m };
    let (reg, o, l) = match modrm_x(s, n + 2, p) { None => return None, Some(t) => t };
    let e = n + 2 + l;
    let x = xmm_of_x(o);
    let r = Opnd::Xmm(reg);
    if m == 1 && (op == 0x71 || op == 0x72 || op == 0x73) {
        match (o, ps_of_x(op, reg % 8)) {
            (Opnd::Reg(_), Some(k)) => if e < s.len() && rex_bit_x(p, 3) == 0u8 && rex_bit_x(p, 2) == 0u8 {
                Some((Instr::Sse { op: Sse::PsImm, ps: k, dst: x, src: x, imm: s[e] }, e + 1))
            } else {
                None
            },
            _ => None,
        }
    } else {
        match sse_tab_x(m, op) {
            None => None,
            Some((sop, form)) => {
                let movdq = m == 1 && (op == 0x6e || op == 0x7e);
                if rex_bit_x(p, 3) == 1u8 && !movdq {
                    None
                } else if form == 0 {
                    Some((sse_i_x(sop, r, x, 0u8), e))
                } else if form == 1 {
                    Some((sse_i_x(sop, x, r, 0u8), e))
                } else if form == 2 {
                    if e < s.len() { Some((sse_i_x(sop, r, x, s[e]), e + 1)) } else { None }
                } else if form == 3 || form == 4 {
                    let sq = if rex_bit_x(p, 3) == 1u8 { Sse::Movq } else { Sse::Movd };
                    if form == 3 { Some((sse_i_x(sq, r, o, 0u8), e)) } else { Some((sse_i_x(sq, o, r, 0u8), e)) }
                } else if form == 5 {
                    if matches!(o, Opnd::Reg(_)) { Some((sse_i_x(sop, Opnd::Reg(gpr_of_x(reg)), x, 0u8), e)) } else { None }
                } else {
                    if e < s.len() { Some((sse_i_x(sop, r, o, s[e]), e + 1)) } else { None }
                }
            },
        }
    }
}

/// The sse instruction at `code[at..]` whose prefixes `p` end before the opcode at `code[op_at]`.
pub fn decode_sse(code: &[u8], base: u64, at: usize, p: Pfx, op_at: usize) -> (r: Option<(Instr, usize)>)
    requires
        at <= op_at <= code@.len(),
        prefixes(code@.subrange(at as int, code@.len() as int)) == Some((p, (op_at - at) as nat)),
    ensures
        r matches Some((i, n)) ==> at + n <= code@.len() && base + at + n <= u64::MAX
            && encodes_sse(rebase(i, (base + at + n) as u64), code@.subrange(at as int, at + n)),
{
    let s = slice_subrange(code, at, code.len());
    match dec_sse_at_x(s, p, op_at - at) {
        None => None,
        Some((i, n)) => {
            proof {
                let sq = s@;
                let k = (op_at - at) as nat;
                let w = code@.subrange(at as int, at + n as int);
                lemma_sse_len(sq, p, k);
                lemma_sse_sub(sq, n as nat, p, k);
                lemma_prefixes_sub(sq, n as nat);
                assert(w =~= sq.subrange(0, n as int));
                lemma_sse_kind_at(sq, p, k);
                assert(dec_sse_at(sq, p, k) == Some((i, n as nat)));
                assert(dec_sse_at(sq.subrange(0, n as int), p, k) == Some((i, n as nat)));
                assert(prefixes(w) == Some((p, k)));
                assert(dec_sse(w) == Some((i, n as nat)));
                assert(rebase(i, (base + at + n) as u64) == i);
            }
            if base as u128 + at as u128 + n as u128 > u64::MAX as u128 {
                return None;
            }
            Some((i, n))
        },
    }
}

// ---- witnesses ----

/// SDM rows on concrete bytes: `pxor xmm0, xmm0` (66 0f ef c0), `movdqa [rsp+0x50], xmm0` (66 0f 7f 44 24 50, the
/// fixture), `movq xmm0, rax` (66 48 0f 6e c0), `pmovmskb eax, xmm1` (66 0f d7 c1), `psrldq xmm0, 8` (66 0f 73 d8 08),
/// `pshufd`.
proof fn witness_dec_sse() {
    assert(dec_sse_at(seq![0x66u8, 0x0fu8, 0xefu8, 0xc0u8], Pfx { opsize: true, rep: false, repne: false, cs: false, rex: None }, 1) == Some((sse_i(Sse::Pxor, Opnd::Xmm(0u8), Opnd::Xmm(0u8), 0u8), 4nat))) by (compute);
    assert(dec_sse_at(seq![0x66u8, 0x0fu8, 0x7fu8, 0x44u8, 0x24u8, 0x50u8], Pfx { opsize: true, rep: false, repne: false, cs: false, rex: None }, 1) == Some((sse_i(Sse::Movdqa, Opnd::Mem(Mem { base: Some(Gpr::Rsp), index: None, scale: 1, disp: 0x50, rip: false }), Opnd::Xmm(0u8), 0u8), 6nat))) by (compute);
    assert(dec_sse_at(seq![0x66u8, 0x48u8, 0x0fu8, 0x6eu8, 0xc0u8], Pfx { opsize: true, rep: false, repne: false, cs: false, rex: Some(0x48u8) }, 2) == Some((sse_i(Sse::Movq, Opnd::Xmm(0u8), Opnd::Reg(Gpr::Rax), 0u8), 5nat))) by (compute);
    assert(dec_sse_at(seq![0x66u8, 0x0fu8, 0xd7u8, 0xc1u8], Pfx { opsize: true, rep: false, repne: false, cs: false, rex: None }, 1) == Some((sse_i(Sse::Pmovmskb, Opnd::Reg(Gpr::Rax), Opnd::Xmm(1u8), 0u8), 4nat))) by (compute);
    assert(dec_sse_at(seq![0x66u8, 0x0fu8, 0x73u8, 0xd8u8, 0x08u8], Pfx { opsize: true, rep: false, repne: false, cs: false, rex: None }, 1) == Some((Instr::Sse { op: Sse::PsImm, ps: PsKind::Srldq, dst: Opnd::Xmm(0u8), src: Opnd::Xmm(0u8), imm: 8u8 }, 5nat))) by (compute);
    assert(dec_sse_at(seq![0x66u8, 0x0fu8, 0x70u8, 0xc1u8, 0x1bu8], Pfx { opsize: true, rep: false, repne: false, cs: false, rex: None }, 1) == Some((sse_i(Sse::Pshufd, Opnd::Xmm(0u8), Opnd::Xmm(1u8), 0x1bu8), 5nat))) by (compute);
}

/// The rejects: MMX `0f 6f`, `movss` (f3 0f 10), `pmovmskb` from memory and `71 /0`.
proof fn witness_dec_sse_rej() {
    assert(dec_sse_at(seq![0x0fu8, 0x6fu8, 0xc0u8], Pfx { opsize: false, rep: false, repne: false, cs: false, rex: None }, 0) is None) by (compute);
    assert(dec_sse_at(seq![0xf3u8, 0x0fu8, 0x10u8, 0xc0u8], Pfx { opsize: false, rep: true, repne: false, cs: false, rex: None }, 1) is None) by (compute);
    assert(dec_sse_at(seq![0x66u8, 0x0fu8, 0xd7u8, 0x00u8], Pfx { opsize: true, rep: false, repne: false, cs: false, rex: None }, 1) is None) by (compute);
    assert(dec_sse_at(seq![0x66u8, 0x0fu8, 0x71u8, 0xc0u8, 0x01u8], Pfx { opsize: true, rep: false, repne: false, cs: false, rex: None }, 1) is None) by (compute);
}

/// The unambiguity lemma on an instance.
proof fn witness_dec_sse_unamb() {
    let b = seq![0x66u8, 0x0fu8, 0xefu8, 0xc0u8];
    let i = sse_i(Sse::Pxor, Opnd::Xmm(0u8), Opnd::Xmm(0u8), 0u8);
    assert(prefixes(b) == Some((Pfx { opsize: true, rep: false, repne: false, cs: false, rex: None }, 1nat))) by {
        reveal_with_fuel(prefixes_from, 3);
    }
    assert(dec_sse_at(seq![0x66u8, 0x0fu8, 0xefu8, 0xc0u8], Pfx { opsize: true, rep: false, repne: false, cs: false,
        rex: None }, 1) == Some((i, 4nat))) by (compute);
    assert(dec_sse(b) == Some((i, 4nat)));
    assert(b.subrange(0, 4) =~= b);
    lemma_unambiguous_sse(i, i, 0u64, b, b);
}

} // verus!
