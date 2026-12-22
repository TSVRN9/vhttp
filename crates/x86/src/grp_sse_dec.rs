//! Instruction group `sse`, the bytes: the 0F 10 to 0F FE rows of `isa::Sse` with their 66/F2/F3 mandatory prefixes
//! (SDM Vol. 2, the opcode table of each mnemonic's page; §2.1.2 for the prefix as opcode). `dst`/`src` are `Opnd::Xmm`
//! (a mod-11 r/m is `xmm(r/m)`), memory, or a GPR (MOVD/MOVQ, the mask and word results, PINSRW's source); `ps` is
//! `Sll(0)` and `imm` 0 where the form has none; a shift by immediate (`PsImm`) has `dst == src == xmm(r/m)` and `imm`
//! the count. REX.W rejects except on MOVD/MOVQ 6E/7E (it selects MOVQ); LOCK, FS, CS and any other combination of the
//! mandatory prefixes reject. Rows from phase ctasm's decode_sse; those of the last line of `isa::Sse` are new.
use crate::isa::*;
use crate::prim::*;
use crate::prim_ops::*;
use vstd::prelude::*;

verus! {

/// The mandatory-prefix class of `p`: 0 none, 1 = 66, 2 = F3, 3 = F2; `None` for a combination of them.
pub open spec fn mp(p: Pfx) -> Option<u8> {
    if p.cs || p.fs || p.lock {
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

/// The `0F op` rows: prefix class `m` and second opcode byte to the operation and its operand form. Forms: 0: xmm,
/// xmm/m; 1: xmm/m, xmm; 2: xmm, xmm/m, imm8; 3: xmm, r/m GPR; 4: r/m GPR, xmm; 5: r32, xmm (mod 11); 6: xmm, r/m
/// GPR, imm8; 7: r32, xmm, imm8 (mod 11); 8: xmm, m64 (mod not 11); 9: m64, xmm (mod not 11); 10: xmm, xmm (mod 11).
pub open spec fn sse_tab(m: u8, op: u8) -> Option<(Sse, u8)> {
    if m == 0 {
        // NP 0F 10/11 "MOVUPS"; 12/13 "MOVLPS" (mod 11 of 12 is MOVHLPS, not in the subset); 16 "MOVLHPS" (its memory
        // form is MOVHPS, not in the subset); 28/29 "MOVAPS"; 50 "MOVMSKPS"; 57 "XORPS"
        if op == 0x10 { Some((Sse::Movups, 0u8)) } else if op == 0x11 { Some((Sse::Movups, 1u8)) }
        else if op == 0x12 { Some((Sse::Movlps, 8u8)) } else if op == 0x13 { Some((Sse::Movlps, 9u8)) }
        else if op == 0x16 { Some((Sse::Movlhps, 10u8)) }
        else if op == 0x28 { Some((Sse::Movaps, 0u8)) } else if op == 0x29 { Some((Sse::Movaps, 1u8)) }
        else if op == 0x50 { Some((Sse::Movmskps, 5u8)) }
        else if op == 0x57 { Some((Sse::Xorps, 0u8)) } else { None }
    } else if m == 1 {
        // 66 0F 10/11 "MOVUPD"; 57 "XORPD"; 6E "MOVD/MOVQ" xmm, r/m; 7E r/m, xmm; 6F/7F "MOVDQA"; D6 "MOVQ" xmm/m64,
        // xmm; D7 "PMOVMSKB"; C4 "PINSRW"; C5 "PEXTRW"; 60/61/62/6C "PUNPCKL*"; 68/69/6A/6D "PUNPCKH*"; 64/66
        // "PCMPGTB/D"; 74/76 "PCMPEQB/D"; 67 "PACKUSWB"; 70 "PSHUFD"; DA "PMINUB"; DE "PMAXUB"; DB "PAND"; DF "PANDN";
        // EB "POR"; EF "PXOR"; F4 "PMULUDQ"; FA "PSUBD"; FC "PADDB"; FE "PADDD"; D4 "PADDQ"
        if op == 0x10 { Some((Sse::Movupd, 0u8)) } else if op == 0x11 { Some((Sse::Movupd, 1u8)) }
        else if op == 0x57 { Some((Sse::Xorpd, 0u8)) }
        else if op == 0x6e { Some((Sse::Movd, 3u8)) } else if op == 0x7e { Some((Sse::Movd, 4u8)) }
        else if op == 0x6f { Some((Sse::Movdqa, 0u8)) } else if op == 0x7f { Some((Sse::Movdqa, 1u8)) }
        else if op == 0xd6 { Some((Sse::Movq, 1u8)) } else if op == 0xd7 { Some((Sse::Pmovmskb, 5u8)) }
        else if op == 0xc4 { Some((Sse::Pinsrw, 6u8)) } else if op == 0xc5 { Some((Sse::Pextrw, 7u8)) }
        else if op == 0x60 { Some((Sse::Punpcklbw, 0u8)) } else if op == 0x61 { Some((Sse::Punpcklwd, 0u8)) }
        else if op == 0x62 { Some((Sse::Punpckldq, 0u8)) } else if op == 0x6c { Some((Sse::Punpcklqdq, 0u8)) }
        else if op == 0x68 { Some((Sse::Punpckhbw, 0u8)) } else if op == 0x69 { Some((Sse::Punpckhwd, 0u8)) }
        else if op == 0x6a { Some((Sse::Punpckhdq, 0u8)) } else if op == 0x6d { Some((Sse::Punpckhqdq, 0u8)) }
        else if op == 0x64 { Some((Sse::Pcmpgtb, 0u8)) } else if op == 0x66 { Some((Sse::Pcmpgtd, 0u8)) }
        else if op == 0x74 { Some((Sse::Pcmpeqb, 0u8)) } else if op == 0x76 { Some((Sse::Pcmpeqd, 0u8)) }
        else if op == 0x67 { Some((Sse::Packuswb, 0u8)) } else if op == 0x70 { Some((Sse::Pshufd, 2u8)) }
        else if op == 0xda { Some((Sse::Pminub, 0u8)) } else if op == 0xde { Some((Sse::Pmaxub, 0u8)) }
        else if op == 0xdb { Some((Sse::Pand, 0u8)) } else if op == 0xdf { Some((Sse::Pandn, 0u8)) }
        else if op == 0xeb { Some((Sse::Por, 0u8)) } else if op == 0xef { Some((Sse::Pxor, 0u8)) }
        else if op == 0xf4 { Some((Sse::Pmuludq, 0u8)) } else if op == 0xfa { Some((Sse::Psubd, 0u8)) }
        else if op == 0xfc { Some((Sse::Paddb, 0u8)) } else if op == 0xfe { Some((Sse::Paddd, 0u8)) }
        else if op == 0xd4 { Some((Sse::Paddq, 0u8)) } else { None }
    } else if m == 2 {
        // F3 0F 10/11 "MOVSS"; 6F/7F "MOVDQU"; 7E "MOVQ" xmm, xmm/m64; 70 "PSHUFHW"
        if op == 0x10 { Some((Sse::Movss, 0u8)) } else if op == 0x11 { Some((Sse::Movss, 1u8)) }
        else if op == 0x6f { Some((Sse::Movdqu, 0u8)) } else if op == 0x7f { Some((Sse::Movdqu, 1u8)) }
        else if op == 0x7e { Some((Sse::Movq, 0u8)) } else if op == 0x70 { Some((Sse::Pshufhw, 2u8)) } else { None }
    } else {
        // F2 0F 10/11 "MOVSD"; 70 "PSHUFLW"
        if op == 0x10 { Some((Sse::Movsd, 0u8)) } else if op == 0x11 { Some((Sse::Movsd, 1u8)) }
        else if op == 0x70 { Some((Sse::Pshuflw, 2u8)) } else { None }
    }
}

/// The shift groups (SDM Vol. 2 "PSRLW/PSRLD/PSRLQ", "PSRAW/PSRAD", "PSLLW/PSLLD/PSLLQ", "PSRLDQ", "PSLLDQ"): 66 0F 71
/// /2 PSRLW /4 PSRAW /6 PSLLW; 72 /2 PSRLD /4 PSRAD /6 PSLLD; 73 /2 PSRLQ /3 PSRLDQ /6 PSLLQ /7 PSLLDQ.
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

/// The instruction of a row of form `form`, `reg` and `o` from the ModRM that ends at `bs[e]`.
pub open spec fn form_i(bs: Seq<u8>, p: Pfx, sop: Sse, form: u8, reg: u8, o: Opnd, e: nat) -> Option<(Instr, nat)> {
    let x = xmm_of(o);
    let r = Opnd::Xmm(reg);
    let g = Opnd::Reg(gpr_of(reg));
    if form == 0 {
        Some((sse_i(sop, r, x, 0u8), e))
    } else if form == 1 {
        Some((sse_i(sop, x, r, 0u8), e))
    } else if form == 2 {
        if e < bs.len() { Some((sse_i(sop, r, x, bs[e as int]), e + 1)) } else { None }
    } else if form == 3 || form == 4 {
        let sq = if rex_bit(p, 3) == 1u8 { Sse::Movq } else { Sse::Movd };
        if form == 3 { Some((sse_i(sq, r, o, 0u8), e)) } else { Some((sse_i(sq, o, r, 0u8), e)) }
    } else if form == 5 {
        if o is Reg { Some((sse_i(sop, g, x, 0u8), e)) } else { None }
    } else if form == 6 {
        if e < bs.len() { Some((sse_i(sop, r, o, bs[e as int]), e + 1)) } else { None }
    } else if form == 7 {
        if o is Reg && e < bs.len() { Some((sse_i(sop, g, x, bs[e as int]), e + 1)) } else { None }
    } else if form == 8 {
        if o is Mem { Some((sse_i(sop, r, o, 0u8), e)) } else { None }
    } else if form == 9 {
        if o is Mem { Some((sse_i(sop, o, r, 0u8), e)) } else { None }
    } else {
        if o is Reg { Some((sse_i(sop, r, x, 0u8), e)) } else { None }
    }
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
                    if m == 1 && (op == 0x71 || op == 0x72 || op == 0x73) {
                        match (o, ps_of(op, reg % 8)) {
                            (Opnd::Reg(_), Some(k)) => if e < bs.len() && rex_bit(p, 3) == 0u8 && rex_bit(p, 2) == 0u8 {
                                Some((Instr::Sse { op: Sse::PsImm, ps: k, dst: xmm_of(o), src: xmm_of(o), imm: bs[e as int] }, e + 1))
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
                                if rex_bit(p, 3) == 1u8 && !movdq { None } else { form_i(bs, p, sop, form, reg, o, e) }
                            },
                        }
                    }
                },
            },
        }
    }
}

// ---- exec ----

fn mp_x(p: Pfx) -> (r: Option<u8>)
    ensures r == mp(p),
{
    if p.cs || p.fs || p.lock {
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
        else if op == 0x12 { Some((Sse::Movlps, 8u8)) } else if op == 0x13 { Some((Sse::Movlps, 9u8)) }
        else if op == 0x16 { Some((Sse::Movlhps, 10u8)) }
        else if op == 0x28 { Some((Sse::Movaps, 0u8)) } else if op == 0x29 { Some((Sse::Movaps, 1u8)) }
        else if op == 0x50 { Some((Sse::Movmskps, 5u8)) }
        else if op == 0x57 { Some((Sse::Xorps, 0u8)) } else { None }
    } else if m == 1 {
        if op == 0x10 { Some((Sse::Movupd, 0u8)) } else if op == 0x11 { Some((Sse::Movupd, 1u8)) }
        else if op == 0x57 { Some((Sse::Xorpd, 0u8)) }
        else if op == 0x6e { Some((Sse::Movd, 3u8)) } else if op == 0x7e { Some((Sse::Movd, 4u8)) }
        else if op == 0x6f { Some((Sse::Movdqa, 0u8)) } else if op == 0x7f { Some((Sse::Movdqa, 1u8)) }
        else if op == 0xd6 { Some((Sse::Movq, 1u8)) } else if op == 0xd7 { Some((Sse::Pmovmskb, 5u8)) }
        else if op == 0xc4 { Some((Sse::Pinsrw, 6u8)) } else if op == 0xc5 { Some((Sse::Pextrw, 7u8)) }
        else if op == 0x60 { Some((Sse::Punpcklbw, 0u8)) } else if op == 0x61 { Some((Sse::Punpcklwd, 0u8)) }
        else if op == 0x62 { Some((Sse::Punpckldq, 0u8)) } else if op == 0x6c { Some((Sse::Punpcklqdq, 0u8)) }
        else if op == 0x68 { Some((Sse::Punpckhbw, 0u8)) } else if op == 0x69 { Some((Sse::Punpckhwd, 0u8)) }
        else if op == 0x6a { Some((Sse::Punpckhdq, 0u8)) } else if op == 0x6d { Some((Sse::Punpckhqdq, 0u8)) }
        else if op == 0x64 { Some((Sse::Pcmpgtb, 0u8)) } else if op == 0x66 { Some((Sse::Pcmpgtd, 0u8)) }
        else if op == 0x74 { Some((Sse::Pcmpeqb, 0u8)) } else if op == 0x76 { Some((Sse::Pcmpeqd, 0u8)) }
        else if op == 0x67 { Some((Sse::Packuswb, 0u8)) } else if op == 0x70 { Some((Sse::Pshufd, 2u8)) }
        else if op == 0xda { Some((Sse::Pminub, 0u8)) } else if op == 0xde { Some((Sse::Pmaxub, 0u8)) }
        else if op == 0xdb { Some((Sse::Pand, 0u8)) } else if op == 0xdf { Some((Sse::Pandn, 0u8)) }
        else if op == 0xeb { Some((Sse::Por, 0u8)) } else if op == 0xef { Some((Sse::Pxor, 0u8)) }
        else if op == 0xf4 { Some((Sse::Pmuludq, 0u8)) } else if op == 0xfa { Some((Sse::Psubd, 0u8)) }
        else if op == 0xfc { Some((Sse::Paddb, 0u8)) } else if op == 0xfe { Some((Sse::Paddd, 0u8)) }
        else if op == 0xd4 { Some((Sse::Paddq, 0u8)) } else { None }
    } else if m == 2 {
        if op == 0x10 { Some((Sse::Movss, 0u8)) } else if op == 0x11 { Some((Sse::Movss, 1u8)) }
        else if op == 0x6f { Some((Sse::Movdqu, 0u8)) } else if op == 0x7f { Some((Sse::Movdqu, 1u8)) }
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

fn form_i_x(s: &[u8], p: Pfx, sop: Sse, form: u8, reg: u8, o: Opnd, e: usize) -> (r: Option<(Instr, usize)>)
    requires e <= s@.len(),
    ensures r matches Some((i, l)) ==> form_i(s@, p, sop, form, reg, o, e as nat) == Some((i, l as nat)) && e <= l <= s@.len(),
{
    let x = xmm_of_x(o);
    let r = Opnd::Xmm(reg);
    let g = Opnd::Reg(gpr_of_x(reg));
    let is_reg = matches!(o, Opnd::Reg(_));
    let is_mem = matches!(o, Opnd::Mem(_));
    if form == 0 {
        Some((sse_i_x(sop, r, x, 0u8), e))
    } else if form == 1 {
        Some((sse_i_x(sop, x, r, 0u8), e))
    } else if form == 2 {
        if e < s.len() { Some((sse_i_x(sop, r, x, s[e]), e + 1)) } else { None }
    } else if form == 3 || form == 4 {
        let sq = if rex_bit_x(p, 3) == 1u8 { Sse::Movq } else { Sse::Movd };
        if form == 3 { Some((sse_i_x(sq, r, o, 0u8), e)) } else { Some((sse_i_x(sq, o, r, 0u8), e)) }
    } else if form == 5 {
        if is_reg { Some((sse_i_x(sop, g, x, 0u8), e)) } else { None }
    } else if form == 6 {
        if e < s.len() { Some((sse_i_x(sop, r, o, s[e]), e + 1)) } else { None }
    } else if form == 7 {
        if is_reg && e < s.len() { Some((sse_i_x(sop, g, x, s[e]), e + 1)) } else { None }
    } else if form == 8 {
        if is_mem { Some((sse_i_x(sop, r, o, 0u8), e)) } else { None }
    } else if form == 9 {
        if is_mem { Some((sse_i_x(sop, o, r, 0u8), e)) } else { None }
    } else {
        if is_reg { Some((sse_i_x(sop, r, x, 0u8), e)) } else { None }
    }
}

pub fn dec_sse_at_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> dec_sse_at(s@, p, n as nat) == Some((i, l as nat)) && n < l <= s@.len(),
{
    if n + 1 >= s.len() || s[n] != 0x0f {
        return None;
    }
    let op = s[n + 1];
    let m = match mp_x(p) { None => return None, Some(m) => m };
    let (reg, o, l) = match modrm_x(s, n + 2, p) { None => return None, Some(t) => t };
    let e = n + 2 + l;
    if m == 1 && (op == 0x71 || op == 0x72 || op == 0x73) {
        match (o, ps_of_x(op, reg % 8)) {
            (Opnd::Reg(_), Some(k)) => if e < s.len() && rex_bit_x(p, 3) == 0u8 && rex_bit_x(p, 2) == 0u8 {
                let x = xmm_of_x(o);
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
                if rex_bit_x(p, 3) == 1u8 && !movdq { None } else { form_i_x(s, p, sop, form, reg, o, e) }
            },
        }
    }
}

// ---- witnesses ----

spec fn p66() -> Pfx { Pfx { opsize: true, ..no_pfx() } }

/// SDM rows on concrete bytes: `pxor xmm0, xmm0` (66 0f ef c0), `movdqa [rsp+0x50], xmm0`, `movq xmm0, rax` (66 48 0f
/// 6e c0), `pmovmskb eax, xmm1`, `psrldq xmm0, 8` (66 0f 73 d8 08), `pshufd`, `paddd`, `pextrw eax, xmm1, 3`,
/// `movlhps xmm1, xmm2`, `movlps [rax], xmm0`, `movss xmm0, [rax]`, `movmskps eax, xmm1`.
proof fn witness_dec_sse() {
    assert(dec_sse_at(seq![0x66u8, 0x0fu8, 0xefu8, 0xc0u8], p66(), 1)
        == Some((sse_i(Sse::Pxor, Opnd::Xmm(0u8), Opnd::Xmm(0u8), 0u8), 4nat))) by (compute);
    assert(dec_sse_at(seq![0x66u8, 0x0fu8, 0x7fu8, 0x44u8, 0x24u8, 0x50u8], p66(), 1) == Some((sse_i(Sse::Movdqa,
        Opnd::Mem(Mem { base: Some(Gpr::Rsp), index: None, scale: 1, disp: 0x50, rip: false }), Opnd::Xmm(0u8), 0u8),
        6nat))) by (compute);
    assert(dec_sse_at(seq![0x66u8, 0x48u8, 0x0fu8, 0x6eu8, 0xc0u8], Pfx { rex: Some(0x48u8), ..p66() }, 2)
        == Some((sse_i(Sse::Movq, Opnd::Xmm(0u8), Opnd::Reg(Gpr::Rax), 0u8), 5nat))) by (compute);
    assert(dec_sse_at(seq![0x66u8, 0x0fu8, 0xd7u8, 0xc1u8], p66(), 1)
        == Some((sse_i(Sse::Pmovmskb, Opnd::Reg(Gpr::Rax), Opnd::Xmm(1u8), 0u8), 4nat))) by (compute);
    assert(dec_sse_at(seq![0x66u8, 0x0fu8, 0x73u8, 0xd8u8, 0x08u8], p66(), 1) == Some((Instr::Sse { op: Sse::PsImm,
        ps: PsKind::Srldq, dst: Opnd::Xmm(0u8), src: Opnd::Xmm(0u8), imm: 8u8 }, 5nat))) by (compute);
    assert(dec_sse_at(seq![0x66u8, 0x0fu8, 0x70u8, 0xc1u8, 0x1bu8], p66(), 1)
        == Some((sse_i(Sse::Pshufd, Opnd::Xmm(0u8), Opnd::Xmm(1u8), 0x1bu8), 5nat))) by (compute);
    assert(dec_sse_at(seq![0x66u8, 0x0fu8, 0xfeu8, 0xd1u8], p66(), 1)
        == Some((sse_i(Sse::Paddd, Opnd::Xmm(2u8), Opnd::Xmm(1u8), 0u8), 4nat))) by (compute);
    assert(dec_sse_at(seq![0x66u8, 0x0fu8, 0xc5u8, 0xc1u8, 0x03u8], p66(), 1)
        == Some((sse_i(Sse::Pextrw, Opnd::Reg(Gpr::Rax), Opnd::Xmm(1u8), 3u8), 5nat))) by (compute);
    assert(dec_sse_at(seq![0x0fu8, 0x16u8, 0xcau8], no_pfx(), 0)
        == Some((sse_i(Sse::Movlhps, Opnd::Xmm(1u8), Opnd::Xmm(2u8), 0u8), 3nat))) by (compute);
    assert(dec_sse_at(seq![0x0fu8, 0x13u8, 0x00u8], no_pfx(), 0) == Some((sse_i(Sse::Movlps,
        Opnd::Mem(Mem { base: Some(Gpr::Rax), index: None, scale: 1, disp: 0, rip: false }), Opnd::Xmm(0u8), 0u8), 3nat)))
        by (compute);
    assert(dec_sse_at(seq![0xf3u8, 0x0fu8, 0x10u8, 0x00u8], Pfx { rep: true, ..no_pfx() }, 1) == Some((sse_i(Sse::Movss,
        Opnd::Xmm(0u8), Opnd::Mem(Mem { base: Some(Gpr::Rax), index: None, scale: 1, disp: 0, rip: false }), 0u8), 4nat)))
        by (compute);
    assert(dec_sse_at(seq![0x0fu8, 0x50u8, 0xc1u8], no_pfx(), 0)
        == Some((sse_i(Sse::Movmskps, Opnd::Reg(Gpr::Rax), Opnd::Xmm(1u8), 0u8), 3nat))) by (compute);
}

/// The rejects: MMX `0f 6f`, `pmovmskb` from memory, `71 /0`, MOVHLPS, MOVHPS, FS, and two mandatory prefixes.
proof fn witness_dec_sse_rej() {
    assert(dec_sse_at(seq![0x0fu8, 0x6fu8, 0xc0u8], no_pfx(), 0) is None) by (compute);
    assert(dec_sse_at(seq![0x66u8, 0x0fu8, 0xd7u8, 0x00u8], p66(), 1) is None) by (compute);
    assert(dec_sse_at(seq![0x66u8, 0x0fu8, 0x71u8, 0xc0u8, 0x01u8], p66(), 1) is None) by (compute);
    assert(dec_sse_at(seq![0x0fu8, 0x12u8, 0xc1u8], no_pfx(), 0) is None) by (compute);
    assert(dec_sse_at(seq![0x0fu8, 0x16u8, 0x00u8], no_pfx(), 0) is None) by (compute);
    assert(dec_sse_at(seq![0x64u8, 0x0fu8, 0x28u8, 0x00u8], Pfx { fs: true, ..no_pfx() }, 1) is None) by (compute);
    assert(dec_sse_at(seq![0x66u8, 0xf3u8, 0x0fu8, 0x6fu8, 0xc0u8], Pfx { rep: true, ..p66() }, 2) is None) by (compute);
}

} // verus!
