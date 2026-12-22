//! Decoder core (docs/design/ct-asm.md §5.2, CTASM-R2): the prefixes, the ModRM/SIB operand and the immediates every
//! opcode group reads. The specs are part of the claim's statement (premise v), each read against the SDM Vol. 2
//! section cited on it. The exec mirrors (`*_x`) ensure equality with the specs. The `lemma_*_sub` lemmas move a
//! spec between the code buffer and an instruction's byte window cut from it (the exec groups need this), and the
//! `lemma_*_unique` lemmas (a window from 0) give the groups' unambiguity lemmas a fixed reading of a shared prefix.
use crate::isa::*;
use vstd::prelude::*;

verus! {

/// The prefixes before the opcode (SDM Vol. 2 §2.1.1, §2.2.1): 66 (operand size), F3 (REP), F2 (REPNE), 2E (CS, only
/// in padded `nop`s), and the REX byte, which immediately precedes the opcode.
#[derive(PartialEq, Eq, Clone, Copy)]
pub struct Pfx { pub opsize: bool, pub rep: bool, pub repne: bool, pub cs: bool, pub rex: Option<u8> }

pub open spec fn no_pfx() -> Pfx { Pfx { opsize: false, rep: false, repne: false, cs: false, rex: None } }

/// The legacy prefixes the subset reads (SDM Vol. 2 §2.1.1 groups 1, 2 and 3).
pub open spec fn is_legacy(b: u8) -> bool { b == 0x66 || b == 0xf3 || b == 0xf2 || b == 0x2e }

/// Prefixes that reject the instruction: LOCK (F0), the ES/SS/DS/FS/GS overrides (26/36/3E/64/65) and the
/// address-size override (67; every memory form below is 64-bit addressing).
pub open spec fn is_refused(b: u8) -> bool {
    b == 0xf0 || b == 0x26 || b == 0x36 || b == 0x3e || b == 0x64 || b == 0x65 || b == 0x67
}

/// REX, 0100WRXB (SDM Vol. 2 §2.2.1.2).
pub open spec fn is_rex(b: u8) -> bool { 0x40 <= b && b <= 0x4f }

pub open spec fn add_legacy(p: Pfx, b: u8) -> Pfx {
    Pfx { opsize: p.opsize || b == 0x66, rep: p.rep || b == 0xf3, repne: p.repne || b == 0xf2, cs: p.cs || b == 0x2e,
        rex: p.rex }
}

/// The prefixes from `bs[i]` on, `p` holding those before: `Some((p', n))` puts the opcode at `bs[n]`. A REX
/// followed by any prefix is refused: the CPU ignores such a REX (§2.2.1), and the subset never emits one.
pub open spec fn prefixes_from(bs: Seq<u8>, i: nat, p: Pfx) -> Option<(Pfx, nat)>
    decreases bs.len() - i,
{
    if i >= bs.len() {
        None
    } else if is_legacy(bs[i as int]) {
        prefixes_from(bs, i + 1, add_legacy(p, bs[i as int]))
    } else if is_refused(bs[i as int]) {
        None
    } else if is_rex(bs[i as int]) {
        if i + 1 < bs.len() && !is_legacy(bs[(i + 1) as int]) && !is_refused(bs[(i + 1) as int]) && !is_rex(bs[(i + 1) as int]) {
            Some((Pfx { opsize: p.opsize, rep: p.rep, repne: p.repne, cs: p.cs, rex: Some(bs[i as int]) }, i + 1))
        } else {
            None
        }
    } else {
        Some((p, i))
    }
}

/// The prefixes of an instruction `bs` and the offset of its opcode byte.
pub open spec fn prefixes(bs: Seq<u8>) -> Option<(Pfx, nat)> { prefixes_from(bs, 0, no_pfx()) }

/// REX bit `k` (0 = B, 1 = X, 2 = R, 3 = W), 0 without a REX.
pub open spec fn rex_bit(p: Pfx, k: u8) -> u8 {
    match p.rex { Some(r) => (r >> k) & 1u8, None => 0u8 }
}

/// The register numbered `n` (0-15) in SDM Vol. 2 Table 2-2 order extended by REX (§2.2.1.2).
pub open spec fn gpr_of(n: u8) -> Gpr {
    match n {
        0 => Gpr::Rax, 1 => Gpr::Rcx, 2 => Gpr::Rdx, 3 => Gpr::Rbx, 4 => Gpr::Rsp, 5 => Gpr::Rbp, 6 => Gpr::Rsi,
        7 => Gpr::Rdi, 8 => Gpr::R8, 9 => Gpr::R9, 10 => Gpr::R10, 11 => Gpr::R11, 12 => Gpr::R12, 13 => Gpr::R13,
        14 => Gpr::R14, _ => Gpr::R15,
    }
}

/// An 8-bit register operand names `al`..`bl`, `spl`..`dil` or `r8b`..`r15b` only: without REX, numbers 4-7 are
/// `ah`/`ch`/`dh`/`bh` (SDM Vol. 2 §2.2.1.2, Table 3-1). Every W1 clause of a group demands this of its register
/// operands, except the rows that decode those through `byte_opnd` (`decode_mov`'s 88/8A and 0F B6/BE).
pub open spec fn byte_reg_ok(p: Pfx, o: Opnd) -> bool {
    match o { Opnd::Reg(g) => p.rex is Some || gpr_index(g) < 4, _ => true }
}

/// A byte-wide register operand as the CPU reads it (SDM Vol. 2 §2.2.1.2, Table 3-1): without REX, numbers 4-7 are
/// `ah`/`ch`/`dh`/`bh`, the high byte of rax/rcx/rdx/rbx; with REX they are `spl`..`dil` (kept as `Reg`).
pub open spec fn byte_opnd(p: Pfx, o: Opnd) -> Opnd {
    match o {
        Opnd::Reg(g) => if p.rex is None && 4 <= gpr_index(g) && gpr_index(g) < 8 { Opnd::RegH(gpr_of((gpr_index(g) - 4) as u8)) } else { o },
        _ => o,
    }
}

/// Little-endian reads.
pub open spec fn le16(bs: Seq<u8>, at: nat) -> u16 { (bs[at as int] as u16) | ((bs[(at + 1) as int] as u16) << 8u16) }

pub open spec fn le32(bs: Seq<u8>, at: nat) -> u32 {
    (bs[at as int] as u32) | ((bs[(at + 1) as int] as u32) << 8u32) | ((bs[(at + 2) as int] as u32) << 16u32) | ((bs[(at + 3) as int] as u32)
        << 24u32)
}

pub open spec fn le64(bs: Seq<u8>, at: nat) -> u64 {
    (bs[at as int] as u64) | ((bs[(at + 1) as int] as u64) << 8u64) | ((bs[(at + 2) as int] as u64) << 16u64) | ((bs[(at + 3) as int] as u64)
        << 24u64) | ((bs[(at + 4) as int] as u64) << 32u64) | ((bs[(at + 5) as int] as u64) << 40u64) | ((bs[(at + 6) as int] as u64)
        << 48u64) | ((bs[(at + 7) as int] as u64) << 56u64)
}

/// Sign extension to 64 bits of a 1-, 2-, 4- or 8-byte two's complement value (SDM Vol. 1 §4.2.1.2).
pub open spec fn sx8(v: u8) -> i64 { if v < 0x80 { v as i64 } else { (v - 0x100) as i64 } }

pub open spec fn sx16(v: u16) -> i64 { if v < 0x8000 { v as i64 } else { (v - 0x1_0000) as i64 } }

pub open spec fn sx32(v: u32) -> i64 { if v < 0x8000_0000 { v as i64 } else { (v - 0x1_0000_0000) as i64 } }

pub open spec fn sx64(v: u64) -> i64 {
    if v < 0x8000_0000_0000_0000 { v as i64 } else { (v - 0x1_0000_0000_0000_0000) as i64 }
}

/// The displacement length by `mod` (SDM Vol. 2 Tables 2-2 and 2-3): 1 for mod 01, 4 for mod 10, and for mod 00
/// 4 when r/m (or the SIB base) is 101 (RIP-relative, or no base), else 0.
pub open spec fn disp_len(md: u8, low: u8) -> nat {
    if md == 1 { 1 } else if md == 2 { 4 } else if low == 5 { 4 } else { 0 }
}

/// The `n`-byte (0, 1 or 4) displacement at `at`, sign-extended (SDM Vol. 2 §2.1.5).
pub open spec fn disp(bs: Seq<u8>, at: nat, n: nat) -> i64 {
    if n == 0 { 0 } else if n == 1 { sx8(bs[at as int]) } else { sx32(le32(bs, at)) }
}

/// The ModRM byte at `bs[at]` and what follows it, in 64-bit mode with 64-bit addressing: the reg field extended
/// by REX.R, the r/m operand and the length of ModRM, SIB and displacement.
/// - mod 11: the register r/m + 8 REX.B (Table 2-2).
/// - r/m 100: a SIB byte follows (Table 2-3): scale 2^ss; index iii + 8 REX.X, none when that is 4 (100 without
///   REX.X); base bbb + 8 REX.B, none when bbb is 101 under mod 00 (disp32 only; REX.B ignored, Table 2-5).
/// - mod 00, r/m 101: RIP-relative disp32 whatever REX.B (§2.2.1.6, Table 2-7); `Mem.rip` resolves it against the
///   next instruction.
/// - else: base r/m + 8 REX.B with the displacement of `mod`.
/// The reg field is returned as is: a group reading it as an opcode extension (/digit) compares `reg % 8`.
pub open spec fn modrm(bs: Seq<u8>, at: nat, p: Pfx) -> Option<(u8, Opnd, nat)> {
    if at >= bs.len() {
        None
    } else {
        let m = bs[at as int];
        let md = m >> 6u8;
        let rm = m & 7u8;
        let reg = ((m >> 3u8) & 7u8) | (rex_bit(p, 2) << 3u8);
        if md == 3 {
            Some((reg, Opnd::Reg(gpr_of(rm | (rex_bit(p, 0) << 3u8))), 1))
        } else if rm != 4 {
            let n = disp_len(md, rm);
            let rip = md == 0 && rm == 5;
            if at + 1 + n > bs.len() {
                None
            } else {
                Some((reg, Opnd::Mem(Mem {
                    base: if rip { None } else { Some(gpr_of(rm | (rex_bit(p, 0) << 3u8))) },
                    index: None, scale: 1, disp: disp(bs, at + 1, n), rip,
                }), 1 + n))
            }
        } else if at + 1 >= bs.len() {
            None
        } else {
            let s = bs[(at + 1) as int];
            let b = s & 7u8;
            let x = ((s >> 3u8) & 7u8) | (rex_bit(p, 1) << 3u8);
            let n = disp_len(md, b);
            if at + 2 + n > bs.len() {
                None
            } else {
                Some((reg, Opnd::Mem(Mem {
                    base: if md == 0 && b == 5 { None } else { Some(gpr_of(b | (rex_bit(p, 0) << 3u8))) },
                    index: if x == 4 { None } else { Some(gpr_of(x)) },
                    scale: 1u8 << (s >> 6u8), disp: disp(bs, at + 2, n), rip: false,
                }), 2 + n))
            }
        }
    }
}

/// The immediate of width `w` at `bs[at]`, sign-extended to 64 bits, and its length (SDM Vol. 2 §2.1.6: ib, iw,
/// id, io). There is no 16-byte immediate.
pub open spec fn imm(bs: Seq<u8>, at: nat, w: Width) -> Option<(i64, nat)> {
    let n = width_bytes(w);
    if w == Width::W16 || at + n > bs.len() {
        None
    } else {
        Some((match w {
            Width::W1 => sx8(bs[at as int]),
            Width::W2 => sx16(le16(bs, at)),
            Width::W4 => sx32(le32(bs, at)),
            _ => sx64(le64(bs, at)),
        }, n))
    }
}

// ---- exec mirrors ----

pub fn is_legacy_x(b: u8) -> (r: bool)
    ensures r == is_legacy(b),
{
    b == 0x66 || b == 0xf3 || b == 0xf2 || b == 0x2e
}

pub fn is_refused_x(b: u8) -> (r: bool)
    ensures r == is_refused(b),
{
    b == 0xf0 || b == 0x26 || b == 0x36 || b == 0x3e || b == 0x64 || b == 0x65 || b == 0x67
}

pub fn is_rex_x(b: u8) -> (r: bool)
    ensures r == is_rex(b),
{
    0x40 <= b && b <= 0x4f
}

/// The prefixes of the instruction at `code[at..]`, the opcode offset relative to `at`.
pub fn prefixes_x(code: &[u8], at: usize) -> (r: Option<(Pfx, usize)>)
    requires at <= code@.len(),
    ensures
        match prefixes(code@.subrange(at as int, code@.len() as int)) {
            Some((p, n)) => r == Some((p, n as usize)),
            None => r is None,
        },
{
    let ghost s = code@.subrange(at as int, code@.len() as int);
    let mut k = at;
    let mut p = Pfx { opsize: false, rep: false, repne: false, cs: false, rex: None };
    while k < code.len()
        invariant
            at <= k <= code@.len(),
            s == code@.subrange(at as int, code@.len() as int),
            prefixes(s) == prefixes_from(s, (k - at) as nat, p),
        decreases code@.len() - k,
    {
        let b = code[k];
        let ghost j = (k - at) as nat;
        assert(s[j as int] == b);
        if is_legacy_x(b) {
            p = Pfx { opsize: p.opsize || b == 0x66, rep: p.rep || b == 0xf3, repne: p.repne || b == 0xf2,
                cs: p.cs || b == 0x2e, rex: p.rex };
            k = k + 1;
        } else if is_refused_x(b) {
            return None;
        } else if is_rex_x(b) {
            if k + 1 < code.len() {
                assert(s[(j + 1) as int] == code@[k + 1]);
                let c = code[k + 1];
                if !is_legacy_x(c) && !is_refused_x(c) && !is_rex_x(c) {
                    return Some((Pfx { opsize: p.opsize, rep: p.rep, repne: p.repne, cs: p.cs, rex: Some(b) },
                        k + 1 - at));
                }
            }
            return None;
        } else {
            return Some((p, k - at));
        }
    }
    None
}

pub fn rex_bit_x(p: Pfx, k: u8) -> (r: u8)
    requires k < 8,
    ensures r == rex_bit(p, k),
{
    match p.rex { Some(r) => (r >> k) & 1u8, None => 0u8 }
}

pub fn gpr_of_x(n: u8) -> (g: Gpr)
    ensures g == gpr_of(n),
{
    match n {
        0 => Gpr::Rax, 1 => Gpr::Rcx, 2 => Gpr::Rdx, 3 => Gpr::Rbx, 4 => Gpr::Rsp, 5 => Gpr::Rbp, 6 => Gpr::Rsi,
        7 => Gpr::Rdi, 8 => Gpr::R8, 9 => Gpr::R9, 10 => Gpr::R10, 11 => Gpr::R11, 12 => Gpr::R12, 13 => Gpr::R13,
        14 => Gpr::R14, _ => Gpr::R15,
    }
}

pub fn byte_opnd_x(p: Pfx, o: Opnd) -> (r: Opnd)
    ensures r == byte_opnd(p, o),
{
    match o {
        Opnd::Reg(g) => if p.rex.is_none() {
            match g { Gpr::Rsp => Opnd::RegH(Gpr::Rax), Gpr::Rbp => Opnd::RegH(Gpr::Rcx), Gpr::Rsi => Opnd::RegH(Gpr::Rdx),
                Gpr::Rdi => Opnd::RegH(Gpr::Rbx), _ => o }
        } else { o },
        _ => o,
    }
}

pub fn byte_reg_ok_x(p: Pfx, o: Opnd) -> (r: bool)
    ensures r == byte_reg_ok(p, o),
{
    match o {
        Opnd::Reg(g) => p.rex.is_some() || matches!(g, Gpr::Rax | Gpr::Rcx | Gpr::Rdx | Gpr::Rbx),
        _ => true,
    }
}

fn sx8_x(v: u8) -> (r: i64)
    ensures r == sx8(v),
{
    if v < 0x80 { v as i64 } else { v as i64 - 0x100 }
}

fn sx16_x(v: u16) -> (r: i64)
    ensures r == sx16(v),
{
    if v < 0x8000 { v as i64 } else { v as i64 - 0x1_0000 }
}

fn sx32_x(v: u32) -> (r: i64)
    ensures r == sx32(v),
{
    if v < 0x8000_0000 { v as i64 } else { v as i64 - 0x1_0000_0000 }
}

fn sx64_x(v: u64) -> (r: i64)
    ensures r == sx64(v),
{
    if v < 0x8000_0000_0000_0000 { v as i64 } else { (v - 0x8000_0000_0000_0000) as i64 - 0x7fff_ffff_ffff_ffff - 1 }
}

fn le32_x(code: &[u8], at: usize) -> (r: u32)
    requires at + 4 <= code@.len(),
    ensures r == le32(code@, at as nat),
{
    (code[at] as u32) | ((code[at + 1] as u32) << 8u32) | ((code[at + 2] as u32) << 16u32) | ((code[at + 3] as u32)
        << 24u32)
}

fn disp_x(code: &[u8], at: usize, n: usize) -> (r: i64)
    requires at + n <= code@.len(), n == 0 || n == 1 || n == 4,
    ensures r == disp(code@, at as nat, n as nat),
{
    if n == 0 { 0 } else if n == 1 { sx8_x(code[at]) } else { sx32_x(le32_x(code, at)) }
}

fn disp_len_x(md: u8, low: u8) -> (n: usize)
    ensures n as nat == disp_len(md, low), n == 0 || n == 1 || n == 4,
{
    if md == 1 { 1 } else if md == 2 { 4 } else if low == 5 { 4 } else { 0 }
}

/// The ModRM operand at `code[at]`, its length counted from `at`.
pub fn modrm_x(code: &[u8], at: usize, p: Pfx) -> (r: Option<(u8, Opnd, usize)>)
    ensures
        match modrm(code@, at as nat, p) {
            Some((reg, o, l)) => r == Some((reg, o, l as usize)),
            None => r is None,
        },
{
    if at >= code.len() {
        return None;
    }
    let m = code[at];
    let md = m >> 6u8;
    let rm = m & 7u8;
    let reg = ((m >> 3u8) & 7u8) | (rex_bit_x(p, 2) << 3u8);
    if md == 3 {
        Some((reg, Opnd::Reg(gpr_of_x(rm | (rex_bit_x(p, 0) << 3u8))), 1))
    } else if rm != 4 {
        let n = disp_len_x(md, rm);
        let rip = md == 0 && rm == 5;
        if n > code.len() - at - 1 {
            None
        } else {
            let base = if rip { None } else { Some(gpr_of_x(rm | (rex_bit_x(p, 0) << 3u8))) };
            let d = disp_x(code, at + 1, n);
            Some((reg, Opnd::Mem(Mem { base, index: None, scale: 1, disp: d, rip }), 1 + n))
        }
    } else if at + 1 >= code.len() {
        None
    } else {
        let s = code[at + 1];
        let b = s & 7u8;
        let x = ((s >> 3u8) & 7u8) | (rex_bit_x(p, 1) << 3u8);
        let n = disp_len_x(md, b);
        if n > code.len() - at - 2 {
            None
        } else {
            let base = if md == 0 && b == 5 { None } else { Some(gpr_of_x(b | (rex_bit_x(p, 0) << 3u8))) };
            let index = if x == 4 { None } else { Some(gpr_of_x(x)) };
            let d = disp_x(code, at + 2, n);
            assert(s >> 6u8 < 4u8) by (bit_vector);
            Some((reg, Opnd::Mem(Mem { base, index, scale: 1u8 << (s >> 6u8), disp: d, rip: false }), 2 + n))
        }
    }
}

/// The immediate of width `w` at `code[at]`.
pub fn imm_x(code: &[u8], at: usize, w: Width) -> (r: Option<(i64, usize)>)
    ensures
        match imm(code@, at as nat, w) {
            Some((v, n)) => r == Some((v, n as usize)),
            None => r is None,
        },
{
    let n: usize = match w { Width::W1 => 1, Width::W2 => 2, Width::W4 => 4, Width::W8 => 8, Width::W16 => 16 };
    if matches!(w, Width::W16) || at > code.len() || n > code.len() - at {
        return None;
    }
    let v = match w {
        Width::W1 => sx8_x(code[at]),
        Width::W2 => sx16_x((code[at] as u16) | ((code[at + 1] as u16) << 8u16)),
        Width::W4 => sx32_x(le32_x(code, at)),
        _ => sx64_x((code[at] as u64) | ((code[at + 1] as u64) << 8u64) | ((code[at + 2] as u64) << 16u64) | ((code[at
            + 3] as u64) << 24u64) | ((code[at + 4] as u64) << 32u64) | ((code[at + 5] as u64) << 40u64) | ((code[at
            + 6] as u64) << 48u64) | ((code[at + 7] as u64) << 56u64)),
    };
    Some((v, n))
}

// ---- window lemmas ----

proof fn lemma_prefixes_from_bound(s: Seq<u8>, i: nat, p: Pfx)
    ensures prefixes_from(s, i, p) matches Some((q, n)) ==> i <= n < s.len(),
    decreases s.len() - i,
{
    if i < s.len() && is_legacy(s[i as int]) {
        lemma_prefixes_from_bound(s, i + 1, add_legacy(p, s[i as int]));
    }
}

proof fn lemma_prefixes_from_sub(s: Seq<u8>, e: nat, i: nat, p: Pfx)
    requires e <= s.len(),
    ensures
        prefixes_from(s.subrange(0, e as int), i, p) is Some ==> prefixes_from(s, i, p) == prefixes_from(
            s.subrange(0, e as int), i, p),
        prefixes_from(s, i, p) matches Some((q, n)) && n < e ==> prefixes_from(s.subrange(0, e as int), i, p)
            == prefixes_from(s, i, p),
    decreases s.len() - i,
{
    let t = s.subrange(0, e as int);
    lemma_prefixes_from_bound(s, i, p);
    if i < e {
        assert(t[i as int] == s[i as int]);
        if i + 1 < e {
            assert(t[(i + 1) as int] == s[(i + 1) as int]);
        }
        if is_legacy(s[i as int]) {
            lemma_prefixes_from_sub(s, e, i + 1, add_legacy(p, s[i as int]));
        }
    }
}

/// `prefixes` of a window `s[0..e]` agrees with `prefixes` of `s` whenever either reads only inside the window.
pub proof fn lemma_prefixes_sub(s: Seq<u8>, e: nat)
    requires e <= s.len(),
    ensures
        prefixes(s.subrange(0, e as int)) is Some ==> prefixes(s) == prefixes(s.subrange(0, e as int)),
        prefixes(s) matches Some((q, n)) && n < e ==> prefixes(s.subrange(0, e as int)) == prefixes(s),
{
    lemma_prefixes_from_sub(s, e, 0, no_pfx());
}

/// `modrm` at `k` in the window `s[a..e]` agrees with `modrm` at `a + k` in `s` whenever either reads only inside
/// the window.
pub proof fn lemma_modrm_sub(s: Seq<u8>, a: nat, e: nat, k: nat, p: Pfx)
    requires a <= e <= s.len(),
    ensures
        modrm(s.subrange(a as int, e as int), k, p) is Some ==> modrm(s, a + k, p) == modrm(
            s.subrange(a as int, e as int), k, p),
        modrm(s, a + k, p) matches Some((r, o, l)) && a + k + l <= e ==> modrm(s.subrange(a as int, e as int), k, p)
            == modrm(s, a + k, p),
{
    let t = s.subrange(a as int, e as int);
    assert forall|j: int| 0 <= j < t.len() implies #[trigger] t[j] == s[a + j] by {}
}

/// `imm` at `k` in the window `s[a..e]` agrees with `imm` at `a + k` in `s` whenever either reads only inside the
/// window.
pub proof fn lemma_imm_sub(s: Seq<u8>, a: nat, e: nat, k: nat, w: Width)
    requires a <= e <= s.len(),
    ensures
        imm(s.subrange(a as int, e as int), k, w) is Some ==> imm(s, a + k, w) == imm(s.subrange(a as int, e as int),
            k, w),
        imm(s, a + k, w) matches Some((v, n)) && a + k + n <= e ==> imm(s.subrange(a as int, e as int), k, w) == imm(
            s, a + k, w),
{
    let t = s.subrange(a as int, e as int);
    assert forall|j: int| 0 <= j < t.len() implies #[trigger] t[j] == s[a + j] by {}
}

/// An instruction prefix `s1` of `s2` reads the same ModRM operand: what every group's unambiguity lemma uses.
pub proof fn lemma_modrm_unique(s1: Seq<u8>, s2: Seq<u8>, at: nat, p: Pfx)
    requires s1.len() <= s2.len(), s1 == s2.subrange(0, s1.len() as int), modrm(s1, at, p) is Some,
    ensures modrm(s2, at, p) == modrm(s1, at, p),
{
    lemma_modrm_sub(s2, 0, s1.len(), at, p);
}

pub proof fn lemma_prefixes_unique(s1: Seq<u8>, s2: Seq<u8>)
    requires s1.len() <= s2.len(), s1 == s2.subrange(0, s1.len() as int), prefixes(s1) is Some,
    ensures prefixes(s2) == prefixes(s1),
{
    lemma_prefixes_sub(s2, s1.len());
}

pub proof fn lemma_imm_unique(s1: Seq<u8>, s2: Seq<u8>, at: nat, w: Width)
    requires s1.len() <= s2.len(), s1 == s2.subrange(0, s1.len() as int), imm(s1, at, w) is Some,
    ensures imm(s2, at, w) == imm(s1, at, w),
{
    lemma_imm_sub(s2, 0, s1.len(), at, w);
}

// ---- witnesses ----

spec fn with_rex(r: u8) -> Pfx { Pfx { opsize: false, rep: false, repne: false, cs: false, rex: Some(r) } }

/// The core's witness (one fn, so one uncalled key). ModRM: `[rsp + 0x10]` through a SIB byte with no index
/// (`mov rax, [rsp+0x10]` is 48 8b 44 24 10), RIP-relative forms with a positive and a negative disp32, a SIB with
/// index and REX.R, a truncated form. Prefixes: `48 8b` has REX.W at offset 1; `66 2e 0f 1f` (padded nopw) collects
/// 66 and 2E; FS (64) and a REX before a prefix are refused. Immediates of each width, sign-extended, and a short
/// one. The `lemma_*_unique` premises are satisfiable (each is called on an instance).
proof fn witness_dec_modrm() {
    assert(modrm(seq![0x44u8, 0x24u8, 0x10u8], 0, with_rex(0x48u8)) == Some(
        (0u8, Opnd::Mem(Mem { base: Some(Gpr::Rsp), index: None, scale: 1, disp: 0x10, rip: false }), 3nat),
    )) by (compute);
    assert(modrm(seq![0x05u8, 0x10u8, 0x20u8, 0x00u8, 0x00u8], 0, with_rex(0x48u8)) == Some(
        (0u8, Opnd::Mem(Mem { base: None, index: None, scale: 1, disp: 0x2010, rip: true }), 5nat),
    )) by (compute);
    assert(modrm(seq![0x05u8, 0xf0u8, 0xffu8, 0xffu8, 0xffu8], 0, no_pfx()) == Some(
        (0u8, Opnd::Mem(Mem { base: None, index: None, scale: 1, disp: -16i64, rip: true }), 5nat),
    )) by (compute);
    // (%rsp,%rcx,4) with REX.X = 0 and REX.R = 1: reg 8, index rcx, scale 4
    assert(modrm(seq![0x04u8, 0x8cu8], 0, with_rex(0x4cu8))
        == Some((8u8, Opnd::Mem(Mem { base: Some(Gpr::Rsp), index: Some(Gpr::Rcx), scale: 4, disp: 0, rip: false }),
        2nat))) by (compute);
    // truncated: a disp8 form with no displacement byte
    assert(modrm(seq![0x44u8, 0x24u8], 0, with_rex(0x48u8)) is None) by (compute);
    assert(prefixes(seq![0x48u8, 0x8bu8]) == Some(
        (Pfx { opsize: false, rep: false, repne: false, cs: false, rex: Some(0x48u8) }, 1nat),
    )) by (compute);
    assert(prefixes(seq![0x66u8, 0x2eu8, 0x0fu8, 0x1fu8]) == Some(
        (Pfx { opsize: true, rep: false, repne: false, cs: true, rex: None }, 2nat),
    )) by (compute);
    assert(prefixes(seq![0x64u8, 0x48u8, 0x8bu8]) is None) by (compute);
    assert(prefixes(seq![0x48u8, 0x66u8, 0x8bu8]) is None) by (compute);
    assert(imm(seq![0xffu8], 0, Width::W1) == Some((-1i64, 1nat))) by (compute);
    assert(imm(seq![0x00u8, 0x80u8], 0, Width::W2) == Some((-0x8000i64, 2nat))) by (compute);
    assert(imm(seq![0x78u8, 0x56u8, 0x34u8, 0x12u8], 0, Width::W4) == Some((0x12345678i64, 4nat))) by (compute);
    assert(imm(seq![0x01u8, 0, 0, 0, 0, 0, 0, 0x80u8], 0, Width::W8) == Some((-0x7fff_ffff_ffff_ffffi64, 8nat)))
        by (compute);
    assert(imm(seq![0x01u8, 0x02u8], 0, Width::W4) is None) by (compute);
    let s1 = seq![0x48u8, 0x8bu8, 0x44u8, 0x24u8, 0x10u8];
    let s2 = seq![0x48u8, 0x8bu8, 0x44u8, 0x24u8, 0x10u8, 0x90u8];
    assert(s1 =~= s2.subrange(0, 5));
    assert(prefixes(seq![0x48u8, 0x8bu8, 0x44u8, 0x24u8, 0x10u8]) is Some) by (compute);
    lemma_prefixes_unique(s1, s2);
    assert(modrm(seq![0x48u8, 0x8bu8, 0x44u8, 0x24u8, 0x10u8], 2, with_rex(0x48u8)) is Some) by (compute);
    lemma_modrm_unique(s1, s2, 2, with_rex(0x48u8));
    assert(imm(seq![0x48u8, 0x8bu8, 0x44u8, 0x24u8, 0x10u8], 4, Width::W1) is Some) by (compute);
    lemma_imm_unique(s1, s2, 4, Width::W1);
}

} // verus!
