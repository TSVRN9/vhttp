//! Decoder primitives (docs/x86/design.md §3): prefixes, ModRM/SIB operands and immediates, read by every opcode
//! group. Part of the CPU spec; each fn cites its SDM Vol. 2 section. The specs are phase ctasm's `decode_core`
//! (18ce0032) with LOCK and FS admitted; its exec twins and their proofs fill the stubs at the end. An exec twin's
//! `None` is a refusal, so the decoder may refuse more than the spec, never accept other bytes.
use crate::isa::*;
use vstd::prelude::*;

verus! {

/// The prefixes before the opcode (SDM Vol. 2 §2.1.1, §2.2.1): 66 (operand size), F3 (REP), F2 (REPNE), 2E (CS, only
/// in padded `nop`s), F0 (LOCK), 64 (FS), and the REX byte, which immediately precedes the opcode.
#[derive(PartialEq, Eq, Clone, Copy)]
pub struct Pfx { pub opsize: bool, pub rep: bool, pub repne: bool, pub cs: bool, pub lock: bool, pub fs: bool, pub rex: Option<u8> }

pub open spec fn no_pfx() -> Pfx { Pfx { opsize: false, rep: false, repne: false, cs: false, lock: false, fs: false, rex: None } }

/// The legacy prefixes the subset reads (SDM Vol. 2 §2.1.1 groups 1, 2 and 3).
pub open spec fn is_legacy(b: u8) -> bool {
    b == 0x66 || b == 0xf3 || b == 0xf2 || b == 0x2e || b == 0xf0 || b == 0x64
}

/// Prefixes that reject the instruction: the ES/SS/DS/GS overrides (26/36/3E/65) and the
/// address-size override (67; every memory form below is 64-bit addressing).
pub open spec fn is_refused(b: u8) -> bool {
    b == 0x26 || b == 0x36 || b == 0x3e || b == 0x65 || b == 0x67
}

/// REX, 0100WRXB (SDM Vol. 2 §2.2.1.2).
pub open spec fn is_rex(b: u8) -> bool { 0x40 <= b && b <= 0x4f }

pub open spec fn add_legacy(p: Pfx, b: u8) -> Pfx {
    Pfx { opsize: p.opsize || b == 0x66, rep: p.rep || b == 0xf3, repne: p.repne || b == 0xf2, cs: p.cs || b == 0x2e,
        lock: p.lock || b == 0xf0, fs: p.fs || b == 0x64, rex: p.rex }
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
            Some((Pfx { opsize: p.opsize, rep: p.rep, repne: p.repne, cs: p.cs, lock: p.lock, fs: p.fs,
                rex: Some(bs[i as int]) }, i + 1))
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
/// A group whose row admits the FS override turns `Mem` into `MemFs` when `p.fs`; every other row refuses `p.fs`, and
/// every row but `grp_atomic`'s refuses `p.lock`.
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

// ---- exec twins ----

pub fn is_legacy_x(b: u8) -> (r: bool)
    ensures r == is_legacy(b),
{
    b == 0x66 || b == 0xf3 || b == 0xf2 || b == 0x2e || b == 0xf0 || b == 0x64
}

pub fn is_refused_x(b: u8) -> (r: bool)
    ensures r == is_refused(b),
{
    b == 0x26 || b == 0x36 || b == 0x3e || b == 0x65 || b == 0x67
}

pub fn is_rex_x(b: u8) -> (r: bool)
    ensures r == is_rex(b),
{
    0x40 <= b && b <= 0x4f
}

/// `prefixes` on a buffer.
pub fn prefixes_x(s: &[u8]) -> (r: Option<(Pfx, usize)>)
    ensures r matches Some((p, n)) ==> prefixes(s@) == Some((p, n as nat)) && n < s@.len(),
{
    let mut k: usize = 0;
    let mut p = Pfx { opsize: false, rep: false, repne: false, cs: false, lock: false, fs: false, rex: None };
    while k < s.len()
        invariant k <= s@.len(), prefixes(s@) == prefixes_from(s@, k as nat, p),
        decreases s@.len() - k,
    {
        let b = s[k];
        if is_legacy_x(b) {
            p = Pfx { opsize: p.opsize || b == 0x66, rep: p.rep || b == 0xf3, repne: p.repne || b == 0xf2, cs: p.cs || b == 0x2e,
                lock: p.lock || b == 0xf0, fs: p.fs || b == 0x64, rex: p.rex };
            k = k + 1;
        } else if is_refused_x(b) {
            return None;
        } else if is_rex_x(b) {
            if k + 1 < s.len() {
                let c = s[k + 1];
                if !is_legacy_x(c) && !is_refused_x(c) && !is_rex_x(c) {
                    return Some((Pfx { opsize: p.opsize, rep: p.rep, repne: p.repne, cs: p.cs, lock: p.lock, fs: p.fs, rex: Some(b) }, k + 1));
                }
            }
            return None;
        } else {
            return Some((p, k));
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

fn le32_x(s: &[u8], at: usize) -> (r: u32)
    requires at + 4 <= s@.len(),
    ensures r == le32(s@, at as nat),
{
    (s[at] as u32) | ((s[at + 1] as u32) << 8u32) | ((s[at + 2] as u32) << 16u32) | ((s[at + 3] as u32)
        << 24u32)
}

fn disp_x(s: &[u8], at: usize, n: usize) -> (r: i64)
    requires at + n <= s@.len(), n == 0 || n == 1 || n == 4,
    ensures r == disp(s@, at as nat, n as nat),
{
    if n == 0 { 0 } else if n == 1 { sx8_x(s[at]) } else { sx32_x(le32_x(s, at)) }
}

fn disp_len_x(md: u8, low: u8) -> (n: usize)
    ensures n as nat == disp_len(md, low), n == 0 || n == 1 || n == 4,
{
    if md == 1 { 1 } else if md == 2 { 4 } else if low == 5 { 4 } else { 0 }
}

/// The ModRM operand at `s[at]`, its length counted from `at`.
pub fn modrm_x(s: &[u8], at: usize, p: Pfx) -> (r: Option<(u8, Opnd, usize)>)
    ensures r matches Some((g, o, l)) ==> modrm(s@, at as nat, p) == Some((g, o, l as nat)) && at + l <= s@.len(),
{
    if at >= s.len() {
        return None;
    }
    let m = s[at];
    let md = m >> 6u8;
    let rm = m & 7u8;
    let reg = ((m >> 3u8) & 7u8) | (rex_bit_x(p, 2) << 3u8);
    if md == 3 {
        Some((reg, Opnd::Reg(gpr_of_x(rm | (rex_bit_x(p, 0) << 3u8))), 1))
    } else if rm != 4 {
        let n = disp_len_x(md, rm);
        let rip = md == 0 && rm == 5;
        if n > s.len() - at - 1 {
            None
        } else {
            let base = if rip { None } else { Some(gpr_of_x(rm | (rex_bit_x(p, 0) << 3u8))) };
            let d = disp_x(s, at + 1, n);
            Some((reg, Opnd::Mem(Mem { base, index: None, scale: 1, disp: d, rip }), 1 + n))
        }
    } else if at + 1 >= s.len() {
        None
    } else {
        let sib = s[at + 1];
        let b = sib & 7u8;
        let x = ((sib >> 3u8) & 7u8) | (rex_bit_x(p, 1) << 3u8);
        let n = disp_len_x(md, b);
        if n > s.len() - at - 2 {
            None
        } else {
            let base = if md == 0 && b == 5 { None } else { Some(gpr_of_x(b | (rex_bit_x(p, 0) << 3u8))) };
            let index = if x == 4 { None } else { Some(gpr_of_x(x)) };
            let d = disp_x(s, at + 2, n);
            assert(sib >> 6u8 < 4u8) by (bit_vector);
            Some((reg, Opnd::Mem(Mem { base, index, scale: 1u8 << (sib >> 6u8), disp: d, rip: false }), 2 + n))
        }
    }
}

/// The immediate of width `w` at `s[at]`.
pub fn imm_x(s: &[u8], at: usize, w: Width) -> (r: Option<(i64, usize)>)
    ensures r matches Some((v, l)) ==> imm(s@, at as nat, w) == Some((v, l as nat)) && at + l <= s@.len(),
{
    let n: usize = match w { Width::W1 => 1, Width::W2 => 2, Width::W4 => 4, Width::W8 => 8, Width::W16 => 16 };
    if matches!(w, Width::W16) || at > s.len() || n > s.len() - at {
        return None;
    }
    let v = match w {
        Width::W1 => sx8_x(s[at]),
        Width::W2 => sx16_x((s[at] as u16) | ((s[at + 1] as u16) << 8u16)),
        Width::W4 => sx32_x(le32_x(s, at)),
        _ => sx64_x((s[at] as u64) | ((s[at + 1] as u64) << 8u64) | ((s[at + 2] as u64) << 16u64) | ((s[at
            + 3] as u64) << 24u64) | ((s[at + 4] as u64) << 32u64) | ((s[at + 5] as u64) << 40u64) | ((s[at
            + 6] as u64) << 48u64) | ((s[at + 7] as u64) << 56u64)),
    };
    Some((v, n))
}

// ---- witnesses ----

spec fn with_rex(r: u8) -> Pfx { Pfx { rex: Some(r), ..no_pfx() } }

/// Encodings read by hand from SDM Vol. 2 Tables 2-2 and 2-3: `[rsp + 0x10]` through a SIB byte with no index, RIP-relative
/// forms, a SIB with index and REX.R, truncated forms, LOCK and FS as prefixes, a REX before a prefix, each immediate width.
proof fn witness_prim() {
    assert(modrm(seq![0x44u8, 0x24u8, 0x10u8], 0, with_rex(0x48u8)) == Some(
        (0u8, Opnd::Mem(Mem { base: Some(Gpr::Rsp), index: None, scale: 1, disp: 0x10, rip: false }), 3nat))) by (compute);
    assert(modrm(seq![0x05u8, 0xf0u8, 0xffu8, 0xffu8, 0xffu8], 0, no_pfx()) == Some(
        (0u8, Opnd::Mem(Mem { base: None, index: None, scale: 1, disp: -16i64, rip: true }), 5nat))) by (compute);
    assert(modrm(seq![0x04u8, 0x8cu8], 0, with_rex(0x4cu8)) == Some(
        (8u8, Opnd::Mem(Mem { base: Some(Gpr::Rsp), index: Some(Gpr::Rcx), scale: 4, disp: 0, rip: false }), 2nat))) by (compute);
    assert(modrm(seq![0x44u8, 0x24u8], 0, with_rex(0x48u8)) is None) by (compute);
    assert(prefixes(seq![0x48u8, 0x8bu8]) == Some((with_rex(0x48u8), 1nat))) by (compute);
    assert(prefixes(seq![0x66u8, 0x2eu8, 0x0fu8, 0x1fu8]) == Some((Pfx { opsize: true, cs: true, ..no_pfx() }, 2nat))) by (compute);
    assert(prefixes(seq![0x64u8, 0x48u8, 0x8bu8]) == Some((Pfx { fs: true, rex: Some(0x48u8), ..no_pfx() }, 2nat))) by (compute);
    assert(prefixes(seq![0xf0u8, 0xffu8]) == Some((Pfx { lock: true, ..no_pfx() }, 1nat))) by (compute);
    assert(prefixes(seq![0x48u8, 0x66u8, 0x8bu8]) is None) by (compute);
    assert(imm(seq![0xffu8], 0, Width::W1) == Some((-1i64, 1nat))) by (compute);
    assert(imm(seq![0x00u8, 0x80u8], 0, Width::W2) == Some((-0x8000i64, 2nat))) by (compute);
    assert(imm(seq![0x78u8, 0x56u8, 0x34u8, 0x12u8], 0, Width::W4) == Some((0x12345678i64, 4nat))) by (compute);
    assert(imm(seq![0x01u8, 0, 0, 0, 0, 0, 0, 0x80u8], 0, Width::W8) == Some((-0x7fff_ffff_ffff_ffffi64, 8nat))) by (compute);
    assert(imm(seq![0x01u8, 0x02u8], 0, Width::W4) is None) by (compute);
}

} // verus!
