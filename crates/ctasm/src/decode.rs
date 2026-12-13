//! Decoding (docs/design/ct-asm.md §5.2, CTASM-R2). `encodes(i, bs)` holds when `bs` is an encoding of `i` per the
//! Intel SDM Vol. 2 opcode tables, written forward one table row per clause and split by opcode group (the
//! decoder tasks). It is the trusted spec (premise v); the exec `decode` is verified against it, and
//! `lemma_unambiguous` (proved in the decoder task) makes the relation a function on the subset.
use crate::decode_alu::*;
use crate::decode_ctl::*;
use crate::decode_arith::*;
use crate::decode_fam::*;
use crate::decode_flag::*;
use crate::decode_mov::*;
use crate::decode_shift::*;
use crate::decode_sse::*;
use crate::decode_str::*;
use crate::decode_core::*;
use crate::decode_ops::*;
use crate::isa::*;
use vstd::prelude::*;

verus! {

/// The longest x86 instruction (SDM Vol. 2 §2.1.1).
pub const MAX_LEN: usize = 15;

/// ALU rows: 00-3D (op r/m,r / r,r/m / al|eax,imm), 80/81/83 /0-/7, 84/85, A8/A9.
pub open spec fn encodes_alu(i: Instr, bs: Seq<u8>) -> bool { crate::decode_alu::encodes_alu(i, bs) }

/// Moves: 88/89/8A/8B, 8D (lea), B0-BF, C6/C7 /0, 0F B6/B7/BE/BF, 87/90+r (xchg).
pub open spec fn encodes_mov(i: Instr, bs: Seq<u8>) -> bool { crate::decode_mov::encodes_mov(i, bs) }

/// Control: 50-5F, FF /6, 8F /0, E8, E9, EB, 70-7F, 0F 80-8F, FF /2 /4, C3, 0F 0B, 90, 0F 1F /0 (with 66/2E padding
/// prefixes).
pub open spec fn encodes_ctl(i: Instr, bs: Seq<u8>) -> bool { crate::decode_ctl::encodes_ctl(i, bs) }

/// Shifts and rotates: C0/C1/D0/D1/D2/D3 /0-/7, 0F A4/A5/AC/AD.
pub open spec fn encodes_shift(i: Instr, bs: Seq<u8>) -> bool { crate::decode_shift::enc_shift(i, bs) }

/// F6/F7 /0 /2-/7, FE/FF /0 /1, 0F AF, 69, 6B, 0F C8+r.
pub open spec fn encodes_arith(i: Instr, bs: Seq<u8>) -> bool { crate::decode_arith::enc_arith(i, bs) }

/// Flag readers and bit tests: 0F 40-4F, 0F 90-9F, 0F A3/AB/B3/BB, 0F BA /4-/7.
pub open spec fn encodes_flag(i: Instr, bs: Seq<u8>) -> bool { crate::decode_flag::enc_flag(i, bs) }

/// SSE2 rows of the census (0F 10/11/28/29/57/6E/6F/7E/7F/D6/D7/C4/60-74/DB/DF/EB/EF/FC/D4, 66/F2/F3 forms).
pub open spec fn encodes_sse(i: Instr, bs: Seq<u8>) -> bool { crate::decode_sse::enc_sse(i, bs) }

/// String forms: F3 A4, F3 REX.W A5, F3 AA, F3 REX.W AB.
pub open spec fn encodes_str(i: Instr, bs: Seq<u8>) -> bool { crate::decode_str::enc_str(i, bs) }

/// `bs` (1 to 15 bytes) encodes `i`, where `bs` starts at address `at` (direct targets and RIP-relative operands
/// are resolved against `at + bs.len()`).
pub open spec fn encodes(i: Instr, at: u64, bs: Seq<u8>) -> bool {
    &&& 1 <= bs.len() <= MAX_LEN
    &&& at + bs.len() <= u64::MAX
    &&& {
        let rel = rebase(i, (at + bs.len()) as u64);
        encodes_alu(rel, bs) || encodes_mov(rel, bs) || encodes_ctl(rel, bs) || encodes_shift(rel, bs)
            || encodes_arith(rel, bs) || encodes_flag(rel, bs) || encodes_sse(rel, bs) || encodes_str(rel, bs)
    }
}

/// `i` with its direct targets made relative to `next` (two's complement), the form the group specs read: the
/// AST stores absolute targets, the encodings relative displacements.
pub open spec fn rebase(i: Instr, next: u64) -> Instr {
    match i {
        Instr::Call { t: Target::Direct(a) } => Instr::Call { t: Target::Direct(sub64(a, next)) },
        Instr::Jmp { t: Target::Direct(a) } => Instr::Jmp { t: Target::Direct(sub64(a, next)) },
        Instr::Jcc { c, t } => Instr::Jcc { c, t: sub64(t, next) },
        _ => i,
    }
}

pub open spec fn sub64(a: u64, b: u64) -> u64 { ((a as int - b as int) % 0x1_0000_0000_0000_0000) as u64 }

/// `i` (relative form) is an encoding of `bs` in some group: the body of `encodes` before `rebase`.
pub open spec fn encodes_rel(i: Instr, bs: Seq<u8>) -> bool {
    encodes_alu(i, bs) || encodes_mov(i, bs) || encodes_ctl(i, bs) || encodes_shift(i, bs) || encodes_arith(i, bs)
        || encodes_flag(i, bs) || encodes_sse(i, bs) || encodes_str(i, bs)
}

/// The last step of every group: the instruction `i` (relative form) of length `l` at `code[at..]` becomes the
/// absolute `Instr` against the next address, or is refused if it is longer than 15 bytes or wraps the address space.
fn finish(code: &[u8], base: u64, at: usize, i: Instr, l: usize) -> (r: Option<(Instr, usize)>)
    requires
        at + l <= code@.len(),
        1 <= l,
        encodes_rel(i, code@.subrange(at as int, (at + l) as int)),
    ensures
        r matches Some((j, n)) ==> at + n <= code@.len() && base + at <= u64::MAX
            && encodes(j, (base + at) as u64, code@.subrange(at as int, at + n)),
{
    if l > 15 || base as u128 + at as u128 + l as u128 > u64::MAX as u128 {
        return None;
    }
    let next = (base + at as u64 + l as u64) as u64;
    let j = unrebase_x(i, next);
    proof { lemma_unrebase(i, next); }
    Some((j, l))
}

/// `finish` for the groups whose exec decoder already ensures the encoding at the absolute next address (D2's `decode_G`):
/// the instruction `i` is returned as is, if it is 1 to 15 bytes.
fn finish_abs(code: &[u8], base: u64, at: usize, i: Instr, l: usize) -> (r: Option<(Instr, usize)>)
    requires
        at + l <= code@.len(),
        base + at + l <= u64::MAX,
        encodes_rel(rebase(i, (base + at + l) as u64), code@.subrange(at as int, (at + l) as int)),
    ensures
        r matches Some((j, n)) ==> at + n <= code@.len() && base + at <= u64::MAX
            && encodes(j, (base + at) as u64, code@.subrange(at as int, at + n)),
{
    if l < 1 || l > 15 {
        return None;
    }
    proof { assert((((base + at) as u64 + l) as u64) == ((base + at + l) as u64)); }
    Some((i, l))
}

/// The `alu` group on the window `s = code[at..]`.
fn try_alu(code: &[u8], base: u64, at: usize, s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires at < code@.len(), s@ == code@.subrange(at as int, code@.len() as int), prefixes(s@) == Some((p, n as nat)),
    ensures
        r matches Some((i, n)) ==> at + n <= code@.len() && base + at <= u64::MAX
            && encodes(i, (base + at) as u64, code@.subrange(at as int, at + n)),
{
    let len = s.len();
    if let Some((i, l)) = decode_alu(s, p, n) {
        proof {
            lemma_dec_alu_sub(s@, s@.len(), p, n as nat);
            lemma_win_alu(s@, i, p, n as nat, l as nat);
            assert(code@.subrange(at as int, (at + l) as int) =~= s@.subrange(0, l as int));
        }
        return finish(code, base, at, i, l);
    }
    None
}

/// The `mov` group on the window `s = code[at..]`.
fn try_mov(code: &[u8], base: u64, at: usize, s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires at < code@.len(), s@ == code@.subrange(at as int, code@.len() as int), prefixes(s@) == Some((p, n as nat)),
    ensures
        r matches Some((i, n)) ==> at + n <= code@.len() && base + at <= u64::MAX
            && encodes(i, (base + at) as u64, code@.subrange(at as int, at + n)),
{
    let len = s.len();
    if let Some((i, l)) = decode_mov(s, p, n) {
        proof {
            lemma_dec_mov_sub(s@, s@.len(), p, n as nat);
            lemma_win_mov(s@, i, p, n as nat, l as nat);
            assert(code@.subrange(at as int, (at + l) as int) =~= s@.subrange(0, l as int));
        }
        return finish(code, base, at, i, l);
    }
    None
}

/// The `ctl` group on the window `s = code[at..]`.
fn try_ctl(code: &[u8], base: u64, at: usize, s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires at < code@.len(), s@ == code@.subrange(at as int, code@.len() as int), prefixes(s@) == Some((p, n as nat)),
    ensures
        r matches Some((i, n)) ==> at + n <= code@.len() && base + at <= u64::MAX
            && encodes(i, (base + at) as u64, code@.subrange(at as int, at + n)),
{
    let len = s.len();
    if let Some((i, l)) = decode_ctl(s, p, n) {
        proof {
            lemma_dec_ctl_sub(s@, s@.len(), p, n as nat);
            lemma_win_ctl(s@, i, p, n as nat, l as nat);
            assert(code@.subrange(at as int, (at + l) as int) =~= s@.subrange(0, l as int));
        }
        return finish(code, base, at, i, l);
    }
    None
}

/// The groups A4 and A5 wrote (`decode_G(code, base, at, p, op_at)`).
fn try_code(code: &[u8], base: u64, at: usize, p: Pfx, op_at: usize) -> (r: Option<(Instr, usize)>)
    requires
        at <= op_at <= code@.len(),
        prefixes(code@.subrange(at as int, code@.len() as int)) == Some((p, (op_at - at) as nat)),
    ensures
        r matches Some((i, n)) ==> at + n <= code@.len() && base + at <= u64::MAX
            && encodes(i, (base + at) as u64, code@.subrange(at as int, at + n)),
{
    if let Some((i, l)) = decode_shift(code, base, at, p, op_at) { return finish_abs(code, base, at, i, l); }
    if let Some((i, l)) = decode_arith(code, base, at, p, op_at) { return finish_abs(code, base, at, i, l); }
    if let Some((i, l)) = decode_flag(code, base, at, p, op_at) { return finish_abs(code, base, at, i, l); }
    if let Some((i, l)) = decode_sse(code, base, at, p, op_at) { return finish_abs(code, base, at, i, l); }
    if let Some((i, l)) = decode_str(code, base, at, p, op_at) { return finish_abs(code, base, at, i, l); }
    None
}

/// Decode the instruction at `code[at..]`, `code` being the bytes from address `base`.
pub fn decode(code: &[u8], base: u64, at: usize) -> (r: Option<(Instr, usize)>)
    ensures
        r matches Some((i, n)) ==> at + n <= code@.len() && base + at <= u64::MAX
            && encodes(i, (base + at) as u64, code@.subrange(at as int, at + n)),
{
    if at >= code.len() {
        return None;
    }
    let s = vstd::slice::slice_subrange(code, at, code.len());
    proof {
        assert(s@.subrange(0, s@.len() as int) =~= s@);
        lemma_prefixes_bound(s@);
    }
    let (p, n) = match prefixes_x(s, 0) { Some(v) => v, None => return None };
    if let Some(r) = try_alu(code, base, at, s, p, n) { return Some(r); }
    if let Some(r) = try_mov(code, base, at, s, p, n) { return Some(r); }
    if let Some(r) = try_ctl(code, base, at, s, p, n) { return Some(r); }
    try_code(code, base, at, p, at + n)
}

/// Two encodings of the same bytes (one a prefix of the other) are the same instruction and length: the groups are
/// disjoint by opcode family (`decode_fam`), and each group is unambiguous.
pub proof fn lemma_unambiguous(i1: Instr, i2: Instr, at: u64, b1: Seq<u8>, b2: Seq<u8>)
    requires
        encodes(i1, at, b1),
        encodes(i2, at, b2),
        b1.len() <= b2.len(),
        b1 == b2.subrange(0, b1.len() as int),
    ensures i1 == i2 && b1 == b2,
{
    let r1 = rebase(i1, (at + b1.len()) as u64);
    let r2 = rebase(i2, (at + b2.len()) as u64);
    lemma_encodes_fam(r1, b1);
    lemma_encodes_fam(r2, b2);
    let g = fam(b1);
    assert(g < 8);
    lemma_fam_ext(b1, b2);
    if g == 0 { lemma_unambiguous_alu(i1, i2, at, b1, b2); }
    else if g == 1 { lemma_unambiguous_mov(i1, i2, at, b1, b2); }
    else if g == 2 { lemma_unambiguous_ctl(i1, i2, at, b1, b2); }
    else if g == 3 { lemma_unambiguous_shift(i1, i2, at, b1, b2); }
    else if g == 4 { lemma_unambiguous_arith(i1, i2, at, b1, b2); }
    else if g == 5 { lemma_unambiguous_flag(i1, i2, at, b1, b2); }
    else if g == 6 { lemma_unambiguous_sse(i1, i2, at, b1, b2); }
    else { lemma_unambiguous_str(i1, i2, at, b1, b2); }
}

} // verus!
