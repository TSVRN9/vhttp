//! Decoding (docs/design/ct-asm.md §5.2, CTASM-R2). `encodes(i, bs)` holds when `bs` is an encoding of `i` per the
//! Intel SDM Vol. 2 opcode tables, written forward one table row per clause and split by opcode group (the
//! decoder tasks). It is the trusted spec (premise v); the exec `decode` is verified against it, and
//! `lemma_unambiguous` (proved in the decoder task) makes the relation a function on the subset.
use crate::isa::*;
use vstd::prelude::*;

verus! {

/// The longest x86 instruction (SDM Vol. 2 §2.1.1).
pub const MAX_LEN: usize = 15;

/// ALU rows: 00-3D (op r/m,r / r,r/m / al|eax,imm), 80/81/83 /0-/7, 84/85, A8/A9.
// SC-STUB: sc-ct-asm
pub open spec fn encodes_alu(i: Instr, bs: Seq<u8>) -> bool { false }

/// Moves: 88/89/8A/8B, 8D (lea), B0-BF, C6/C7 /0, 0F B6/B7/BE/BF, 87/90+r (xchg).
// SC-STUB: sc-ct-asm
pub open spec fn encodes_mov(i: Instr, bs: Seq<u8>) -> bool { false }

/// Control: 50-5F, FF /6, 8F /0, E8, E9, EB, 70-7F, 0F 80-8F, FF /2 /4, C3, 0F 0B, 90, 0F 1F /0 (with 66/2E padding
/// prefixes).
// SC-STUB: sc-ct-asm
pub open spec fn encodes_ctl(i: Instr, bs: Seq<u8>) -> bool { false }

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

/// Decode the instruction at `code[at..]`, `code` being the bytes from address `base`.
// SC-STUB: sc-ct-asm
pub fn decode(code: &[u8], base: u64, at: usize) -> (r: Option<(Instr, usize)>)
    ensures
        r matches Some((i, n)) ==> at + n <= code@.len() && base + at <= u64::MAX
            && encodes(i, (base + at) as u64, code@.subrange(at as int, at + n)),
{
    None
}

} // verus!
