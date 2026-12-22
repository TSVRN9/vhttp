//! Instruction group `sse`, the register values: what each row of `isa::Sse` computes on 128-bit operands (SDM Vol. 2,
//! the page of each mnemonic). A packed result is `pack` of a lane function; the exec twins are in `grp_sse_lane`.
//! Specs from phase ctasm's sem_sse.
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma2_to64, lemma_pow2_adds, lemma_pow2_pos, pow2};
use vstd::prelude::*;

verus! {

/// Lane `k` of width `bw` bits of `x`.
pub open spec fn lane(x: u128, bw: nat, k: nat) -> nat { (x as nat / pow2(bw * k)) % pow2(bw) }

/// The value whose lane `j < n` of width `bw` is `f(j)` (reduced modulo the lane).
pub open spec fn pack(bw: nat, n: nat, f: spec_fn(nat) -> nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else { pack(bw, (n - 1) as nat, f) + (f((n - 1) as nat) % pow2(bw)) * pow2((bw * (n - 1)) as nat) }
}

/// The two's-complement reading of a `bw`-bit lane.
pub open spec fn sxn(bw: nat, x: nat) -> int { if x < pow2((bw - 1) as nat) { x as int } else { x as int - pow2(bw) as int } }

/// Signed word to unsigned byte with saturation (SDM Vol. 2 "PACKUSWB—Pack With Unsigned Saturation").
pub open spec fn usat8(v: int) -> nat { if v < 0 { 0 } else if v > 255 { 255 } else { v as nat } }

/// A 2-bit field `j` of `imm` (PSHUFD, PSHUFLW, PSHUFHW selectors).
pub open spec fn sel(imm: u8, j: nat) -> nat { (imm as nat / pow2(2 * j)) % 4 }

/// Lane `j` of an interleave of the low (or high) halves of `d` and `s`, `d` first (SDM Vol. 2
/// "PUNPCKLBW/PUNPCKLWD/PUNPCKLDQ/PUNPCKLQDQ—Unpack Low Data" and "PUNPCKHBW/.../PUNPCKHQDQ—Unpack High Data").
pub open spec fn unpack_lane(hi: bool, bw: nat, d: u128, s: u128, j: nat) -> nat {
    let k = j / 2 + if hi { (128nat / bw) / 2 } else { 0 };
    if j % 2 == 0 { lane(d, bw, k) } else { lane(s, bw, k) }
}

/// The lane width of the result of a packed row; `None` for the bitwise rows and the rows `exec_sse` handles itself.
pub open spec fn lane_bw(op: Sse) -> Option<nat> {
    match op {
        Sse::Punpcklbw | Sse::Punpckhbw | Sse::Pcmpeqb | Sse::Pcmpgtb | Sse::Packuswb | Sse::Paddb | Sse::Pminub
            | Sse::Pmaxub => Some(8),
        Sse::Punpcklwd | Sse::Punpckhwd | Sse::Pshuflw | Sse::Pshufhw => Some(16),
        Sse::Punpckldq | Sse::Punpckhdq | Sse::Pcmpeqd | Sse::Pcmpgtd | Sse::Pshufd | Sse::Paddd | Sse::Psubd => Some(32),
        Sse::Punpcklqdq | Sse::Punpckhqdq | Sse::Movlhps | Sse::Paddq | Sse::Pmuludq => Some(64),
        _ => None,
    }
}

/// Lane `j` (of width `lane_bw(op)`) of a packed row's result, before reduction modulo the lane.
pub open spec fn lane_res(op: Sse, d: u128, s: u128, imm: u8, j: nat) -> nat {
    match op {
        Sse::Punpcklbw => unpack_lane(false, 8, d, s, j),
        Sse::Punpcklwd => unpack_lane(false, 16, d, s, j),
        Sse::Punpckldq => unpack_lane(false, 32, d, s, j),
        // SDM Vol. 2 "MOVLHPS—Move Packed Single Precision Floating-Point Values Low to High": the low quadword of `d`
        // stays, the source's low quadword goes above it, which is PUNPCKLQDQ's interleave
        Sse::Punpcklqdq | Sse::Movlhps => unpack_lane(false, 64, d, s, j),
        Sse::Punpckhbw => unpack_lane(true, 8, d, s, j),
        Sse::Punpckhwd => unpack_lane(true, 16, d, s, j),
        Sse::Punpckhdq => unpack_lane(true, 32, d, s, j),
        Sse::Punpckhqdq => unpack_lane(true, 64, d, s, j),
        // "PCMPEQB/PCMPEQW/PCMPEQD—Compare Packed Data for Equal"
        Sse::Pcmpeqb => if lane(d, 8, j) == lane(s, 8, j) { 255 } else { 0 },
        Sse::Pcmpeqd => if lane(d, 32, j) == lane(s, 32, j) { 0xffff_ffff } else { 0 },
        // "PCMPGTB/PCMPGTW/PCMPGTD—Compare Packed Signed Integers for Greater Than"
        Sse::Pcmpgtb => if sxn(8, lane(d, 8, j)) > sxn(8, lane(s, 8, j)) { 255 } else { 0 },
        Sse::Pcmpgtd => if sxn(32, lane(d, 32, j)) > sxn(32, lane(s, 32, j)) { 0xffff_ffff } else { 0 },
        // "PACKUSWB—Pack With Unsigned Saturation": the destination's eight words, then the source's
        Sse::Packuswb => if j < 8 { usat8(sxn(16, lane(d, 16, j))) } else { usat8(sxn(16, lane(s, 16, (j - 8) as nat))) },
        // "PADDB/PADDW/PADDD/PADDQ—Add Packed Integers": the carry out of a lane is dropped
        Sse::Paddb => lane(d, 8, j) + lane(s, 8, j),
        Sse::Paddd => lane(d, 32, j) + lane(s, 32, j),
        Sse::Paddq => lane(d, 64, j) + lane(s, 64, j),
        // "PSUBB/PSUBW/PSUBD—Subtract Packed Integers": the difference modulo 2^32
        Sse::Psubd => (lane(d, 32, j) + 0x1_0000_0000 - lane(s, 32, j)) as nat,
        // "PMULUDQ—Multiply Packed Unsigned Doubleword Integers": dwords 0 and 2 of each, to two quadwords
        Sse::Pmuludq => lane(d, 32, 2 * j) * lane(s, 32, 2 * j),
        // "PMINUB/PMINUW—Minimum of Packed Unsigned Integers", "PMAXUB/PMAXUW—Maximum of Packed Unsigned Integers"
        Sse::Pminub => if lane(d, 8, j) <= lane(s, 8, j) { lane(d, 8, j) } else { lane(s, 8, j) },
        Sse::Pmaxub => if lane(d, 8, j) >= lane(s, 8, j) { lane(d, 8, j) } else { lane(s, 8, j) },
        // "PSHUFD—Shuffle Packed Doublewords", "PSHUFLW—Shuffle Packed Low Words", "PSHUFHW—Shuffle Packed High Words"
        Sse::Pshufd => lane(s, 32, sel(imm, j)),
        Sse::Pshuflw => if j < 4 { lane(s, 16, sel(imm, j)) } else { lane(s, 16, j) },
        Sse::Pshufhw => if j >= 4 { lane(s, 16, 4 + sel(imm, (j - 4) as nat)) } else { lane(s, 16, j) },
        _ => 0,
    }
}

pub open spec fn res_fn(op: Sse, d: u128, s: u128, imm: u8) -> spec_fn(nat) -> nat { |j: nat| lane_res(op, d, s, imm, j) }

/// The 128-bit register-register result of `op` on destination `d`, source `s` and `imm`; `None` for the moves and masks,
/// which `exec_sse` handles.
pub open spec fn sse_val(op: Sse, d: u128, s: u128, imm: u8) -> Option<u128> {
    match op {
        // "PXOR—Logical Exclusive OR", "XORPS—Bitwise Logical XOR of Packed Single Precision Floating-Point Values",
        // "XORPD—Bitwise Logical XOR of Packed Double Precision Floating-Point Values"
        Sse::Pxor | Sse::Xorps | Sse::Xorpd => Some(d ^ s),
        // "PAND—Logical AND", "PANDN—Logical AND NOT", "POR—Bitwise Logical OR"
        Sse::Pand => Some(d & s),
        Sse::Pandn => Some((!d) & s),
        Sse::Por => Some(d | s),
        _ => match lane_bw(op) {
            Some(bw) => Some(pack(bw, 128nat / bw, res_fn(op, d, s, imm)) as u128),
            None => None,
        },
    }
}

/// Lane `j` of a sign mask: bit `bw - 1` of lane `j` of `x`.
pub open spec fn msk_fn(x: u128, bw: nat) -> spec_fn(nat) -> nat {
    |j: nat| if lane(x, bw, j) >= pow2((bw - 1) as nat) { 1 } else { 0 }
}

/// The sign bits of the `n` lanes of width `bw` of `x`, bit `j` from lane `j`; the upper bits are zero (SDM Vol. 2
/// "PMOVMSKB—Move Byte Mask", "MOVMSKPS—Extract Packed Single Precision Floating-Point Sign Mask").
pub open spec fn msk(x: u128, bw: nat, n: nat) -> nat { pack(1, n, msk_fn(x, bw)) }

/// Lane `j` of a lane shift of `d` by `c`.
pub open spec fn ps_lane(k: PsKind, d: u128, c: nat, j: nat) -> nat {
    match k {
        PsKind::Sll(b) => lane(d, b as nat * 8, j) * pow2(c),
        PsKind::Srl(b) => lane(d, b as nat * 8, j) / pow2(c),
        PsKind::Sra(b) => {
            let bw = b as nat * 8;
            let m: nat = if c < bw { c } else { (bw - 1) as nat };
            ((sxn(bw, lane(d, bw, j)) / pow2(m) as int) % pow2(bw) as int) as nat
        },
        _ => 0,
    }
}

pub open spec fn ps_fn(k: PsKind, d: u128, c: nat) -> spec_fn(nat) -> nat { |j: nat| ps_lane(k, d, c, j) }

/// The shifts by immediate (SDM Vol. 2 "PSLLW/PSLLD/PSLLQ—Shift Packed Data Left Logical", "PSRLW/PSRLD/PSRLQ—Shift
/// Packed Data Right Logical", "PSRAW/PSRAD/PSRAQ—Shift Packed Data Right Arithmetic": a count above the lane width
/// zeroes, or for PSRA sign-fills; "PSLLDQ—Shift Double Quadword Left Logical", "PSRLDQ—Shift Double Quadword Right
/// Logical": `c` counts bytes, a count above 15 zeroes). `None` for a lane width the row has not.
pub open spec fn ps_val(k: PsKind, d: u128, c: nat) -> Option<u128> {
    match k {
        PsKind::Sll(b) => if b == 2 || b == 4 || b == 8 {
            Some(pack(b as nat * 8, 128nat / (b as nat * 8), ps_fn(k, d, c)) as u128)
        } else { None },
        PsKind::Srl(b) => if b == 2 || b == 4 || b == 8 {
            Some(pack(b as nat * 8, 128nat / (b as nat * 8), ps_fn(k, d, c)) as u128)
        } else { None },
        PsKind::Sra(b) => if b == 2 || b == 4 {
            Some(pack(b as nat * 8, 128nat / (b as nat * 8), ps_fn(k, d, c)) as u128)
        } else { None },
        PsKind::Slldq => Some(((d as nat * pow2(8 * c)) % pow2(128)) as u128),
        PsKind::Srldq => Some((d as nat / pow2(8 * c)) as u128),
    }
}

// ---- lemmas ----

pub proof fn lemma_pow2_128()
    ensures pow2(64) == 0x1_0000_0000_0000_0000, pow2(128) == 0x1_0000_0000_0000_0000 * 0x1_0000_0000_0000_0000,
{
    lemma2_to64();
    lemma_pow2_adds(64, 64);
}

/// `pack` reads `f` below `n` only, and modulo the lane.
pub proof fn lemma_pack_ext(bw: nat, n: nat, f: spec_fn(nat) -> nat, g: spec_fn(nat) -> nat)
    requires forall|j: nat| j < n ==> #[trigger] f(j) % pow2(bw) == g(j) % pow2(bw),
    ensures pack(bw, n, f) == pack(bw, n, g),
    decreases n,
{
    if n > 0 {
        lemma_pack_ext(bw, (n - 1) as nat, f, g);
        assert(f((n - 1) as nat) % pow2(bw) == g((n - 1) as nat) % pow2(bw));
    }
}

pub proof fn lemma_pack_bound(bw: nat, n: nat, f: spec_fn(nat) -> nat)
    ensures pack(bw, n, f) < pow2(bw * n),
    decreases n,
{
    if n == 0 {
        lemma_pow2_pos(bw * n);
    } else {
        let m = (n - 1) as nat;
        lemma_pack_bound(bw, m, f);
        lemma_pow2_pos(bw);
        assert(bw * m + bw == bw * n) by (nonlinear_arith) requires m == n - 1;
        lemma_pow2_adds(bw * m, bw);
        let v = f(m) % pow2(bw);
        let a = pow2(bw * m);
        let b = pow2(bw);
        assert(a + v * a <= a * b) by (nonlinear_arith) requires v < b, a >= 0;
    }
}

// ---- witnesses ----

/// SDM witnesses on concrete 128-bit inputs: the compares, the logic rows, PADDB/PADDQ/PADDD/PSUBD lane wraparound,
/// PMULUDQ on dwords 0 and 2, the unsigned byte min/max, PSHUFD (`imm` 0x1b reverses the dwords), the unpacks, the lane
/// and whole-register shifts, the sign masks.
proof fn witness_sse_lanes()
    ensures
        sse_val(Sse::Pcmpeqb, 0x00112233445566778899aabbccddeeff, 0x00112233445566770099aabbccdd00ff, 0)
            == Some(0xffffffffffffffff00ffffffffff00ffu128),
        sse_val(Sse::Pcmpeqd, 0x00112233445566778899aabbccddeeff, 0x00112233445566770099aabbccddeeff, 0)
            == Some(0xffffffffffffffff00000000ffffffffu128),
        sse_val(Sse::Pxor, 0x0123456789abcdeffedcba9876543210, 0xffffffffffffffff0000000000000000, 0)
            == Some(0xfedcba9876543210fedcba9876543210u128),
        sse_val(Sse::Pandn, 0x0123456789abcdeffedcba9876543210, 0xffffffffffffffff0000000000000000, 0)
            == Some(0xfedcba98765432100000000000000000u128),
        sse_val(Sse::Paddb, 0x80ff, 0x8002, 0) == Some(1u128),
        sse_val(Sse::Paddq, 0xffffffffffffffff0000000000000001, 0x00000000000000020000000000000005, 0)
            == Some(0x00000000000000010000000000000006u128),
        sse_val(Sse::Paddd, 0x00000001ffffffff, 0x0000000100000002, 0) == Some(0x0000000200000001u128),
        sse_val(Sse::Psubd, 0x0000000500000000, 0x0000000300000001, 0) == Some(0x00000002ffffffffu128),
        sse_val(Sse::Pmuludq, 0x00000009ffffffff0000000700000003, 0x00000009ffffffff0000000700000005, 0)
            == Some(0xfffffffe00000001000000000000000fu128),
        sse_val(Sse::Pcmpgtd, 0x00000001, 0xffffffff, 0) == Some(0xffffffffu128),
        sse_val(Sse::Pminub, 0x8001, 0x7f02, 0) == Some(0x7f01u128),
        sse_val(Sse::Pmaxub, 0x8001, 0x7f02, 0) == Some(0x8002u128),
        sse_val(Sse::Pshufd, 0, 0x44444444333333332222222211111111, 0x1b) == Some(0x11111111222222223333333344444444u128),
        sse_val(Sse::Punpcklbw, 0x0f0e0d0c0b0a09080706050403020100, 0xf0f1f2f3f4f5f6f7f8f9fafbfcfdfeff, 0)
            == Some(0xf807f906fa05fb04fc03fd02fe01ff00u128),
        sse_val(Sse::Punpckhwd, 0x00070006000500040000000000000000, 0x00170016001500140000000000000000, 0)
            == Some(0x00170007001600060015000500140004u128),
        sse_val(Sse::Punpckhqdq, 0x00000000000000020000000000000001, 0x00000000000000040000000000000003, 0)
            == Some(0x00000000000000040000000000000002u128),
        sse_val(Sse::Movlhps, 0x00000000000000020000000000000001, 0x00000000000000040000000000000003, 0)
            == Some(0x00000000000000030000000000000001u128),
        ps_val(PsKind::Sll(2), 0x00018000, 1) == Some(0x00020000u128),
        ps_val(PsKind::Sra(2), 0x8000, 20) == Some(0xffffu128),
        ps_val(PsKind::Slldq, 0xff, 1) == Some(0xff00u128),
        ps_val(PsKind::Srldq, 0xff00, 1) == Some(0xffu128),
        msk(0x80000000000000000000000000000081u128, 8, 16) == 0x8001,
        msk(0x80000000000000000000000080000000u128, 32, 4) == 9,
{
    reveal(vstd::arithmetic::power::pow);
    assert(sse_val(Sse::Pcmpeqb, 0x00112233445566778899aabbccddeeff, 0x00112233445566770099aabbccdd00ff, 0)
        == Some(0xffffffffffffffff00ffffffffff00ffu128)) by (compute_only);
    assert(sse_val(Sse::Pcmpeqd, 0x00112233445566778899aabbccddeeff, 0x00112233445566770099aabbccddeeff, 0)
        == Some(0xffffffffffffffff00000000ffffffffu128)) by (compute_only);
    assert(sse_val(Sse::Pxor, 0x0123456789abcdeffedcba9876543210, 0xffffffffffffffff0000000000000000, 0)
        == Some(0xfedcba9876543210fedcba9876543210u128)) by (compute);
    assert(sse_val(Sse::Pandn, 0x0123456789abcdeffedcba9876543210, 0xffffffffffffffff0000000000000000, 0)
        == Some(0xfedcba98765432100000000000000000u128)) by (compute);
    assert(sse_val(Sse::Paddb, 0x80ff, 0x8002, 0) == Some(1u128)) by (compute_only);
    assert(sse_val(Sse::Paddq, 0xffffffffffffffff0000000000000001, 0x00000000000000020000000000000005, 0)
        == Some(0x00000000000000010000000000000006u128)) by (compute_only);
    assert(sse_val(Sse::Paddd, 0x00000001ffffffff, 0x0000000100000002, 0) == Some(0x0000000200000001u128)) by (compute_only);
    assert(sse_val(Sse::Psubd, 0x0000000500000000, 0x0000000300000001, 0) == Some(0x00000002ffffffffu128)) by (compute_only);
    assert(sse_val(Sse::Pmuludq, 0x00000009ffffffff0000000700000003, 0x00000009ffffffff0000000700000005, 0)
        == Some(0xfffffffe00000001000000000000000fu128)) by (compute_only);
    assert(sse_val(Sse::Pcmpgtd, 0x00000001, 0xffffffff, 0) == Some(0xffffffffu128)) by (compute_only);
    assert(sse_val(Sse::Pminub, 0x8001, 0x7f02, 0) == Some(0x7f01u128)) by (compute_only);
    assert(sse_val(Sse::Pmaxub, 0x8001, 0x7f02, 0) == Some(0x8002u128)) by (compute_only);
    assert(sse_val(Sse::Pshufd, 0, 0x44444444333333332222222211111111, 0x1b)
        == Some(0x11111111222222223333333344444444u128)) by (compute_only);
    assert(sse_val(Sse::Punpcklbw, 0x0f0e0d0c0b0a09080706050403020100, 0xf0f1f2f3f4f5f6f7f8f9fafbfcfdfeff, 0)
        == Some(0xf807f906fa05fb04fc03fd02fe01ff00u128)) by (compute_only);
    assert(sse_val(Sse::Punpckhwd, 0x00070006000500040000000000000000, 0x00170016001500140000000000000000, 0)
        == Some(0x00170007001600060015000500140004u128)) by (compute_only);
    assert(sse_val(Sse::Punpckhqdq, 0x00000000000000020000000000000001, 0x00000000000000040000000000000003, 0)
        == Some(0x00000000000000040000000000000002u128)) by (compute_only);
    assert(sse_val(Sse::Movlhps, 0x00000000000000020000000000000001, 0x00000000000000040000000000000003, 0)
        == Some(0x00000000000000030000000000000001u128)) by (compute_only);
    assert(ps_val(PsKind::Sll(2), 0x00018000, 1) == Some(0x00020000u128)) by (compute_only);
    assert(ps_val(PsKind::Sra(2), 0x8000, 20) == Some(0xffffu128)) by (compute_only);
    assert(ps_val(PsKind::Slldq, 0xff, 1) == Some(0xff00u128)) by (compute_only);
    assert(ps_val(PsKind::Srldq, 0xff00, 1) == Some(0xffu128)) by (compute_only);
    assert(msk(0x80000000000000000000000000000081u128, 8, 16) == 0x8001) by (compute_only);
    assert(msk(0x80000000000000000000000080000000u128, 32, 4) == 9) by (compute_only);
}

} // verus!
