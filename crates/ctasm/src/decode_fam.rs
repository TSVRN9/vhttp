//! Cross-group disjointness (docs/design/ct-asm.md §5.2): the opcode family of an instruction's bytes, a total function
//! of the bytes read up to the second opcode byte (and the /digit of FF). Each group's `dec_G_at` succeeds only on
//! its own family, so no byte string is encoded by two groups. Families: 0 alu, 1 mov, 2 ctl, 3 shift, 4 arith,
//! 5 flag, 6 sse, 7 str; 8 none; 9 the bytes the family needs are missing (a short buffer).
use crate::decode::*;
use crate::decode_alu::*;
use crate::decode_arith::*;
use crate::decode_core::*;
use crate::decode_ctl::*;
use crate::decode_flag::*;
use crate::decode_mov::*;
use crate::decode_ops::*;
use crate::decode_shift::*;
use crate::decode_sse::*;
use crate::decode_str::*;
use crate::isa::*;
use vstd::prelude::*;

verus! {

/// The 0F-map opcodes of the SSE rows (`decode_sse::sse_tab` for every mandatory prefix, and 71-73).
pub open spec fn sse_op(o: u8) -> bool {
    o == 0x10 || o == 0x11 || o == 0x28 || o == 0x29 || o == 0x57 || o == 0x6e || o == 0x6f || o == 0x7e || o == 0x7f
        || o == 0xd6 || o == 0xd7 || o == 0xc4 || o == 0x60 || o == 0x61 || o == 0x62 || o == 0x64 || o == 0x67
        || o == 0x68 || o == 0x6a || o == 0x6c || o == 0x70 || o == 0x74 || o == 0x76 || o == 0x71 || o == 0x72 || o == 0x73
        || o == 0xdb || o == 0xdf || o == 0xeb || o == 0xef || o == 0xfc || o == 0xd4
}

/// The family of the instruction whose opcode is at `bs[n]`, after prefixes `p`.
pub open spec fn fam_at(bs: Seq<u8>, p: Pfx, n: nat) -> u8 {
    if n >= bs.len() {
        9
    } else {
        let o = bs[n as int];
        if o == 0x0f {
            if n + 1 >= bs.len() {
                9
            } else {
                let o2 = bs[(n + 1) as int];
                if o2 == 0xb6 || o2 == 0xb7 || o2 == 0xbe || o2 == 0xbf {
                    1
                } else if (0x80 <= o2 && o2 <= 0x8f) || o2 == 0x0b || o2 == 0x1f {
                    2
                } else if o2 == 0xa4 || o2 == 0xa5 || o2 == 0xac || o2 == 0xad {
                    3
                } else if o2 == 0xaf || (0xc8 <= o2 && o2 <= 0xcf) {
                    4
                } else if (0x40 <= o2 && o2 <= 0x4f) || (0x90 <= o2 && o2 <= 0x9f) || o2 == 0xa3 || o2 == 0xab
                    || o2 == 0xb3 || o2 == 0xbb || o2 == 0xba {
                    5
                } else if sse_op(o2) {
                    6
                } else {
                    8
                }
            }
        } else if o == 0xff {
            if n + 1 >= bs.len() {
                9
            } else {
                let d = (bs[(n + 1) as int] >> 3u8) & 7u8;
                if d <= 1 { 4 } else if d == 2 || d == 4 || d == 6 { 2 } else { 8 }
            }
        } else if (o < 0x40 && (o & 7u8) < 6) || o == 0x80 || o == 0x81 || o == 0x83 || o == 0x84 || o == 0x85
            || o == 0xa8 || o == 0xa9 {
            0
        } else if o == 0x86 || o == 0x87 || (0x88 <= o && o <= 0x8b) || o == 0x8d || (0xb0 <= o && o <= 0xbf)
            || o == 0xc6 || o == 0xc7 || (0x91 <= o && o <= 0x97) || (o == 0x90 && rex_bit(p, 0) == 1) {
            1
        } else if (0x50 <= o && o <= 0x5f) || (0x70 <= o && o <= 0x7f) || o == 0xe8 || o == 0xe9 || o == 0xeb
            || o == 0xc3 || o == 0x8f || o == 0x68 || (o == 0x90 && rex_bit(p, 0) == 0) {
            2
        } else if o == 0xc0 || o == 0xc1 || (0xd0 <= o && o <= 0xd3) {
            3
        } else if o == 0xf6 || o == 0xf7 || o == 0xfe || o == 0x69 || o == 0x6b {
            4
        } else if o == 0xa4 || o == 0xa5 || o == 0xaa || o == 0xab {
            7
        } else {
            8
        }
    }
}

pub open spec fn fam(bs: Seq<u8>) -> u8 {
    match prefixes(bs) {
        Some((p, n)) => fam_at(bs, p, n),
        None => 8,
    }
}

/// The reg field of a ModRM, without REX.R, is the raw /digit (CTASM-A0-R3).
proof fn lemma_digit(bs: Seq<u8>, at: nat, p: Pfx)
    ensures modrm(bs, at, p) matches Some((reg, _, _)) ==> reg % 8 == (bs[at as int] >> 3u8) & 7u8,
{
    if at < bs.len() {
        let m = bs[at as int];
        let r = rex_bit(p, 2);
        assert(r <= 1u8) by { lemma_rex_bit_le1(p, 2); }
        assert((((m >> 3u8) & 7u8) | (r << 3u8)) % 8 == (m >> 3u8) & 7u8) by (bit_vector)
            requires r <= 1u8;
    }
}

proof fn lemma_rex_bit_le1(p: Pfx, k: u8)
    ensures rex_bit(p, k) <= 1u8,
{
    if p.rex is Some {
        let r = p.rex.unwrap();
        assert(((r >> k) & 1u8) <= 1u8) by (bit_vector);
    }
}

pub proof fn lemma_alu_fam(bs: Seq<u8>, p: Pfx, n: nat)
    ensures dec_alu(bs, p, n) is Some ==> fam_at(bs, p, n) == 0,
{
    if n < bs.len() {
        let o = bs[n as int];
        assert(o == 0x0fu8 ==> (o & 7u8) == 7u8) by (bit_vector);
    }
}

pub proof fn lemma_mov_fam(bs: Seq<u8>, p: Pfx, n: nat)
    ensures dec_mov(bs, p, n) is Some ==> fam_at(bs, p, n) == 1,
{
}

pub proof fn lemma_ctl_fam(bs: Seq<u8>, p: Pfx, n: nat)
    ensures dec_ctl(bs, p, n) is Some ==> fam_at(bs, p, n) == 2,
{
    if n < bs.len() && bs[n as int] == 0xff {
        lemma_digit(bs, n + 1, p);
    }
}

pub proof fn lemma_shift_fam(bs: Seq<u8>, p: Pfx, n: nat)
    ensures dec_shift_at(bs, p, n) is Some ==> fam_at(bs, p, n) == 3,
{
}

pub proof fn lemma_arith_fam(bs: Seq<u8>, p: Pfx, n: nat)
    ensures dec_arith_at(bs, p, n) is Some ==> fam_at(bs, p, n) == 4,
{
    if n < bs.len() && bs[n as int] == 0xff {
        lemma_digit(bs, n + 1, p);
    }
}

pub proof fn lemma_flag_fam(bs: Seq<u8>, p: Pfx, n: nat)
    ensures dec_flag_at(bs, p, n) is Some ==> fam_at(bs, p, n) == 5,
{
}

pub proof fn lemma_sse_fam(bs: Seq<u8>, p: Pfx, n: nat)
    ensures dec_sse_at(bs, p, n) is Some ==> fam_at(bs, p, n) == 6,
{
}

pub proof fn lemma_str_fam(bs: Seq<u8>, p: Pfx, n: nat)
    ensures dec_str_at(bs, p, n) is Some ==> fam_at(bs, p, n) == 7,
{
}

/// Each group's `encodes_G` fixes the family of the bytes.
pub proof fn lemma_encodes_fam(i: Instr, bs: Seq<u8>)
    ensures
        crate::decode::encodes_alu(i, bs) ==> fam(bs) == 0,
        crate::decode::encodes_mov(i, bs) ==> fam(bs) == 1,
        crate::decode::encodes_ctl(i, bs) ==> fam(bs) == 2,
        encodes_shift(i, bs) ==> fam(bs) == 3,
        encodes_arith(i, bs) ==> fam(bs) == 4,
        encodes_flag(i, bs) ==> fam(bs) == 5,
        encodes_sse(i, bs) ==> fam(bs) == 6,
        encodes_str(i, bs) ==> fam(bs) == 7,
{
    if let Some((p, n)) = prefixes(bs) {
        lemma_alu_fam(bs, p, n);
        lemma_mov_fam(bs, p, n);
        lemma_ctl_fam(bs, p, n);
        lemma_shift_fam(bs, p, n);
        lemma_arith_fam(bs, p, n);
        lemma_flag_fam(bs, p, n);
        lemma_sse_fam(bs, p, n);
        lemma_str_fam(bs, p, n);
    }
}

/// A buffer that is a prefix of another with a settled family (not 8 or 9... any family below 8) has the same family.
pub proof fn lemma_fam_ext(b1: Seq<u8>, b2: Seq<u8>)
    requires b1.len() <= b2.len(), b1 == b2.subrange(0, b1.len() as int), fam(b1) < 8,
    ensures fam(b2) == fam(b1),
{
    lemma_prefixes_unique(b1, b2);
    let (p, n) = prefixes(b1).unwrap();
    lemma_prefixes_bound(b1);
    assert(forall|k: int| 0 <= k < b1.len() ==> b1[k] == b2[k]);
}

} // verus!
