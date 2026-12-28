//! QUIC variable-length integers (RFC 9000 §16): an RFC-transcribed decoding, the minimal encoding, a proof
//! that the two are inverse, and the verified parser and writer.
use byteq::budget::{tick, Budget};
use vstd::prelude::*;
verus! {

// =============================================================================
// RFC 9000 transcription
// =============================================================================

//= https://www.rfc-editor.org/rfc/rfc9000#section-16
//# This means that integers are encoded on 1, 2, 4, or 8 bytes and can
//# encode 6-, 14-, 30-, or 62-bit values, respectively.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-16
//# | 11   | 8      | 62          | 0-4611686018427387903 |
/// Largest value a QUIC varint can carry (2^62 - 1).
pub const VARINT_MAX: u64 = 0x3FFF_FFFF_FFFF_FFFF;

//= https://www.rfc-editor.org/rfc/rfc9000#section-16
//# The QUIC variable-length integer encoding reserves the two most
//# significant bits of the first byte to encode the base-2 logarithm of
//# the integer encoding length in bytes.  The integer value is encoded
//# on the remaining bits, in network byte order.
//
//= https://www.rfc-editor.org/rfc/rfc9000#appendix-A.1
//# ReadVarint(data):
//#   // The length of variable-length integers is encoded in the
//#   // first two bits of the first byte.
//#   v = data.next_byte()
//#   prefix = v >> 6
//#   length = 1 << prefix
//#
//#   // Once the length is known, remove these bits and read any
//#   // remaining bytes.
//#   v = v & 0x3f
//#   repeat length-1 times:
//#     v = (v << 8) + data.next_byte()
//#   return v
/// Decodes a varint from the front of `b`, returning `(bytes consumed, value)`.
/// `None` when `b` is empty or shorter than the length its first byte announces.
pub open spec fn rfc_varint_decode(b: Seq<u8>) -> Option<(nat, u64)> {
    if b.len() == 0 {
        None
    } else {
        let v = b[0];
        let prefix = v >> 6;
        let length = (1u8 << prefix) as nat;
        if b.len() < length {
            None
        } else {
            Some((length, rfc_varint_read_remaining((v & 0x3f) as u64, b.subrange(1, length as int))))
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#appendix-A.1
//#   repeat length-1 times:
//#     v = (v << 8) + data.next_byte()
/// The `repeat` loop of `ReadVarint`, over the `length - 1` bytes after the first.
pub open spec fn rfc_varint_read_remaining(v: u64, data: Seq<u8>) -> u64
    decreases data.len(),
{
    if data.len() == 0 {
        v
    } else {
        rfc_varint_read_remaining(((v << 8) + data[0] as u64) as u64, data.drop_first())
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-16
//# | 00   | 1      | 6           | 0-63                  |
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-16
//# | 01   | 2      | 14          | 0-16383               |
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-16
//# | 10   | 4      | 30          | 0-1073741823          |
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-16
//# | 11   | 8      | 62          | 0-4611686018427387903 |
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-16
//# Values do not need to be encoded on the minimum number of bytes
//# necessary, with the sole exception of the Frame Type field; see
//# Section 12.4.
/// The shortest encoding length (Table 4) for `v`.
pub open spec fn rfc_varint_min_len(v: u64) -> nat {
    if v <= 63 {
        1
    } else if v <= 16383 {
        2
    } else if v <= 0x3FFF_FFFF {
        4
    } else {
        8
    }
}

// =============================================================================
// Encoding
// =============================================================================

//= https://www.rfc-editor.org/rfc/rfc9000#section-16
//# The QUIC variable-length integer encoding reserves the two most
//# significant bits of the first byte to encode the base-2 logarithm of
//# the integer encoding length in bytes.  The integer value is encoded
//# on the remaining bits, in network byte order.
/// The minimal encoding of `v` (`shift_or_bytes`, behind the module: other crates learn the bytes from
/// `lemma_serialize_bytes`).
pub open spec fn spec_varint(v: u64) -> Seq<u8> {
    shift_or_bytes(v)
}

/// The shift/OR bytes. A value above `VARINT_MAX` has no encoding; the single zero byte makes the fn total, and no
/// theorem reads it.
pub closed spec fn shift_or_bytes(v: u64) -> Seq<u8> {
    if v <= 63 {
        seq![v as u8]
    } else if v <= 16383 {
        seq![(0x40 | (v >> 8)) as u8, v as u8]
    } else if v <= 0x3FFF_FFFF {
        seq![(0x80 | (v >> 24)) as u8, (v >> 16) as u8, (v >> 8) as u8, v as u8]
    } else if v <= VARINT_MAX {
        seq![
            (0xC0 | (v >> 56)) as u8,
            (v >> 48) as u8,
            (v >> 40) as u8,
            (v >> 32) as u8,
            (v >> 24) as u8,
            (v >> 16) as u8,
            (v >> 8) as u8,
            v as u8,
        ]
    } else {
        seq![0u8]
    }
}

// =============================================================================
// Bit-packing lemmas, one pair per encoding length
// =============================================================================

proof fn lemma_len1(b0: u8)
    requires
        b0 >> 6 == 0,
    ensures
        ({
            let v = rfc_varint_read_remaining((b0 & 0x3f) as u64, seq![]);
            v <= 63 && v as u8 == b0
        }),
{
    reveal_with_fuel(rfc_varint_read_remaining, 1);
    assert(((b0 & 0x3f) as u64) <= 63 && ((b0 & 0x3f) as u64) as u8 == b0) by (bit_vector)
        requires
            b0 >> 6 == 0,
    ;
}

proof fn lemma_rev1(v: u64)
    requires
        v <= 63,
    ensures
        (v as u8) >> 6 == 0,
        rfc_varint_read_remaining(((v as u8) & 0x3f) as u64, seq![]) == v,
{
    reveal_with_fuel(rfc_varint_read_remaining, 1);
    assert((v as u8) >> 6 == 0 && (((v as u8) & 0x3f) as u64) == v) by (bit_vector)
        requires
            v <= 63,
    ;
}

proof fn bv_len2(b0: u8, r0: u8, a1: u64) by (bit_vector)
    requires
        b0 >> 6 == 1,
        a1 == ((((b0 & 0x3f) as u64) << 8) + r0 as u64) as u64,
    ensures
        a1 <= 16383,
        (0x40 | (a1 >> 8)) as u8 == b0,
        a1 as u8 == r0,
{
}

proof fn lemma_len2(b0: u8, r: Seq<u8>)
    requires
        b0 >> 6 == 1,
        r.len() == 1,
    ensures
        ({
            let v = rfc_varint_read_remaining((b0 & 0x3f) as u64, r);
            v <= 16383 && (0x40 | (v >> 8)) as u8 == b0 && seq![v as u8] == r
        }),
{
    reveal_with_fuel(rfc_varint_read_remaining, 2);
    let a1 = ((((b0 & 0x3f) as u64) << 8) + r[0] as u64) as u64;
    assert(r.drop_first().len() == 0);
    bv_len2(b0, r[0], a1);
    assert(seq![a1 as u8] =~= r);
}

proof fn bv_rev2(v: u64) by (bit_vector)
    requires
        63 < v <= 16383,
    ensures
        ((0x40 | (v >> 8)) as u8) >> 6 == 1,
        (((((0x40 | (v >> 8)) as u8) & 0x3f) as u64) << 8) + ((v as u8) as u64) == v,
{
}

proof fn lemma_rev2(v: u64)
    requires
        63 < v <= 16383,
    ensures
        ((0x40 | (v >> 8)) as u8) >> 6 == 1,
        rfc_varint_read_remaining((((0x40 | (v >> 8)) as u8) & 0x3f) as u64, seq![v as u8]) == v,
{
    reveal_with_fuel(rfc_varint_read_remaining, 2);
    bv_rev2(v);
    assert(seq![v as u8].drop_first() =~= seq![]);
}

proof fn bv_len4(b0: u8, r0: u8, r1: u8, r2: u8, a1: u64, a2: u64, a3: u64) by (bit_vector)
    requires
        b0 >> 6 == 2,
        a1 == ((((b0 & 0x3f) as u64) << 8) + r0 as u64) as u64,
        a2 == ((a1 << 8) + r1 as u64) as u64,
        a3 == ((a2 << 8) + r2 as u64) as u64,
    ensures
        a3 <= 0x3FFF_FFFF,
        (0x80 | (a3 >> 24)) as u8 == b0,
        (a3 >> 16) as u8 == r0,
        (a3 >> 8) as u8 == r1,
        a3 as u8 == r2,
{
}

proof fn lemma_len4(b0: u8, r: Seq<u8>)
    requires
        b0 >> 6 == 2,
        r.len() == 3,
    ensures
        ({
            let v = rfc_varint_read_remaining((b0 & 0x3f) as u64, r);
            v <= 0x3FFF_FFFF && (0x80 | (v >> 24)) as u8 == b0 && seq![
                (v >> 16) as u8,
                (v >> 8) as u8,
                v as u8,
            ] == r
        }),
{
    reveal_with_fuel(rfc_varint_read_remaining, 4);
    let a1 = ((((b0 & 0x3f) as u64) << 8) + r[0] as u64) as u64;
    let a2 = ((a1 << 8) + r[1] as u64) as u64;
    let a3 = ((a2 << 8) + r[2] as u64) as u64;
    let t1 = r.drop_first();
    let t2 = t1.drop_first();
    assert(t1[0] == r[1] && t2[0] == r[2] && t2.drop_first().len() == 0);
    bv_len4(b0, r[0], r[1], r[2], a1, a2, a3);
    assert(seq![(a3 >> 16) as u8, (a3 >> 8) as u8, a3 as u8] =~= r);
}

proof fn lemma_rev4(v: u64)
    requires
        16383 < v <= 0x3FFF_FFFF,
    ensures
        ((0x80 | (v >> 24)) as u8) >> 6 == 2,
        rfc_varint_read_remaining(
            (((0x80 | (v >> 24)) as u8) & 0x3f) as u64,
            seq![(v >> 16) as u8, (v >> 8) as u8, v as u8],
        ) == v,
{
    reveal_with_fuel(rfc_varint_read_remaining, 4);
    let b0 = (0x80 | (v >> 24)) as u8;
    let r = seq![(v >> 16) as u8, (v >> 8) as u8, v as u8];
    let a1 = ((((b0 & 0x3f) as u64) << 8) + r[0] as u64) as u64;
    let a2 = ((a1 << 8) + r[1] as u64) as u64;
    let a3 = ((a2 << 8) + r[2] as u64) as u64;
    let t1 = r.drop_first();
    let t2 = t1.drop_first();
    assert(t1[0] == r[1] && t2[0] == r[2] && t2.drop_first().len() == 0);
    bv_rev4(v, b0, a1, a2, a3);
}

proof fn bv_rev4(v: u64, b0: u8, a1: u64, a2: u64, a3: u64) by (bit_vector)
    requires
        16383 < v <= 0x3FFF_FFFF,
        b0 == (0x80 | (v >> 24)) as u8,
        a1 == ((((b0 & 0x3f) as u64) << 8) + ((v >> 16) as u8) as u64) as u64,
        a2 == ((a1 << 8) + ((v >> 8) as u8) as u64) as u64,
        a3 == ((a2 << 8) + (v as u8) as u64) as u64,
    ensures
        b0 >> 6 == 2,
        a3 == v,
{
}

/// Unrolls the `repeat` loop over 7 bytes, starting after the first step.
proof fn lemma_unroll7(a1: u64, r: Seq<u8>)
    requires
        r.len() == 7,
    ensures
        ({
            let a2 = ((a1 << 8) + r[1] as u64) as u64;
            let a3 = ((a2 << 8) + r[2] as u64) as u64;
            let a4 = ((a3 << 8) + r[3] as u64) as u64;
            let a5 = ((a4 << 8) + r[4] as u64) as u64;
            let a6 = ((a5 << 8) + r[5] as u64) as u64;
            let a7 = ((a6 << 8) + r[6] as u64) as u64;
            rfc_varint_read_remaining(a1, r.drop_first()) == a7
        }),
{
    reveal_with_fuel(rfc_varint_read_remaining, 7);
    let t1 = r.drop_first();
    let t2 = t1.drop_first();
    let t3 = t2.drop_first();
    let t4 = t3.drop_first();
    let t5 = t4.drop_first();
    let t6 = t5.drop_first();
    assert(t1[0] == r[1] && t2[0] == r[2] && t3[0] == r[3] && t4[0] == r[4] && t5[0] == r[5]
        && t6[0] == r[6] && t6.drop_first().len() == 0);
}

proof fn bv_len8(
    b0: u8,
    r0: u8,
    r1: u8,
    r2: u8,
    r3: u8,
    r4: u8,
    r5: u8,
    r6: u8,
    a1: u64,
    a2: u64,
    a3: u64,
    a4: u64,
    a5: u64,
    a6: u64,
    a7: u64,
) by (bit_vector)
    requires
        b0 >> 6 == 3,
        a1 == ((((b0 & 0x3f) as u64) << 8) + r0 as u64) as u64,
        a2 == ((a1 << 8) + r1 as u64) as u64,
        a3 == ((a2 << 8) + r2 as u64) as u64,
        a4 == ((a3 << 8) + r3 as u64) as u64,
        a5 == ((a4 << 8) + r4 as u64) as u64,
        a6 == ((a5 << 8) + r5 as u64) as u64,
        a7 == ((a6 << 8) + r6 as u64) as u64,
    ensures
        a7 <= 0x3FFF_FFFF_FFFF_FFFF,
        (0xC0 | (a7 >> 56)) as u8 == b0,
        (a7 >> 48) as u8 == r0,
        (a7 >> 40) as u8 == r1,
        (a7 >> 32) as u8 == r2,
        (a7 >> 24) as u8 == r3,
        (a7 >> 16) as u8 == r4,
        (a7 >> 8) as u8 == r5,
        a7 as u8 == r6,
{
}

proof fn bv_rev8(
    v: u64,
    b0: u8,
    a1: u64,
    a2: u64,
    a3: u64,
    a4: u64,
    a5: u64,
    a6: u64,
    a7: u64,
) by (bit_vector)
    requires
        0x3FFF_FFFF < v <= 0x3FFF_FFFF_FFFF_FFFF,
        b0 == (0xC0 | (v >> 56)) as u8,
        a1 == ((((b0 & 0x3f) as u64) << 8) + ((v >> 48) as u8) as u64) as u64,
        a2 == ((a1 << 8) + ((v >> 40) as u8) as u64) as u64,
        a3 == ((a2 << 8) + ((v >> 32) as u8) as u64) as u64,
        a4 == ((a3 << 8) + ((v >> 24) as u8) as u64) as u64,
        a5 == ((a4 << 8) + ((v >> 16) as u8) as u64) as u64,
        a6 == ((a5 << 8) + ((v >> 8) as u8) as u64) as u64,
        a7 == ((a6 << 8) + (v as u8) as u64) as u64,
    ensures
        b0 >> 6 == 3,
        a7 == v,
{
}

proof fn lemma_len8(b0: u8, r: Seq<u8>)
    requires
        b0 >> 6 == 3,
        r.len() == 7,
    ensures
        ({
            let v = rfc_varint_read_remaining((b0 & 0x3f) as u64, r);
            v <= VARINT_MAX && (0xC0 | (v >> 56)) as u8 == b0 && seq![
                (v >> 48) as u8,
                (v >> 40) as u8,
                (v >> 32) as u8,
                (v >> 24) as u8,
                (v >> 16) as u8,
                (v >> 8) as u8,
                v as u8,
            ] == r
        }),
{
    reveal_with_fuel(rfc_varint_read_remaining, 8);
    let a1 = ((((b0 & 0x3f) as u64) << 8) + r[0] as u64) as u64;
    let a2 = ((a1 << 8) + r[1] as u64) as u64;
    let a3 = ((a2 << 8) + r[2] as u64) as u64;
    let a4 = ((a3 << 8) + r[3] as u64) as u64;
    let a5 = ((a4 << 8) + r[4] as u64) as u64;
    let a6 = ((a5 << 8) + r[5] as u64) as u64;
    let a7 = ((a6 << 8) + r[6] as u64) as u64;
    lemma_unroll7(a1, r);
    bv_len8(b0, r[0], r[1], r[2], r[3], r[4], r[5], r[6], a1, a2, a3, a4, a5, a6, a7);
    assert(seq![
        (a7 >> 48) as u8,
        (a7 >> 40) as u8,
        (a7 >> 32) as u8,
        (a7 >> 24) as u8,
        (a7 >> 16) as u8,
        (a7 >> 8) as u8,
        a7 as u8,
    ] =~= r);
}

proof fn lemma_rev8(v: u64)
    requires
        0x3FFF_FFFF < v <= VARINT_MAX,
    ensures
        ((0xC0 | (v >> 56)) as u8) >> 6 == 3,
        rfc_varint_read_remaining(
            (((0xC0 | (v >> 56)) as u8) & 0x3f) as u64,
            seq![
                (v >> 48) as u8,
                (v >> 40) as u8,
                (v >> 32) as u8,
                (v >> 24) as u8,
                (v >> 16) as u8,
                (v >> 8) as u8,
                v as u8,
            ],
        ) == v,
{
    reveal_with_fuel(rfc_varint_read_remaining, 8);
    let b0 = (0xC0 | (v >> 56)) as u8;
    let r = seq![
        (v >> 48) as u8,
        (v >> 40) as u8,
        (v >> 32) as u8,
        (v >> 24) as u8,
        (v >> 16) as u8,
        (v >> 8) as u8,
        v as u8,
    ];
    let a1 = ((((b0 & 0x3f) as u64) << 8) + r[0] as u64) as u64;
    let a2 = ((a1 << 8) + r[1] as u64) as u64;
    let a3 = ((a2 << 8) + r[2] as u64) as u64;
    let a4 = ((a3 << 8) + r[3] as u64) as u64;
    let a5 = ((a4 << 8) + r[4] as u64) as u64;
    let a6 = ((a5 << 8) + r[5] as u64) as u64;
    let a7 = ((a6 << 8) + r[6] as u64) as u64;
    lemma_unroll7(a1, r);
    bv_rev8(v, b0, a1, a2, a3, a4, a5, a6, a7);
}

// =============================================================================
// Equivalence with the RFC
// =============================================================================

/// The serializer emits the minimal RFC encoding of `v`: it decodes to `v`, and is as long as Table 4's shortest.
pub proof fn theorem_serialize_matches_rfc(v: u64)
    requires
        v <= VARINT_MAX,
    ensures
        rfc_varint_decode(spec_varint(v)) == Some((rfc_varint_min_len(v), v)),
        spec_varint(v).len() == rfc_varint_min_len(v),
{
    let s = spec_varint(v);
    let b0 = s[0];
    if v <= 63 {
        lemma_rev1(v);
        assert(1u8 << (b0 >> 6) == 1) by (bit_vector)
            requires
                b0 >> 6 == 0,
        ;
        assert(s.subrange(1, 1) =~= seq![]);
    } else if v <= 16383 {
        lemma_rev2(v);
        assert(1u8 << (b0 >> 6) == 2) by (bit_vector)
            requires
                b0 >> 6 == 1,
        ;
        assert(s.subrange(1, 2) =~= seq![v as u8]);
    } else if v <= 0x3FFF_FFFF {
        lemma_rev4(v);
        assert(1u8 << (b0 >> 6) == 4) by (bit_vector)
            requires
                b0 >> 6 == 2,
        ;
        assert(s.subrange(1, 4) =~= seq![(v >> 16) as u8, (v >> 8) as u8, v as u8]);
    } else {
        lemma_rev8(v);
        assert(1u8 << (b0 >> 6) == 8) by (bit_vector)
            requires
                b0 >> 6 == 3,
        ;
        assert(s.subrange(1, 8) =~= seq![
            (v >> 48) as u8,
            (v >> 40) as u8,
            (v >> 32) as u8,
            (v >> 24) as u8,
            (v >> 16) as u8,
            (v >> 8) as u8,
            v as u8,
        ]);
    }
}

/// The shift/OR bytes `spec_varint` is, and their number: the RFC's shortest length.
pub proof fn lemma_varint_nonempty(v: u64)
    ensures
        spec_varint(v).len() > 0,
{
}

pub proof fn lemma_serialize_bytes(v: u64)
    requires
        v <= VARINT_MAX,
    ensures
        spec_varint(v).len() == rfc_varint_min_len(v),
        spec_varint(v) == (if v <= 63 {
            seq![v as u8]
        } else if v <= 16383 {
            seq![(0x40 | (v >> 8)) as u8, v as u8]
        } else if v <= 0x3FFF_FFFF {
            seq![(0x80 | (v >> 24)) as u8, (v >> 16) as u8, (v >> 8) as u8, v as u8]
        } else {
            seq![
                (0xC0 | (v >> 56)) as u8,
                (v >> 48) as u8,
                (v >> 40) as u8,
                (v >> 32) as u8,
                (v >> 24) as u8,
                (v >> 16) as u8,
                (v >> 8) as u8,
                v as u8,
            ]
        }),
{
}

/// Every decoding consumes 1, 2, 4 or 8 bytes and yields a value within `VARINT_MAX`.
pub proof fn lemma_decode_bounds(b: Seq<u8>)
    ensures
        rfc_varint_decode(b) matches Some((n, v)) ==> v <= VARINT_MAX && (n == 1 || n == 2 || n == 4 || n == 8),
{
    if b.len() > 0 {
        let b0 = b[0];
        assert(b0 >> 6 <= 3) by (bit_vector);
        if b0 >> 6 == 0 {
            assert(1u8 << (b0 >> 6) == 1) by (bit_vector)
                requires
                    b0 >> 6 == 0,
            ;
            assert(b.subrange(1, 1) =~= seq![]);
            lemma_len1(b0);
        } else if b0 >> 6 == 1 {
            assert(1u8 << (b0 >> 6) == 2) by (bit_vector)
                requires
                    b0 >> 6 == 1,
            ;
            if b.len() >= 2 {
                lemma_len2(b0, b.subrange(1, 2));
            }
        } else if b0 >> 6 == 2 {
            assert(1u8 << (b0 >> 6) == 4) by (bit_vector)
                requires
                    b0 >> 6 == 2,
            ;
            if b.len() >= 4 {
                lemma_len4(b0, b.subrange(1, 4));
            }
        } else {
            assert(1u8 << (b0 >> 6) == 8) by (bit_vector)
                requires
                    b0 >> 6 == 3,
            ;
            if b.len() >= 8 {
                lemma_len8(b0, b.subrange(1, 8));
            }
        }
    }
}

/// One more `repeat` step: folding `s.push(x)` is folding `s`, then one step with `x`.
proof fn lemma_read_push(a: u64, s: Seq<u8>, x: u8)
    ensures
        rfc_varint_read_remaining(a, s.push(x)) == ((rfc_varint_read_remaining(a, s) << 8)
            + x as u64) as u64,
    decreases s.len(),
{
    reveal_with_fuel(rfc_varint_read_remaining, 2);
    if s.len() == 0 {
        assert(s.push(x).drop_first() =~= s);
        assert(s.push(x)[0] == x);
    } else {
        assert(s.push(x).drop_first() =~= s.drop_first().push(x));
        assert(s.push(x)[0] == s[0]);
        lemma_read_push(((a << 8) + s[0] as u64) as u64, s.drop_first(), x);
    }
}

proof fn bv_shl_or(a: u64, x: u8) by (bit_vector)
    ensures
        ((a << 8) + x as u64) as u64 == (a << 8) | (x as u64),
{
}

// =============================================================================
// Executable parser, serializer, prepare
// =============================================================================

/// Encoded length announced by the first byte's 2-bit prefix.
fn exec_len(b0: u8) -> (n: usize)
    ensures
        n == (1u8 << (b0 >> 6)) as nat,
        n == 1 || n == 2 || n == 4 || n == 8,
{
    proof {
        assert(b0 >> 6 <= 3) by (bit_vector);
    }
    if b0 >> 6 == 0 {
        assert(1u8 << (b0 >> 6) == 1) by (bit_vector)
            requires
                b0 >> 6 == 0,
        ;
        1
    } else if b0 >> 6 == 1 {
        assert(1u8 << (b0 >> 6) == 2) by (bit_vector)
            requires
                b0 >> 6 == 1,
        ;
        2
    } else if b0 >> 6 == 2 {
        assert(1u8 << (b0 >> 6) == 4) by (bit_vector)
            requires
                b0 >> 6 == 2,
        ;
        4
    } else {
        assert(1u8 << (b0 >> 6) == 8) by (bit_vector)
            requires
                b0 >> 6 == 3,
        ;
        8
    }
}

fn exec_min_len(v: u64) -> (n: usize)
    ensures
        n == rfc_varint_min_len(v),
{
    if v <= 63 {
        1
    } else if v <= 16383 {
        2
    } else if v <= 0x3FFF_FFFF {
        4
    } else {
        8
    }
}

// =============================================================================
// Helpers shared by the h3 and quic codecs
// =============================================================================

/// `spec_varint` is one to one on the varints.
pub proof fn lemma_varint_one(a: u64, b: u64)
    requires
        a <= VARINT_MAX,
        b <= VARINT_MAX,
        spec_varint(a) == spec_varint(b),
    ensures
        a == b,
{
    theorem_serialize_matches_rfc(a);
    theorem_serialize_matches_rfc(b);
}

/// Every RFC decoding consumes 1 to 8 bytes, all present in `b`.
pub proof fn lemma_decode_len_bounds(b: Seq<u8>)
    ensures
        rfc_varint_decode(b) matches Some((n, _)) ==> 1 <= n <= b.len() && n <= 8,
{
    lemma_decode_bounds(b);
}

/// Decoding looks only at the bytes the varint occupies.
pub proof fn lemma_decode_prefix(a: Seq<u8>, r: Seq<u8>)
    requires
        rfc_varint_decode(a) is Some,
    ensures
        rfc_varint_decode(a.add(r)) == rfc_varint_decode(a),
{
    lemma_decode_len_bounds(a);
    let n = rfc_varint_decode(a).unwrap().0;
    assert(a.add(r)[0] == a[0]);
    assert(a.add(r).subrange(1, n as int) =~= a.subrange(1, n as int));
}

/// Two varints, the way h3 SETTINGS (identifier, value) and QUIC ACK (Gap, ACK Range Length)
/// pairs are written.
pub open spec fn spec_pair_bytes(x: (u64, u64)) -> Seq<u8> {
    spec_varint(x.0) + spec_varint(x.1)
}

/// The pairs written one after another.
pub open spec fn spec_pairs_bytes(s: Seq<(u64, u64)>) -> Seq<u8>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        spec_pair_bytes(s[0]) + spec_pairs_bytes(s.skip(1))
    }
}

pub proof fn lemma_pairs_bytes_snoc(s: Seq<(u64, u64)>, x: (u64, u64))
    ensures
        spec_pairs_bytes(s.push(x)) == spec_pairs_bytes(s) + spec_pair_bytes(x),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(s.push(x)[0] == x);
        assert(s.push(x).skip(1) =~= Seq::<(u64, u64)>::empty());
        assert(spec_pairs_bytes(s) == Seq::<u8>::empty());
        assert(spec_pairs_bytes(Seq::<(u64, u64)>::empty()) == Seq::<u8>::empty());
        assert(spec_pair_bytes(x) + Seq::empty() =~= Seq::<u8>::empty() + spec_pair_bytes(x));
    } else {
        assert(s.push(x)[0] == s[0]);
        assert(s.push(x).skip(1) =~= s.skip(1).push(x));
        lemma_pairs_bytes_snoc(s.skip(1), x);
        assert(spec_pair_bytes(s[0]) + (spec_pairs_bytes(s.skip(1)) + spec_pair_bytes(x))
            =~= spec_pair_bytes(s[0]) + spec_pairs_bytes(s.skip(1)) + spec_pair_bytes(x));
    }
}

pub proof fn lemma_decode_zero()
    ensures
        rfc_varint_decode(seq![0u8]) == Some((1nat, 0u64)),
{
    lemma_serialize_bytes(0);
    theorem_serialize_matches_rfc(0);
}

pub open spec fn completes(b: Seq<u8>, ext: Seq<u8>) -> bool {
    &&& rfc_varint_decode(b.add(ext)) is Some
    &&& rfc_varint_decode(b.add(ext)).unwrap().0 == b.add(ext).len()
}

/// A buffer too short for its varint can be padded to exactly the varint's length.
pub proof fn lemma_decode_extend(b: Seq<u8>)
    requires
        rfc_varint_decode(b) is None,
    ensures
        exists|ext: Seq<u8>| #[trigger] completes(b, ext),
{
    if b.len() == 0 {
        let ext = seq![0u8];
        assert(b.add(ext) =~= ext);
        lemma_decode_zero();
        assert(completes(b, ext));
    } else {
        let l = (1u8 << (b[0] >> 6)) as nat;
        assert(b.len() < l);
        let ext = Seq::new((l - b.len()) as nat, |i: int| 0u8);
        assert(b.add(ext).len() == l);
        assert(b.add(ext)[0] == b[0]);
        assert(completes(b, ext));
    }
}

/// `parse_varint_w`'s cost: one unit for the length checks and the result, and one per byte read after the first (at
/// most 7: `exec_len` is at most 8). Its link to MIR steps is carryover sc-budget-unticked's.
pub open spec fn c_varint() -> nat {
    8
}

/// `parse_varint` with its cost. The decode loop's one unbudgeted copy.
pub fn parse_varint_w(b: &[u8]) -> (r: (Option<(usize, u64)>, Ghost<nat>))
    ensures
        match r.0 {
            Some((n, v)) => rfc_varint_decode(b@) == Some((n as nat, v)) && 1 <= n <= b@.len(),
            None => rfc_varint_decode(b@) is None,
        },
        r.1@ <= c_varint(),
{
    if b.len() == 0 {
        return (None, Ghost(1));
    }
    let b0 = b[0];
    let n = exec_len(b0);
    if b.len() < n {
        return (None, Ghost(1));
    }
    let mut v: u64 = (b0 & 0x3f) as u64;
    let mut i: usize = 1;
    let ghost mut work: nat = 1;
    while i < n
        invariant
            1 <= i <= n <= b@.len(),
            n <= 8,
            v == rfc_varint_read_remaining((b0 & 0x3f) as u64, b@.subrange(1, i as int)),
            work == i,
        decreases n - i,
    {
        proof {
            lemma_read_push((b0 & 0x3f) as u64, b@.subrange(1, i as int), b@[i as int]);
            bv_shl_or(v, b@[i as int]);
            assert(b@.subrange(1, i as int).push(b@[i as int]) =~= b@.subrange(1, i as int + 1));
            work = work + 1;
        }
        v = (v << 8) | (b[i] as u64);
        i += 1;
    }
    assert(b@.subrange(1, n as int) == b@.subrange(1, i as int));
    (Some((n, v)), Ghost(work))
}

/// `parse_varint_w` on the Budget API (FD-7): the same decode, its cost taken from the budget instead of returned.
pub fn parse_varint_w_b(b: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: Option<(usize, u64)>)
    requires
        old(bud).n() >= c_varint(),
    ensures
        match r {
            Some((n, v)) => rfc_varint_decode(b@) == Some((n as nat, v)) && 1 <= n <= b@.len(),
            None => rfc_varint_decode(b@) is None,
        },
        final(bud).asked() == old(bud).asked(),
        forall|z: nat| #[trigger] byteq::budget::owed(*final(bud), z) <= byteq::budget::owed(*old(bud), z),
        old(bud).n() - final(bud).n() <= c_varint(),
{
    let ghost b0 = bud.n();
    tick(Tracked(bud), 1);
    if b.len() == 0 {
        return None;
    }
    let b0b = b[0];
    let n = exec_len(b0b);
    if b.len() < n {
        return None;
    }
    let mut v: u64 = (b0b & 0x3f) as u64;
    let mut i: usize = 1;
    while i < n
        invariant
            1 <= i <= n <= b@.len(),
            n <= 8,
            v == rfc_varint_read_remaining((b0b & 0x3f) as u64, b@.subrange(1, i as int)),
            bud.asked() == old(bud).asked(),
            forall|z: nat| #[trigger] byteq::budget::owed(*bud, z) <= byteq::budget::owed(*old(bud), z),
            bud.n() + i == b0,
            b0 >= c_varint(),
        decreases n - i,
    {
        proof {
            lemma_read_push((b0b & 0x3f) as u64, b@.subrange(1, i as int), b@[i as int]);
            bv_shl_or(v, b@[i as int]);
            assert(b@.subrange(1, i as int).push(b@[i as int]) =~= b@.subrange(1, i as int + 1));
        }
        tick(Tracked(bud), 1);
        v = (v << 8) | (b[i] as u64);
        i += 1;
    }
    assert(b@.subrange(1, n as int) == b@.subrange(1, i as int));
    Some((n, v))
}

pub fn parse_varint(b: &[u8]) -> (r: Option<(usize, u64)>)
    ensures
        match r {
            Some((n, v)) => rfc_varint_decode(b@) == Some((n as nat, v)) && 1 <= n <= b@.len(),
            None => rfc_varint_decode(b@) is None,
        },
{
    parse_varint_w(b).0
}

/// Appends `v`'s minimal encoding.
pub fn put_varint(v: u64, out: &mut Vec<u8>)
    requires
        v <= VARINT_MAX,
    ensures
        final(out)@ == old(out)@.add(spec_varint(v)),
{
    proof {
        lemma_serialize_bytes(v);
    }
    // one append, so the text gates count one place that asks for memory
    let (bytes, n): ([u8; 8], usize) = if v <= 63 {
        ([v as u8, 0, 0, 0, 0, 0, 0, 0], 1)
    } else if v <= 16383 {
        ([(0x40 | (v >> 8)) as u8, v as u8, 0, 0, 0, 0, 0, 0], 2)
    } else if v <= 0x3FFF_FFFF {
        ([(0x80 | (v >> 24)) as u8, (v >> 16) as u8, (v >> 8) as u8, v as u8, 0, 0, 0, 0], 4)
    } else {
        (
            [
                (0xC0 | (v >> 56)) as u8,
                (v >> 48) as u8,
                (v >> 40) as u8,
                (v >> 32) as u8,
                (v >> 24) as u8,
                (v >> 16) as u8,
                (v >> 8) as u8,
                v as u8,
            ],
            8,
        )
    };
    let enc = vstd::slice::slice_subrange(bytes.as_slice(), 0, n);
    assert(enc@ =~= spec_varint(v));
    out.extend_from_slice(enc);
    assert(out@ =~= old(out)@.add(spec_varint(v)));
}

/// The minimal encoded length of `v`.
pub fn varint_len(v: u64) -> (n: usize)
    requires
        v <= VARINT_MAX,
    ensures
        n == rfc_varint_min_len(v),
{
    exec_min_len(v)
}

} // verus!
