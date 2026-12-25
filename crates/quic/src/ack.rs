//! ACK frames (RFC 9000 §19.3): Largest Acknowledged, ACK Delay, the ranges, and the ECN
//! counts of type 0x03. `parse_ack` starts after the frame type, which the frame dispatcher
//! has already read.
// Used only in ghost code, which a plain `cargo build` erases.
#[allow(unused_imports)]
use vest_lib::core::spec::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;
use wire::varint::*;
use byteq::budget::Budget;
use byteq::capvec::CapVec;

use crate::codes::*;
#[cfg(verus_keep_ghost)]  // spec fn: erased in a plain build
use crate::frame::allowed_frame_body_err;
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::{lemma_sized, m_frame_bufs, sized};

verus! {

#[cfg_attr(feature = "test-support", derive(Debug, PartialEq, Eq))]
pub struct AckFrame {
    pub largest: u64,
    pub delay: u64,
    pub first_range: u64,
    /// (Gap, ACK Range Length) pairs in wire order.
    pub ranges: AckRanges,
    /// (ECT0, ECT1, ECN-CE) counts; present iff the type is 0x03.
    pub ecn: Option<(u64, u64, u64)>,
}

/// An ACK frame's (Gap, ACK Range Length) pairs, in an exact buffer (no growth: cat-C15-9b4's Q15).
#[cfg_attr(feature = "test-support", derive(Debug, PartialEq, Eq))]
pub struct AckRanges {
    v: CapVec<(u64, u64)>,
}

impl View for AckRanges {
    type V = Seq<(u64, u64)>;

    closed spec fn view(&self) -> Seq<(u64, u64)> {
        self.v@
    }
}

impl AckRanges {
    #[verifier::type_invariant]
    closed spec fn inv(&self) -> bool {
        self.v.wf()
    }

    pub fn new(v: CapVec<(u64, u64)>) -> (r: AckRanges)
        requires
            v.wf(),
        ensures
            r@ == v@,
    {
        AckRanges { v }
    }

    pub fn len(&self) -> (r: usize)
        ensures
            r == self@.len(),
    {
        self.v.len()
    }

    pub fn index(&self, i: usize) -> (r: (u64, u64))
        requires
            i < self@.len(),
        ensures
            r == self@[i as int],
    {
        proof {
            use_type_invariant(self);
        }
        *self.v.index(i)
    }
}

impl Clone for AckRanges {
    fn clone(&self) -> (r: AckRanges)
        ensures
            r@ == self@,
    {
        proof {
            use_type_invariant(self);
        }
        AckRanges { v: clone_ranges(&self.v) }
    }
}

/// A copy of `r` in an exact buffer.
pub fn clone_ranges(r: &CapVec<(u64, u64)>) -> (c: CapVec<(u64, u64)>)
    requires
        r.wf(),
    ensures
        c.wf(),
        c@ == r@,
{
    let n = r.len();
    let mut c: CapVec<(u64, u64)> = CapVec::new(n);
    let mut i: usize = 0;
    while i < n
        invariant
            n == r@.len(),
            r.wf(),
            c.wf(),
            c.cap() == n,
            i <= n,
            c@ == r@.take(i as int),
        decreases n - i,
    {
        let x = *r.index(i);
        c.push(x);
        assert(c@ =~= r@.take(i + 1));
        i += 1;
    }
    assert(r@.take(n as int) =~= r@);
    c
}

impl Clone for AckFrame {
    fn clone(&self) -> (r: AckFrame) {
        AckFrame {
            largest: self.largest,
            delay: self.delay,
            first_range: self.first_range,
            ranges: self.ranges.clone(),
            ecn: self.ecn,
        }
    }
}

pub struct SpecAck {
    pub largest: u64,
    pub delay: u64,
    pub first_range: u64,
    pub ranges: Seq<(u64, u64)>,
    pub ecn: Option<(u64, u64, u64)>,
}

impl View for AckFrame {
    type V = SpecAck;

    open spec fn view(&self) -> SpecAck {
        SpecAck {
            largest: self.largest,
            delay: self.delay,
            first_range: self.first_range,
            ranges: self.ranges@,
            ecn: self.ecn,
        }
    }
}

// =============================================================================
// RFC 9000 transcription
// =============================================================================

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.3.1
//# The largest value for an ACK Range is determined by cumulatively
//# subtracting the size of all preceding ACK Range Lengths and Gaps.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-19.3.1
//# The value of the Gap field establishes the largest packet number
//# value for the subsequent ACK Range using the following formula:
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-19.3.1
//# Thus, given a largest
//# packet number for the range, the smallest value is determined by the
//# following formula:
/// The smallest packet number of the last range in `ranges`, walking down from `s0`, the
/// smallest of the First ACK Range: each `(gap, len)` gives `largest = smallest - gap - 2`
/// and then `smallest = largest - len`.
pub open spec fn spec_ack_smallest(s0: int, ranges: Seq<(u64, u64)>) -> int
    decreases ranges.len(),
{
    if ranges.len() == 0 {
        s0
    } else {
        let x = ranges.last();
        spec_ack_smallest(s0, ranges.drop_last()) - x.0 - 2 - x.1
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.3.1
//# If any computed packet number is negative, an endpoint MUST generate
//# a connection error of type FRAME_ENCODING_ERROR.
/// Every `largest` and `smallest` the walk from `s0` computes is non-negative.
pub open spec fn rfc_ack_ranges_from(s0: int, ranges: Seq<(u64, u64)>) -> bool
    decreases ranges.len(),
{
    if ranges.len() == 0 {
        true
    } else {
        let x = ranges.last();
        let largest = spec_ack_smallest(s0, ranges.drop_last()) - x.0 - 2;
        &&& rfc_ack_ranges_from(s0, ranges.drop_last())
        &&& largest >= 0
        &&& largest - x.1 >= 0
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.3
//# That is, the smallest packet acknowledged in
//# the range is determined by subtracting the First ACK Range value
//# from the Largest Acknowledged field.
pub open spec fn rfc_ack_ranges_valid(largest: u64, first_range: u64, ranges: Seq<(u64, u64)>) -> bool {
    first_range <= largest && rfc_ack_ranges_from(largest - first_range, ranges)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.3.1
//# An ACK Range acknowledges all packets between the smallest packet
//# number and the largest, inclusive.
/// Range `i` as `(smallest, largest)`; range -1 is the First ACK Range.
pub open spec fn ack_range(a: SpecAck, i: int) -> (int, int) {
    let s0 = a.largest - a.first_range;
    if i < 0 {
        (s0, a.largest as int)
    } else {
        let hi = spec_ack_smallest(s0, a.ranges.take(i)) - a.ranges[i].0 - 2;
        (hi - a.ranges[i].1, hi)
    }
}

/// `a` acknowledges `pn`. Meaningful only for a frame with valid ranges, which every
/// `rfc_ack` result has; otherwise a computed bound can be negative.
pub open spec fn ack_contains(a: SpecAck, pn: u64) -> bool
    recommends
        rfc_ack_ranges_valid(a.largest, a.first_range, a.ranges),
{
    exists|i: int|
        -1 <= i < a.ranges.len() && (#[trigger] ack_range(a, i)).0 <= pn <= ack_range(a, i).1
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.3.1
//# The number of Gap and ACK Range Length values is
//# determined by the ACK Range Count field; one of each value is present
//# for each value in the ACK Range Count field.
/// `count` (Gap, ACK Range Length) pairs from offset `p`, with the offset after them; `None`
/// when the bytes run out first.
pub open spec fn rfc_ack_pairs(b: Seq<u8>, p: int, count: nat) -> Option<(Seq<(u64, u64)>, int)>
    decreases count,
{
    if count == 0 {
        Some((Seq::empty(), p))
    } else {
        match rfc_varint_decode(b.skip(p)) {
            None => None,
            Some((n1, gap)) => match rfc_varint_decode(b.skip(p + n1)) {
                None => None,
                Some((n2, len)) => match rfc_ack_pairs(b, p + n1 + n2, (count - 1) as nat) {
                    None => None,
                    Some((rest, q)) => Some((seq![(gap, len)] + rest, q)),
                },
            },
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.3.2
//# ECN counts are only present when the ACK
//# frame type is 0x03.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-19.3.2
//# When present, there are three ECN counts, as shown in Figure 27.
/// ECT0, ECT1 and ECN-CE from offset `p`, with the offset after them.
pub open spec fn rfc_ecn(b: Seq<u8>, p: int) -> Option<((u64, u64, u64), int)> {
    match rfc_varint_decode(b.skip(p)) {
        None => None,
        Some((n1, e0)) => match rfc_varint_decode(b.skip(p + n1)) {
            None => None,
            Some((n2, e1)) => match rfc_varint_decode(b.skip(p + n1 + n2)) {
                None => None,
                Some((n3, ce)) => Some(((e0, e1, ce), p + n1 + n2 + n3)),
            },
        },
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.3
//# QUIC implementations MUST properly handle both
//# types, and, if they have enabled ECN for packets they send, they
//# SHOULD use the information in the ECN section to manage their
//# congestion state.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-19.3
//# ACK Range Count:  A variable-length integer specifying the number of
//# ACK Range fields in the frame.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-20.1
//# FRAME_ENCODING_ERROR (0x07):  An endpoint received a frame that was
//# badly formatted -- for instance, a frame of an unknown type or an
//# ACK frame that has more acknowledgment ranges than the remainder
//# of the packet could carry.
/// An ACK frame of type `ty` (0x02 or 0x03) from `b`, which starts after the type, with the
/// bytes consumed. A missing field or an invalid range is FRAME_ENCODING_ERROR. Using the
/// ECN counts for congestion control is phase 6's job.
pub open spec fn rfc_ack(ty: u64, b: Seq<u8>) -> Result<(SpecAck, nat), u64> {
    match rfc_varint_decode(b) {
        None => Err(FRAME_ENCODING_ERROR),
        Some((n1, largest)) => match rfc_varint_decode(b.skip(n1 as int)) {
            None => Err(FRAME_ENCODING_ERROR),
            Some((n2, delay)) => match rfc_varint_decode(b.skip((n1 + n2) as int)) {
                None => Err(FRAME_ENCODING_ERROR),
                Some((n3, count)) => match rfc_varint_decode(b.skip((n1 + n2 + n3) as int)) {
                    None => Err(FRAME_ENCODING_ERROR),
                    Some((n4, first_range)) => match rfc_ack_pairs(
                        b,
                        (n1 + n2 + n3 + n4) as int,
                        count as nat,
                    ) {
                        None => Err(FRAME_ENCODING_ERROR),
                        Some((ranges, q)) => if !rfc_ack_ranges_valid(largest, first_range, ranges) {
                            Err(FRAME_ENCODING_ERROR)
                        } else if ty == FRAME_ACK_ECN {
                            match rfc_ecn(b, q) {
                                None => Err(FRAME_ENCODING_ERROR),
                                Some((ecn, e)) => Ok(
                                    (
                                        SpecAck { largest, delay, first_range, ranges, ecn: Some(ecn) },
                                        e as nat,
                                    ),
                                ),
                            }
                        } else {
                            Ok((SpecAck { largest, delay, first_range, ranges, ecn: None }, q as nat))
                        },
                    },
                },
            },
        },
    }
}

// =============================================================================
// Serialization specs
// =============================================================================

/// Every field fits a varint, the range count included.
pub open spec fn ack_encodable(a: SpecAck) -> bool {
    &&& a.largest <= VARINT_MAX
    &&& a.delay <= VARINT_MAX
    &&& a.first_range <= VARINT_MAX
    &&& a.ranges.len() <= VARINT_MAX
    &&& forall|i: int|
        0 <= i < a.ranges.len() ==> (#[trigger] a.ranges[i]).0 <= VARINT_MAX && a.ranges[i].1
            <= VARINT_MAX
    &&& a.ecn matches Some((e0, e1, ce)) ==> e0 <= VARINT_MAX && e1 <= VARINT_MAX && ce
        <= VARINT_MAX
}

pub open spec fn spec_ack_type(a: SpecAck) -> u64 {
    if a.ecn is Some {
        FRAME_ACK_ECN
    } else {
        FRAME_ACK
    }
}

pub open spec fn spec_ecn_bytes(ecn: Option<(u64, u64, u64)>) -> Seq<u8> {
    match ecn {
        Some((e0, e1, ce)) => spec_varint(e0) + spec_varint(e1) + spec_varint(ce),
        None => Seq::empty(),
    }
}

/// Everything after the type.
pub open spec fn spec_ack_body(a: SpecAck) -> Seq<u8> {
    spec_varint(a.largest) + (spec_varint(a.delay) + (spec_varint(a.ranges.len() as u64) + (
    spec_varint(a.first_range) + (spec_pairs_bytes(a.ranges) + spec_ecn_bytes(a.ecn)))))
}

/// The whole frame, type included.
pub open spec fn spec_ack_bytes(a: SpecAck) -> Seq<u8> {
    spec_varint(spec_ack_type(a)) + spec_ack_body(a)
}

// =============================================================================
// Proofs
// =============================================================================

/// A walk invalid on a prefix stays invalid however it continues.
pub(crate) proof fn lemma_ranges_prefix(s0: int, s: Seq<(u64, u64)>, t: Seq<(u64, u64)>)
    requires
        rfc_ack_ranges_from(s0, s + t),
    ensures
        rfc_ack_ranges_from(s0, s),
    decreases t.len(),
{
    if t.len() > 0 {
        assert((s + t).drop_last() =~= s + t.drop_last());
        lemma_ranges_prefix(s0, s, t.drop_last());
    } else {
        assert(s + t =~= s);
    }
}

/// The minimal varint of `v` at offset `p` reads back, and the bytes after it are `tail`.
pub(crate) proof fn lemma_varint_at(b: Seq<u8>, p: int, v: u64, tail: Seq<u8>)
    requires
        0 <= p <= b.len(),
        v <= VARINT_MAX,
        b.skip(p) == spec_varint(v) + tail,
    ensures
        rfc_varint_decode(b.skip(p)) == Some((spec_varint(v).len(), v)),
        1 <= spec_varint(v).len() <= 8,
        b.skip(p + spec_varint(v).len()) == tail,
{
    theorem_serialize_matches_rfc(v);
    lemma_decode_prefix(spec_varint(v), tail);
    lemma_decode_len_bounds(spec_varint(v));
    let n = spec_varint(v).len() as int;
    assert forall|i: int| 0 <= i < tail.len() implies b.skip(p + n)[i] == tail[i] by {
        assert(b.skip(p)[n + i] == b[p + n + i]);
    }
    assert(b.skip(p + n) =~= tail);
}

#[verifier::spinoff_prover]
proof fn lemma_ranges_parse(b: Seq<u8>, p: int, r: Seq<(u64, u64)>, tail: Seq<u8>)
    requires
        0 <= p <= b.len(),
        b.skip(p) == spec_pairs_bytes(r) + tail,
        forall|i: int|
            0 <= i < r.len() ==> (#[trigger] r[i]).0 <= VARINT_MAX && r[i].1 <= VARINT_MAX,
    ensures
        rfc_ack_pairs(b, p, r.len()) == Some((r, p + spec_pairs_bytes(r).len())),
        b.skip(p + spec_pairs_bytes(r).len()) == tail,
    decreases r.len(),
{
    if r.len() == 0 {
        assert(r =~= Seq::<(u64, u64)>::empty());
        assert(spec_pairs_bytes(r) + tail =~= tail);
    } else {
        let (g, l) = r[0];
        let r1 = r.skip(1);
        let rb1 = spec_pairs_bytes(r1);
        assert(b.skip(p) =~= spec_varint(g) + (spec_varint(l) + (rb1 + tail)));
        lemma_varint_at(b, p, g, spec_varint(l) + (rb1 + tail));
        let p1 = p + spec_varint(g).len();
        lemma_varint_at(b, p1, l, rb1 + tail);
        let p2 = p1 + spec_varint(l).len();
        assert forall|i: int| 0 <= i < r1.len() implies (#[trigger] r1[i]).0 <= VARINT_MAX
            && r1[i].1 <= VARINT_MAX by {
            assert(r1[i] == r[i + 1]);
        }
        lemma_ranges_parse(b, p2, r1, tail);
        assert(seq![(g, l)] + r1 =~= r);
    }
}

/// The three ECN counts read back at `q` (split from `lemma_ack_layout` for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_ecn_layout(b: Seq<u8>, q: int, e0: u64, e1: u64, ce: u64, rest: Seq<u8>)
    requires
        e0 <= VARINT_MAX,
        e1 <= VARINT_MAX,
        ce <= VARINT_MAX,
        0 <= q <= b.len(),
        b.skip(q) == spec_ecn_bytes(Some((e0, e1, ce))) + rest,
    ensures
        rfc_ecn(b, q) == Some(((e0, e1, ce), q + spec_ecn_bytes(Some((e0, e1, ce))).len())),
{
    hide(rfc_varint_decode);
    let (v0, v1, v2) = (spec_varint(e0), spec_varint(e1), spec_varint(ce));
    lemma_assoc(v0 + v1, v2, rest);
    lemma_assoc(v0, v1, v2 + rest);
    lemma_varint_at(b, q, e0, v1 + (v2 + rest));
    let m1 = q + v0.len();
    assert(b.skip(q).len() == b.len() - q);
    assert(b.skip(q).len() == v0.len() + v1.len() + v2.len() + rest.len());
    lemma_varint_at(b, m1, e1, v2 + rest);
    lemma_varint_at(b, m1 + v1.len(), ce, rest);
}

/// Every field of `spec_ack_body(a) + rest` reads back where `rfc_ack` looks for it.
#[verifier::spinoff_prover]
proof fn lemma_ack_layout(a: SpecAck, rest: Seq<u8>)
    requires
        ack_encodable(a),
    ensures
        ({
            let b = spec_ack_body(a) + rest;
            let n1 = spec_varint(a.largest).len();
            let n2 = spec_varint(a.delay).len();
            let n3 = spec_varint(a.ranges.len() as u64).len();
            let n4 = spec_varint(a.first_range).len();
            let q = n1 + n2 + n3 + n4 + spec_pairs_bytes(a.ranges).len();
            &&& rfc_varint_decode(b) == Some((n1, a.largest))
            &&& rfc_varint_decode(b.skip(n1 as int)) == Some((n2, a.delay))
            &&& rfc_varint_decode(b.skip((n1 + n2) as int)) == Some((n3, a.ranges.len() as u64))
            &&& rfc_varint_decode(b.skip((n1 + n2 + n3) as int)) == Some((n4, a.first_range))
            &&& rfc_ack_pairs(b, (n1 + n2 + n3 + n4) as int, a.ranges.len()) == Some(
                (a.ranges, q as int),
            )
            &&& match a.ecn {
                Some(e) => rfc_ecn(b, q as int) == Some((e, spec_ack_body(a).len() as int)),
                None => q == spec_ack_body(a).len(),
            }
        }),
{
    // Each decode fact comes from `lemma_varint_at`; unfolding the decoder only adds noise.
    hide(rfc_varint_decode);
    let cnt = a.ranges.len() as u64;
    let rb = spec_pairs_bytes(a.ranges);
    let eb = spec_ecn_bytes(a.ecn);
    // The body's suffixes: body = v(largest) + k1, k1 = v(delay) + k2, ...
    let k4 = rb + eb;
    let k3 = spec_varint(a.first_range) + k4;
    let k2 = spec_varint(cnt) + k3;
    let k1 = spec_varint(a.delay) + k2;
    let b = spec_ack_body(a) + rest;
    lemma_assoc(spec_varint(a.largest), k1, rest);
    lemma_assoc(spec_varint(a.delay), k2, rest);
    lemma_assoc(spec_varint(cnt), k3, rest);
    lemma_assoc(spec_varint(a.first_range), k4, rest);
    lemma_assoc(rb, eb, rest);
    lemma_skip0(b);
    lemma_varint_at(b, 0, a.largest, k1 + rest);
    let n1 = spec_varint(a.largest).len() as int;
    lemma_varint_at(b, n1, a.delay, k2 + rest);
    let n2 = spec_varint(a.delay).len() as int;
    lemma_varint_at(b, n1 + n2, cnt, k3 + rest);
    let n3 = spec_varint(cnt).len() as int;
    lemma_varint_at(b, n1 + n2 + n3, a.first_range, k4 + rest);
    let p = n1 + n2 + n3 + spec_varint(a.first_range).len();
    lemma_ranges_parse(b, p, a.ranges, eb + rest);
    let q = p + rb.len();
    match a.ecn {
        Some((e0, e1, ce)) => {
            lemma_ecn_layout(b, q, e0, e1, ce, rest);
        },
        None => {
            lemma_empty_add(rest);
        },
    }
}

pub(crate) proof fn lemma_skip0(b: Seq<u8>)
    ensures
        b.skip(0) == b,
{
    assert(b.skip(0) =~= b);
}

proof fn lemma_empty_add(b: Seq<u8>)
    ensures
        Seq::<u8>::empty() + b == b,
{
    assert(Seq::<u8>::empty() + b =~= b);
}

proof fn lemma_assoc(x: Seq<u8>, y: Seq<u8>, z: Seq<u8>)
    ensures
        (x + y) + z == x + (y + z),
{
    assert((x + y) + z =~= x + (y + z));
}

/// Every decoded varint fits in 62 bits.
pub(crate) proof fn lemma_decoded_bounded()
    ensures
        forall|s: Seq<u8>| (#[trigger] rfc_varint_decode(s)) is Some ==> rfc_varint_decode(s).unwrap().1
            <= VARINT_MAX,
{
    assert forall|s: Seq<u8>| (#[trigger] rfc_varint_decode(s)) is Some implies rfc_varint_decode(
        s,
    ).unwrap().1 <= VARINT_MAX by {
        theorem_matches_rfc(s);
        lemma_parse_bound::<false>(s);
    }
}

/// `count` pairs read back are `count` pairs of 62-bit values.
proof fn lemma_ack_pairs_bounded(b: Seq<u8>, p: int, count: nat)
    ensures
        rfc_ack_pairs(b, p, count) matches Some((r, _)) ==> r.len() == count && forall|i: int|
            0 <= i < r.len() ==> (#[trigger] r[i]).0 <= VARINT_MAX && r[i].1 <= VARINT_MAX,
    decreases count,
{
    if count > 0 {
        lemma_decoded_bounded();
        if let Some((n1, gap)) = rfc_varint_decode(b.skip(p)) {
            if let Some((n2, len)) = rfc_varint_decode(b.skip(p + n1)) {
                lemma_ack_pairs_bounded(b, p + n1 + n2, (count - 1) as nat);
                if let Some((rest, q)) = rfc_ack_pairs(b, p + n1 + n2, (count - 1) as nat) {
                    let r = seq![(gap, len)] + rest;
                    assert forall|i: int| 0 <= i < r.len() implies (#[trigger] r[i]).0
                        <= VARINT_MAX && r[i].1 <= VARINT_MAX by {
                        if i > 0 {
                            assert(r[i] == rest[i - 1]);
                        }
                    }
                }
            }
        }
    }
}

/// Every ACK frame `rfc_ack` accepts is one `serialize_ack` can write back, with ECN counts
/// exactly when the type is 0x03; every failure is FRAME_ENCODING_ERROR.
pub proof fn lemma_ack_received(ty: u64, b: Seq<u8>)
    ensures
        rfc_ack(ty, b) matches Ok((a, _)) ==> ack_encodable(a) && rfc_ack_ranges_valid(
            a.largest,
            a.first_range,
            a.ranges,
        ) && (a.ecn is Some <==> ty == FRAME_ACK_ECN),
        rfc_ack(ty, b) matches Err(e) ==> e == FRAME_ENCODING_ERROR,
{
    lemma_decoded_bounded();
    if let Some((n1, _)) = rfc_varint_decode(b) {
        if let Some((n2, _)) = rfc_varint_decode(b.skip(n1 as int)) {
            if let Some((n3, count)) = rfc_varint_decode(b.skip((n1 + n2) as int)) {
                if let Some((n4, _)) = rfc_varint_decode(b.skip((n1 + n2 + n3) as int)) {
                    lemma_ack_pairs_bounded(b, (n1 + n2 + n3 + n4) as int, count as nat);
                }
            }
        }
    }
}

/// `count` pairs read from `p` take at least two bytes each: the pairs end at least `2·count` past `p`.
proof fn lemma_ack_pairs_len(b: Seq<u8>, p: int, count: nat)
    requires
        0 <= p <= b.len(),
    ensures
        rfc_ack_pairs(b, p, count) matches Some((r, q)) ==> r.len() == count && p + 2 * count <= q <= b.len(),
    decreases count,
{
    if count > 0 {
        lemma_decode_len_bounds(b.skip(p));
        if let Some((n1, _)) = rfc_varint_decode(b.skip(p)) {
            lemma_decode_len_bounds(b.skip(p + n1));
            if let Some((n2, _)) = rfc_varint_decode(b.skip(p + n1)) {
                lemma_ack_pairs_len(b, p + n1 + n2, (count - 1) as nat);
            }
        }
    }
}

/// An ACK frame body holds at least one byte per ACK Range (each is a Gap and an ACK Range Length varint, RFC 9000
/// §19.3.1): the receive load (`crypto_count::frame_ranges`) charges each range to the frame's bytes.
pub proof fn lemma_ack_ranges_len(ty: u64, b: Seq<u8>)
    ensures
        rfc_ack(ty, b) matches Ok((a, m)) ==> a.ranges.len() <= m && a.ranges.len() <= b.len(),
{
    lemma_decode_len_bounds(b);
    if let Some((n1, _)) = rfc_varint_decode(b) {
        lemma_decode_len_bounds(b.skip(n1 as int));
        if let Some((n2, _)) = rfc_varint_decode(b.skip(n1 as int)) {
            lemma_decode_len_bounds(b.skip((n1 + n2) as int));
            if let Some((n3, count)) = rfc_varint_decode(b.skip((n1 + n2) as int)) {
                lemma_decode_len_bounds(b.skip((n1 + n2 + n3) as int));
                if let Some((n4, _)) = rfc_varint_decode(b.skip((n1 + n2 + n3) as int)) {
                    let p = (n1 + n2 + n3 + n4) as int;
                    lemma_ack_pairs_len(b, p, count as nat);
                    if let Some((_, q)) = rfc_ack_pairs(b, p, count as nat) {
                        if let Some((_, e)) = rfc_ecn(b, q) {
                            assert(q <= e);
                        }
                    }
                }
            }
        }
    }
}

/// Parsing what `serialize_ack` wrote, minus the type byte and followed by anything,
/// recovers the frame and consumes exactly its body.
pub proof fn theorem_ack_roundtrip(a: SpecAck, rest: Seq<u8>)
    requires
        ack_encodable(a),
        rfc_ack_ranges_valid(a.largest, a.first_range, a.ranges),
    ensures
        ({
            let w = spec_ack_bytes(a);
            &&& w.len() >= 1
            &&& w[0] == spec_ack_type(a)
            &&& rfc_ack(spec_ack_type(a), w.skip(1) + rest) == Ok::<(SpecAck, nat), u64>(
                (a, (w.len() - 1) as nat),
            )
        }),
{
    lemma_ack_type_byte(a);
    lemma_ack_body_parses(a, rest);
}

/// The frame is its one-byte type, then its body (split from `theorem_ack_roundtrip` for the
/// rlimit).
proof fn lemma_ack_type_byte(a: SpecAck)
    ensures
        spec_ack_bytes(a).len() >= 1,
        spec_ack_bytes(a)[0] == spec_ack_type(a),
        spec_ack_bytes(a).skip(1) == spec_ack_body(a),
{
    let ty = spec_ack_type(a);
    lemma_serialize_bytes::<true>(ty);
    assert(spec_varint(ty) =~= seq![ty as u8]);
    assert(spec_ack_bytes(a).skip(1) =~= spec_ack_body(a));
}

/// The body, followed by anything, parses back to `a` and consumes exactly itself (split from
/// `theorem_ack_roundtrip` for the rlimit).
proof fn lemma_ack_body_parses(a: SpecAck, rest: Seq<u8>)
    requires
        ack_encodable(a),
        rfc_ack_ranges_valid(a.largest, a.first_range, a.ranges),
    ensures
        rfc_ack(spec_ack_type(a), spec_ack_body(a) + rest) == Ok::<(SpecAck, nat), u64>(
            (a, spec_ack_body(a).len()),
        ),
{
    // The body's bytes enter only through `lemma_ack_layout`'s decode facts.
    hide(spec_ack_body);
    lemma_ack_layout(a, rest);
}

// =============================================================================
// Executable code
// =============================================================================

/// The varint at offset `off`, with its cost.
pub(crate) fn varint_at(b: &[u8], off: usize) -> (r: (Option<(usize, u64)>, Ghost<nat>))
    requires
        off <= b.len(),
    ensures
        match r.0 {
            Some((n, v)) => {
                &&& rfc_varint_decode(b@.skip(off as int)) == Some((n as nat, v))
                &&& 1 <= n <= b.len() - off
                &&& v <= VARINT_MAX
            },
            None => rfc_varint_decode(b@.skip(off as int)) is None,
        },
        r.1@ <= c_varint(),
{
    let t = slice_subrange(b, off, b.len());
    proof {
        assert(t@ =~= b@.skip(off as int));
        theorem_matches_rfc(t@);
        lemma_parse_bound::<false>(t@);
    }
    parse_varint_w(t)
}

/// `count` (Gap, ACK Range Length) pairs from offset `p`, walking down from `s0`, with the offset after them; `None`
/// when the bytes run out or a computed packet number is negative. Its cost: the buffer's allocation and slots, two
/// varints and a push per range (at least 2 bytes each), and the buffer's free when it is dropped.
fn parse_ack_pairs(b: &[u8], p: usize, count: u64, s0: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: (Option<(CapVec<(u64, u64)>, usize)>, Ghost<nat>))
    requires
        p <= b.len(),
    ensures
        final(bud).n() == old(bud).n(),
        sized() ==> final(bud).asked() <= old(bud).asked() + m_frame_bufs(match r.0 {
            Some((_, off)) => (off - p) as nat,
            None => (b.len() - p) as nat,
        }),
        match r.0 {
            Some((v, off)) => {
                &&& v.wf()
                &&& 2 * v.cap() <= off - p
                &&& r.1@ <= 9 * (off - p) + 1
                &&& rfc_ack_pairs(b@, p as int, count as nat) == Some((v@, off as int))
                &&& rfc_ack_ranges_from(s0 as int, v@)
                &&& off <= b.len()
            },
            None => r.1@ <= 10 * (b.len() - p) + 18 && match rfc_ack_pairs(b@, p as int, count as nat) {
                None => true,
                Some((all, q)) => !rfc_ack_ranges_from(s0 as int, all),
            },
        },
{
    let mut smallest: u64 = s0;
    // An exact buffer (no growth): at most the count, and at most one range per 2 bytes left, so a forged count
    // reserves nothing the frame's bytes do not hold.
    let room = (b.len() - p) / 2;
    let cap = if count < room as u64 {
        count as usize
    } else {
        room
    };
    let mut ranges: CapVec<(u64, u64)> = CapVec::new(cap);
    proof {
        bud.ask(cap as nat * byteq::capvec::slot_bytes::<(u64, u64)>());
        if sized() {
            lemma_sized();
            assert(cap * byteq::capvec::slot_bytes::<(u64, u64)>() <= 16 * cap) by (nonlinear_arith)
                requires
                    byteq::capvec::slot_bytes::<(u64, u64)>() <= 16,
            ;
        }
    }
    let ghost asked1 = bud.asked();
    let ghost mut work: nat = cap as nat + 1;
    let mut off: usize = p;
    let mut i: u64 = 0;
    proof {
        if let Some((all, q)) = rfc_ack_pairs(b@, p as int, count as nat) {
            assert(ranges@ + all =~= all);
        }
    }
    while i < count
        invariant
            bud.asked() == asked1,
            bud.n() == old(bud).n(),
            sized() ==> asked1 <= old(bud).asked() + 16 * cap,
            p <= off <= b.len(),
            i <= count,
            ranges.wf(),
            ranges.cap() == cap,
            cap == count || cap == (b.len() - p) / 2,
            cap <= count,
            2 * cap <= b.len() - p,
            ranges@.len() == i,
            2 * i <= off - p,
            work <= cap + 1 + 17 * i,
            rfc_ack_pairs(b@, p as int, count as nat) == (match rfc_ack_pairs(
                b@,
                off as int,
                (count - i) as nat,
            ) {
                Some((rest, q)) => Some((ranges@ + rest, q)),
                None => None,
            }),
            rfc_ack_ranges_from(s0 as int, ranges@),
            smallest as int == spec_ack_smallest(s0 as int, ranges@),
        decreases count - i,
    {
        let (x1, Ghost(w1)) = varint_at(b, off);
        let (m1, gap) = match x1 {
            Some(x) => x,
            None => {
                proof {
                    assert(rfc_ack_pairs(b@, off as int, (count - i) as nat) is None);
                }
                return (None, Ghost(work + w1 + cap as nat + 1));
            },
        };
        let (x2, Ghost(w2)) = varint_at(b, off + m1);
        proof {
            // the two varints and the push
            work = work + w1 + w2 + 1;
        }
        let (m2, len) = match x2 {
            Some(x) => x,
            None => {
                proof {
                    assert(rfc_ack_pairs(b@, off as int, (count - i) as nat) is None);
                }
                return (None, Ghost(work + cap as nat + 1));
            },
        };
        let ghost x = (gap, len);
        let ghost next = ranges@.push(x);
        proof {
            assert(next.drop_last() =~= ranges@);
            if let Some((rest, q)) = rfc_ack_pairs(b@, (off + m1 + m2) as int, (count - i - 1) as nat) {
                assert(ranges@ + (seq![x] + rest) =~= next + rest);
            }
        }
        if gap + 2 > smallest || len > smallest - gap - 2 {
            proof {
                if let Some((all, q)) = rfc_ack_pairs(b@, p as int, count as nat) {
                    let rest = all.skip(next.len() as int);
                    assert(all =~= next + rest);
                    if rfc_ack_ranges_from(s0 as int, all) {
                        lemma_ranges_prefix(s0 as int, next, rest);
                    }
                }
            }
            return (None, Ghost(work + cap as nat + 1));
        }
        ranges.push((gap, len));
        assert(ranges@ =~= next);
        smallest = smallest - gap - 2 - len;
        off = off + m1 + m2;
        i = i + 1;
    }
    proof {
        assert(ranges@ + Seq::<(u64, u64)>::empty() =~= ranges@);
    }
    (Some((ranges, off)), Ghost(work))
}

/// The three ECN counts from offset `off`, with the offset after them.
fn parse_ecn_at(b: &[u8], off: usize) -> (r: (Option<((u64, u64, u64), usize)>, Ghost<nat>))
    requires
        off <= b.len(),
    ensures
        match r.0 {
            Some((e, q)) => rfc_ecn(b@, off as int) == Some((e, q as int)) && off <= q <= b.len(),
            None => rfc_ecn(b@, off as int) is None,
        },
        r.1@ <= 3 * c_varint(),
{
    let (x, Ghost(w1)) = varint_at(b, off);
    let (k1, e0) = match x {
        Some(x) => x,
        None => return (None, Ghost(w1)),
    };
    let (x, Ghost(w2)) = varint_at(b, off + k1);
    let (k2, e1) = match x {
        Some(x) => x,
        None => return (None, Ghost(w1 + w2)),
    };
    let (x, Ghost(w3)) = varint_at(b, off + k1 + k2);
    let (k3, ce) = match x {
        Some(x) => x,
        None => return (None, Ghost(w1 + w2 + w3)),
    };
    (Some(((e0, e1, ce), off + k1 + k2 + k3)), Ghost(w1 + w2 + w3))
}

/// `parse_ack`'s cost, `n` the bytes consumed (all of them on an error): at most 10 per byte (`parse_ack_pairs`) and seven
/// varints.
pub open spec fn c_ack_dec(n: nat) -> nat {
    10 * n + 80
}

/// An ACK frame of type `ty` from `b`, which starts after the type, with the bytes consumed.
pub fn parse_ack(ty: u64, b: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: (Result<(AckFrame, usize), u64>, Ghost<nat>))
    requires
        ty == FRAME_ACK || ty == FRAME_ACK_ECN,
    ensures
        final(bud).n() == old(bud).n(),
        sized() ==> final(bud).asked() <= old(bud).asked() + m_frame_bufs(match r.0 {
            Ok((_, n)) => n as nat,
            Err(_) => b@.len(),
        }),
        match r.0 {
            Ok((f, n)) => rfc_ack(ty, b@) == Ok::<(SpecAck, nat), u64>((f@, n as nat)) && n
                <= b.len() && r.1@ <= c_ack_dec(n as nat),
            Err(e) => rfc_ack(ty, b@) == Err::<(SpecAck, nat), u64>(e) && r.1@ <= c_ack_dec(b@.len()),
        },
        r.0 matches Err(e) ==> allowed_frame_body_err(ty, b@, e),
{
    proof {
        assert(b@.skip(0) =~= b@);
    }
    let (x, Ghost(w1)) = varint_at(b, 0);
    let (n1, largest) = match x {
        Some(x) => x,
        None => return (Err(FRAME_ENCODING_ERROR), Ghost(w1)),
    };
    let (x, Ghost(w2)) = varint_at(b, n1);
    let (n2, delay) = match x {
        Some(x) => x,
        None => return (Err(FRAME_ENCODING_ERROR), Ghost(w1 + w2)),
    };
    let (x, Ghost(w3)) = varint_at(b, n1 + n2);
    let (n3, count) = match x {
        Some(x) => x,
        None => return (Err(FRAME_ENCODING_ERROR), Ghost(w1 + w2 + w3)),
    };
    let (x, Ghost(w4)) = varint_at(b, n1 + n2 + n3);
    let (n4, first_range) = match x {
        Some(x) => x,
        None => return (Err(FRAME_ENCODING_ERROR), Ghost(w1 + w2 + w3 + w4)),
    };
    let p = n1 + n2 + n3 + n4;
    let ghost wh = w1 + w2 + w3 + w4;
    if first_range > largest {
        return (Err(FRAME_ENCODING_ERROR), Ghost(wh));
    }
    let (x, Ghost(wp)) = parse_ack_pairs(b, p, count, largest - first_range, Tracked(bud));
    let (ranges, off) = match x {
        Some(x) => x,
        None => return (Err(FRAME_ENCODING_ERROR), Ghost(wh + wp)),
    };
    let ghost nr = ranges.cap();
    let ranges = AckRanges::new(ranges);
    if ty == FRAME_ACK_ECN {
        let (x, Ghost(we)) = parse_ecn_at(b, off);
        match x {
            Some((e, q)) => (
                Ok((AckFrame { largest, delay, first_range, ranges, ecn: Some(e) }, q)),
                Ghost(wh + wp + we),
            ),
            // the ranges dropped: their slots and their free
            None => (Err(FRAME_ENCODING_ERROR), Ghost(wh + wp + we + nr + 1)),
        }
    } else {
        (Ok((AckFrame { largest, delay, first_range, ranges, ecn: None }, off)), Ghost(wh + wp))
    }
}

/// Writes the (Gap, ACK Range Length) pairs back to back.
fn put_ranges(r: &AckRanges, out: &mut Vec<u8>)
    requires
        forall|i: int|
            0 <= i < r@.len() ==> (#[trigger] r@[i]).0 <= VARINT_MAX && r@[i].1 <= VARINT_MAX,
    ensures
        final(out)@ == old(out)@ + spec_pairs_bytes(r@),
{
    let ghost head = out@;
    let mut i: usize = 0;
    proof {
        assert(r@.take(0) =~= Seq::<(u64, u64)>::empty());
        assert(head + Seq::<u8>::empty() =~= head);
    }
    while i < r.len()
        invariant
            i <= r@.len(),
            forall|j: int|
                0 <= j < r@.len() ==> (#[trigger] r@[j]).0 <= VARINT_MAX && r@[j].1 <= VARINT_MAX,
            out@ == head + spec_pairs_bytes(r@.take(i as int)),
        decreases r@.len() - i,
    {
        let (gap, len) = r.index(i);
        proof {
            assert(r@.take(i + 1) =~= r@.take(i as int).push(r@[i as int]));
            lemma_pairs_bytes_snoc(r@.take(i as int), r@[i as int]);
            assert(r@[i as int].0 <= VARINT_MAX);
        }
        let ghost before = out@;
        put_varint(gap, out);
        put_varint(len, out);
        proof {
            assert(before + spec_varint(gap) + spec_varint(len) =~= before + spec_pair_bytes(
                (gap, len),
            ));
            assert(head + spec_pairs_bytes(r@.take(i as int)) + spec_pair_bytes((gap, len)) =~= head
                + (spec_pairs_bytes(r@.take(i as int)) + spec_pair_bytes((gap, len))));
        }
        i = i + 1;
    }
    proof {
        assert(r@.take(r@.len() as int) =~= r@);
    }
}

/// Writes the whole ACK frame, type included: 0x03 iff it carries ECN counts.
pub fn serialize_ack(a: &AckFrame, out: &mut Vec<u8>)
    requires
        ack_encodable(a@),
        rfc_ack_ranges_valid(a.largest, a.first_range, a.ranges@),
    ensures
        final(out)@ == old(out)@ + spec_ack_bytes(a@),
{
    hide(rfc_ack_ranges_valid);
    hide(spec_pairs_bytes);
    let ghost x0 = old(out)@;
    let ty = if a.ecn.is_some() {
        FRAME_ACK_ECN
    } else {
        FRAME_ACK
    };
    put_varint(ty, out);
    let ghost x1 = out@;
    put_varint(a.largest, out);
    let ghost x2 = out@;
    put_varint(a.delay, out);
    let ghost x3 = out@;
    put_varint(a.ranges.len() as u64, out);
    let ghost x4 = out@;
    put_varint(a.first_range, out);
    let ghost x5 = out@;
    put_ranges(&a.ranges, out);
    let ghost x6 = out@;
    match a.ecn {
        Some((e0, e1, ce)) => {
            put_varint(e0, out);
            put_varint(e1, out);
            put_varint(ce, out);
        },
        None => {},
    }
    proof {
        let e = spec_ecn_bytes(a.ecn);
        assert(out@ =~= x6 + e);
        // Re-associate `x0 + v1 + ... + v5 + ranges + ecn` one step at a time.
        let t5 = spec_pairs_bytes(a.ranges@) + e;
        let t4 = spec_varint(a.first_range) + t5;
        let t3 = spec_varint(a.ranges@.len() as u64) + t4;
        let t2 = spec_varint(a.delay) + t3;
        let t1 = spec_varint(a.largest) + t2;
        lemma_assoc(x5, spec_pairs_bytes(a.ranges@), e);
        lemma_assoc(x4, spec_varint(a.first_range), t5);
        lemma_assoc(x3, spec_varint(a.ranges@.len() as u64), t4);
        lemma_assoc(x2, spec_varint(a.delay), t3);
        lemma_assoc(x1, spec_varint(a.largest), t2);
        lemma_assoc(x0, spec_varint(ty), t1);
    }
}

} // verus!

#[cfg(feature = "test-support")]
impl From<Vec<(u64, u64)>> for AckRanges {
    fn from(v: Vec<(u64, u64)>) -> Self {
        AckRanges { v: CapVec::from_vec(v) }
    }
}

#[cfg(feature = "test-support")]
impl AckRanges {
    /// Test support: the pairs, in order.
    #[doc(hidden)]
    pub fn to_vec(&self) -> Vec<(u64, u64)> {
        self.v.to_refs().into_iter().copied().collect()
    }
}
