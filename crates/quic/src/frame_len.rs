//! The encoded length of a frame, and of a packet's frames, from the varints' lengths: nothing is serialized. An ACK
//! costs a tick a range and a payload a tick a frame, within the bytes measured (`lemma_ack_ranges_len`).
#[allow(unused_imports)]
use vstd::prelude::*;

use byteq::budget::{tick, Budget};
#[allow(unused_imports)]
use wire::varint::*;

use crate::ack::*;
#[allow(unused_imports)]
use crate::codes::*;
use crate::frame::*;
#[allow(unused_imports)]
use crate::payload::*;

verus! {

/// `varint_len` as the length of the bytes written.
fn vlen(v: u64) -> (n: usize)
    requires
        v <= VARINT_MAX,
    ensures
        n == spec_varint(v).len(),
        1 <= n <= 8,
{
    proof {
        theorem_serialize_matches_rfc(v);
    }
    varint_len(v)
}

/// The type is a one-byte varint.
proof fn lemma_type_len(f: SpecFrame)
    ensures
        spec_varint(spec_frame_type(f)).len() == 1,
{
    lemma_frame_type_small(f);
    theorem_serialize_matches_rfc(spec_frame_type(f));
}

/// The encoded length of a frame that carries data.
fn data_frame_len(f: &Frame) -> (n: usize)
    requires
        frame_wf(f@),
        f@ is Crypto || f@ is Stream || f@ is ConnectionClose,
        spec_frame_bytes(f@).len() <= usize::MAX,
    ensures
        n == spec_frame_bytes(f@).len(),
{
    proof {
        lemma_type_len(f@);
    }
    match f {
        Frame::Crypto { offset, data } => 1 + vlen(*offset) + vlen(data.len() as u64) + data.len(),
        Frame::Stream { stream_id, offset, data, .. } => {
            let o = if *offset > 0 { vlen(*offset) } else { 0 };
            1 + vlen(*stream_id) + o + vlen(data.len() as u64) + data.len()
        },
        Frame::ConnectionClose { app, error_code, frame_type, reason } => {
            let t = if *app { 0 } else { vlen(*frame_type) };
            1 + vlen(*error_code) + t + vlen(reason.len() as u64) + reason.len()
        },
        _ => 0,
    }
}

/// The encoded length of a frame other than an ACK. No loop.
pub fn frame_len(f: &Frame) -> (n: usize)
    requires
        frame_wf(f@),
        !(f@ is Ack),
        f@ is Crypto || f@ is Stream || f@ is ConnectionClose ==> spec_frame_bytes(f@).len() <= usize::MAX,
    ensures
        n == spec_frame_bytes(f@).len(),
{
    proof {
        lemma_type_len(f@);
        lemma_streams_limit();
    }
    match f {
        Frame::Padding | Frame::Ping | Frame::HandshakeDone | Frame::Ack(_) => 1,
        Frame::ResetStream { stream_id, error_code, final_size } => 1 + vlen(*stream_id) + vlen(*error_code) + vlen(*final_size),
        Frame::StopSending { stream_id, error_code } => 1 + vlen(*stream_id) + vlen(*error_code),
        Frame::Crypto { .. } | Frame::Stream { .. } | Frame::ConnectionClose { .. } => data_frame_len(f),
        Frame::MaxData(v) | Frame::DataBlocked(v) | Frame::RetireConnectionId(v) => 1 + vlen(*v),
        Frame::MaxStreamData { stream_id, max } | Frame::StreamDataBlocked { stream_id, max } => 1 + vlen(*stream_id) + vlen(*max),
        Frame::MaxStreams { max, .. } | Frame::StreamsBlocked { max, .. } => 1 + vlen(*max),
        Frame::NewConnectionId { seq, retire_prior_to, cid, .. } => 1 + vlen(*seq) + vlen(*retire_prior_to) + 1 + cid.len() + 16,
        Frame::PathChallenge(_) | Frame::PathResponse(_) => 9,
    }
}

/// A pair takes two bytes at least.
pub proof fn lemma_pairs_len_ge(ps: Seq<(u64, u64)>)
    requires
        forall|i: int| 0 <= i < ps.len() ==> (#[trigger] ps[i]).0 <= VARINT_MAX && ps[i].1 <= VARINT_MAX,
    ensures
        spec_pairs_bytes(ps).len() >= 2 * ps.len(),
    decreases ps.len(),
{
    if ps.len() > 0 {
        let q = ps.drop_last();
        let p = ps.last();
        assert(ps =~= q.push(p));
        lemma_pairs_bytes_snoc(q, p);
        assert(ps[ps.len() - 1].0 <= VARINT_MAX);
        assert forall|i: int| 0 <= i < q.len() implies (#[trigger] q[i]).0 <= VARINT_MAX && q[i].1 <= VARINT_MAX by {
            assert(q[i] == ps[i]);
        }
        lemma_pairs_len_ge(q);
        theorem_serialize_matches_rfc(p.0);
        theorem_serialize_matches_rfc(p.1);
    }
}

/// An ACK's ranges are fewer than its bytes.
pub proof fn lemma_ack_ranges_len(a: SpecAck)
    requires
        ack_encodable(a),
    ensures
        a.ranges.len() + 1 <= spec_ack_bytes(a).len(),
{
    lemma_pairs_len_ge(a.ranges);
    theorem_serialize_matches_rfc(spec_ack_type(a));
}

/// The encoded length of an ACK: a tick a range.
pub fn ack_len_b(a: &AckFrame, Tracked(bud): Tracked<&mut Budget>) -> (n: usize)
    requires
        ack_encodable(a@),
        spec_ack_bytes(a@).len() <= usize::MAX,
        old(bud).n() >= a@.ranges.len(),
    ensures
        n == spec_ack_bytes(a@).len(),
        old(bud).n() - final(bud).n() == a@.ranges.len(),
{
    let ghost rs = a.ranges@;
    proof {
        theorem_serialize_matches_rfc(spec_ack_type(a@));
        assert(rs.take(0) =~= Seq::<(u64, u64)>::empty());
        assert(rs.take(rs.len() as int) =~= rs);
    }
    let e = match a.ecn {
        Some((e0, e1, ce)) => vlen(e0) + vlen(e1) + vlen(ce),
        None => 0,
    };
    let ghost all = spec_ack_bytes(a@).len();
    let mut n: usize = 1 + vlen(a.largest) + vlen(a.delay) + vlen(a.ranges.len() as u64) + vlen(a.first_range) + e;
    let ghost n0 = n as nat;
    proof {
        assert(all == n0 + spec_pairs_bytes(rs).len());
    }
    let mut i: usize = 0;
    while i < a.ranges.len()
        invariant
            rs == a.ranges@,
            i <= rs.len(),
            ack_encodable(a@),
            a@.ranges == rs,
            all <= usize::MAX,
            all == n0 + spec_pairs_bytes(rs).len(),
            n == n0 + spec_pairs_bytes(rs.take(i as int)).len(),
            old(bud).n() >= rs.len(),
            old(bud).n() - bud.n() == i,
        decreases rs.len() - i,
    {
        tick(Tracked(bud), 1);
        let (g, l) = a.ranges.index(i);
        proof {
            assert(rs.take(i + 1) =~= rs.take(i as int).push(rs[i as int]));
            lemma_pairs_bytes_snoc(rs.take(i as int), rs[i as int]);
            assert(a@.ranges[i as int].0 <= VARINT_MAX);
            lemma_pairs_take_len(rs, i + 1);
        }
        n = n + (vlen(g) + vlen(l));
        i = i + 1;
    }
    proof {
        assert(rs.take(i as int) =~= rs);
    }
    n
}

/// A prefix's pairs take no more bytes.
proof fn lemma_pairs_take_len(ps: Seq<(u64, u64)>, k: int)
    requires
        0 <= k <= ps.len(),
    ensures
        spec_pairs_bytes(ps.take(k)).len() <= spec_pairs_bytes(ps).len(),
    decreases ps.len() - k,
{
    if k < ps.len() {
        assert(ps.take(k + 1) =~= ps.take(k).push(ps[k]));
        lemma_pairs_bytes_snoc(ps.take(k), ps[k]);
        lemma_pairs_take_len(ps, k + 1);
    } else {
        assert(ps.take(k) =~= ps);
    }
}

/// The encoded length of any frame, within a tick a byte.
pub fn frame_len_b(f: &Frame, Tracked(bud): Tracked<&mut Budget>) -> (n: usize)
    requires
        frame_wf(f@),
        spec_frame_bytes(f@).len() <= usize::MAX,
        old(bud).n() + 1 >= spec_frame_bytes(f@).len(),
    ensures
        n == spec_frame_bytes(f@).len(),
        old(bud).n() - final(bud).n() < spec_frame_bytes(f@).len(),
{
    proof {
        lemma_type_len(f@);
    }
    match f {
        Frame::Ack(a) => {
            proof {
                lemma_ack_ranges_len(a@);
            }
            ack_len_b(a, Tracked(bud))
        },
        _ => frame_len(f),
    }
}

/// The encoded length of a packet's frames, within a tick a byte.
pub fn frames_len_b(fs: &[Frame], Tracked(bud): Tracked<&mut Budget>) -> (n: usize)
    requires
        forall|i: int| 0 <= i < fs@.len() ==> frame_wf(#[trigger] frames_view(fs@)[i]),
        spec_frames_bytes(frames_view(fs@)).len() <= usize::MAX,
        old(bud).n() >= spec_frames_bytes(frames_view(fs@)).len(),
    ensures
        n == spec_frames_bytes(frames_view(fs@)).len(),
        old(bud).n() - final(bud).n() <= spec_frames_bytes(frames_view(fs@)).len(),
{
    let ghost v = frames_view(fs@);
    let mut n: usize = 0;
    let mut i: usize = 0;
    proof {
        assert(v.skip(0) =~= v);
    }
    while i < fs.len()
        invariant
            i <= fs@.len(),
            v == frames_view(fs@),
            v.len() == fs@.len(),
            forall|j: int| 0 <= j < fs@.len() ==> frame_wf(#[trigger] v[j]),
            spec_frames_bytes(v).len() <= usize::MAX,
            n + spec_frames_bytes(v.skip(i as int)).len() == spec_frames_bytes(v).len(),
            old(bud).n() >= spec_frames_bytes(v).len(),
            old(bud).n() - bud.n() <= n,
        decreases fs@.len() - i,
    {
        proof {
            assert(v.skip(i as int).skip(1) =~= v.skip(i as int + 1));
            assert(v.skip(i as int)[0] == v[i as int]);
            assert(v[i as int] == fs@[i as int]@);
            lemma_type_len(v[i as int]);
        }
        tick(Tracked(bud), 1);
        n = n + frame_len_b(&fs[i], Tracked(bud));
        i += 1;
    }
    proof {
        assert(v.skip(i as int) =~= Seq::<SpecFrame>::empty());
    }
    n
}

/// Each frame takes a byte at least.
pub proof fn lemma_frames_count(s: Seq<SpecFrame>)
    ensures
        s.len() <= spec_frames_bytes(s).len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_type_len(s[0]);
        lemma_frames_count(s.skip(1));
    }
}

} // verus!
