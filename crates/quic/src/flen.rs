//! What a frame, and a packet's frames, take on the wire, computed from their fields: nothing is written or allocated.
//! One unit per frame and one per ACK range, so at most one per byte measured.
use byteq::budget::{tick, Budget};
use byteq::list::List;
use vstd::prelude::*;
use wire::varint::*;

use crate::ack::*;
#[allow(unused_imports)]
use crate::codes::*;
#[cfg(verus_keep_ghost)]
use crate::codec_c::lemma_vlen;
use crate::frame::*;
use crate::payload::*;

verus! {

/// `spec_varint(v)`'s length.
fn vl(v: u64) -> (n: usize)
    requires
        v <= VARINT_MAX,
    ensures
        n == spec_varint(v).len(),
        1 <= n <= 8,
{
    proof {
        lemma_vlen(v);
        lemma_serialize_bytes::<true>(v);
    }
    varint_len(v)
}

/// Each pair takes 2 to 16 bytes.
pub proof fn lemma_pairs_len(s: Seq<(u64, u64)>)
    requires
        forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).0 <= VARINT_MAX && s[i].1 <= VARINT_MAX,
    ensures
        2 * s.len() <= spec_pairs_bytes(s).len() <= 16 * s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_vlen(s[0].0);
        lemma_vlen(s[0].1);
        let t = s.skip(1);
        assert forall|i: int| 0 <= i < t.len() implies (#[trigger] t[i]).0 <= VARINT_MAX && t[i].1 <= VARINT_MAX by {
            assert(t[i] == s[i + 1]);
        }
        lemma_pairs_len(t);
    }
}

/// The ranges' bytes, a unit per range.
fn pairs_len(r: &AckRanges, Tracked(b): Tracked<&mut Budget>) -> (n: usize)
    requires
        forall|i: int| 0 <= i < r@.len() ==> (#[trigger] r@[i]).0 <= VARINT_MAX && r@[i].1 <= VARINT_MAX,
        r@.len() <= 0x1_0000,
        old(b).n() >= r@.len(),
    ensures
        n == spec_pairs_bytes(r@).len(),
        old(b).n() - final(b).n() == r@.len(),
{
    let mut n: usize = 0;
    let mut i: usize = 0;
    assert(r@.take(0) =~= Seq::<(u64, u64)>::empty());
    while i < r.len()
        invariant
            i <= r@.len() <= 0x1_0000,
            forall|j: int| 0 <= j < r@.len() ==> (#[trigger] r@[j]).0 <= VARINT_MAX && r@[j].1 <= VARINT_MAX,
            n == spec_pairs_bytes(r@.take(i as int)).len(),
            n <= 16 * i,
            old(b).n() >= r@.len(),
            old(b).n() - b.n() == i,
        decreases r@.len() - i,
    {
        tick(Tracked(b), 1);
        let (gap, len) = r.index(i);
        proof {
            assert(r@.take(i + 1) =~= r@.take(i as int).push(r@[i as int]));
            lemma_pairs_bytes_snoc(r@.take(i as int), r@[i as int]);
        }
        n = n + (vl(gap) + vl(len));
        i = i + 1;
    }
    assert(r@.take(r@.len() as int) =~= r@);
    n
}

/// `spec_ack_bytes(a@)`'s length.
fn ack_len(a: &AckFrame, Tracked(b): Tracked<&mut Budget>) -> (n: usize)
    requires
        ack_encodable(a@),
        a.ranges@.len() <= 0x1_0000,
        old(b).n() >= a.ranges@.len(),
    ensures
        n == spec_ack_bytes(a@).len(),
        old(b).n() - final(b).n() == a.ranges@.len(),
        n >= 1 + 2 * a.ranges@.len(),
{
    hide(spec_pairs_bytes);
    hide(spec_varint);
    let ty = if a.ecn.is_some() {
        FRAME_ACK_ECN
    } else {
        FRAME_ACK
    };
    proof {
        lemma_pairs_len(a.ranges@);
    }
    let p = pairs_len(&a.ranges, Tracked(b));
    let e = match a.ecn {
        Some((e0, e1, ce)) => vl(e0) + vl(e1) + vl(ce),
        None => 0,
    };
    assert(e == spec_ecn_bytes(a@.ecn).len());
    vl(ty) + vl(a.largest) + vl(a.delay) + vl(a.ranges.len() as u64) + vl(a.first_range) + p + e
}

/// The ACK ranges after the first that the frame carries.
pub open spec fn n_ranges(f: SpecFrame) -> nat {
    match f {
        SpecFrame::Ack(a) => a.ranges.len(),
        _ => 0,
    }
}

/// `frame_size` of a frame other than an ACK: no loop.
pub fn flat_size(f: &Frame) -> (n: usize)
    requires
        frame_wf(f@),
        !(f@ is Ack),
    ensures
        n == spec_frame_bytes(f@).len(),
        n >= 1,
{
    hide(spec_varint);
    assert(MAX_STREAMS_LIMIT <= VARINT_MAX) by (compute);
    let t = vl(frame_type_of(f));
    let d = match f {
        Frame::ResetStream { stream_id, error_code, final_size } => vl(*stream_id) + vl(*error_code) + vl(*final_size),
        Frame::StopSending { stream_id, error_code } => vl(*stream_id) + vl(*error_code),
        Frame::Crypto { offset, data } => vl(*offset) + vl(data.len() as u64),
        Frame::Stream { stream_id, offset, data, .. } => vl(*stream_id) + (if *offset > 0 { vl(*offset) } else { 0 })
            + vl(data.len() as u64),
        Frame::MaxData(v) => vl(*v),
        Frame::MaxStreamData { stream_id, max } => vl(*stream_id) + vl(*max),
        Frame::MaxStreams { max, .. } => vl(*max),
        Frame::DataBlocked(v) => vl(*v),
        Frame::StreamDataBlocked { stream_id, max } => vl(*stream_id) + vl(*max),
        Frame::StreamsBlocked { max, .. } => vl(*max),
        Frame::NewConnectionId { seq, retire_prior_to, cid, .. } => vl(*seq) + vl(*retire_prior_to) + 17,
        Frame::RetireConnectionId(v) => vl(*v),
        Frame::PathChallenge(_) => 8,
        Frame::PathResponse(_) => 8,
        Frame::ConnectionClose { app, error_code, frame_type, reason } => vl(*error_code)
            + (if *app { 0 } else { vl(*frame_type) }) + vl(reason.len() as u64),
        _ => 0,
    };
    let v = match f {
        Frame::Crypto { data, .. } => data.len(),
        Frame::Stream { data, .. } => data.len(),
        Frame::NewConnectionId { cid, .. } => cid.len(),
        Frame::ConnectionClose { reason, .. } => reason.len(),
        _ => 0,
    };
    assert(d + v == spec_frame_body(f@).len());
    assert(v <= VARINT_MAX);
    t + d + v
}

/// `spec_frame_bytes(f@)`'s length: at most a unit per byte.
pub fn frame_size(f: &Frame, Tracked(b): Tracked<&mut Budget>) -> (n: usize)
    requires
        frame_wf(f@),
        n_ranges(f@) <= 0x1_0000,
        old(b).n() >= 1 + n_ranges(f@),
    ensures
        n == spec_frame_bytes(f@).len(),
        old(b).n() - final(b).n() == 1 + n_ranges(f@),
        old(b).n() - final(b).n() <= n,
{
    hide(spec_varint);
    tick(Tracked(b), 1);
    if let Frame::Ack(a) = f {
        return ack_len(a, Tracked(b));
    }
    flat_size(f)
}

/// The frames' bytes, at most a unit each.
pub fn frames_size(fs: &List<Frame>, Tracked(b): Tracked<&mut Budget>) -> (n: usize)
    requires
        forall|i: int| 0 <= i < fs@.len() ==> frame_wf(#[trigger] frames_view(fs@)[i]),
        spec_frames_bytes(frames_view(fs@)).len() <= 0x1_0000,
        old(b).n() >= spec_frames_bytes(frames_view(fs@)).len(),
    ensures
        n == spec_frames_bytes(frames_view(fs@)).len(),
        old(b).n() - final(b).n() <= n,
{
    hide(spec_frame_bytes);
    let ghost s = frames_view(fs@);
    let ghost all = spec_frames_bytes(s).len();
    let mut n: usize = 0;
    let mut i: usize = 0;
    assert(s.skip(0) =~= s);
    while i < fs.len()
        invariant
            i <= fs@.len(),
            s == frames_view(fs@),
            forall|i: int| 0 <= i < fs@.len() ==> frame_wf(#[trigger] s[i]),
            all == spec_frames_bytes(s).len(),
            all <= 0x1_0000,
            n + spec_frames_bytes(s.skip(i as int)).len() == all,
            old(b).n() >= all,
            old(b).n() - b.n() <= n,
        decreases fs@.len() - i,
    {
        proof {
            assert(s.skip(i as int).skip(1) =~= s.skip(i as int + 1));
            assert(s.skip(i as int)[0] == s[i as int]);
            lemma_ack_small(s[i as int]);
        }
        let k = frame_size(&fs[i], Tracked(b));
        n = n + k;
        i += 1;
    }
    assert(s.skip(i as int) =~= Seq::<SpecFrame>::empty());
    n
}

/// Every frame takes a byte.
pub proof fn lemma_frames_count(fs: Seq<SpecFrame>)
    ensures
        fs.len() <= spec_frames_bytes(fs).len(),
    decreases fs.len(),
{
    if fs.len() > 0 {
        lemma_frame_type_small(fs[0]);
        lemma_vlen(spec_frame_type(fs[0]));
        lemma_frames_count(fs.skip(1));
    }
}

/// An ACK frame has at least two bytes per range, and every frame one.
pub proof fn lemma_ack_small(f: SpecFrame)
    requires
        frame_wf(f),
    ensures
        spec_frame_bytes(f).len() >= 1 + 2 * n_ranges(f),
{
    lemma_frame_type_small(f);
    lemma_vlen(spec_frame_type(f));
    if let SpecFrame::Ack(a) = f {
        lemma_pairs_len(a.ranges);
    }
}

} // verus!
