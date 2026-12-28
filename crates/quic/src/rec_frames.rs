//! D19 (QC-6): a sent packet's frames as the record's descriptors (`RecFrame`), the ones `on_acked_frame` and
//! `on_lost_frame` act on. STREAM and CRYPTO keep only their offsets and length (RFC 9000 §13.3: lost data is resent
//! from the stream's own buffer); PADDING, PING, ACK, PATH_CHALLENGE, PATH_RESPONSE and CONNECTION_CLOSE carry nothing
//! to repair (§13.3: ACK and PATH_* are not retransmitted as such; CONNECTION_CLOSE is resent by the close state).
use vstd::prelude::*;

use crate::frame::*;
use crate::sent::{RecFrame, MAX_REC_FRAMES};
use byteq::budget::{tick, Budget};
#[cfg(verus_keep_ghost)]
use byteq::capvec::slot_bytes;
use byteq::capvec::CapVec;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.3
//# Instead, the information that might be carried in frames is
//# sent again in new frames as needed.
/// A frame's descriptor, if it is one a loss or acknowledgment acts on.
pub open spec fn desc_spec(f: SpecFrame) -> Option<RecFrame> {
    match f {
        SpecFrame::Stream { stream_id, offset, data, fin } => Some(
            RecFrame::Stream { id: stream_id, off: offset, len: data.len() as u16, fin },
        ),
        SpecFrame::Crypto { offset, data } => Some(RecFrame::Crypto { off: offset, len: data.len() as u16 }),
        SpecFrame::NewConnectionId { seq, .. } => Some(RecFrame::NewConnectionId { seq }),
        SpecFrame::ResetStream { stream_id, error_code, final_size } => Some(
            RecFrame::ResetStream { id: stream_id, code: error_code, final_size },
        ),
        SpecFrame::StopSending { stream_id, error_code } => Some(RecFrame::StopSending { id: stream_id, code: error_code }),
        SpecFrame::MaxData(m) => Some(RecFrame::MaxData(m)),
        SpecFrame::MaxStreamData { stream_id, max } => Some(RecFrame::MaxStreamData { id: stream_id, max }),
        SpecFrame::MaxStreams { bidi, max } => Some(RecFrame::MaxStreams { bidi, max }),
        SpecFrame::DataBlocked(m) => Some(RecFrame::DataBlocked(m)),
        SpecFrame::StreamDataBlocked { stream_id, max } => Some(RecFrame::StreamDataBlocked { id: stream_id, max }),
        SpecFrame::StreamsBlocked { bidi, max } => Some(RecFrame::StreamsBlocked { bidi, max }),
        SpecFrame::RetireConnectionId(s) => Some(RecFrame::RetireConnectionId(s)),
        SpecFrame::HandshakeDone => Some(RecFrame::HandshakeDone),
        _ => None,
    }
}

/// QC6-CUT: the frame a descriptor stands for, with a zero payload of its length: what the acknowledged and lost
/// handlers act on is the descriptor's fields, and `piece_of(frame_of_desc(d))` is the descriptor's piece.
pub open spec fn frame_of_desc(d: RecFrame) -> SpecFrame {
    match d {
        RecFrame::Stream { id, off, len, fin } => SpecFrame::Stream {
            stream_id: id,
            offset: off,
            data: Seq::new(len as nat, |i: int| 0u8),
            fin,
        },
        RecFrame::Crypto { off, len } => SpecFrame::Crypto { offset: off, data: Seq::new(len as nat, |i: int| 0u8) },
        RecFrame::NewConnectionId { seq } => SpecFrame::NewConnectionId {
            seq,
            retire_prior_to: 0,
            cid: Seq::empty(),
            reset_token: Seq::empty(),
        },
        RecFrame::ResetStream { id, code, final_size } => SpecFrame::ResetStream {
            stream_id: id,
            error_code: code,
            final_size,
        },
        RecFrame::StopSending { id, code } => SpecFrame::StopSending { stream_id: id, error_code: code },
        RecFrame::MaxData(m) => SpecFrame::MaxData(m),
        RecFrame::MaxStreamData { id, max } => SpecFrame::MaxStreamData { stream_id: id, max },
        RecFrame::MaxStreams { bidi, max } => SpecFrame::MaxStreams { bidi, max },
        RecFrame::DataBlocked(m) => SpecFrame::DataBlocked(m),
        RecFrame::StreamDataBlocked { id, max } => SpecFrame::StreamDataBlocked { stream_id: id, max },
        RecFrame::StreamsBlocked { bidi, max } => SpecFrame::StreamsBlocked { bidi, max },
        RecFrame::RetireConnectionId(s) => SpecFrame::RetireConnectionId(s),
        RecFrame::HandshakeDone => SpecFrame::HandshakeDone,
    }
}

/// A descriptor's frame fits and is the one the descriptor came from.
pub proof fn lemma_frame_of_desc(d: RecFrame)
    ensures
        frame_fits(frame_of_desc(d)),
        desc_spec(frame_of_desc(d)) == Some(d),
{
}

/// The tags the connection handlers branch on, as one fact.
pub proof fn lemma_fd_tags(d: RecFrame)
    ensures
        frame_of_desc(d) is HandshakeDone == (d is HandshakeDone),
        frame_of_desc(d) is NewConnectionId == (d is NewConnectionId),
        frame_of_desc(d) is RetireConnectionId == (d is RetireConnectionId),
        frame_of_desc(d) is Crypto == (d is Crypto),
        d matches RecFrame::NewConnectionId { seq } ==> frame_of_desc(d) matches SpecFrame::NewConnectionId { seq: s2, .. }
            && s2 == seq,
        d matches RecFrame::RetireConnectionId(x) ==> frame_of_desc(d) == SpecFrame::RetireConnectionId(x),
{
}

/// The descriptors of `fs`, in order.
pub open spec fn descs(fs: Seq<SpecFrame>) -> Seq<RecFrame>
    decreases fs.len(),
{
    if fs.len() == 0 {
        Seq::empty()
    } else {
        let d = descs(fs.drop_last());
        match desc_spec(fs.last()) {
            Some(x) => d.push(x),
            None => d,
        }
    }
}

/// The descriptors name HANDSHAKE_DONE where the frames do.
pub proof fn lemma_descs_done(fs: Seq<SpecFrame>)
    ensures
        descs(fs).contains(RecFrame::HandshakeDone) == fs.contains(SpecFrame::HandshakeDone),
    decreases fs.len(),
{
    if fs.len() > 0 {
        let (g, x) = (fs.drop_last(), fs.last());
        lemma_descs_done(g);
        assert(fs =~= g.push(x));
        vstd::seq_lib::lemma_seq_contains_after_push(g, x, SpecFrame::HandshakeDone);
        if let Some(d) = desc_spec(x) {
            vstd::seq_lib::lemma_seq_contains_after_push(descs(g), d, RecFrame::HandshakeDone);
            assert((d == RecFrame::HandshakeDone) == (x == SpecFrame::HandshakeDone));
        }
    }
}

/// A frame's data fits a descriptor's 16-bit length.
pub open spec fn frame_fits(f: SpecFrame) -> bool {
    match f {
        SpecFrame::Stream { data, .. } => data.len() <= u16::MAX,
        SpecFrame::Crypto { data, .. } => data.len() <= u16::MAX,
        _ => true,
    }
}

/// The cost of `record_frames_b` on `n` frames: two passes, and the buffer (`CapVec::new`, R8: `c + 1`).
pub open spec fn c_rec_frames(n: nat) -> nat {
    (2 * n + MAX_REC_FRAMES + 3) as nat
}

pub proof fn lemma_descs_len(fs: Seq<SpecFrame>)
    ensures
        descs(fs).len() <= fs.len(),
    decreases fs.len(),
{
    if fs.len() > 0 {
        lemma_descs_len(fs.drop_last());
    }
}

/// QC6-CUT5: the frames of a packet whose frame bytes are under 64 KiB each fit a descriptor (a frame's data is
/// part of its bytes).
pub proof fn lemma_frames_fit(fs: Seq<SpecFrame>)
    requires
        crate::payload::spec_frames_bytes(fs).len() <= u16::MAX,
    ensures
        forall|i: int| 0 <= i < fs.len() ==> frame_fits(#[trigger] fs[i]),
    decreases fs.len(),
{
    if fs.len() > 0 {
        lemma_frames_fit(fs.skip(1));
        assert forall|i: int| 0 <= i < fs.len() implies frame_fits(#[trigger] fs[i]) by {
            if i > 0 {
                assert(fs[i] == fs.skip(1)[i - 1]);
            } else {
                assert(crate::payload::spec_frames_bytes(fs).len() >= spec_frame_bytes(fs[0]).len());
                match fs[0] {
                    SpecFrame::Stream { .. } => {},
                    SpecFrame::Crypto { .. } => {},
                    _ => {},
                }
            }
        }
    }
}

fn desc_of(f: &Frame) -> (r: Option<RecFrame>)
    requires
        frame_fits(f@),
    ensures
        r == desc_spec(f@),
{
    match f {
        Frame::Stream { stream_id, offset, data, fin } => Some(
            RecFrame::Stream { id: *stream_id, off: *offset, len: data.len() as u16, fin: *fin },
        ),
        Frame::Crypto { offset, data } => Some(RecFrame::Crypto { off: *offset, len: data.len() as u16 }),
        Frame::NewConnectionId { seq, .. } => Some(RecFrame::NewConnectionId { seq: *seq }),
        Frame::ResetStream { stream_id, error_code, final_size } => Some(
            RecFrame::ResetStream { id: *stream_id, code: *error_code, final_size: *final_size },
        ),
        Frame::StopSending { stream_id, error_code } => Some(RecFrame::StopSending { id: *stream_id, code: *error_code }),
        Frame::MaxData(m) => Some(RecFrame::MaxData(*m)),
        Frame::MaxStreamData { stream_id, max } => Some(RecFrame::MaxStreamData { id: *stream_id, max: *max }),
        Frame::MaxStreams { bidi, max } => Some(RecFrame::MaxStreams { bidi: *bidi, max: *max }),
        Frame::DataBlocked(m) => Some(RecFrame::DataBlocked(*m)),
        Frame::StreamDataBlocked { stream_id, max } => Some(RecFrame::StreamDataBlocked { id: *stream_id, max: *max }),
        Frame::StreamsBlocked { bidi, max } => Some(RecFrame::StreamsBlocked { bidi: *bidi, max: *max }),
        Frame::RetireConnectionId(s) => Some(RecFrame::RetireConnectionId(*s)),
        Frame::HandshakeDone => Some(RecFrame::HandshakeDone),
        _ => None,
    }
}

/// D19: a packet's frames as an exact buffer of descriptors (`SentRecord::rec_ok`), in O(frames).
pub fn record_frames_b(fs: &[Frame], Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<RecFrame>)
    requires
        fs@.len() <= 0x1_0000,
        forall|i: int| 0 <= i < fs@.len() ==> frame_fits(#[trigger] fs@[i]@),
        descs(fs@.map_values(|f: Frame| f@)).len() <= MAX_REC_FRAMES,
        old(b).n() >= c_rec_frames(fs@.len()),
    ensures
        r.wf(),
        r@ == descs(fs@.map_values(|f: Frame| f@)),
        r.cap() == r@.len(),
        old(b).n() - final(b).n() <= c_rec_frames(fs@.len()),
        final(b).asked() <= old(b).asked() + r@.len() * slot_bytes::<RecFrame>(),
{
    let ghost vs = fs@.map_values(|f: Frame| f@);
    let ghost n0 = b.n();
    let mut n: usize = 0;
    let mut i: usize = 0;
    while i < fs.len()
        invariant
            i <= fs@.len() <= 0x1_0000,
            vs == fs@.map_values(|f: Frame| f@),
            forall|x: int| 0 <= x < fs@.len() ==> frame_fits(#[trigger] fs@[x]@),
            n == descs(vs.take(i as int)).len(),
            n <= i,
            n0 - b.n() == i,
            b.asked() <= old(b).asked(),
            n0 >= c_rec_frames(fs@.len()),
        decreases fs@.len() - i,
    {
        tick(Tracked(b), 1);
        proof {
            assert(vs.take(i + 1).drop_last() =~= vs.take(i as int));
            assert(vs.take(i + 1).last() == fs@[i as int]@);
        }
        if desc_of(&fs[i]).is_some() {
            n = n + 1;
        }
        i = i + 1;
    }
    proof {
        assert(vs.take(fs@.len() as int) =~= vs);
    }
    tick(Tracked(b), (MAX_REC_FRAMES + 1) as u64);
    proof { Budget::ask(b, n as nat * slot_bytes::<RecFrame>()); }
    let mut r = CapVec::new(n);
    let mut j: usize = 0;
    while j < fs.len()
        invariant
            j <= fs@.len() <= 0x1_0000,
            vs == fs@.map_values(|f: Frame| f@),
            forall|x: int| 0 <= x < fs@.len() ==> frame_fits(#[trigger] fs@[x]@),
            n == descs(vs).len(),
            n <= MAX_REC_FRAMES,
            r.wf(),
            r.cap() == n,
            r@ == descs(vs.take(j as int)),
            n0 - b.n() == fs@.len() + MAX_REC_FRAMES + 1 + j,
            b.asked() <= old(b).asked() + n * slot_bytes::<RecFrame>(),
            n0 >= c_rec_frames(fs@.len()),
        decreases fs@.len() - j,
    {
        tick(Tracked(b), 1);
        proof {
            assert(vs.take(j + 1).drop_last() =~= vs.take(j as int));
            assert(vs.take(j + 1).last() == fs@[j as int]@);
            lemma_descs_prefix(vs, j as int + 1);
        }
        match desc_of(&fs[j]) {
            Some(x) => r.push(x),
            None => {},
        }
        j = j + 1;
    }
    proof {
        assert(vs.take(fs@.len() as int) =~= vs);
    }
    r
}

/// A prefix's descriptors are no more than the whole's.
pub proof fn lemma_descs_prefix(fs: Seq<SpecFrame>, k: int)
    requires
        0 <= k <= fs.len(),
    ensures
        descs(fs.take(k)).len() <= descs(fs).len(),
    decreases fs.len(),
{
    if k < fs.len() {
        assert(fs.drop_last().take(k) =~= fs.take(k));
        lemma_descs_prefix(fs.drop_last(), k);
    } else {
        assert(fs.take(k) =~= fs);
    }
}

} // verus!
