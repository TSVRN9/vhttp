//! Sent-packet records (RFC 9000 §13.1, RFC 9002 §A.1): the recovery's `SentRecord` and its frame descriptors, the
//! ACK range cap and the spec vocabulary over sent packets the connection's piece accounting names. The stores and
//! the packet number allocator are `sent_store::SentStore`'s, inside `recovery::spaces::RecSpaces` (QC-6b).
use vstd::prelude::*;

use crate::ack::*;
use crate::codes::*;
use crate::frame::*;
// Used only in ghost code, which a plain `cargo build` erases.
#[allow(unused_imports)]
use crate::payload::*;

verus! {

// ACK ranges read per incoming frame (D4). Ruling CONN-IF2-R5: each range costs O(log n) (`c_rs_ranges`), so reading every
// range would cost O(d log n), above rule 7's O(d + log n); the older ranges a frame carries past these are ignored and
// their packets later count as lost (RFC 9000 §13.2.3: a receiver omits old ranges at the cost of retransmissions).
pub const MAX_ACK_RANGES_IN: usize = 64;

/// `a` acknowledges `pn` in its First ACK Range or one of the next `MAX_ACK_RANGES_IN`.
pub open spec fn ack_contains_capped(a: SpecAck, pn: u64) -> bool {
    exists|i: int|
        -1 <= i < vstd::math::min(a.ranges.len() as int, MAX_ACK_RANGES_IN as int) && (#[trigger] ack_range(
            a,
            i,
        )).0 <= pn <= ack_range(a, i).1
}

/// One ack-eliciting packet in flight. `frames` holds only the retransmittable frames: every
/// frame but PADDING, PING, ACK, CONNECTION_CLOSE, PATH_CHALLENGE and PATH_RESPONSE. `size`
/// is the packet's length on the wire (`out_packet_len`).
#[cfg_attr(feature = "test-support", derive(Debug, PartialEq, Eq))]
pub struct SentPacket {
    pub pn: u64,
    pub time: u64,
    pub size: u64,
    pub ack_eliciting: bool,
    pub frames: Vec<Frame>,
}

pub struct SpecSentPacket {
    pub pn: u64,
    pub time: u64,
    pub size: u64,
    pub ack_eliciting: bool,
    pub frames: Seq<SpecFrame>,
}

impl View for SentPacket {
    type V = SpecSentPacket;

    open spec fn view(&self) -> SpecSentPacket {
        SpecSentPacket {
            pn: self.pn,
            time: self.time,
            size: self.size,
            ack_eliciting: self.ack_eliciting,
            frames: frames_view(self.frames@),
        }
    }
}

/// Some record in `s` has packet number `pn`.
pub open spec fn has_pn(s: Seq<SentPacket>, pn: u64) -> bool {
    exists|i: int| 0 <= i < s.len() && (#[trigger] s[i]).pn == pn
}

/// Packet numbers strictly ascending.
pub open spec fn ascending(s: Seq<SentPacket>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> (#[trigger] s[i]).pn < (#[trigger] s[j]).pn
}

/// The records of `s` that `a` acknowledges (within the range cap), in order.
pub open spec fn acked_of(a: SpecAck, s: Seq<SentPacket>) -> Seq<SentPacket>
    decreases s.len(),
{
    if s.len() == 0 {
        s
    } else if ack_contains_capped(a, s.last().pn) {
        acked_of(a, s.drop_last()).push(s.last())
    } else {
        acked_of(a, s.drop_last())
    }
}

/// The records of `s` that `a` does not acknowledge, in order.
pub open spec fn unacked_of(a: SpecAck, s: Seq<SentPacket>) -> Seq<SentPacket>
    decreases s.len(),
{
    if s.len() == 0 {
        s
    } else if ack_contains_capped(a, s.last().pn) {
        unacked_of(a, s.drop_last())
    } else {
        unacked_of(a, s.drop_last()).push(s.last())
    }
}

// =====================================================================================================================
// The record type recovery holds (wt-6 D10, D19; F-QREC rulings R1, R5): a record holds frame descriptors, never
// payload bytes.
// =====================================================================================================================

/// D19: the retransmittable frames a record holds at most (the packet builder's cap, `collect_others`).
pub const MAX_REC_FRAMES: usize = 16;

/// D19: one retransmittable frame, as a descriptor. STREAM and CRYPTO bytes stay in their `SendStream` (RFC 9000
/// §2.2: a lost piece is resent from the stream's own buffer at its offsets), a NEW_CONNECTION_ID's CID and token in
/// `LocalCids.active`; the other kinds are a few integers. 32 bytes (pinned by `global layout`).
#[derive(Clone, Copy)]
pub enum RecFrame {
    Stream { id: u64, off: u64, len: u16, fin: bool },
    Crypto { off: u64, len: u16 },
    NewConnectionId { seq: u64 },
    ResetStream { id: u64, code: u64, final_size: u64 },
    StopSending { id: u64, code: u64 },
    MaxData(u64),
    MaxStreamData { id: u64, max: u64 },
    MaxStreams { bidi: bool, max: u64 },
    DataBlocked(u64),
    StreamDataBlocked { id: u64, max: u64 },
    StreamsBlocked { bidi: bool, max: u64 },
    RetireConnectionId(u64),
    HandshakeDone,
}

/// Its own `CapVec` slot: a `Copy` value owns no allocation, so a record's frames are one buffer of
/// `MAX_REC_FRAMES` descriptors at most, freed in one deallocation.
impl byteq::capvec::Elem for RecFrame {
    type S = RecFrame;

    open spec fn get(s: RecFrame) -> Option<RecFrame> {
        Some(s)
    }

    open spec fn vacant(s: RecFrame) -> bool {
        true
    }

    fn blank() -> (s: RecFrame) {
        RecFrame::HandshakeDone
    }

    proof fn lemma_cloned(a: RecFrame, b: RecFrame) {
    }

    fn put(x: RecFrame) -> (s: RecFrame) {
        x
    }

    fn peek(s: &RecFrame) -> (r: &RecFrame) {
        s
    }

    fn take(s: &mut RecFrame) -> (r: RecFrame) {
        *s
    }
}

impl byteq::capvec::Plain for RecFrame {
    proof fn lemma_get(s: RecFrame) {
    }
}

/// One packet in flight as recovery sees it (wt-6 D4, D10, D13, D19): packet number, send time, exact on-wire size,
/// path, the path slot's epoch at the send, whether it is ack-eliciting or a path datagram (OD6), whether an
/// acknowledged range lies just below it (D10: it starts a new persistent-congestion run), and its retransmittable
/// frames as descriptors.
pub struct SentRecord {
    pub pn: u64,
    pub time: u64,
    pub size: u64,
    pub path: u64,
    pub epoch: u32,
    pub ack_eliciting: bool,
    pub path_datagram: bool,
    pub acked_before: bool,
    pub frames: byteq::capvec::CapVec<RecFrame>,
}

impl SentRecord {
    /// D19: the frames are an exact buffer of at most `MAX_REC_FRAMES` descriptors.
    pub open spec fn rec_ok(&self) -> bool {
        &&& self.frames.wf()
        &&& self.frames.cap() == self.frames@.len()
        &&& self.frames@.len() <= MAX_REC_FRAMES
    }
}

} // verus!
