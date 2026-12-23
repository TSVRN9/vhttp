//! What `conn_inv` says of every datagram sent (`out_log`), in the RFC's terms, whatever happened to the streams since: the
//! packet numbers, the client's credit, and where a stream was reset. Spec only; `Connection::lemma_sent_log` (conn/ev.rs) proves them from `wf`.
use vstd::prelude::*;

use super::conn_view::*;
#[cfg(verus_keep_ghost)]
use crate::ack::ack_contains;
#[cfg(verus_keep_ghost)]
use crate::ack_track::ack_delay_field;
#[cfg(verus_keep_ghost)]
use crate::cid::PeerCids;
#[cfg(verus_keep_ghost)]
use crate::datagram::{SpecOutDatagram, SpecOutPacket};
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use super::grants::*;
#[cfg(verus_keep_ghost)]
use crate::conn::log_pns;
#[cfg(verus_keep_ghost)]
use crate::rfc_conn::log_frames;
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use crate::streams::{is_blocked, tx_init};

verus! {

/// The logged packet numbers of each space only grow, so none is used twice.
#[verifier::opaque]
pub open spec fn pns_once(v: SpecConn) -> bool {
    forall|k: PacketKind, i: int, j: int|
        #![trigger log_pns(v.out_log, k)[i], log_pns(v.out_log, k)[j]]
        0 <= i < j < log_pns(v.out_log, k).len() ==> log_pns(v.out_log, k)[i] < log_pns(v.out_log, k)[j]
}

/// While the streams are there, every byte of stream data ever sent is within the client's credit: its transport parameters
/// (§18.2) and the MAX_DATA, MAX_STREAM_DATA and MAX_STREAMS frames received (`Streams::grants_spec`; that they were received
/// is `credit::credit_ok`). Streams since removed count (§19.9).
#[verifier::opaque]
pub open spec fn sent_within(v: SpecConn) -> bool {
    v.streams.streams matches Some(s) ==> {
        let g = s.grants_spec();
        let fs = log_frames(v.out_log);
        &&& rfc_high_all(fs) <= rfc_max_data(g.fs, g.data)
        // §4.6: a stream we opened is within the count even when its frame carries nothing.
        &&& forall|id: u64| #[trigger] on_stream(fs, id) ==> {
            &&& rfc_high(fs, id) <= rfc_max_stream_data(g.fs, id, tx_init(id, g.bidi, g.uni))
            &&& id % 4 == 3 ==> id / 4 < rfc_max_streams(g.fs, false, g.streams)
            &&& id % 4 == 0 || id % 4 == 3
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.4
//# Final Size:  A variable-length integer indicating the final size of
//# the stream by the RESET_STREAM sender, in units of bytes; see
//# Section 4.5.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-3.3
//# A sender MUST NOT send a STREAM or
//# STREAM_DATA_BLOCKED frame for a stream in the "Reset Sent" state or
//# any terminal state -- that is, after sending a RESET_STREAM frame.
/// Of the frames `fs`, in the order sent: a RESET_STREAM's final size is exactly how far its stream was sent, and no STREAM
/// frame follows its stream's RESET_STREAM (§3.3; nor a STREAM_DATA_BLOCKED, `unblocked`).
pub open spec fn resets_ok(fs: Seq<SpecFrame>) -> bool {
    &&& forall|i: int| 0 <= i < fs.len() ==> (#[trigger] fs[i] matches SpecFrame::ResetStream { stream_id, final_size, .. } ==> final_size
        == rfc_high(fs.take(i), stream_id))
    &&& forall|i: int, k: int| 0 <= k < i < fs.len() ==> (#[trigger] fs[i] matches SpecFrame::Stream { stream_id, .. } ==> !reset_of(#[trigger] fs[k], stream_id))
    &&& forall|i: int, k: int| 0 <= k < i < fs.len() ==> same_code(#[trigger] fs[k], #[trigger] fs[i])
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.3
//# The content of a RESET_STREAM frame MUST NOT change when it is
//# sent again.
/// Two RESET_STREAM frames of one stream carry one code; `resets_ok` has their final sizes, each the bytes sent.
pub open spec fn same_code(f: SpecFrame, g: SpecFrame) -> bool {
    match (f, g) {
        (SpecFrame::ResetStream { stream_id: x, error_code: a, .. }, SpecFrame::ResetStream { stream_id: y, error_code: b, .. }) => x == y ==> a == b,
        _ => true,
    }
}

/// `f` resets stream `id`.
pub open spec fn reset_of(f: SpecFrame, id: u64) -> bool {
    f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id
}

/// `fs` holds no DATA_BLOCKED, STREAM_DATA_BLOCKED or STREAMS_BLOCKED frame.
pub open spec fn unblocked(fs: Seq<SpecFrame>) -> bool {
    forall|i: int| 0 <= i < fs.len() ==> !is_blocked(#[trigger] fs[i])
}

/// `resets_ok` of every frame ever sent, streams since removed included, and none of them reports a limit reached.
#[verifier::opaque]
pub open spec fn resets_exact(v: SpecConn) -> bool {
    resets_ok(log_frames(v.out_log)) && unblocked(log_frames(v.out_log))
}

/// Every ACK frame of `p` is for packet numbers in `got` only.
pub open spec fn pkt_acks(p: SpecOutPacket, got: Set<u64>) -> bool {
    forall|j: int, pn: u64| 0 <= j < p.frames.len() && #[trigger] ack_contains((#[trigger] p.frames[j])->Ack_0, pn) && p.frames[j] is Ack
        ==> got.contains(pn)
}

/// Every ACK frame of the datagram is for packets received in the space it goes in, `i`, `h` and `o` those of each.
pub open spec fn dgram_acks(d: SpecOutDatagram, i: Set<u64>, h: Set<u64>, o: Set<u64>) -> bool {
    forall|n: int| 0 <= n < d.packets.len() ==> pkt_acks(#[trigger] d.packets[n], match d.packets[n].kind {
        PacketKind::Initial => i,
        PacketKind::Handshake => h,
        PacketKind::OneRtt => o,
    })
}

pub open spec fn acks_sound(log: Seq<SpecOutDatagram>, i: Set<u64>, h: Set<u64>, o: Set<u64>) -> bool {
    forall|n: int| 0 <= n < log.len() ==> dgram_acks(#[trigger] log[n], i, h, o)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.1
//# A packet MUST NOT be acknowledged until packet protection has been
//# successfully removed and all frames contained in the packet have been
//# processed.
/// Every ACK frame ever sent is for packets recorded as received in its space (`RecvPns::received_pns`, which a space's
/// discard keeps), with the delay since (`delays_sound`), and every RETIRE_CONNECTION_ID for an ID the client told us to
/// retire or gave us.
#[verifier::opaque]
pub open spec fn acks_known(v: SpecConn) -> bool {
    acks_sound(v.out_log, v.v_recv(PacketKind::Initial).received_pns(), v.v_recv(PacketKind::Handshake).received_pns(),
        v.v_recv(PacketKind::OneRtt).received_pns()) && retires_sound(v.out_log, v.cids.peer_cids)
        && delays_sound(v.out_log, v.v_recv(PacketKind::OneRtt).got_at(), v.hs.local_tp.ack_delay_exponent)
}

/// The packets `ps` were built when the connection's clock read `t`.
#[verifier::opaque]
pub open spec fn all_at(ps: Seq<SpecOutPacket>, t: u64) -> bool {
    forall|i: int| 0 <= i < ps.len() ==> (#[trigger] ps[i]).at == t
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.2.5
//# An endpoint MUST NOT include delays that it
//# does not control when populating the ACK Delay field in an ACK frame.
/// The ACK Delay of each ACK frame of `fs`, in a packet of space `k` built at `at`: in a 1-RTT packet exactly the time from
/// when the largest number it acknowledges was processed (`got`), in units of 2^`exp` microseconds, and 0 below.
#[verifier::opaque]
pub open spec fn frames_delay(fs: Seq<SpecFrame>, k: PacketKind, at: u64, got: Map<u64, u64>, exp: u64) -> bool {
    forall|j: int| 0 <= j < fs.len() ==> ((#[trigger] fs[j]) matches SpecFrame::Ack(a) ==> if k is OneRtt {
        got.contains_key(a.largest) && a.delay == ack_delay_field(at, got[a.largest], exp)
    } else {
        a.delay == 0
    })
}

pub open spec fn dgram_delays(d: SpecOutDatagram, got: Map<u64, u64>, exp: u64) -> bool {
    forall|n: int| 0 <= n < d.packets.len() ==> frames_delay((#[trigger] d.packets[n]).frames, d.packets[n].kind, d.packets[n].at, got, exp)
}

pub open spec fn delays_sound(log: Seq<SpecOutDatagram>, got: Map<u64, u64>, exp: u64) -> bool {
    forall|n: int| 0 <= n < log.len() ==> dgram_delays(#[trigger] log[n], got, exp)
}

/// More received, and `d` sent.
pub proof fn lemma_delays_more(a: Seq<SpecOutDatagram>, b: Seq<SpecOutDatagram>, s: Map<u64, u64>, t: Map<u64, u64>, exp: u64)
    requires
        delays_sound(a, s, exp),
        s.submap_of(t),
        b == a || b.len() == a.len() + 1 && b.drop_last() == a && dgram_delays(b.last(), t, exp),
    ensures
        delays_sound(b, t, exp),
{
    assert forall|n: int| 0 <= n < b.len() implies dgram_delays(#[trigger] b[n], t, exp) by {
        if n < a.len() {
            assert(b[n] == a[n]);
            assert(dgram_delays(a[n], s, exp));
            assert forall|m: int| 0 <= m < b[n].packets.len() implies frames_delay((#[trigger] b[n].packets[m]).frames, b[n].packets[m].kind,
                b[n].packets[m].at, t, exp) by {
                let p = a[n].packets[m];
                assert(frames_delay(p.frames, p.kind, p.at, s, exp));
                reveal(frames_delay);
                assert forall|j: int| 0 <= j < p.frames.len() && p.kind is OneRtt && (#[trigger] p.frames[j]) is Ack implies t.contains_key(p.frames[j]->Ack_0.largest)
                    && t[p.frames[j]->Ack_0.largest] == s[p.frames[j]->Ack_0.largest] by {
                    assert(s.dom().contains(p.frames[j]->Ack_0.largest));
                }
            }
        }
    }
}

/// Every RETIRE_CONNECTION_ID of `fs` is one `q` may send (`PeerCids::may_retire`).
#[verifier::opaque]
pub open spec fn frames_retire(fs: Seq<SpecFrame>, q: PeerCids) -> bool {
    forall|j: int| 0 <= j < fs.len() ==> ((#[trigger] fs[j]) matches SpecFrame::RetireConnectionId(s) ==> q.may_retire(s))
}

pub open spec fn dgram_retires(d: SpecOutDatagram, q: PeerCids) -> bool {
    forall|n: int| 0 <= n < d.packets.len() ==> frames_retire((#[trigger] d.packets[n]).frames, q)
}

pub open spec fn retires_sound(log: Seq<SpecOutDatagram>, q: PeerCids) -> bool {
    forall|n: int| 0 <= n < log.len() ==> dgram_retires(#[trigger] log[n], q)
}

/// What `a` may retire, `b` may.
pub open spec fn retires_more(a: PeerCids, b: PeerCids) -> bool {
    forall|s: u64| #[trigger] a.may_retire(s) ==> b.may_retire(s)
}

/// The client told `a` and `b` to retire the same, and gave them the same IDs.
pub open spec fn told_same(a: PeerCids, b: PeerCids) -> bool {
    a.largest_rpt_spec() == b.largest_rpt_spec() && a.received_cids() == b.received_cids()
}

/// More told and given, and `d` sent.
pub proof fn lemma_retires_more(a: Seq<SpecOutDatagram>, b: Seq<SpecOutDatagram>, q: PeerCids, r: PeerCids)
    requires
        retires_sound(a, q),
        retires_more(q, r),
        b == a || b.len() == a.len() + 1 && b.drop_last() == a && dgram_retires(b.last(), r),
    ensures
        retires_sound(b, r),
{
    assert forall|n: int| 0 <= n < b.len() implies dgram_retires(#[trigger] b[n], r) by {
        if n < a.len() {
            assert(b[n] == a[n]);
            assert(dgram_retires(a[n], q));
            assert forall|m: int| 0 <= m < b[n].packets.len() implies frames_retire((#[trigger] b[n].packets[m]).frames, r) by {
                assert(frames_retire(a[n].packets[m].frames, q));
                reveal(frames_retire);
            }
        }
    }
}

/// More received, and `d` sent.
pub proof fn lemma_acks_more(a: Seq<SpecOutDatagram>, b: Seq<SpecOutDatagram>, s: (Set<u64>, Set<u64>, Set<u64>), t: (Set<u64>, Set<u64>, Set<u64>))
    requires
        acks_sound(a, s.0, s.1, s.2),
        s.0.subset_of(t.0) && s.1.subset_of(t.1) && s.2.subset_of(t.2),
        b == a || b.len() == a.len() + 1 && b.drop_last() == a && dgram_acks(b.last(), t.0, t.1, t.2),
    ensures
        acks_sound(b, t.0, t.1, t.2),
{
    assert forall|n: int| 0 <= n < b.len() implies dgram_acks(#[trigger] b[n], t.0, t.1, t.2) by {
        if n < a.len() {
            assert(b[n] == a[n]);
            assert(dgram_acks(a[n], s.0, s.1, s.2));
        }
    }
}

/// Nothing sent.
pub proof fn lemma_sent_none(v: SpecConn)
    requires
        v.out_log.len() == 0,
    ensures
        pns_once(v),
        sent_within(v),
        resets_exact(v),
        acks_known(v),
{
    reveal(acks_known);
    reveal(resets_exact);
    reveal(pns_once);
    reveal(sent_within);
    reveal_with_fuel(log_pns, 1);
}

} // verus!
