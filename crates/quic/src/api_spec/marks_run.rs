//! RFC 9000 §13.3: no packet received makes more count as sent, or as acknowledged, than did (`conn_marks_kept`): frame by frame
//! (`frame_moves`), packet by packet, of the datagram that `conn_took_logged` tells of. (An ACK frame moves records; the report that follows
//! is another call's.)
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::conn_marks::*;
use super::conn_view::SpecConn;
use crate::cid::PeerCids;
#[cfg(verus_keep_ghost)]
use crate::conn::*;
use crate::datagram::{PathId, SpecPlain};
#[cfg(verus_keep_ghost)]
use crate::frame::SpecFrame;
use crate::payload::PacketKind;

verus! {

pub open spec fn rx_marks(q: RxQ, q2: RxQ) -> bool {
    marks_kept(q.streams, q.local_cids, q.peer_cids, q2.streams, q2.local_cids, q2.peer_cids)
}

proof fn lemma_given_marks(p: PeerCids, limit: u64, seq: u64, rpt: u64, cid: Seq<u8>, token: Seq<u8>, p2: PeerCids)
    requires
        new_cid_moves(p, limit, seq, rpt, cid, token, p2),
    ensures
        peer_marks(p, p2),
{
    let (a, b, c) = (p.retire_pending_spec(), p2.retire_pending_spec(), crate::cid::seq_range(p.largest_rpt_spec(), rpt));
    assert forall|s: u64| #[trigger] retire_out(p2, s) implies retire_out(p, s) by {
        if a.contains(s) {
            let i = choose|i: int| 0 <= i < a.len() && a[i] == s;
            assert(b[i] == s);
        }
        if s >= p.largest_rpt_spec() {
            let i = s - p.largest_rpt_spec();
            assert(c[i] == s);
            assert(b[a.len() + i] == s);
        }
    }
}

proof fn lemma_frame_marks(q: RxQ, k: PacketKind, f: SpecFrame, q2: RxQ)
    requires
        frame_moves(q, k, f, q2),
    ensures
        rx_marks(q, q2),
{
    reveal(frame_moves);
    match f {
        SpecFrame::NewConnectionId { seq, retire_prior_to, cid, reset_token } => {
            lemma_given_marks(q.peer_cids, q.cid_limit, seq, retire_prior_to, cid, reset_token, q2.peer_cids);
        },
        SpecFrame::PathResponse(_) => lemma_peer_marks(q.peer_cids, q2.peer_cids),
        _ => {},
    }
}

proof fn lemma_frames_marks(q: RxQ, k: PacketKind, dcid: Seq<u8>, fs: Seq<SpecFrame>, q2: RxQ)
    requires
        frames_run(q, k, dcid, fs, q2),
    ensures
        rx_marks(q, q2),
    decreases fs.len(),
{
    reveal(frames_run);
    if fs.len() > 0 {
        let m = choose|m: RxQ| frames_run(q, k, dcid, fs.drop_last(), m) && #[trigger] frame_runs(m, k, dcid, fs.last(), q2);
        lemma_frames_marks(q, k, dcid, fs.drop_last(), m);
        lemma_frame_marks(m, k, fs.last(), q2);
    }
}

proof fn lemma_packet_marks(v: SpecConn, path: PathId, len: usize, first: Seq<u8>, p: SpecPlain, v2: SpecConn)
    requires
        packet_runs(v, path, len, first, p, v2),
    ensures
        rx_marks(rxq_of(v), rxq_of(v2)),
{
    reveal(packet_runs);
    if packet_taken(v, path, len, first, p) {
        let m = choose|m: RxQ| #[trigger] frames_run(rxq_of(v), p.kind, p.dcid, p.frames, m) && packet_settles(p.kind, m, rxq_of(v2));
        lemma_frames_marks(rxq_of(v), p.kind, p.dcid, p.frames, m);
        lemma_peer_marks(m.peer_cids, rxq_of(v2).peer_cids);
    }
}

proof fn lemma_packets_marks(v: SpecConn, path: PathId, len: usize, first: Seq<u8>, ps: Seq<SpecPlain>, took: Seq<bool>, v2: SpecConn)
    requires
        marks_run(v, path, len, first, ps, took, v2),
    ensures
        rx_marks(rxq_of(v), rxq_of(v2)),
    decreases ps.len(),
{
    reveal(marks_run);
    if ps.len() > 0 {
        let m = choose|m: SpecConn| marks_run(v, path, len, first, ps.drop_last(), took.drop_last(), m) && #[trigger] packet_runs(m, path, len, first, ps.last(), v2);
        lemma_packets_marks(v, path, len, first, ps.drop_last(), took.drop_last(), m);
        lemma_packet_marks(m, path, len, first, ps.last(), v2);
    }
}

/// `on_datagram`, of a connection still open.
pub proof fn lemma_dgram_marks(o: SpecConn, n: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>, took: Seq<bool>)
    requires
        o.v_phase_spec() is Open,
        n.v_phase_spec() is Open,
        ps.len() > 0,
        crate::rfc_conn::conn_took_logged(o, n, path, len, now, ps, err, took),
    ensures
        conn_marks_kept(o, n),
{
    reveal(crate::rfc_conn::conn_took_logged);
    reveal(conn_marked);
    let (v0, i, v) = choose|v0: SpecConn, i: int, v: SpecConn| conn_counted(o, path, len, v0) && #[trigger] marks_from(v0, path, len, ps, i, v, n, err, took);
    lemma_packets_marks(v0, path, len, ps[0].dcid, ps.take(i), took.take(i), v);
    reveal(packet_stops);
    reveal(packets_from);
}

} // verus!
