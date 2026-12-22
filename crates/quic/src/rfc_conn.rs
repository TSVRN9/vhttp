//! What a client's frames may and must end the connection with, over the whole connection: the frames received (`g`,
//! each with the packet number space and Destination Connection ID of its packet) and the datagrams sent (`log`) only.
//! `frame_must` is a MUST, or a SHOULD this server treats as one; `frame_may` holds every code an RFC allows.
//! `conn_tied` says that a connection judges the next frame as they do: each step keeps it, so it holds of every state
//! a run reaches.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::ack::{ack_contains, ack_range, spec_ack_smallest, SpecAck};
#[allow(unused_imports)]
use crate::api_spec::conn_view::SpecConn;
#[allow(unused_imports)]
use crate::codes::*;
#[cfg(verus_keep_ghost)]
use crate::conn::{
    conn_counted, conn_frames_judged, frame_ends, frame_moves, frame_runs, frame_stop, frames_end, frames_run, log_pns, packet_runs,
    packet_settles, packet_stops, packet_taken, packets_from, packets_run, pns_built, rxq_of, stream_stop, RxQ,
};
#[allow(unused_imports)]
use crate::datagram::{PathId, SpecOutDatagram, SpecOutPacket, SpecPlain};
#[allow(unused_imports)]
use crate::frame::SpecFrame;
#[allow(unused_imports)]
use crate::lifecycle::Phase;
#[allow(unused_imports)]
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use crate::rfc_close::*;
#[cfg(verus_keep_ghost)]
use crate::streams::is_stream_layer_frame;
#[allow(unused_imports)]
use crate::tp::SpecTp;

verus! {

/// A frame received, with the kind of its packet and the Destination Connection ID the packet names.
pub ghost struct RxFr {
    pub k: PacketKind,
    pub dcid: Seq<u8>,
    pub f: SpecFrame,
}

/// The frames `fs` of a packet of kind `k` sent to `dcid`.
pub open spec fn rx_frames(k: PacketKind, dcid: Seq<u8>, fs: Seq<SpecFrame>) -> Seq<RxFr> {
    Seq::new(fs.len(), |i: int| RxFr { k, dcid, f: fs[i] })
}

pub open spec fn frames_of(g: Seq<RxFr>) -> Seq<SpecFrame> {
    Seq::new(g.len(), |i: int| g[i].f)
}

/// The frames of the packets `ps`, in order.
pub open spec fn packets_frames(ps: Seq<SpecOutPacket>) -> Seq<SpecFrame>
    decreases ps.len(),
{
    if ps.len() == 0 {
        Seq::empty()
    } else {
        packets_frames(ps.drop_last()) + ps.last().frames
    }
}

/// Every frame sent, in order.
pub open spec fn log_frames(log: Seq<SpecOutDatagram>) -> Seq<SpecFrame>
    decreases log.len(),
{
    if log.len() == 0 {
        Seq::empty()
    } else {
        log_frames(log.drop_last()) + packets_frames(log.last().packets)
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.1
//# An endpoint SHOULD treat receipt of an acknowledgment for a packet it
//# did not send as a connection error of type PROTOCOL_VIOLATION, if it
//# is able to detect the condition.
/// `a`, received in space `k`, acknowledges a packet not sent.
pub open spec fn acks_unsent(log: Seq<SpecOutDatagram>, k: PacketKind, a: SpecAck) -> bool {
    exists|pn: u64| #[trigger] ack_contains(a, pn) && !log_pns(log, k).contains(pn)
}

/// Received after `g`, when `log` had been sent, `x` must end the connection, `c` a code for it.
pub open spec fn frame_must(p: SpecTp, g: Seq<RxFr>, log: Seq<SpecOutDatagram>, x: RxFr, c: u64) -> bool {
    match x.f {
        SpecFrame::Ack(a) => c == PROTOCOL_VIOLATION && acks_unsent(log, x.k, a),
        _ => is_stream_layer_frame(x.f) && stream_must(p, frames_of(g), log_frames(log), x.f, c),
    }
}

/// The same, `c` any code an RFC allows for it.
pub open spec fn frame_may(p: SpecTp, g: Seq<RxFr>, log: Seq<SpecOutDatagram>, x: RxFr, c: u64) -> bool {
    match x.f {
        SpecFrame::Ack(a) => c == PROTOCOL_VIOLATION && acks_unsent(log, x.k, a),
        _ => is_stream_layer_frame(x.f) && stream_may(p, frames_of(g), log_frames(log), x.f, c),
    }
}

/// None of the frames `g2` has past `g` must end the connection.
pub open spec fn none_must(p: SpecTp, g: Seq<RxFr>, log: Seq<SpecOutDatagram>, g2: Seq<RxFr>) -> bool {
    &&& g.len() <= g2.len() && g2.take(g.len() as int) == g
    &&& forall|i: int, c: u64| g.len() <= i < g2.len() ==> !#[trigger] frame_must(p, g2.take(i), log, g2[i], c)
}

// ---- The tie ----

pub open spec fn no_stream_frame(s: Seq<SpecFrame>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> !is_stream_layer_frame(#[trigger] s[i])
}

/// `q` judges a frame by what `g` and `log` say: the packets sent, numbered from 0 with no gap; and the streams, once
/// the client's transport parameters made them.
#[verifier::opaque]
pub open spec fn q_tied(p: SpecTp, g: Seq<RxFr>, log: Seq<SpecOutDatagram>, q: RxQ) -> bool {
    &&& forall|k: PacketKind| pns_built(#[trigger] log_pns(log, k), 0, q.next_pn(k))
    &&& match q.streams {
        Some(t) => streams_tied(p, frames_of(g), log_frames(log), t),
        None => no_stream_frame(frames_of(g)) && no_stream_frame(log_frames(log)),
    }
}

/// `q_tied` of a connection, while it is open: from then on no frame is judged.
pub open spec fn conn_tied(v: SpecConn, g: Seq<RxFr>) -> bool {
    v.v_phase_spec() is Open ==> q_tied(v.hs.local_tp@, g, v.out_log, rxq_of(v))
}

/// The walk down an ACK's ranges never goes up.
proof fn lemma_smallest_le(s0: int, r: Seq<(u64, u64)>)
    ensures
        spec_ack_smallest(s0, r) <= s0,
    decreases r.len(),
{
    if r.len() > 0 {
        lemma_smallest_le(s0, r.drop_last());
    }
}

/// No range of an ACK reaches past its Largest Acknowledged.
proof fn lemma_range_le(a: SpecAck, i: int)
    requires
        -1 <= i < a.ranges.len(),
    ensures
        ack_range(a, i).1 <= a.largest,
{
    if i >= 0 {
        lemma_smallest_le(a.largest - a.first_range, a.ranges.take(i));
    }
}

/// With no gap in the numbers sent, an ACK is for a packet not sent iff its Largest Acknowledged is not below the next.
proof fn lemma_acks_unsent(log: Seq<SpecOutDatagram>, k: PacketKind, a: SpecAck, next: u64)
    requires
        pns_built(log_pns(log, k), 0, next),
    ensures
        a.largest >= next ==> acks_unsent(log, k, a),
        acks_unsent(log, k, a) ==> a.largest >= next,
{
    let l = log_pns(log, k);
    if a.largest >= next {
        assert(ack_range(a, -1).1 == a.largest);
        assert(ack_contains(a, a.largest));
        assert(!l.contains(a.largest));
    }
    if acks_unsent(log, k, a) {
        let pn = choose|pn: u64| #[trigger] ack_contains(a, pn) && !l.contains(pn);
        let i = choose|i: int| -1 <= i < a.ranges.len() && (#[trigger] ack_range(a, i)).0 <= pn <= ack_range(a, i).1;
        lemma_range_le(a, i);
        if pn < next {
            assert(l[pn as int] == pn);
        }
    }
}

/// `frame_stop` in a tied state is the RFC's: its code is one `frame_may` allows.
pub proof fn lemma_stop_may(p: SpecTp, g: Seq<RxFr>, log: Seq<SpecOutDatagram>, q: RxQ, x: RxFr, c: u64)
    requires
        q_tied(p, g, log, q),
        frame_stop(q, x.k, x.dcid, x.f) == Some(c),
        x.f is Ack || is_stream_layer_frame(x.f),
    ensures
        frame_may(p, g, log, x, c),
{
    reveal(q_tied);
    reveal(frame_stop);
    if let SpecFrame::Ack(a) = x.f {
        assert(pns_built(log_pns(log, x.k), 0, q.next_pn(x.k)));
        lemma_acks_unsent(log, x.k, a, q.next_pn(x.k));
    } else {
        lemma_streams_judge(p, frames_of(g), log_frames(log), q.streams->0, x.f);
    }
}

/// A frame that ran broke no MUST, and leaves a tied state.
pub proof fn lemma_frame_ran(p: SpecTp, g: Seq<RxFr>, log: Seq<SpecOutDatagram>, q: RxQ, x: RxFr, q2: RxQ)
    requires
        q_tied(p, g, log, q),
        frame_runs(q, x.k, x.dcid, x.f, q2),
    ensures
        q_tied(p, g.push(x), log, q2),
        forall|c: u64| !#[trigger] frame_must(p, g, log, x, c),
{
    reveal(q_tied);
    reveal(frame_stop);
    reveal(frame_moves);
    let (a, s) = (frames_of(g), log_frames(log));
    assert(frames_of(g.push(x)) =~= a.push(x.f));
    assert(forall|k: PacketKind| q2.next_pn(k) == q.next_pn(k));
    if let SpecFrame::Ack(ack) = x.f {
        assert(pns_built(log_pns(log, x.k), 0, q.next_pn(x.k)));
        lemma_acks_unsent(log, x.k, ack, q.next_pn(x.k));
    }
    if is_stream_layer_frame(x.f) {
        let t = q.streams->0;
        lemma_streams_judge(p, a, s, t, x.f);
        lemma_tied_frame(p, a, s, t, x.f, q2.streams->0);
    } else if let Some(t) = q.streams {
        lemma_tied_other(p, a, s, t, x.f);
    }
}

/// `none_must` of one more frame.
proof fn lemma_none_next(p: SpecTp, g: Seq<RxFr>, log: Seq<SpecOutDatagram>, m: Seq<RxFr>, x: RxFr)
    requires
        none_must(p, g, log, m),
        forall|c: u64| !#[trigger] frame_must(p, m, log, x, c),
    ensures
        none_must(p, g, log, m.push(x)),
{
    let g2 = m.push(x);
    assert(g2.take(g.len() as int) =~= m.take(g.len() as int));
    assert forall|i: int, c: u64| g.len() <= i < g2.len() implies !#[trigger] frame_must(p, g2.take(i), log, g2[i], c) by {
        if i < m.len() {
            assert(g2.take(i) =~= m.take(i));
            assert(!frame_must(p, m.take(i), log, m[i], c));
        } else {
            assert(g2.take(i) =~= m);
        }
    }
}

pub proof fn lemma_none_refl(p: SpecTp, g: Seq<RxFr>, log: Seq<SpecOutDatagram>)
    ensures
        none_must(p, g, log, g),
{
    assert(g.take(g.len() as int) =~= g);
}

pub proof fn lemma_none_trans(p: SpecTp, g: Seq<RxFr>, log: Seq<SpecOutDatagram>, m: Seq<RxFr>, g2: Seq<RxFr>)
    requires
        none_must(p, g, log, m),
        none_must(p, m, log, g2),
    ensures
        none_must(p, g, log, g2),
{
    assert(g2.take(g.len() as int) =~= g2.take(m.len() as int).take(g.len() as int));
    assert forall|i: int, c: u64| g.len() <= i < g2.len() implies !#[trigger] frame_must(p, g2.take(i), log, g2[i], c) by {
        if i < m.len() {
            assert(g2.take(i) =~= g2.take(m.len() as int).take(i));
            assert(g2.take(m.len() as int)[i] == g2[i]);
            assert(!frame_must(p, m.take(i), log, m[i], c));
        }
    }
}

/// The frames of a packet that all ran.
pub proof fn lemma_frames_ran(p: SpecTp, g: Seq<RxFr>, log: Seq<SpecOutDatagram>, q: RxQ, k: PacketKind, dcid: Seq<u8>, fs: Seq<SpecFrame>, q2: RxQ)
    requires
        q_tied(p, g, log, q),
        frames_run(q, k, dcid, fs, q2),
    ensures
        q_tied(p, g + rx_frames(k, dcid, fs), log, q2),
        none_must(p, g, log, g + rx_frames(k, dcid, fs)),
    decreases fs.len(),
{
    reveal(frames_run);
    if fs.len() == 0 {
        assert(g + rx_frames(k, dcid, fs) =~= g);
        lemma_none_refl(p, g, log);
    } else {
        let m = choose|m: RxQ| frames_run(q, k, dcid, fs.drop_last(), m) && #[trigger] frame_runs(m, k, dcid, fs.last(), q2);
        lemma_frames_ran(p, g, log, q, k, dcid, fs.drop_last(), m);
        let gm = g + rx_frames(k, dcid, fs.drop_last());
        let x = RxFr { k, dcid, f: fs.last() };
        lemma_frame_ran(p, gm, log, m, x, q2);
        lemma_none_next(p, g, log, gm, x);
        assert(g + rx_frames(k, dcid, fs) =~= gm.push(x));
    }
}

/// `packets_run`, with the frames `add` it processed: those of each packet it did not drop.
#[verifier::opaque]
pub open spec fn packets_got(v: SpecConn, path: PathId, len: usize, first: Seq<u8>, ps: Seq<SpecPlain>, v2: SpecConn, add: Seq<RxFr>) -> bool
    decreases ps.len(),
{
    if ps.len() == 0 {
        v2 == v && add.len() == 0
    } else {
        exists|m: SpecConn, a: Seq<RxFr>|
            packets_got(v, path, len, first, ps.drop_last(), m, a) && #[trigger] packet_got(m, path, len, first, ps.last(), v2, a, add)
    }
}

/// `packet_runs`, taking the frames processed from `a` to `add`.
pub open spec fn packet_got(m: SpecConn, path: PathId, len: usize, first: Seq<u8>, p: SpecPlain, v2: SpecConn, a: Seq<RxFr>, add: Seq<RxFr>) -> bool {
    packet_runs(m, path, len, first, p, v2) && add == a + packet_adds(m, path, len, first, p)
}

/// The frames of `p`, unless `v` drops it.
pub open spec fn packet_adds(v: SpecConn, path: PathId, len: usize, first: Seq<u8>, p: SpecPlain) -> Seq<RxFr> {
    if packet_taken(v, path, len, first, p) {
        rx_frames(p.kind, p.dcid, p.frames)
    } else {
        Seq::empty()
    }
}

/// Every packet run is `packets_got` of some frames, none of which broke a MUST, and the state after them is tied.
pub proof fn lemma_packets_ran(p: SpecTp, g: Seq<RxFr>, log: Seq<SpecOutDatagram>, v: SpecConn, path: PathId, len: usize, first: Seq<u8>, ps: Seq<SpecPlain>, v2: SpecConn) -> (add: Seq<RxFr>)
    requires
        q_tied(p, g, log, rxq_of(v)),
        packets_run(v, path, len, first, ps, v2),
    ensures
        packets_got(v, path, len, first, ps, v2, add),
        q_tied(p, g + add, log, rxq_of(v2)),
        none_must(p, g, log, g + add),
    decreases ps.len(),
{
    reveal(packets_run);
    reveal(packets_got);
    if ps.len() == 0 {
        assert(g + Seq::<RxFr>::empty() =~= g);
        lemma_none_refl(p, g, log);
        Seq::empty()
    } else {
        let y = ps.last();
        let m = choose|m: SpecConn| packets_run(v, path, len, first, ps.drop_last(), m) && #[trigger] packet_runs(m, path, len, first, y, v2);
        let a = lemma_packets_ran(p, g, log, v, path, len, first, ps.drop_last(), m);
        let b = packet_adds(m, path, len, first, y);
        assert(packets_got(v, path, len, first, ps.drop_last(), m, a));
        assert(g + (a + b) =~= (g + a) + b);
        reveal(packet_runs);
        if packet_taken(m, path, len, first, y) {
            let q = choose|q: RxQ| #[trigger] frames_run(rxq_of(m), y.kind, y.dcid, y.frames, q) && packet_settles(y.kind, q, rxq_of(v2));
            lemma_frames_ran(p, g + a, log, rxq_of(m), y.kind, y.dcid, y.frames, q);
            assert(q_tied(p, g + (a + b), log, rxq_of(v2))) by {
                reveal(q_tied);
            }
            lemma_none_trans(p, g, log, g + a, g + (a + b));
        } else {
            assert(g + (a + b) =~= g + a);
        }
        assert(packet_got(m, path, len, first, y, v2, a, a + b));
        a + b
    }
}

} // verus!
