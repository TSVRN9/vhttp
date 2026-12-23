//! What a client's frames may and must end the connection with, over the whole connection: the packets received
//! (`rx_log`, whose frames are `g`, each with its packet's number space and Destination Connection ID) and the datagrams
//! sent (`log`) only.
//! `frame_must` is a MUST, or a SHOULD this server treats as one; `frame_may` holds every code an RFC allows.
//! `conn_tied` says that a connection judges the next frame as they do: each step keeps it, so it holds of every state
//! a run reaches.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::ack::{ack_contains, ack_range, spec_ack_smallest, SpecAck};
#[allow(unused_imports)]
use crate::api_spec::conn_view::{RxPkt, SpecConn};
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_vocab::unfold;
#[cfg(verus_keep_ghost)]
use crate::api_spec::p9c::close_carries;
#[allow(unused_imports)]
use crate::codes::*;
#[cfg(verus_keep_ghost)]
use crate::conn::{
    conn_cids_ok, conn_close_kept, conn_counted, conn_credit_kept, conn_frames_judged, ended_by, conn_ids_kept, conn_ids_sent, conn_judges_kept, conn_no_revival, conn_peer_inv, conn_peer_step, conn_rec_kept, conn_tp_kept, frame_ends, frame_moves, frame_runs, frame_stop, frames_end, frames_run, got_at_most, got_none, in_tail, log_pns,
    packet_runs, packet_settles, packet_stops, packet_taken, packets_frames, packets_from, past_floor, packets_pns, packets_run, plain_frames, pns_built,
    polled_placed, rxq_of, RxQ,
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
use crate::rfc_acks::{rx_at, times_from, acks_after, conn_got_in, lemma_acks_after_rx, lemma_acks_after_tx, lemma_retire_told, retire_by, rx_has};
#[cfg(verus_keep_ghost)]
use crate::rfc_cids::*;
#[cfg(verus_keep_ghost)]
use crate::rfc_close::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::credit::{credit_ok, lemma_credit_close, lemma_credit_new, lemma_credit_open, lemma_credit_same};
#[cfg(verus_keep_ghost)]
use crate::rfc_crypto::*;
#[cfg(verus_keep_ghost)]
use crate::streams::is_stream_layer_frame;
#[allow(unused_imports)]
use crate::tp::SpecTp;

verus! {

/// What the handshake fixes: the transport parameters we sent, and the client's handshake connection ID.
pub ghost struct Ends {
    pub us: SpecTp,
    pub cs: Seq<u8>,
}

pub open spec fn ends_of(v: SpecConn) -> Ends {
    Ends { us: v.hs.local_tp@, cs: v.hs.ids@.client_scid }
}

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

pub open spec fn pkt_frames(x: RxPkt) -> Seq<RxFr> {
    rx_frames(x.p.kind, x.p.dcid, x.p.frames)
}

/// The packet, with its first `n` frames only.
pub open spec fn pkt_cut(x: RxPkt, n: int) -> RxPkt {
    RxPkt { p: SpecPlain { frames: x.p.frames.take(n), ..x.p }, ..x }
}

/// The frames of the packets `l`, in order.
pub open spec fn rx_of(l: Seq<RxPkt>) -> Seq<RxFr>
    decreases l.len(),
{
    if l.len() == 0 {
        Seq::empty()
    } else {
        rx_of(l.drop_last()) + pkt_frames(l.last())
    }
}

pub proof fn lemma_rx_cat(a: Seq<RxPkt>, b: Seq<RxPkt>)
    ensures
        rx_of(a + b) == rx_of(a) + rx_of(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(rx_of(a) + Seq::<RxFr>::empty() =~= rx_of(a));
    } else {
        lemma_rx_cat(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        assert(rx_of(a + b) =~= rx_of(a) + rx_of(b));
    }
}

pub open spec fn frames_of(g: Seq<RxFr>) -> Seq<SpecFrame> {
    Seq::new(g.len(), |i: int| g[i].f)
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
pub open spec fn frame_must(p: Ends, g: Seq<RxFr>, log: Seq<SpecOutDatagram>, x: RxFr, c: u64) -> bool {
    match x.f {
        SpecFrame::Ack(a) => c == PROTOCOL_VIOLATION && acks_unsent(log, x.k, a),
        SpecFrame::NewConnectionId { .. } => new_cid_must(p.cs, p.us.active_connection_id_limit, frames_of(g), x.f, c),
        SpecFrame::RetireConnectionId(seq) => retire_must(log_frames(log), seq, c),
        _ => is_stream_layer_frame(x.f) && stream_must(p.us, frames_of(g), log_frames(log), x.f, c),
    }
}

/// The same, `c` any code an RFC allows for it.
pub open spec fn frame_may(p: Ends, g: Seq<RxFr>, log: Seq<SpecOutDatagram>, x: RxFr, c: u64) -> bool {
    match x.f {
        SpecFrame::Ack(a) => c == PROTOCOL_VIOLATION && acks_unsent(log, x.k, a),
        SpecFrame::NewConnectionId { .. } => new_cid_may(p.cs, p.us.active_connection_id_limit, frames_of(g), x.f, c),
        SpecFrame::RetireConnectionId(seq) => retire_may(p.us.initial_source_connection_id, log_frames(log), x.dcid, seq, c),
        SpecFrame::Crypto { .. } => crypto_may(g, x, c),
        _ => is_stream_layer_frame(x.f) && stream_may(p.us, frames_of(g), log_frames(log), x.f, c),
    }
}

/// None of the frames `g2` has past `g` must end the connection.
pub open spec fn none_must(p: Ends, g: Seq<RxFr>, log: Seq<SpecOutDatagram>, g2: Seq<RxFr>) -> bool {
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
pub open spec fn q_tied(p: Ends, g: Seq<RxFr>, log: Seq<SpecOutDatagram>, q: RxQ) -> bool {
    &&& forall|k: PacketKind| pns_built(#[trigger] log_pns(log, k), 0, q.next_pn(k))
    &&& match q.streams {
        Some(t) => streams_tied(p.us, frames_of(g), log_frames(log), t),
        None => no_stream_frame(frames_of(g)) && no_stream_frame(log_frames(log)),
    }
    &&& cids_tied(p, frames_of(g), log_frames(log), q)
    &&& levels_tied(g, q)
}

/// The CRYPTO stream of each level not discarded.
pub open spec fn levels_tied(g: Seq<RxFr>, q: RxQ) -> bool {
    forall|k: PacketKind| q.opens(k) ==> crypto_tied(g, k, #[trigger] q.crx(k))
}

/// A step that receives no CRYPTO frame: TLS may have read, and a level may be discarded, for good.
pub open spec fn levels_kept(q: RxQ, q2: RxQ) -> bool {
    forall|k: PacketKind| q2.opens(k) ==> q.opens(k) && #[trigger] q2.crx(k).wf() && q2.crx(k).inserted_frames() == q.crx(k).inserted_frames()
}

proof fn lemma_levels_kept(g: Seq<RxFr>, q: RxQ, q2: RxQ)
    requires
        levels_tied(g, q),
        levels_kept(q, q2),
    ensures
        levels_tied(g, q2),
{
    assert forall|k: PacketKind| q2.opens(k) implies crypto_tied(g, k, #[trigger] q2.crx(k)) by {
        assert(q2.crx(k).wf());
        assert(crypto_tied(g, k, q.crx(k)));
        lemma_crypto_kept(g, k, q.crx(k), q2.crx(k));
    }
}

/// Each level of a new connection.
pub open spec fn levels_fresh(q: RxQ) -> bool {
    forall|k: PacketKind| #[trigger] q.crx(k).wf() && q.crx(k).inserted_frames().len() == 0
}

/// Both sides' connection IDs, by the frames received (`a`) and sent (`s`).
pub open spec fn cids_tied(p: Ends, a: Seq<SpecFrame>, s: Seq<SpecFrame>, q: RxQ) -> bool {
    &&& q.cid_limit == p.us.active_connection_id_limit
    &&& peer_tied(p.cs, q.cid_limit, a, q.peer_cids)
    &&& local_tied(p.us.initial_source_connection_id, s, q.local_cids)
}

/// They stand over a step that receives and sends no connection ID frame.
proof fn lemma_cids_kept(p: Ends, a: Seq<SpecFrame>, s: Seq<SpecFrame>, old: SpecConn, new: SpecConn)
    requires
        cids_tied(p, a, s, rxq_of(old)),
        conn_cids_ok(old),
        conn_cids_ok(new),
        conn_ids_kept(old, new),
        ends_of(new) == ends_of(old),
    ensures
        cids_tied(p, a, s, rxq_of(new)),
{
    lemma_peer_kept(p.cs, rxq_of(old).cid_limit, a, old.cids.peer_cids, new.cids.peer_cids);
    old.cids.local_cids.lemma_drawn();
    new.cids.local_cids.lemma_drawn();
    lemma_local_kept(p.us.initial_source_connection_id, s, old.cids.local_cids, new.cids.local_cids);
}

/// The records of a new connection.
pub open spec fn conn_cids_fresh(v: SpecConn) -> bool {
    let (l, q) = (v.cids.local_cids, v.cids.peer_cids);
    &&& conn_cids_ok(v)
    &&& l.sent_spec().len() == 0
    &&& ends_of(v).us.initial_source_connection_id == Some(l.issued()[0])
    &&& q.entries().len() <= ends_of(v).us.active_connection_id_limit
    &&& q.zero_len_spec() == (ends_of(v).cs.len() == 0)
    &&& q.largest_rpt_spec() == 0
    &&& q.received_cids() == Map::<u64, (Seq<u8>, Option<[u8; 16]>)>::empty().insert(0u64, (ends_of(v).cs, None))
}

proof fn lemma_levels_fresh(v: SpecConn)
    requires
        levels_fresh(rxq_of(v)),
        v.rx_log.len() == 0,
    ensures
        levels_tied(rx_of(v.rx_log), rxq_of(v)),
{
    let q = rxq_of(v);
    assert(rx_of(v.rx_log) =~= Seq::<RxFr>::empty());
    assert forall|k: PacketKind| q.opens(k) implies crypto_tied(rx_of(v.rx_log), k, #[trigger] q.crx(k)) by {
        assert(q.crx(k).wf());
        lemma_crypto_new(k, q.crx(k));
    }
}

proof fn lemma_cids_fresh(v: SpecConn)
    requires
        conn_cids_fresh(v),
        v.out_log.len() == 0,
        v.rx_log.len() == 0,
    ensures
        cids_tied(ends_of(v), frames_of(rx_of(v.rx_log)), log_frames(v.out_log), rxq_of(v)),
{
    assert(frames_of(rx_of(v.rx_log)) =~= Seq::<SpecFrame>::empty());
    lemma_peer_new(ends_of(v).cs, rxq_of(v).cid_limit, v.cids.peer_cids);
    lemma_local_new(ends_of(v).us.initial_source_connection_id, v.cids.local_cids);
}

/// What was received was judged as the RFCs say (`conn_lawful`), and while the connection is open the next frame will be
/// (`q_tied`).
pub open spec fn conn_tied(v: SpecConn) -> bool {
    &&& conn_cids_ok(v)
    &&& conn_lawful(v)
    &&& acks_after(v.out_log, v.rx_log, v.hs.local_tp.ack_delay_exponent)
    // §4: what was sent is within the credit received.
    &&& credit_ok(v)
    &&& v.v_phase_spec() is Open ==> q_tied(ends_of(v), rx_of(v.rx_log), v.out_log, rxq_of(v))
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
pub proof fn lemma_stop_may(p: Ends, g: Seq<RxFr>, log: Seq<SpecOutDatagram>, q: RxQ, x: RxFr, c: u64)
    requires
        q_tied(p, g, log, q),
        frame_stop(q, x.k, x.dcid, x.f) == Some(c),
        crate::frame::frame_wf(x.f),
        past_floor(q, x.k, x.f),
        q.opens(x.k),
    ensures
        frame_may(p, g, log, x, c),
{
    reveal(q_tied);
    reveal(frame_stop);
    if let SpecFrame::Ack(a) = x.f {
        assert(pns_built(log_pns(log, x.k), 0, q.next_pn(x.k)));
        lemma_acks_unsent(log, x.k, a, q.next_pn(x.k));
    } else if x.f is NewConnectionId {
        lemma_new_cid_may(p.cs, q.cid_limit, frames_of(g), q.peer_cids, x.f, c);
    } else if let SpecFrame::RetireConnectionId(seq) = x.f {
        lemma_retire_may(p.us.initial_source_connection_id, log_frames(log), q.local_cids, x.dcid, seq, c);
    } else if let SpecFrame::Crypto { offset, data } = x.f {
        assert(crypto_tied(g, x.k, q.crx(x.k)));
        lemma_crypto_may(g, q.crx(x.k), x, offset, data);
    } else {
        lemma_streams_judge(p.us, frames_of(g), log_frames(log), q.streams->0, x.f);
    }
}

/// A frame that ran broke no MUST, and leaves a tied state.
pub proof fn lemma_frame_ran(p: Ends, g: Seq<RxFr>, log: Seq<SpecOutDatagram>, q: RxQ, x: RxFr, q2: RxQ)
    requires
        q.opens(x.k),
        q_tied(p, g, log, q),
        frame_runs(q, x.k, x.dcid, x.f, q2),
    ensures
        q_tied(p, g.push(x), log, q2),
        q2.opens(x.k),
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
        lemma_streams_judge(p.us, a, s, t, x.f);
        lemma_tied_frame(p.us, a, s, t, x.f, q2.streams->0);
    } else if let Some(t) = q.streams {
        lemma_tied_other(p.us, a, s, t, x.f);
    }
    if x.f is NewConnectionId {
        lemma_new_cid_ran(p.cs, q.cid_limit, a, q.peer_cids, x.f, q2.peer_cids);
    } else {
        lemma_peer_other(p.cs, q.cid_limit, a, q.peer_cids, x.f);
        if x.f is PathResponse {
            lemma_peer_kept(p.cs, q.cid_limit, a.push(x.f), q.peer_cids, q2.peer_cids);
        }
    }
    if let SpecFrame::RetireConnectionId(seq) = x.f {
        lemma_retire_ran(p.us.initial_source_connection_id, s, q.local_cids, x.dcid, seq);
        lemma_local_kept(p.us.initial_source_connection_id, s, q.local_cids, q2.local_cids);
    }
    assert forall|k: PacketKind| q2.opens(k) implies crypto_tied(g.push(x), k, #[trigger] q2.crx(k)) by {
        assert(crypto_tied(g, k, q.crx(k)));
        if x.f is Crypto && k == x.k {
            lemma_crypto_ran(g, q.crx(k), x, x.f->Crypto_offset, x.f->Crypto_data, q2.crx(k));
        } else {
            lemma_crypto_other(g, k, q.crx(k), x);
        }
    }
}

/// `none_must` of one more frame.
proof fn lemma_none_next(p: Ends, g: Seq<RxFr>, log: Seq<SpecOutDatagram>, m: Seq<RxFr>, x: RxFr)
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

pub proof fn lemma_none_refl(p: Ends, g: Seq<RxFr>, log: Seq<SpecOutDatagram>)
    ensures
        none_must(p, g, log, g),
{
    assert(g.take(g.len() as int) =~= g);
}

pub proof fn lemma_none_trans(p: Ends, g: Seq<RxFr>, log: Seq<SpecOutDatagram>, m: Seq<RxFr>, g2: Seq<RxFr>)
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
pub proof fn lemma_frames_ran(p: Ends, g: Seq<RxFr>, log: Seq<SpecOutDatagram>, q: RxQ, k: PacketKind, dcid: Seq<u8>, fs: Seq<SpecFrame>, q2: RxQ)
    requires
        q.opens(k),
        q_tied(p, g, log, q),
        frames_run(q, k, dcid, fs, q2),
    ensures
        q_tied(p, g + rx_frames(k, dcid, fs), log, q2),
        q2.opens(k),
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

/// `packets_run`, with the packets `add` it processed: those it did not drop.
#[verifier::opaque]
pub open spec fn packets_got(v: SpecConn, path: PathId, len: usize, now: u64, sent: nat, first: Seq<u8>, ps: Seq<SpecPlain>, v2: SpecConn, add: Seq<RxPkt>) -> bool
    decreases ps.len(),
{
    if ps.len() == 0 {
        v2 == v && add.len() == 0
    } else {
        exists|m: SpecConn, a: Seq<RxPkt>|
            packets_got(v, path, len, now, sent, first, ps.drop_last(), m, a) && #[trigger] packet_got(m, path, len, now, sent, first, ps.last(), v2, a, add)
    }
}

/// `packet_runs`, taking the packets processed from `a` to `add`.
pub open spec fn packet_got(m: SpecConn, path: PathId, len: usize, now: u64, sent: nat, first: Seq<u8>, p: SpecPlain, v2: SpecConn, a: Seq<RxPkt>, add: Seq<RxPkt>) -> bool {
    &&& packet_runs(m, path, len, first, p, v2)
    &&& add == if packet_taken(m, path, len, first, p) { a.push(RxPkt { path, now, sent, p }) } else { a }
}

/// Every packet run is `packets_got` of some packets.
proof fn lemma_packets_got(v: SpecConn, path: PathId, len: usize, now: u64, sent: nat, first: Seq<u8>, ps: Seq<SpecPlain>, v2: SpecConn) -> (add: Seq<RxPkt>)
    requires
        packets_run(v, path, len, first, ps, v2),
    ensures
        packets_got(v, path, len, now, sent, first, ps, v2, add),
    decreases ps.len(),
{
    reveal(packets_run);
    reveal(packets_got);
    if ps.len() == 0 {
        Seq::empty()
    } else {
        let y = ps.last();
        let m = choose|m: SpecConn| packets_run(v, path, len, first, ps.drop_last(), m) && #[trigger] packet_runs(m, path, len, first, y, v2);
        let a = lemma_packets_got(v, path, len, now, sent, first, ps.drop_last(), m);
        let add = if packet_taken(m, path, len, first, y) { a.push(RxPkt { path, now, sent, p: y }) } else { a };
        assert(packet_got(m, path, len, now, sent, first, y, v2, a, add));
        add
    }
}

/// A packet of a level discarded is dropped.
proof fn lemma_taken_opens(v: SpecConn, path: PathId, len: usize, first: Seq<u8>, p: SpecPlain)
    requires
        packet_taken(v, path, len, first, p),
    ensures
        rxq_of(v).opens(p.kind),
{
    unfold::lemma_unfold_v_gate_spec(v, path, len, p);
}

/// None of the packets' frames broke a MUST, and the state after them is tied.
proof fn lemma_packets_ran(p: Ends, l: Seq<RxPkt>, log: Seq<SpecOutDatagram>, v: SpecConn, path: PathId, len: usize, now: u64, sent: nat, first: Seq<u8>, ps: Seq<SpecPlain>, v2: SpecConn, add: Seq<RxPkt>)
    requires
        q_tied(p, rx_of(l), log, rxq_of(v)),
        packets_got(v, path, len, now, sent, first, ps, v2, add),
    ensures
        q_tied(p, rx_of(l + add), log, rxq_of(v2)),
        none_must(p, rx_of(l), log, rx_of(l + add)),
        forall|i: int| 0 <= i < add.len() ==> (#[trigger] add[i]).sent == sent,
    decreases ps.len(),
{
    reveal(packets_got);
    if ps.len() == 0 {
        assert(l + add =~= l);
        lemma_none_refl(p, rx_of(l), log);
    } else {
        let y = ps.last();
        let (m, a) = choose|m: SpecConn, a: Seq<RxPkt>|
            packets_got(v, path, len, now, sent, first, ps.drop_last(), m, a) && #[trigger] packet_got(m, path, len, now, sent, first, y, v2, a, add);
        lemma_packets_ran(p, l, log, v, path, len, now, sent, first, ps.drop_last(), m, a);
        reveal(packet_runs);
        if packet_taken(m, path, len, first, y) {
            let q = choose|q: RxQ| #[trigger] frames_run(rxq_of(m), y.kind, y.dcid, y.frames, q) && packet_settles(y.kind, q, rxq_of(v2));
            let g = rx_of(l + a);
            lemma_taken_opens(m, path, len, first, y);
            lemma_frames_ran(p, g, log, rxq_of(m), y.kind, y.dcid, y.frames, q);
            assert((l + add).drop_last() =~= l + a);
            assert(rx_of(l + add) == g + pkt_frames(RxPkt { path, now, sent, p: y }));
            assert(q_tied(p, rx_of(l + add), log, rxq_of(v2))) by {
                reveal(q_tied);
                let q2 = rxq_of(v2);
                lemma_peer_kept(p.cs, q.cid_limit, frames_of(rx_of(l + add)), q.peer_cids, q2.peer_cids);
                lemma_local_kept(p.us.initial_source_connection_id, log_frames(log), q.local_cids, q2.local_cids);
                assert forall|k: PacketKind| q2.opens(k) implies crypto_tied(rx_of(l + add), k, #[trigger] q2.crx(k)) by {
                    assert(crypto_tied(rx_of(l + add), k, q.crx(k)));
                }
            }
            lemma_none_trans(p, rx_of(l), log, g, rx_of(l + add));
        }
    }
}

// ---- The invariant: every frame received was judged as the RFCs say ----

/// None of the frames of the packets `l` broke a MUST, each judged by the frames before it and what had been sent.
pub open spec fn all_judged(p: Ends, l: Seq<RxPkt>, log: Seq<SpecOutDatagram>) -> bool {
    forall|i: int| 0 <= i < l.len() ==> pkt_judged(p, #[trigger] l.take(i), log, l[i])
}

pub open spec fn pkt_judged(p: Ends, l: Seq<RxPkt>, log: Seq<SpecOutDatagram>, x: RxPkt) -> bool {
    x.sent <= log.len() && none_must(p, rx_of(l), log.take(x.sent as int), rx_of(l) + pkt_frames(x))
}

/// Over the packets received and the datagrams sent: `end` is the frame of the last packet that ended the connection, if
/// a frame did, and the code recorded is one for it, with no reason text (no code: the connection closed silently). No
/// frame before it, and none at all if `end` is `None`, broke a MUST.
pub open spec fn lawful_at(v: SpecConn, end: Option<int>) -> bool {
    let (p, l, log) = (ends_of(v), v.rx_log, v.out_log);
    match end {
        None => all_judged(p, l, log),
        Some(j) => {
            let (l0, x) = (l.drop_last(), l.last());
            &&& !(v.v_phase_spec() is Open)
            &&& l.len() > 0 && 0 <= j < x.p.frames.len() && x.sent <= log.len()
            &&& all_judged(p, l0, log)
            &&& match v.v_close_spec() {
                Some((app, c, why)) => !app && why == Seq::<u8>::empty() && rx_judged(p, rx_of(l0), log.take(x.sent as int), pkt_frames(pkt_cut(x, j + 1)), Some(c)),
                None => rx_judged(p, rx_of(l0), log.take(x.sent as int), pkt_frames(pkt_cut(x, j + 1)), None),
            }
        },
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-11
//# An endpoint that detects an error SHOULD signal the existence of that
//# error to its peer.
/// D1 and D2 (docs/master-theorem.md) for frames, of every state a connection reaches: a frame that breaks a MUST was the last
/// one processed, and ended the connection with a code an RFC gives for it.
#[verifier::opaque]
pub open spec fn conn_lawful(v: SpecConn) -> bool {
    exists|end: Option<int>| #[trigger] lawful_at(v, end)
}

proof fn lemma_judged_longer(p: Ends, l: Seq<RxPkt>, log: Seq<SpecOutDatagram>, log2: Seq<SpecOutDatagram>)
    requires
        all_judged(p, l, log),
        log.len() <= log2.len() && log2.take(log.len() as int) == log,
    ensures
        all_judged(p, l, log2),
{
    assert forall|i: int| 0 <= i < l.len() implies pkt_judged(p, #[trigger] l.take(i), log2, l[i]) by {
        assert(pkt_judged(p, l.take(i), log, l[i]));
        assert(log2.take(l[i].sent as int) =~= log.take(l[i].sent as int));
    }
}

/// A step that receives no packet, and keeps the close of a connection that had ended.
pub proof fn lemma_lawful_kept(old: SpecConn, new: SpecConn)
    requires
        conn_lawful(old),
        conn_close_kept(old, new),
        new.rx_log == old.rx_log,
        old.out_log.len() <= new.out_log.len() && new.out_log.take(old.out_log.len() as int) == old.out_log,
        ends_of(new) == ends_of(old),
    ensures
        conn_lawful(new),
{
    reveal(conn_lawful);
    let end = choose|end: Option<int>| #[trigger] lawful_at(old, end);
    let (p, l) = (ends_of(old), old.rx_log);
    match end {
        None => lemma_judged_longer(p, l, old.out_log, new.out_log),
        Some(_) => {
            lemma_judged_longer(p, l.drop_last(), old.out_log, new.out_log);
            let n = l.last().sent as int;
            assert(new.out_log.take(n) =~= old.out_log.take(n));
        },
    }
    assert(lawful_at(new, end));
}

/// `lemma_lawful_kept` of a step that sends nothing.
pub proof fn lemma_lawful_same(old: SpecConn, new: SpecConn)
    requires
        conn_lawful(old),
        conn_close_kept(old, new),
        new.rx_log == old.rx_log,
        new.out_log == old.out_log,
        ends_of(new) == ends_of(old),
    ensures
        conn_lawful(new),
{
    assert(new.out_log.take(old.out_log.len() as int) =~= old.out_log);
    lemma_lawful_kept(old, new);
}

/// While the connection is open no frame has ended it.
pub proof fn lemma_lawful_open(v: SpecConn)
    requires
        conn_lawful(v),
        v.v_phase_spec() is Open,
    ensures
        all_judged(ends_of(v), v.rx_log, v.out_log),
{
    reveal(conn_lawful);
}

pub proof fn lemma_lawful_new(v: SpecConn)
    requires
        v.rx_log.len() == 0,
    ensures
        conn_lawful(v),
{
    reveal(conn_lawful);
    assert(lawful_at(v, None));
}

/// The packets `l0 + a`, `a` received when all of `log` had been sent.
proof fn lemma_judged_more(p: Ends, l0: Seq<RxPkt>, a: Seq<RxPkt>, log: Seq<SpecOutDatagram>)
    requires
        all_judged(p, l0, log),
        forall|i: int| 0 <= i < a.len() ==> (#[trigger] a[i]).sent == log.len(),
        none_must(p, rx_of(l0), log, rx_of(l0 + a)),
    ensures
        all_judged(p, l0 + a, log),
    decreases a.len(),
{
    let l = l0 + a;
    assert(log.take(log.len() as int) =~= log);
    if a.len() == 0 {
        assert(l =~= l0);
    } else {
        let (b, x) = (a.drop_last(), a.last());
        lemma_rx_cat(l0, b);
        assert(l.drop_last() =~= l0 + b);
        assert(l.last() == x);
        let (g0, g1, g2) = (rx_of(l0), rx_of(l0 + b), rx_of(l));
        assert(g2 == g1 + pkt_frames(x));
        assert(g2.take(g1.len() as int) =~= g1);
        lemma_none_split(p, g0, log, g1, g2);
        assert forall|i: int| 0 <= i < b.len() implies (#[trigger] b[i]).sent == log.len() by {
            assert(b[i] == a[i]);
        }
        lemma_judged_more(p, l0, b, log);
        assert(a[a.len() - 1].sent == log.len());
        assert forall|i: int| 0 <= i < l.len() implies pkt_judged(p, #[trigger] l.take(i), log, l[i]) by {
            if i < l.len() - 1 {
                assert(l.take(i) =~= (l0 + b).take(i));
                assert(l[i] == (l0 + b)[i]);
                assert(pkt_judged(p, (l0 + b).take(i), log, (l0 + b)[i]));
            } else {
                assert(l.take(i) =~= l0 + b);
            }
        }
    }
}

/// `none_must` from `g0` to `g2`, cut at `g1`.
proof fn lemma_none_split(p: Ends, g0: Seq<RxFr>, log: Seq<SpecOutDatagram>, g1: Seq<RxFr>, g2: Seq<RxFr>)
    requires
        none_must(p, g0, log, g2),
        g0.len() <= g1.len() <= g2.len(),
        g2.take(g1.len() as int) == g1,
    ensures
        none_must(p, g0, log, g1),
        none_must(p, g1, log, g2),
{
    assert(g1.take(g0.len() as int) =~= g2.take(g0.len() as int));
    assert forall|i: int, c: u64| g0.len() <= i < g1.len() implies !#[trigger] frame_must(p, g1.take(i), log, g1[i], c) by {
        assert(g1.take(i) =~= g2.take(i));
        assert(!frame_must(p, g2.take(i), log, g2[i], c));
    }
}

// ---- How each step of a connection keeps it ----

/// Received after `g` when `log` had been sent, none of the frames `add` broke a MUST; but if one closed the connection
/// (`end`, the code) it is the last, and the code is one for it.
pub open spec fn rx_judged(p: Ends, g: Seq<RxFr>, log: Seq<SpecOutDatagram>, add: Seq<RxFr>, end: Option<u64>) -> bool {
    match end {
        None => none_must(p, g, log, g + add),
        Some(c) => add.len() > 0 && none_must(p, g, log, g + add.drop_last()) && frame_may(p, g + add.drop_last(), log, add.last(), c),
    }
}

/// The clock past an op at `now`: it never goes back.
pub open spec fn clock_after(old: u64, now: u64) -> u64 {
    if now > old { now } else { old }
}

/// `on_datagram`'s clause on what it processed: `rx_log` grows by exactly the packets it did not drop (`packets_from`),
/// the last of them the one that ended the connection, if one did, each at the clock, which moved to `now`.
#[verifier::opaque]
pub open spec fn conn_rx_logged(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<u64>) -> bool {
    &&& new.v_now_spec() == clock_after(old.v_now_spec(), now)
    &&& if old.v_phase_spec() is Open && ps.len() > 0 {
        exists|v0: SpecConn, n: int, v: SpecConn, a: Seq<RxPkt>| #[trigger] rx_logged_by(old, new, path, len, new.v_now_spec(), ps, err, v0, n, v, a)
    } else {
        new.rx_log == old.rx_log
    }
}

pub open spec fn rx_logged_by(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<u64>, v0: SpecConn, n: int, v: SpecConn, a: Seq<RxPkt>) -> bool {
    &&& conn_counted(old, path, len, v0)
    &&& packets_from(v0, path, len, ps, n, v, new, err)
    &&& packets_got(v0, path, len, now, old.out_log.len(), ps[0].dcid, ps.take(n), v, a)
    &&& new.rx_log == old.rx_log + if n < ps.len() && !(new.v_phase_spec() is Open) { a.push(RxPkt { path, now, sent: old.out_log.len(), p: ps[n] }) } else { a }
}

/// The numbers received between `v` and `v2` are of packets of `add`.
pub open spec fn got_added(v: SpecConn, v2: SpecConn, add: Seq<RxPkt>) -> bool {
    forall|k: PacketKind, n: u64| #[trigger] v2.v_recv(k).received_pns().contains(n) ==> v.v_recv(k).received_pns().contains(n) || rx_has(add, k, n)
}

/// `t2`'s times are `t`'s, or those of 1-RTT packets of `add`.
pub open spec fn at_added(t: Map<u64, u64>, t2: Map<u64, u64>, add: Seq<RxPkt>) -> bool {
    forall|n: u64| #[trigger] t2.contains_key(n) ==> t.contains_key(n) && t2[n] == t[n] || rx_at(add, n, t2[n])
}

pub open spec fn conn_at(v: SpecConn) -> Map<u64, u64> {
    v.v_recv(PacketKind::OneRtt).got_at()
}

/// `at_added` past one packet more: `p`, if a number joined.
proof fn lemma_at_step(t: Map<u64, u64>, t1: Map<u64, u64>, t2: Map<u64, u64>, a: Seq<RxPkt>, x: RxPkt)
    requires
        at_added(t, t1, a),
        times_from(t1, t2, x.now),
        x.p.kind is OneRtt || t2.dom().subset_of(t1.dom()),
        forall|n: u64| #[trigger] t2.contains_key(n) ==> t1.contains_key(n) || n == x.p.pn,
    ensures
        at_added(t, t2, a.push(x)),
{
    assert forall|n: u64| #[trigger] t2.contains_key(n) implies t.contains_key(n) && t2[n] == t[n] || rx_at(a.push(x), n, t2[n]) by {
        if t1.contains_key(n) {
            assert(t2[n] == t1[n]);
            if !(t.contains_key(n) && t1[n] == t[n]) {
                assert(rx_at(a, n, t1[n]));
                let j = choose|j: int| 0 <= j < a.len() && (#[trigger] a[j]).p.kind is OneRtt && a[j].p.pn == n && a[j].now == t1[n];
                assert(a.push(x)[j] == a[j]);
            }
        } else {
            assert(t2.dom().contains(n));
            assert(a.push(x)[a.len() as int] == x);
        }
    }
}

/// The numbers and the times agree, as `got_at_most` and `got_none` read them.
proof fn lemma_at_got(v: SpecConn, v2: SpecConn, p: SpecPlain)
    requires
        got_at_most(v, v2, p),
    ensures
        p.kind is OneRtt || conn_at(v2).dom().subset_of(conn_at(v).dom()),
        forall|n: u64| #[trigger] conn_at(v2).contains_key(n) ==> conn_at(v).contains_key(n) || n == p.pn,
{
    let k = PacketKind::OneRtt;
    v.v_recv(k).lemma_got_at();
    v2.v_recv(k).lemma_got_at();
    assert forall|n: u64| #[trigger] conn_at(v2).contains_key(n) implies conn_at(v).contains_key(n) || p.kind is OneRtt && n == p.pn by {
        assert(v2.v_recv(k).received_pns().contains(n));
        assert(v.v_recv(k).received_pns().contains(n) ==> conn_at(v).dom().contains(n));
    }
}

proof fn lemma_got_added(v: SpecConn, path: PathId, len: usize, now: u64, sent: nat, first: Seq<u8>, ps: Seq<SpecPlain>, v2: SpecConn, add: Seq<RxPkt>)
    requires
        packets_got(v, path, len, now, sent, first, ps, v2, add),
    ensures
        got_added(v, v2, add),
        v2.v_now_spec() == v.v_now_spec(),
        now == v2.v_now_spec() ==> at_added(conn_at(v), conn_at(v2), add),
    decreases ps.len(),
{
    reveal(packets_got);
    if ps.len() > 0 {
        let p = ps.last();
        let (m, a) = choose|m: SpecConn, a: Seq<RxPkt>|
            packets_got(v, path, len, now, sent, first, ps.drop_last(), m, a) && #[trigger] packet_got(m, path, len, now, sent, first, p, v2, a, add);
        lemma_got_added(v, path, len, now, sent, first, ps.drop_last(), m, a);
        reveal(packet_runs);
        if packet_taken(m, path, len, first, p) {
            lemma_at_got(m, v2, p);
            if now == v2.v_now_spec() {
                lemma_at_step(conn_at(v), conn_at(m), conn_at(v2), a, RxPkt { path, now, sent, p });
            }
        }
        assert forall|k: PacketKind, n: u64| #[trigger] v2.v_recv(k).received_pns().contains(n) implies v.v_recv(k).received_pns().contains(n)
            || rx_has(add, k, n) by {
            if m.v_recv(k).received_pns().contains(n) {
                if !v.v_recv(k).received_pns().contains(n) {
                    assert(rx_has(a, k, n));
                    let j = choose|j: int| 0 <= j < a.len() && (#[trigger] a[j]).p.kind == k && a[j].p.pn == n;
                    assert(add[j] == a[j]);
                }
            } else {
                assert(add[add.len() - 1].p == p);
            }
        }
    }
}

/// The datagram's packets logged: `a` those that ran, up to `v`, and `last` the one that stopped it.
proof fn lemma_got_logged(old: SpecConn, new: SpecConn, v: SpecConn, a: Seq<RxPkt>, l: Seq<RxPkt>, last: Option<SpecPlain>, path: PathId, now: u64)
    requires
        conn_got_in(old),
        got_added(old, v, a),
        at_added(conn_at(old), conn_at(v), a),
        now == new.v_now_spec(),
        match last {
            Some(p) if !(new.v_phase_spec() is Open) => got_at_most(v, new, p) && l == old.rx_log + a.push(RxPkt { path, now, sent: old.out_log.len(), p }),
            _ => got_none(v, new) && l == old.rx_log + a,
        },
    ensures
        conn_got_in(SpecConn { rx_log: l, ..new }),
{
    let new2 = SpecConn { rx_log: l, ..new };
    assert forall|k: PacketKind, n: u64| #[trigger] new2.v_recv(k).received_pns().contains(n) implies rx_has(l, k, n) by {
        unfold::lemma_unfold_v_recv(new, k);
        unfold::lemma_unfold_v_recv(new2, k);
        assert(new.v_recv(k).received_pns().contains(n));
        let h = old.rx_log.len() as int;
        if v.v_recv(k).received_pns().contains(n) {
            if old.v_recv(k).received_pns().contains(n) {
                assert(rx_has(old.rx_log, k, n));
                let j = choose|j: int| 0 <= j < h && (#[trigger] old.rx_log[j]).p.kind == k && old.rx_log[j].p.pn == n;
                assert(l[j] == old.rx_log[j]);
            } else {
                let j = choose|j: int| 0 <= j < a.len() && (#[trigger] a[j]).p.kind == k && a[j].p.pn == n;
                assert(l[h + j] == a[j]);
            }
        } else {
            assert(l[h + a.len()].p == last->0);
        }
    }
    let (t, t1, t2) = (conn_at(old), conn_at(v), conn_at(new));
    let b = l.subrange(old.rx_log.len() as int, l.len() as int);
    unfold::lemma_unfold_v_recv(new, PacketKind::OneRtt);
    unfold::lemma_unfold_v_recv(new2, PacketKind::OneRtt);
    if last is Some && !(new.v_phase_spec() is Open) {
        let x = RxPkt { path, now, sent: old.out_log.len(), p: last->0 };
        lemma_at_got(v, new, last->0);
        lemma_at_step(t, t1, t2, a, x);
        assert(b =~= a.push(x));
    } else {
        v.v_recv(PacketKind::OneRtt).lemma_got_at();
        new.v_recv(PacketKind::OneRtt).lemma_got_at();
        assert(b =~= a);
        assert(at_added(t, t2, b)) by {
            assert forall|n: u64| #[trigger] t2.contains_key(n) implies t.contains_key(n) && t2[n] == t[n] || rx_at(b, n, t2[n]) by {
                assert(new.v_recv(PacketKind::OneRtt).received_pns().contains(n));
                assert(t1.dom().contains(n));
                assert(t1.contains_key(n));
            }
        }
    }
    assert forall|n: u64| #[trigger] t2.contains_key(n) implies rx_at(l, n, t2[n]) by {
        let h = old.rx_log.len() as int;
        if t.contains_key(n) && t2[n] == t[n] {
            assert(rx_at(old.rx_log, n, t[n]));
            let j = choose|j: int| 0 <= j < h && (#[trigger] old.rx_log[j]).p.kind is OneRtt && old.rx_log[j].p.pn == n && old.rx_log[j].now == t[n];
            assert(l[j] == old.rx_log[j]);
        } else {
            let j = choose|j: int| 0 <= j < b.len() && (#[trigger] b[j]).p.kind is OneRtt && b[j].p.pn == n && b[j].now == t2[n];
            assert(l[h + j] == b[j]);
        }
    }
}

/// Each packet was received when no more datagrams had been sent than now.
proof fn lemma_rx_sent(v: SpecConn)
    requires
        conn_lawful(v),
    ensures
        forall|j: int| 0 <= j < v.rx_log.len() ==> (#[trigger] v.rx_log[j]).sent <= v.out_log.len(),
{
    reveal(conn_lawful);
    let end = choose|end: Option<int>| #[trigger] lawful_at(v, end);
    let l = if end is Some { v.rx_log.drop_last() } else { v.rx_log };
    assert forall|j: int| 0 <= j < v.rx_log.len() implies (#[trigger] v.rx_log[j]).sent <= v.out_log.len() by {
        if j < l.len() {
            assert(pkt_judged(ends_of(v), l.take(j), v.out_log, l[j]));
        }
    }
}

/// The packets processed, for `on_datagram_b` to log: `new` is the connection before it does.
pub proof fn lemma_rx_logged(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<u64>) -> (l: Seq<RxPkt>)
    requires
        conn_frames_judged(old, new, path, len, ps, err),
        new.v_now_spec() == clock_after(old.v_now_spec(), now),
    ensures
        conn_frames_judged(old, SpecConn { rx_log: l, ..new }, path, len, ps, err),
        conn_rx_logged(old, SpecConn { rx_log: l, ..new }, path, len, now, ps, err),
        conn_got_in(old) ==> conn_got_in(SpecConn { rx_log: l, ..new }),
{
    reveal(conn_rx_logged);
    reveal(conn_frames_judged);
    let t = new.v_now_spec();
    if old.v_phase_spec() is Open && ps.len() > 0 {
        let (v0, n, v) = choose|v0: SpecConn, n: int, v: SpecConn| conn_counted(old, path, len, v0) && #[trigger] packets_from(v0, path, len, ps, n, v, new, err);
        let a = lemma_packets_got(v0, path, len, t, old.out_log.len(), ps[0].dcid, ps.take(n), v);
        let l = old.rx_log + if n < ps.len() && !(new.v_phase_spec() is Open) { a.push(RxPkt { path, now: t, sent: old.out_log.len(), p: ps[n] }) } else { a };
        let new2 = SpecConn { rx_log: l, ..new };
        lemma_log_unread(new, new2, path);
        assert(packets_from(v0, path, len, ps, n, v, new2, err)) by {
            reveal(packet_stops);
        }
        assert(rx_logged_by(old, new2, path, len, t, ps, err, v0, n, v, a));
        reveal(packet_stops);
        lemma_got_added(v0, path, len, t, old.out_log.len(), ps[0].dcid, ps.take(n), v, a);
        old.v_recv(PacketKind::OneRtt).lemma_got_at();
        v0.v_recv(PacketKind::OneRtt).lemma_got_at();
        assert(conn_at(v0) =~= conn_at(old)) by {
            assert forall|n: u64| #[trigger] conn_at(v0).contains_key(n) implies conn_at(old).contains_key(n) by {
                assert(v0.v_recv(PacketKind::OneRtt).received_pns().contains(n));
                assert(conn_at(old).dom().contains(n));
            }
        }
        if conn_got_in(old) {
            lemma_got_logged(old, new, v, a, l, if n < ps.len() { Some(ps[n]) } else { None }, path, t);
        }
        l
    } else {
        lemma_log_unread(new, SpecConn { rx_log: old.rx_log, ..new }, path);
        if conn_got_in(old) {
            lemma_got_logged(old, new, old, Seq::empty(), old.rx_log, None, path, t);
        }
        old.rx_log
    }
}

/// Not open, or no packet: nothing is logged.
pub proof fn lemma_logged_none(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<u64>)
    requires
        !(old.v_phase_spec() is Open) || ps.len() == 0,
        new.rx_log == old.rx_log,
        new.v_now_spec() == clock_after(old.v_now_spec(), now),
    ensures
        conn_rx_logged(old, new, path, len, now, ps, err),
{
    reveal(conn_rx_logged);
}

/// `lemma_judged_one`, logged.
pub proof fn lemma_logged_one(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, p: SpecPlain)
    requires
        conn_cids_ok(new),
        old.v_phase_spec() is Open,
        new.v_phase_spec() is Open,
        old.v_gate_spec(path, len, p),
        p.frames.len() == 1,
        frame_runs(rxq_of(old), p.kind, p.dcid, p.frames[0], rxq_of(new)),
        got_at_most(old, new, p),
        new.v_now_spec() == old.v_now_spec(),
        now == old.v_now_spec(),
        new.rx_log == old.rx_log.push(RxPkt { path, now, sent: old.out_log.len(), p }),
    ensures
        conn_frames_judged(old, new, path, len, seq![p], None),
        conn_rx_logged(old, new, path, len, now, seq![p], None),
{
    crate::conn::lemma_judged_one(old, new, path, len, p);
    reveal(conn_rx_logged);
    let ps = seq![p];
    let a = seq![RxPkt { path, now, sent: old.out_log.len(), p }];
    assert(packets_got(old, path, len, now, old.out_log.len(), p.dcid, ps.take(1), new, a)) by {
        reveal(packets_got);
        let e = Seq::<RxPkt>::empty();
        let none = Seq::<SpecPlain>::empty();
        assert(packets_got(old, path, len, now, old.out_log.len(), p.dcid, none, old, e));
        assert(ps.take(1).drop_last() =~= none);
        assert(ps.take(1).last() == p);
        assert(e.push(RxPkt { path, now, sent: old.out_log.len(), p }) =~= a);
        assert(packet_got(old, path, len, now, old.out_log.len(), p.dcid, p, new, e, a));
    }
    assert(old.rx_log + a =~= new.rx_log);
    assert(rx_logged_by(old, new, path, len, now, ps, None, old, 1, new, a));
}

/// Nothing the frames are judged by reads the log.
proof fn lemma_log_unread(v: SpecConn, v2: SpecConn, path: PathId)
    requires
        v2 == (SpecConn { rx_log: v2.rx_log, ..v }),
    ensures
        v2.v_phase_spec() == v.v_phase_spec(),
        v2.v_close_spec() == v.v_close_spec(),
        v2.v_has_path(path) == v.v_has_path(path),
        rxq_of(v2) == rxq_of(v),
        forall|k: PacketKind| #[trigger] v2.v_recv(k) == v.v_recv(k),
        v2.v_now_spec() == v.v_now_spec(),
{
    unfold::lemma_unfold_v_now_spec(v);
    unfold::lemma_unfold_v_now_spec(v2);
    assert forall|k: PacketKind| #[trigger] v2.v_recv(k) == v.v_recv(k) by {
        unfold::lemma_unfold_v_recv(v, k);
        unfold::lemma_unfold_v_recv(v2, k);
    }
    unfold::lemma_unfold_v_phase_spec(v);
    unfold::lemma_unfold_v_phase_spec(v2);
    unfold::lemma_unfold_v_close_spec(v);
    unfold::lemma_unfold_v_close_spec(v2);
    unfold::lemma_unfold_v_has_path(v, path);
    unfold::lemma_unfold_v_has_path(v2, path);
}

/// What a datagram's packets did, by the RFCs: `new.rx_log` is `old`'s and more, none of the new frames broke a MUST;
/// but if one ended the connection, it is frame `j` of the last packet, and the code it closed with is one for it. With
/// no such frame, only the error `err` of a packet that did not parse ends it.
pub open spec fn rx_step_ok(old: SpecConn, new: SpecConn, err: Option<u64>, j: Option<int>) -> bool {
    let (p, log, l0, l1) = (ends_of(old), old.out_log, old.rx_log, new.rx_log);
    match j {
        None => {
            &&& l0.len() <= l1.len() && l1.take(l0.len() as int) == l0
            &&& none_must(p, rx_of(l0), log, rx_of(l1))
            &&& new.v_phase_spec() is Open || ended_by(new, err)
        },
        Some(j) => {
            &&& !(new.v_phase_spec() is Open)
            &&& l0.len() < l1.len() && l1.take(l0.len() as int) == l0 && 0 <= j < l1.last().p.frames.len()
            &&& rx_judged(p, rx_of(l0), log, rx_of(l1.skip(l0.len() as int).drop_last().push(pkt_cut(l1.last(), j + 1))), if new.v_phase_spec() is Closing {
                Some((new.v_close_spec()->0).1)
            } else {
                None
            })
        },
    }
}

/// `on_datagram`'s clause for D1 and D2 (docs/master-theorem.md): every frame received while the connection was open is
/// judged as the RFCs say, over the packets received and the datagrams sent.
#[verifier::opaque]
pub open spec fn conn_frames_lawful(old: SpecConn, new: SpecConn, err: Option<u64>) -> bool {
    old.v_phase_spec() is Open ==> exists|j: Option<int>| #[trigger] rx_step_ok(old, new, err, j)
}

/// A step without a frame, that leaves the connection open.
pub proof fn lemma_lawful_none(old: SpecConn, new: SpecConn)
    requires
        new.rx_log == old.rx_log,
        new.v_phase_spec() is Open || !(old.v_phase_spec() is Open),
    ensures
        conn_frames_lawful(old, new, None),
{
    reveal(conn_frames_lawful);
    if old.v_phase_spec() is Open {
        lemma_none_refl(ends_of(old), rx_of(old.rx_log), old.out_log);
        assert(new.rx_log.take(old.rx_log.len() as int) =~= old.rx_log);
        assert(rx_step_ok(old, new, None, None));
    }
}

/// The frames of a packet up to the one that ended the connection.
proof fn lemma_frames_ended(p: Ends, g: Seq<RxFr>, log: Seq<SpecOutDatagram>, q: RxQ, k: PacketKind, dcid: Seq<u8>, fs: Seq<SpecFrame>, x: Option<u64>) -> (n: int)
    requires
        q.opens(k),
        q_tied(p, g, log, q),
        frames_end(q, k, dcid, fs, x),
    ensures
        0 <= n < fs.len(),
        rx_judged(p, g, log, rx_frames(k, dcid, fs.take(n + 1)), x),
{
    reveal(frames_end);
    let (n, m) = choose|n: int, m: RxQ| #[trigger] frame_ends(q, k, dcid, fs, n, m, x);
    lemma_frames_ran(p, g, log, q, k, dcid, fs.take(n), m);
    let (a, b) = (rx_frames(k, dcid, fs.take(n)), rx_frames(k, dcid, fs.take(n + 1)));
    let y = RxFr { k, dcid, f: fs[n] };
    assert(b =~= a.push(y));
    assert(b.drop_last() =~= a);
    match x {
        Some(c) => {
            lemma_stop_may(p, g + a, log, m, y, c);
        },
        None => {
            if y.f is NewConnectionId {
                reveal(q_tied);
                reveal(frame_stop);
                lemma_new_cid_no_must(p.cs, m.cid_limit, frames_of(g + a), m.peer_cids, y.f);
            }
            assert forall|c: u64| !#[trigger] frame_must(p, g + a, log, y, c) by {}
            lemma_none_next(p, g, log, g + a, y);
            assert(g + b =~= (g + a).push(y));
        },
    }
    n
}

/// `rx_judged` after frames that all ran.
proof fn lemma_judged_after(p: Ends, g: Seq<RxFr>, log: Seq<SpecOutDatagram>, a: Seq<RxFr>, b: Seq<RxFr>, end: Option<u64>)
    requires
        none_must(p, g, log, g + a),
        rx_judged(p, g + a, log, b, end),
    ensures
        rx_judged(p, g, log, a + b, end),
{
    if end is Some {
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert(g + (a + b.drop_last()) =~= (g + a) + b.drop_last());
        lemma_none_trans(p, g, log, g + a, g + (a + b).drop_last());
    } else {
        assert(g + (a + b) =~= (g + a) + b);
        lemma_none_trans(p, g, log, g + a, g + (a + b));
    }
}

/// `credit_ok` past the packets `a`, and maybe the one that ended the connection, all taken after what was sent.
proof fn lemma_credit_rx(old: SpecConn, new: SpecConn, a: Seq<RxPkt>)
    requires
        credit_ok(old),
        new.out_log == old.out_log,
        old.rx_log.len() + a.len() <= new.rx_log.len() <= old.rx_log.len() + a.len() + 1,
        new.rx_log.take((old.rx_log.len() + a.len()) as int) =~= old.rx_log + a,
        forall|i: int| 0 <= i < a.len() ==> (#[trigger] a[i]).sent == old.out_log.len(),
        new.rx_log.len() > old.rx_log.len() + a.len() ==> new.rx_log.last().sent == old.out_log.len(),
        conn_tp_kept(old, new),
    ensures
        credit_ok(new),
{
    let (l0, l1) = (old.rx_log, new.rx_log);
    let t = l1.take((l0.len() + a.len()) as int);
    assert(l1.take(l0.len() as int) =~= l0) by {
        assert forall|j: int| 0 <= j < l0.len() implies l1[j] == l0[j] by {
            assert(t[j] == l1[j]);
        }
    }
    assert forall|j: int| l0.len() <= j < l1.len() implies (#[trigger] l1[j]).sent >= old.out_log.len() by {
        if j < l0.len() + a.len() {
            assert(t[j] == l1[j]);
            assert(l1[j] == a[j - l0.len()]);
        }
    }
    lemma_credit_same(old, new);
}

/// `lemma_dgram_tied` of a datagram whose packet `n` ended the connection.
#[verifier::spinoff_prover]
proof fn lemma_dgram_ended(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<u64>, v: SpecConn, n: int, a: Seq<RxPkt>) -> (j: int)
    requires
        old.v_phase_spec() is Open,
        !(new.v_phase_spec() is Open),
        0 <= n < ps.len(),
        packet_stops(v, path, len, ps[0].dcid, ps[n], new),
        new.rx_log == old.rx_log + a.push(RxPkt { path, now, sent: old.out_log.len(), p: ps[n] }),
        new.out_log == old.out_log,
        ends_of(new) == ends_of(old),
        all_judged(ends_of(old), old.rx_log, old.out_log),
        q_tied(ends_of(old), rx_of(old.rx_log + a), old.out_log, rxq_of(v)),
        none_must(ends_of(old), rx_of(old.rx_log), old.out_log, rx_of(old.rx_log + a)),
        forall|i: int| 0 <= i < a.len() ==> (#[trigger] a[i]).sent == old.out_log.len(),
    ensures
        rx_step_ok(old, new, err, Some(j)),
        lawful_at(new, Some(j)),
{
    let (p, log, l0, l1) = (ends_of(old), old.out_log, old.rx_log, new.rx_log);
    reveal(packet_stops);
    let y = ps[n];
    let x = if new.v_phase_spec() is Closing { Some((new.v_close_spec()->0).1) } else { None };
    let g = rx_of(l0 + a);
    lemma_taken_opens(v, path, len, ps[0].dcid, y);
    let j = lemma_frames_ended(p, g, log, rxq_of(v), y.kind, y.dcid, y.frames, x);
    let last = RxPkt { path, now, sent: log.len(), p: y };
    let c = pkt_cut(last, j + 1);
    lemma_rx_cat(l0, a);
    lemma_judged_after(p, rx_of(l0), log, rx_of(a), pkt_frames(c), x);
    assert(l1.skip(l0.len() as int).drop_last() =~= a);
    assert(a.push(c).drop_last() =~= a);
    assert(l1.last() == last);
    assert(l1.take(l0.len() as int) =~= l0);
    assert(rx_step_ok(old, new, err, Some(j)));
    assert(l1.drop_last() =~= l0 + a);
    lemma_judged_more(p, l0, a, log);
    assert(log.take(log.len() as int) =~= log);
    assert(lawful_at(new, Some(j)));
    j
}

/// `on_datagram`: the frames taken are judged as the RFCs say, and the next frame after them will be.
pub proof fn lemma_dgram_tied(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<u64>) -> (j: Option<int>)
    requires
        conn_cids_ok(new),
        conn_tied(old),
        old.v_phase_spec() is Open,
        conn_frames_judged(old, new, path, len, ps, err),
        conn_rx_logged(old, new, path, len, now, ps, err),
        new.out_log == old.out_log,
        ends_of(new) == ends_of(old),
        conn_tp_kept(old, new),
    ensures
        rx_step_ok(old, new, err, j),
        conn_frames_lawful(old, new, err),
        conn_tied(new),
{
    let (p, log, l0, l1) = (ends_of(old), old.out_log, old.rx_log, new.rx_log);
    reveal(conn_frames_judged);
    reveal(conn_rx_logged);
    reveal(conn_frames_lawful);
    reveal(conn_lawful);
    if ps.len() == 0 {
        lemma_none_refl(p, rx_of(l0), log);
        assert(l1.take(l0.len() as int) =~= l0);
        assert(rx_step_ok(old, new, err, None));
        assert(lawful_at(new, None)) by { lemma_lawful_open(old); }
        lemma_credit_same(old, new);
        return None;
    }
    let (v0, n, v, a) = choose|v0: SpecConn, n: int, v: SpecConn, a: Seq<RxPkt>| #[trigger] rx_logged_by(old, new, path, len, new.v_now_spec(), ps, err, v0, n, v, a);
    let now = new.v_now_spec();
    let first = ps[0].dcid;
    assert(l1.take(l0.len() as int) =~= l0);
    lemma_acks_after_rx(log, l0, l1, old.hs.local_tp.ack_delay_exponent);
    lemma_lawful_open(old);
    lemma_packets_ran(p, l0, log, v0, path, len, now, log.len(), first, ps.take(n), v, a);
    lemma_credit_rx(old, new, a);
    if n < ps.len() && !(new.v_phase_spec() is Open) {
        Some(lemma_dgram_ended(old, new, path, len, now, ps, err, v, n, a))
    } else {
        reveal(packet_stops);
        assert(l1.take(l0.len() as int) =~= l0);
        assert(rx_step_ok(old, new, err, None));
        lemma_judged_more(p, l0, a, log);
        assert(lawful_at(new, None));
        None
    }
}

/// Any step that neither receives nor sends a frame.
pub proof fn lemma_kept_tied(old: SpecConn, new: SpecConn)
    requires
        conn_close_kept(old, new),
        new.v_phase_spec() is Open ==> levels_kept(rxq_of(old), rxq_of(new)),
        conn_cids_ok(new),
        conn_ids_kept(old, new),
        conn_tied(old),
        new.v_phase_spec() is Open ==> old.v_phase_spec() is Open && new.v_pns_same(old) && (old.streams.streams is Some ==> new.streams.streams is Some),
        new.out_log == old.out_log,
        new.rx_log == old.rx_log,
        ends_of(new) == ends_of(old),
        new.streams.streams matches Some(s) ==> s.wf(),
        conn_judges_kept(old, new),
        conn_credit_kept(old, new),
        conn_tp_kept(old, new),
    ensures
        conn_tied(new),
{
    assert(new.rx_log.take(old.rx_log.len() as int) =~= old.rx_log);
    lemma_credit_same(old, new);
    lemma_lawful_same(old, new);
    if new.v_phase_spec() is Open {
        reveal(q_tied);
        let (p, log, g) = (ends_of(old), old.out_log, rx_of(old.rx_log));
        lemma_cids_kept(p, frames_of(g), log_frames(log), old, new);
        lemma_levels_kept(g, rxq_of(old), rxq_of(new));
        lemma_rxq_pns(old);
        lemma_rxq_pns(new);
        assert forall|k: PacketKind| pns_built(#[trigger] log_pns(log, k), 0, rxq_of(new).next_pn(k)) by {
            assert(new.v_sent(k).next_pn_spec() == old.v_sent(k).next_pn_spec());
        }
        match (old.streams.streams, new.streams.streams) {
            (Some(s0), Some(s1)) => lemma_tied_kept(p.us, frames_of(g), log_frames(log), s0, s1),
            (None, Some(s1)) => {
                lemma_tied_others(p, frames_of(g), s1);
                lemma_tied_plain(p.us, frames_of(g), Seq::empty(), s1, log_frames(log));
                assert(Seq::<SpecFrame>::empty() + log_frames(log) =~= log_frames(log));
            },
            _ => {},
        }
    }
}

/// `lemma_kept_tied` from an op's clauses.
pub proof fn lemma_op_tied(old: SpecConn, new: SpecConn)
    requires
        new.v_phase_spec() is Open ==> levels_kept(rxq_of(old), rxq_of(new)),
        conn_cids_ok(new),
        conn_ids_kept(old, new),
        conn_tied(old),
        conn_peer_inv(new),
        conn_no_revival(old, new),
        conn_rec_kept(old, new),
        conn_judges_kept(old, new),
        new.out_log == old.out_log,
        new.rx_log == old.rx_log,
        ends_of(new) == ends_of(old),
        conn_credit_kept(old, new),
        conn_tp_kept(old, new),
    ensures
        conn_tied(new),
{
    reveal(conn_rec_kept);
    lemma_kept_tied(old, new);
}

/// The same of a step whose frame keeps the spaces (`backlog_step`).
pub proof fn lemma_same_pns_tied(old: SpecConn, new: SpecConn)
    requires
        conn_close_kept(old, new),
        new.v_phase_spec() is Open ==> levels_kept(rxq_of(old), rxq_of(new)),
        conn_cids_ok(new),
        conn_ids_kept(old, new),
        conn_tied(old),
        new.streams.streams matches Some(s) ==> s.wf(),
        new.v_phase_spec() is Open ==> old.v_phase_spec() is Open && (old.streams.streams is Some ==> new.streams.streams is Some),
        conn_judges_kept(old, new),
        new.spaces == old.spaces,
        new.out_log == old.out_log,
        new.rx_log == old.rx_log,
        ends_of(new) == ends_of(old),
        conn_credit_kept(old, new),
        conn_tp_kept(old, new),
    ensures
        conn_tied(new),
{
    lemma_rxq_pns(old);
    lemma_rxq_pns(new);
    assert forall|k: PacketKind| #[trigger] new.v_sent(k).next_pn_spec() == old.v_sent(k).next_pn_spec() by {
        assert(rxq_of(new).next_pn(k) == rxq_of(old).next_pn(k));
    }
    lemma_kept_tied(old, new);
}

/// The same, of an op that leaves the streams.
pub proof fn lemma_still_tied(old: SpecConn, new: SpecConn)
    requires
        conn_close_kept(old, new),
        new.v_phase_spec() is Open ==> levels_kept(rxq_of(old), rxq_of(new)),
        conn_cids_ok(new),
        conn_ids_kept(old, new),
        conn_tied(old),
        new.v_phase_spec() is Open ==> old.v_phase_spec() is Open,
        conn_rec_kept(old, new),
        new.streams.streams == old.streams.streams,
        new.out_log == old.out_log,
        new.rx_log == old.rx_log,
        ends_of(new) == ends_of(old),
        conn_tp_kept(old, new),
    ensures
        conn_tied(new),
{
    assert(new.rx_log.take(old.rx_log.len() as int) =~= old.rx_log);
    lemma_credit_same(old, new);
    lemma_lawful_same(old, new);
    reveal(conn_rec_kept);
    reveal(q_tied);
    if new.v_phase_spec() is Open {
        lemma_cids_kept(ends_of(old), frames_of(rx_of(old.rx_log)), log_frames(old.out_log), old, new);
        lemma_levels_kept(rx_of(old.rx_log), rxq_of(old), rxq_of(new));
    }
    lemma_rxq_pns(old);
    lemma_rxq_pns(new);
    assert forall|k: PacketKind| new.v_phase_spec() is Open implies pns_built(#[trigger] log_pns(new.out_log, k), 0, rxq_of(new).next_pn(k)) by {
        assert(new.v_sent(k).next_pn_spec() == old.v_sent(k).next_pn_spec());
        assert(pns_built(log_pns(old.out_log, k), 0, rxq_of(old).next_pn(k)));
    }
}

/// Frames of other layers received before the streams were made.
proof fn lemma_tied_others(p: Ends, a: Seq<SpecFrame>, t: crate::streams::Streams)
    requires
        streams_tied(p.us, Seq::empty(), Seq::empty(), t),
        no_stream_frame(a),
    ensures
        streams_tied(p.us, a, Seq::empty(), t),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a =~= Seq::<SpecFrame>::empty());
    } else {
        lemma_tied_others(p, a.drop_last(), t);
        assert(!is_stream_layer_frame(a[a.len() - 1]));
        lemma_tied_other(p.us, a.drop_last(), Seq::empty(), t, a.last());
        assert(a.drop_last().push(a.last()) =~= a);
    }
}

/// The next packet numbers a frame is judged by are the view's.
proof fn lemma_rxq_pns(v: SpecConn)
    ensures
        forall|k: PacketKind| #[trigger] rxq_of(v).next_pn(k) == v.v_sent(k).next_pn_spec(),
{
    assert forall|k: PacketKind| #[trigger] rxq_of(v).next_pn(k) == v.v_sent(k).next_pn_spec() by {
        unfold::lemma_unfold_v_sent(v, k);
    }
}

/// A datagram's frames: others, then exactly those polled.
proof fn lemma_polled_split(ps: Seq<SpecOutPacket>, polled: Seq<SpecFrame>) -> (a: Seq<SpecFrame>)
    requires
        ps.len() == 0 ==> polled.len() == 0,
        forall|m: int| 0 <= m < ps.len() - 1 ==> no_stream_frame((#[trigger] ps[m]).frames),
        ps.len() > 0 ==> in_tail(polled, ps.last().frames, 0),
    ensures
        packets_frames(ps) == a + polled,
        no_stream_frame(a),
{
    if ps.len() == 0 {
        assert(polled =~= Seq::<SpecFrame>::empty());
        assert(Seq::<SpecFrame>::empty() + polled =~= Seq::<SpecFrame>::empty());
        Seq::empty()
    } else {
        lemma_plain_packets(ps.drop_last());
        let f = ps.last().frames;
        let n = f.len() - polled.len();
        let a = packets_frames(ps.drop_last()) + f.take(n);
        assert(f =~= f.take(n) + polled);
        assert(packets_frames(ps) =~= a + polled);
        a
    }
}

proof fn lemma_plain_packets(ps: Seq<SpecOutPacket>)
    requires
        forall|m: int| 0 <= m < ps.len() ==> no_stream_frame((#[trigger] ps[m]).frames),
    ensures
        no_stream_frame(packets_frames(ps)),
    decreases ps.len(),
{
    if ps.len() > 0 {
        assert forall|m: int| 0 <= m < ps.drop_last().len() implies no_stream_frame((#[trigger] ps.drop_last()[m]).frames) by {
            assert(ps.drop_last()[m] == ps[m]);
        }
        lemma_plain_packets(ps.drop_last());
        assert(no_stream_frame(ps[ps.len() - 1].frames));
    }
}

/// A new connection: nothing sent or received, no packet number taken, no streams.
pub proof fn lemma_new_tied(v: SpecConn)
    requires
        levels_fresh(rxq_of(v)),
        conn_cids_fresh(v),
        v.out_log.len() == 0,
        v.rx_log.len() == 0,
        v.streams.streams is None,
        forall|k: PacketKind| #[trigger] v.v_sent(k).next_pn_spec() == 0,
    ensures
        conn_tied(v),
{
    lemma_credit_new(v);
    lemma_lawful_new(v);
    reveal(acks_after);
    reveal(q_tied);
    lemma_cids_fresh(v);
    lemma_levels_fresh(v);
    lemma_rxq_pns(v);
}

/// Nothing sent or received, and streams, if any, as `Streams::new` made them.
pub proof fn lemma_fresh_tied(v: SpecConn)
    requires
        levels_fresh(rxq_of(v)),
        conn_cids_fresh(v),
        v.out_log.len() == 0,
        v.rx_log.len() == 0,
        v.streams.streams matches Some(t) ==> streams_tied(ends_of(v).us, Seq::empty(), Seq::empty(), t),
        v.spaces.sent_i.next_pn == 0,
        v.spaces.sent_h.next_pn == 0,
        v.spaces.sent_1.next_pn == 0,
    ensures
        conn_tied(v),
{
    lemma_credit_new(v);
    lemma_lawful_new(v);
    reveal(acks_after);
    reveal(q_tied);
    lemma_cids_fresh(v);
    lemma_levels_fresh(v);
    assert(log_frames(v.out_log) =~= Seq::<SpecFrame>::empty());
    assert(frames_of(rx_of(v.rx_log)) =~= Seq::<SpecFrame>::empty());
}

/// `poll_transmit` that sends nothing.
pub proof fn lemma_unsent_tied(old: SpecConn, new: SpecConn)
    requires
        new.v_phase_spec() is Open ==> levels_kept(rxq_of(old), rxq_of(new)),
        conn_cids_ok(new),
        conn_ids_sent(old, new, None),
        conn_tied(old),
        conn_no_revival(old, new),
        conn_peer_inv(new),
        old.v_phase_spec() is Open ==> new.v_send_ends(old, false),
        new.out_log == old.out_log,
        new.rx_log == old.rx_log,
        ends_of(new) == ends_of(old),
        new.polled.len() == 0,
        crate::conn::conn_credits_sent(old, new),
        conn_peer_step(old, new),
        crate::conn::conn_credit_kept(old, new),
        conn_tp_kept(old, new),
    ensures
        conn_tied(new),
{
    assert(new.rx_log.take(old.rx_log.len() as int) =~= old.rx_log);
    lemma_credit_same(old, new);
    lemma_lawful_same(old, new);
    if new.v_phase_spec() is Open {
        reveal(q_tied);
        let (p, log, g) = (ends_of(old), old.out_log, frames_of(rx_of(old.rx_log)));
        assert(old.cids.local_cids.sent_spec() + Seq::<(u64, Seq<u8>)>::empty() =~= old.cids.local_cids.sent_spec());
        lemma_cids_kept(p, g, log_frames(log), old, new);
        lemma_levels_kept(rx_of(old.rx_log), rxq_of(old), rxq_of(new));
        lemma_rxq_pns(old);
        lemma_rxq_pns(new);
        assert(new.v_pns_same(old));
        assert forall|k: PacketKind| pns_built(#[trigger] log_pns(log, k), 0, rxq_of(new).next_pn(k)) by {
            assert(new.v_sent(k).next_pn_spec() == old.v_sent(k).next_pn_spec());
            assert(pns_built(log_pns(log, k), 0, rxq_of(old).next_pn(k)));
        }
        assert(new.polled =~= Seq::<SpecFrame>::empty());
        if let (Some(t), Some(t2)) = (old.streams.streams, new.streams.streams) {
            lemma_tied_sent(p.us, g, log_frames(log), t, t2, new.polled);
            assert(log_frames(log) + new.polled =~= log_frames(log));
        }
    }
}

/// The datagram's RETIRE_CONNECTION_IDs are for IDs the client gave, or told us to retire.
proof fn lemma_sent_retires(old: SpecConn, new: SpecConn, d: SpecOutDatagram)
    requires
        conn_ids_sent(old, new, Some(d)),
        conn_tied(old),
        new.v_phase_spec() is Open ==> old.v_phase_spec() is Open,
        new.out_log == old.out_log.push(d),
        new.rx_log == old.rx_log,
        forall|j: int| 0 <= j < old.rx_log.len() ==> (#[trigger] old.rx_log[j]).sent <= old.out_log.len(),
        crate::api_spec::sent_log::acks_known(new),
        !(new.v_phase_spec() is Open) ==> close_carries(old, d),
    ensures
        forall|x: int, y: int| 0 <= x < d.packets.len() && 0 <= y < d.packets[x].frames.len() ==> ((#[trigger] d.packets[x].frames[y]) matches
            SpecFrame::RetireConnectionId(q) ==> retire_by(new.rx_log, q, old.out_log.len() as int)),
{
    if new.v_phase_spec() is Open {
        reveal(q_tied);
        reveal(crate::api_spec::sent_log::acks_known);
        assert(new.out_log.last() == d);
        assert(crate::api_spec::sent_log::dgram_retires(new.out_log[old.out_log.len() as int], new.cids.peer_cids));
        assert forall|x: int, y: int| 0 <= x < d.packets.len() && 0 <= y < d.packets[x].frames.len() implies ((#[trigger] d.packets[x].frames[y]) matches
            SpecFrame::RetireConnectionId(q) ==> retire_by(new.rx_log, q, old.out_log.len() as int)) by {
            assert(crate::api_spec::sent_log::frames_retire(d.packets[x].frames, new.cids.peer_cids));
            reveal(crate::api_spec::sent_log::frames_retire);
            if let SpecFrame::RetireConnectionId(q) = d.packets[x].frames[y] {
                assert(old.cids.peer_cids.may_retire(q));
                lemma_retire_told(ends_of(old).cs, rxq_of(old).cid_limit, old.rx_log, old.cids.peer_cids, q, old.out_log.len() as int);
            }
        }
    }
}

/// `poll_transmit`: the limits it raised are those its frames advertise, and its packet numbers follow the last.
pub proof fn lemma_sent_tied(old: SpecConn, new: SpecConn, d: SpecOutDatagram)
    requires
        conn_close_kept(old, new),
        new.v_phase_spec() is Open ==> levels_kept(rxq_of(old), rxq_of(new)),
        conn_cids_ok(new),
        conn_ids_sent(old, new, Some(d)),
        conn_tied(old),
        new.v_phase_spec() is Open ==> old.v_phase_spec() is Open && (old.streams.streams is Some <==> new.streams.streams is Some),
        new.out_log == old.out_log.push(d),
        new.rx_log == old.rx_log,
        ends_of(new) == ends_of(old),
        new.streams.streams matches Some(s) ==> s.wf(),
        forall|k: PacketKind| pns_built(#[trigger] packets_pns(d.packets, k), old.v_sent(k).next_pn_spec(), new.v_sent(k).next_pn_spec()),
        polled_placed(new.polled, d),
        crate::conn::conn_credits_sent(old, new),
        crate::api_spec::sent_log::acks_known(new),
        crate::api_spec::sent_log::all_at(d.packets, new.v_now_spec()),
        conn_got_in(new),
        crate::conn::conn_credit_kept(old, new),
        old.hs.peer_tp == new.hs.peer_tp,
        crate::api_spec::sent_log::sent_within(new),
        conn_peer_inv(new),
        !(new.v_phase_spec() is Open) ==> close_carries(old, d),
    ensures
        conn_tied(new),
{
    lemma_rx_sent(old);
    if !(new.v_phase_spec() is Open) {
        lemma_credit_close(old, new, d);
    }
    lemma_sent_retires(old, new, d);
    lemma_acks_after_tx(new, old.out_log, d);
    assert(new.out_log.take(old.out_log.len() as int) =~= old.out_log);
    lemma_lawful_kept(old, new);
    if new.v_phase_spec() is Open {
        reveal(q_tied);
        let (p, l0, l1) = (ends_of(old), old.out_log, new.out_log);
        lemma_rxq_pns(old);
        lemma_rxq_pns(new);
        assert(l1.drop_last() =~= l0);
        assert forall|k: PacketKind| pns_built(#[trigger] log_pns(l1, k), 0, rxq_of(new).next_pn(k)) by {
            assert(pns_built(log_pns(l0, k), 0, rxq_of(old).next_pn(k)));
            assert(pns_built(packets_pns(d.packets, k), old.v_sent(k).next_pn_spec(), new.v_sent(k).next_pn_spec()));
            assert(log_pns(l1, k) == log_pns(l0, k) + packets_pns(d.packets, k));
        }
        lemma_peer_kept(p.cs, rxq_of(old).cid_limit, frames_of(rx_of(old.rx_log)), old.cids.peer_cids, new.cids.peer_cids);
        lemma_levels_kept(rx_of(old.rx_log), rxq_of(old), rxq_of(new));
        old.cids.local_cids.lemma_drawn();
        new.cids.local_cids.lemma_drawn();
        lemma_local_sent(p.us.initial_source_connection_id, log_frames(l0), old.cids.local_cids, packets_frames(d.packets), new.cids.local_cids);
        assert(log_frames(l1) == log_frames(l0) + packets_frames(d.packets));
        let a = lemma_polled_split(d.packets, new.polled);
        let (s, g1) = (log_frames(l0), frames_of(rx_of(old.rx_log)));
        assert(log_frames(l1) =~= (s + a) + new.polled);
        if let Some(t) = old.streams.streams {
            lemma_tied_plain(p.us, g1, s, t, a);
            lemma_tied_sent(p.us, g1, s + a, t, new.streams.streams->0, new.polled);
        }
        lemma_credit_open(old, new);
    }
}

} // verus!
