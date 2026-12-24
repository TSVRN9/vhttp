//! What the client's packets make us owe is sent, over the connection's own logs (`SpecConn::rx_log`, `out_log`): each
//! ack-eliciting packet processed has an ACK in a datagram sent since, or is owed one that the ACK timer counts from no
//! later than the packet (RFC 9000 §13.2.1). `RecvPns::noted`, `acks_told` and the ops' frames each say one step's half.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::ack::ack_contains;
use crate::ack_track::RecvPns;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_view::{RxPkt, SpecConn};
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_vocab::unfold;
#[cfg(verus_keep_ghost)]
use crate::conn::{ack_tells, acks_told, conn_counted, frame_moves, frame_runs, frames_run, gate_kept, gate_moves, packet_runs, packet_settles, packet_taken, rxq_of, RxQ};
#[cfg(verus_keep_ghost)]
use crate::datagram::{PathId, SpecOutDatagram, SpecOutPacket, SpecPlain};
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use crate::lifecycle::spec_ms_to_us;
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use crate::payload::frames_elicit;
#[cfg(verus_keep_ghost)]
use crate::rfc_conn::{levels_kept, packet_got, packets_got};

verus! {

/// Packet `x` of packets `ps` has an ACK of number `n` of space `k` as its frame `y`.
pub open spec fn acks_at(ps: Seq<SpecOutPacket>, x: int, y: int, k: PacketKind, n: u64) -> bool {
    &&& 0 <= x < ps.len() && 0 <= y < ps[x].frames.len()
    &&& ps[x].kind == k
    &&& ps[x].frames[y] matches SpecFrame::Ack(a) && ack_contains(a, n)
}

/// A datagram of `log`, `from` or a later one, acknowledges packet `n` of space `k`.
pub open spec fn acked_since(log: Seq<SpecOutDatagram>, from: nat, k: PacketKind, n: u64) -> bool {
    exists|i: int, x: int, y: int| from <= i < log.len() && #[trigger] acks_at(log[i].packets, x, y, k, n)
}

/// The receive state `r` owes the ACK of packet `x`, and has counted its delay from no later than when `x` was processed.
pub open spec fn ack_owed(r: RecvPns, x: RxPkt) -> bool {
    &&& r.unreported().contains(x.p.pn)
    &&& r.eliciting_since_ack() > 0
    &&& r.first_unacked() matches Some(t) && t <= x.now
}

/// Packet `x` elicits no ACK, or was acknowledged after it came, or `r` owes its ACK.
pub open spec fn answered_or_owed(log: Seq<SpecOutDatagram>, r: RecvPns, x: RxPkt) -> bool {
    frames_elicit(x.p.frames) ==> acked_since(log, x.sent, x.p.kind, x.p.pn) || ack_owed(r, x)
}

/// The connection `v` with the packets `l` processed and `log` sent. A level the handshake discarded owes nothing (RFC 9001 §4.9).
pub open spec fn acks_tied_in(v: SpecConn, log: Seq<SpecOutDatagram>, l: Seq<RxPkt>) -> bool {
    &&& forall|k: PacketKind| rxq_of(v).opens(k) ==> ((#[trigger] v.v_recv(k)).first_unacked() matches Some(t) ==> t <= v.v_now_spec())
    &&& forall|j: int| 0 <= j < l.len() ==> (#[trigger] l[j]).sent <= log.len() && (rxq_of(v).opens(l[j].p.kind) ==> answered_or_owed(
        log,
        v.v_recv(l[j].p.kind),
        l[j],
    ))
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.2.1
//# Every packet SHOULD be acknowledged at least once, and ack-eliciting
//# packets MUST be acknowledged at least once within the maximum delay
//# an endpoint communicated using the max_ack_delay transport parameter;
/// Of every state an open connection reaches: no ack-eliciting packet it processed is forgotten.
#[verifier::opaque]
pub open spec fn acks_tied(v: SpecConn) -> bool {
    acks_tied_in(v, v.out_log, v.rx_log)
}

/// No level of `n` owes other ACKs than it did in `o`: each it still has keeps its receive state, and the clock does not go back.
pub open spec fn debts_kept(o: SpecConn, n: SpecConn) -> bool {
    &&& o.v_now_spec() <= n.v_now_spec()
    &&& forall|k: PacketKind| rxq_of(n).opens(k) ==> rxq_of(o).opens(k) && #[trigger] n.v_recv(k) == o.v_recv(k)
}

/// An op that writes no receive state but of a level it ends.
pub proof fn lemma_debts_kept(o: SpecConn, n: SpecConn)
    ensures
        ({
            &&& o.v_now_spec() <= n.v_now_spec() || o.now <= n.now || n.v_keeps_later(o)
            &&& levels_kept(rxq_of(o), rxq_of(n))
            &&& rxq_of(n).opens(PacketKind::Initial) ==> n.spaces.recv_i == o.spaces.recv_i
            &&& rxq_of(n).opens(PacketKind::Handshake) ==> n.spaces.recv_h == o.spaces.recv_h
            &&& n.spaces.recv_1 == o.spaces.recv_1
        }) ==> debts_kept(o, n),
{
    assert forall|k: PacketKind| true implies #[trigger] o.v_recv(k) == (match k {
        PacketKind::Initial => o.spaces.recv_i,
        PacketKind::Handshake => o.spaces.recv_h,
        PacketKind::OneRtt => o.spaces.recv_1,
    }) && n.v_recv(k) == (match k {
        PacketKind::Initial => n.spaces.recv_i,
        PacketKind::Handshake => n.spaces.recv_h,
        PacketKind::OneRtt => n.spaces.recv_1,
    }) by {
        unfold::lemma_unfold_v_recv(o, k);
        unfold::lemma_unfold_v_recv(n, k);
    }
    unfold::lemma_unfold_v_now_spec(o);
    unfold::lemma_unfold_v_now_spec(n);
    unfold::lemma_unfold_v_keeps_later(n, o);
    if levels_kept(rxq_of(o), rxq_of(n)) {
        assert forall|k: PacketKind| rxq_of(n).opens(k) implies #[trigger] rxq_of(o).opens(k) by {
            assert(rxq_of(n).crx(k).wf());
        }
    }
}

pub proof fn lemma_acks_new(v: SpecConn)
    requires
        v.rx_log.len() == 0,
        forall|k: PacketKind| (#[trigger] v.v_recv(k)).first_unacked() is None,
    ensures
        acks_tied(v),
{
    reveal(acks_tied);
}

/// A step that processes no packet and sends none.
pub proof fn lemma_acks_kept(o: SpecConn, n: SpecConn)
    requires
        acks_tied(o),
        debts_kept(o, n),
        n.rx_log == o.rx_log,
        n.out_log == o.out_log,
    ensures
        acks_tied(n),
{
    reveal(acks_tied);
    lemma_acks_moved(o, n, o.out_log, o.rx_log);
}

proof fn lemma_acks_moved(o: SpecConn, n: SpecConn, log: Seq<SpecOutDatagram>, l: Seq<RxPkt>)
    requires
        acks_tied_in(o, log, l),
        debts_kept(o, n),
    ensures
        acks_tied_in(n, log, l),
{
    assert forall|j: int| 0 <= j < l.len() implies (#[trigger] l[j]).sent <= log.len() && (rxq_of(n).opens(l[j].p.kind)
        ==> answered_or_owed(log, n.v_recv(l[j].p.kind), l[j])) by {
        let k = l[j].p.kind;
        assert(rxq_of(n).opens(k) ==> n.v_recv(k) == o.v_recv(k));
    }
}

/// `poll_transmit` that sends `d`: a level that forgets what it owed has told it all (`acks_told`).
pub proof fn lemma_acks_told(o: SpecConn, n: SpecConn, d: SpecOutDatagram)
    requires
        acks_tied(o),
        o.v_now_spec() <= n.v_now_spec(),
        forall|k: PacketKind| rxq_of(n).opens(k) ==> #[trigger] rxq_of(o).opens(k),
        forall|k: PacketKind| #[trigger] acks_told(o.v_recv(k), n.v_recv(k), k, d.packets),
        forall|k: PacketKind| (#[trigger] n.v_recv(k)).wf(),
        n.rx_log == o.rx_log,
        n.out_log == o.out_log.push(d),
    ensures
        acks_tied(n),
{
    reveal(acks_tied);
    let l = o.rx_log;
    let (g, g2) = (o.out_log, n.out_log);
    assert forall|k: PacketKind| rxq_of(n).opens(k) implies ((#[trigger] n.v_recv(k)).first_unacked() matches Some(t) ==> t <= n.v_now_spec()) by {
        assert(rxq_of(o).opens(k));
        assert(acks_told(o.v_recv(k), n.v_recv(k), k, d.packets));
        reveal(acks_told);
        n.v_recv(k).lemma_first_owed();
    }
    assert forall|j: int| 0 <= j < l.len() implies (#[trigger] l[j]).sent <= g2.len() && (rxq_of(n).opens(l[j].p.kind)
        ==> answered_or_owed(g2, n.v_recv(l[j].p.kind), l[j])) by {
        let x = l[j];
        let k = x.p.kind;
        if rxq_of(n).opens(k) && frames_elicit(x.p.frames) {
            assert(rxq_of(o).opens(k));
            assert(answered_or_owed(g, o.v_recv(k), x));
            if acked_since(g, x.sent, k, x.p.pn) {
                let (i, a, b) = choose|i: int, a: int, b: int| x.sent <= i < g.len() && #[trigger] acks_at(g[i].packets, a, b, k, x.p.pn);
                assert(g2[i] == g[i]);
                assert(acks_at(g2[i].packets, a, b, k, x.p.pn));
            } else if n.v_recv(k) != o.v_recv(k) {
                assert(acks_told(o.v_recv(k), n.v_recv(k), k, d.packets));
                reveal(acks_told);
                let i = choose|i: int| 0 <= i < d.packets.len() && ack_tells(#[trigger] d.packets[i], k, o.v_recv(k));
                assert(acks_at(g2[g.len() as int].packets, i, 0, k, x.p.pn));
            }
        }
    }
}

/// The frames of a packet end no level.
proof fn lemma_run_opens(q: RxQ, k: PacketKind, dcid: Seq<u8>, fs: Seq<SpecFrame>, q2: RxQ)
    requires
        frames_run(q, k, dcid, fs, q2),
    ensures
        q2.live_i == q.live_i,
        q2.live_h == q.live_h,
    decreases fs.len(),
{
    reveal(frames_run);
    if fs.len() > 0 {
        let m = choose|m: RxQ| frames_run(q, k, dcid, fs.drop_last(), m) && #[trigger] frame_runs(m, k, dcid, fs.last(), q2);
        lemma_run_opens(q, k, dcid, fs.drop_last(), m);
        reveal(frame_moves);
    }
}

/// One packet, `p`: what it elicits is owed.
proof fn lemma_acks_one(v: SpecConn, log: Seq<SpecOutDatagram>, l: Seq<RxPkt>, path: PathId, len: usize, now: u64, first: Seq<u8>, p: SpecPlain, v2: SpecConn)
    requires
        acks_tied_in(v, log, l),
        v.v_now_spec() == now,
        packet_runs(v, path, len, first, p, v2),
        packet_taken(v, path, len, first, p),
    ensures
        acks_tied_in(v2, log, l.push(RxPkt { path, now, sent: log.len(), p })),
{
    reveal(packet_runs);
    reveal(gate_moves);
    reveal(RecvPns::noted);
    let x = RxPkt { path, now, sent: log.len(), p };
    let l2 = l.push(x);
    let q = choose|q: RxQ| #[trigger] frames_run(rxq_of(v), p.kind, p.dcid, p.frames, q) && packet_settles(p.kind, q, rxq_of(v2));
    lemma_run_opens(rxq_of(v), p.kind, p.dcid, p.frames, q);
    unfold::lemma_unfold_v_live(v2, PacketKind::Initial);
    unfold::lemma_unfold_v_gate_spec(v, path, len, p);
    assert forall|k: PacketKind| rxq_of(v2).opens(k) implies #[trigger] rxq_of(v).opens(k) by {}
    assert forall|k: PacketKind| rxq_of(v2).opens(k) && k != p.kind implies #[trigger] v2.v_recv(k) == v.v_recv(k) by {}
    assert forall|j: int| 0 <= j < l2.len() implies (#[trigger] l2[j]).sent <= log.len() && (rxq_of(v2).opens(l2[j].p.kind)
        ==> answered_or_owed(log, v2.v_recv(l2[j].p.kind), l2[j])) by {
        let k = l2[j].p.kind;
        if j < l.len() {
            assert(l2[j] == l[j]);
            if rxq_of(v2).opens(k) {
                assert(rxq_of(v).opens(k));
                assert(answered_or_owed(log, v.v_recv(k), l[j]));
            }
        } else {
            assert(rxq_of(v).opens(k));
            assert(v.v_recv(k).first_unacked() matches Some(t) ==> t <= now);
        }
    }
    assert forall|k: PacketKind| rxq_of(v2).opens(k) implies ((#[trigger] v2.v_recv(k)).first_unacked() matches Some(t) ==> t <= v2.v_now_spec()) by {
        assert(rxq_of(v).opens(k));
        assert(v.v_recv(k).first_unacked() matches Some(t) ==> t <= now);
    }
}

/// The packets `ps`, `add` those processed, from `v` to `v2`.
proof fn lemma_acks_ran(log: Seq<SpecOutDatagram>, l: Seq<RxPkt>, v: SpecConn, path: PathId, len: usize, now: u64, first: Seq<u8>, ps: Seq<SpecPlain>, v2: SpecConn, add: Seq<RxPkt>)
    requires
        acks_tied_in(v, log, l),
        packets_got(v, path, len, now, log.len(), first, ps, v2, add),
        v.v_now_spec() == now,
    ensures
        acks_tied_in(v2, log, l + add),
        v2.v_now_spec() == now,
    decreases ps.len(),
{
    reveal(packets_got);
    if ps.len() == 0 {
        assert(l + add =~= l);
    } else {
        let (m, a) = choose|m: SpecConn, a: Seq<RxPkt>|
            packets_got(v, path, len, now, log.len(), first, ps.drop_last(), m, a) && #[trigger] packet_got(m, path, len, now, log.len(), first, ps.last(), v2, a, add);
        let p = ps.last();
        lemma_acks_ran(log, l, v, path, len, now, first, ps.drop_last(), m, a);
        if packet_taken(m, path, len, first, p) {
            lemma_acks_one(m, log, l + a, path, len, now, first, p, v2);
            assert(l + add =~= (l + a).push(RxPkt { path, now, sent: log.len(), p }));
            assert(v2.v_now_spec() == now) by {
                reveal(packet_runs);
                reveal(gate_moves);
            }
        } else {
            reveal(packet_runs);
        }
    }
}

/// The packets of a datagram are all processed at one time.
proof fn lemma_got_now(v: SpecConn, path: PathId, len: usize, now: u64, sent: nat, first: Seq<u8>, ps: Seq<SpecPlain>, v2: SpecConn, add: Seq<RxPkt>)
    requires
        packets_got(v, path, len, now, sent, first, ps, v2, add),
    ensures
        v2.v_now_spec() == v.v_now_spec(),
    decreases ps.len(),
{
    reveal(packets_got);
    if ps.len() > 0 {
        let (m, a) = choose|m: SpecConn, a: Seq<RxPkt>|
            packets_got(v, path, len, now, sent, first, ps.drop_last(), m, a) && #[trigger] packet_got(m, path, len, now, sent, first, ps.last(), v2, a, add);
        lemma_got_now(v, path, len, now, sent, first, ps.drop_last(), m, a);
        reveal(packet_runs);
        reveal(gate_moves);
    }
}

/// `on_datagram`, the connection still open.
pub proof fn lemma_acks_dgram(old: SpecConn, v0: SpecConn, v: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, first: Seq<u8>, ps: Seq<SpecPlain>, a: Seq<RxPkt>)
    requires
        acks_tied(old),
        gate_kept(old, v0, path, len),
        rxq_of(v0) == rxq_of(old),
        old.v_now_spec() <= now,
        v.v_now_spec() == now,
        packets_got(v0, path, len, now, old.out_log.len(), first, ps, v, a),
        gate_kept(v, new, path, len),
        rxq_of(new) == rxq_of(v),
        new.v_now_spec() == now,
        new.out_log == old.out_log,
        new.rx_log == old.rx_log + a,
    ensures
        acks_tied(new),
{
    reveal(acks_tied);
    lemma_got_now(v0, path, len, now, old.out_log.len(), first, ps, v, a);
    lemma_acks_moved(old, v0, old.out_log, old.rx_log);
    lemma_acks_ran(old.out_log, old.rx_log, v0, path, len, now, first, ps, v, a);
    lemma_acks_moved(v, new, new.out_log, new.rx_log);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.2.1
//# Every packet SHOULD be acknowledged at least once, and ack-eliciting
//# packets MUST be acknowledged at least once within the maximum delay
//# an endpoint communicated using the max_ack_delay transport parameter;
/// By when `v` answers packet `x`, counted from when `x` came: a 1-RTT one within the `max_ack_delay` we declared, an Initial or
/// Handshake one at once.
pub open spec fn answer_by(v: SpecConn, x: RxPkt) -> u64 {
    let m = spec_ms_to_us(v.hs.local_tp.max_ack_delay);
    if !(x.p.kind is OneRtt) {
        x.now
    } else if x.now + m > u64::MAX {
        u64::MAX
    } else {
        (x.now + m) as u64
    }
}

/// Packet `x`, which `v` processed, elicits an ACK that no datagram since has and that may go now: keys and room for it there are.
pub open spec fn unanswered(v: SpecConn, x: RxPkt) -> bool {
    &&& frames_elicit(x.p.frames) && !acked_since(v.out_log, x.sent, x.p.kind, x.p.pn)
    &&& v.v_live(x.p.kind) && v.v_ack_fits(x.p.kind)
}

/// The ACK timer of an open connection runs, and ends in time for every packet it has not answered.
pub proof fn lemma_answer_timed(v: SpecConn, j: int)
    requires
        acks_tied(v),
        0 <= j < v.rx_log.len(),
        unanswered(v, v.rx_log[j]),
    ensures
        v.v_ack_term(v.rx_log[j].p.kind) matches Some(t) && t <= answer_by(v, v.rx_log[j]),
{
    reveal(acks_tied);
    let x = v.rx_log[j];
    unfold::lemma_unfold_v_live(v, x.p.kind);
    unfold::lemma_unfold_v_ack_term(v, x.p.kind);
    assert(rxq_of(v).opens(x.p.kind));
    assert(answered_or_owed(v.out_log, v.v_recv(x.p.kind), x));
}

// ---- What the clause refuses.

/// A server that processed an ack-eliciting packet, acknowledged it in no datagram since, and does not owe the ACK: it forgot
/// the packet, or counts the delay from a later one.
pub proof fn lemma_ack_forgotten_rejects(v: SpecConn, j: int)
    requires
        0 <= j < v.rx_log.len(),
        v.rx_log[j].p.kind is OneRtt,
        frames_elicit(v.rx_log[j].p.frames),
        forall|i: int, x: int, y: int| v.rx_log[j].sent <= i < v.out_log.len() ==> !#[trigger] acks_at(v.out_log[i].packets, x, y, PacketKind::OneRtt, v.rx_log[j].p.pn),
        !v.v_recv(PacketKind::OneRtt).unreported().contains(v.rx_log[j].p.pn) || !(v.v_recv(PacketKind::OneRtt).first_unacked() matches Some(t) && t
            <= v.rx_log[j].now),
    ensures
        !acks_tied(v),
{
    reveal(acks_tied);
    if acks_tied(v) {
        assert(rxq_of(v).opens(PacketKind::OneRtt));
        assert(answered_or_owed(v.out_log, v.v_recv(v.rx_log[j].p.kind), v.rx_log[j]));
    }
}

} // verus!
