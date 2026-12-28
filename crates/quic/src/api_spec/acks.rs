//! The acknowledgments and retirements we send, over the packets processed (`SpecConn::rx_log`): an ACK frame names only
//! packet numbers of packets processed in its space (RFC 9000 §13.1), a 1-RTT one with the time since the largest of them
//! was (§13.2.5), and a RETIRE_CONNECTION_ID is for an ID the client gave or told us to retire (§5.1.2, §19.16).
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::ack::{ack_contains, SpecAck};
#[cfg(verus_keep_ghost)]
use crate::ack_track::{ack_delay_field, Heard};
use crate::ack_track::RecvPns;
use crate::api_spec::ld_run::LdRun;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_view::{RxPkt, SpecConn};
#[cfg(verus_keep_ghost)]
use crate::cid::peer_has_cid;
use crate::cid::PeerCids;
#[cfg(verus_keep_ghost)]
use crate::conn::{gate_moves, packet_runs, packet_taken};
#[cfg(verus_keep_ghost)]
use crate::datagram::{PathId, SpecOutDatagram, SpecOutPacket, SpecPlain};
use crate::frame::SpecFrame;
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use crate::rfc_cids::{gave, gives, peer_tied, told_prior, tok_view};
#[cfg(verus_keep_ghost)]
use crate::rfc_conn::{frames_of, packet_got, packets_got, pkt_frames, rx_of};

verus! {

// ---- What a send says of the connection's own books (`transmit_ok`).

/// `a` acknowledges up to the largest number of `h`, with the delay of a frame built at `now` (0 below 1-RTT, which is
/// acknowledged at once), and no ECN counts.
pub open spec fn ack_timed(a: SpecAck, h: Heard, now: u64, exp: u64) -> bool {
    &&& h.top matches Some(t) && a.largest == t.0 && a.delay == if h.kind is OneRtt { ack_delay_field(now, t.1, exp) } else { 0 }
    &&& a.ecn is None
}

/// Every ACK of `fs` is `ack_timed`.
#[verifier::opaque]
pub open spec fn frames_timed(fs: Seq<SpecFrame>, h: Heard, now: u64, exp: u64) -> bool {
    forall|j: int| 0 <= j < fs.len() ==> ((#[trigger] fs[j]) matches SpecFrame::Ack(a) ==> ack_timed(a, h, now, exp))
}

/// No ACK after `a`, so what holds of `a`'s holds of all.
pub(crate) proof fn lemma_timed_extends(a: Seq<SpecFrame>, b: Seq<SpecFrame>, h: Heard, now: u64, exp: u64)
    requires
        a.len() <= b.len(),
        forall|i: int| 0 <= i < a.len() ==> #[trigger] b[i] == a[i],
        forall|i: int| a.len() <= i < b.len() ==> !(#[trigger] b[i] is Ack),
    ensures
        frames_timed(a, h, now, exp) ==> frames_timed(b, h, now, exp),
{
    reveal(frames_timed);
    if frames_timed(a, h, now, exp) {
        assert forall|j: int| 0 <= j < b.len() implies ((#[trigger] b[j]) matches SpecFrame::Ack(x) ==> ack_timed(x, h, now, exp)) by {
            if j < a.len() {
                assert(b[j] == a[j]);
            }
        }
    }
}

/// Every RETIRE_CONNECTION_ID of `fs` is one `q` may send (`PeerCids::may_retire`).
#[verifier::opaque]
pub open spec fn frames_retire(fs: Seq<SpecFrame>, q: PeerCids) -> bool {
    forall|j: int| 0 <= j < fs.len() ==> ((#[trigger] fs[j]) matches SpecFrame::RetireConnectionId(s) ==> q.may_retire(s))
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.16
//# The sequence number specified in a RETIRE_CONNECTION_ID frame MUST NOT
//# refer to the Destination Connection ID field of the packet in which
//# the frame is contained.
/// A packet that retires a connection ID goes to one of `q`'s active ones; what it retires is none of them (`may_retire`).
#[verifier::opaque]
pub open spec fn retires_other(p: SpecOutPacket, q: PeerCids) -> bool {
    p.kind is OneRtt ==> forall|j: int| 0 <= j < p.frames.len() && #[trigger] p.frames[j] is RetireConnectionId ==> peer_has_cid(q.entries(), p.dcid)
}

/// Packet `p`'s ACK and RETIRE_CONNECTION_ID frames, from its space's packets `r` and the client's IDs `q`.
pub open spec fn packet_says(p: SpecOutPacket, r: RecvPns, now: u64, exp: u64, q: PeerCids) -> bool {
    frames_timed(p.frames, r.heard(), now, exp) && frames_retire(p.frames, q) && retires_other(p, q)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.2.1
//# In
//# that case, an endpoint MUST NOT send an ack-eliciting frame in all
//# packets that would otherwise be non-ack-eliciting, to avoid an
//# infinite feedback loop of acknowledgments.
/// A PING is among the frames `fs` of a packet only when its space owes a probe (`owed`; RFC 9002 §6.2.4).
#[verifier::opaque]
pub open spec fn pings_owed(fs: Seq<SpecFrame>, owed: bool) -> bool {
    owed || forall|j: int| 0 <= j < fs.len() ==> !((#[trigger] fs[j]) is Ping)
}

/// Loss recovery owes a probe of space `k` at the end of its history `r`.
pub open spec fn owes_probe(r: LdRun, k: PacketKind) -> bool {
    r.now_state().v.probes_owed[crate::api::recovery::sp(k)] > 0
}

/// The client told `a` and `b` to retire the same, and gave them the same IDs, of which the same are active.
pub open spec fn told_same(a: PeerCids, b: PeerCids) -> bool {
    a.largest_rpt_spec() == b.largest_rpt_spec() && a.received_cids() == b.received_cids() && a.entries() == b.entries()
}

// ---- The same, over the log.

/// Packet `n` of space `k` was processed.
pub open spec fn rx_has(l: Seq<RxPkt>, k: PacketKind, n: u64) -> bool {
    exists|j: int| 0 <= j < l.len() && (#[trigger] l[j]).p.kind == k && l[j].p.pn == n
}

/// 1-RTT packet `n` was processed when the connection's clock read `t`.
pub open spec fn rx_at(l: Seq<RxPkt>, n: u64, t: u64) -> bool {
    exists|j: int| 0 <= j < l.len() && (#[trigger] l[j]).p.kind is OneRtt && l[j].p.pn == n && l[j].now == t
}

/// Frame `f` gives us the connection ID `q`, or has us retire it.
pub open spec fn retires(f: SpecFrame, q: u64) -> bool {
    f matches SpecFrame::NewConnectionId { seq, retire_prior_to, .. } && (seq == q || q < retire_prior_to)
}

/// The client gave us the connection ID `q` (0: in its first packets), or told us to retire it. No Retire Prior To is above
/// its frame's sequence number, so `q` is none the client must refuse (RFC 9000 §19.16).
pub open spec fn retire_told(l: Seq<RxPkt>, q: u64) -> bool {
    q == 0 || exists|j: int, i: int| 0 <= j < l.len() && 0 <= i < l[j].p.frames.len() && retires(#[trigger] l[j].p.frames[i], q)
}

/// `delay` is the time from when the 1-RTT packet `n` was processed to `at`, in units of 2^`exp` microseconds.
pub open spec fn delay_from(l: Seq<RxPkt>, n: u64, at: u64, exp: u64, delay: u64) -> bool {
    exists|j: int| 0 <= j < l.len() && (#[trigger] l[j]).p.kind is OneRtt && l[j].p.pn == n && delay == ack_delay_field(at, l[j].now, exp)
}

/// Frame `f` of a packet of space `k`, sent at `at` when the packets `l` had been processed, says only what they do.
pub open spec fn frame_told(l: Seq<RxPkt>, k: PacketKind, f: SpecFrame, at: u64, exp: u64) -> bool {
    match f {
        SpecFrame::Ack(a) => {
            &&& forall|n: u64| #[trigger] ack_contains(a, n) ==> rx_has(l, k, n)
            &&& if k is OneRtt { delay_from(l, a.largest, at, exp, a.delay) } else { a.delay == 0 }
            &&& a.ecn is None
        },
        SpecFrame::RetireConnectionId(q) => retire_told(l, q),
        _ => true,
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.1
//# A packet MUST NOT be acknowledged until packet protection has been
//# successfully removed and all frames contained in the packet have been
//# processed.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-13.2.5
//# An endpoint MUST NOT include delays that it
//# does not control when populating the ACK Delay field in an ACK frame.
/// `poll_transmit`'s clause on the datagram `r`: each of its frames says only what the packets processed so far do. Every
/// datagram of `out_log` came by such a step.
#[verifier::opaque]
pub open spec fn conn_acks_told(old: SpecConn, new: SpecConn, r: Option<SpecOutDatagram>) -> bool {
    r matches Some(d) ==> forall|x: int, y: int| 0 <= x < d.packets.len() && 0 <= y < d.packets[x].frames.len() ==> frame_told(
        old.rx_log,
        d.packets[x].kind,
        #[trigger] d.packets[x].frames[y],
        new.v_now_spec(),
        old.hs.local_tp@.ack_delay_exponent,
    )
}

/// The packet numbers the connection holds as processed are those of the packets of the log, and the time it holds for the
/// largest 1-RTT one is when that packet was processed.
#[verifier::opaque]
pub open spec fn got_tied(v: SpecConn) -> bool {
    &&& forall|k: PacketKind, n: u64| #[trigger] v.v_recv(k).received_pns().contains(n) ==> rx_has(v.rx_log, k, n)
    &&& v.v_recv(PacketKind::OneRtt).top() matches Some(t) ==> rx_at(v.rx_log, t.0, t.1)
    &&& all_got(v, v.rx_log)
}

/// Every packet of `l` is among those `v` holds as processed.
pub open spec fn all_got(v: SpecConn, l: Seq<RxPkt>) -> bool {
    forall|j: int| 0 <= j < l.len() ==> v.v_recv((#[trigger] l[j]).p.kind).received_pns().contains(l[j].p.pn)
}

/// A packet of the log was processed in its space.
pub proof fn lemma_got_at(v: SpecConn, j: int)
    requires
        got_tied(v),
        0 <= j < v.rx_log.len(),
    ensures
        v.v_recv(v.rx_log[j].p.kind).received_pns().contains(v.rx_log[j].p.pn),
{
    reveal(got_tied);
}

/// `got_tied` over the log `l`.
spec fn got_in(v: SpecConn, l: Seq<RxPkt>) -> bool {
    &&& forall|k: PacketKind, n: u64| #[trigger] v.v_recv(k).received_pns().contains(n) ==> rx_has(l, k, n)
    &&& v.v_recv(PacketKind::OneRtt).top() matches Some(t) ==> rx_at(l, t.0, t.1)
}

/// No packet received.
pub proof fn lemma_got_new(v: SpecConn)
    requires
        forall|k: PacketKind| (#[trigger] v.v_recv(k)).received_pns() == Set::<u64>::empty(),
        v.v_recv(PacketKind::OneRtt).top() is None,
        v.rx_log.len() == 0,
    ensures
        got_tied(v),
{
    reveal(got_tied);
}

/// A step that processes no packet.
pub proof fn lemma_got_same(o: SpecConn, n: SpecConn)
    requires
        got_tied(o),
        n.v_phase_spec() is Open,
        n.v_pns_same(o),
        n.rx_log == o.rx_log,
    ensures
        got_tied(n),
{
    reveal(got_tied);
    lemma_got_moved(o, n, o.rx_log);
}

proof fn lemma_got_moved(o: SpecConn, n: SpecConn, l: Seq<RxPkt>)
    requires
        got_in(o, l),
        all_got(o, l),
        n.v_phase_spec() is Open,
        n.v_pns_same(o),
    ensures
        got_in(n, l),
        all_got(n, l),
{
    use crate::api_spec::conn_vocab::unfold;
    unfold::lemma_unfold_v_pns_same(n, o);
    unfold::lemma_unfold_v_phase_spec(n);
    assert forall|k: PacketKind| #[trigger] n.v_recv(k).received_pns() == o.v_recv(k).received_pns() && (k is OneRtt ==> n.v_recv(k).top()
        == o.v_recv(k).top()) by {
        unfold::lemma_unfold_v_recv(n, k);
        unfold::lemma_unfold_v_recv(o, k);
    }
    assert forall|k: PacketKind, x: u64| #[trigger] n.v_recv(k).received_pns().contains(x) implies rx_has(l, k, x) by {
        assert(o.v_recv(k).received_pns().contains(x));
    }
    assert(n.v_recv(PacketKind::OneRtt).received_pns() == o.v_recv(PacketKind::OneRtt).received_pns());
}

/// A step that keeps the CRYPTO read, or the spaces, processed no packet.
pub proof fn lemma_kept_pns(o: SpecConn, n: SpecConn)
    ensures
        n.v_crypto_kept(o) ==> n.v_pns_same(o),
        n.v_crypto_kept_base(o) ==> n.v_pns_same(o),
        n.v_crypto_kept_sent(o) ==> n.v_pns_same(o),
        forall|k: Option<PacketKind>| #[trigger] n.v_crypto_kept_but(o, k) ==> n.v_pns_same(o),
        n.spaces == o.spaces && n.hs.ids == o.hs.ids ==> n.v_pns_same(o),
{
    use crate::api_spec::conn_vocab::unfold;
    unfold::lemma_unfold_v_crypto_kept(n, o);
    unfold::lemma_unfold_v_crypto_kept_base(n, o);
    unfold::lemma_unfold_v_crypto_kept_sent(n, o);
    unfold::lemma_unfold_v_pns_same(n, o);
    unfold::lemma_unfold_v_crypto_kept_but(n, o, None);
    assert forall|k: Option<PacketKind>| #[trigger] n.v_crypto_kept_but(o, k) implies n.v_pns_same(o) by {
        unfold::lemma_unfold_v_crypto_kept_but(n, o, k);
    }
}

/// More packets in the log.
proof fn lemma_got_more(v: SpecConn, l: Seq<RxPkt>, x: RxPkt)
    requires
        got_in(v, l),
    ensures
        got_in(v, l.push(x)),
{
    let m = l.push(x);
    assert forall|k: PacketKind, n: u64| #[trigger] v.v_recv(k).received_pns().contains(n) implies rx_has(m, k, n) by {
        assert(rx_has(l, k, n));
        let j = choose|j: int| 0 <= j < l.len() && (#[trigger] l[j]).p.kind == k && l[j].p.pn == n;
        assert(m[j] == l[j]);
    }
    if let Some(t) = v.v_recv(PacketKind::OneRtt).top() {
        assert(rx_at(l, t.0, t.1));
        let j = choose|j: int| 0 <= j < l.len() && (#[trigger] l[j]).p.kind is OneRtt && l[j].p.pn == t.0 && l[j].now == t.1;
        assert(m[j] == l[j]);
    }
}

/// The packets `ps`, `add` those processed, from `v` to `v2`.
proof fn lemma_got_ran(l: Seq<RxPkt>, v: SpecConn, path: PathId, len: usize, now: u64, sent: nat, first: Seq<u8>, ps: Seq<SpecPlain>, v2: SpecConn, add: Seq<RxPkt>)
    requires
        got_in(v, l),
        all_got(v, l),
        packets_got(v, path, len, now, sent, first, ps, v2, add),
        v2.v_now_spec() == now,
    ensures
        got_in(v2, l + add),
        all_got(v2, l + add),
    decreases ps.len(),
{
    reveal(packets_got);
    if ps.len() == 0 {
        assert(l + add =~= l);
    } else {
        let (m, a) = choose|m: SpecConn, a: Seq<RxPkt>|
            packets_got(v, path, len, now, sent, first, ps.drop_last(), m, a) && #[trigger] packet_got(m, path, len, now, sent, first, ps.last(), v2, a, add);
        let p = ps.last();
        reveal(packet_runs);
        reveal(gate_moves);
        lemma_got_ran(l, v, path, len, now, sent, first, ps.drop_last(), m, a);
        if packet_taken(m, path, len, first, p) {
            let x = RxPkt { path, now, sent, p };
            let l2 = l + add;
            lemma_got_more(m, l + a, x);
            assert(l2 =~= (l + a).push(x));
            assert(l2[l2.len() - 1] == x);
            assert forall|k: PacketKind, n: u64| #[trigger] v2.v_recv(k).received_pns().contains(n) implies rx_has(l2, k, n) by {
                if k == p.kind && n == p.pn {
                } else {
                    assert(m.v_recv(k).received_pns().contains(n));
                }
            }
            assert(all_got(v2, l2)) by {
                assert forall|j: int| 0 <= j < l2.len() implies v2.v_recv((#[trigger] l2[j]).p.kind).received_pns().contains(l2[j].p.pn) by {
                    if j < l2.len() - 1 {
                        assert(l2[j] == (l + a)[j]);
                        assert(m.v_recv(l2[j].p.kind).received_pns().contains(l2[j].p.pn));
                    }
                }
            }
            if let Some(t) = v2.v_recv(PacketKind::OneRtt).top() {
                if p.kind is OneRtt && t == (p.pn, now) {
                } else {
                    assert(m.v_recv(PacketKind::OneRtt).top() == Some(t));
                }
            }
        }
    }
}

/// `on_datagram`, the connection still open.
pub proof fn lemma_got_dgram(old: SpecConn, v0: SpecConn, v: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, sent: nat, first: Seq<u8>, ps: Seq<SpecPlain>, a: Seq<RxPkt>)
    requires
        got_tied(old),
        v0.v_phase_spec() is Open,
        v0.v_pns_same(old),
        packets_got(v0, path, len, now, sent, first, ps, v, a),
        new.v_phase_spec() is Open,
        new.v_pns_same(v),
        new.v_now_spec() == v.v_now_spec(),
        new.v_now_spec() == now,
        new.rx_log == old.rx_log + a,
    ensures
        got_tied(new),
{
    reveal(got_tied);
    lemma_got_moved(old, v0, old.rx_log);
    lemma_got_ran(old.rx_log, v0, path, len, now, sent, first, ps, v, a);
    lemma_got_moved(v, new, new.rx_log);
}

/// A frame of the packets `l` is one of some packet of it.
proof fn lemma_rx_frame(l: Seq<RxPkt>, i: int) -> (r: (int, int))
    requires
        0 <= i < rx_of(l).len(),
    ensures
        0 <= r.0 < l.len() && 0 <= r.1 < l[r.0].p.frames.len() && l[r.0].p.frames[r.1] == frames_of(rx_of(l))[i],
    decreases l.len(),
{
    let a = rx_of(l.drop_last());
    assert(l.len() > 0);
    if i < a.len() {
        let r = lemma_rx_frame(l.drop_last(), i);
        assert(rx_of(l)[i] == a[i]);
        r
    } else {
        assert(rx_of(l)[i] == pkt_frames(l.last())[i - a.len()]);
        (l.len() - 1, i - a.len())
    }
}

/// Some frame told us of the largest Retire Prior To.
proof fn lemma_told_at(g: Seq<SpecFrame>, q: u64) -> (i: int)
    requires
        q < told_prior(g),
    ensures
        0 <= i < g.len() && g[i] is NewConnectionId && q < g[i]->retire_prior_to,
    decreases g.len(),
{
    if g.last() is NewConnectionId && q < g.last()->retire_prior_to {
        g.len() - 1
    } else {
        lemma_told_at(g.drop_last(), q)
    }
}

/// What a tied record may retire, the client gave or told us to retire.
pub proof fn lemma_retire_told(cs: Seq<u8>, limit: u64, l: Seq<RxPkt>, p: PeerCids, q: u64)
    requires
        peer_tied(cs, limit, frames_of(rx_of(l)), p),
        p.may_retire(q),
    ensures
        retire_told(l, q),
{
    reveal(peer_tied);
    let g = frames_of(rx_of(l));
    if q < told_prior(g) {
        let i = lemma_told_at(g, q);
        let (j, n) = lemma_rx_frame(l, i);
        assert(retires(l[j].p.frames[n], q));
    } else if q != 0 {
        let x = p.received_cids()[q];
        let t = tok_view(x.1);
        assert(gave(cs, g, q, x.0, t));
        let i = choose|i: int| 0 <= i < g.len() && t is Some && gives(#[trigger] g[i], q, x.0, t->0);
        let (j, n) = lemma_rx_frame(l, i);
        assert(retires(l[j].p.frames[n], q));
    }
}

/// `poll_transmit` on an open connection, of its frames alone.
pub proof fn lemma_acks_sent(old: SpecConn, new: SpecConn, d: SpecOutDatagram, cs: Seq<u8>, limit: u64)
    requires
        got_tied(new),
        new.rx_log == old.rx_log,
        new.hs.local_tp == old.hs.local_tp,
        peer_tied(cs, limit, frames_of(rx_of(old.rx_log)), old.cids.peer_cids),
        forall|k: PacketKind| (#[trigger] new.v_recv(k)).wf() && new.v_recv(k).kind_spec() == k,
        crate::api_spec::conn_vocab::v_transmit_ok(old, new, d),
    ensures
        conn_acks_told(old, new, Some(d)),
{
    reveal(conn_acks_told);
    reveal(got_tied);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_now_spec(new);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_transmit_ok(old, new, d);
    let (l, exp, at) = (old.rx_log, old.hs.local_tp@.ack_delay_exponent, new.v_now_spec());
    assert forall|x: int, y: int| 0 <= x < d.packets.len() && 0 <= y < d.packets[x].frames.len() implies frame_told(
        l,
        d.packets[x].kind,
        #[trigger] d.packets[x].frames[y],
        at,
        exp,
    ) by {
        let k = d.packets[x].kind;
        crate::api_spec::conn_vocab::unfold::lemma_unfold_v_packet_said(new, old, d.packets[x]);
        match d.packets[x].frames[y] {
            SpecFrame::Ack(a) => {
                let r = new.v_recv(k);
                assert(packet_says(d.packets[x], r, at, exp, old.cids.peer_cids));
                r.lemma_seen_received();
                assert forall|n: u64| #[trigger] ack_contains(a, n) implies rx_has(l, k, n) by {
                    assert(r.seen().contains(n));
                    assert(r.received_pns().contains(n));
                }
                reveal(frames_timed);
                assert(ack_timed(a, r.heard(), at, exp));
                if k is OneRtt {
                    let t = r.top()->0;
                    assert(rx_at(l, t.0, t.1));
                    let j = choose|j: int| 0 <= j < l.len() && (#[trigger] l[j]).p.kind is OneRtt && l[j].p.pn == t.0 && l[j].now == t.1;
                    assert(a.delay == ack_delay_field(at, l[j].now, exp));
                }
            },
            SpecFrame::RetireConnectionId(q) => {
                assert(packet_says(d.packets[x], new.v_recv(k), at, exp, old.cids.peer_cids));
                reveal(frames_retire);
                lemma_retire_told(cs, limit, l, old.cids.peer_cids, q);
            },
            _ => {},
        }
    }
}

/// A datagram of nothing but closes says nothing of what came.
pub proof fn lemma_acks_closing(old: SpecConn, new: SpecConn, d: SpecOutDatagram)
    requires
        crate::api_spec::p9c::close_carries(old, d),
    ensures
        conn_acks_told(old, new, Some(d)),
{
    reveal(conn_acks_told);
}

// ---- What the clause refuses.

/// An ACK of a packet number never processed.
pub proof fn lemma_ack_unprocessed_rejects(old: SpecConn, new: SpecConn, d: SpecOutDatagram, x: int, y: int, a: SpecAck, n: u64)
    requires
        0 <= x < d.packets.len() && 0 <= y < d.packets[x].frames.len(),
        d.packets[x].frames[y] == SpecFrame::Ack(a),
        ack_contains(a, n),
        forall|j: int| 0 <= j < old.rx_log.len() ==> !((#[trigger] old.rx_log[j]).p.kind == d.packets[x].kind && old.rx_log[j].p.pn == n),
    ensures
        !conn_acks_told(old, new, Some(d)),
{
    reveal(conn_acks_told);
    if conn_acks_told(old, new, Some(d)) {
        assert(frame_told(old.rx_log, d.packets[x].kind, d.packets[x].frames[y], new.v_now_spec(), old.hs.local_tp@.ack_delay_exponent));
        assert(rx_has(old.rx_log, d.packets[x].kind, n));
    }
}

/// A 1-RTT ACK whose delay is none of the times since a packet with its largest number was processed.
pub proof fn lemma_ack_delay_rejects(old: SpecConn, new: SpecConn, d: SpecOutDatagram, x: int, y: int, a: SpecAck)
    requires
        0 <= x < d.packets.len() && 0 <= y < d.packets[x].frames.len(),
        d.packets[x].frames[y] == SpecFrame::Ack(a),
        d.packets[x].kind is OneRtt,
        forall|j: int| 0 <= j < old.rx_log.len() && (#[trigger] old.rx_log[j]).p.kind is OneRtt && old.rx_log[j].p.pn == a.largest ==> a.delay
            != ack_delay_field(new.v_now_spec(), old.rx_log[j].now, old.hs.local_tp@.ack_delay_exponent),
    ensures
        !conn_acks_told(old, new, Some(d)),
{
    reveal(conn_acks_told);
    if conn_acks_told(old, new, Some(d)) {
        assert(frame_told(old.rx_log, d.packets[x].kind, d.packets[x].frames[y], new.v_now_spec(), old.hs.local_tp@.ack_delay_exponent));
    }
}

/// A RETIRE_CONNECTION_ID for an ID no frame gave or told us to retire.
pub proof fn lemma_retire_untold_rejects(old: SpecConn, new: SpecConn, d: SpecOutDatagram, x: int, y: int, q: u64)
    requires
        0 <= x < d.packets.len() && 0 <= y < d.packets[x].frames.len(),
        d.packets[x].frames[y] == SpecFrame::RetireConnectionId(q),
        q != 0,
        forall|j: int, i: int| 0 <= j < old.rx_log.len() && 0 <= i < old.rx_log[j].p.frames.len() ==> !retires(#[trigger] old.rx_log[j].p.frames[i], q),
    ensures
        !conn_acks_told(old, new, Some(d)),
{
    reveal(conn_acks_told);
    if conn_acks_told(old, new, Some(d)) {
        assert(frame_told(old.rx_log, d.packets[x].kind, d.packets[x].frames[y], new.v_now_spec(), old.hs.local_tp@.ack_delay_exponent));
    }
}

} // verus!
