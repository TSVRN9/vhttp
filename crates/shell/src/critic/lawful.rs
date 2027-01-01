//! Histories of a lawful server that the statement refused until its clause was put right, and the breach that each clause still refuses
//! (docs/rca/2026-12-25-count-of-another-moment.md). A lemma about a clause that was too strict is named after the rule it
//! refuses.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_refused::rfc_h3_close;
#[cfg(verus_keep_ghost)]
use h3::conn::spec_requests::no_internal;
use h3::request::ReqError;
#[cfg(verus_keep_ghost)]
use h3::request::rfc_request_stream;
use quic::ack::SpecAck;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::loss_delay_spec;
use quic::api::recovery::BURST;
use quic::api_spec::conn_api::SpecPathRtt;
use quic::datagram::{SpecOutPacket, MAX_DATAGRAM};
use quic::frame::SpecFrame;
use quic::payload::PacketKind;

verus! {

// =====================================================================================================================
// Loss recovery
// =====================================================================================================================

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.8
//# A sender SHOULD NOT consider itself application limited if it
//# would have fully utilized the congestion window without pacing delay.
/// MM-140 (fixed), which was too strict: a burst that a probe's datagram brings to its limit lets the window grow. The clause left such a
/// datagram out of the burst, which the connection counts.
pub proof fn lemma_probe_no_burst_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, x: Act, k: PacketKind, pn: u64)
    requires
        x matches Act::Sent { ps, .. } && burst_most(h, b) + ps_flight(ps) + MAX_DATAGRAM > BURST,
        probes(h, b) > 0 && can_probe(x->Sent_ps),
        find_pkt(pkts(h, b.push(x)), k, pn) matches Some(y) && uncounted(h, cfg, l, b.push(x), y),
        is_acked(b.push(x), k, pn),
    ensures
        burst(h, cfg, l, b.push(x), false) == burst(h, cfg, l, b, false),
        act_ok(h, cfg, l, b.push(x), Act::Counted { k, pn, grow: true }),
{
    let a = b.push(x);
    assert(a.drop_last() =~= b);
    crate::critic::rtt::lemma_paced_window_stays_rejects(h, cfg, l, a, k, pn);
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.2.1
//# If
//# no additional data can be sent, the server's PTO timer MUST NOT be
//# armed until datagrams have been received from the client because
//# packets sent on PTO count against the anti-amplification limit.
/// A probe timeout that expires while the amplification limit lets nothing go is refused of each act, as of the proved lives.
pub proof fn lemma_pto_no_room_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind)
    requires
        !probe_let(h, cfg, l, a),
    ensures
        !act_ok(h, cfg, l, a, Act::Pto { k }),
{
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1
//# For the purposes of
//# avoiding amplification prior to address validation, servers MUST
//# count all of the payload bytes received in datagrams that are
//# uniquely attributed to a single connection.
/// MM-141 (fixed), which was too strict: the limit has room for a probe by the bytes that count for it, though not by those of the datagrams
/// whose connection ID the client may use by now. The probe timeout may expire.
pub proof fn lemma_pto_told_ids_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind)
    requires
        a.len() > 0 && !(a.last() is Gone),
        pto_at(h, cfg, l, a, k) matches Some(t) && t <= time_of(h, a),
        bytes_to(h, a, current_path(h, cfg, l, a)) >= 3 * bytes_from(h, cfg, l, turn_end(h, a), current_path(h, cfg, l, a)),
        bytes_to(h, a, current_path(h, cfg, l, a)) < 3 * bytes_for(h, l, turn_end(h, a), current_path(h, cfg, l, a)),
    ensures
        act_ok(h, cfg, l, a, Act::Pto { k }),
{
    assert(probe_let(h, cfg, l, a));
    lemma_pto_may(h, cfg, l, a, k);
}

proof fn lemma_pto_may(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind)
    requires
        a.len() > 0 && !(a.last() is Gone),
        pto_at(h, cfg, l, a, k) matches Some(t) && t <= time_of(h, a),
        probe_let(h, cfg, l, a),
    ensures
        act_ok(h, cfg, l, a, Act::Pto { k }),
{
    hide(pto_at);
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.6.2
//# A sender establishes persistent congestion after the receipt of an
//# acknowledgment if two packets that are ack-eliciting are declared
//# lost, and:
/// MM-142 (fixed), which was too strict: one datagram brings two lots of losses, both declared before the first is judged. Act `n` counted
/// persistent congestion for the first; packet `j` is of the second, which the controller had not taken yet, and it is judged by itself.
pub proof fn lemma_persist_by_losses_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr, n: int, i: int, j: int)
    requires
        0 <= n < a.len() && !(a.last() is Gone),
        a[n] == (Act::Persist { to }),
        persistent_loss(h, cfg, l, a, to, i, j),
        is_lost(a.take(n), pkts(h, a)[i].k, pkts(h, a)[i].pn) && is_lost(a.take(n), pkts(h, a)[j].k, pkts(h, a)[j].pn),
        is_counted(a, pkts(h, a)[i].k, pkts(h, a)[i].pn) && is_counted(a, pkts(h, a)[j].k, pkts(h, a)[j].pn),
        !is_counted(a.take(n), pkts(h, a)[j].k, pkts(h, a)[j].pn),
        forall|m: int| 0 <= m < a.len() && #[trigger] a[m] == (Act::Persist { to }) ==> m == n,
    ensures
        persisted(h, a, to, i, j),
        act_ok(h, cfg, l, a, Act::Persist { to }),
{
    assert(lasts_anew(h, cfg, l, a, to)) by {
        reveal(lasts_anew);
        assert(persist_new(h, a, to, i, j));
    }
    lemma_persist_may(h, cfg, l, a, to);
}

proof fn lemma_persist_may(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr)
    requires
        a.len() > 0 && !(a.last() is Gone),
        lasts_anew(h, cfg, l, a, to),
    ensures
        act_ok(h, cfg, l, a, Act::Persist { to }),
{
}

/// Persistent congestion counted once more for packets that the controller had taken when it counted the last one is refused.
pub proof fn lemma_persist_twice_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr, n: int)
    requires
        0 <= n < a.len(),
        a[n] == (Act::Persist { to }),
        forall|i: int, j: int| #[trigger] persistent_loss(h, cfg, l, a, to, i, j) ==> {
            &&& is_counted(a, pkts(h, a)[i].k, pkts(h, a)[i].pn) ==> is_counted(a.take(n), pkts(h, a)[i].k, pkts(h, a)[i].pn)
            &&& is_counted(a, pkts(h, a)[j].k, pkts(h, a)[j].pn) ==> is_counted(a.take(n), pkts(h, a)[j].k, pkts(h, a)[j].pn)
        },
    ensures
        !act_ok(h, cfg, l, a, Act::Persist { to }),
{
    if lasts_anew(h, cfg, l, a, to) {
        lemma_persist_old(h, cfg, l, a, to, n);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_persist_old(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr, n: int)
    requires
        0 <= n < a.len(),
        a[n] == (Act::Persist { to }),
        forall|i: int, j: int| #[trigger] persistent_loss(h, cfg, l, a, to, i, j) ==> {
            &&& is_counted(a, pkts(h, a)[i].k, pkts(h, a)[i].pn) ==> is_counted(a.take(n), pkts(h, a)[i].k, pkts(h, a)[i].pn)
            &&& is_counted(a, pkts(h, a)[j].k, pkts(h, a)[j].pn) ==> is_counted(a.take(n), pkts(h, a)[j].k, pkts(h, a)[j].pn)
        },
        lasts_anew(h, cfg, l, a, to),
    ensures
        false,
{
    hide(persistent_loss);
    hide(is_counted);
    reveal(lasts_anew);
    let (i, j) = choose|i: int, j: int| #[trigger] persistent_loss(h, cfg, l, a, to, i, j) && persist_new(h, a, to, i, j);
    assert(a[n] == (Act::Persist { to }));
}

/// Frames that are no news leave the number to wait by.
proof fn lemma_waited_stays(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, m: int)
    requires
        0 <= n <= m,
        forall|i: int| n <= i < m ==> !#[trigger] news(h, cfg, l, q, o, i),
    ensures
        waited(h, cfg, l, q, o, m) == waited(h, cfg, l, q, o, n),
    decreases m - n,
{
    if n < m {
        assert(!news(h, cfg, l, q, o, m - 1));
        lemma_waited_stays(h, cfg, l, q, o, n, m - 1);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.1.2
//# If packets sent prior to the largest acknowledged packet cannot yet
//# be declared lost, then a timer SHOULD be set for the remaining time.
/// MM-143 (fixed), which was too strict: an ACK frame that is no news, after one that was, does not move the number that the loss timer waits
/// by, though it names a larger one: a packet of ours that is not ack-eliciting, say. RFC 9002 A.7 does nothing with it.
pub proof fn lemma_old_ack_waited_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, x: SpecAck, y: SpecAck)
    requires
        o is Opened && o->Opened_p.frames.len() == 2,
        o->Opened_p.frames[0] == SpecFrame::Ack(x) && o->Opened_p.frames[1] == SpecFrame::Ack(y),
        x.largest < y.largest,
        news(h, cfg, l, q, o, 0) && !news(h, cfg, l, q, o, 1),
        top_named(frames_in(h, q), o->Opened_p.kind) is None,
    ensures
        loss_wait(h, cfg, l, q.push(o), o->Opened_p.kind) matches Some((m, _)) && m == x.largest,
{
    let p = o->Opened_p;
    let a = q.push(o);
    assert(a.drop_last() =~= q);
    assert(has_news(h, cfg, l, a, p.kind));
    lemma_waited_stays(h, cfg, l, q, o, 1, 2);
    let fs = frs(p.kind, p.pn, 0, arbitrary(), p.frames.take(1));
    assert(fs.len() == 1 && fs.last().f == SpecFrame::Ack(x) && fs.last().k == p.kind);
    assert(top_named(fs.drop_last(), p.kind) is None);
    assert(waited(h, cfg, l, q, o, 1) == Some(x.largest));
}

/// The breach: an ACK frame that is news names a number above packet `i`, which is in flight, and whatever comes after it is no news. The loss
/// timer is set, and a probe timeout is refused.
#[verifier::spinoff_prover]
pub proof fn lemma_pto_beside_news_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, y: SpecAck, i: int, k: PacketKind)
    requires
        o is Opened && 0 <= n < o->Opened_p.frames.len(),
        o->Opened_p.frames[n] == SpecFrame::Ack(y) && news(h, cfg, l, q, o, n),
        forall|m: int| n < m < o->Opened_p.frames.len() ==> !#[trigger] news(h, cfg, l, q, o, m),
        0 <= i < pkts(h, q.push(o)).len(),
        pkts(h, q.push(o))[i].counts && outstanding(h, cfg, l, q.push(o), pkts(h, q.push(o))[i]),
        pkts(h, q.push(o))[i].k == o->Opened_p.kind && pkts(h, q.push(o))[i].pn < y.largest,
        // its loss time is one the clock can read
        loss_wait(h, cfg, l, q.push(o), o->Opened_p.kind) matches Some((_, d)) ==> pkts(h, q.push(o))[i].time + d < u64::MAX,
    ensures
        !act_ok(h, cfg, l, q.push(o), Act::Pto { k }),
{
    lemma_news_waited(h, cfg, l, q, o, n, y);
    let (p, a) = (o->Opened_p, q.push(o));
    let w = loss_wait(h, cfg, l, a, p.kind)->0;
    let t = pkts(h, a)[i].time + w.1;
    assert(lost_at(h, cfg, l, a, t));
    crate::critic::timers::lemma_pto_beside_loss_rejects(h, cfg, l, a, k, t);
}

/// What the loss timer waits by, then.
proof fn lemma_news_waited(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, y: SpecAck)
    requires
        o is Opened && 0 <= n < o->Opened_p.frames.len(),
        o->Opened_p.frames[n] == SpecFrame::Ack(y) && news(h, cfg, l, q, o, n),
        forall|m: int| n < m < o->Opened_p.frames.len() ==> !#[trigger] news(h, cfg, l, q, o, m),
    ensures
        loss_wait(h, cfg, l, q.push(o), o->Opened_p.kind) matches Some((m, _)) && m >= y.largest,
{
    let (p, a) = (o->Opened_p, q.push(o));
    assert(a.drop_last() =~= q);
    assert(has_news(h, cfg, l, a, p.kind));
    let fs = frs(p.kind, p.pn, 0, arbitrary(), p.frames.take(n + 1));
    assert(fs.len() == n + 1 && fs.last().f == SpecFrame::Ack(y) && fs.last().k == p.kind);
    assert(waited(h, cfg, l, q, o, n + 1) matches Some(m) && m >= y.largest);
    lemma_waited_stays(h, cfg, l, q, o, n + 1, p.frames.len() as int);
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.4
//# Alternatively, instead of sending an ack-eliciting packet, the sender
//# MAY mark any packets still in flight as lost.
/// MM-147 (fixed), which was too strict: a probe timeout of `k` expired (`a`), and the client had two paths validated meanwhile: `x` and `y` answer
/// it, and are no probes. The server then gives a packet up in place of the probe it still owes.
pub proof fn lemma_path_pays_probe_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, y: Act, k: PacketKind,
    pn: u64, z: Pkt)
    requires
        a.len() > 0 && a.last() == (Act::Pto { k }),
        x matches Act::Sent { ps, .. } && !can_probe(ps),
        y matches Act::Sent { ps, .. } && !can_probe(ps),
        !discarded(h, cfg, l, a.push(x).push(y), k),
        find_pkt(pkts(h, a.push(x).push(y)), k, pn) == Some(z) && z.counts && z.eliciting && outstanding(h, cfg, l, a.push(x).push(y), z),
        fated(h, cfg, l, a.push(x).push(y), z) is None,
    ensures
        probes(h, a.push(x).push(y)) == 2,
        act_ok(h, cfg, l, a.push(x).push(y), Act::Lost { k, pn, est: rtt(h, cfg, l, a.push(x).push(y), z.to) }),
{
    let b = a.push(x);
    let c = b.push(y);
    assert(b.drop_last() =~= a && c.drop_last() =~= b);
    assert(unprobed(h, cfg, l, a, k));
    assert(!probed_in(x->Sent_ps, k) && !probed_in(y->Sent_ps, k));
    assert(unprobed(h, cfg, l, b, k));
    assert(probes(h, a) == 2);
    assert(b.last() == x && c.last() == y);
    assert(probes(h, b) == 2);
    lemma_evict_may(h, cfg, l, c, k, pn, z, k);
}

/// While a space waits for its probe, a packet that nothing else decided may be given up.
proof fn lemma_evict_may(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64, x: Pkt, j: PacketKind)
    requires
        a.len() > 0 && !(a.last() is Gone),
        find_pkt(pkts(h, a), k, pn) == Some(x) && x.counts && x.eliciting && outstanding(h, cfg, l, a, x) && fated(h, cfg, l, a, x) is None,
        unprobed(h, cfg, l, a, j) && !discarded(h, cfg, l, a, j),
    ensures
        act_ok(h, cfg, l, a, Act::Lost { k, pn, est: rtt(h, cfg, l, a, x.to) }),
{
}

/// The breach: the probe went out, and packets are given up all the same. `a` is after a timeout of `k`, the only space with a packet in flight.
pub proof fn lemma_evict_probed_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, k: PacketKind, pn: u64)
    requires
        a.len() > 0 && a.last() == (Act::Pto { k }),
        forall|j: PacketKind| !#[trigger] unprobed(h, cfg, l, a.drop_last(), j),
        forall|j: PacketKind| j != k ==> !#[trigger] in_wait(h, cfg, l, a.drop_last(), j),
        x matches Act::Sent { ps, .. } && probed_in(ps, k),
        find_pkt(pkts(h, a.push(x)), k, pn) matches Some(y) ==> fated(h, cfg, l, a.push(x), y) is None && !overtaken(
            y,
            top_named(frames_in(h, a.push(x)), k),
            time_of(h, a.push(x)),
            loss_delay_spec(rtt(h, cfg, l, a.push(x), current_path(h, cfg, l, a.push(x)))),
        ),
    ensures
        forall|est: SpecPathRtt| !#[trigger] act_ok(h, cfg, l, a.push(x), Act::Lost { k, pn, est }),
{
    let b = a.push(x);
    assert(b.drop_last() =~= a);
    assert forall|j: PacketKind| !#[trigger] unprobed(h, cfg, l, b, j) by {
        assert(!unprobed(h, cfg, l, a.drop_last(), j));
        if j != k {
            assert(!in_wait(h, cfg, l, a.drop_last(), j));
            assert(!unprobed(h, cfg, l, a, j));
        }
    }
    crate::critic::clauses::lemma_loss_invented_rejects(h, cfg, l, b, k, pn);
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7
//# An endpoint MUST NOT send a packet if it would cause bytes_in_flight
//# (see Appendix B.2) to be larger than the congestion window, unless
//# the packet is sent on a PTO timer expiration (see Section 6.2) or
//# when entering recovery (see Section 7.3.2).
/// The breach: a datagram that only validates a path goes past the window, as a probe timeout expired.
pub proof fn lemma_path_past_window_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, i: int)
    requires
        0 <= i < ps.len() && pkt_of(ev_now(h[at]), ev_peer(h[at]), ps[i]).counts,
        !can_probe(ps),
        flight_bytes(h, cfg, l, a, ev_peer(h[at])) + ps_flight(ps) > cc(h, a, ev_peer(h[at])).cwnd,
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
}

// =====================================================================================================================
// Paths
// =====================================================================================================================

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.5
//# An endpoint that exhausts available connection IDs cannot probe new
//# paths or initiate migration, nor can it respond to probes or attempts
//# by its peer to migrate.
/// MM-144 (fixed), which was too strict: the client's packet comes from the new address `x`, and it gave us no ID to send there with. The
/// connection stays on the path to `to`, whose round trip its timers go by.
pub proof fn lemma_moves_without_id_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, to: Addr)
    requires
        a.len() > 1 && a.last() is Opened,
        current_path(h, cfg, l, a) == x && current_path(h, cfg, l, a.drop_last()) == to && to != x,
        forall|c: Seq<u8>| !#[trigger] cid_for(h, a, c, x),
    ensures
        act_ok(h, cfg, l, a, Act::Path { to }),
        current_path(h, cfg, l, a.push(Act::Path { to })) == to,
{
    let m = Map::<Seq<u8>, Addr>::empty();
    assert(set_aside(h, a, x, m));
    reveal(path_ok);
    lemma_path_may(h, cfg, l, a, to);
}

/// No ID that may go to `x` counts against it (the client moved there from an address that no holder of one is directly joined to, and
/// none is left unused): the connection may stay where it is.
pub proof fn lemma_moves_past_unjoined_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, to: Addr)
    requires
        a.len() > 1 && a.last() is Opened,
        current_path(h, cfg, l, a) == x && current_path(h, cfg, l, a.drop_last()) == to && to != x,
        forall|c: Seq<u8>| #[trigger] cid_for(h, a, c, x) ==> !counts_for(h, a, c, x),
    ensures
        act_ok(h, cfg, l, a, Act::Path { to }),
{
    let m = Map::<Seq<u8>, Addr>::empty();
    assert(set_aside(h, a, x, m));
    reveal(path_ok);
    lemma_path_may(h, cfg, l, a, to);
}

/// The ID went on: each that may go to `x` went last to an address that no packet with the same Destination Connection ID as `x`'s came
/// from, though it may have gone to one that did before. The connection may stay where it is.
pub proof fn lemma_moves_past_went_on_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, to: Addr, at: spec_fn(Seq<u8>) -> int, z: spec_fn(Seq<u8>) -> Addr)
    requires
        a.len() > 1 && a.last() is Opened,
        current_path(h, cfg, l, a) == x && current_path(h, cfg, l, a.drop_last()) == to && to != x,
        forall|c: Seq<u8>| #[trigger] cid_for(h, a, c, x) ==> c.len() > 0 && !twice_given(h, a, c) && 0 <= at(c) < a.len()
            && sent_with(h, a[at(c)], c, z(c)) && last_with(h, a, at(c), c) && z(c) != x && !one_id(h, a, x, z(c)),
    ensures
        act_ok(h, cfg, l, a, Act::Path { to }),
{
    assert forall|c: Seq<u8>| #[trigger] cid_for(h, a, c, x) implies !counts_for(h, a, c, x) by {
        assert(sent_with(h, a[at(c)], c, z(c)));
        assert forall|n: int, y: Addr| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], c, y) && last_with(h, a, n, c) implies !(y == x || one_id(h, a, x, y)) by {
            if n < at(c) {
                assert(!sent_with(h, a[at(c)], c, z(c)));
            }
            if at(c) < n {
                assert(!sent_with(h, a[n], c, y));
            }
            assert(n == at(c));
            assert(y == z(c));
        }
    }
    lemma_moves_past_unjoined_rejects(h, cfg, l, a, x, to);
}

/// The breach: `x` is directly joined to the address the ID `c` went to last, and may be sent to with it.
pub proof fn lemma_stays_behind_joined_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, c: Seq<u8>, n: int, y: Addr, to: Addr)
    requires
        a.len() > 0,
        current_path(h, cfg, l, a) == x,
        cid_for(h, a, c, x),
        0 <= n < a.len() && sent_with(h, a[n], c, y) && one_id(h, a, x, y),
        last_with(h, a, n, c),
        forall|z: Addr| #[trigger] addrs(h, a).contains(z) && z != x ==> !without_id(h, a, z),
        !too_small(h, cfg, l, a, x),
    ensures
        !act_ok(h, cfg, l, a, Act::Path { to }),
{
    lemma_stays_behind_rejects(h, cfg, l, a, x, c, to);
}

/// The breach: an ID that may go to `x` was never sent to any address.
pub proof fn lemma_stays_behind_unused_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, c: Seq<u8>, to: Addr)
    requires
        a.len() > 0,
        current_path(h, cfg, l, a) == x,
        cid_for(h, a, c, x),
        forall|n: int, y: Addr| 0 <= n < a.len() ==> !#[trigger] sent_with(h, a[n], c, y),
        forall|z: Addr| #[trigger] addrs(h, a).contains(z) && z != x ==> !without_id(h, a, z),
        !too_small(h, cfg, l, a, x),
    ensures
        !act_ok(h, cfg, l, a, Act::Path { to }),
{
    lemma_stays_behind_rejects(h, cfg, l, a, x, c, to);
}

proof fn lemma_path_may(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr)
    requires
        path_ok(h, cfg, l, a, to),
    ensures
        act_ok(h, cfg, l, a, Act::Path { to }),
{
    assert(a.len() > 0 && !(a.last() is Gone)) by {
        reveal(path_ok);
    }
}

/// The same of a path that carries no 1200 bytes (RFC 9000 §14.2): act `n` sent it a challenge of that size, and the answer did not come.
pub proof fn lemma_moves_to_small_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, to: Addr, n: int)
    requires
        a.len() > 1 && a.last() is Opened,
        current_path(h, cfg, l, a) == x && current_path(h, cfg, l, a.drop_last()) == to && to != x,
        validated(h, a, x) && !carried_full(h, a, x) && small_at(h, cfg, l, a, n, x),
    ensures
        act_ok(h, cfg, l, a, Act::Path { to }),
{
    reveal(path_ok);
    lemma_path_may(h, cfg, l, a, to);
}

/// The breach: the ID `c` may be used at the client's new address, every other address the client came from has one of its own, and nothing
/// shows that the path is too small. The connection stays behind.
pub proof fn lemma_stays_behind_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, c: Seq<u8>, to: Addr)
    requires
        a.len() > 0,
        current_path(h, cfg, l, a) == x,
        cid_for(h, a, c, x),
        counts_for(h, a, c, x),
        forall|y: Addr| #[trigger] addrs(h, a).contains(y) && y != x ==> !without_id(h, a, y),
        !too_small(h, cfg, l, a, x),
    ensures
        !act_ok(h, cfg, l, a, Act::Path { to }),
{
    assert(!no_id_for(h, a, x)) by {
        assert forall|m: Map<Seq<u8>, Addr>| !#[trigger] set_aside(h, a, x, m) by {
            if set_aside(h, a, x, m) {
                assert(cid_for(h, a, c, x));
                assert(addrs(h, a).contains(m[c]));
            }
        }
    }
    reveal(path_ok);
    lemma_path_must(h, cfg, l, a, to);
}

proof fn lemma_path_must(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr)
    requires
        a.len() > 0,
        !path_ok(h, cfg, l, a, to),
    ensures
        !act_ok(h, cfg, l, a, Act::Path { to }),
{
}

/// The breach: a packet came from an address that the connection has no ID for, and it does not stay on its path, which it can use, but goes to
/// one that the client left.
pub proof fn lemma_goes_astray_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr)
    requires
        a.len() > 0 && a.last() is Opened,
        to != current_path(h, cfg, l, a.drop_last()),
        !unusable(h, cfg, l, a, current_path(h, cfg, l, a.drop_last())),
    ensures
        !act_ok(h, cfg, l, a, Act::Path { to }),
{
    reveal(path_ok);
    lemma_path_must(h, cfg, l, a, to);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3.3
//# In response to an apparent migration, endpoints MUST validate the
//# previously active path using a PATH_CHALLENGE frame.
/// No proof that a path is too small: the challenge to it found nobody, as the client had left. Act `i` opened a packet of the handshake from there.
pub proof fn lemma_left_is_small_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, i: int)
    requires
        0 <= i < a.len(),
        a[i] matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == x,
    ensures
        !too_small(h, cfg, l, a, x),
{
    assert(carried_full(h, a, x));
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3
//# An endpoint only changes the address to which it sends packets in
//# response to the highest-numbered non-probing packet.
/// The breach: the path it was on cannot be used, and it goes neither there nor to the packet's address but to a third that cannot be used
/// either, where it then owes nothing.
pub proof fn lemma_flees_to_useless_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr)
    requires
        a.len() > 0 && a.last() is Opened,
        to != current_path(h, cfg, l, a.drop_last()),
        unusable(h, cfg, l, a, to),
    ensures
        !act_ok(h, cfg, l, a, Act::Path { to }),
{
    reveal(path_ok);
    lemma_path_must(h, cfg, l, a, to);
}

/// A connection goes to another path when a packet opened, and else only from an address that it reverted to and cannot use.
pub proof fn lemma_path_unasked_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr)
    requires
        a.len() > 0 && !(a.last() is Opened),
        !unusable(h, cfg, l, a, current_path(h, cfg, l, a)) || last_valid(h, cfg, l, a, a.len()) != Some(current_path(h, cfg, l, a)) || !reverted_to(
            h, cfg, l, a, current_path(h, cfg, l, a)),
    ensures
        !act_ok(h, cfg, l, a, Act::Path { to }),
{
    reveal(path_ok);
    lemma_path_must(h, cfg, l, a, to);
}

/// The breach: the path failed and the last validated address still has an ID and is not known to be too small; the connection goes past it.
pub proof fn lemma_reverts_past_an_id_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, c: Seq<u8>, to: Addr)
    requires
        a.len() > 0 && !(a.last() is Opened),
        cid_for(h, a, c, current_path(h, cfg, l, a)),
        counts_for(h, a, c, current_path(h, cfg, l, a)),
        forall|y: Addr| #[trigger] addrs(h, a).contains(y) && y != current_path(h, cfg, l, a) ==> !without_id(h, a, y),
        !too_small(h, cfg, l, a, current_path(h, cfg, l, a)),
    ensures
        !act_ok(h, cfg, l, a, Act::Path { to }),
{
    let x = current_path(h, cfg, l, a);
    assert(!no_id_for(h, a, x)) by {
        assert forall|m: Map<Seq<u8>, Addr>| !#[trigger] set_aside(h, a, x, m) by {
            if set_aside(h, a, x, m) {
                assert(cid_for(h, a, c, x));
                assert(addrs(h, a).contains(m[c]));
            }
        }
    }
    lemma_path_unasked_rejects(h, cfg, l, a, to);
}

/// The breach: it goes on to an address that was never validated.
pub proof fn lemma_reverts_to_unvalidated_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr)
    requires
        a.len() > 0 && !(a.last() is Opened),
        !validated(h, a, to),
    ensures
        !act_ok(h, cfg, l, a, Act::Path { to }),
{
    reveal(path_ok);
    lemma_path_must(h, cfg, l, a, to);
}

/// The breach: `y`, validated by act `m - 1`, has an ID, and the connection goes past it to `to`, which no act from there on was heard at or
/// validated.
pub proof fn lemma_reverts_to_older_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Addr, m: nat, to: Addr)
    requires
        a.len() > 0 && !(a.last() is Opened),
        0 < m <= a.len(),
        validated_by(h, a, m, y),
        revertible(h, cfg, l, a, y),
        forall|k: nat| m <= k <= a.len() ==> !#[trigger] heard_at(h, a, k, to) && !validated_by(h, a, k, to),
    ensures
        !act_ok(h, cfg, l, a, Act::Path { to }),
{
    lemma_homed_newest(h, cfg, l, a, y, m, to, a.len() as nat);
    reveal(path_ok);
    lemma_path_must(h, cfg, l, a, to);
}

/// The breach: it goes back to an address whose validation failed.
pub proof fn lemma_reverts_to_failed_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr)
    requires
        a.len() > 0 && !(a.last() is Opened),
        path_failed(h, cfg, l, a, to),
    ensures
        !act_ok(h, cfg, l, a, Act::Path { to }),
{
    lemma_homed_revertible(h, cfg, l, a, to, a.len() as nat);
    reveal(path_ok);
    lemma_path_must(h, cfg, l, a, to);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-14.2
//# If a QUIC endpoint determines that the PMTU between any pair of local
//# and remote IP addresses cannot support the smallest allowed maximum
//# datagram size of 1200 bytes, it MUST immediately cease sending QUIC
//# packets, except for those in PMTU probes or those containing
//# CONNECTION_CLOSE frames, on the affected path.
/// Lawful (row mm-revert-too-small): validating the path failed, and the last validated address, where the client is by the acts, was
/// found to carry no 1200 bytes. The connection goes on to the newest validated address that it can use.
pub proof fn lemma_reverts_past_a_small_path_allowed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr)
    requires
        a.len() > 1 && !(a.last() is Opened) && !(a.last() is Gone),
        current_path(h, cfg, l, a) != to,
        reverted_to(h, cfg, l, a, current_path(h, cfg, l, a)),
        last_valid(h, cfg, l, a, a.len()) == Some(current_path(h, cfg, l, a)),
        too_small(h, cfg, l, a, current_path(h, cfg, l, a)),
        validated(h, a, to),
        last_homed(h, cfg, l, a, a.len()) == Some(to),
    ensures
        act_ok(h, cfg, l, a, Act::Path { to }),
{
    reveal(path_ok);
    lemma_path_may(h, cfg, l, a, to);
}

/// The breach (RFC 9000 §14.2): it goes back to an address whose path carries no 1200 bytes.
pub proof fn lemma_reverts_to_small_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr)
    requires
        a.len() > 0 && !(a.last() is Opened),
        too_small(h, cfg, l, a, to),
    ensures
        !act_ok(h, cfg, l, a, Act::Path { to }),
{
    lemma_homed_revertible(h, cfg, l, a, to, a.len() as nat);
    reveal(path_ok);
    lemma_path_must(h, cfg, l, a, to);
}

/// The walk ends at no address that cannot be gone back to.
proof fn lemma_homed_revertible(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr, n: nat)
    requires
        !revertible(h, cfg, l, a, to),
    ensures
        last_homed(h, cfg, l, a, n) != Some(to),
    decreases n,
{
    if !(n == 0 || n > a.len()) {
        if !(exists|x: Addr| #[trigger] heard_at(h, a, n, x) && revertible(h, cfg, l, a, x)) && !(exists|x: Addr| #[trigger] validated_by(h, a, n, x)
            && revertible(h, cfg, l, a, x)) {
            lemma_homed_revertible(h, cfg, l, a, to, (n - 1) as nat);
        }
    }
}

/// The walk down from `n` stops at `m` or above, and not at `to`.
proof fn lemma_homed_newest(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Addr, m: nat, to: Addr, n: nat)
    requires
        0 < m <= n <= a.len(),
        validated_by(h, a, m, y),
        revertible(h, cfg, l, a, y),
        forall|k: nat| m <= k <= a.len() ==> !#[trigger] heard_at(h, a, k, to) && !validated_by(h, a, k, to),
    ensures
        last_homed(h, cfg, l, a, n) != Some(to),
    decreases n,
{
    assert(!heard_at(h, a, n, to) && !validated_by(h, a, n, to));
    if !(exists|x: Addr| #[trigger] heard_at(h, a, n, x) && revertible(h, cfg, l, a, x)) && !(exists|x: Addr| #[trigger] validated_by(h, a, n, x) && revertible(
        h, cfg, l, a, x)) {
        lemma_homed_newest(h, cfg, l, a, y, m, to, (n - 1) as nat);
    }
}

// =====================================================================================================================
// Errors of HTTP/3
// =====================================================================================================================

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1
//# When the server does
//# not need to receive the remainder of the request, it MAY abort
//# reading the request stream, send a complete response, and cleanly
//# close the sending part of the stream.
/// MM-145 (fixed), which was too strict: the server answered the request on stream `id`, and then came bytes that break a rule of HTTP/3, say a
/// SETTINGS frame. It need not look at them; it may, and close with their code.
pub proof fn lemma_junk_after_reply_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, n: nat, fin: bool, c: u64)
    requires
        a.len() > 0 && a.last() == (Act::Read { id, n, fin }),
        id % 4 == 0 && n > 0 && was_replied(a.drop_last(), id),
        rfc_h3_close(h3_seen(h, l, a), id, fin, c),
        !request_ends(h, l, a.drop_last(), id),
        forall|y: u64, d: u64| y != id ==> !#[trigger] rfc_h3_close(h3_seen(h, l, a), y, h3_read(a, y).1, d),
        !must_end(h, cfg, l, a) && forall|d: u64| !#[trigger] critical_closed(h, a, d),
    ensures
        !must_close(h, cfg, l, a),
        broken(h, cfg, l, a, true, c),
{
    lemma_heeded_after(h, l, a, id);
    lemma_one_in_error(h, cfg, l, a, id);
    lemma_may_name(h, cfg, l, a, id, c);
}

/// What came once the request was not needed changes nothing of it.
proof fn lemma_heeded_after(h: Seq<Ev>, l: Life, a: Seq<Act>, id: u64)
    requires
        a.len() > 0 && a.last() is Read && a.last()->Read_id == id,
        was_replied(a.drop_last(), id),
    ensures
        request_ends(h, l, a, id) == request_ends(h, l, a.drop_last(), id),
        h3_read(a, id) == (a.last()->Read_n, a.last()->Read_fin),
{
    assert(unneeded(h, l, a.drop_last(), id));
    assert(frames_in(h, a) =~= frames_in(h, a.drop_last()));
}

proof fn lemma_no_app_end(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64)
    requires
        id % 4 == 0 && !request_ends(h, l, a, id),
        forall|y: u64, d: u64| y != id ==> !#[trigger] rfc_h3_close(h3_seen(h, l, a), y, h3_read(a, y).1, d),
        !critical_ends(h, a),
    ensures
        forall|d: u64| !#[trigger] app_ends(h, cfg, l, a, d),
{
    hide(rfc_h3_close);
}

proof fn lemma_one_in_error(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64)
    requires
        id % 4 == 0 && !request_ends(h, l, a, id),
        forall|y: u64, d: u64| y != id ==> !#[trigger] rfc_h3_close(h3_seen(h, l, a), y, h3_read(a, y).1, d),
        !must_end(h, cfg, l, a) && forall|d: u64| !#[trigger] critical_closed(h, a, d),
    ensures
        !must_close(h, cfg, l, a),
{
    assert(!critical_ends(h, a)) by {
        assert(!critical_closed(h, a, h3::codes::H3_CLOSED_CRITICAL_STREAM));
        if critical_ends(h, a) {
            crate::critic::cut::lemma_ends_closed(h, a);
        }
    }
    lemma_no_app_end(h, cfg, l, a, id);
}

proof fn lemma_may_name(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, c: u64)
    requires
        h3_read(a, id).0 > 0 && rfc_h3_close(h3_seen(h, l, a), id, h3_read(a, id).1, c),
    ensures
        broken(h, cfg, l, a, true, c),
{
}

/// The breach: the bytes in error came while the server still needed the request. The connection ends, and with no other code later on.
pub proof fn lemma_junk_before_reply_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, n: nat, fin: bool, c: u64, d: u64)
    requires
        a.len() > 0 && a.last() == (Act::Read { id, n, fin }),
        id % 4 == 0 && n > 0 && !unneeded(h, l, a.drop_last(), id),
        rfc_request_stream(read_bytes(h, a, id), fin).1 == Some(ReqError::Connection(c)),
        no_internal(rfc_request_stream(read_bytes(h, a, id), fin).0),
        !closed_by_them(h, a) && !broken(h, cfg, l, a, true, d),
        // it is no error found first in the same datagram (`critic/timely.rs`)
        !closed_promptly(h, cfg, l, a) && closed_by_us(h, a) is None,
    ensures
        must_close(h, cfg, l, a),
        !reason_ok(h, cfg, l, a, true, d),
{
    lemma_junk_heeded(h, l, a, id, c);
    lemma_app_must(h, cfg, l, a, id, c);
    lemma_no_reason(h, cfg, l, a, d);
}

proof fn lemma_junk_heeded(h: Seq<Ev>, l: Life, a: Seq<Act>, id: u64, c: u64)
    requires
        a.len() > 0 && a.last() is Read && a.last()->Read_id == id && id % 4 == 0 && !unneeded(h, l, a.drop_last(), id),
        rfc_request_stream(read_bytes(h, a, id), a.last()->Read_fin).1 == Some(ReqError::Connection(c)),
        no_internal(rfc_request_stream(read_bytes(h, a, id), a.last()->Read_fin).0),
    ensures
        request_ends(h, l, a, id),
        h3_read(a, id) == (a.last()->Read_n, a.last()->Read_fin),
        rfc_h3_close(h3_seen(h, l, a), id, h3_read(a, id).1, c),
{
    assert(heeded(h, l, a, id) == h3_read(a, id));
    assert(read_ids(a).contains(id));
    assert(h3_seen(h, l, a).req[id] == read_bytes(h, a, id));
}

proof fn lemma_app_must(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, c: u64)
    requires
        request_ends(h, l, a, id) && h3_read(a, id).0 > 0 && rfc_h3_close(h3_seen(h, l, a), id, h3_read(a, id).1, c),
    ensures
        must_close(h, cfg, l, a),
{
    assert(app_ends(h, cfg, l, a, c));
}

proof fn lemma_no_reason(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: u64)
    requires
        must_close(h, cfg, l, a) && !closed_by_them(h, a) && !broken(h, cfg, l, a, true, d),
        !closed_promptly(h, cfg, l, a) && closed_by_us(h, a) is None,
    ensures
        !reason_ok(h, cfg, l, a, true, d),
{
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-5.2
//# The GOAWAY
//# frame contains an identifier that indicates to the receiver the range
//# of requests or pushes that were or might be processed in this
//# connection.
/// The breach: the operator asked the server to stop, but none of its GOAWAYs turns request `id` away. It is needed like any other.
pub proof fn lemma_stop_needs_none_rejects(h: Seq<Ev>, l: Life, a: Seq<Act>, id: u64)
    requires
        !kept_out_by(l, id) && !was_replied(a, id),
        !reset_by(frames_out(h, a), id) && !stopped_by(frames_out(h, a), id),
    ensures
        !unneeded(h, l, a, id),
{
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-6.2.1
//# If either control
//# stream is closed at any point, this MUST be treated as a connection
//# error of type H3_CLOSED_CRITICAL_STREAM.
/// MM-146 (fixed), which was too strict: the client's STOP_SENDING for our control stream came when SETTINGS was written there and nothing of it
/// was sent.
pub proof fn lemma_refused_unsent_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        stopped_by(frames_in(h, a), 3) && l.out.contains_key(3),
        closed_by_us(h, a) is None && !must_close(h, cfg, l, a),
    ensures
        reason_ok(h, cfg, l, a, true, h3::codes::H3_CLOSED_CRITICAL_STREAM),
{
    lemma_unsent_may(h, cfg, l, a);
}

proof fn lemma_unsent_may(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    ensures
        may_close(h, cfg, l, a, true, h3::codes::H3_CLOSED_CRITICAL_STREAM) == (stopped_by(frames_in(h, a), 3) && l.out.contains_key(3)),
{
    assert(app_may(h, cfg, l, a, h3::codes::H3_CLOSED_CRITICAL_STREAM) == (stopped_by(frames_in(h, a), 3) && l.out.contains_key(3)));
}

/// The breach: that code for a control stream that was never opened, which is not HTTP/3's error (RFC 9000 §19.5).
pub proof fn lemma_refused_unopened_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        !l.out.contains_key(3) && !broken(h, cfg, l, a, true, h3::codes::H3_CLOSED_CRITICAL_STREAM),
    ensures
        !reason_ok(h, cfg, l, a, true, h3::codes::H3_CLOSED_CRITICAL_STREAM),
{
    lemma_unsent_may(h, cfg, l, a);
}

} // verus!
