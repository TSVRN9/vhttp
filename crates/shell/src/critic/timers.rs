//! What the statement says of the probe timeout and of bursts (docs/areas, mastercheck): RFC 9002 §6.2 and §7.7.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{loss_delay_spec, rtt_base, BURST};
#[cfg(verus_keep_ghost)]
use quic::codes::*;
#[cfg(verus_keep_ghost)]
use quic::datagram::SpecOutPacket;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.1
//# An endpoint MUST NOT set its PTO timer for the Application Data
//# packet number space until the handshake is confirmed.
/// MM-24: the 1-RTT probe timeout may expire before the handshake is confirmed; the two probes it gives pass the window.
pub proof fn lemma_pto_unconfirmed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int)
    requires
        a.len() > 0 && !(a.last() is Gone),
        !hs_complete(h, cfg, l, a),
        pto_at(h, cfg, l, a, PacketKind::OneRtt) == Some(t),
        t <= time_of(h, a),
    ensures
        act_ok(h, cfg, l, a, Act::Pto { k: PacketKind::OneRtt }),
        probes(h, a.push(Act::Pto { k: PacketKind::OneRtt })) == 2,
{
    assert(a.push(Act::Pto { k: PacketKind::OneRtt }).drop_last() =~= a);
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.1
//# The PTO timer MUST NOT be set if a timer is set for time threshold
//# loss detection; see Section 6.1.2.
/// MM-25: packet `i` waits for its loss time, so no PTO timer may be set, in any space; the statement has the server awake
/// at the PTO all the same, and lets it probe.
pub proof fn lemma_pto_beside_loss(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, k: PacketKind, t: int)
    requires
        a.len() > 0 && !(a.last() is Gone),
        !ending(h, cfg, l, a),
        0 <= i < pkts(h, a).len() && passed_by(a, pkts(h, a)[i], 1) && outstanding(h, cfg, l, a, pkts(h, a)[i]),
        t < pkts(h, a)[i].time + loss_delay_spec(rtt(h, cfg, l, a, pkts(h, a)[i].to)),
        pto_at(h, cfg, l, a, k) == Some(t),
        k is OneRtt ==> hs_complete(h, cfg, l, a),
        validated(h, a, current_path(h, cfg, l, a)),
    ensures
        due_at(h, cfg, l, a, t),
        t <= time_of(h, a) ==> act_ok(h, cfg, l, a, Act::Pto { k }),
{
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.2
//# When
//# Initial or Handshake keys are discarded, the PTO and loss detection
//# timers MUST be reset, because discarding keys indicates forward
//# progress and the loss detection timer might have been set for a now-
//# discarded packet number space.
/// MM-26, too strict: the packet `x` has the Initial keys discarded, and the backoff of the Initial packets' timeouts stays.
/// A server that resets it (A.11's `pto_count = 0`; ours does, `rec_step_discard`) probes too early for the statement.
pub proof fn lemma_backoff_outlives_keys(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, k: PacketKind, y: Pkt)
    requires
        x is Opened,
        !discarded(h, cfg, l, a, PacketKind::Initial),
        discarded(h, cfg, l, a.push(x), PacketKind::Initial),
        last_eliciting(h, cfg, l, a.push(x), pkts(h, a.push(x)), k) == Some(y),
        time_of(h, a.push(x)) < y.time + rtt_base(rtt(h, cfg, l, a.push(x), y.to), their_mad(tls(h, cfg, l, a.push(x)).1), k) * pow2(
            pto_count(a),
        ),
    ensures
        !act_ok(h, cfg, l, a.push(x), Act::Pto { k }),
{
    assert(a.push(x).drop_last() =~= a);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.4
//# On confirming a peer's ownership of its new address, an endpoint MUST
//# immediately reset the congestion controller and round-trip time
//# estimator for the new path to initial values (see Appendices A.3 and
//# B.3 of [QUIC-RECOVERY]) unless the only change in the peer's address
//# is its port number.
/// MM-27, too strict: the client moved, and the last ack-eliciting packet `y` went to its old address. The statement has the
/// server awake after the old path's PTO; RFC 9002 A.8 has one timer, which ours sets by the active path's estimate
/// (`LdEnv::active`), longer while the new path has no sample.
pub proof fn lemma_pto_of_old_path(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Pkt)
    requires
        !ending(h, cfg, l, a),
        hs_complete(h, cfg, l, a),
        validated(h, a, current_path(h, cfg, l, a)),
        last_eliciting(h, cfg, l, a, pkts(h, a), PacketKind::OneRtt) == Some(y),
        y.to != current_path(h, cfg, l, a),
    ensures
        due_at(
            h,
            cfg,
            l,
            a,
            y.time + rtt_base(rtt(h, cfg, l, a, y.to), their_mad(tls(h, cfg, l, a).1), PacketKind::OneRtt) * pow2(pto_count(a)),
        ),
{
    let t = y.time + rtt_base(rtt(h, cfg, l, a, y.to), their_mad(tls(h, cfg, l, a).1), PacketKind::OneRtt) * pow2(pto_count(a));
    assert(pto_at(h, cfg, l, a, PacketKind::OneRtt) == Some(t));
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.7
//# Senders MUST either use pacing or limit such bursts.
/// MM-28: a burst has no limit but the window's: past `BURST` bytes since the client was last heard, the next datagram may
/// go at the same moment. The premises but the last are `sent_allowed`'s own.
pub proof fn lemma_burst_unlimited(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        0 <= at < h.len() && h[at] is Sent && ev_now(h[at]) == time_of(h, a),
        ps.len() > 0 && gens.len() == ps.len(),
        ev_data(h[at]) == wire(h, cfg, l, a, ps, gens),
        forall|i: int| 0 <= i < a.len() ==> before(#[trigger] a[i], at),
        forall|j: int| 0 <= j < ps.len() ==> packet_allowed(h, cfg, l, a, ev_now(h[at]), ev_peer(h[at]), ps, #[trigger] gens_at(gens, j), j),
        forall|j: int| 0 <= j < ps.len() ==> fresh_ok(h, l, at, #[trigger] ps[j]),
        ev_data(h[at]).len() <= quic::datagram::MAX_DATAGRAM && ev_data(h[at]).len() <= their_tp(tls(h, cfg, l, a).1).max_udp_payload_size,
        (exists|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).kind is Initial && eliciting(ps[i].frames)) ==> ev_data(h[at]).len()
        >= MIN_INITIAL_DATAGRAM,
        (exists|i: int, j: int| #![trigger ps[i].frames[j]]
        0 <= i < ps.len() && 0 <= j < ps[i].frames.len() && (ps[i].frames[j] is PathChallenge || ps[i].frames[j] is PathResponse))
        ==> ev_data(h[at]).len() >= MIN_INITIAL_DATAGRAM || !roomy(h, cfg, l, a, at as nat, ev_peer(h[at])),
        exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at: b, .. } && ev_peer(h[b]) == ev_peer(h[at]) || a[i]
        is Refused && ev_peer(h[a[i]->Refused_at]) == ev_peer(h[at])),
        ev_peer(h[at]) == current_path(h, cfg, l, a) || forall|i: int| 0 <= i < ps.len() ==> probing((#[trigger] ps[i]).frames),
        !validated(h, a, ev_peer(h[at])) ==> bytes_to(h, a, ev_peer(h[at])) + ev_data(h[at]).len() <= 3 * bytes_from(h, cfg, l, at as nat, ev_peer(h[at])),
        (exists|i: int| 0 <= i < ps.len() && eliciting((#[trigger] ps[i]).frames)) ==> flight_bytes(h, cfg, l, a, ev_peer(h[at])) + ev_data(h[at]).len() <= cc(h, a, ev_peer(h[at])).cwnd || probes(h, a) > 0,
        ending(h, cfg, l, a) ==> forall|i: int, j: int| #![trigger ps[i].frames[j]]
        0 <= i < ps.len() && 0 <= j < ps[i].frames.len() ==> ps[i].frames[j] is ConnectionClose,
        closed_by_them(h, a) ==> closed_by_us(h, a) is None,
        !was_reset(a) && !spent(h, cfg, l, a),
        burst(a) + ps_len(ps) > BURST,
    ensures
        sent_allowed(h, cfg, l, a, at, ps, gens),
{
}

/// MM-24 and MM-25, called.
proof fn lemma_pto_findings(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, k: PacketKind, t: int)
    requires
        a.len() > 0 && !(a.last() is Gone),
        pto_at(h, cfg, l, a, k) == Some(t),
{
    if k is OneRtt && !hs_complete(h, cfg, l, a) {
        if t <= time_of(h, a) {
            lemma_pto_unconfirmed(h, cfg, l, a, t);
        }
    } else if !ending(h, cfg, l, a) && validated(h, a, current_path(h, cfg, l, a)) && 0 <= i < pkts(h, a).len() && passed_by(
        a,
        pkts(h, a)[i],
        1,
    ) && outstanding(h, cfg, l, a, pkts(h, a)[i]) && t < pkts(h, a)[i].time + loss_delay_spec(rtt(h, cfg, l, a, pkts(h, a)[i].to)) {
        lemma_pto_beside_loss(h, cfg, l, a, i, k, t);
    }
}

/// MM-26, called.
proof fn lemma_backoff_finding(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, k: PacketKind, y: Pkt)
{
    let b = a.push(x);
    if x is Opened && !discarded(h, cfg, l, a, PacketKind::Initial) && discarded(h, cfg, l, b, PacketKind::Initial) && last_eliciting(
        h,
        cfg,
        l,
        b,
        pkts(h, b),
        k,
    ) == Some(y) && time_of(h, b) < y.time + rtt_base(rtt(h, cfg, l, b, y.to), their_mad(tls(h, cfg, l, b).1), k) * pow2(pto_count(a)) {
        lemma_backoff_outlives_keys(h, cfg, l, a, x, k, y);
    }
}

/// MM-27, called.
proof fn lemma_old_path_finding(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Pkt)
{
    if !ending(h, cfg, l, a) && hs_complete(h, cfg, l, a) && validated(h, a, current_path(h, cfg, l, a)) && y.to != current_path(h, cfg, l, a)
        && last_eliciting(h, cfg, l, a, pkts(h, a), PacketKind::OneRtt) == Some(y) {
        lemma_pto_of_old_path(h, cfg, l, a, y);
    }
}

/// MM-28, called.
proof fn lemma_burst_finding(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
{
    if sent_allowed(h, cfg, l, a, at, ps, gens) && burst(a) + ps_len(ps) > BURST {
        lemma_burst_unlimited(h, cfg, l, a, at, ps, gens);
    }
}

/// The findings of this file, for `account::lemma_account_findings`.
pub proof fn lemma_timer_findings(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, x: Act, k: PacketKind, y: Pkt, ps: Seq<
    SpecOutPacket>, gens: Seq<nat>)
{
    if a.len() > 0 && !(a.last() is Gone) && pto_at(h, cfg, l, a, k) is Some {
        lemma_pto_findings(h, cfg, l, a, i, k, pto_at(h, cfg, l, a, k)->0);
    }
    lemma_backoff_finding(h, cfg, l, a, x, k, y);
    lemma_old_path_finding(h, cfg, l, a, y);
    lemma_burst_finding(h, cfg, l, a, i, ps, gens);
}

} // verus!
