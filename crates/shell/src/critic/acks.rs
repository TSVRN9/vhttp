//! What the statement says of acknowledgments and of packets that elicit none (docs/areas, mastercheck): RFC 9000 §12.3,
//! §13.2 and RFC 9002 §7.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::ack_track::MAX_ACK_RANGES;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::rtt_base;
#[cfg(verus_keep_ghost)]
use quic::codes::*;
#[cfg(verus_keep_ghost)]
use quic::datagram::{SpecOutPacket, SpecPlain};
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;

verus! {

/// `sent_allowed` without its clause on the window.
pub open spec fn sent_but_window(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>) -> bool {
    &&& 0 <= at < h.len() && h[at] is Sent && ev_now(h[at]) == time_of(h, a)
    &&& ps.len() > 0 && gens.len() == ps.len()
    &&& ev_data(h[at]) == wire(h, cfg, l, a, ps, gens)
    &&& forall|i: int| 0 <= i < a.len() ==> before(#[trigger] a[i], at)
    &&& forall|j: int| 0 <= j < ps.len() ==> packet_allowed(h, cfg, l, a, ev_now(h[at]), ev_peer(h[at]), ps, #[trigger] gens_at(gens, j), j)
    &&& forall|j: int| 0 <= j < ps.len() ==> fresh_ok(h, l, at, #[trigger] ps[j])
    &&& ev_data(h[at]).len() <= quic::datagram::MAX_DATAGRAM && ev_data(h[at]).len() <= their_tp(tls(h, cfg, l, a).1).max_udp_payload_size
    &&& (exists|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).kind is Initial && eliciting(ps[i].frames)) ==> ev_data(h[at]).len()
        >= MIN_INITIAL_DATAGRAM
    &&& (exists|i: int, j: int| #![trigger ps[i].frames[j]]
        0 <= i < ps.len() && 0 <= j < ps[i].frames.len() && (ps[i].frames[j] is PathChallenge || ps[i].frames[j] is PathResponse))
        ==> ev_data(h[at]).len() >= MIN_INITIAL_DATAGRAM || !roomy(h, cfg, l, a, at as nat, ev_peer(h[at]))
    &&& exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at: b, .. } && ev_peer(h[b]) == ev_peer(h[at]) || a[i]
        is Refused && ev_peer(h[a[i]->Refused_at]) == ev_peer(h[at]))
    &&& ev_peer(h[at]) == current_path(h, cfg, l, a) || forall|i: int| 0 <= i < ps.len() ==> probing((#[trigger] ps[i]).frames)
    &&& !validated(h, a, ev_peer(h[at])) ==> bytes_to(h, a, ev_peer(h[at])) + ev_data(h[at]).len() <= 3 * bytes_from(h, cfg, l, at as nat, ev_peer(h[at]))
    &&& ending(h, cfg, l, a) ==> forall|i: int, j: int| #![trigger ps[i].frames[j]]
        0 <= i < ps.len() && 0 <= j < ps[i].frames.len() ==> ps[i].frames[j] is ConnectionClose
    &&& closed_by_them(h, a) ==> closed_by_us(h, a) is None
    &&& !was_reset(a) && !spent(h, cfg, l, a)
}

/// Nothing in `ps` elicits an acknowledgment.
pub open spec fn elicits_none(ps: Seq<SpecOutPacket>) -> bool {
    forall|i: int| 0 <= i < ps.len() ==> !eliciting((#[trigger] ps[i]).frames)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.2.1
//# Since packets containing only ACK frames are not congestion
//# controlled, an endpoint MUST NOT send more than one such packet in
//# response to receiving an ack-eliciting packet.
//= https://www.rfc-editor.org/rfc/rfc9000#section-13.2.1
//# An endpoint MUST NOT send a non-ack-eliciting packet in response to a
//# non-ack-eliciting packet, even if there are packet gaps that precede
//# the received packet.
/// MM-37: with every packet acknowledged already, a datagram that elicits nothing may go, whatever was received and however
/// many went before: no window holds it, and nothing else does.
pub proof fn lemma_ack_unasked(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        sent_but_window(h, cfg, l, a, at, ps, gens),
        elicits_none(ps),
        forall|i: int| 0 <= i < a.len() ==> !#[trigger] unacked(h, cfg, l, a, i),
    ensures
        sent_allowed(h, cfg, l, a, at, ps, gens),
{
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7
//# An endpoint MUST NOT send a packet if it would cause bytes_in_flight
//# (see Appendix B.2) to be larger than the congestion window, unless
//# the packet is sent on a PTO timer expiration (see Section 6.2) or
//# when entering recovery (see Section 7.3.2).
/// MM-38: a padded packet is in flight (`Pkt::counts`; RFC 9002 §2) though it elicits nothing, and goes past the window.
pub proof fn lemma_padding_past_window(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        sent_but_window(h, cfg, l, a, at, ps, gens),
        elicits_none(ps),
        ps[0].padding > 0,
        flight_bytes(h, cfg, l, a, ev_peer(h[at])) + ev_data(h[at]).len() > cc(h, a, ev_peer(h[at])).cwnd,
        probes(h, a) == 0,
    ensures
        sent_allowed(h, cfg, l, a, at, ps, gens),
        pkt_of(ev_now(h[at]), ev_peer(h[at]), ps[0]).counts,
{
}

/// `lows` begins more ranges of packet numbers opened than a server need remember, all above `p`'s number.
#[verifier::opaque]
pub open spec fn past_memory(a: Seq<Act>, p: SpecPlain, lows: Seq<u64>) -> bool {
    &&& lows.len() > MAX_ACK_RANGES
    &&& forall|i: int| 0 <= i < lows.len() ==> p.pn + 1 < #[trigger] lows[i] && was_opened(a, p.kind, lows[i]) && !was_opened(
        a,
        p.kind,
        (lows[i] - 1) as u64,
    )
    &&& forall|i: int, j: int| 0 <= i < j < lows.len() ==> lows[i] < lows[j]
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.2.3
//# A receiver MUST retain an ACK Range unless it can ensure that it will
//# not subsequently accept packets with numbers in that range.
//# Maintaining a minimum packet number that increases as ranges are
//# discarded is one way to achieve this with minimal state.
/// MM-39, too strict: with more ranges of packet numbers received than a server remembers, all above `p`'s, the server must
/// still know that `p` is new, and open it. Ours keeps `MAX_ACK_RANGES` and drops `p` (`is_duplicate_spec`); none can keep
/// them all in bounded memory (`mem_bounded`).
pub proof fn lemma_every_number_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, gen: nat, p: SpecPlain, lows: Seq<u64>)
    requires
        past_memory(a, p, lows),
        taken_ok(h, cfg, l, a, at, off, gen, a.len(), p),
        tries_gen(h, cfg, l, a, p.kind, gen),
        unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, gen, largest_opened(a, p.kind)) matches Ok((Some(q), _)) && q == p,
        !was_opened(b, p.kind, p.pn),
        !ending(h, cfg, l, b),
    ensures
        !all_opened(h, cfg, l, a, b, at),
{
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2
//# The closing and draining connection states exist to ensure that
//# connections close cleanly and that delayed or reordered packets are
//# properly discarded.  These states SHOULD persist for at least three
//# times the current PTO interval as defined in [QUIC-RECOVERY].
/// MM-40, too strict: "at least" is read as "exactly". The end of the closing period and the idle timeout are times the server
/// must be awake at, by the current path's PTO; ours waits by the longest over its paths (`pto_spec`), here `y`'s.
pub proof fn lemma_waits_at_least(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int, y: Addr)
    requires
        ending(h, cfg, l, a) && end_at(h, cfg, l, a) == Some(t) || !ending(h, cfg, l, a) && idle_at(h, cfg, l, a) == Some(t) && t == last_active(h, a)
            + three_ptos(h, cfg, l, a) && t < last_active(h, a) + 3 * rtt_base(
            rtt(h, cfg, l, a, y),
            their_mad(tls(h, cfg, l, a).1),
            PacketKind::OneRtt,
        ),
    ensures
        due_at(h, cfg, l, a, t),
{
}

/// The server may not sleep past a time that is due.
pub proof fn lemma_due_wakes(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int, u: u64)
    requires
        due_at(h, cfg, l, a, t),
        t < u,
    ensures
        !asleep_ok(h, cfg, l, a, Some(u)),
{
}

/// MM-37 and MM-38, called.
proof fn lemma_unasked_findings(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
{
    if sent_but_window(h, cfg, l, a, at, ps, gens) && elicits_none(ps) {
        if forall|i: int| 0 <= i < a.len() ==> !#[trigger] unacked(h, cfg, l, a, i) {
            lemma_ack_unasked(h, cfg, l, a, at, ps, gens);
        }
        if ps[0].padding > 0 && flight_bytes(h, cfg, l, a, ev_peer(h[at])) + ev_data(h[at]).len() > cc(h, a, ev_peer(h[at])).cwnd && probes(h, a)
            == 0 {
            lemma_padding_past_window(h, cfg, l, a, at, ps, gens);
        }
    }
}

/// MM-39, called.
proof fn lemma_number_finding(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, gen: nat, p: SpecPlain, lows: Seq<u64>)
{
    if past_memory(a, p, lows) && taken_ok(
        h,
        cfg,
        l,
        a,
        at,
        off,
        gen,
        a.len(),
        p,
    ) && tries_gen(h, cfg, l, a, p.kind, gen) && (unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, gen, largest_opened(a, p.kind)) matches Ok(
        (Some(q), _),
    ) && q == p) && !was_opened(b, p.kind, p.pn) && !ending(h, cfg, l, b) {
        lemma_every_number_kept(h, cfg, l, a, b, at, off, gen, p, lows);
    }
}

/// MM-40, called.
proof fn lemma_wait_finding(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Addr, u: u64)
{
    let c = end_at(h, cfg, l, a);
    let d = idle_at(h, cfg, l, a);
    if ending(h, cfg, l, a) && c is Some {
        lemma_waits_at_least(h, cfg, l, a, c->0, y);
        if c->0 < u {
            lemma_due_wakes(h, cfg, l, a, c->0, u);
        }
    }
    if !ending(h, cfg, l, a) && d is Some && d->0 == last_active(h, a) + three_ptos(h, cfg, l, a) && d->0 < last_active(h, a) + 3 * rtt_base(
        rtt(h, cfg, l, a, y),
        their_mad(tls(h, cfg, l, a).1),
        PacketKind::OneRtt,
    ) {
        lemma_waits_at_least(h, cfg, l, a, d->0, y);
    }
}

/// The findings of this file, for `account::lemma_account_findings`.
pub proof fn lemma_ack_findings(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, p: SpecPlain, lows: Seq<u64>, u: u64)
{
    lemma_unasked_findings(h, cfg, l, a, at, ps, gens);
    lemma_number_finding(h, cfg, l, a, l.acts, at, 0, 0, p, lows);
    lemma_wait_finding(h, cfg, l, a, ev_peer(h[at]), u);
}

} // verus!
