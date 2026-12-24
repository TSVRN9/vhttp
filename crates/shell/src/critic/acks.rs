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
use quic::datagram::{SpecOutPacket, SpecPlain};
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;

verus! {

/// Nothing in `ps` elicits an acknowledgment.
pub open spec fn elicits_none(ps: Seq<SpecOutPacket>) -> bool {
    forall|i: int| 0 <= i < ps.len() ==> !eliciting((#[trigger] ps[i]).frames)
}

/// MM-37 (fixed): with nothing opened that elicits an acknowledgment, a datagram that elicits nothing goes out (RFC 9000 §13.2.1).
pub proof fn lemma_ack_unasked_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        elicits_none(ps),
        !ending(h, cfg, l, a),
        forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Opened { p, .. } ==> !eliciting(p.frames)),
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
}

/// MM-38 (fixed): a padded packet, in flight though it elicits nothing (RFC 9002 §2), goes past the window (§7).
pub proof fn lemma_padding_past_window_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        ps.len() > 0 && ps[0].padding > 0,
        flight_bytes(h, cfg, l, a, ev_peer(h[at])) + ps_flight(ps) > cc(h, a, ev_peer(h[at])).cwnd,
        probes(h, a) == 0,
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
    assert(pkt_of(ev_now(h[at]), ev_peer(h[at]), ps[0]).counts);
}

/// MM-39 (fixed), which was too strict: a packet number below `MAX_ACK_RANGES` runs of opened ones need not be known (§13.2.3).
pub proof fn lemma_every_number_kept_rejects(a: Seq<Act>, k: PacketKind, pn: u64, lows: Seq<u64>)
    requires
        lows.len() == MAX_ACK_RANGES,
        forall|i: int, j: int| 0 <= i < j < lows.len() ==> #[trigger] lows[i] < #[trigger] lows[j],
        forall|i: int| 0 <= i < lows.len() ==> pn < #[trigger] lows[i] && was_opened(a, k, lows[i]) && !was_opened(a, k, (lows[i] - 1) as u64),
    ensures
        forgotten(a, k, pn),
{
}

/// A full record whose lowest run is acknowledged is no reason to drop: a packet passed over with every ack-eliciting one opened
/// before it acknowledged, and its number not below what is kept, is owed.
pub proof fn lemma_acked_record_drops_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, gen: nat, p: SpecPlain)
    requires
        tries_gen(h, cfg, l, a, p.kind, gen),
        taken_ok(h, cfg, l, a, at, off, gen, a.len(), p),
        unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, gen, largest_opened(a, p.kind)) matches Ok((Some(q), _)) && q == p,
        !was_opened(b, p.kind, p.pn),
        !forgotten(a, p.kind, p.pn),
        !ending(h, cfg, l, b),
        p.kind is OneRtt || ev_peer(h[at]) == current_path(h, cfg, l, a),
        p.frames.filter(|f: SpecFrame| f is PathChallenge).len() == 0,
        forall|n: int| a.len() <= n <= b.len() ==> #[trigger] echoes_due(h, b.take(n), ev_peer(h[at])) <= quic::path::MAX_RESPONSES,
        forall|n: int| #![trigger b.take(n)] a.len() <= n <= b.len() ==> !forgotten(b.take(n), p.kind, p.pn) && all_acked(h, b.take(n), p.kind),
    ensures
        !all_opened(h, cfg, l, a, b, at),
{
    assert forall|n: int| a.len() <= n <= b.len() implies !#[trigger] full_record(h, b.take(n), p.kind, p.pn) by {
        lemma_none_awaited(h, b.take(n), p.kind);
    }
    assert(!passed_over(h, cfg, l, a, b, at, off, p));
}

/// Nor is a record that only packets behind this one in the datagram filled: before them it was not full, so this one is owed.
pub proof fn lemma_filled_behind_drops_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, gen: nat, p: SpecPlain, m: int)
    requires
        tries_gen(h, cfg, l, a, p.kind, gen),
        taken_ok(h, cfg, l, a, at, off, gen, a.len(), p),
        unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, gen, largest_opened(a, p.kind)) matches Ok((Some(q), _)) && q == p,
        !was_opened(b, p.kind, p.pn),
        !forgotten(a, p.kind, p.pn),
        !ending(h, cfg, l, b),
        p.kind is OneRtt || ev_peer(h[at]) == current_path(h, cfg, l, a),
        p.frames.filter(|f: SpecFrame| f is PathChallenge).len() == 0,
        forall|n: int| a.len() <= n <= b.len() ==> #[trigger] echoes_due(h, b.take(n), ev_peer(h[at])) <= quic::path::MAX_RESPONSES,
        // act `m` opened a packet behind it, and the record had room until then
        a.len() <= m < b.len() && (b[m] matches Act::Opened { at: i, off: o, .. } && i == at && off < o),
        forall|n: int| a.len() <= n <= m ==> !#[trigger] full_record(h, b.take(n), p.kind, p.pn),
    ensures
        !all_opened(h, cfg, l, a, b, at),
{
    lemma_not_filled(h, cfg, l, a, b, at, off, p, m);
    crate::critic::drops::lemma_owed_open(h, cfg, l, a, b, at, off, gen, p);
}

proof fn lemma_not_filled(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, p: SpecPlain, m: int)
    requires
        p.kind is OneRtt || ev_peer(h[at]) == current_path(h, cfg, l, a),
        p.frames.filter(|f: SpecFrame| f is PathChallenge).len() == 0,
        forall|n: int| a.len() <= n <= b.len() ==> #[trigger] echoes_due(h, b.take(n), ev_peer(h[at])) <= quic::path::MAX_RESPONSES,
        a.len() <= m < b.len() && (b[m] matches Act::Opened { at: i, off: o, .. } && i == at && off < o),
        forall|n: int| a.len() <= n <= m ==> !#[trigger] full_record(h, b.take(n), p.kind, p.pn),
    ensures
        !passed_over(h, cfg, l, a, b, at, off, p),
{
    assert forall|n: int| m < n <= b.len() implies !opened_before(#[trigger] b.take(n), at, off) by {
        assert(b.take(n)[m] == b[m]);
    }
}

/// Every ack-eliciting packet of `k` opened is in an ACK frame sent.
pub open spec fn all_acked(h: Seq<Ev>, a: Seq<Act>, k: PacketKind) -> bool {
    forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Opened { p, .. } ==> p.kind == k && eliciting(
        p.frames,
    ) ==> acked_out(h, a, k, p.pn))
}

proof fn lemma_none_awaited(h: Seq<Ev>, a: Seq<Act>, k: PacketKind)
    requires
        all_acked(h, a, k),
    ensures
        forall|s: Seq<u64>, i: int| !#[trigger] ack_awaited(h, a, k, s, i),
{
}

/// Fewer than `MAX_ACK_RANGES` runs hold nothing up: with number `m` the only one opened of `k`, no fresh number may be dropped so.
pub proof fn lemma_short_record_drops_rejects(h: Seq<Ev>, a: Seq<Act>, k: PacketKind, pn: u64, m: u64)
    requires
        forall|q: u64| #[trigger] was_opened(a, k, q) ==> q == m,
    ensures
        !full_record(h, a, k, pn),
{
    assert forall|s: Seq<u64>, i: int| !#[trigger] ack_awaited(h, a, k, s, i) by {
        if ack_awaited(h, a, k, s, i) {
            assert(s[0] < s[1]);
            assert(was_opened(a, k, s[0]) && was_opened(a, k, s[1]));
        }
    }
    if forgotten(a, k, pn) {
        let s = choose|s: Seq<u64>| #[trigger] s.len() == MAX_ACK_RANGES && (forall|i: int, j: int|
            0 <= i < j < s.len() ==> #[trigger] s[i] < #[trigger] s[j]) && forall|i: int|
            0 <= i < s.len() ==> pn < #[trigger] s[i] && was_opened(a, k, s[i]) && !was_opened(a, k, (s[i] - 1) as u64);
        assert(s[0] < s[1]);
        assert(was_opened(a, k, s[0]) && was_opened(a, k, s[1]));
    }
}

/// MM-40 (fixed), which was too strict: the server may wait by the longest PTO of the addresses it opened packets from (§10.2).
pub proof fn lemma_waits_at_least_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, n: nat)
    requires
        0 <= i < n <= a.len(),
        a[i] is Opened,
    ensures
        longest_ptos(h, cfg, l, a, n) >= 3 * rtt_base(rtt(h, cfg, l, a, ev_peer(h[a[i]->Opened_at])), their_mad(tls(h, cfg, l, a).1), PacketKind::OneRtt),
    decreases n,
{
    if i < n - 1 {
        lemma_waits_at_least_rejects(h, cfg, l, a, i, (n - 1) as nat);
    }
}

/// An ACK frame with news after act `n`, which sent one for the same space, acknowledges a packet opened later.
proof fn lemma_news_after(a: Seq<Act>, ps: Seq<SpecOutPacket>, n: int, m: int)
    requires
        ps.len() == 1 && acks_news(a, ps),
        0 <= n < a.len() && a[n] is Sent && 0 <= m < a[n]->Sent_ps.len(),
        a[n]->Sent_ps[m].kind == ps[0].kind && holds_ack(a[n]->Sent_ps[m]),
    ensures
        exists|i: int| n < i < a.len() && ((#[trigger] a[i]) matches Act::Opened { p, .. } && eliciting(p.frames)),
{
    let (i, j) = choose|i: int, j: int| #[trigger] news_at(a, ps, i, j);
    assert(holds_ack(a[n]->Sent_ps[m]));
    assert(!(i < n));
}

/// What a datagram that elicits nothing, of a connection not ending, needs to be sent.
proof fn lemma_only_news(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        elicits_none(ps),
        sent_allowed(h, cfg, l, a, at, ps, gens),
    ensures
        ending(h, cfg, l, a) || acks_news(a, ps),
{
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.2.1
//# Since packets containing only ACK frames are not congestion
//# controlled, an endpoint MUST NOT send more than one such packet in
//# response to receiving an ack-eliciting packet.
/// MM-78 (fixed): since act `n` sent an ACK frame for its space nothing came that elicits one, and yet a datagram goes out that elicits
/// nothing and closes nothing.
pub proof fn lemma_acks_without_end_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>,
    n: int, m: int)
    requires
        ps.len() == 1 && elicits_none(ps),
        !ending(h, cfg, l, a),
        0 <= n < a.len() && a[n] is Sent && 0 <= m < a[n]->Sent_ps.len(),
        a[n]->Sent_ps[m].kind == ps[0].kind && holds_ack(a[n]->Sent_ps[m]),
        forall|i: int| n < i < a.len() ==> ((#[trigger] a[i]) matches Act::Opened { p, .. } ==> !eliciting(p.frames)),
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
    if sent_allowed(h, cfg, l, a, at, ps, gens) {
        lemma_only_news(h, cfg, l, a, at, ps, gens);
        lemma_news_after(a, ps, n, m);
    }
}

} // verus!
