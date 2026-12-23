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
use quic::datagram::SpecOutPacket;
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
        flight_bytes(h, cfg, l, a, ev_peer(h[at])) + ev_data(h[at]).len() > cc(h, a, ev_peer(h[at])).cwnd,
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
    let (i, j) = choose|i: int, j: int| #![trigger a[i], ps[j]]
        0 <= i < a.len() && 0 <= j < ps.len() && holds_ack(ps[j]) && (a[i] matches Act::Opened { p, .. } && p.kind == ps[j].kind && eliciting(
            p.frames,
        )) && forall|n: int, m: int| #![trigger a[n]->Sent_ps[m]]
            i < n < a.len() && a[n] is Sent && 0 <= m < a[n]->Sent_ps.len() && a[n]->Sent_ps[m].kind == ps[j].kind ==> !holds_ack(
                a[n]->Sent_ps[m],
            );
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
