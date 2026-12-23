//! What the statement says of acknowledgments and of packets that elicit none (docs/areas, mastercheck): RFC 9000 §12.3,
//! §13.2 and RFC 9002 §7.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::ack::ack_contains;
#[cfg(verus_keep_ghost)]
use quic::ack_track::MAX_ACK_RANGES;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::rtt_base;
#[cfg(verus_keep_ghost)]
use quic::datagram::SpecOutPacket;
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;

verus! {

/// Nothing in `ps` elicits an acknowledgment.
pub open spec fn elicits_none(ps: Seq<SpecOutPacket>) -> bool {
    forall|i: int| 0 <= i < ps.len() ==> !eliciting((#[trigger] ps[i]).frames)
}

/// MM-37 (fixed): with every packet acknowledged, a datagram that elicits nothing goes out (RFC 9000 §13.2.1).
pub proof fn lemma_ack_unasked_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        elicits_none(ps),
        !ending(h, cfg, l, a),
        forall|i: int| 0 <= i < a.len() ==> !#[trigger] unacked(h, cfg, l, a, i),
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

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.2.1
//# Since packets containing only ACK frames are not congestion
//# controlled, an endpoint MUST NOT send more than one such packet in
//# response to receiving an ack-eliciting packet.
/// MM-78: what lets a packet go that holds nothing but ACKs is that some ack-eliciting packet, act `i`'s, is unacknowledged, whether or
/// not this ACK names it. If it does not, the same packet lets the next one go, and the next: none counts for the window or the
/// burst limit.
pub proof fn lemma_acks_without_end(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        0 <= i < a.len() && unacked(h, cfg, l, a, i),
        forall|j: int|
            0 <= j < frames_of(ev_now(h[at]), ev_peer(h[at]), ps).len() ==> !((#[trigger] frames_of(ev_now(h[at]), ev_peer(h[at]), ps)[j]).f matches SpecFrame::Ack(
                x,
            ) && ack_contains(x, a[i]->Opened_p.pn)),
    ensures
        unacked(h, cfg, l, a.push(Act::Sent { at, ps, gens }), i),
{
    let b = a.push(Act::Sent { at, ps, gens });
    let k = a[i]->Opened_p.kind;
    assert(b.drop_last() =~= a);
    assert(tls(h, cfg, l, b) == tls(h, cfg, l, a));
    if discarded(h, cfg, l, b, k) {
        if k is Initial {
            let n = choose|n: int| 0 <= n < b.len() && ((#[trigger] b[n]) matches Act::Opened { p, .. } && p.kind is Handshake);
            assert(a[n] is Opened);
        }
        assert(discarded(h, cfg, l, a, k));
    }
    let fs = frames_of(ev_now(h[at]), ev_peer(h[at]), ps);
    let s = frames_out(h, a);
    assert(frames_out(h, b) == s + fs);
    assert forall|j: int| 0 <= j < frames_out(h, b).len() implies !((#[trigger] frames_out(h, b)[j]).k == k && (frames_out(h, b)[j].f matches SpecFrame::Ack(x)
        && ack_contains(x, a[i]->Opened_p.pn))) by {
        if j >= s.len() {
            assert(frames_out(h, b)[j] == fs[j - s.len()]);
        } else {
            assert(frames_out(h, b)[j] == s[j]);
        }
    }
}

} // verus!
