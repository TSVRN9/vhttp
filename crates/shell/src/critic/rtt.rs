//! What the statement says of the round-trip time and of persistent congestion (docs/areas, mastercheck): RFC 9002 §5 and
//! §7.6. In each, our server does something else that the RFC allows or asks for.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::ack::SpecAck;
#[cfg(verus_keep_ghost)]
use quic::datagram::MAX_DATAGRAM;
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;

verus! {

/// MM-41 (fixed), which was too strict: persistent congestion sets `min_rtt` to the newest sample (RFC 9002 §5.2).
pub proof fn lemma_min_rtt_stays_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr)
    ensures
        rtt(h, cfg, l, a.push(Act::Persist { to }), to).min == rtt(h, cfg, l, a, to).latest,
{
    assert(a.push(Act::Persist { to }).drop_last() =~= a);
}

/// MM-42 (fixed), which was too strict: losses judged before the packet `x` came are not judged again by its estimate.
pub proof fn lemma_old_losses_judged_again_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, to: Addr, i: int, j: int)
    requires
        x is Opened,
        0 <= i < pkts(h, a.push(x)).len(),
        is_lost(a, pkts(h, a.push(x))[i].k, pkts(h, a.push(x))[i].pn),
    ensures
        !persistent_seen(h, cfg, l, a.push(x), to, i, j),
{
    let b = a.push(x);
    let y = pkts(h, b)[i];
    let m = choose|m: int| 0 <= m < a.len() && ((#[trigger] a[m]) matches Act::Lost { k: k2, pn: n } && k2 == y.k && n == y.pn);
    assert(b[a.len() as int] is Opened);
    assert forall|n: int| 0 <= n <= b.len() && (forall|q: int| n <= q < b.len() ==> !((#[trigger] b[q]) is Opened)) implies is_lost(
        #[trigger] b.take(n),
        y.k,
        y.pn,
    ) by {
        assert(n > a.len());
        assert(b.take(n)[m] == a[m]);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-5.1
//# To avoid generating multiple RTT samples for a single packet, an ACK
//# frame SHOULD NOT be used to update RTT estimates if it does not newly
//# acknowledge the largest acknowledged packet.
/// MM-43, too strict: the late acknowledgment of a packet already declared lost must be sampled. RFC 9002 A.7 has no record of
/// it left, and ours none either (`rs_on_ack`'s sample is of a record held), so neither samples it.
pub proof fn lemma_lost_packet_sampled(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, y: Pkt, to: Addr)
    requires
        x matches Act::Opened { p, .. } && first_ack(p.frames) matches Some(k) && find_pkt(pkts(h, a), p.kind, k.largest) == Some(y) && is_lost(
            a,
            p.kind,
            k.largest,
        ) && !is_acked(a, p.kind, k.largest) && newly_eliciting(h, a, p.kind, k),
        y.to == to,
        !too_old(h, a.push(x), y),
    ensures
        rtt(h, cfg, l, a.push(x), to).latest == (time_of(h, a.push(x)) - y.time) as u64,
{
    assert(a.push(x).drop_last() =~= a);
}

/// MM-44, too strict: a packet's second ACK frame gives no sample, whatever it newly acknowledges. RFC 9002 §5.1 has a sample
/// for an ACK frame, and ours takes each in turn.
pub proof fn lemma_second_ack_unsampled(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, k: SpecAck, y: SpecAck, to: Addr)
    requires
        x matches Act::Opened { p, .. } && p.frames.len() >= 2 && p.frames[0] == SpecFrame::Ack(k) && p.frames[1] == SpecFrame::Ack(y) && is_acked(
            a,
            p.kind,
            k.largest,
        ),
        !confirms(h, a.push(x), to),
    ensures
        rtt(h, cfg, l, a.push(x), to) == rtt(h, cfg, l, a, to),
{
    assert(a.push(x).drop_last() =~= a);
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.8
//# A sender SHOULD NOT consider itself application limited if it
//# would have fully utilized the congestion window without pacing delay.
/// MM-46, too strict: the window may not grow for a packet unless the window itself was full, whatever held the server back: a
/// burst already at its limit (RFC 9002 §7.7) does not count. On phase-cl-stage ours grows it then (`under_used`).
pub proof fn lemma_paced_window_stays(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64, y: Pkt)
    requires
        a.len() > 0,
        find_pkt(pkts(h, a), k, pn) == Some(y),
        burst(h, a) + MAX_DATAGRAM > quic::api::recovery::BURST,
        forall|n: int| 0 <= n <= a.len() ==> #[trigger] flight_bytes(h, cfg, l, a.take(n), y.to) + MAX_DATAGRAM <= cc(h, a.take(n), y.to).cwnd,
    ensures
        !act_ok(h, cfg, l, a, Act::Acked { k, pn, grow: true }),
{
}

/// MM-43 and MM-44, called.
proof fn lemma_sample_findings(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, y: Pkt, to: Addr)
{
    if let Act::Opened { p, .. } = x {
        if let Some(k) = first_ack(p.frames) {
            if find_pkt(pkts(h, a), p.kind, k.largest) == Some(y) && is_lost(a, p.kind, k.largest) && !is_acked(a, p.kind, k.largest)
                && newly_eliciting(h, a, p.kind, k) && y.to == to && !too_old(h, a.push(x), y) {
                lemma_lost_packet_sampled(h, cfg, l, a, x, y, to);
            }
        }
        if p.frames.len() >= 2 && p.frames[0] is Ack && p.frames[1] is Ack && is_acked(a, p.kind, p.frames[0]->Ack_0.largest) && !confirms(
            h,
            a.push(x),
            to,
        ) {
            lemma_second_ack_unsampled(h, cfg, l, a, x, p.frames[0]->Ack_0, p.frames[1]->Ack_0, to);
        }
    }
}

/// The findings of this file, for `account::lemma_account_findings`.
pub proof fn lemma_rtt_findings(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, y: Pkt)
{
    lemma_sample_findings(h, cfg, l, a, x, y, y.to);
    if a.len() > 0 && find_pkt(pkts(h, a), y.k, y.pn) == Some(y) && burst(h, a) + MAX_DATAGRAM > quic::api::recovery::BURST && (forall|n: int|
        0 <= n <= a.len() ==> #[trigger] flight_bytes(h, cfg, l, a.take(n), y.to) + MAX_DATAGRAM <= cc(h, a.take(n), y.to).cwnd) {
        lemma_paced_window_stays(h, cfg, l, a, y.k, y.pn, y);
    }
}

} // verus!
