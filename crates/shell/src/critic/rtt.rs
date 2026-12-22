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
use quic::api::recovery::pc_duration;
#[cfg(verus_keep_ghost)]
use quic::datagram::MAX_DATAGRAM;
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9002#section-5.2
//# Endpoints SHOULD set the min_rtt to the newest RTT sample after
//# persistent congestion is established.
/// MM-41, too strict: persistent congestion leaves the statement's estimate as it was, `min` with it, so a server that sets
/// `min_rtt` to the newest sample (ours: `pc_apply`) has other timers from the next sample on.
pub proof fn lemma_min_rtt_stays(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr)
    ensures
        rtt(h, cfg, l, a.push(Act::Persist { to }), to) == rtt(h, cfg, l, a, to),
{
    assert(a.push(Act::Persist { to }).drop_last() =~= a);
}

/// Losing packets `i` to `j` is no persistent congestion by the estimate of `a`: they lie too close together.
pub open spec fn close_losses(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr, i: int, j: int) -> bool {
    let xs = pkts(h, a);
    &&& 0 <= i < j < xs.len()
    &&& xs[i].to == to && xs[j].to == to && xs[i].eliciting && xs[j].eliciting
    &&& forall|m: int| i <= m <= j ==> is_lost(a, (#[trigger] xs[m]).k, xs[m].pn)
    &&& xs[j].time - xs[i].time <= pc_duration(rtt(h, cfg, l, a, to), their_mad(tls(h, cfg, l, a).1))
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.6.2
//# A sender establishes persistent congestion after the receipt of an
//# acknowledgment if two packets that are ack-eliciting are declared
//# lost, and:
/// MM-42, too strict: losses judged when they were declared, and found too close together, are judged again by every later
/// estimate. When a packet `x` brings a sample that shortens the period, the server must collapse its window for them before
/// it sleeps. Ours judges a batch of losses once (`rec_step_pump`).
pub proof fn lemma_old_losses_judged_again(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, to: Addr, i: int, j: int, t: u64, until: Option<u64>)
    requires
        close_losses(h, cfg, l, a, to, i, j),
        x is Opened,
        rtt(h, cfg, l, a.push(x), to).first_sample_time == Some(t) && t < pkts(h, a)[i].time,
        pkts(h, a)[j].time - pkts(h, a)[i].time > pc_duration(rtt(h, cfg, l, a.push(x), to), their_mad(tls(h, cfg, l, a.push(x)).1)),
        !persisted(h, a.push(x), to, j),
        !ending(h, cfg, l, a.push(x)),
        !no_path(h, cfg, l, a.push(x)),
    ensures
        !persistent_loss(h, cfg, l, a, to, i, j),
        !asleep_ok(h, cfg, l, a.push(x), until),
{
    let b = a.push(x);
    assert(b.drop_last() =~= a);
    assert(pkts(h, b) =~= pkts(h, a));
    lemma_losses_kept(a, x);
    assert(persistent_loss(h, cfg, l, b, to, i, j));
}

proof fn lemma_losses_kept(a: Seq<Act>, x: Act)
    ensures
        forall|k: PacketKind, pn: u64| #[trigger] is_lost(a, k, pn) ==> is_lost(a.push(x), k, pn),
{
    assert forall|k: PacketKind, pn: u64| #[trigger] is_lost(a, k, pn) implies is_lost(a.push(x), k, pn) by {
        let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Lost { k: k2, pn: n } && k2 == k && n == pn);
        assert(a.push(x)[i] == a[i]);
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
        burst(a) + MAX_DATAGRAM > quic::api::recovery::BURST,
        forall|n: int| 0 <= n <= a.len() ==> #[trigger] flight_bytes(h, cfg, l, a.take(n), y.to) + MAX_DATAGRAM <= cc(h, a.take(n), y.to).cwnd,
    ensures
        !act_ok(h, cfg, l, a, Act::Acked { k, pn, grow: true }),
{
}

/// MM-41 and MM-42, called.
proof fn lemma_persist_findings(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, to: Addr, i: int, j: int, t: u64)
{
    lemma_min_rtt_stays(h, cfg, l, a, to);
    let r = rtt(h, cfg, l, a.push(x), to);
    if close_losses(h, cfg, l, a, to, i, j) && x is Opened && r.first_sample_time == Some(t) && t < pkts(h, a)[i].time && pkts(h, a)[j].time - pkts(
        h,
        a,
    )[i].time > pc_duration(r, their_mad(tls(h, cfg, l, a.push(x)).1)) && !persisted(h, a.push(x), to, j) && !ending(h, cfg, l, a.push(x))
        && !no_path(h, cfg, l, a.push(x)) {
        lemma_old_losses_judged_again(h, cfg, l, a, x, to, i, j, t, None);
    }
}

/// MM-43 and MM-44, called.
proof fn lemma_sample_findings(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, y: Pkt, to: Addr)
{
    if let Act::Opened { p, .. } = x {
        if let Some(k) = first_ack(p.frames) {
            if find_pkt(pkts(h, a), p.kind, k.largest) == Some(y) && is_lost(a, p.kind, k.largest) && !is_acked(a, p.kind, k.largest)
                && newly_eliciting(h, a, p.kind, k) && y.to == to {
                lemma_lost_packet_sampled(h, cfg, l, a, x, y, to);
            }
        }
        if p.frames.len() >= 2 && p.frames[0] is Ack && p.frames[1] is Ack && is_acked(a, p.kind, p.frames[0]->Ack_0.largest) {
            lemma_second_ack_unsampled(h, cfg, l, a, x, p.frames[0]->Ack_0, p.frames[1]->Ack_0, to);
        }
    }
}

/// The findings of this file, for `account::lemma_account_findings`.
pub proof fn lemma_rtt_findings(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, y: Pkt, i: int, j: int, t: u64)
{
    lemma_persist_findings(h, cfg, l, a, x, y.to, i, j, t);
    lemma_sample_findings(h, cfg, l, a, x, y, y.to);
    if a.len() > 0 && find_pkt(pkts(h, a), y.k, y.pn) == Some(y) && burst(a) + MAX_DATAGRAM > quic::api::recovery::BURST && (forall|n: int|
        0 <= n <= a.len() ==> #[trigger] flight_bytes(h, cfg, l, a.take(n), y.to) + MAX_DATAGRAM <= cc(h, a.take(n), y.to).cwnd) {
        lemma_paced_window_stays(h, cfg, l, a, y.k, y.pn, y);
    }
}

} // verus!
