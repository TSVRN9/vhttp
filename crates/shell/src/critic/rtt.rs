//! What the statement says of the round-trip time and of persistent congestion (docs/areas, mastercheck): RFC 9002 §5 and
//! §7.6.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::ack::SpecAck;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::SpecPathRtt;
#[cfg(verus_keep_ghost)]
use quic::datagram::{MAX_DATAGRAM, SpecPlain};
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

/// A packet with no ACK frame measures nothing.
pub proof fn lemma_no_sample(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, to: Addr, p: SpecPlain, n: nat, r: SpecPathRtt, now: u64)
    requires
        forall|i: int| 0 <= i < p.frames.len() ==> !((#[trigger] p.frames[i]) is Ack),
    ensures
        rtt_acked(h, cfg, l, q, to, p, n, r, now) == r,
    decreases n,
{
    if n > 0 && n <= p.frames.len() {
        lemma_no_sample(h, cfg, l, q, to, p, (n - 1) as nat, r, now);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-5.1
//# To avoid generating multiple RTT samples for a single packet, an ACK
//# frame SHOULD NOT be used to update RTT estimates if it does not newly
//# acknowledge the largest acknowledged packet.
/// MM-43 (fixed), which was too strict: the late acknowledgment of a packet already declared lost is no sample. RFC 9002 A.7 has
/// no record of it left.
pub proof fn lemma_lost_packet_sampled_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, k: SpecAck, to: Addr)
    requires
        x matches Act::Opened { p, .. } && p.frames == seq![SpecFrame::Ack(k)] && is_lost(a, p.kind, k.largest) && (find_pkt(
            pkts(h, a),
            p.kind,
            k.largest,
        ) matches Some(y) ==> y.k == p.kind && y.pn == k.largest),
        !confirms(h, a.push(x), to),
    ensures
        rtt(h, cfg, l, a.push(x), to) == rtt(h, cfg, l, a, to),
{
    assert(a.push(x).drop_last() =~= a);
    let p = x->Opened_p;
    let r = rtt(h, cfg, l, a, to);
    assert(rtt_acked(h, cfg, l, a, to, p, 0, r, time_of(h, a.push(x))) == r);
    assert(rtt_acked(h, cfg, l, a, to, p, 1, r, time_of(h, a.push(x))) == r);
}

/// MM-44 (fixed), which was too strict: a packet's second ACK frame is sampled as any other (RFC 9002 §5.1), when the first told
/// nothing.
pub proof fn lemma_second_ack_unsampled_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, k: SpecAck, y: SpecAck, z: Pkt, to: Addr)
    requires
        x matches Act::Opened { p, .. } && p.frames == seq![SpecFrame::Ack(k), SpecFrame::Ack(y)] && is_acked(a, p.kind, k.largest) && find_pkt(
            pkts(h, a),
            p.kind,
            y.largest,
        ) == Some(z) && (find_pkt(pkts(h, a), p.kind, k.largest) matches Some(w) ==> w.k == p.kind && w.pn == k.largest) && newly(
            a,
            z,
            seq![SpecFrame::Ack(k)],
            rtt(h, cfg, l, a, to),
            time_of(h, a.push(x)),
        ) && newly_eliciting(h, a, p.kind, y, seq![SpecFrame::Ack(k)], rtt(h, cfg, l, a, to), time_of(h, a.push(x))),
        z.to == to && !too_old(h, a, z),
        !confirms(h, a.push(x), to),
    ensures
        rtt(h, cfg, l, a.push(x), to).latest == (time_of(h, a.push(x)) - z.time) as u64,
{
    assert(a.push(x).drop_last() =~= a);
    let p = x->Opened_p;
    let r = rtt(h, cfg, l, a, to);
    let now = time_of(h, a.push(x));
    assert(p.frames.take(1) =~= seq![SpecFrame::Ack(k)]);
    assert(rtt_acked(h, cfg, l, a, to, p, 0, r, now) == r);
    assert(rtt_acked(h, cfg, l, a, to, p, 1, r, now) == r);
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.8
//# A sender SHOULD NOT consider itself application limited if it
//# would have fully utilized the congestion window without pacing delay.
/// MM-46 (fixed), which was too strict: a burst at its limit (RFC 9002 §7.7) lets the window grow as a full window does.
pub proof fn lemma_paced_window_stays_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64)
    requires
        a.len() > 0 && !(a.last() is Gone),
        find_pkt(pkts(h, a), k, pn) is Some,
        !is_acked(a, k, pn) && ack_got(h, a, k, pn),
        burst(h, a, false) + MAX_DATAGRAM > quic::api::recovery::BURST,
    ensures
        act_ok(h, cfg, l, a, Act::Acked { k, pn, grow: true }),
{
    assert(a.take(a.len() as int) =~= a);
    let x = find_pkt(pkts(h, a), k, pn)->0;
    let f = flight_bytes(h, cfg, l, a.take(a.len() as int), x.to);
}

} // verus!
