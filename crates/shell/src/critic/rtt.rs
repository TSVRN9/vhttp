//! What the statement says of the round-trip time and of persistent congestion (docs/areas, mastercheck): RFC 9002 §5 and
//! §7.6.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::home_lasting::lemma_lost_on;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::ack::SpecAck;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::rtt_init;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::SpecPathRtt;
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

proof fn lemma_opened_judges_none(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, to: Addr, i: int, j: int)
    requires
        b.len() > 0 && b.last() is Opened,
    ensures
        !persistent_judged(h, cfg, l, b, to, i, j),
{
}

//= https://www.rfc-editor.org/rfc/rfc9002#appendix-B.8
//# This is invoked when DetectAndRemoveLostPackets deems packets lost.
/// Two packets that one ACK frame declared lost, the controller counting a packet between the two acts, and no `Persist` for them.
pub proof fn lemma_one_frame_counted_between_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr, i: int, j: int, m: int, c: int, n: int)
    requires
        persistent_loss(h, cfg, l, a, to, i, j),
        pkts(h, a)[i].k == pkts(h, a)[j].k,
        0 <= m < c < n < a.len(),
        a[m] matches Act::Lost { k, pn, .. } && k == pkts(h, a)[i].k && pn == pkts(h, a)[i].pn,
        a[c] is Counted,
        a[n] matches Act::Lost { k, pn, .. } && k == pkts(h, a)[j].k && pn == pkts(h, a)[j].pn,
        still_between(a, m, n),
        loser(h, cfg, l, a, m, pkts(h, a)[i]) is Some,
        loser(h, cfg, l, a, m, pkts(h, a)[i]) == loser(h, cfg, l, a, n, pkts(h, a)[j]),
        a.last() matches Act::Counted { k, pn, .. } && k == pkts(h, a)[i].k && pn == pkts(h, a)[j].pn,
        is_counted(a, pkts(h, a)[i].k, pkts(h, a)[i].pn),
        is_counted(a, pkts(h, a)[j].k, pkts(h, a)[j].pn),
        forall|v: int| 0 <= v < a.len() && ((#[trigger] a[v]) matches Act::Acked { k, .. } && k != pkts(h, a)[i].k) ==> time_of(h, a.take(v))
            < pkts(h, a)[i].time,
        !persisted(h, a, to, i, j),
        !named_between(h, a, i, j),
    ensures
        !crate::act_ok::persists_counted(h, cfg, l, a),
{
    let xs = pkts(h, a);
    assert(lost_together(h, cfg, l, a, xs[i], xs[j]));
    assert(persistent_judged(h, cfg, l, a, to, i, j));
    assert(a.take(a.len() as int) =~= a);
    assert(persistent_seen(h, cfg, l, a, to, i, j));
}

//= https://www.rfc-editor.org/rfc/rfc9002#appendix-B.8
//# This is invoked when DetectAndRemoveLostPackets deems packets lost.
/// MM-201 (fixed): a loss is judged by another round trip than the one held when it was declared.
pub proof fn lemma_loss_by_another_estimate_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64, est: SpecPathRtt, mad: u64)
    requires
        find_pkt(pkts(h, a), k, pn) matches Some(x) && est != est_lost(h, cfg, l, a, x, x.to),
    ensures
        !act_ok(h, cfg, l, a, Act::Lost { k, pn, est, mad }),
{
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.6.2
//# *  across all packet number spaces, none of the packets sent between
//#    the send times of these two packets are acknowledged;
/// An ACK frame read only after both packets were declared lost excuses nothing, whatever it names: with no frame naming one between
/// by the act `t`, at which both were lost, the pair is not `named_between`.
pub proof fn lemma_late_ack_excuses_rejects(h: Seq<Ev>, a: Seq<Act>, i: int, j: int, t: int)
    requires
        0 <= t <= a.len(),
        0 <= i < j < pkts(h, a).len(),
        is_lost(a.take(t), pkts(h, a)[i].k, pkts(h, a)[i].pn),
        is_lost(a.take(t), pkts(h, a)[j].k, pkts(h, a)[j].pn),
        forall|m: int, n: int| i < m < j && 0 <= n < frames_in(h, a.take(t)).len() ==> !names_pkt((#[trigger] frames_in(h, a.take(t))[n]).f,
            frames_in(h, a.take(t))[n].k, #[trigger] pkts(h, a)[m]),
    ensures
        !named_between(h, a, i, j),
{
    let xs = pkts(h, a);
    if named_between(h, a, i, j) {
        let (m, u, n) = choose|m: int, u: int, n: int| i < m < j && 0 <= u <= a.len() && !(is_lost(a.take(u), xs[i].k, xs[i].pn) && is_lost(a.take(u),
            xs[j].k, xs[j].pn)) && 0 <= n < frames_in(h, a.take(u)).len() && names_pkt((#[trigger] frames_in(h, a.take(u))[n]).f,
            frames_in(h, a.take(u))[n].k, #[trigger] xs[m]);
        if t <= u {
            assert(a.take(u) =~= a.take(t) + a.subrange(t, u));
            lemma_lost_on(a.take(t), a.subrange(t, u), xs[i].k, xs[i].pn);
            lemma_lost_on(a.take(t), a.subrange(t, u), xs[j].k, xs[j].pn);
        } else {
            assert(a.take(t) =~= a.take(u) + a.subrange(u, t));
            lemma_frames_first(h, a.take(u), a.subrange(u, t));
            assert(frames_in(h, a.take(t))[n] == frames_in(h, a.take(u))[n]);
        }
    }
}

proof fn lemma_frames_first(h: Seq<Ev>, a: Seq<Act>, ys: Seq<Act>)
    ensures
        frames_in(h, a).is_prefix_of(frames_in(h, a + ys)),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        lemma_frames_first(h, a, ys.drop_last());
        assert((a + ys).drop_last() =~= a + ys.drop_last());
    }
}

/// A loss that carries another `max_ack_delay` than the client's: persistent congestion would be judged by it.
pub proof fn lemma_loss_by_another_delay_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64, est: SpecPathRtt, mad: u64)
    requires
        mad != their_mad(tls(h, cfg, l, a).1),
    ensures
        !act_ok(h, cfg, l, a, Act::Lost { k, pn, est, mad }),
{
}

//= https://www.rfc-editor.org/rfc/rfc9002#appendix-B.8
//# This is invoked when DetectAndRemoveLostPackets deems packets lost.
/// MM-201 (fixed): a sample that comes after the loss judges it.
pub proof fn lemma_later_sample_judges_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, k: PacketKind, pn: u64)
    requires
        x is Opened,
    ensures
        est_of(a.push(x), k, pn) == est_of(a, k, pn),
{
    assert(a.push(x).drop_last() =~= a);
}

/// MM-42 (fixed), which was too strict: losses judged before the packet `x` came are not judged again by its estimate.
pub proof fn lemma_old_losses_judged_again_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, to: Addr, i: int, j: int)
    requires
        x is Opened,
    ensures
        persistent_seen(h, cfg, l, a.push(x), to, i, j) == persistent_seen(h, cfg, l, a, to, i, j),
{
    hide(persistent_judged);
    let b = a.push(x);
    if persistent_seen(h, cfg, l, b, to, i, j) {
        let n = choose|n: int| 0 < n <= b.len() && #[trigger] persistent_judged(h, cfg, l, b.take(n), to, i, j);
        if n == b.len() {
            assert(b.take(n) =~= b);
            lemma_opened_judges_none(h, cfg, l, b, to, i, j);
        }
        assert(a.take(n) =~= b.take(n));
    }
    if persistent_seen(h, cfg, l, a, to, i, j) {
        let n = choose|n: int| 0 < n <= a.len() && #[trigger] persistent_judged(h, cfg, l, a.take(n), to, i, j);
        assert(a.take(n) =~= b.take(n));
    }
}

/// A packet with no ACK frame measures nothing on a path it did not confirm.
pub proof fn lemma_no_sample(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: nat, to: Addr)
    requires
        o is Opened,
        n <= o->Opened_p.frames.len(),
        forall|i: int| 0 <= i < o->Opened_p.frames.len() ==> !((#[trigger] o->Opened_p.frames[i]) is Ack),
        rtt(h, cfg, l, q, to) == rtt_init(),
    ensures
        rtt_acked(h, cfg, l, q, o, n as int, to) == rtt_init(),
    decreases n,
{
    if n > 0 {
        lemma_no_sample(h, cfg, l, q, o, (n - 1) as nat, to);
    }
}

proof fn lemma_from_none(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, to: Addr)
    requires
        !confirms(h, q.push(cut_to(o, 0)), to),
    ensures
        rtt_acked(h, cfg, l, q, o, 0, to) == rtt(h, cfg, l, q, to),
{
}

proof fn lemma_lost_fated(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, y: Pkt)
    requires
        is_lost(q, y.k, y.pn),
    ensures
        fate(h, cfg, l, q, o, 0, y) is Some,
{
}

/// The ACK `x`, frame `n - 1`, is no sample: what it names as its largest was decided before.
proof fn lemma_unsampled(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, to: Addr, x: SpecAck)
    requires
        0 < n <= o->Opened_p.frames.len(),
        o->Opened_p.frames[n - 1] == SpecFrame::Ack(x),
        !confirms(h, q.push(cut_to(o, n)), to),
        find_pkt(pkts(h, q), o->Opened_p.kind, x.largest) matches Some(y) ==> fate(h, cfg, l, q, o, n - 1, y) is Some,
    ensures
        rtt_acked(h, cfg, l, q, o, n, to) == rtt_acked(h, cfg, l, q, o, n - 1, to),
{
}

/// The ACK `x`, frame `n - 1`, is one.
proof fn lemma_sampled(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, to: Addr, x: SpecAck, y: Pkt)
    requires
        0 < n <= o->Opened_p.frames.len(),
        o->Opened_p.frames[n - 1] == SpecFrame::Ack(x),
        !confirms(h, q.push(cut_to(o, n)), to),
        find_pkt(pkts(h, q), o->Opened_p.kind, x.largest) == Some(y),
        y.to == to && y.counts && !too_old(h, q, y),
        fate(h, cfg, l, q, o, n - 1, y) is None && news_eliciting(h, cfg, l, q, o, n - 1),
    ensures
        rtt_acked(h, cfg, l, q, o, n, to).latest == (time_of(h, q.push(o)) - y.time) as u64,
{
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-5.1
//# To avoid generating multiple RTT samples for a single packet, an ACK
//# frame SHOULD NOT be used to update RTT estimates if it does not newly
//# acknowledge the largest acknowledged packet.
/// MM-43 (fixed), which was too strict: the late acknowledgment of a packet already declared lost is no sample. RFC 9002 A.7 has
/// no record of it left.
pub proof fn lemma_lost_packet_sampled_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, k: SpecAck, to: Addr)
    requires
        x matches Act::Opened { p, .. } && p.frames.len() == 1 && p.frames[0] == SpecFrame::Ack(k) && is_lost(a, p.kind, k.largest) && (find_pkt(
            pkts(h, a),
            p.kind,
            k.largest,
        ) matches Some(y) ==> y.k == p.kind && y.pn == k.largest),
        forall|n: int| 0 <= n <= 1 ==> !confirms(h, a.push(#[trigger] cut_to(x, n)), to),
    ensures
        rtt(h, cfg, l, a.push(x), to) == rtt(h, cfg, l, a, to),
{
    assert(a.push(x).drop_last() =~= a);
    assert(!confirms(h, a.push(cut_to(x, 0)), to) && !confirms(h, a.push(cut_to(x, 1)), to));
    if let Some(y) = find_pkt(pkts(h, a), x->Opened_p.kind, k.largest) {
        lemma_lost_fated(h, cfg, l, a, x, y);
    }
    lemma_unsampled(h, cfg, l, a, x, 1, to, k);
    lemma_from_none(h, cfg, l, a, x, to);
}

/// MM-44 (fixed), which was too strict: a packet's second ACK frame is sampled as any other (RFC 9002 §5.1), when the first told
/// nothing of the packet it names.
pub proof fn lemma_second_ack_unsampled_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, k: SpecAck, y: SpecAck, z: Pkt, to: Addr)
    requires
        x matches Act::Opened { p, .. } && p.frames.len() == 2 && p.frames[0] == SpecFrame::Ack(k) && p.frames[1] == SpecFrame::Ack(y) && find_pkt(
            pkts(h, a),
            p.kind,
            y.largest,
        ) == Some(z),
        z.to == to && z.counts && !too_old(h, a, z),
        fate(h, cfg, l, a, x, 1, z) is None && news_eliciting(h, cfg, l, a, x, 1),
        !confirms(h, a.push(cut_to(x, 2)), to),
    ensures
        rtt(h, cfg, l, a.push(x), to).latest == (time_of(h, a.push(x)) - z.time) as u64,
{
    assert(a.push(x).drop_last() =~= a);
    lemma_sampled(h, cfg, l, a, x, 2, to, y, z);
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.8
//# A sender SHOULD NOT consider itself application limited if it
//# would have fully utilized the congestion window without pacing delay.
/// MM-46 (fixed), which was too strict: a burst at its limit (RFC 9002 §7.7) lets the window grow as a full window does.
pub proof fn lemma_paced_window_stays_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64)
    requires
        a.len() > 0 && !(a.last() is Gone),
        find_pkt(pkts(h, a), k, pn) matches Some(y) && uncounted(h, cfg, l, a, y),
        is_acked(a, k, pn),
        burst_most(h, a) + MAX_DATAGRAM > quic::api::recovery::BURST,
    ensures
        act_ok(h, cfg, l, a, Act::Counted { k, pn, grow: true }),
{
    assert(a.take(a.len() as int) =~= a);
    let x = find_pkt(pkts(h, a), k, pn)->0;
    assert(window_full(h, cfg, l, a.take(a.len() as int), x.to));
}

} // verus!
