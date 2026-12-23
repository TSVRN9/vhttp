//! B. The wire: loss detection and congestion control (RFC 9002), as folds over the acts.
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::master::*;
#[allow(unused_imports)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::ack::ack_contains;
#[allow(unused_imports)]
use quic::ack::SpecAck;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{cc_init, cc_on_acked, cc_on_lost, loss_delay_spec, rtt_ack_delay, rtt_base, rtt_init, rtt_update};
#[allow(unused_imports)]
use quic::api::recovery::{BURST, MIN_CWND};
#[allow(unused_imports)]
use quic::api_spec::conn_api::{SpecPathCc, SpecPathRtt, SpecRecord};
#[allow(unused_imports)]
use quic::codes::*;
#[allow(unused_imports)]
use quic::datagram::SpecOutPacket;
#[allow(unused_imports)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::ack_eliciting;
#[cfg(verus_keep_ghost)]
use quic::tp::rfc_transport_params;
#[allow(unused_imports)]
use quic::tp::SpecTp;
#[allow(unused_imports)]
use quic::payload::PacketKind;
#[allow(unused_imports)]
use tls::flight::SpecTlsEvent;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;

verus! {

pub open spec fn is_acked(a: Seq<Act>, k: PacketKind, pn: u64) -> bool {
    exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Acked { k: k2, pn: n, .. } && k2 == k && n == pn)
}

pub open spec fn is_lost(a: Seq<Act>, k: PacketKind, pn: u64) -> bool {
    exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Lost { k: k2, pn: n } && k2 == k && n == pn)
}

/// An ACK frame received names packet `pn` of `k`.
pub open spec fn ack_got(h: Seq<Ev>, a: Seq<Act>, k: PacketKind, pn: u64) -> bool {
    exists|i: int| 0 <= i < frames_in(h, a).len() && (#[trigger] frames_in(h, a)[i]).k == k && (frames_in(h, a)[i].f matches SpecFrame::Ack(x)
        && ack_contains(x, pn))
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.3
//# A sender SHOULD avoid retransmitting information from packets once
//# they are acknowledged.  This includes packets that are acknowledged
//# after being declared lost, which can happen in the presence of
//# network reordering.
/// Packet `pn` of `k` was declared lost, and no ACK frame received names it: what it carried is to be sent again.
pub open spec fn missing(h: Seq<Ev>, a: Seq<Act>, k: PacketKind, pn: u64) -> bool {
    is_lost(a, k, pn) && !ack_got(h, a, k, pn)
}

/// Packet `x` still counts: not acknowledged, not lost, its keys not discarded (RFC 9002 §6.4).
pub open spec fn outstanding(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Pkt) -> bool {
    !is_acked(a, x.k, x.pn) && !is_lost(a, x.k, x.pn) && !discarded(h, cfg, l, a, x.k)
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.8
//# When this occurs, the congestion window
//# SHOULD NOT be increased in either slow start or congestion avoidance.
//= https://www.rfc-editor.org/rfc/rfc9002#section-7.8
//# A sender SHOULD NOT consider itself application limited if it
//# would have fully utilized the congestion window without pacing delay.
/// The window left no room for a full datagram at some moment since packet `pn` of `k` was sent, or the burst limit did not.
pub open spec fn window_used(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64) -> bool {
    find_pkt(pkts(h, a), k, pn) matches Some(x) && exists|n: int| 0 <= n <= a.len() && find_pkt(pkts(h, a.take(n)), k, pn) is Some
        && (#[trigger] flight_bytes(h, cfg, l, a.take(n), x.to) + quic::datagram::MAX_DATAGRAM > cc(h, a.take(n), x.to).cwnd
        || burst(h, a.take(n), false) + quic::datagram::MAX_DATAGRAM > BURST)
}

pub open spec fn sum_flight(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, xs: Seq<Pkt>, to: Addr) -> nat
    decreases xs.len(),
{
    if xs.len() == 0 {
        0
    } else {
        let x = xs.last();
        sum_flight(h, cfg, l, a, xs.drop_last(), to) + if x.to == to && x.counts && outstanding(h, cfg, l, a, x) {
            x.size
        } else {
            0
        }
    }
}

/// `bytes_in_flight` on the path to `to` (RFC 9002 B.2).
pub open spec fn flight_bytes(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr) -> nat {
    sum_flight(h, cfg, l, a, pkts(h, a), to)
}

pub open spec fn find_pkt(xs: Seq<Pkt>, k: PacketKind, pn: u64) -> Option<Pkt>
    decreases xs.len(),
{
    if xs.len() == 0 {
        None
    } else if xs.last().k == k && xs.last().pn == pn {
        Some(xs.last())
    } else {
        find_pkt(xs.drop_last(), k, pn)
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.4
//# On confirming a peer's ownership of its new address, an endpoint MUST
//# immediately reset the congestion controller and round-trip time
//# estimator for the new path to initial values
/// The last act of `a` confirmed the new address `to`. (The first address is the handshake's, and nothing is reset.)
pub open spec fn confirms(h: Seq<Ev>, a: Seq<Act>, to: Addr) -> bool {
    a.len() > 0 && validated(h, a, to) && !validated(h, a.drop_last(), to) && (a.last() matches Act::Opened { p, .. } && p.kind is OneRtt)
}

/// Packet `x` left before its address was confirmed, so it says nothing of the window or the round trip since.
pub open spec fn too_old(h: Seq<Ev>, a: Seq<Act>, x: Pkt) -> bool {
    exists|n: int| 0 <= n <= a.len() && #[trigger] confirms(h, a.take(n), x.to) && find_pkt(pkts(h, a.take(n)), x.k, x.pn) is Some
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.4
//# A sender can make exceptions for probe packets so that their loss
//# detection is independent and does not unduly cause the congestion
//# controller to reduce its sending rate.
pub open spec fn record_of(x: Pkt) -> SpecRecord {
    SpecRecord {
        pn: x.pn,
        time: x.time,
        path: 0,
        size: x.size as u64,
        ack_eliciting: x.eliciting,
        epoch: 0,
        path_datagram: x.probe,
        acked_before: false,
        frames: Seq::empty(),
    }
}

/// NewReno's state on the path to `to` (RFC 9002 §7, B): only its window, threshold and recovery period are read here.
pub open spec fn cc(h: Seq<Ev>, a: Seq<Act>, to: Addr) -> SpecPathCc
    decreases a.len(),
{
    if a.len() == 0 {
        cc_init(0)
    } else {
        let p = a.drop_last();
        let c = cc(h, p, to);
        match a.last() {
            Act::Acked { k, pn, grow } => match find_pkt(pkts(h, p), k, pn) {
                Some(x) if x.to == to && x.counts && !too_old(h, p, x) => cc_on_acked(SpecPathCc { app_limited: !grow, ..c }, record_of(x)),
                _ => c,
            },
            Act::Lost { k, pn } => match find_pkt(pkts(h, p), k, pn) {
                Some(x) if x.to == to && x.counts && !too_old(h, p, x) => cc_on_lost(c, record_of(x), time_of(h, p)),
                _ => c,
            },
            //= https://www.rfc-editor.org/rfc/rfc9002#section-7.6.2
            //# When persistent congestion is declared, the sender's congestion
            //# window MUST be reduced to the minimum congestion window
            //# (kMinimumWindow), similar to a TCP sender's response on an RTO
            //# [RFC5681].
            Act::Persist { to: q } if q == to => SpecPathCc { cwnd: MIN_CWND, recovery_start: None, ca_acked: 0, ..c },
            _ if confirms(h, a, to) => cc_init(0),
            _ => c,
        }
    }
}

/// The client's transport parameters, or RFC 9000 §18.2's defaults until they are known.
pub open spec fn their_tp(ev: Seq<SpecTlsEvent>) -> SpecTp {
    match peer_params(ev) {
        Some(b) => match rfc_transport_params(b, true) {
            Ok(t) => t,
            Err(_) => quic::tp::spec_default_tp(),
        },
        None => quic::tp::spec_default_tp(),
    }
}

/// The client's max_ack_delay in microseconds.
pub open spec fn their_mad(ev: Seq<SpecTlsEvent>) -> u64 {
    (their_tp(ev).max_ack_delay * 1000) as u64
}

pub open spec fn u64_capped(n: nat) -> u64 {
    if n > u64::MAX {
        u64::MAX
    } else {
        n as u64
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-5.1
//# An RTT sample MUST NOT be generated on receiving an ACK frame that
//# does not newly acknowledge at least one ack-eliciting packet.
/// Some ack-eliciting packet of `k` that `x` names is newly acknowledged after the frames `fs` of its packet.
pub open spec fn newly_eliciting(h: Seq<Ev>, a: Seq<Act>, k: PacketKind, x: SpecAck, fs: Seq<SpecFrame>, r: SpecPathRtt, now: u64) -> bool {
    exists|i: int| 0 <= i < pkts(h, a).len() && (#[trigger] pkts(h, a)[i]).k == k && pkts(h, a)[i].eliciting
        && ack_contains(x, pkts(h, a)[i].pn) && newly(a, pkts(h, a)[i], fs, r, now)
}

pub open spec fn acks(f: SpecFrame, m: u64) -> bool {
    f matches SpecFrame::Ack(y) && ack_contains(y, m)
}

/// An acknowledgement of packet `x` coming now, after the frames `fs` of the same packet, is news: `x` was neither
/// acknowledged nor declared lost (A.7 keeps no record of either), nor do `fs` do so, by the round-trip time `r` they left.
pub open spec fn newly(a: Seq<Act>, x: Pkt, fs: Seq<SpecFrame>, r: SpecPathRtt, now: u64) -> bool {
    &&& !is_acked(a, x.k, x.pn) && !is_lost(a, x.k, x.pn)
    &&& forall|i: int, m: u64| 0 <= i < fs.len() && #[trigger] acks(fs[i], m) ==> m != x.pn && m < x.pn + 3 && (m > x.pn ==> now
        < x.time + loss_delay_spec(r))
}

/// `r` after the ACK frames of the first `n` frames of `p`, which came after `q`, at the time `now`.
pub open spec fn rtt_acked(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, to: Addr, p: SpecPlain, n: nat, r: SpecPathRtt, now: u64) -> SpecPathRtt
    decreases n,
{
    if n == 0 || n > p.frames.len() {
        r
    } else {
        let s = rtt_acked(h, cfg, l, q, to, p, (n - 1) as nat, r, now);
        let fs = p.frames.take(n - 1);
        match p.frames[n - 1] {
            SpecFrame::Ack(x) => match find_pkt(pkts(h, q), p.kind, x.largest) {
                Some(y) if y.to == to && !too_old(h, q, y) && newly(q, y, fs, s, now) && newly_eliciting(h, q, p.kind, x, fs, s, now) => {
                    let ev = tls(h, cfg, l, q).1;
                    let d = u64_capped((x.delay as nat) * pow2(their_tp(ev).ack_delay_exponent as nat));
                    rtt_update(s, (now - y.time) as u64, rtt_ack_delay(p.kind, d, their_mad(ev)), now)
                },
                _ => s,
            },
            _ => s,
        }
    }
}

/// The round-trip time's state on the path to `to` (RFC 9002 §5).
pub open spec fn rtt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr) -> SpecPathRtt
    decreases a.len(),
{
    if a.len() == 0 {
        rtt_init()
    } else {
        let q = a.drop_last();
        let r = rtt(h, cfg, l, q, to);
        match a.last() {
            Act::Opened { p, .. } => if confirms(h, a, to) {
                rtt_init()
            } else {
                rtt_acked(h, cfg, l, q, to, p, p.frames.len(), r, time_of(h, a))
            },
            //= https://www.rfc-editor.org/rfc/rfc9002#section-5.2
            //# Endpoints SHOULD set the min_rtt to the newest RTT sample after
            //# persistent congestion is established.
            Act::Persist { to: x } if x == to => SpecPathRtt { min: r.latest, ..r },
            _ => r,
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.2
//# When
//# Initial or Handshake keys are discarded, the PTO and loss detection
//# timers MUST be reset, because discarding keys indicates forward
//# progress and the loss detection timer might have been set for a now-
//# discarded packet number space.
/// The PTOs that have expired since the last acknowledgement (RFC 9002 §6.2.1's backoff), or since keys were discarded.
pub open spec fn pto_count(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> nat
    decreases a.len(),
{
    if a.len() == 0 || exists|k: PacketKind| #[trigger] discarded(h, cfg, l, a, k) && !discarded(h, cfg, l, a.drop_last(), k) {
        0
    } else {
        match a.last() {
            Act::Pto { .. } => pto_count(h, cfg, l, a.drop_last()) + 1,
            Act::Acked { .. } => 0,
            _ => pto_count(h, cfg, l, a.drop_last()),
        }
    }
}

/// The last ack-eliciting packet of `k` still outstanding.
pub open spec fn last_eliciting(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, xs: Seq<Pkt>, k: PacketKind) -> Option<Pkt>
    decreases xs.len(),
{
    if xs.len() == 0 {
        None
    } else if xs.last().k == k && xs.last().eliciting && outstanding(h, cfg, l, a, xs.last()) {
        Some(xs.last())
    } else {
        last_eliciting(h, cfg, l, a, xs.drop_last(), k)
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.1
//# When an ack-eliciting packet is transmitted, the sender schedules a
//# timer for the PTO period as follows:
//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.1
//# An endpoint MUST NOT set its PTO timer for the Application Data
//# packet number space until the handshake is confirmed.
//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.1
//# The PTO timer MUST NOT be set if a timer is set for time threshold
//# loss detection; see Section 6.1.2.
/// When `k`'s probe timeout expires, by the round trip of the path the connection is on (A.8 has one estimate).
pub open spec fn pto_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind) -> Option<int> {
    match last_eliciting(h, cfg, l, a, pkts(h, a), k) {
        Some(x) if (k is OneRtt ==> hs_complete(h, cfg, l, a)) && !(exists|t: int| #[trigger] lost_at(h, cfg, l, a, t)) => Some(
            x.time + rtt_base(rtt(h, cfg, l, a, current_path(h, cfg, l, a)), their_mad(tls(h, cfg, l, a).1), k) * pow2(
                pto_count(h, cfg, l, a),
            ),
        ),
        _ => None,
    }
}

/// A packet passed by an acknowledged one is declared lost at time `t` (RFC 9002 §6.1.2).
pub open spec fn lost_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int) -> bool {
    exists|i: int| 0 <= i < pkts(h, a).len() && passed_by(a, #[trigger] pkts(h, a)[i], 1) && outstanding(h, cfg, l, a, pkts(h, a)[i]) && t
        == pkts(h, a)[i].time + loss_delay_spec(rtt(h, cfg, l, a, pkts(h, a)[i].to))
}

/// A packet of `x`'s space sent later is acknowledged.
pub open spec fn passed_by(a: Seq<Act>, x: Pkt, n: int) -> bool {
    exists|m: u64| x.pn + n <= m && #[trigger] is_acked(a, x.k, m)
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.1
//# A packet is declared lost if it meets all of the following
//# conditions:
pub open spec fn lost_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64) -> bool {
    find_pkt(pkts(h, a), k, pn) matches Some(x) && outstanding(h, cfg, l, a, x) && (passed_by(a, x, 3) || passed_by(a, x, 1)
        && x.time + loss_delay_spec(rtt(h, cfg, l, a, x.to)) <= time_of(h, a))
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.6.2
//# *  across all packet number spaces, none of the packets sent between
//# the send times of these two packets are acknowledged;
/// Packets `i` and `j`, ack-eliciting packets to `to` sent after the first RTT sample, are lost with none between them
/// acknowledged, and lie further apart than the persistent congestion duration (RFC 9002 §7.6.1). Path probes do not count.
pub open spec fn persistent_loss(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr, i: int, j: int) -> bool {
    let xs = pkts(h, a);
    let r = rtt(h, cfg, l, a, to);
    &&& 0 <= i < j < xs.len()
    &&& xs[i].to == to && xs[j].to == to && xs[i].eliciting && xs[j].eliciting
    &&& !xs[i].probe && !xs[j].probe && !too_old(h, a, xs[i])
    &&& is_lost(a, xs[i].k, xs[i].pn) && is_lost(a, xs[j].k, xs[j].pn)
    &&& forall|m: int| i <= m <= j ==> !is_acked(a, (#[trigger] xs[m]).k, xs[m].pn)
    &&& r.first_sample_time matches Some(t) && t < xs[i].time
    &&& xs[j].time - xs[i].time > quic::api::recovery::pc_duration(r, their_mad(tls(h, cfg, l, a).1))
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.6.2
//# A sender that does not have state for all packet
//# number spaces or an implementation that cannot compare send times
//# across packet number spaces MAY use state for just the packet number
//# space that was acknowledged.
/// The pairs a server must find: of one space, both declared lost since the last packet came, and sent after the last
/// packet that acknowledged one of another space.
pub open spec fn persistent_seen(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr, i: int, j: int) -> bool {
    let xs = pkts(h, a);
    &&& persistent_loss(h, cfg, l, a, to, i, j) && xs[i].k == xs[j].k
    &&& exists|n: int| 0 <= n <= a.len() && (forall|m: int| n <= m < a.len() ==> !((#[trigger] a[m]) is Opened)) && !is_lost(
        #[trigger] a.take(n),
        xs[i].k,
        xs[i].pn,
    ) && !is_lost(a.take(n), xs[j].k, xs[j].pn)
    &&& forall|n: int| 0 <= n < a.len() && ((#[trigger] a[n]) matches Act::Acked { k, .. } && k != xs[i].k) ==> find_pkt(
        pkts(h, a.take(n)),
        xs[i].k,
        xs[i].pn,
    ) is None
}

/// Persistent congestion on the path to `to` was counted since packet `j` was sent.
pub open spec fn persisted(h: Seq<Ev>, a: Seq<Act>, to: Addr, j: int) -> bool {
    exists|n: int| 0 <= n < a.len() && (#[trigger] a[n]) == (Act::Persist { to }) && j < pkts(h, a.take(n)).len()
}

/// Datagrams a PTO still allows past the window.
pub open spec fn probes(h: Seq<Ev>, a: Seq<Act>) -> nat
    decreases a.len(),
{
    if a.len() == 0 {
        0
    } else {
        let n = probes(h, a.drop_last());
        match a.last() {
            //= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.4
            //# An endpoint MAY send up to two full-sized datagrams containing
            //# ack-eliciting packets to avoid an expensive consecutive PTO
            //# expiration due to a single lost datagram or to transmit data from
            //# multiple packet number spaces.
            Act::Pto { .. } => 2,
            Act::Sent { ps, .. } if n > 0 && exists|i: int| 0 <= i < ps.len() && eliciting((#[trigger] ps[i]).frames) => (n
                - 1) as nat,
            _ => n,
        }
    }
}

pub open spec fn ps_len(ps: Seq<SpecOutPacket>) -> nat {
    quic::datagram::packets_len(ps)
}

/// Bytes in flight sent since the last packet was received or a loss detection timer expired (RFC 9002 §7.7's bursts), the
/// probes of a PTO apart. A loss may have been declared by that timer or by an acknowledgement: `most` counts on.
pub open spec fn burst(h: Seq<Ev>, a: Seq<Act>, most: bool) -> nat
    decreases a.len(),
{
    if a.len() == 0 {
        0
    } else {
        match a.last() {
            Act::Opened { .. } | Act::Pto { .. } => 0,
            Act::Lost { .. } if !most => 0,
            Act::Sent { ps, .. } if probes(h, a.drop_last()) == 0 && exists|i: int| 0 <= i < ps.len() && (#[trigger] pkt_of(
                0,
                arbitrary(),
                ps[i],
            )).counts => burst(h, a.drop_last(), most) + ps_len(ps),
            _ => burst(h, a.drop_last(), most),
        }
    }
}

} // verus!
