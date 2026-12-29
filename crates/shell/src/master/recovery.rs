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
#[cfg(verus_keep_ghost)]
use quic::datagram::out_packet_len;
#[allow(unused_imports)]
use quic::datagram::{SpecOutPacket, SpecPlain};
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
    exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Lost { k: k2, pn: n, .. } && k2 == k && n == pn)
}

/// The round trip by which the acts declared packet `pn` of `k` lost, if they did.
pub open spec fn est_of(a: Seq<Act>, k: PacketKind, pn: u64) -> SpecPathRtt
    decreases a.len(),
{
    if a.len() == 0 {
        rtt_init()
    } else {
        match a.last() {
            Act::Lost { k: k2, pn: n, est, .. } if k2 == k && n == pn && !is_lost(a.drop_last(), k, pn) => est,
            _ => est_of(a.drop_last(), k, pn),
        }
    }
}

/// The client's `max_ack_delay` by which the acts declared packet `pn` of `k` lost, if they did.
pub open spec fn mad_of(a: Seq<Act>, k: PacketKind, pn: u64) -> u64
    decreases a.len(),
{
    if a.len() == 0 {
        0
    } else {
        match a.last() {
            Act::Lost { k: k2, pn: n, mad, .. } if k2 == k && n == pn && !is_lost(a.drop_last(), k, pn) => mad,
            _ => mad_of(a.drop_last(), k, pn),
        }
    }
}

/// The congestion controller took packet `pn` of `k`.
pub open spec fn is_counted(a: Seq<Act>, k: PacketKind, pn: u64) -> bool {
    exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Counted { k: k2, pn: n, .. } && k2 == k && n == pn)
}

/// The larger of two packet numbers, if any.
pub open spec fn top_of(x: Option<u64>, y: Option<u64>) -> Option<u64> {
    match (x, y) {
        (Some(m), Some(n)) => if m > n { x } else { y },
        (None, _) => y,
        _ => x,
    }
}

/// The largest packet number that the ACK frames of `fs` in packets of `k` name (RFC 9002 A.3's largest_acked_packet).
pub open spec fn top_named(fs: Seq<Fr>, k: PacketKind) -> Option<u64>
    decreases fs.len(),
{
    if fs.len() == 0 {
        None
    } else {
        let r = top_named(fs.drop_last(), k);
        match fs.last().f {
            SpecFrame::Ack(x) if fs.last().k == k => top_of(r, Some(x.largest)),
            _ => r,
        }
    }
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

/// Packet `x` was acknowledged or lost, and the congestion controller has yet to take it.
pub open spec fn uncounted(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Pkt) -> bool {
    &&& x.counts && (is_acked(a, x.k, x.pn) || is_lost(a, x.k, x.pn)) && !is_counted(a, x.k, x.pn)
    &&& !discarded(h, cfg, l, a, x.k)
}

/// Packet `x` is in the controller's bytes in flight: sent, and not yet taken as acknowledged or lost. Counting it until then is
/// the strict reading: the window holds back at least as much as it would by RFC 9002 B.2.
pub open spec fn flies(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Pkt) -> bool {
    x.counts && !is_counted(a, x.k, x.pn) && !discarded(h, cfg, l, a, x.k) && !before_drop(h, a, x)
}

/// The path to `to` may be forgotten: it was never validated, the connection is not on it, and it knows as many addresses as
/// it keeps paths, or `quic::path::MAX_PAST` challenges went there and none was answered (`validated` counts an answer to any).
/// RFC 9000 §9.3 leaves the number of paths kept to the server, and §8.2.4 when it abandons a validation.
pub open spec fn drop_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr) -> bool {
    &&& addrs(h, a).contains(to) && !validated(h, a, to) && to != current_path(h, cfg, l, a)
    &&& addrs(h, a).len() >= quic::path::MAX_PATHS || challenges_to(h, a, to) >= quic::path::MAX_PAST
}

/// The datagrams with a PATH_CHALLENGE that went to `to` since its path was last forgotten.
pub open spec fn challenges_to(h: Seq<Ev>, a: Seq<Act>, to: Addr) -> nat
    decreases a.len(),
{
    if a.len() == 0 || a.last() == (Act::Dropped { to }) {
        0
    } else {
        challenges_to(h, a.drop_last(), to) + if challenges(h, a.last(), to) { 1nat } else { 0 }
    }
}

/// Act `x` sent `to` a PATH_CHALLENGE.
pub open spec fn challenges(h: Seq<Ev>, x: Act, to: Addr) -> bool {
    x matches Act::Sent { at, ps, .. } && ev_peer(h[at]) == to && exists|i: int, j: int|
        0 <= i < ps.len() && 0 <= j < ps[i].frames.len() && #[trigger] ps[i].frames[j] is PathChallenge
}

/// Packet `x` left before its path was last forgotten.
pub open spec fn before_drop(h: Seq<Ev>, a: Seq<Act>, x: Pkt) -> bool {
    exists|n: int| 0 <= n < a.len() && #[trigger] a[n] == (Act::Dropped { to: x.to }) && find_pkt(pkts(h, a.take(n)), x.k, x.pn) is Some
}

pub open spec fn sum_flight(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, xs: Seq<Pkt>, to: Addr) -> nat
    decreases xs.len(),
{
    if xs.len() == 0 {
        0
    } else {
        let x = xs.last();
        sum_flight(h, cfg, l, a, xs.drop_last(), to) + if x.to == to && flies(h, cfg, l, a, x) {
            x.size
        } else {
            0
        }
    }
}

/// `bytes_in_flight` on the path to `to` (RFC 9002 B.2), as the controller has it.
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

/// Packet `x` left before its address was confirmed, or its path forgotten, so it says nothing of the window or the round trip
/// since.
pub open spec fn too_old(h: Seq<Ev>, a: Seq<Act>, x: Pkt) -> bool {
    before_drop(h, a, x) || exists|n: int| 0 <= n <= a.len() && #[trigger] confirms(h, a.take(n), x.to) && find_pkt(pkts(h, a.take(n)), x.k, x.pn) is Some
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

/// When the last packet in flight left.
pub open spec fn last_flight(xs: Seq<Pkt>) -> u64
    decreases xs.len(),
{
    if xs.len() == 0 {
        0
    } else if xs.last().counts {
        xs.last().time
    } else {
        last_flight(xs.drop_last())
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.3.2
//# A recovery period ends and the sender enters congestion avoidance
//# when a packet sent during the recovery period is acknowledged.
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
            // a loss starts a recovery period after every packet sent so far, so those sent since are sent during it
            Act::Counted { k, pn, grow } => match find_pkt(pkts(h, p), k, pn) {
                Some(x) if x.to == to && x.counts && !too_old(h, p, x) => if is_acked(p, k, pn) {
                    cc_on_acked(SpecPathCc { app_limited: !grow, ..c }, record_of(x))
                } else {
                    cc_on_lost(c, record_of(x), last_flight(pkts(h, p)))
                },
                _ => c,
            },
            //= https://www.rfc-editor.org/rfc/rfc9002#section-7.6.2
            //# When persistent congestion is declared, the sender's congestion
            //# window MUST be reduced to the minimum congestion window
            //# (kMinimumWindow), similar to a TCP sender's response on an RTO
            //# [RFC5681].
            Act::Persist { to: q } if q == to => SpecPathCc { cwnd: MIN_CWND, recovery_start: None, ca_acked: 0, ..c },
            Act::Dropped { to: q } if q == to => cc_init(0),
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

/// The act `o`, if it opened a packet, cut to the packet's first `n` frames.
pub open spec fn cut_to(o: Act, n: int) -> Act {
    match o {
        Act::Opened { at, off, gen, seen, p } => Act::Opened { at, off, gen, seen, p: SpecPlain { frames: p.frames.take(n), ..p } },
        _ => o,
    }
}

/// The frame `f`, of a packet of `k`, names packet `x`.
pub open spec fn names_pkt(f: SpecFrame, k: PacketKind, x: Pkt) -> bool {
    x.k == k && (f matches SpecFrame::Ack(y) && ack_contains(y, x.pn))
}

//= https://www.rfc-editor.org/rfc/rfc9002#appendix-A.1
//# To correctly implement congestion control, a QUIC sender tracks every
//# ack-eliciting packet until the packet is acknowledged or lost.
/// Frame `n` of the packet that `o` opened after `q` is news: an ACK that names a tracked packet not acknowledged or lost
/// before, by an earlier packet or by the `n` frames before it. RFC 9002 A.7 does nothing with any other ACK.
pub open spec fn news(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int) -> bool
    decreases q.len(), 5nat, n, 2nat,
{
    0 <= n < o->Opened_p.frames.len() && exists|i: int| 0 <= i < pkts(h, q).len() && #[trigger] pkts(h, q)[i].counts && names_pkt(
        o->Opened_p.frames[n],
        o->Opened_p.kind,
        pkts(h, q)[i],
    ) && fate(h, cfg, l, q, o, n, pkts(h, q)[i]) is None
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.1
//# A packet is declared lost if it meets all of the following
//# conditions:
//
//= https://www.rfc-editor.org/rfc/rfc9002#section-6.1.1
//# The RECOMMENDED initial value for the packet reordering threshold
//# (kPacketThreshold) is 3, based on best practices for TCP loss
//# detection [RFC5681] [RFC6675].
/// Packet `x` is lost at `now`: it was sent before `la`, which is acknowledged, and three packets before it or `delay` ago.
pub open spec fn overtaken(x: Pkt, la: Option<u64>, now: u64, delay: u64) -> bool {
    la matches Some(m) && x.pn < m && (x.pn + 3 <= m || x.time + delay <= now)
}

/// What the first `n` frames of the packet that `o` opened after `q`, or anything before, decided of the tracked packet `x`: lost
/// or not, or `None`, nothing yet. Each frame that is news acknowledges what it names, and then declares lost what it left
/// behind (RFC 9002 A.7), by the round trip of the path the connection is on, as that frame's own sample leaves it.
pub open spec fn fate(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, x: Pkt) -> Option<bool>
    decreases q.len(), 5nat, n, 1nat,
{
    if is_acked(q, x.k, x.pn) || is_lost(q, x.k, x.pn) {
        Some(!is_acked(q, x.k, x.pn))
    } else if n <= 0 || n > o->Opened_p.frames.len() {
        None
    } else {
        let p = o->Opened_p;
        let la = top_of(top_named(frames_in(h, q), p.kind), top_named(frs(p.kind, p.pn, 0, arbitrary(), p.frames.take(n)), p.kind));
        match fate(h, cfg, l, q, o, n - 1, x) {
            Some(b) => Some(b),
            None => if names_pkt(p.frames[n - 1], p.kind, x) {
                Some(false)
            } else if x.k == p.kind && news(h, cfg, l, q, o, n - 1) && overtaken(
                x,
                la,
                time_of(h, q.push(o)),
                loss_delay_spec(rtt_acked(h, cfg, l, q, o, n, current_path(h, cfg, l, q))),
            ) {
                Some(true)
            } else {
                None
            },
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-5.1
//# An RTT sample MUST NOT be generated on receiving an ACK frame that
//# does not newly acknowledge at least one ack-eliciting packet.
/// The round-trip time's state on the path to `to` after the first `n` frames of the packet that `o` opened after `q`.
pub open spec fn rtt_acked(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, to: Addr) -> SpecPathRtt
    decreases q.len(), 5nat, n, 0nat,
{
    let p = o->Opened_p;
    if confirms(h, q.push(cut_to(o, n)), to) {
        rtt_init()
    } else if n <= 0 || n > p.frames.len() {
        rtt(h, cfg, l, q, to)
    } else {
        let s = rtt_acked(h, cfg, l, q, o, n - 1, to);
        let now = time_of(h, q.push(o));
        match p.frames[n - 1] {
            // its Largest Acknowledged is tracked, so ack-eliciting or padded; `news_eliciting` has the rest
            SpecFrame::Ack(x) => match find_pkt(pkts(h, q), p.kind, x.largest) {
                Some(y) if y.to == to && y.counts && !too_old(h, q, y) && fate(h, cfg, l, q, o, n - 1, y) is None && news_eliciting(
                    h,
                    cfg,
                    l,
                    q,
                    o,
                    n - 1,
                ) => {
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

/// Frame `n` newly acknowledges an ack-eliciting packet.
pub open spec fn news_eliciting(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int) -> bool
    decreases q.len(), 5nat, n, 2nat,
{
    0 <= n < o->Opened_p.frames.len() && exists|i: int| 0 <= i < pkts(h, q).len() && #[trigger] pkts(h, q)[i].eliciting && names_pkt(
        o->Opened_p.frames[n],
        o->Opened_p.kind,
        pkts(h, q)[i],
    ) && fate(h, cfg, l, q, o, n, pkts(h, q)[i]) is None
}

/// The round-trip time's state on the path to `to` (RFC 9002 §5).
pub open spec fn rtt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr) -> SpecPathRtt
    decreases a.len(), 0nat, 0nat, 0nat,
{
    if a.len() == 0 {
        rtt_init()
    } else {
        let q = a.drop_last();
        let r = rtt(h, cfg, l, q, to);
        match a.last() {
            Act::Opened { p, .. } => rtt_acked(h, cfg, l, q, a.last(), p.frames.len() as int, to),
            //= https://www.rfc-editor.org/rfc/rfc9002#section-5.2
            //# Endpoints SHOULD set the min_rtt to the newest RTT sample after
            //# persistent congestion is established.
            Act::Persist { to: x } if x == to => SpecPathRtt { min: r.latest, ..r },
            Act::Dropped { to: x } if x == to => rtt_init(),
            _ => r,
        }
    }
}

/// What the last packet opened decided of `x`.
pub open spec fn fated(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Pkt) -> Option<bool>
    decreases a.len(),
{
    if a.len() == 0 {
        None
    } else {
        match a.last() {
            Act::Opened { p, .. } => fate(h, cfg, l, a.drop_last(), a.last(), p.frames.len() as int, x),
            _ => fated(h, cfg, l, a.drop_last(), x),
        }
    }
}

/// The round trip to `to` as the frame left it that decided `x`, of the first `n` of the packet that `o` opened after `q`.
pub open spec fn rtt_upto(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, x: Pkt, to: Addr) -> SpecPathRtt
    decreases n,
{
    if n <= 0 || fate(h, cfg, l, q, o, n - 1, x) is None {
        rtt_acked(h, cfg, l, q, o, n, to)
    } else {
        rtt_upto(h, cfg, l, q, o, n - 1, x, to)
    }
}

/// ... of the last packet opened.
pub open spec fn rtt_fated(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Pkt, to: Addr) -> SpecPathRtt
    decreases a.len(),
{
    if a.len() == 0 {
        rtt_init()
    } else {
        match a.last() {
            Act::Opened { p, .. } => rtt_upto(h, cfg, l, a.drop_last(), a.last(), p.frames.len() as int, x, to),
            _ => rtt_fated(h, cfg, l, a.drop_last(), x, to),
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#appendix-B.8
//# This is invoked when DetectAndRemoveLostPackets deems packets lost.
/// The round trip to `to` by which `x` is lost after `a`: that of the frame which left it behind, or today's if none did.
pub open spec fn est_lost(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Pkt, to: Addr) -> SpecPathRtt {
    if fated(h, cfg, l, a, x) is Some {
        rtt_fated(h, cfg, l, a, x, to)
    } else {
        rtt(h, cfg, l, a, to)
    }
}

/// Everything the last packet opened decided is done: what it acknowledged is `Acked`, what it left behind `Lost`.
pub open spec fn settled(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < pkts(h, a).len() && #[trigger] pkts(h, a)[i].counts && outstanding(h, cfg, l, a, pkts(h, a)[i]) ==> fated(
        h,
        cfg,
        l,
        a,
        pkts(h, a)[i],
    ) is None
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
            // sixty-four doublings are past any time the clock can hold
            Act::Pto { .. } => if pto_count(h, cfg, l, a.drop_last()) < 64 { pto_count(h, cfg, l, a.drop_last()) + 1 } else { 64 },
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

//= https://www.rfc-editor.org/rfc/rfc9002#appendix-A.7
//# When an ACK frame is received, it may newly acknowledge any number of
//# packets.
/// The largest acknowledged packet when the last of the first `n` frames of the packet that `o` opened after `q` that is news was taken: each
/// such ACK frame sets the timer, and one that is none does not, whatever it names (A.7).
pub open spec fn waited(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int) -> Option<u64>
    decreases n,
{
    let p = o->Opened_p;
    if n <= 0 {
        None
    } else if news(h, cfg, l, q, o, n - 1) {
        top_of(top_named(frames_in(h, q), p.kind), top_named(frs(p.kind, p.pn, 0, arbitrary(), p.frames.take(n)), p.kind))
    } else {
        waited(h, cfg, l, q, o, n - 1)
    }
}

/// The last act of `a` opened a packet with an ACK that is news in space `k`.
pub open spec fn has_news(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind) -> bool {
    a.len() > 0 && (a.last() matches Act::Opened { p, .. } && p.kind == k && exists|n: int| #[trigger] news(h, cfg, l, a.drop_last(), a.last(), n))
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.1.2
//# If packets sent prior to the largest acknowledged packet cannot yet
//# be declared lost, then a timer SHOULD be set for the remaining time.
/// The largest acknowledged packet of `k` when an ACK was last news there, which is when the timer is set (`waited`), and the longest time
/// threshold since: a timer that finds the threshold grown is set again.
pub open spec fn loss_wait(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind) -> Option<(u64, u64)>
    decreases a.len(),
{
    if a.len() == 0 {
        None
    } else if has_news(h, cfg, l, a, k) {
        match waited(h, cfg, l, a.drop_last(), a.last(), a.last()->Opened_p.frames.len() as int) {
            Some(m) => Some((m, loss_delay_spec(rtt(h, cfg, l, a, current_path(h, cfg, l, a.drop_last()))))),
            None => None,
        }
    } else {
        match loss_wait(h, cfg, l, a.drop_last(), k) {
            Some((m, d)) => {
                let e = loss_delay_spec(rtt(h, cfg, l, a, current_path(h, cfg, l, a)));
                Some((m, if d > e { d } else { e }))
            },
            None => None,
        }
    }
}

/// A packet passed by an acknowledged one is declared lost at time `t` (RFC 9002 §6.1.2). A time past what the clock of 64 bits can read is none:
/// no timer is set for it, and the probe timeout is (`pto_at`; §6.2.1 bars that timer only while one for loss detection is set).
pub open spec fn lost_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int) -> bool {
    exists|i: int| 0 <= i < pkts(h, a).len() && #[trigger] pkts(h, a)[i].counts && outstanding(h, cfg, l, a, pkts(h, a)[i]) && (loss_wait(
        h,
        cfg,
        l,
        a,
        pkts(h, a)[i].k,
    ) matches Some((m, d)) && pkts(h, a)[i].pn < m && t == pkts(h, a)[i].time + d && t < u64::MAX)
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.4
//# Alternatively, instead of sending an ack-eliciting packet, the sender
//# MAY mark any packets still in flight as lost.
/// Packet `pn` of `k` may be declared lost: the packet just opened left it behind, the time threshold has passed, or a probe
/// timeout expired and its probe is not sent.
pub open spec fn lost_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64, est: SpecPathRtt, mad: u64) -> bool {
    find_pkt(pkts(h, a), k, pn) matches Some(x) && x.counts && outstanding(h, cfg, l, a, x) && est == est_lost(h, cfg, l, a, x, x.to)
        && mad == their_mad(tls(h, cfg, l, a).1) && {
        ||| fated(h, cfg, l, a, x) == Some(true)
        ||| fated(h, cfg, l, a, x) is None && overtaken(
            x,
            top_named(frames_in(h, a), k),
            time_of(h, a),
            loss_delay_spec(rtt(h, cfg, l, a, current_path(h, cfg, l, a))),
        )
        ||| fated(h, cfg, l, a, x) is None && x.eliciting && exists|j: PacketKind| #[trigger] unprobed(h, cfg, l, a, j) && !discarded(h, cfg, l, a, j)
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.4
//# When a PTO timer expires, a sender MUST send at least one ack-
//# eliciting packet in the packet number space as a probe.
/// Space `k` waits for its probe: a probe timeout expired, of `k` or while `k` had a packet in flight, and no ack-eliciting packet of `k` left since
/// but such as only validate a path, which are no probes.
pub open spec fn unprobed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind) -> bool
    decreases a.len(),
{
    a.len() > 0 && match a.last() {
        Act::Pto { k: j } => unprobed(h, cfg, l, a.drop_last(), k) || j == k || in_wait(h, cfg, l, a.drop_last(), k),
        Act::Sent { ps, .. } => unprobed(h, cfg, l, a.drop_last(), k) && !probed_in(ps, k),
        _ => unprobed(h, cfg, l, a.drop_last(), k),
    }
}

/// An ack-eliciting packet of `k` is in flight after `a`.
pub open spec fn in_wait(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind) -> bool {
    exists|i: int| 0 <= i < pkts(h, a).len() && (#[trigger] pkts(h, a)[i]).k == k && pkts(h, a)[i].eliciting && outstanding(h, cfg, l, a, pkts(h, a)[i])
}

/// The datagram `ps` has an ack-eliciting packet of `k` that does more than validate a path.
pub open spec fn probed_in(ps: Seq<SpecOutPacket>, k: PacketKind) -> bool {
    exists|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).kind == k && eliciting(ps[i].frames) && !path_probe(ps[i].frames)
}

/// The datagram `ps` can be the probe of a PTO: one of its packets can.
pub open spec fn can_probe(ps: Seq<SpecOutPacket>) -> bool {
    exists|i: int| 0 <= i < ps.len() && eliciting((#[trigger] ps[i]).frames) && !path_probe(ps[i].frames)
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.6.2
//# *  across all packet number spaces, none of the packets sent between
//# the send times of these two packets are acknowledged;
/// Packets `i` and `j`, ack-eliciting packets to `to` sent after the first RTT sample, are lost with none between them
/// acknowledged, and lie further apart than the persistent congestion duration (RFC 9002 §7.6.1), by the round trip and the client's
/// `max_ack_delay` held when they were declared lost (B.8). Path probes do not count.
pub open spec fn persistent_loss(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr, i: int, j: int) -> bool {
    let xs = pkts(h, a);
    let r = rtt(h, cfg, l, a, to);
    &&& 0 <= i < j < xs.len()
    &&& xs[i].to == to && xs[j].to == to && xs[i].eliciting && xs[j].eliciting
    &&& !xs[i].probe && !xs[j].probe && !too_old(h, a, xs[i])
    &&& is_lost(a, xs[i].k, xs[i].pn) && is_lost(a, xs[j].k, xs[j].pn)
    &&& forall|m: int| i <= m <= j ==> !is_acked(a, (#[trigger] xs[m]).k, xs[m].pn)
    &&& r.first_sample_time matches Some(t) && t < xs[i].time
    &&& xs[j].time - xs[i].time > quic::api::recovery::pc_duration(est_of(a, xs[j].k, xs[j].pn), mad_of(a, xs[j].k, xs[j].pn))
}

/// Two packets show persistent congestion on the path to `to` after the acts `a`, and none was counted for the two yet.
#[verifier::opaque]
pub open spec fn lasts_anew(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr) -> bool {
    exists|i: int, j: int| #[trigger] persistent_loss(h, cfg, l, a, to, i, j) && persist_new(h, a, to, i, j)
}

/// The controller took packets `i` and `j`, and counted no persistent congestion on the path to `to` since it had both. The RFC judges the
/// packets that are declared lost together (RFC 9002 B.8), so two such lots that one datagram brings are judged each by itself, though all
/// were lost before the first was.
pub open spec fn persist_new(h: Seq<Ev>, a: Seq<Act>, to: Addr, i: int, j: int) -> bool {
    let xs = pkts(h, a);
    &&& is_counted(a, xs[i].k, xs[i].pn) && is_counted(a, xs[j].k, xs[j].pn)
    &&& forall|n: int| 0 <= n < a.len() && (#[trigger] a[n]) == (Act::Persist { to }) ==> !(is_counted(a.take(n), xs[i].k, xs[i].pn) && is_counted(
        a.take(n),
        xs[j].k,
        xs[j].pn,
    ))
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.6.2
//# A sender that does not have state for all packet
//# number spaces or an implementation that cannot compare send times
//# across packet number spaces MAY use state for just the packet number
//# space that was acknowledged.
/// The pairs a server must find: of one space, declared lost together, and sent after the last packet came that acknowledged one
/// of another space. A pair is judged once, when the controller takes the second of the two, by the estimate held then: a later
/// packet's sample neither judges it again nor lifts what it showed.
pub open spec fn persistent_seen(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr, i: int, j: int) -> bool {
    exists|n: int| 0 < n <= a.len() && #[trigger] persistent_judged(h, cfg, l, a.take(n), to, i, j)
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.6.2
//# *  across all packet number spaces, none of the packets sent between
//#    the send times of these two packets are acknowledged;
/// An ACK frame read before packets `i` and `j` were both declared lost named a packet between them: acknowledged, though the acts say
/// `Acked` only of one that counted and was still outstanding. A frame read after both losses excuses nothing: RFC 9002 B.8 judges at
/// the loss.
pub open spec fn named_between(h: Seq<Ev>, a: Seq<Act>, i: int, j: int) -> bool {
    let xs = pkts(h, a);
    exists|m: int, t: int, n: int| i < m < j && 0 <= t <= a.len() && !(is_lost(a.take(t), xs[i].k, xs[i].pn) && is_lost(a.take(t), xs[j].k, xs[j].pn))
        && 0 <= n < frames_in(h, a.take(t)).len() && names_pkt((#[trigger] frames_in(h, a.take(t))[n]).f, frames_in(h, a.take(t))[n].k, #[trigger] xs[m])
}

/// The last act of `b` counted the second of packets `i` and `j`, and they showed persistent congestion then.
pub open spec fn persistent_judged(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, to: Addr, i: int, j: int) -> bool {
    let xs = pkts(h, b);
    &&& persistent_loss(h, cfg, l, b, to, i, j) && xs[i].k == xs[j].k && lost_together(h, cfg, l, b, xs[i], xs[j])
    &&& !named_between(h, b, i, j)
    &&& b.last() matches Act::Counted { k, pn, .. } && k == xs[i].k && (pn == xs[i].pn || pn == xs[j].pn)
    &&& is_counted(b, xs[i].k, xs[i].pn) && is_counted(b, xs[j].k, xs[j].pn)
    &&& forall|n: int| 0 <= n < b.len() && ((#[trigger] b[n]) matches Act::Acked { k, .. } && k != xs[i].k) ==> time_of(h, b.take(n))
        < xs[i].time
}

/// The last act of `a` that opened a packet.
pub open spec fn latest_opened(a: Seq<Act>) -> Option<int>
    decreases a.len(),
{
    if a.len() == 0 {
        None
    } else if a.last() is Opened {
        Some(a.len() - 1)
    } else {
        latest_opened(a.drop_last())
    }
}

/// Frame `m` of the packet that `o` opened after `q` is the one that declared `x` lost: `m` is the frames up to and with it.
pub open spec fn lost_by_frame(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, x: Pkt, m: int) -> bool {
    &&& 0 < m <= o->Opened_p.frames.len()
    &&& fate(h, cfg, l, q, o, m, x) == Some(true)
    &&& fate(h, cfg, l, q, o, m - 1, x) != Some(true)
}

/// No clock read, packet or datagram sent lies between the acts `m` and `n` of `a`.
pub open spec fn still_between(a: Seq<Act>, m: int, n: int) -> bool {
    forall|i: int| m <= i <= n || n <= i <= m ==> !((#[trigger] a[i]) is Tick || a[i] is Opened || a[i] is Sent)
}

/// What declared packet `x` lost at act `n` of `a`: the frame of the packet last opened (`Some`, its place among the frames), or no frame.
pub open spec fn loser(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, x: Pkt) -> Option<int> {
    let b = a.take(n);
    match latest_opened(b) {
        Some(i) if fate(h, cfg, l, b.take(i), b[i], b[i]->Opened_p.frames.len() as int, x) == Some(true) => Some(
            choose|m: int| #[trigger] lost_by_frame(h, cfg, l, b.take(i), b[i], x, m),
        ),
        _ => None,
    }
}

/// Packet `x`, by the acts before `n`, met a threshold of RFC 9002 §6.1.
pub open spec fn due_lost(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, x: Pkt) -> bool {
    let b = a.take(n);
    overtaken(x, top_named(frames_in(h, b), x.k), time_of(h, b), loss_delay_spec(rtt(h, cfg, l, b, current_path(h, cfg, l, b))))
}

//= https://www.rfc-editor.org/rfc/rfc9002#appendix-B.8
//# OnPacketsLost(lost_packets):
/// Packets `x` and `y` were declared lost together: with nothing between their losses but other losses, or by one look for losses, that of
/// one ACK frame or one of the loss timer's, whatever the controller did between the two acts.
pub open spec fn lost_together(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Pkt, y: Pkt) -> bool {
    exists|m: int, n: int| 0 <= m < a.len() && 0 <= n < a.len() && (#[trigger] a[m] matches Act::Lost { k, pn, .. } && k == x.k && pn == x.pn) && (
    #[trigger] a[n] matches Act::Lost { k, pn, .. } && k == y.k && pn == y.pn) && {
        ||| forall|i: int| m <= i <= n || n <= i <= m ==> (#[trigger] a[i]) is Lost
        ||| still_between(a, m, n) && loser(h, cfg, l, a, m, x) == loser(h, cfg, l, a, n, y) && (loser(h, cfg, l, a, m, x) is None ==> due_lost(
            h,
            cfg,
            l,
            a,
            m,
            x,
        ) && due_lost(h, cfg, l, a, n, y))
    }
}

/// Persistent congestion on the path to `to` was counted since packets `i` and `j` were both declared lost.
pub open spec fn persisted(h: Seq<Ev>, a: Seq<Act>, to: Addr, i: int, j: int) -> bool {
    let xs = pkts(h, a);
    exists|n: int| 0 <= n < a.len() && (#[trigger] a[n]) == (Act::Persist { to }) && is_lost(a.take(n), xs[i].k, xs[i].pn) && is_lost(
        a.take(n),
        xs[j].k,
        xs[j].pn,
    )
}

/// No loss is kept from the controller: each packet declared lost is counted, and each persistent congestion.
pub open spec fn losses_counted(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    &&& forall|i: int| 0 <= i < pkts(h, a).len() && is_lost(a, (#[trigger] pkts(h, a)[i]).k, pkts(h, a)[i].pn) ==> !uncounted(h, cfg, l, a, pkts(h, a)[i])
    &&& forall|to: Addr, i: int, j: int| #[trigger] persistent_seen(h, cfg, l, a, to, i, j) ==> persisted(h, a, to, i, j)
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
            // a datagram that only validates a path is none of the two, and the window holds it
            Act::Sent { ps, .. } if n > 0 && can_probe(ps) => (n - 1) as nat,
            _ => n,
        }
    }
}

/// The bytes of the packets of `ps` in flight.
pub open spec fn ps_flight(ps: Seq<SpecOutPacket>) -> nat
    decreases ps.len(),
{
    if ps.len() == 0 {
        0
    } else {
        ps_flight(ps.drop_last()) + if pkt_of(0, arbitrary(), ps.last()).counts { out_packet_len(ps.last()) } else { 0 }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.4
//# The sender MUST discard all recovery state associated with those
//# packets and MUST remove them from the count of bytes in flight.
/// The last act of `a` is the `Tls` act that completes the handshake: with it the Handshake keys go (`discarded`, RFC 9001 §4.9.2). A connection
/// has one at most (`critic::timers::lemma_second_completion_rejects`).
#[verifier::opaque]
pub open spec fn completes(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    a.len() > 0 && a.last() is Tls && !hs_complete(h, cfg, l, a.drop_last()) && hs_complete(h, cfg, l, a)
}

/// Bytes in flight sent since the last packet was received, a loss detection timer expired (RFC 9002 §7.7's bursts), or the handshake was
/// complete (`completes`), the probes of a PTO apart. A loss may have been declared by that timer or by an acknowledgement: `most` counts on.
/// At `completes` the Handshake packets are in flight no more and no acknowledgment of them can come, so an allowance they had spent would never
/// come back (MM-197).
pub open spec fn burst(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, most: bool) -> nat
    decreases a.len(),
{
    if a.len() == 0 {
        0
    } else {
        match a.last() {
            Act::Opened { .. } | Act::Pto { .. } => 0,
            Act::Lost { .. } if !most => 0,
            Act::Tls { .. } if completes(h, cfg, l, a) => 0,
            Act::Sent { ps, .. } if probes(h, a.drop_last()) == 0 || !can_probe(ps) => burst(h, cfg, l, a.drop_last(), most) + ps_flight(ps),
            _ => burst(h, cfg, l, a.drop_last(), most),
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.7
//# Sending multiple packets into the network without any delay between them creates a
//# packet burst that might cause short-term congestion and losses.
/// Bytes in flight sent since the last packet was received or a probe timeout expired, a probe's datagrams among them: what the
/// connection may count of a burst at most.
pub open spec fn burst_most(h: Seq<Ev>, a: Seq<Act>) -> nat
    decreases a.len(),
{
    if a.len() == 0 {
        0
    } else {
        match a.last() {
            Act::Opened { .. } | Act::Pto { .. } => 0,
            Act::Sent { ps, .. } => burst_most(h, a.drop_last()) + ps_flight(ps),
            _ => burst_most(h, a.drop_last()),
        }
    }
}

/// After `a` the window to `to` left no room for a full datagram, or the burst limit did not.
pub open spec fn window_full(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr) -> bool {
    ||| flight_bytes(h, cfg, l, a, to) + quic::datagram::MAX_DATAGRAM > cc(h, a, to).cwnd
    ||| burst_most(h, a) + quic::datagram::MAX_DATAGRAM > BURST
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.8
//# When this occurs, the congestion window
//# SHOULD NOT be increased in either slow start or congestion avoidance.
//= https://www.rfc-editor.org/rfc/rfc9002#section-7.8
//# A sender SHOULD NOT consider itself application limited if it
//# would have fully utilized the congestion window without pacing delay.
/// The window left no room for a full datagram at some moment since packet `pn` of `k` was sent, or the burst limit did not, by the most the
/// connection may count of a burst (`burst_most`).
pub open spec fn window_met(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64) -> bool {
    find_pkt(pkts(h, a), k, pn) matches Some(x) && exists|n: int| 0 <= n <= a.len() && find_pkt(pkts(h, #[trigger] a.take(n)), k, pn) is Some
        && window_full(h, cfg, l, a.take(n), x.to)
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.8
//# When bytes in flight is smaller than the congestion window and sending
//# is not pacing limited, the congestion window is underutilized.
/// The window grew for no packet but one that was acknowledged, and that the connection sent before it had used the window (RFC 9002 §7.8).
#[verifier::opaque]
pub open spec fn grows_met(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|i: int| 0 <= i < l.acts.len() ==> ((#[trigger] l.acts[i]) matches Act::Counted { k, pn, grow } ==> grow ==> is_acked(l.acts.take(i), k, pn)
        && window_met(h, cfg, l, l.acts.take(i), k, pn))
}

} // verus!
