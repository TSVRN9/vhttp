//! A connection's loss recovery over its whole life (RFC 9002): every step it ever took, from the first path on. RFC 9002's
//! rules are about histories (a packet is lost only once a later one is acknowledged, a probe goes out only after a PTO,
//! the window holds back everything else), so they are stated over this run, not over one call. `RecSpaces` keeps the run
//! as a ghost and its `wf` holds `ld_ok` of it: no op moves the recovery without a step here that the RFC allows.
use crate::ack::SpecAck;
use crate::api::ld_timer::LdEnv;
#[cfg(verus_keep_ghost)]
use crate::api::ld_timer::*;
#[cfg(verus_keep_ghost)]
use crate::api::recovery::*;
use crate::api_spec::conn_api::{SpecRecord, SpecRecovery};
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_api::SpecPathCc;
use crate::datagram::PathId;
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use crate::recovery::sat_add;
#[cfg(verus_keep_ghost)]
use crate::rec_link::store_link;
use vstd::prelude::*;

verus! {

/// The recovery with the packets in flight that no acknowledgment and no loss was detected for yet. Each `Seq` is indexed
/// by packet number space (`sp`).
pub struct LdState {
    pub v: SpecRecovery,
    /// The packets in flight, in packet number order.
    pub fl: Seq<Seq<SpecRecord>>,
    /// The largest packet number an ACK frame named.
    pub la: Seq<Option<u64>>,
    /// The next packet number.
    pub next: Seq<u64>,
    /// An acknowledged range covered the latest packet in flight, so the next one sent follows an acknowledged one.
    pub mark: Seq<bool>,
    /// The latest send's time.
    pub clock: u64,
}

/// One step of loss recovery. A path is its recovery slot.
pub enum LdAct {
    /// Path `q` joins.
    Path { q: PathId },
    /// Path `q` validated, or replaced by a new one: its controller and RTT estimate start again (RFC 9000 §9.4).
    Reset { q: PathId },
    /// Packet number `n` of space `k` given to a packet.
    Number { k: PacketKind, n: u64 },
    /// The packet in flight `r` sent, on an owed probe or not.
    Sent { k: PacketKind, r: SpecRecord, probe: bool },
    /// An ACK frame named `largest` as its Largest Acknowledged.
    Named { k: PacketKind, largest: u64 },
    /// The ACK range `[lo, hi]` acknowledged packets `[i, j)` of those in flight.
    Acked { k: PacketKind, lo: u64, hi: u64, i: int, j: int },
    /// Path `q`'s RTT estimate took the acknowledged packet `r`'s sample.
    Sample { k: PacketKind, r: SpecRecord, ack_delay: u64, mad: u64, now: u64 },
    /// A packet newly acknowledged reset the PTO backoff.
    Newly { k: PacketKind, now: u64 },
    /// The first `n` packets in flight declared lost, by path `q`'s time threshold, the peer's `max_ack_delay` being `mad`.
    Lost { k: PacketKind, now: u64, q: PathId, n: int, mad: u64 },
    /// The loss time set, by path `q`'s time threshold.
    LossTime { k: PacketKind, q: PathId },
    /// The oldest packet in flight given up for the probe that a PTO owes.
    Evicted { k: PacketKind, mad: u64 },
    /// A record of a detected packet processed: the congestion controller and the bytes in flight take it.
    Pump { mad: u64, now: u64 },
    /// The loss detection timer ran at `t` and no loss time was set.
    Pto { e: LdEnv, t: u64 },
    /// The space's keys discarded.
    Discard { k: PacketKind },
    /// A new burst allowance.
    Burst,
    /// Path `q` marked application limited or not.
    Limited { q: PathId },
    /// Every path but `on` marked application limited.
    Lapse { on: PathId },
}

pub struct LdStep {
    pub act: LdAct,
    pub to: LdState,
}

/// Every step since the first path `first`.
pub struct LdRun {
    pub first: PathId,
    pub steps: Seq<LdStep>,
}

pub open spec fn ld_init(first: PathId) -> LdState {
    LdState {
        v: rec_init(first),
        fl: seq![Seq::empty(), Seq::empty(), Seq::empty()],
        la: seq![None, None, None],
        next: seq![0, 0, 0],
        mark: seq![false, false, false],
        clock: 0,
    }
}

/// `r`, known to follow an acknowledged packet.
pub open spec fn after_acked(r: SpecRecord) -> SpecRecord {
    SpecRecord { acked_before: true, ..r }
}

pub open spec fn first_after_acked(s: Seq<SpecRecord>) -> Seq<SpecRecord> {
    if s.len() == 0 { s } else { s.update(0, after_acked(s[0])) }
}

/// One of the `n` packets after the first had `acked_before`.
pub open spec fn lot_marked(s: Seq<SpecRecord>, n: int) -> bool {
    exists|x: int| 1 <= x < 1 + n && (#[trigger] s[x]).acked_before
}

/// Where in the flight the batch lost by `act` starts: an eviction keeps the oldest.
pub open spec fn lot_lo(act: LdAct) -> int {
    if act is Evicted {
        1
    } else {
        0
    }
}

/// The flight once the `n` packets after its oldest are evicted: an `acked_before` of theirs passes to the packet after them
/// (D10).
#[verifier::opaque]
pub open spec fn evict_recs(s: Seq<SpecRecord>, n: int) -> Seq<SpecRecord> {
    if lot_marked(s, n) {
        s.take(1) + first_after_acked(s.skip(1 + n))
    } else {
        s.take(1) + s.skip(1 + n)
    }
}

/// Packet `x` of the flight left by an eviction is packet `x`, or `x + n`, of the old one, perhaps marked.
pub proof fn lemma_evict_recs(s: Seq<SpecRecord>, n: int)
    requires
        0 <= n,
        s.len() >= n + 2,
    ensures
        evict_recs(s, n).len() == s.len() - n,
        forall|x: int| 0 <= x < s.len() - n ==> {
            let y = if x < 1 { x } else { x + n };
            &&& #[trigger] evict_recs(s, n)[x] == (SpecRecord { acked_before: evict_recs(s, n)[x].acked_before, ..s[y] })
            &&& s[y].acked_before ==> evict_recs(s, n)[x].acked_before
            &&& x == 1 && lot_marked(s, n) ==> evict_recs(s, n)[x].acked_before
        },
{
    reveal(evict_recs);
    let t = evict_recs(s, n);
    assert forall|x: int| 0 <= x < s.len() - n implies {
        let y = if x < 1 { x } else { x + n };
        &&& #[trigger] t[x] == (SpecRecord { acked_before: t[x].acked_before, ..s[y] })
        &&& s[y].acked_before ==> t[x].acked_before
        &&& x == 1 && lot_marked(s, n) ==> t[x].acked_before
    } by {
        if x >= 1 {
            assert(s.skip(1 + n)[x - 1] == s[x + n]);
            if lot_marked(s, n) {
                assert(t[x] == first_after_acked(s.skip(1 + n))[x - 1]);
            }
        }
    }
}

/// Exactly the packets `[i, j)` of `s` are in the range `[lo, hi]`.
pub open spec fn in_range(s: Seq<SpecRecord>, lo: u64, hi: u64, i: int, j: int) -> bool {
    &&& 0 <= i <= j <= s.len()
    &&& forall|x: int| 0 <= x < i ==> (#[trigger] s[x]).pn < lo
    &&& forall|x: int| i <= x < j ==> lo <= (#[trigger] s[x]).pn <= hi
    &&& forall|x: int| j <= x < s.len() ==> (#[trigger] s[x]).pn > hi
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.1
//# A packet is declared lost if it meets all of the following
//# conditions:
/// §6.1: `r`, in flight, is lost at `now`: it was sent before the acknowledged `la`, and 3 packets before it or `delay` ago.
pub open spec fn rfc_lost(r: SpecRecord, la: u64, now: u64, delay: u64) -> bool {
    r.pn < la && (r.pn + 3 <= la || r.time + delay <= now)
}

/// Exactly the first `n` packets of `s` are lost.
pub open spec fn first_lost(s: Seq<SpecRecord>, la: u64, now: u64, delay: u64, n: int) -> bool {
    &&& 0 <= n <= s.len()
    &&& forall|x: int| 0 <= x < n ==> rfc_lost(#[trigger] s[x], la, now, delay)
    &&& forall|x: int| n <= x < s.len() ==> !rfc_lost(#[trigger] s[x], la, now, delay)
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.1.2
//# If packets sent prior to the largest acknowledged packet cannot yet
//# be declared lost, then a timer SHOULD be set for the remaining time.
/// When the oldest packet in flight will be lost, if it was sent before the largest acknowledged.
pub open spec fn rfc_loss_at(s: Seq<SpecRecord>, la: Option<u64>, delay: u64) -> Option<u64> {
    if s.len() > 0 && la is Some && s[0].pn < la->0 {
        Some(sat_add(s[0].time, delay))
    } else {
        None
    }
}

/// `recs`, if any, join the backlog as detected acknowledged or lost.
pub open spec fn detected(v: SpecRecovery, w: SpecRecovery, k: PacketKind, lost: bool, recs: Seq<SpecRecord>, mad: u64) -> bool {
    if recs.len() > 0 { rec_step_push(v, w, k, lost, recs, mad) } else { w == v }
}

/// `r`, of space `k`, is among the packets detected acknowledged.
pub open spec fn acked_in(v: SpecRecovery, k: PacketKind, r: SpecRecord) -> bool {
    exists|i: int, x: int|
        0 <= i < v.backlog.len() && 0 <= x < v.backlog[i].records.len() && !v.backlog[i].lost && v.backlog[i].space == sp(k)
            && #[trigger] v.backlog[i].records[x] == r
}

/// Some space owes a probe.
pub open spec fn probe_owed(v: SpecRecovery) -> bool {
    v.probes_owed[0] > 0 || v.probes_owed[1] > 0 || v.probes_owed[2] > 0
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7
//# An endpoint MUST NOT send a packet if it would cause bytes_in_flight
//# (see Appendix B.2) to be larger than the congestion window, unless
//# the packet is sent on a PTO timer expiration (see Section 6.2) or
//# when entering recovery (see Section 7.3.2).
/// Packet `r` may go out: a PTO owes a probe of its space, or its path's window and burst have room for it (`gate_room`).
pub open spec fn may_send(v: SpecRecovery, k: PacketKind, r: SpecRecord, probe: bool) -> bool {
    if probe { v.probes_owed[sp(k)] > 0 } else { r.size <= gate_room(v, r.path, cc_gated(r.path_datagram, r.frames)) }
}

/// `now`, or the latest send's time `clock` if the caller's clock went back.
pub open spec fn clamped(now: u64, clock: u64) -> u64 {
    if now > clock { now } else { clock }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.4
//# All probe packets sent on a PTO MUST be ack-eliciting.
/// `r` sent: above every number in flight, no earlier than the last, in its path's current epoch. A packet in flight is
/// ack-eliciting here (no packet of only PADDING is ever built), a probe among them. While a PTO owes a probe of the space, `r` is
/// that probe, unless it only validates a path; and while a PTO owes one of another space only, no other packet of data goes out, so what a
/// PTO lets past the window is its probes.
pub open spec fn sent_step(a: LdState, b: LdState, k: PacketKind, r: SpecRecord, probe: bool) -> bool {
    let i = sp(k);
    &&& r.pn + 1 == a.next[i]
    &&& forall|x: int| 0 <= x < a.fl[i].len() ==> (#[trigger] a.fl[i][x]).pn < r.pn
    &&& a.clock <= r.time
    &&& a.v.space_gen[i] == 0
    &&& a.v.cc.contains_key(r.path)
    &&& r.epoch == a.v.cc[r.path].epoch
    &&& r.acked_before == a.mark[i]
    &&& r.ack_eliciting
    &&& may_send(a.v, k, r, probe)
    &&& !probe ==> r.path_datagram || !probe_owed(a.v)
    // A packet sent while its space owes a probe is that probe, unless it only validates a path (RFC 9002 §6.2.4).
    &&& probe == (!r.path_datagram && a.v.probes_owed[i] > 0)
    &&& rec_step_sent(a.v, b.v, k, r.pn, r.time, r.path, r.size, true, probe)
    &&& b == (LdState { v: b.v, fl: a.fl.update(i, a.fl[i].push(r)), mark: a.mark.update(i, false), clock: r.time, ..a })
}

pub open spec fn named_step(a: LdState, b: LdState, k: PacketKind, largest: u64) -> bool {
    let i = sp(k);
    &&& largest < a.next[i]
    &&& b == (LdState {
        la: a.la.update(i, Some(match a.la[i] { Some(l) => if l > largest { l } else { largest }, None => largest })),
        ..a
    })
}

pub open spec fn acked_step(a: LdState, b: LdState, k: PacketKind, lo: u64, hi: u64, i: int, j: int) -> bool {
    let s = a.fl[sp(k)];
    &&& lo <= hi
    // Its frame's Largest Acknowledged came first, and no range is above it.
    &&& a.la[sp(k)] matches Some(l) && hi <= l < a.next[sp(k)]
    &&& in_range(s, lo, hi, i, j)
    &&& detected(a.v, b.v, k, false, s.subrange(i, j), 0)
    &&& b == (LdState {
        v: b.v,
        fl: a.fl.update(sp(k), s.subrange(0, i) + first_after_acked(s.subrange(j, s.len() as int))),
        mark: a.mark.update(sp(k), a.mark[sp(k)] || j == s.len()),
        ..a
    })
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.1
//# *  The packet is unacknowledged, in flight, and was sent prior to an
//#    acknowledged packet.
pub open spec fn lost_step(a: LdState, b: LdState, k: PacketKind, now: u64, q: PathId, n: int, mad: u64) -> bool {
    let s = a.fl[sp(k)];
    &&& a.la[sp(k)] is Some
    &&& a.v.rtt.contains_key(q)
    &&& first_lost(s, a.la[sp(k)]->0, now, loss_delay_spec(a.v.rtt[q]), n)
    &&& detected(a.v, b.v, k, true, s.take(n), mad)
    &&& b == (LdState { v: b.v, fl: a.fl.update(sp(k), s.skip(n)), ..a })
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.4
//# Alternatively, instead of sending an ack-eliciting packet, the sender
//# MAY mark any packets still in flight as lost.
/// How many packets of `k` one eviction gives up: three, one lot, where an ACK frame of `k` came (RFC 9002 §6.1: a packet is
/// lost by time only if one sent after it was acknowledged), else one.
pub open spec fn evict_n(a: LdState, k: PacketKind) -> int {
    if a.la[sp(k)] is Some {
        3
    } else {
        1
    }
}

/// The packets after the oldest given up (`evict_n` of them, one batch) while a PTO owes a probe, and only when the records are
/// nearly all in use: a probe needs room. Not the oldest, which the space's loss time is of (§6.1.2), nor the newest. The
/// controller has taken every packet detected before them.
pub open spec fn evicted_step(a: LdState, b: LdState, k: PacketKind, mad: u64) -> bool {
    let (s, n) = (a.fl[sp(k)], evict_n(a, k));
    &&& s.len() >= n + 2
    &&& !rec_has_backlog(a.v)
    &&& probe_owed(a.v)
    &&& a.v.records_total + 3 > MAX_RECORDS
    &&& rec_step_push(a.v, b.v, k, true, s.subrange(1, 1 + n), mad)
    &&& b == (LdState { v: b.v, fl: a.fl.update(sp(k), evict_recs(s, n)), ..a })
}

/// The loss detection timer ran at `t`: a PTO fires only if it is due and no space has a loss time (§6.2.1). The 1-RTT space has one
/// only once the handshake is complete, when both the others are discarded: a PTO owes two probes at most.
pub open spec fn pto_step(v: SpecRecovery, w: SpecRecovery, e: LdEnv, t: u64) -> bool {
    &&& e.live[2] ==> v.space_gen[0] > 0 && v.space_gen[1] > 0
    &&& rfc_loss_time_and_space(v, e) is None
    &&& rfc_pto_time_and_space(v, e) matches Some(x) && x.0 <= t && w == rec_pto_fired(v, x.1, rfc_probe_spaces(v, e))
}

/// What step `act` may do to the recovery alone, for the acts that move no packet.
pub open spec fn rec_act(v: SpecRecovery, w: SpecRecovery, a: LdState, act: LdAct) -> bool {
    match act {
        LdAct::Path { q } => !v.cc.contains_key(q) && rec_step_add_path(v, w, q),
        LdAct::Reset { q } => v.cc.contains_key(q) && rec_step_validated(v, w, q),
        LdAct::Sample { k, r, ack_delay, mad, now } => {
            &&& acked_in(v, k, r)
            &&& v.cc.contains_key(r.path) && r.epoch == v.cc[r.path].epoch
            &&& a.clock <= now
            &&& rec_step_sample(v, w, k, r.path, sub0(now, r.time), ack_delay, mad, now)
        },
        LdAct::Newly { k, now } => rec_step_newly(v, w, k, now),
        LdAct::LossTime { k, q } => {
            &&& v.rtt.contains_key(q)
            &&& rec_step_loss_time(v, w, k, rfc_loss_at(a.fl[sp(k)], a.la[sp(k)], loss_delay_spec(v.rtt[q])))
        },
        LdAct::Pump { mad, now } => now == a.clock && rec_step_pump(v, w, mad, now),
        LdAct::Pto { e, t } => pto_step(v, w, e, t),
        LdAct::Burst => rec_step_burst_reset(v, w),
        LdAct::Limited { q } => v.cc.contains_key(q) && rec_step_app_limited(v, w, q, under_used(v, q)),
        LdAct::Lapse { on } => rec_step_lapse(v, w, on),
        _ => false,
    }
}

/// From `a`, step `act` as RFC 9002 allows it leads to `b`.
pub open spec fn ld_step(a: LdState, act: LdAct, b: LdState) -> bool {
    match act {
        //= https://www.rfc-editor.org/rfc/rfc9000#section-12.3
        //# The packet number is an integer in the range 0 to 2^62-1.
        LdAct::Number { k, n } => a.next[sp(k)] <= n < crate::codes::PN_MAX && b == (LdState { next: a.next.update(sp(k), (n + 1) as u64), ..a }),
        LdAct::Sent { k, r, probe } => sent_step(a, b, k, r, probe),
        LdAct::Named { k, largest } => named_step(a, b, k, largest),
        LdAct::Acked { k, lo, hi, i, j } => acked_step(a, b, k, lo, hi, i, j),
        LdAct::Lost { k, now, q, n, mad } => lost_step(a, b, k, now, q, n, mad),
        LdAct::Evicted { k, mad } => evicted_step(a, b, k, mad),
        LdAct::Discard { k } => {
            &&& a.v.space_gen[sp(k)] == 0
            &&& rec_step_discard(a.v, b.v, k, a.fl[sp(k)].len())
            &&& b == (LdState { v: b.v, fl: a.fl.update(sp(k), Seq::empty()), ..a })
        },
        _ => rec_act(a.v, b.v, a, act) && b == (LdState { v: b.v, ..a }),
    }
}

impl LdRun {
    /// The state after `i` steps.
    pub open spec fn at(&self, i: int) -> LdState {
        if i <= 0 { ld_init(self.first) } else { self.steps[i - 1].to }
    }

    pub open spec fn now_state(&self) -> LdState {
        self.at(self.steps.len() as int)
    }

    pub open spec fn then(&self, act: LdAct, to: LdState) -> LdRun {
        LdRun { steps: self.steps.push(LdStep { act, to }), ..*self }
    }

    /// `self` went on from `o`: no step it took is lost or changed.
    #[verifier::opaque]
    pub open spec fn grew(&self, o: LdRun) -> bool {
        self.first == o.first && o.steps.is_prefix_of(self.steps)
    }

    /// The steps since `o`.
    pub open spec fn since(&self, o: LdRun) -> Seq<LdStep> {
        self.steps.skip(o.steps.len() as int)
    }
}

/// After `act`: space `k`'s last number given is of a packet not in flight yet, and no ACK frame of `k` was read since (`was`: before
/// it). So no ACK frame read before a packet left has its number.
pub open spec fn numbered_by(act: LdAct, k: PacketKind, was: bool) -> bool {
    match act {
        LdAct::Number { k: k2, .. } => was || sp(k2) == sp(k),
        LdAct::Sent { k: k2, .. } => was && sp(k2) != sp(k),
        LdAct::Named { k: k2, .. } => was && sp(k2) != sp(k),
        _ => was,
    }
}

/// After `act`: the latest ACK frame of space `k` newly acknowledged a packet in flight, and no loss pass came since (`was`: before it).
pub open spec fn newly_by(act: LdAct, k: PacketKind, was: bool) -> bool {
    match act {
        LdAct::Named { k: k2, .. } => was && sp(k2) != sp(k),
        LdAct::Acked { k: k2, i, j, .. } => was || sp(k2) == sp(k) && i < j,
        LdAct::Lost { .. } => false,
        _ => was,
    }
}

#[verifier::opaque]
pub open spec fn numbered(s: Seq<LdStep>, k: PacketKind) -> bool
    decreases s.len(),
{
    s.len() > 0 && numbered_by(s.last().act, k, numbered(s.drop_last(), k))
}

#[verifier::opaque]
pub open spec fn newly(s: Seq<LdStep>, k: PacketKind) -> bool
    decreases s.len(),
{
    s.len() > 0 && newly_by(s.last().act, k, newly(s.drop_last(), k))
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.3
//# A QUIC endpoint MUST NOT reuse a packet number within the same packet
//# number space in one connection.
/// What `act` needs of the steps `s` before it: a packet goes out under a number no packet had; the PTO backoff is reset for an ACK
/// that newly acknowledged a packet (RFC 9002 A.7); packets are declared lost by such an ACK, or once their space's loss time is
/// reached (A.9); and a loss time is set by the loss pass before it, or put off.
pub open spec fn ready(s: Seq<LdStep>, act: LdAct) -> bool {
    match act {
        LdAct::Sent { k, .. } => numbered(s, k),
        LdAct::Newly { k, .. } => newly(s, k),
        LdAct::Lost { k, now, .. } => newly(s, k) || s.len() > 0 && loss_due(s.last().to, k, now),
        LdAct::LossTime { k, q } => s.len() > 0 && (put_off(s.last().to, k, q) || (s.last().act matches LdAct::Lost { k: k2, q: q2, .. } && k2 == k && q2 == q)),
        _ => true,
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#appendix-A.9
//# OnLossDetectionTimeout():
//#   earliest_loss_time, pn_space = GetLossTimeAndSpace()
//#   if (earliest_loss_time != 0):
//#     // Time threshold loss Detection
//#     lost_packets = DetectAndRemoveLostPackets(pn_space)
/// Space `k`'s loss time is reached at `now`.
pub open spec fn loss_due(s: LdState, k: PacketKind, now: u64) -> bool {
    s.v.loss_time[sp(k)] matches Some(x) && x <= now && x < u64::MAX
}

/// Space `k` has a loss time, and the one its oldest packet has now by path `q`, if any, is no earlier.
pub open spec fn put_off(s: LdState, k: PacketKind, q: PathId) -> bool {
    s.v.loss_time[sp(k)] matches Some(was) && (rfc_loss_at(s.fl[sp(k)], s.la[sp(k)], loss_delay_spec(s.v.rtt[q])) matches Some(x) ==> was <= x)
}

/// The recovery's counters are of the packets in flight and of those detected and not processed yet: a path's bytes in
/// flight are their bytes.
#[verifier::opaque]
pub open spec fn ld_fit(s: LdState) -> bool {
    &&& rec_inv(s.v)
    &&& forall|k: PacketKind| store_link(s.v, k, #[trigger] s.fl[sp(k)])
}

/// What `act` sent in flight.
pub open spec fn act_sent(act: LdAct) -> Seq<(PacketKind, SpecRecord)> {
    match act {
        LdAct::Sent { k, r, .. } => seq![(k, r)],
        _ => Seq::empty(),
    }
}

/// Every packet the steps `s` sent in flight, in order.
#[verifier::opaque]
pub open spec fn sents(s: Seq<LdStep>) -> Seq<(PacketKind, SpecRecord)>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        sents(s.drop_last()) + act_sent(s.last().act)
    }
}

/// `act`'s step moves both facts as it says.
pub proof fn lemma_facts_then(r: LdRun, act: LdAct, to: LdState)
    ensures
        forall|k: PacketKind| #[trigger] numbered(r.then(act, to).steps, k) == numbered_by(act, k, numbered(r.steps, k)),
        forall|k: PacketKind| #[trigger] newly(r.then(act, to).steps, k) == newly_by(act, k, newly(r.steps, k)),
        sents(r.then(act, to).steps) == sents(r.steps) + act_sent(act),
{
    reveal_with_fuel(sents, 2);
    reveal_with_fuel(numbered, 2);
    reveal_with_fuel(newly, 2);
    assert(r.then(act, to).steps.drop_last() =~= r.steps);
}

/// Every step of the run is one RFC 9002 allows from the state the steps before it left.
#[verifier::opaque]
pub open spec fn ld_ok(r: LdRun) -> bool {
    forall|i: int| 0 <= i < r.steps.len() ==> ready(r.steps.take(i), (#[trigger] r.steps[i]).act) && ld_step(r.at(i), r.steps[i].act, r.steps[i].to)
        && ld_fit(r.steps[i].to)
}

/// What makes the recovery take steps.
pub enum LdCause {
    /// The loss detection timer, due at `t` (RFC 9002 A.9), with what it reads (`e`).
    Timer { e: LdEnv, t: u64 },
    /// The ACK frame `a` of space `k` processed at `now`, path `q` active, the peer's `mad` (A.7).
    Ack { k: PacketKind, a: SpecAck, now: u64, q: PathId, mad: u64 },
}

/// `act` is one that `c` may cause; an ACK frame's own first step, `Named`, is not among them (`ld_heard::ld_ack`).
pub open spec fn caused(c: LdCause, act: LdAct) -> bool {
    match c {
        //= https://www.rfc-editor.org/rfc/rfc9002#section-6.2
        //# A PTO timer expiration event does not indicate packet loss and MUST
        //# NOT cause prior unacknowledged packets to be marked as lost.
        LdCause::Timer { e, t } => match act {
            LdAct::Burst => true,
            LdAct::Lost { k, now, q, n, mad } => now == t && q == e.active && mad == e.mad,
            LdAct::LossTime { k, q } => q == e.active,
            LdAct::Pto { e: e2, t: t2 } => e2 == e && t2 == t,
            _ => false,
        },
        LdCause::Ack { k, a, now, q, mad } => match act {
            LdAct::Acked { k: k2, lo, hi, i, j } => k2 == k && forall|p: u64| lo <= p <= hi ==> #[trigger] crate::ack::ack_contains(a, p),
            LdAct::Sample { k: k2, r, ack_delay, mad: m2, now: t } => k2 == k && r.pn == a.largest && r.ack_eliciting && m2 == mad && t == now,
            LdAct::Newly { k: k2, now: t } => k2 == k && t == now,
            LdAct::Lost { k: k2, now: t, q: q2, n, mad: m2 } => k2 == k && t == now && q2 == q && m2 == mad,
            LdAct::LossTime { k: k2, q: q2 } => k2 == k && q2 == q,
            _ => false,
        },
    }
}

/// Every step of `n` is one RFC 9002 allows, if all of `o`'s are.
pub open spec fn ok_kept(o: LdRun, n: LdRun) -> bool {
    ld_ok(o) ==> ld_ok(n)
}

/// The run went on from `o` to `n`, by steps that `c` causes and no other.
#[verifier::opaque]
pub open spec fn ld_by(o: LdRun, n: LdRun, c: LdCause) -> bool {
    &&& n.grew(o)
    &&& ok_kept(o, n)
    &&& forall|i: int| o.steps.len() <= i < n.steps.len() ==> caused(c, (#[trigger] n.steps[i]).act)
    &&& timed_anew(n, o.steps.len() as int)
}

/// Each loss pass of `n` from the `i`th step on is followed by its space's new loss time.
#[verifier::opaque]
pub open spec fn timed_anew(n: LdRun, i: int) -> bool {
    forall|v: int| i <= v < n.steps.len() ==> timed_at(n, #[trigger] n.steps[v].act, v + 1)
}

/// If `act` is a loss pass, step `v` sets its space's loss time.
pub open spec fn timed_at(n: LdRun, act: LdAct, v: int) -> bool {
    act matches LdAct::Lost { k, q, .. } ==> v < n.steps.len() && n.steps[v].act == LdAct::LossTime { k, q }
}

/// Steps without a loss pass.
pub proof fn lemma_timed_none(n: LdRun, i: int)
    requires
        forall|v: int| i <= v < n.steps.len() ==> !((#[trigger] n.steps[v]).act is Lost),
    ensures
        timed_anew(n, i),
{
    reveal(timed_anew);
}

/// Two parts of a history.
pub proof fn lemma_anew_on(m: LdRun, n: LdRun, i: int)
    requires
        n.grew(m),
        0 <= i,
        timed_anew(m, i),
        timed_anew(n, m.steps.len() as int),
    ensures
        timed_anew(n, i),
{
    reveal(timed_anew);
    reveal(LdRun::grew);
    assert forall|v: int| 0 <= v < m.steps.len() implies n.steps[v] == #[trigger] m.steps[v] by {
        assert(n.steps.subrange(0, m.steps.len() as int)[v] == m.steps[v]);
    }
    assert forall|v: int| i <= v < n.steps.len() implies timed_at(n, #[trigger] n.steps[v].act, v + 1) by {
        if v < m.steps.len() {
            assert(timed_at(m, m.steps[v].act, v + 1));
            if v + 1 < m.steps.len() {
                assert(n.steps[v + 1] == m.steps[v + 1]);
            }
        }
    }
}

/// A loss pass and the loss time it leaves: two steps of `c`.
pub proof fn lemma_by_pass(o: LdRun, act: LdAct, a: LdState, act2: LdAct, b: LdState, c: LdCause)
    requires
        act matches LdAct::Lost { k, q, .. } && act2 == (LdAct::LossTime { k, q }),
        caused(c, act),
        caused(c, act2),
        ok_kept(o, o.then(act, a)),
        ok_kept(o.then(act, a), o.then(act, a).then(act2, b)),
    ensures
        ld_by(o, o.then(act, a).then(act2, b), c),
{
    reveal(ld_by);
    reveal(LdRun::grew);
    let n = o.then(act, a).then(act2, b);
    let l = o.steps.len() as int;
    assert(n.steps.subrange(0, l) =~= o.steps);
    assert(n.steps[l].act == act && n.steps[l + 1].act == act2);
    assert(timed_anew(n, l)) by {
        reveal(timed_anew);
    }
}

pub broadcast proof fn lemma_by_refl(o: LdRun, c: LdCause)
    ensures
        #[trigger] ld_by(o, o, c),
{
    reveal(ld_by);
    reveal(LdRun::grew);
    assert(o.steps.subrange(0, o.steps.len() as int) =~= o.steps);
    lemma_timed_none(o, o.steps.len() as int);
}

pub proof fn lemma_by_then(o: LdRun, n: LdRun, act: LdAct, to: LdState, c: LdCause)
    requires
        ld_by(o, n, c),
        caused(c, act),
        !(act is Lost),
        ok_kept(n, n.then(act, to)),
    ensures
        ld_by(o, n.then(act, to), c),
{
    reveal(ld_by);
    reveal(LdRun::grew);
    let m = n.then(act, to);
    assert(m.steps.subrange(0, n.steps.len() as int) =~= n.steps);
    lemma_grew_trans(o, n, m);
    lemma_timed_none(m, n.steps.len() as int);
    lemma_anew_on(n, m, o.steps.len() as int);
    assert forall|i: int| o.steps.len() <= i < m.steps.len() implies caused(c, (#[trigger] m.steps[i]).act) by {
        if i < n.steps.len() {
            assert(m.steps[i] == n.steps[i]);
        }
    }
}

pub proof fn lemma_by_trans(o: LdRun, m: LdRun, n: LdRun, c: LdCause)
    requires
        ld_by(o, m, c),
        ld_by(m, n, c),
    ensures
        ld_by(o, n, c),
{
    reveal(ld_by);
    reveal(LdRun::grew);
    lemma_anew_on(m, n, o.steps.len() as int);
    lemma_grew_trans(o, m, n);
    assert forall|i: int| o.steps.len() <= i < n.steps.len() implies caused(c, (#[trigger] n.steps[i]).act) by {
        if i < m.steps.len() {
            assert(n.steps.subrange(0, m.steps.len() as int)[i] == m.steps[i]);
        }
    }
}

/// Nothing in flight, nothing counted.
pub proof fn lemma_ld_init_fit(first: PathId)
    ensures
        ld_fit(ld_init(first)),
{
    reveal(ld_fit);
    crate::api::recovery_inv::lemma_init_acct(first);
}

pub proof fn lemma_ld_init(first: PathId)
    ensures
        ld_ok(LdRun { first, steps: Seq::empty() }),
        (LdRun { first, steps: Seq::empty() }).now_state() == ld_init(first),
{
    reveal(ld_ok);
}

/// The last step of a run that is one RFC 9002 allows.
pub proof fn lemma_ld_last(r: LdRun, act: LdAct, to: LdState)
    requires
        ld_ok(r.then(act, to)),
    ensures
        ld_step(r.now_state(), act, to),
{
    reveal(ld_ok);
    let (n, j) = (r.then(act, to), r.steps.len() as int);
    assert(n.steps[j] == LdStep { act, to });
    assert(n.at(j) == r.now_state()) by {
        if j > 0 {
            assert(n.steps[j - 1] == r.steps[j - 1]);
        }
    }
    assert(ld_step(n.at(j), n.steps[j].act, n.steps[j].to));
}

pub proof fn lemma_ld_then(r: LdRun, act: LdAct, to: LdState)
    requires
        ld_ok(r),
        ready(r.steps, act),
        ld_step(r.now_state(), act, to),
        ld_fit(to),
    ensures
        ld_ok(r.then(act, to)),
        r.then(act, to).now_state() == to,
        r.then(act, to).grew(r),
{
    reveal(ld_ok);
    reveal(LdRun::grew);
    let n = r.then(act, to);
    assert forall|i: int| 0 <= i < n.steps.len() implies ready(n.steps.take(i), (#[trigger] n.steps[i]).act) && ld_step(n.at(i), n.steps[i].act, n.steps[i].to)
        && ld_fit(n.steps[i].to) by {
        assert(n.at(i) == r.at(i));
        assert(n.steps.take(i) =~= r.steps.take(i));
        if i < r.steps.len() {
            assert(n.steps[i] == r.steps[i]);
        } else {
            assert(r.steps.take(i) =~= r.steps);
        }
    }
    assert(n.steps.subrange(0, r.steps.len() as int) =~= r.steps);
}

pub broadcast proof fn lemma_grew_refl(a: LdRun)
    ensures
        #[trigger] a.grew(a),
{
    reveal(LdRun::grew);
    assert(a.steps.subrange(0, a.steps.len() as int) =~= a.steps);
}

/// The steps of a poll for a datagram to send: numbers, packets sent, and room made for a probe
/// (a packet given up, and the pump's step, by the peer's `mad`, that frees its record).
pub open spec fn send_act(act: LdAct, mad: u64) -> bool {
    act is Number || act is Sent || (act matches LdAct::Evicted { mad: m, .. } && m == mad) || act is LossTime || (act matches LdAct::Pump { mad: m, .. } && m == mad)
}

/// Those of the packets themselves.
pub open spec fn dry_act(act: LdAct) -> bool {
    act is Number || act is Sent
}

/// The packets' own, a packet given up, and the loss time set anew after it: nothing is reported.
pub open spec fn mute_act(act: LdAct) -> bool {
    dry_act(act) || act is Evicted || act is LossTime
}

/// Those that make room for a probe, and set the loss time anew once they did.
pub open spec fn room_act(act: LdAct, mad: u64) -> bool {
    (act matches LdAct::Evicted { mad: m, .. } && m == mad) || act is LossTime || (act matches LdAct::Pump { mad: m, .. } && m == mad)
}

/// Every other call's: it numbers, sends and gives up no packet.
pub open spec fn quiet_act(act: LdAct) -> bool {
    !(act is Number || act is Sent || act is Evicted)
}

/// The run went on from `o` to `n` by a poll's steps, `mad` the peer's `max_ack_delay`.
#[verifier::opaque]
pub open spec fn ld_sent(o: LdRun, n: LdRun, mad: u64) -> bool {
    &&& n.grew(o)
    &&& ok_kept(o, n)
    &&& forall|i: int| o.steps.len() <= i < n.steps.len() ==> send_act((#[trigger] n.steps[i]).act, mad)
}

/// ... by the steps that make room.
#[verifier::opaque]
pub open spec fn ld_making(o: LdRun, n: LdRun, mad: u64) -> bool {
    &&& n.grew(o)
    &&& ok_kept(o, n)
    &&& forall|i: int| o.steps.len() <= i < n.steps.len() ==> room_act((#[trigger] n.steps[i]).act, mad)
    &&& room_scarce(n, o.steps.len() as int)
}

/// ... and the controller has taken each packet given up.
#[verifier::opaque]
pub open spec fn ld_room(o: LdRun, n: LdRun, mad: u64) -> bool {
    ld_making(o, n, mad) && paid(n, o.steps.len() as int)
}

/// The controller takes the packet that step `v` gave up next, once the loss time is set anew if it is.
pub open spec fn paid_at(n: LdRun, v: int) -> bool {
    ||| v + 1 < n.steps.len() && n.steps[v + 1].act is Pump
    ||| v + 2 < n.steps.len() && n.steps[v + 1].act is LossTime && n.steps[v + 2].act is Pump
}

/// So it is of each step of `n` from the `i`th on that gives one up.
#[verifier::opaque]
pub open spec fn paid(n: LdRun, i: int) -> bool {
    forall|v: int| i <= v < n.steps.len() && (#[trigger] n.steps[v]).act is Evicted ==> paid_at(n, v)
}

/// From `o` to `n` one packet was given up, and the loss time set anew or not.
pub open spec fn gave_up(o: LdRun, n: LdRun) -> bool {
    let i = o.steps.len() as int;
    &&& i < n.steps.len() <= i + 2
    &&& n.steps[i].act is Evicted
    &&& n.steps.len() == i + 2 ==> n.steps[i + 1].act is LossTime
}

/// The controller then takes it.
pub proof fn lemma_paid(o: LdRun, m: LdRun, n: LdRun, act: LdAct, mad: u64)
    requires
        ld_making(o, m, mad),
        ld_making(m, n, mad),
        gave_up(o, m),
        act is Pump,
        n.steps.len() == m.steps.len() + 1,
        n.steps.last().act == act,
    ensures
        ld_room(o, n, mad),
{
    lemma_making_chain(o, m, n, mad);
    reveal(ld_room);
    reveal(paid);
    let i = o.steps.len() as int;
    assert(n.steps[i] == m.steps[i] && (m.steps.len() == i + 2 ==> n.steps[i + 1] == m.steps[i + 1])) by {
        reveal(ld_making);
        reveal(LdRun::grew);
        assert(n.steps.subrange(0, m.steps.len() as int)[i] == m.steps[i]);
        if m.steps.len() == i + 2 {
            assert(n.steps.subrange(0, m.steps.len() as int)[i + 1] == m.steps[i + 1]);
        }
    }
    assert forall|v: int| i <= v < n.steps.len() && (#[trigger] n.steps[v]).act is Evicted implies paid_at(n, v) by {
        assert(v == i);
    }
}

/// Steps that give up nothing are none that owe.
pub proof fn lemma_paid_none(n: LdRun, i: int)
    requires
        forall|v: int| i <= v < n.steps.len() ==> !((#[trigger] n.steps[v]).act is Evicted),
    ensures
        paid(n, i),
{
    reveal(paid);
}

/// Two parts of a history.
pub proof fn lemma_paid_on(m: LdRun, n: LdRun, i: int)
    requires
        n.grew(m),
        0 <= i,
        paid(m, i),
        paid(n, m.steps.len() as int),
    ensures
        paid(n, i),
{
    reveal(paid);
    reveal(LdRun::grew);
    assert forall|v: int| 0 <= v < m.steps.len() implies n.steps[v] == #[trigger] m.steps[v] by {
        assert(n.steps.subrange(0, m.steps.len() as int)[v] == m.steps[v]);
    }
    assert forall|v: int| i <= v < n.steps.len() && (#[trigger] n.steps[v]).act is Evicted implies paid_at(n, v) by {
        if v < m.steps.len() {
            assert(m.steps[v].act is Evicted);
            assert(paid_at(m, v));
            if v + 1 < m.steps.len() {
                assert(n.steps[v + 1] == m.steps[v + 1]);
            }
            if v + 2 < m.steps.len() {
                assert(n.steps[v + 2] == m.steps[v + 2]);
            }
        }
    }
}

/// Such a step, by any `mad`.
pub open spec fn makes_room(act: LdAct) -> bool {
    act is Evicted || act is Pump
}

/// Recovery holds so many records that a datagram's three packets might not fit.
pub open spec fn crowded(s: LdState) -> bool {
    s.v.records_total + 3 > MAX_RECORDS
}

/// A packet is given up only where recovery is `crowded`. The pump takes a lot of three given up one record a step, so at most two
/// records below that.
pub open spec fn scarce(act: LdAct, s: LdState) -> bool {
    &&& act is Evicted ==> crowded(s)
    &&& act is Pump ==> s.v.records_total + 5 > MAX_RECORDS
}

/// From step `i` of `n` on, room is made only where it is scarce, so past what data may take (`N_DATA`).
pub open spec fn room_scarce(n: LdRun, i: int) -> bool {
    forall|v: int| i <= v < n.steps.len() && makes_room((#[trigger] n.steps[v]).act) ==> scarce(n.steps[v].act, n.at(v))
}

/// From step `i` of `n` on, no packet is given up, and no record freed, once a packet was sent.
pub open spec fn room_first(n: LdRun, i: int) -> bool {
    forall|u: int, v: int| i <= u < v < n.steps.len() && (#[trigger] n.steps[u]).act is Sent ==> !makes_room((#[trigger] n.steps[v]).act)
}

/// The run went on from `o` to `n` by a poll's steps, room for a probe made first, and, if it sent nothing (`none`), last the mark of the
/// window's use (RFC 9002 §7.8).
#[verifier::opaque]
pub open spec fn ld_polled(o: LdRun, n: LdRun, mad: u64, none: bool) -> bool {
    &&& n.grew(o)
    &&& ok_kept(o, n)
    &&& forall|i: int| o.steps.len() <= i < n.steps.len() ==> send_act((#[trigger] n.steps[i]).act, mad) || none && (n.steps[i].act is Lapse
        || n.steps[i].act is Limited && i == n.steps.len() - 1)
    &&& room_first(n, o.steps.len() as int)
    &&& room_scarce(n, o.steps.len() as int)
    // RFC 9002 §6.2.4: so a packet is given up only to make room, before the poll sends any.
    &&& forall|i: int| o.steps.len() <= i < n.steps.len() && (#[trigger] n.steps[i]).act is Evicted ==> sents(n.steps.take(i)) == sents(o.steps)
    &&& paid(n, o.steps.len() as int)
    // ... and a poll that gave one up sends a datagram: the probe it made room for goes.
    &&& none ==> unevicted(n, o.steps.len() as int)
}

/// No step of `n` from the `i`th on gives a packet up.
#[verifier::opaque]
pub open spec fn unevicted(n: LdRun, i: int) -> bool {
    forall|v: int| i <= v < n.steps.len() ==> !((#[trigger] n.steps[v]).act is Evicted)
}

/// Packets built from `o` on give none up, nor does the mark that may follow.
proof fn lemma_dry_unevicted(o: LdRun, m: LdRun, n: LdRun)
    requires
        ld_dry(o, m),
        m == n || ld_marked(m, n),
    ensures
        unevicted(n, o.steps.len() as int),
{
    reveal(ld_dry);
    reveal(ld_marked);
    reveal(unevicted);
    reveal(LdRun::grew);
    assert forall|v: int| o.steps.len() <= v < n.steps.len() implies !((#[trigger] n.steps[v]).act is Evicted) by {
        if v < m.steps.len() {
            assert(n.steps.subrange(0, m.steps.len() as int)[v] == m.steps[v]);
            assert(dry_act(m.steps[v].act));
        }
    }
}

/// Where no room is made once a packet was sent, a packet given up is so before any is.
proof fn lemma_first_evicts(o: LdRun, n: LdRun)
    requires
        n.grew(o),
        room_first(n, o.steps.len() as int),
    ensures
        forall|i: int| o.steps.len() <= i < n.steps.len() && (#[trigger] n.steps[i]).act is Evicted ==> sents(n.steps.take(i)) == sents(o.steps),
{
    assert forall|i: int| o.steps.len() <= i < n.steps.len() && (#[trigger] n.steps[i]).act is Evicted implies sents(n.steps.take(i)) == sents(o.steps) by {
        assert forall|u: int| o.steps.len() <= u < i implies !((#[trigger] n.steps[u]).act is Sent) by {
            assert(makes_room(n.steps[i].act));
        }
        super::ld_owed::lemma_sents_still(o, n, i);
    }
}

/// The mark alone, if anything.
#[verifier::opaque]
pub open spec fn ld_marked(o: LdRun, n: LdRun) -> bool {
    &&& n.grew(o)
    &&& ok_kept(o, n)
    &&& forall|i: int| o.steps.len() <= i < n.steps.len() ==> (#[trigger] n.steps[i]).act is Lapse || n.steps[i].act is Limited && i
        == n.steps.len() - 1
}

/// The other paths' marks, then the mark.
pub proof fn lemma_marked_lapsed(o: LdRun, m: LdRun, n: LdRun, on: PathId, to: LdState)
    requires
        m == o.then(LdAct::Lapse { on }, to),
        ok_kept(o, m),
        ld_marked(m, n),
    ensures
        ld_marked(o, n),
{
    reveal(ld_marked);
    reveal(LdRun::grew);
    assert(m.grew(o)) by {
        assert(m.steps.subrange(0, o.steps.len() as int) =~= o.steps);
    }
    lemma_grew_trans(o, m, n);
    assert forall|i: int| o.steps.len() <= i < n.steps.len() implies (#[trigger] n.steps[i]).act is Lapse || n.steps[i].act is Limited && i
        == n.steps.len() - 1 by {
        if i < m.steps.len() {
            assert(n.steps.subrange(0, m.steps.len() as int)[i] == m.steps[i]);
        }
    }
}

pub proof fn lemma_marked_refl(o: LdRun)
    ensures
        ld_marked(o, o),
{
    reveal(ld_marked);
    lemma_grew_refl(o);
}

/// A poll that sent a datagram marks nothing.
pub proof fn lemma_polled_some(o: LdRun, m: LdRun, n: LdRun, mad: u64, none: bool)
    requires
        none ==> m == o,
        ld_room(o, m, mad),
        ld_dry(m, n),
    ensures
        ld_polled(o, n, mad, none),
{
    lemma_room_dry(o, m, n, mad);
    if none {
        lemma_dry_unevicted(o, n, n);
    }
    reveal(ld_sent);
    reveal(ld_polled);
    assert(n.grew(o)) by {
        reveal(ld_sent);
    }
    lemma_first_evicts(o, n);
}

/// Room made, then packets built.
proof fn lemma_room_dry(o: LdRun, m: LdRun, n: LdRun, mad: u64)
    requires
        ld_room(o, m, mad),
        ld_dry(m, n),
    ensures
        ld_sent(o, n, mad),
        room_first(n, o.steps.len() as int),
        room_scarce(n, o.steps.len() as int),
        paid(n, o.steps.len() as int),
{
    reveal(ld_room);
    reveal(ld_making);
    reveal(ld_dry);
    reveal(ld_sent);
    lemma_paid_none(n, m.steps.len() as int);
    lemma_paid_on(m, n, o.steps.len() as int);
    lemma_grew_trans(o, m, n);
    reveal(LdRun::grew);
    assert forall|i: int| o.steps.len() <= i < m.steps.len() implies (#[trigger] n.steps[i]) == m.steps[i] by {
        assert(n.steps.subrange(0, m.steps.len() as int)[i] == m.steps[i]);
    }
    assert forall|v: int| o.steps.len() <= v < n.steps.len() && makes_room((#[trigger] n.steps[v]).act) implies scarce(n.steps[v].act, n.at(v)) by {
        assert(v < m.steps.len());
        assert(n.steps[v] == m.steps[v] && n.at(v) == m.at(v));
    }
}

/// ... and one that did not marks last.
proof fn lemma_paid_marked(m: LdRun, n: LdRun, i: int)
    requires
        ld_marked(m, n),
        0 <= i,
        paid(m, i),
    ensures
        paid(n, i),
{
    reveal(ld_marked);
    lemma_paid_none(n, m.steps.len() as int);
    lemma_paid_on(m, n, i);
}

pub proof fn lemma_polled_none(o: LdRun, b: LdRun, m: LdRun, n: LdRun, mad: u64)
    requires
        // no room made: a poll that sends nothing gives nothing up
        b == o,
        ld_room(o, b, mad),
        ld_dry(b, m),
        ld_marked(m, n),
    ensures
        ld_polled(o, n, mad, true),
{
    lemma_room_dry(o, b, m, mad);
    lemma_dry_unevicted(o, m, n);
    assert(paid(n, o.steps.len() as int)) by {
        lemma_paid_marked(m, n, o.steps.len() as int);
    }
    reveal(ld_sent);
    reveal(ld_marked);
    reveal(ld_polled);
    reveal(LdRun::grew);
    lemma_grew_trans(o, m, n);
    assert forall|i: int| o.steps.len() <= i < n.steps.len() implies send_act((#[trigger] n.steps[i]).act, mad) || n.steps[i].act is Lapse || n.steps[i].act is Limited && i
        == n.steps.len() - 1 by {
        if i < m.steps.len() {
            assert(n.steps.subrange(0, m.steps.len() as int)[i] == m.steps[i]);
        }
    }
    assert forall|i: int| 0 <= i < m.steps.len() implies (#[trigger] n.steps[i]) == m.steps[i] by {
        assert(n.steps.subrange(0, m.steps.len() as int)[i] == m.steps[i]);
    }
    assert forall|v: int| o.steps.len() <= v < n.steps.len() && makes_room((#[trigger] n.steps[v]).act) implies scarce(n.steps[v].act, n.at(v)) by {
        assert(v < m.steps.len());
        assert(n.at(v) == m.at(v));
    }
    lemma_first_evicts(o, n);
}

/// `ld_sent` with no room made among them.
#[verifier::opaque]
pub open spec fn ld_dry(o: LdRun, n: LdRun) -> bool {
    &&& n.grew(o)
    &&& ok_kept(o, n)
    &&& forall|i: int| o.steps.len() <= i < n.steps.len() ==> dry_act((#[trigger] n.steps[i]).act)
}

/// ... or with packets given up and the loss time set anew, but no pump's step among them, so nothing reported.
#[verifier::opaque]
pub open spec fn ld_unloaded(o: LdRun, n: LdRun) -> bool {
    &&& n.grew(o)
    &&& ok_kept(o, n)
    &&& forall|i: int| o.steps.len() <= i < n.steps.len() ==> mute_act((#[trigger] n.steps[i]).act)
}

/// Nothing was reported from `o` to `n`.
pub open spec fn ld_mute(o: LdRun, n: LdRun) -> bool {
    ld_dry(o, n) || ld_unloaded(o, n)
}

/// The run went on from `o` to `n` and no packet was sent.
#[verifier::opaque]
pub open spec fn ld_quiet(o: LdRun, n: LdRun) -> bool {
    &&& n.grew(o)
    &&& ok_kept(o, n)
    &&& forall|i: int| o.steps.len() <= i < n.steps.len() ==> quiet_act((#[trigger] n.steps[i]).act)
}

/// Both hold of a step that is one of theirs.
pub proof fn lemma_kind_then(o: LdRun, act: LdAct, to: LdState)
    requires
        ok_kept(o, o.then(act, to)),
    ensures
        forall|mad: u64| send_act(act, mad) ==> #[trigger] ld_sent(o, o.then(act, to), mad),
        forall|mad: u64| room_act(act, mad) && (makes_room(act) ==> scarce(act, o.now_state())) ==> #[trigger] ld_making(o, o.then(act, to), mad),
        forall|mad: u64| room_act(act, mad) && !(act is Evicted) && (makes_room(act) ==> scarce(act, o.now_state())) ==> #[trigger] ld_room(o, o.then(act, to), mad),
        dry_act(act) ==> ld_dry(o, o.then(act, to)),
        mute_act(act) ==> ld_unloaded(o, o.then(act, to)),
        quiet_act(act) ==> ld_quiet(o, o.then(act, to)),
        act is Limited || act is Lapse ==> ld_marked(o, o.then(act, to)),
{
    reveal(ld_sent);
    reveal(ld_room);
    reveal(ld_making);
    reveal(paid);
    reveal(ld_marked);
    reveal(ld_dry);
    reveal(ld_unloaded);
    reveal(ld_quiet);
    reveal(LdRun::grew);
    assert(o.then(act, to).steps.subrange(0, o.steps.len() as int) =~= o.steps);
}

pub broadcast proof fn lemma_sent_refl(o: LdRun, mad: u64)
    ensures
        #[trigger] ld_sent(o, o, mad),
{
    reveal(ld_sent);
    lemma_grew_refl(o);
}

/// A step that makes no room leaves recovery's queue as it was.
proof fn lemma_dry_step(a: LdState, act: LdAct, b: LdState)
    requires
        dry_act(act),
        ld_step(a, act, b),
    ensures
        b.v.backlog == a.v.backlog,
        b.v.teardown == a.v.teardown,
{
}

/// So does a run of them.
proof fn lemma_dry_upto(o: LdRun, n: LdRun, j: int)
    requires
        ld_ok(n),
        o.first == n.first,
        o.steps.is_prefix_of(n.steps),
        forall|i: int| o.steps.len() <= i < n.steps.len() ==> dry_act((#[trigger] n.steps[i]).act),
        o.steps.len() <= j <= n.steps.len(),
    ensures
        n.at(j).v.backlog == o.now_state().v.backlog,
        n.at(j).v.teardown == o.now_state().v.teardown,
    decreases j - o.steps.len(),
{
    reveal(ld_ok);
    if j == o.steps.len() {
        assert(n.at(j) == o.now_state()) by {
            if j > 0 {
                assert(n.steps[j - 1] == o.steps[j - 1]);
            }
        }
    } else {
        lemma_dry_upto(o, n, j - 1);
        assert(ld_step(n.at(j - 1), n.steps[j - 1].act, n.steps[j - 1].to));
        lemma_dry_step(n.at(j - 1), n.steps[j - 1].act, n.steps[j - 1].to);
        assert(n.at(j) == n.steps[j - 1].to);
    }
}

pub proof fn lemma_dry_backlog(o: LdRun, n: LdRun)
    requires
        ld_dry(o, n),
        ld_ok(o),
    ensures
        n.now_state().v.backlog == o.now_state().v.backlog,
        n.now_state().v.teardown == o.now_state().v.teardown,
{
    reveal(ld_dry);
    reveal(LdRun::grew);
    lemma_dry_upto(o, n, n.steps.len() as int);
}

pub proof fn lemma_making_refl(o: LdRun, mad: u64)
    ensures
        ld_making(o, o, mad),
{
    reveal(ld_making);
    lemma_grew_refl(o);
}

pub proof fn lemma_making_chain(o: LdRun, m: LdRun, n: LdRun, mad: u64)
    requires
        ld_making(o, m, mad),
        ld_making(m, n, mad),
    ensures
        ld_making(o, n, mad),
{
    reveal(ld_making);
    reveal(LdRun::grew);
    lemma_grew_trans(o, m, n);
    assert forall|i: int| o.steps.len() <= i < n.steps.len() implies room_act((#[trigger] n.steps[i]).act, mad) by {
        if i < m.steps.len() {
            assert(n.steps.subrange(0, m.steps.len() as int)[i] == m.steps[i]);
        }
    }
    assert forall|v: int| o.steps.len() <= v < n.steps.len() && makes_room((#[trigger] n.steps[v]).act) implies scarce(n.steps[v].act, n.at(v)) by {
        if v < m.steps.len() {
            assert(n.steps.subrange(0, m.steps.len() as int)[v] == m.steps[v]);
            assert(v > 0 ==> n.steps.subrange(0, m.steps.len() as int)[v - 1] == m.steps[v - 1]);
            assert(n.at(v) == m.at(v));
        }
    }
}

pub broadcast proof fn lemma_room_refl(o: LdRun, mad: u64)
    ensures
        #[trigger] ld_room(o, o, mad),
{
    reveal(ld_room);
    lemma_making_refl(o, mad);
    lemma_paid_none(o, o.steps.len() as int);
}

pub proof fn lemma_room_chain(o: LdRun, m: LdRun, n: LdRun, mad: u64)
    requires
        ld_room(o, m, mad),
        ld_room(m, n, mad),
    ensures
        ld_room(o, n, mad),
{
    reveal(ld_room);
    lemma_making_chain(o, m, n, mad);
    assert(n.grew(m)) by {
        reveal(ld_making);
    }
    lemma_paid_on(m, n, o.steps.len() as int);
}

pub broadcast proof fn lemma_dry_refl(o: LdRun)
    ensures
        #[trigger] ld_dry(o, o),
{
    reveal(ld_dry);
    lemma_grew_refl(o);
}

pub broadcast proof fn lemma_dry_sent(o: LdRun, n: LdRun)
    requires
        #[trigger] ld_dry(o, n),
    ensures
        forall|mad: u64| #[trigger] ld_sent(o, n, mad),
{
    reveal(ld_dry);
    reveal(ld_sent);
}

pub broadcast proof fn lemma_dry_chain(o: LdRun, m: LdRun, n: LdRun)
    requires
        #[trigger] ld_dry(o, m),
        #[trigger] ld_dry(m, n),
    ensures
        ld_dry(o, n),
{
    reveal(ld_dry);
    reveal(LdRun::grew);
    lemma_grew_trans(o, m, n);
    assert forall|i: int| o.steps.len() <= i < n.steps.len() implies dry_act((#[trigger] n.steps[i]).act) by {
        if i < m.steps.len() {
            assert(n.steps.subrange(0, m.steps.len() as int)[i] == m.steps[i]);
        }
    }
}

pub broadcast proof fn lemma_quiet_refl(o: LdRun)
    ensures
        #[trigger] ld_quiet(o, o),
{
    reveal(ld_quiet);
    lemma_grew_refl(o);
}

pub broadcast proof fn lemma_sent_chain(o: LdRun, m: LdRun, n: LdRun, mad: u64)
    requires
        #[trigger] ld_sent(o, m, mad),
        #[trigger] ld_sent(m, n, mad),
    ensures
        ld_sent(o, n, mad),
{
    reveal(ld_sent);
    reveal(LdRun::grew);
    lemma_grew_trans(o, m, n);
    assert forall|i: int| o.steps.len() <= i < n.steps.len() implies send_act((#[trigger] n.steps[i]).act, mad) by {
        if i < m.steps.len() {
            assert(n.steps.subrange(0, m.steps.len() as int)[i] == m.steps[i]);
        }
    }
}

pub broadcast proof fn lemma_quiet_chain(o: LdRun, m: LdRun, n: LdRun)
    requires
        #[trigger] ld_quiet(o, m),
        #[trigger] ld_quiet(m, n),
    ensures
        ld_quiet(o, n),
{
    reveal(ld_quiet);
    reveal(LdRun::grew);
    lemma_grew_trans(o, m, n);
    assert forall|i: int| o.steps.len() <= i < n.steps.len() implies quiet_act((#[trigger] n.steps[i]).act) by {
        if i < m.steps.len() {
            assert(n.steps.subrange(0, m.steps.len() as int)[i] == m.steps[i]);
        }
    }
}

/// A call that sends nothing leaves the packets sent.
pub proof fn lemma_quiet_sents(o: LdRun, n: LdRun)
    requires
        ld_quiet(o, n),
    ensures
        sents(n.steps) == sents(o.steps),
{
    reveal(ld_quiet);
    reveal(LdRun::grew);
    lemma_none_sent(n.steps, o.steps.len() as int);
}

proof fn lemma_none_sent(s: Seq<LdStep>, i: int)
    requires
        0 <= i <= s.len(),
        forall|j: int| i <= j < s.len() ==> quiet_act((#[trigger] s[j]).act),
    ensures
        sents(s) == sents(s.subrange(0, i)),
    decreases s.len() - i,
{
    if i < s.len() {
        let t = s.drop_last();
        assert forall|j: int| i <= j < t.len() implies quiet_act((#[trigger] t[j]).act) by {
            assert(t[j] == s[j]);
        }
        lemma_none_sent(t, i);
        assert(t.subrange(0, i) =~= s.subrange(0, i));
        reveal_with_fuel(sents, 2);
        assert(quiet_act(s[s.len() - 1].act));
        assert(sents(t) + Seq::<(PacketKind, SpecRecord)>::empty() =~= sents(t));
    } else {
        assert(s.subrange(0, i) =~= s);
    }
}

/// The timer and an ACK send nothing.
pub broadcast proof fn lemma_by_quiet(o: LdRun, n: LdRun, c: LdCause)
    requires
        #[trigger] ld_by(o, n, c),
    ensures
        ld_quiet(o, n),
{
    reveal(ld_by);
    reveal(ld_quiet);
}

pub broadcast group group_ld_grew {
    lemma_by_refl,
    lemma_by_quiet,
    lemma_sent_refl,
    lemma_sent_chain,
    lemma_room_refl,
    lemma_dry_refl,
    lemma_dry_chain,
    lemma_dry_sent,
    lemma_quiet_refl,
    lemma_quiet_chain,
}

pub proof fn lemma_grew_trans(a: LdRun, b: LdRun, c: LdRun)
    requires
        b.grew(a),
        c.grew(b),
    ensures
        c.grew(a),
        c.since(a) == b.since(a) + c.since(b),
{
    reveal(LdRun::grew);
    assert(c.steps.len() >= b.steps.len() && b.steps.len() >= a.steps.len());
    assert forall|i: int| 0 <= i < b.steps.len() implies c.steps[i] == b.steps[i] by {
        assert(c.steps.subrange(0, b.steps.len() as int)[i] == b.steps[i]);
    }
    assert forall|i: int| 0 <= i < a.steps.len() implies b.steps[i] == a.steps[i] by {
        assert(b.steps.subrange(0, a.steps.len() as int)[i] == a.steps[i]);
    }
    assert(c.steps.subrange(0, a.steps.len() as int) =~= a.steps);
    assert(c.since(a) =~= b.since(a) + c.since(b));
}

/// `RecoveryApi`'s witness chain as a run (`sat_v1`): one Initial packet numbered and sent, then its
/// space's keys discarded and its record freed.
pub open spec fn sat_ld0() -> LdRun {
    LdRun { first: 0, steps: Seq::empty() }
}

pub open spec fn sat_numbered() -> LdState {
    LdState { next: seq![1, 0, 0], ..ld_init(0) }
}

pub open spec fn sat_ld1() -> LdRun {
    let k = PacketKind::Initial;
    let s = LdState { v: sat_v1(), fl: seq![seq![sat_rec()], Seq::empty(), Seq::empty()], ..sat_numbered() };
    sat_ld0().then(LdAct::Number { k, n: 0 }, sat_numbered()).then(LdAct::Sent { k, r: sat_rec(), probe: false }, s)
}

/// `sat_v1` with its space's keys discarded: the record's node is left to free.
#[verifier::opaque]
pub open spec fn sat_d1() -> SpecRecovery {
    let v = sat_v1();
    SpecRecovery {
        cc: Map::new(v.cc.dom(), |q: PathId| SpecPathCc { bytes_in_flight: sub0(v.cc[q].bytes_in_flight, sb(v, 0, q)), ..v.cc[q] }),
        loss_time: v.loss_time.update(0, None),
        last_sent: v.last_sent.update(0, 0),
        probes_owed: v.probes_owed.update(0, 0),
        ack_only_last: v.ack_only_last.update(0, None),
        mark_next: v.mark_next.update(0, false),
        pto_count: 0,
        space_bytes: v.space_bytes.update(0, Map::empty()),
        space_count: v.space_count.update(0, 0),
        space_gen: v.space_gen.update(0, 1),
        teardown: 1,
        burst_sent: 0,
        ..v
    }
}

/// The Handshake space's keys discarded too: it holds nothing.
#[verifier::opaque]
pub open spec fn sat_d2() -> SpecRecovery {
    SpecRecovery { space_gen: sat_d1().space_gen.update(1, 1), ..sat_d1() }
}

/// The node freed.
#[verifier::opaque]
pub open spec fn sat_d3() -> SpecRecovery {
    SpecRecovery { teardown: 0, records_total: 0, ..sat_d2() }
}

/// The call that completes the handshake gives up the Initial space, then (`sat_ld2`) the Handshake space.
pub open spec fn sat_ldi() -> LdRun {
    sat_ld1().then(LdAct::Discard { k: PacketKind::Initial }, LdState { v: sat_d1(), ..sat_numbered() })
}

pub open spec fn sat_ld2() -> LdRun {
    sat_ldi().then(LdAct::Discard { k: PacketKind::Handshake }, LdState { v: sat_d2(), ..sat_numbered() })
}

/// A packet processed opens a new burst allowance; the discard had opened one already, so nothing moves.
pub open spec fn sat_ldb() -> LdRun {
    sat_ld2().then(LdAct::Burst, LdState { v: sat_d2(), ..sat_numbered() })
}

pub open spec fn sat_ld3() -> LdRun {
    sat_ldb().then(LdAct::Pump { mad: 25_000, now: 0 }, LdState { v: sat_d3(), ..sat_numbered() })
}

/// A connection that closed before it sent anything: its Initial and then its Handshake keys gone (`gi`, `gh`: gone or not).
pub open spec fn sat_gone(gi: u32, gh: u32) -> SpecRecovery {
    SpecRecovery { space_gen: seq![gi, gh, 0u32], ..rec_init(0) }
}

pub open spec fn sat_ldg() -> LdRun {
    sat_ld0().then(LdAct::Discard { k: PacketKind::Initial }, LdState { v: sat_gone(1, 0), ..ld_init(0) })
        .then(LdAct::Discard { k: PacketKind::Handshake }, LdState { v: sat_gone(1, 1), ..ld_init(0) })
}

/// Giving up space `k` of `sat_gone(gi, gh)`, which holds nothing, moves its generation alone.
proof fn lemma_sat_gone_step(gi: u32, gh: u32, k: PacketKind)
    requires
        k is Initial && gi == 0 || k is Handshake && gh == 0,
    ensures
        rec_step_discard(sat_gone(gi, gh), if k is Initial { sat_gone(1, gh) } else { sat_gone(gi, 1) }, k, 0),
{
    let i = sp(k);
    let (a, b) = (sat_gone(gi, gh), if k is Initial { sat_gone(1, gh) } else { sat_gone(gi, 1) });
    assert(b.cc =~= Map::new(a.cc.dom(), |q: PathId| SpecPathCc { bytes_in_flight: sub0(a.cc[q].bytes_in_flight, sb(a, i, q)), ..a.cc[q] }));
    assert(b.loss_time =~= a.loss_time.update(i, None));
    assert(b.last_sent =~= a.last_sent.update(i, 0));
    assert(b.probes_owed =~= a.probes_owed.update(i, 0));
    assert(b.ack_only_last =~= a.ack_only_last.update(i, None));
    assert(b.mark_next =~= a.mark_next.update(i, false));
    assert(b.space_bytes =~= a.space_bytes.update(i, Map::empty()));
    assert(b.space_count =~= a.space_count.update(i, 0));
    assert(b.space_gen =~= a.space_gen.update(i, 1));
}

/// `sat_ldg` is a run, of a connection with nothing left to give up below 1-RTT.
pub proof fn lemma_sat_ldg()
    ensures
        ld_ok(sat_ldg()),
        sat_ldg().now_state() == (LdState { v: sat_gone(1, 1), ..ld_init(0) }),
{
    let (i, h) = (PacketKind::Initial, PacketKind::Handshake);
    let (a, b, c) = (ld_init(0), LdState { v: sat_gone(1, 0), ..ld_init(0) }, LdState { v: sat_gone(1, 1), ..ld_init(0) });
    lemma_sat_gone_step(0, 0, i);
    lemma_sat_gone_step(1, 0, h);
    assert(sat_gone(0, 0).space_gen =~= rec_init(0).space_gen);
    assert(a.fl.update(0, Seq::empty()) =~= a.fl);
    assert(a.fl.update(1, Seq::empty()) =~= a.fl);
    reveal(ld_fit);
    lemma_sat_fit();
    lemma_ld_init(0);
    lemma_ld_then(sat_ld0(), LdAct::Discard { k: i }, b);
    lemma_ld_then(sat_ld0().then(LdAct::Discard { k: i }, b), LdAct::Discard { k: h }, c);
}

#[verifier::spinoff_prover]
proof fn lemma_sat_fit()
    ensures
        ld_fit(ld_init(0)),
        ld_fit(sat_numbered()),
        ld_fit(sat_ld1().now_state()),
        ld_fit(sat_ldi().now_state()),
        ld_fit(sat_ld2().now_state()),
        ld_fit(sat_ld3().now_state()),
{
    reveal(ld_fit);
    reveal(sat_d1);
    reveal(sat_d2);
    reveal(sat_d3);
    lemma_sat_rec_chain();
    sat_RecoveryApi();
    reveal_with_fuel(bytes_on, 2);
    let e = Seq::<SpecRecord>::empty();
    assert(seq![sat_rec()].skip(1) =~= e);
    assert(sat_d1().cc.dom() =~= sat_v1().cc.dom());
    assert(sat_v1().cc.dom() =~= rec_init(0).cc.dom());
}

pub proof fn lemma_sat_ld()
    ensures
        ld_ok(sat_ld0()) && ld_ok(sat_ld1()) && ld_ok(sat_ldi()) && ld_ok(sat_ld2()) && ld_ok(sat_ldb()) && ld_ok(sat_ld3()),
        sat_ld1().grew(sat_ld0()) && sat_ld2().grew(sat_ld1()) && sat_ldb().grew(sat_ld2()) && sat_ld3().grew(sat_ldb()),
        ld_polled(sat_ld0(), sat_ld1(), 25_000, false),
        ld_dry(sat_ld0(), sat_ld1()) && ld_sent(sat_ld0(), sat_ld1(), 25_000) && ld_quiet(sat_ld1(), sat_ld2())
            && ld_quiet(sat_ld2(), sat_ldb()) && ld_quiet(sat_ldb(), sat_ld3()),
        sat_ldb().now_state() == sat_ld2().now_state(),
        crate::api::recovery::rec_step_burst_reset(sat_d2(), sat_d2()),
        sat_ld0().now_state() == ld_init(0),
        sat_ld1().now_state().v == sat_v1() && sat_ld2().now_state().v == sat_d2() && sat_ld3().now_state().v == sat_d3(),
        sat_ld1().now_state().next == sat_numbered().next && sat_ld2().now_state().next == sat_numbered().next
            && sat_ld3().now_state().next == sat_numbered().next,
        sat_ld1().now_state().la == ld_init(0).la && sat_ld2().now_state().la == ld_init(0).la && sat_ld3().now_state().la == ld_init(0).la,
        rec_weight(sat_d2()) <= rec_weight(sat_v1()) && rec_weight(sat_d3()) < rec_weight(sat_d2()),
        rec_measure(sat_d3()) < rec_measure(sat_d2()),
        sat_ldi().grew(sat_ld1()) && sat_ld2().grew(sat_ldi()),
        rec_has_backlog(sat_d2()),
        // The Initial space's generation ended, and the Handshake space's.
        sat_v1().space_gen == seq![0u32, 0, 0] && sat_d2().space_gen == seq![1u32, 1, 0] && sat_d3().space_gen == seq![1u32, 1, 0],
        sat_ld1().now_state().fl[1].len() == 0 && sat_ld1().now_state().fl[2].len() == 0,
        sat_ld2().now_state().fl == ld_init(0).fl && sat_ld3().now_state().fl == ld_init(0).fl,
        rec_step_pump(sat_d2(), sat_d3(), 0, 0),
        crate::api::recovery::rec_completed(sat_v1(), sat_d2(), true, true),
        pump_report(sat_d2()) is None,
        !burst_spent(sat_v1()) && !burst_spent(sat_d2()) && !burst_spent(sat_d3()),
        // Nothing is in flight or owed at the end, as at the start.
        sat_d3().space_count[1] == 0 && sat_d3().space_count[2] == 0,
        sat_d3().probes_owed == rec_init(0).probes_owed,
        sat_d3().loss_time == rec_init(0).loss_time,
        rec_limited(sat_d3(), 0),
        crate::api_spec::conn_paths::others_limited(sat_d3(), 0),
        sat_d2().rtt.contains_key(0) && sat_d3().rtt.contains_key(0),
{
    reveal(sat_d1);
    reveal(sat_d2);
    reveal(sat_d3);
    assert(sat_d3().probes_owed =~= rec_init(0).probes_owed);
    assert(sat_d3().loss_time =~= rec_init(0).loss_time);
    assert(sat_d3().cc.dom() =~= set![0u64]);
    let k = PacketKind::Initial;
    let e = Seq::<SpecRecord>::empty();
    lemma_sat_rec_chain();
    lemma_sat_fit();
    lemma_ld_init(0);
    let (a, n) = (ld_init(0), sat_numbered());
    assert(a.next.update(0, 1) =~= n.next);
    let num = LdAct::Number { k, n: 0 };
    lemma_facts_then(sat_ld0(), num, n);
    lemma_ld_then(sat_ld0(), num, n);
    let m = sat_ld0().then(num, n);
    let s1 = sat_ld1().now_state();
    assert(s1 == LdState { v: sat_v1(), fl: seq![seq![sat_rec()], e, e], ..n });
    assert(n.fl.update(0, n.fl[0].push(sat_rec())) =~= s1.fl) by {
        assert(e.push(sat_rec()) =~= seq![sat_rec()]);
    }
    assert(n.mark.update(0, false) =~= n.mark);
    assert(numbered(m.steps, k));
    lemma_ld_then(m, LdAct::Sent { k, r: sat_rec(), probe: false }, s1);
    lemma_grew_trans(sat_ld0(), m, sat_ld1());
    lemma_kind_then(sat_ld0(), num, n);
    lemma_kind_then(m, LdAct::Sent { k, r: sat_rec(), probe: false }, s1);
    lemma_dry_chain(sat_ld0(), m, sat_ld1());
    lemma_dry_sent(sat_ld0(), sat_ld1());
    lemma_room_refl(sat_ld0(), 25_000);
    lemma_polled_some(sat_ld0(), sat_ld0(), sat_ld1(), 25_000, false);
    let h = PacketKind::Handshake;
    assert(sat_v1().space_gen =~= seq![0u32, 0, 0]);
    assert(sat_d2().space_gen =~= seq![1u32, 1, 0]);
    let (si, s2) = (sat_ldi().now_state(), sat_ld2().now_state());
    assert(s1.fl.update(0, e) =~= n.fl);
    assert(rec_step_discard(sat_v1(), sat_d1(), k, 1));
    lemma_ld_then(sat_ld1(), LdAct::Discard { k }, si);
    lemma_kind_then(sat_ld1(), LdAct::Discard { k }, si);
    assert(n.fl.update(1, e) =~= n.fl);
    let (d1, d2) = (sat_d1(), sat_d2());
    assert(d2.loss_time =~= d1.loss_time.update(1, None));
    assert(d2.last_sent =~= d1.last_sent.update(1, 0));
    assert(d2.probes_owed =~= d1.probes_owed.update(1, 0));
    assert(d2.ack_only_last =~= d1.ack_only_last.update(1, None));
    assert(d2.mark_next =~= d1.mark_next.update(1, false));
    assert(d2.space_bytes =~= d1.space_bytes.update(1, Map::empty()));
    assert(d2.space_count =~= d1.space_count.update(1, 0));
    assert(d2.cc =~= Map::new(d1.cc.dom(), |q: PathId| SpecPathCc { bytes_in_flight: sub0(d1.cc[q].bytes_in_flight, sb(d1, 1, q)), ..d1.cc[q] }));
    assert(rec_step_discard(d1, d2, h, 0));
    assert(crate::api::recovery::rec_completed(sat_v1(), d2, true, true)) by {
        reveal(crate::api::recovery::rec_completed);
        assert(crate::api::recovery::rec_discard_if(sat_v1(), d1, k, 1, true));
        assert(crate::api::recovery::rec_discard_if(d1, d2, h, 0, true));
    }
    lemma_ld_then(sat_ldi(), LdAct::Discard { k: h }, s2);
    lemma_kind_then(sat_ldi(), LdAct::Discard { k: h }, s2);
    lemma_grew_trans(sat_ld1(), sat_ldi(), sat_ld2());
    lemma_quiet_chain(sat_ld1(), sat_ldi(), sat_ld2());
    assert(rec_step_pump(sat_d2(), sat_d3(), 0, 0));
    lemma_ld_then(sat_ld2(), LdAct::Burst, s2);
    lemma_kind_then(sat_ld2(), LdAct::Burst, s2);
    lemma_ld_then(sat_ldb(), LdAct::Pump { mad: 25_000, now: 0 }, sat_ld3().now_state());
    lemma_kind_then(sat_ldb(), LdAct::Pump { mad: 25_000, now: 0 }, sat_ld3().now_state());
}

} // verus!
