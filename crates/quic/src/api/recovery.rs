//! `RecoveryApi`: RFC 9002 loss recovery and congestion control, the contract of wt-6's spec (`2026-11-14-phase-6-recovery-
//! design.md` at e725e0f, Goal and D1-D19). Its view is `SpecRecovery` (api_spec/conn_api.rs, D1's fields with the
//! counters of D9, D11, D18). Its entry points are D1's `Recovery`'s, named as wt-6's plan (Tasks 2 and 4) names them
//! (`add_path`, `on_path_validated`, `pto_period`, `on_pto_fired`, `push_batch`, `on_discard`, `pump_step`,
//! `has_backlog`), plus the per-path operations D5, D6, D8 and D9 route through it (`on_sent`, `on_ack_sample`,
//! `send_room`, `probe_ok`, `loss_delay`). The sent-packet stores are `SentStore`s (D1, D10): this trait sees a
//! record when it is sent (`on_sent`), when it is detected acknowledged or lost (`push_batch`), when it is processed
//! (`pump_step`) and when its space is discarded (`on_discard`).
//!
//! The properties of wt-6's Goal, as this trait states them:
//! - P-cc: `on_sent` of an in-flight packet that is not a probe requires the room `send_room` reports (the window gate
//!   D9 and the burst limit OD3), and `rec_inv` bounds `bytes_in_flight`;
//! - P-acct: `bytes_in_flight` of a path is the sum of its spaces' `space_bytes`, raised at `on_sent`, lowered only when
//!   `pump_step` processes the record or `on_discard` drops its space (§6.4); the tie to the stores' records is the
//!   connection's `wf_rec` (fill QREC);
//! - P-amp: `probe_ok` arms the PTO only when a probe fits the §8.1 budget (§6.2.2.1);
//! - P-pto: `pto_period` is `sat_shl(base, pto_count)` with `base >= kGranularity`, `on_pto_fired` increases the
//!   backoff, `on_ack_newly` and `on_discard` reset it;
//! - P-timer: `loss_time` per space and `pto_period` are the terms the connection's `next_timeout` covers;
//! - P-exit: a record leaves the accounting only through `pump_step` (acknowledged or declared lost, D8) or
//!   `on_discard`.
// A plain build erases spec code, so imports only the specs use go unused there.
#![allow(unused_imports)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_bound};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma2_to64, lemma_pow2_pos, lemma_pow2_strictly_increases, pow2};
#[cfg(verus_keep_ghost)]
use vstd::bits::{lemma_u64_shl_is_mul, lemma_u64_shr_is_div};

use super::cost::*;
use crate::api_spec::conn_api::*;
use crate::datagram::{PathId, MAX_DATAGRAM};
use crate::path::MAX_PATHS;
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use crate::recovery::{sat_add, sat_shl};
use crate::sent::SentRecord;
use byteq::avl::Tree;
use byteq::budget::Budget;
#[cfg(verus_keep_ghost)]
use byteq::avl::{seq, wf as avl_wf};

verus! {

// =====================================================================================================================
// Constants (wt-6 D3, D9; plan Task 2)
// =====================================================================================================================

pub const K_INITIAL_RTT_US: u64 = 333_000;

pub const K_GRANULARITY_US: u64 = 1_000;

pub const INITIAL_CWND: u64 = 12_000;

pub const MIN_CWND: u64 = 2_400;

/// The bytes a new `Recovery` asks of the allocator: the backlog's FIFO, a slot for each of `MAX_RECORDS` batches.
pub open spec fn rec_new_ask() -> nat {
    MAX_RECORDS as nat * byteq::capvec::slot_bytes::<crate::recovery::state::Batch>()
}

/// `N`: the records in flight across the three stores and the backlog.
pub const MAX_RECORDS: u64 = 1024;

/// The probe reserve inside `N` (D9).
pub const R_P: u64 = 32;

pub const N_DATA: u64 = 992;

/// `N_DATA · MAX_DATAGRAM`.
pub const MAX_CWND: u64 = 1_190_400;

/// OD3: the burst limit, the initial window.
pub const BURST: u64 = 12_000;

/// D7: the backoff stops where `sat_shl(v, 64) == u64::MAX` for every `v >= 1`.
pub const MAX_PTO_SHIFT: u32 = 64;

// =====================================================================================================================
// The view's vocabulary
// =====================================================================================================================

/// A space's index in the per-space fields.
pub open spec fn sp(k: PacketKind) -> int {
    match k {
        PacketKind::Initial => 0,
        PacketKind::Handshake => 1,
        PacketKind::OneRtt => 2,
    }
}

/// `a - b`, 0 below.
pub open spec fn sub0(a: u64, b: u64) -> u64 {
    if a >= b {
        (a - b) as u64
    } else {
        0
    }
}

pub open spec fn max64(a: u64, b: u64) -> u64 {
    if a >= b {
        a
    } else {
        b
    }
}

pub open spec fn min64(a: u64, b: u64) -> u64 {
    if a <= b {
        a
    } else {
        b
    }
}

/// The bytes of space `k`'s records on path `q` (D11).
pub open spec fn sb(v: SpecRecovery, k: int, q: PathId) -> u64 {
    if v.space_bytes[k].contains_key(q) {
        v.space_bytes[k][q]
    } else {
        0
    }
}

/// A path slot's RTT estimator before any sample (RFC 9002 §6.2.2: kInitialRtt; D5).
pub open spec fn rtt_init() -> SpecPathRtt {
    SpecPathRtt {
        latest: 0,
        min: 0,
        smoothed: K_INITIAL_RTT_US,
        var: (K_INITIAL_RTT_US / 2) as u64,
        has_sample: false,
        first_sample_time: None,
    }
}

/// A path slot's controller at its initial values (RFC 9002 §7.2), in `epoch`.
pub open spec fn cc_init(epoch: u32) -> SpecPathCc {
    SpecPathCc {
        cwnd: INITIAL_CWND,
        ssthresh: u64::MAX,
        recovery_start: None,
        bytes_in_flight: 0,
        ca_acked: 0,
        // Nothing is in flight: the window is underutilized (§7.8) until a poll finds it full (`rec_limited`).
        app_limited: true,
        epoch,
    }
}

/// The state `new` builds: one slot, for the handshake path.
pub open spec fn rec_init(first: PathId) -> SpecRecovery {
    SpecRecovery {
        rtt: Map::empty().insert(first, rtt_init()),
        cc: Map::empty().insert(first, cc_init(0)),
        pto_count: 0,
        loss_time: seq![None, None, None],
        last_sent: seq![0, 0, 0],
        probes_owed: seq![0, 0, 0],
        probe_first: None,
        burst_sent: 0,
        ack_only_last: seq![None, None, None],
        mark_next: seq![false, false, false],
        acked_at: seq![0, 0, 0],
        acked_sent: seq![0, 0, 0],
        space_bytes: seq![Map::empty(), Map::empty(), Map::empty()],
        space_count: seq![0, 0, 0],
        space_gen: seq![0, 0, 0],
        records_total: 0,
        backlog: Seq::empty(),
        teardown: 0,
    }
}

/// The unprocessed records of batches whose space was discarded since they were pushed.
pub open spec fn stale_left_s(s: Seq<SpecRecBatch>, gens: Seq<u32>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        (if s[0].gen != gens[s[0].space as int] {
            left_of(s[0]).len()
        } else {
            0
        }) + stale_left_s(s.skip(1), gens)
    }
}

pub open spec fn stale_left(v: SpecRecovery) -> nat {
    stale_left_s(v.backlog, v.space_gen)
}

/// What `wf` implies of the view (§9.1 `lemma_wf`).
pub open spec fn rec_inv(v: SpecRecovery) -> bool {
    &&& v.pto_count <= MAX_PTO_SHIFT
    &&& v.loss_time.len() == 3
    &&& v.last_sent.len() == 3
    &&& v.probes_owed.len() == 3
    &&& v.ack_only_last.len() == 3
    &&& v.mark_next.len() == 3
    &&& v.acked_at.len() == 3
    &&& v.acked_sent.len() == 3
    &&& v.space_bytes.len() == 3
    &&& v.space_count.len() == 3
    &&& v.space_gen.len() == 3
    &&& v.cc.dom() == v.rtt.dom()
    &&& v.cc.dom().finite()
    &&& v.cc.dom().len() <= MAX_PATHS
    // NewReno's bounds (D8) and P-cc's state bound: `MAX_CWND + R_P · MAX_DATAGRAM` = `N · MAX_DATAGRAM`.
    &&& forall|q: PathId| #[trigger] v.cc.contains_key(q) ==> {
        &&& MIN_CWND <= v.cc[q].cwnd <= MAX_CWND
        &&& v.cc[q].ca_acked < v.cc[q].cwnd
        &&& v.cc[q].bytes_in_flight <= MAX_RECORDS * MAX_DATAGRAM
        // P-acct, the half the view states: a path's bytes in flight are its spaces' bytes.
        &&& v.cc[q].bytes_in_flight == sb(v, 0, q) + sb(v, 1, q) + sb(v, 2, q)
    }
    // R7 (coordinator 2026-12-06): `records_total` counts every record held, the spaces' (stores and live backlog),
    // a discarded space's still in the backlog (stale) and its store's nodes in the teardown, until `pump_step` frees
    // them; a discard may leave records never handed over counted too (its requires allow fewer), so `>=`.
    &&& v.records_total >= v.space_count[0] + v.space_count[1] + v.space_count[2] + stale_left(v) + v.teardown
    &&& v.records_total <= MAX_RECORDS
    &&& v.probe_first matches Some(k) ==> v.probes_owed[sp(k)] > 0
    // N8 (RFC 9002 §6.4): a discarded space counts no record and owes no probe.
    &&& forall|i: int| 0 <= i < 3 && #[trigger] v.space_gen[i] > 0 ==> v.space_count[i] == 0 && v.probes_owed[i] == 0
    &&& v.backlog.len() <= MAX_RECORDS
    &&& forall|i: int| 0 <= i < v.backlog.len() ==> {
        let b = #[trigger] v.backlog[i];
        &&& b.space < 3
        &&& b.gen <= v.space_gen[b.space as int]
        &&& 0 < b.records.len()
        &&& b.next < b.records.len()
        &&& forall|j: int|
            0 <= j < b.records.len() ==> v.cc.contains_key(#[trigger] b.records[j].path) && b.records[j].size
                <= MAX_DATAGRAM
    }
}

/// The records `pump_step` has left to process, and the teardown's nodes: its progress measure (D18).
pub open spec fn backlog_left(b: Seq<SpecRecBatch>) -> nat
    decreases b.len(),
{
    if b.len() == 0 {
        0
    } else {
        (b[0].records.len() - b[0].next) as nat + backlog_left(b.skip(1))
    }
}

pub open spec fn rec_measure(v: SpecRecovery) -> nat {
    backlog_left(v.backlog) + v.teardown
}

/// QC6CUT2-R2: the connection's progress weight of the recovery (`v_rec_measure`): the teardown's nodes, the stale
/// backlog records (a discarded space's, still to be freed), and TWICE `space_count` per space. `space_count[k]`
/// counts the records of space `k` the recovery holds: those in its store and its live backlog's unprocessed ones
/// (`bl_count`), from `rec_step_sent` until `pump_step` processes them or a discard zeroes it. Weighing them twice
/// makes every non-send step non-rising (as `rx_measure` weighs a send context's nodes twice): a discard moves the
/// store's records to the teardown (one each) and the live backlog's to the stale ones (one each), batching an ACK's or
/// loss's records moves none, a pump step drops a record's two (`recovery_inv::lemma_weight_pump`). `rec_measure` stays
/// D18's own measure (the memory term, `mem_r`).
pub open spec fn rec_weight(v: SpecRecovery) -> nat {
    v.teardown + stale_left(v) + 2 * (v.space_count[0] + v.space_count[1] + v.space_count[2])
}

/// D18: `pump_step` has work.
pub open spec fn rec_has_backlog(v: SpecRecovery) -> bool {
    v.backlog.len() > 0 || v.teardown > 0
}

// =====================================================================================================================
// RTT (RFC 9002 §5; D5)
// =====================================================================================================================

/// What the peer's transport parameters say of its ACK frames: `mad`, its max_ack_delay in microseconds, and `exp`, its
/// ack_delay_exponent (RFC 9000 §18.2).
#[derive(Clone, Copy)]
pub struct AckTp {
    pub mad: u64,
    pub exp: u64,
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.3
//# It is decoded by
//# multiplying the value in the field by 2 to the power of the
//# ack_delay_exponent transport parameter sent by the sender of the
//# ACK frame; see Section 18.2.
/// The microseconds an ACK Delay field `field` stands for, at most `u64::MAX`.
pub open spec fn ack_delay_us(field: u64, exp: u64) -> u64 {
    if field * pow2(exp as nat) <= u64::MAX {
        (field * pow2(exp as nat)) as u64
    } else {
        u64::MAX
    }
}

/// `ack_delay_us`.
pub fn decode_ack_delay(field: u64, exp: u64) -> (d: u64)
    ensures
        d == ack_delay_us(field, exp),
{
    if field == 0 {
        assert(0 * pow2(exp as nat) == 0) by (nonlinear_arith);
        return 0;
    }
    if exp >= 64 {
        proof {
            lemma2_to64();
            if exp > 64 {
                lemma_pow2_strictly_increases(64, exp as nat);
            }
            assert(field * pow2(exp as nat) >= pow2(exp as nat)) by (nonlinear_arith)
                requires
                    field >= 1,
            ;
        }
        return u64::MAX;
    }
    let ghost p = pow2(exp as nat);
    let top = u64::MAX >> exp;
    proof {
        lemma_pow2_pos(exp as nat);
        lemma_u64_shr_is_div(u64::MAX, exp);
        lemma_fundamental_div_mod(u64::MAX as int, p as int);
        lemma_mod_bound(u64::MAX as int, p as int);
    }
    if field > top {
        assert(field * p > u64::MAX) by (nonlinear_arith)
            requires
                field >= top + 1,
                u64::MAX as int == p * top + (u64::MAX as int) % (p as int),
                (u64::MAX as int) % (p as int) < p,
        ;
        u64::MAX
    } else {
        assert(field * p <= u64::MAX) by (nonlinear_arith)
            requires
                field <= top,
                u64::MAX as int == p * top + (u64::MAX as int) % (p as int),
                0 <= (u64::MAX as int) % (p as int),
        ;
        proof {
            lemma_u64_shl_is_mul(field, exp);
        }
        field << exp
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-5.3
//# *  MUST use the lesser of the acknowledgment delay and the peer's
//# max_ack_delay after the handshake is confirmed; and
// scope: when adjusting an RTT sample using peer-reported acknowledgment delays: `ack_delay` is the one the peer reported in its ACK frame.
/// The acknowledgment delay a sample of space `k` subtracts (§5.3): none for Initial (the MAY), the peer's delay for
/// Handshake (the SHOULD: not clamped before confirmation), at most `max_ack_delay` for 1-RTT (confirmed on the server
/// once 1-RTT is live, RFC 9001 §4.1.2).
pub open spec fn rtt_ack_delay(k: PacketKind, ack_delay: u64, mad: u64) -> u64 {
    match k {
        PacketKind::Initial => 0,
        PacketKind::Handshake => ack_delay,
        PacketKind::OneRtt => min64(ack_delay, mad),
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-5.2
//# min_rtt MUST be set to the latest_rtt on the first RTT sample.
//
//= https://www.rfc-editor.org/rfc/rfc9002#section-5.2
//# min_rtt MUST be set to the lesser of min_rtt and latest_rtt
//# (Section 5.1) on all other samples.
//
//= https://www.rfc-editor.org/rfc/rfc9002#section-5.3
//# *  MUST NOT subtract the acknowledgment delay from the RTT sample if
//# the resulting value is smaller than the min_rtt.
// scope: when adjusting an RTT sample using peer-reported acknowledgment delays: `d` is the delay the peer reported in its ACK frame.
/// One RTT sample `latest` with acknowledgment delay `d` at `now` (§5.2, §5.3), in the integer forms of D2:
/// `smoothed = s - s/8 + adjusted/8`, `var = v - v/4 + |s - adjusted|/4`, so no intermediate exceeds its inputs.
pub open spec fn rtt_update(r: SpecPathRtt, latest: u64, d: u64, now: u64) -> SpecPathRtt {
    if !r.has_sample {
        SpecPathRtt {
            latest,
            min: latest,
            smoothed: latest,
            var: (latest / 2) as u64,
            has_sample: true,
            first_sample_time: Some(now),
        }
    } else {
        let min = min64(r.min, latest);
        let adjusted: u64 = if latest as int >= min as int + d as int {
            (latest - d) as u64
        } else {
            latest
        };
        let diff: u64 = if r.smoothed >= adjusted {
            (r.smoothed - adjusted) as u64
        } else {
            (adjusted - r.smoothed) as u64
        };
        SpecPathRtt {
            latest,
            min,
            smoothed: (r.smoothed - r.smoothed / 8 + adjusted / 8) as u64,
            var: (r.var - r.var / 4 + diff / 4) as u64,
            has_sample: true,
            first_sample_time: r.first_sample_time,
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.1
//# The PTO period MUST be at least kGranularity to avoid the timer
//# expiring immediately.
/// D7: the PTO before backoff on a path: `smoothed + max(4·var, kGranularity)`, plus the peer's `max_ack_delay` for
/// 1-RTT, saturating.
pub open spec fn rtt_base(r: SpecPathRtt, mad: u64, k: PacketKind) -> u64 {
    let v4 = sat_add(sat_add(r.var, r.var), sat_add(r.var, r.var));
    sat_add(
        sat_add(r.smoothed, max64(v4, K_GRANULARITY_US)),
        match k {
            PacketKind::OneRtt => mad,
            _ => 0,
        },
    )
}

/// D7, P-pto: the PTO period of space `k` on the active path.
pub open spec fn pto_period_spec(v: SpecRecovery, active: PathId, k: PacketKind, mad: u64) -> u64 {
    sat_shl(rtt_base(v.rtt[active], mad, k), v.pto_count as nat)
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.1.2
//# max(kTimeThreshold * max(smoothed_rtt, latest_rtt), kGranularity)
//= https://www.rfc-editor.org/rfc/rfc9002#section-6.1.2
//# To avoid declaring packets as lost too early, this time threshold MUST
//# be set to at least the local timer granularity, as indicated by the
//# kGranularity constant.
/// §6.1.2 with kTimeThreshold = 9/8, saturating (D6).
pub open spec fn loss_delay_spec(r: SpecPathRtt) -> u64 {
    let m = max64(r.smoothed, r.latest);
    max64(sat_add(m, (m / 8) as u64), K_GRANULARITY_US)
}

/// §7.6.1: `(smoothed + max(4·var, kGranularity) + max_ack_delay) · 3`, saturating.
pub open spec fn pc_duration(r: SpecPathRtt, mad: u64) -> u64 {
    let b = rtt_base(r, mad, PacketKind::OneRtt);
    sat_add(sat_add(b, b), b)
}

/// `rtt_base` of path `q` without `max_ack_delay`, by the estimates `est`; the most, if they have none of it.
pub open spec fn est_base(est: Map<PathId, SpecPathRtt>, q: PathId) -> u64 {
    if est.contains_key(q) { rtt_base(est[q], 0, PacketKind::OneRtt) } else { u64::MAX }
}

/// `pc_duration` from `est_base`.
pub open spec fn base_dur(base: u64, mad: u64) -> u64 {
    let b = sat_add(base, mad);
    sat_add(sat_add(b, b), b)
}

/// The persistent congestion duration of path `q` by the estimates `est` (`lemma_est_dur`). A path that joined after them has no packet that
/// was lost by then.
pub open spec fn est_dur(est: Map<PathId, SpecPathRtt>, q: PathId, mad: u64) -> u64 {
    base_dur(est_base(est, q), mad)
}

pub proof fn lemma_est_dur(est: Map<PathId, SpecPathRtt>, q: PathId, mad: u64)
    requires
        est.contains_key(q),
    ensures
        est_dur(est, q, mad) == pc_duration(est[q], mad),
{
}

// =====================================================================================================================
// NewReno (RFC 9002 §7; D8, D9)
// =====================================================================================================================

/// A lost record not yet declared (D9), also of a space discarded since it was detected: it is still the controller's (`rec_step_pump`).
pub open spec fn lost_pending(v: SpecRecovery) -> bool {
    exists|i: int| 0 <= i < v.backlog.len() && (#[trigger] v.backlog[i]).lost
}

/// D9: the window a non-probe packet is gated on: `cwnd`, and nothing while a lost record waits in the backlog. Until it is
/// declared the window it leaves is not known (persistent congestion takes it to the minimum, §7.6.2), so a send waits for the
/// few pump steps rather than go by a window that the loss has already ended.
pub open spec fn cwnd_gate(v: SpecRecovery, q: PathId) -> u64 {
    if lost_pending(v) { 0 } else { v.cc[q].cwnd }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7
//# An endpoint MUST NOT send a packet if it would cause bytes_in_flight
//# (see Appendix B.2) to be larger than the congestion window, unless
//# the packet is sent on a PTO timer expiration (see Section 6.2) or
//# when entering recovery (see Section 7.3.2).
//
//= https://www.rfc-editor.org/rfc/rfc9002#section-7.7
//# Senders MUST either use pacing or limit such bursts.
/// P-cc and OD3: the bytes a non-probe in-flight packet on `q` may take: the gated window's room and the burst
/// limit's, and none once `N_DATA` records are held (the probe reserve, D9). R7: a discarded space's records not yet
/// freed by `pump_step` still count, so this gate may refuse a send while they wait; each `pump_step` frees one, so
/// the refusal lasts at most as many steps as the backlog and teardown hold (`rec_measure`).
pub open spec fn send_room_spec(v: SpecRecovery, q: PathId) -> u64 {
    if v.records_total >= N_DATA {
        0
    } else {
        cc_room_spec(v, q)
    }
}

/// The bytes congestion control alone lets a non-probe packet on `q` take: the gated window's room and the burst limit's.
pub open spec fn cc_room_spec(v: SpecRecovery, q: PathId) -> u64 {
    min64(sub0(cwnd_gate(v, q), v.cc[q].bytes_in_flight), sub0(BURST, v.burst_sent))
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.2
//# An endpoint MUST NOT delay transmission of a
//# packet containing a PATH_RESPONSE frame unless constrained by
//# congestion control.
/// What a non-probe packet on `q` is gated on: one gated on congestion control alone (`cc`, `cc_gated`) may take of the records kept
/// for probes; any other is gated on `send_room_spec`.
pub open spec fn gate_room(v: SpecRecovery, q: PathId, cc: bool) -> u64 {
    if cc { cc_room_spec(v, q) } else { send_room_spec(v, q) }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.2
//# The server MUST send a
//# HANDSHAKE_DONE frame as soon as the handshake is complete.
/// A path datagram (`pd`, RFC 9000 §8.2.2) and a packet with HANDSHAKE_DONE: no limit of ours on records holds either back, short of
/// a table with none free.
pub open spec fn cc_gated(pd: bool, frames: Seq<crate::sent::RecFrame>) -> bool {
    pd || frames.contains(crate::sent::RecFrame::HandshakeDone)
}

/// Space `k` has a record in flight: counted, and not one of the backlog's unprocessed acknowledged or lost ones.
pub open spec fn rec_flight(v: SpecRecovery, k: PacketKind) -> bool {
    v.space_count[sp(k)] > bl_count(v, k)
}

/// The burst limit leaves no room for a packet of `MAX_DATAGRAM` bytes (`send_room_spec`'s last term).
pub open spec fn burst_spent(v: SpecRecovery) -> bool {
    v.burst_sent + MAX_DATAGRAM > BURST
}

/// A record in flight that the loss detection timer covers: any, but a 1-RTT one only once the handshake completed
/// (`full`; RFC 9002 §6.2.1: no PTO runs for the application data space before).
pub open spec fn rec_timed(v: SpecRecovery, k: PacketKind, full: bool) -> bool {
    rec_flight(v, k) && (full || !(k is OneRtt))
}

/// The burst gate's liveness: while the limit blocks a packet, a timed record is in flight, so an ACK or the loss
/// detection timer is still to come, and each opens a new allowance (docs/design/burst-allowance.md). `full`: the
/// handshake is complete.
#[verifier::opaque]
pub open spec fn burst_ok(v: SpecRecovery, full: bool) -> bool {
    burst_spent(v) ==> exists|k: PacketKind| #[trigger] rec_timed(v, k, full)
}

/// A completed handshake times more records, never fewer.
pub proof fn lemma_burst_full(v: SpecRecovery, full: bool)
    requires
        burst_ok(v, full),
    ensures
        burst_ok(v, true),
{
    reveal(burst_ok);
    if burst_spent(v) {
        let k = choose|k: PacketKind| #[trigger] rec_timed(v, k, full);
        assert(rec_timed(v, k, true));
    }
}

/// From `old` to `new`, the burst gate's liveness is kept.
pub open spec fn burst_kept(old: SpecRecovery, new: SpecRecovery) -> bool {
    forall|full: bool| #[trigger] burst_ok(old, full) ==> burst_ok(new, full)
}

/// `burst_ok` of the connection view's recovery (`None`: no recovery, no gate).
pub open spec fn burst_ok_opt(v: Option<SpecRecovery>, full: bool) -> bool {
    v matches Some(r) ==> burst_ok(r, full)
}

/// An allowance just opened leaves room.
pub proof fn lemma_burst_open(v: SpecRecovery)
    requires
        v.burst_sent == 0,
    ensures
        forall|full: bool| #[trigger] burst_ok(v, full),
{
    reveal(burst_ok);
}

/// A step that sends nothing and takes no space's last record out of flight keeps the gate live.
pub proof fn lemma_burst_flight(old: SpecRecovery, new: SpecRecovery)
    requires
        new.burst_sent <= old.burst_sent,
        forall|k: PacketKind| #[trigger] rec_flight(old, k) ==> rec_flight(new, k),
    ensures
        burst_kept(old, new),
{
    reveal(burst_ok);
    assert forall|full: bool| #[trigger] burst_ok(old, full) implies burst_ok(new, full) by {
        if burst_spent(new) {
            let k = choose|k: PacketKind| #[trigger] rec_timed(old, k, full);
            assert(rec_timed(new, k, full));
        }
    }
}

/// A packet in flight just sent is a record in flight; an ACK-only one is not counted. A 1-RTT packet sent before the
/// handshake completes (`!full`) is not timed, so it must leave the allowance room.
pub proof fn lemma_burst_sent(
    old: SpecRecovery,
    new: SpecRecovery,
    k: PacketKind,
    pn: u64,
    time: u64,
    q: PathId,
    size: u64,
    in_flight: bool,
    probe: bool,
    full: bool,
)
    requires
        k is OneRtt && in_flight ==> full || !burst_spent(new),
        old.space_count.len() == 3,
        bl_count(old, k) <= old.space_count[sp(k)],
        rec_step_sent(old, new, k, pn, time, q, size, in_flight, probe),
    ensures
        burst_ok(old, full) ==> burst_ok(new, full),
{
    reveal(burst_ok);
    if in_flight {
        assert(rec_flight(new, k));
        assert(burst_spent(new) ==> rec_timed(new, k, full));
    } else {
        lemma_burst_flight(old, new);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.8
//# When this occurs, the congestion window
//# SHOULD NOT be increased in either slow start or congestion avoidance.
//
//= https://www.rfc-editor.org/rfc/rfc9002#section-7.3.3
//# A sender in congestion avoidance uses an Additive Increase
//# Multiplicative Decrease (AIMD) approach that MUST limit the increase
//# to the congestion window to at most one maximum datagram size for
//# each congestion window that is acknowledged.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-9.4
//# Packets sent on the old path MUST NOT contribute to
//# congestion control or RTT estimation for the new path.
/// D8 `on_acked`: the record leaves flight; the window grows unless application-limited (§7.8), sent before the
/// recovery period began (§7.3.2), or sent on an earlier epoch of the slot (RFC 9000 §9.4); slow start adds its size,
/// congestion avoidance one `MAX_DATAGRAM` per window acknowledged (§7.3.3, through `ca_acked`).
pub open spec fn cc_on_acked(c: SpecPathCc, r: SpecRecord) -> SpecPathCc {
    let bif = sub0(c.bytes_in_flight, r.size);
    if c.app_limited || (c.recovery_start matches Some(s) && r.time <= s) || r.epoch != c.epoch {
        SpecPathCc { bytes_in_flight: bif, ..c }
    } else if c.cwnd < c.ssthresh {
        SpecPathCc { bytes_in_flight: bif, cwnd: min64(sat_add(c.cwnd, r.size), MAX_CWND), ..c }
    } else {
        let a = sat_add(c.ca_acked, r.size);
        if a >= c.cwnd {
            SpecPathCc {
                bytes_in_flight: bif,
                ca_acked: (a - c.cwnd) as u64,
                cwnd: min64(sat_add(c.cwnd, MAX_DATAGRAM as u64), MAX_CWND),
                ..c
            }
        } else {
            SpecPathCc { bytes_in_flight: bif, ca_acked: a, ..c }
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.3.1
//# The sender MUST exit slow start and enter a recovery period when a
//# packet is lost or when the ECN-CE count reported by its peer
//# increases.
//
//= https://www.rfc-editor.org/rfc/rfc9002#section-7.3.2
//# On entering a recovery period, a sender MUST set the slow start
//# threshold to half the value of the congestion window when loss is
//# detected.  The congestion window MUST be set to the reduced value of
//# the slow start threshold before exiting the recovery period.
//= https://www.rfc-editor.org/rfc/rfc9000#section-13.3
//# Upon detecting losses, a sender MUST take appropriate congestion
//# control action.
/// D8 `on_lost`, at `now`: the record leaves flight; a loss sent after the recovery period began (or with none) that
/// is not a path datagram (OD6: RFC 9000 §9.4 "A sender can make exceptions for probe packets so that their loss
/// detection is independent and does not unduly cause the congestion controller to reduce its sending rate") and is of the
/// slot's epoch enters recovery: `ssthresh = cwnd / 2`, `cwnd` reduced at
/// once (the §7.3.2 MAY) to `max(ssthresh, kMinimumWindow)`.
pub open spec fn cc_on_lost(c: SpecPathCc, r: SpecRecord, now: u64) -> SpecPathCc {
    let bif = sub0(c.bytes_in_flight, r.size);
    if !r.path_datagram && r.epoch == c.epoch && !(c.recovery_start matches Some(s) && r.time <= s) {
        let ss = (c.cwnd / 2) as u64;
        SpecPathCc {
            bytes_in_flight: bif,
            recovery_start: Some(now),
            ssthresh: ss,
            cwnd: max64(ss, MIN_CWND),
            ca_acked: 0,
            ..c
        }
    } else {
        SpecPathCc { bytes_in_flight: bif, ..c }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.6.2
//# These two packets MUST be ack-eliciting, since a receiver is required
//# to acknowledge only ack-eliciting packets within its maximum
//# acknowledgment delay; see Section 13.2 of [QUIC-TRANSPORT].
/// §7.6.2's candidates on path `q`: ack-eliciting, not a path datagram, of the slot's epoch, sent after the path's
/// first RTT sample (the SHOULD).
pub open spec fn pc_eligible(r: SpecRecord, q: PathId, c: SpecPathCc, rt: SpecPathRtt) -> bool {
    &&& r.path == q
    &&& r.ack_eliciting
    &&& !r.path_datagram
    &&& r.epoch == c.epoch
    &&& rt.first_sample_time matches Some(f) && r.time > f
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.6.2
//# persistent congestion SHOULD consider packets sent across packet
//# number spaces.
/// The latest time an ACK newly acknowledged a packet of a space other than `k`. Every packet of theirs acknowledged by then
/// was sent by then, so none lies between two packets sent after it. O(1), and it may leave persistent congestion undeclared:
/// a run that began before that ACK came counts only from it (at most about one round trip of the run).
pub open spec fn pc_floor(v: SpecRecovery, k: PacketKind) -> u64 {
    match k {
        PacketKind::Initial => max64(v.acked_at[1], v.acked_at[2]),
        PacketKind::Handshake => max64(v.acked_at[0], v.acked_at[2]),
        PacketKind::OneRtt => max64(v.acked_at[0], v.acked_at[1]),
    }
}

/// The floor of a batch of space `k` holding `recs`: `pc_floor`, and no lower than the instant before its first record was
/// sent (`recs` is in send order, so that rules no record of it out).
pub open spec fn lot_floor(v: SpecRecovery, k: PacketKind, recs: Seq<SpecRecord>) -> u64 {
    if recs.len() > 0 {
        max64(pc_floor(v, k), sub0(recs[0].time, 1))
    } else {
        pc_floor(v, k)
    }
}

/// The latest time a packet of a space other than `k` that was acknowledged had been sent.
pub open spec fn sent_floor(v: SpecRecovery, k: PacketKind) -> u64 {
    match k {
        PacketKind::Initial => max64(v.acked_sent[1], v.acked_sent[2]),
        PacketKind::Handshake => max64(v.acked_sent[0], v.acked_sent[2]),
        PacketKind::OneRtt => max64(v.acked_sent[0], v.acked_sent[1]),
    }
}

/// The time after which a packet is a candidate: the path's first sample's, and `floor`.
pub open spec fn pc_since(first: Option<u64>, floor: u64) -> Option<u64> {
    match first {
        Some(f) => Some(max64(f, floor)),
        None => None,
    }
}

pub open spec fn pc_rtt(rt: SpecPathRtt, floor: u64) -> SpecPathRtt {
    SpecPathRtt { first_sample_time: pc_since(rt.first_sample_time, floor), ..rt }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.6.2
//# A sender establishes persistent congestion after the receipt of an
//# acknowledgment if two packets that are ack-eliciting are declared
//# lost, and:
/// D8: persistent congestion on `q` in a lost batch: two candidates more than `dur` apart with no acknowledged packet
/// number between them (a record carrying `acked_before` starts a new run).
pub open spec fn pc_declared(recs: Seq<SpecRecord>, q: PathId, c: SpecPathCc, rt: SpecPathRtt, dur: u64) -> bool {
    exists|i: int, j: int|
        0 <= i < j < recs.len() && pc_eligible(#[trigger] recs[i], q, c, rt) && pc_eligible(#[trigger] recs[j], q, c, rt)
            && recs[j].time - recs[i].time > dur && forall|l: int| i < l <= j ==> !(#[trigger] recs[l]).acked_before
}

/// The records `recs` show persistent congestion that the records `before`, the first of them, did not show.
pub open spec fn pc_hit(before: Seq<SpecRecord>, recs: Seq<SpecRecord>, q: PathId, c: SpecPathCc, rt: SpecPathRtt, dur: u64) -> bool {
    pc_declared(recs, q, c, rt, dur) && !pc_declared(before, q, c, rt, dur)
}

//= https://www.rfc-editor.org/rfc/rfc9002#appendix-B.8
//# OnPacketsLost(lost_packets):
/// The records of the lost batch `b` taken with the next one.
pub open spec fn pc_upto(b: SpecRecBatch) -> Seq<SpecRecord> {
    b.records.take(b.next + 1int)
}

/// Those of them that the takes before this one judged on path `q`. Every take judges over the records taken, so what two of them
/// show is declared as soon as the controller has both, and nothing a datagram does between two takes can undo it: neither a
/// discard of the space (docs/rca/2026-12-29-lot-judged-late.md) nor a reset or a drop of the path
/// (docs/rca/2026-12-31-path-judged-late.md). Only the connection's first path, which is neither reset nor dropped, waits for
/// the batch's last record in the 1-RTT space: a mid-batch take of it is told that all it shows was shown already, and the last
/// that nothing was.
pub open spec fn pc_before(b: SpecRecBatch, q: PathId) -> Seq<SpecRecord> {
    if b.space < 2 || q != 0 {
        b.records.take(b.next as int)
    } else if b.next + 1 >= b.records.len() {
        Seq::empty()
    } else {
        pc_upto(b)
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.6.2
//# When persistent congestion is declared, the sender's congestion
//# window MUST be reduced to the minimum congestion window
//# (kMinimumWindow), similar to a TCP sender's response on an RTO
//# [RFC5681].
/// D8: a lost batch's persistent congestion on each path, at the take that first shows it (`pc_before`): `cwnd =
/// kMinimumWindow`, no recovery period, and (§5.2's SHOULD) `min_rtt` reset to the latest sample. The duration is by the estimates
/// `b.est` held when the batch was declared lost, as in RFC 9002 B.8: a sample taken while the batch waits does not move it.
pub open spec fn pc_apply(v: SpecRecovery, b: SpecRecBatch) -> SpecRecovery {
    let hit = |q: PathId| pc_hit(pc_before(b, q), pc_upto(b), q, v.cc[q], pc_rtt(v.rtt[q], b.floor), est_dur(b.est, q, b.mad));
    SpecRecovery {
        cc: Map::new(
            v.cc.dom(),
            |q: PathId|
                if hit(q) {
                    SpecPathCc { cwnd: MIN_CWND, recovery_start: None, ca_acked: 0, ..v.cc[q] }
                } else {
                    v.cc[q]
                },
        ),
        rtt: Map::new(
            v.rtt.dom(),
            |q: PathId|
                if v.cc.contains_key(q) && hit(q) {
                    SpecPathRtt { min: v.rtt[q].latest, ..v.rtt[q] }
                } else {
                    v.rtt[q]
                },
        ),
        ..v
    }
}

// =====================================================================================================================
// The step relations
// =====================================================================================================================

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.4
//# On confirming a peer's ownership of its new address, an endpoint MUST
//# immediately reset the congestion controller and round-trip time
//# estimator for the new path to initial values
/// D13: path `q` validated: its RTT estimator and controller back to their initial values in a new epoch, except
/// `bytes_in_flight` (its records are still in flight, P-acct).
pub open spec fn rec_step_validated(old: SpecRecovery, new: SpecRecovery, q: PathId) -> bool {
    new == SpecRecovery {
        rtt: old.rtt.insert(q, rtt_init()),
        cc: old.cc.insert(
            q,
            SpecPathCc { bytes_in_flight: old.cc[q].bytes_in_flight, ..cc_init((old.cc[q].epoch + 1) as u32) },
        ),
        ..old
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.5
//# Probe packets MUST NOT be blocked by the congestion controller.  A
//# sender MUST however count these packets as being additionally in
//# flight, since these packets add network load without establishing
//# packet loss.
/// D4, D5, D7, D8, D10: a packet of space `k` sent on `q`. In flight (ack-eliciting or padded): its bytes join `q`'s
/// and the space's, it is a record, a probe clears its space's owed probe, the burst counts a non-probe, and the
/// space's `acked_before` mark is spent. Not in flight (ACK-only): the space's ACK-only slot holds it.
pub open spec fn rec_step_sent(
    old: SpecRecovery,
    new: SpecRecovery,
    k: PacketKind,
    pn: u64,
    time: u64,
    q: PathId,
    size: u64,
    in_flight: bool,
    probe: bool,
) -> bool {
    let i = sp(k);
    if in_flight {
        new == SpecRecovery {
            cc: old.cc.insert(
                q,
                SpecPathCc { bytes_in_flight: (old.cc[q].bytes_in_flight + size) as u64, ..old.cc[q] },
            ),
            space_bytes: old.space_bytes.update(i, old.space_bytes[i].insert(q, (sb(old, i, q) + size) as u64)),
            space_count: old.space_count.update(i, old.space_count[i] + 1),
            records_total: old.records_total + 1,
            mark_next: old.mark_next.update(i, false),
            last_sent: old.last_sent.update(i, time),
            burst_sent: if probe {
                old.burst_sent
            } else {
                sat_add(old.burst_sent, size)
            },
            probes_owed: if probe {
                old.probes_owed.update(i, 0)
            } else {
                old.probes_owed
            },
            probe_first: if probe && old.probe_first == Some(k) {
                None
            } else {
                old.probe_first
            },
            ..old
        }
    } else {
        new == SpecRecovery { ack_only_last: old.ack_only_last.update(i, Some((pn, time, q))), ..old }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.1
//# When a PTO timer expires, the PTO backoff MUST be increased,
//# resulting in the PTO period being set to twice its current value.
/// D7: the PTO of space `k` fired: the backoff doubles (to saturation at 64), `k`'s probe is owed and goes first, and
/// each other space with records in flight (`others`) owes one too. No record changes (§6.2: a PTO declares nothing
/// lost). A discarded space owes no probe (§6.4: its recovery state is gone).
pub open spec fn rec_step_pto_fired(old: SpecRecovery, new: SpecRecovery, k: PacketKind, others: Seq<bool>) -> bool {
    new == rec_pto_fired(old, k, others)
}

/// The recovery after space `k`'s PTO fired (`rec_step_pto_fired`).
pub open spec fn rec_pto_fired(old: SpecRecovery, k: PacketKind, others: Seq<bool>) -> SpecRecovery {
    SpecRecovery {
        pto_count: if old.pto_count < MAX_PTO_SHIFT {
            (old.pto_count + 1) as u32
        } else {
            MAX_PTO_SHIFT
        },
        probes_owed: Seq::new(
            3,
            |j: int|
                if (j == sp(k) || others[j]) && old.space_gen[j] == 0 {
                    1nat
                } else {
                    old.probes_owed[j]
                },
        ),
        probe_first: if old.space_gen[sp(k)] == 0 {
            Some(k)
        } else {
            old.probe_first
        },
        ..old
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.4
//# The sender MUST discard all recovery state
//# associated with those packets and MUST remove them from the count of
//# bytes in flight.
//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.2
//# When Initial or Handshake keys are discarded, the PTO and loss
//# detection timers MUST be reset, because discarding keys indicates
//# forward progress and the loss detection timer might have been set for
//# a now- discarded packet number space.
/// D11: space `k`'s keys discarded: its bytes leave every path's flight at once with no congestion response, its
/// records' count goes, its loss time, owed probe, ACK-only slot and mark are cleared, the backoff resets
/// (Appendix B.9), its generation advances (its backlog entries are then freed unprocessed), and its store's `nodes`
/// join the teardown. A new burst allowance opens: the space's records are no longer in flight, so the limit they were
/// sent under must not outlive them (`burst_ok`). R7: `records_total` keeps counting the space's records until `pump_step` frees each (a stale
/// backlog record or a teardown node), so the backlog stays within `records_total`.
pub open spec fn rec_step_discard(old: SpecRecovery, new: SpecRecovery, k: PacketKind, nodes: nat) -> bool {
    let i = sp(k);
    new == SpecRecovery {
        cc: Map::new(
            old.cc.dom(),
            |q: PathId| SpecPathCc { bytes_in_flight: sub0(old.cc[q].bytes_in_flight, sb(old, i, q)), ..old.cc[q] },
        ),
        loss_time: old.loss_time.update(i, None),
        last_sent: old.last_sent.update(i, 0),
        probes_owed: old.probes_owed.update(i, 0),
        probe_first: if old.probe_first == Some(k) {
            None
        } else {
            old.probe_first
        },
        ack_only_last: old.ack_only_last.update(i, None),
        mark_next: old.mark_next.update(i, false),
        pto_count: 0,
        space_bytes: old.space_bytes.update(i, Map::empty()),
        space_count: old.space_count.update(i, 0),
        space_gen: old.space_gen.update(i, (old.space_gen[i] + 1) as u32),
        teardown: old.teardown + nodes,
        burst_sent: 0,
        ..old
    }
}

/// Space `k`'s discard on the recovery when it was still live, nothing otherwise.
pub open spec fn rec_discard_if(o: SpecRecovery, n: SpecRecovery, k: PacketKind, nodes: nat, live: bool) -> bool {
    if live {
        rec_step_discard(o, n, k, nodes)
    } else {
        n == o
    }
}

/// RFC 9002 §6.2.2 (quoted at `rec_step_discard`): the completed handshake's discards on the recovery, Initial's, then
/// Handshake's, each of a space still live (`li`, `lh`):
/// `rec_step_discard` ends the space's loss time, last-sent time and bytes in flight, and the PTO backoff. The node
/// counts are left open here (`teardown` alone takes them); with neither space live nothing is said, and an open connection whose
/// handshake is not complete has Handshake live.
#[verifier::opaque]
pub open spec fn rec_completed(o: SpecRecovery, n: SpecRecovery, li: bool, lh: bool) -> bool {
    exists|m: SpecRecovery, a: nat, b: nat|
        #[trigger] rec_discard_if(o, m, PacketKind::Initial, a, li) && #[trigger] rec_discard_if(m, n, PacketKind::Handshake, b, lh)
}

/// D6, D18: records of space `k` detected acknowledged or lost join the backlog as one batch; they stay counted in
/// flight (P-acct) until `pump_step` processes them.
pub open spec fn rec_step_push(
    old: SpecRecovery,
    new: SpecRecovery,
    k: PacketKind,
    lost: bool,
    recs: Seq<SpecRecord>,
    mad: u64,
) -> bool {
    new == SpecRecovery {
        backlog: old.backlog.push(
            SpecRecBatch { lost, space: sp(k) as nat, gen: old.space_gen[sp(k)], records: recs, next: 0, floor: lot_floor(old, k, recs), est: old.rtt, mad },
        ),
        acked_sent: if lost || recs.len() == 0 {
            old.acked_sent
        } else {
            old.acked_sent.update(sp(k), max64(old.acked_sent[sp(k)], recs.last().time))
        },
        ..old
    }
}

/// R7: a stale record (or teardown node) freed: it leaves `records_total`.
pub open spec fn pump_skip(v: SpecRecovery) -> SpecRecovery {
    SpecRecovery { records_total: (v.records_total - 1) as nat, ..v }
}

/// A lost record of a space discarded since it was detected: its controller still takes the loss (RFC 9002 B.8 answers the whole
/// lot when it is declared lost), and its bytes left the flight with the discard (§6.4).
pub open spec fn pump_late(v: SpecRecovery, r: SpecRecord, now: u64) -> SpecRecovery {
    SpecRecovery {
        cc: v.cc.insert(r.path, cc_on_lost(v.cc[r.path], SpecRecord { size: 0, ..r }, now)),
        ..pump_skip(v)
    }
}

/// The front record `r` of batch `b` processed: accounted if its space is live, else its loss answered, else skipped.
pub open spec fn pump_mid(v: SpecRecovery, b: SpecRecBatch, r: SpecRecord, now: u64) -> SpecRecovery {
    if b.gen == v.space_gen[b.space as int] {
        pump_account(v, b, r, now)
    } else if b.lost {
        pump_late(v, r, now)
    } else {
        pump_skip(v)
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.6.2
//# *  across all packet number spaces, none of the packets sent between
//#    the send times of these two packets are acknowledged;
/// A lost batch `b` done is judged for persistent congestion in `v`, by what was known when it was declared (B.8): a live
/// space's always, a discarded one's while no packet of another space sent after `b.floor` has been acknowledged. An ACK
/// frame can follow the discard before the last record is taken, and could name a packet sent between two of the batch's.
pub open spec fn pc_due(v: SpecRecovery, b: SpecRecBatch) -> bool {
    b.gen == v.space_gen[b.space as int] || sent_floor(v, if b.space == 0 {
        PacketKind::Initial
    } else if b.space == 1 {
        PacketKind::Handshake
    } else {
        PacketKind::OneRtt
    }) <= b.floor
}

/// The record the controller takes next: a live space's, or any lost one.
pub open spec fn controller_takes(v: SpecRecovery) -> Option<(bool, SpecRecord)> {
    if v.teardown > 0 || v.backlog.len() == 0 {
        None
    } else {
        let b = v.backlog[0];
        if b.lost || b.gen == v.space_gen[b.space as int] {
            Some((b.lost, b.records[b.next as int]))
        } else {
            None
        }
    }
}

/// The record `pump_step` processes next and reports (acknowledged `false`, lost `true`): the front batch's next one,
/// if its space was not discarded since.
pub open spec fn pump_report(v: SpecRecovery) -> Option<(bool, SpecRecord)> {
    if v.teardown > 0 || v.backlog.len() == 0 {
        None
    } else {
        let b = v.backlog[0];
        if b.gen == v.space_gen[b.space as int] {
            Some((b.lost, b.records[b.next as int]))
        } else {
            None
        }
    }
}

/// D8 at `now`: record `r` of batch `b` processed: its path's controller (`cc_on_lost` or `cc_on_acked`) and its
/// space's counters.
pub open spec fn pump_account(v: SpecRecovery, b: SpecRecBatch, r: SpecRecord, now: u64) -> SpecRecovery {
    let i = b.space as int;
    SpecRecovery {
        cc: v.cc.insert(
            r.path,
            if b.lost {
                cc_on_lost(v.cc[r.path], r, now)
            } else {
                cc_on_acked(v.cc[r.path], r)
            },
        ),
        space_bytes: v.space_bytes.update(i, v.space_bytes[i].insert(r.path, sub0(sb(v, i, r.path), r.size))),
        space_count: v.space_count.update(i, (v.space_count[i] - 1) as nat),
        records_total: (v.records_total - 1) as nat,
        ..v
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.4
//# Endpoints MUST NOT ignore the loss of packets that were sent after
//# the earliest acknowledged packet in a given packet number space.
/// D18: one step of the backlog: a teardown node freed, else the front batch's next record processed (`pump_mid`: a
/// discarded space's acknowledged record is only skipped, D11; either way it leaves `records_total`, R7); a batch done
/// leaves the FIFO, and a lost one then applies §7.6's persistent congestion (`pc_due`). Every detected record of a live space reaches
/// `cc_on_lost` or `cc_on_acked`, and every lost one `cc_on_lost`.
/// A lost batch is judged by its own `mad`, held since it was declared; the step's `mad`, the peer's now, judges nothing.
pub open spec fn rec_step_pump(old: SpecRecovery, new: SpecRecovery, mad: u64, now: u64) -> bool {
    if old.teardown > 0 {
        new == SpecRecovery { teardown: (old.teardown - 1) as nat, ..pump_skip(old) }
    } else if old.backlog.len() == 0 {
        new == old
    } else {
        let b = old.backlog[0];
        let r = b.records[b.next as int];
        let mid = pump_mid(old, b, r, now);
        let done = SpecRecovery {
            backlog: if b.next + 1 >= b.records.len() {
                old.backlog.skip(1)
            } else {
                old.backlog.update(0, SpecRecBatch { next: b.next + 1, ..b })
            },
            ..mid
        };
        new == if b.lost && pc_due(old, b) {
            pc_apply(done, b)
        } else {
            done
        }
    }
}

/// Closed teardown: from `old` to `new` no discarded 1-RTT space takes a record.
pub open spec fn files_no_one_rtt(old: SpecRecovery, new: SpecRecovery) -> bool {
    !(old.space_gen[2] == 0 && old.space_count[2] > 0) ==> !(new.space_gen[2] == 0 && new.space_count[2] > 0)
}

/// The pump frees and reports records, and files none. `pc_apply` writes no count.
pub proof fn lemma_pump_files_none(old: SpecRecovery, new: SpecRecovery, mad: u64, now: u64)
    requires
        rec_step_pump(old, new, mad, now),
        pump_report(old) is Some ==> old.space_count[old.backlog[0].space as int] > 0,
    ensures
        files_no_one_rtt(old, new),
{
}

/// D13: a slot for path `q` with initial values.
pub open spec fn rec_step_add_path(old: SpecRecovery, new: SpecRecovery, q: PathId) -> bool {
    new == SpecRecovery { rtt: old.rtt.insert(q, rtt_init()), cc: old.cc.insert(q, cc_init(0)), ..old }
}

/// D5: path `q`'s estimator takes a sample of space `k`.
pub open spec fn rec_step_sample(
    old: SpecRecovery,
    new: SpecRecovery,
    k: PacketKind,
    q: PathId,
    latest: u64,
    ack_delay: u64,
    mad: u64,
    now: u64,
) -> bool {
    new == SpecRecovery {
        rtt: old.rtt.insert(q, rtt_update(old.rtt[q], latest, rtt_ack_delay(k, ack_delay, mad), now)),
        ..old
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.1
//# The PTO backoff factor is reset when an acknowledgment is received,
//# except in the following case.
/// §6.2.1 at a server: an acknowledgment of a new packet of space `k`, received at `now`, resets the backoff. Its time is
/// kept for the other spaces' persistent congestion (`pc_floor`).
pub open spec fn rec_step_newly(old: SpecRecovery, new: SpecRecovery, k: PacketKind, now: u64) -> bool {
    new == SpecRecovery { pto_count: 0, acked_at: old.acked_at.update(sp(k), max64(old.acked_at[sp(k)], now)), ..old }
}

/// D5: space `k`'s ACK-only slot cleared.
pub open spec fn rec_step_ack_only_clear(old: SpecRecovery, new: SpecRecovery, k: PacketKind) -> bool {
    new == SpecRecovery { ack_only_last: old.ack_only_last.update(sp(k), None), ..old }
}

/// D6: space `k`'s loss time set.
pub open spec fn rec_step_loss_time(old: SpecRecovery, new: SpecRecovery, k: PacketKind, t: Option<u64>) -> bool {
    new == SpecRecovery { loss_time: old.loss_time.update(sp(k), t), ..old }
}

/// D7: space `k`'s owed probe dropped.
pub open spec fn rec_step_drop_probe(old: SpecRecovery, new: SpecRecovery, k: PacketKind) -> bool {
    new == SpecRecovery {
        probes_owed: old.probes_owed.update(sp(k), 0),
        probe_first: if old.probe_first == Some(k) {
            None
        } else {
            old.probe_first
        },
        ..old
    }
}

/// OD3: a new burst allowance.
pub open spec fn rec_step_burst_reset(old: SpecRecovery, new: SpecRecovery) -> bool {
    new == SpecRecovery { burst_sent: 0, ..old }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.8
//# When bytes in flight is smaller than the congestion window and
//# sending is not pacing limited, the congestion window is
//# underutilized.
//
//= https://www.rfc-editor.org/rfc/rfc9002#section-7.8
//# A sender SHOULD NOT consider itself application limited if it
//# would have fully utilized the congestion window without pacing delay.
/// Path `q`'s window is underutilized: a full datagram more fits it (less room than that is a window in use, since a packet
/// may not be split to fill it), and the burst limit, this sender's pacing (§7.7), does not hold the datagram back.
pub open spec fn under_used(v: SpecRecovery, q: PathId) -> bool {
    v.cc[q].bytes_in_flight + MAX_DATAGRAM <= v.cc[q].cwnd && !burst_spent(v)
}

/// Path `q`'s mark is right, both ways.
pub open spec fn rec_limited(v: SpecRecovery, q: PathId) -> bool {
    v.cc.contains_key(q) && v.cc[q].app_limited == under_used(v, q)
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.8
//# When bytes in flight is smaller than the congestion window and sending
//# is not pacing limited, the congestion window is underutilized.
/// Every path's controller but `on`'s marked application limited: a path the server does not send data on fills no window.
pub open spec fn lapsed(c: Map<PathId, SpecPathCc>, on: PathId) -> Map<PathId, SpecPathCc> {
    Map::new(c.dom(), |q: PathId| if q == on { c[q] } else { SpecPathCc { app_limited: true, ..c[q] } })
}

pub open spec fn rec_step_lapse(old: SpecRecovery, new: SpecRecovery, on: PathId) -> bool {
    new == SpecRecovery { cc: lapsed(old.cc, on), ..old }
}

/// D8: path `q`'s application-limited flag.
pub open spec fn rec_step_app_limited(old: SpecRecovery, new: SpecRecovery, q: PathId, limited: bool) -> bool {
    new == SpecRecovery { cc: old.cc.insert(q, SpecPathCc { app_limited: limited, ..old.cc[q] }), ..old }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.2.1
//# If
//# no additional data can be sent, the server's PTO timer MUST NOT be
//# armed until datagrams have been received from the client because
//# packets sent on PTO count against the anti-amplification limit.
/// D9, P-amp: a probe of space `k` can be sent and recorded: a record is free, and the §8.1 `budget` of the path it
/// goes on fits `min_len`, the space's smallest ack-eliciting packet, unless the path is validated.
pub open spec fn probe_ok_spec(v: SpecRecovery, budget: u64, min_len: u64, validated: bool) -> bool {
    v.records_total < MAX_RECORDS && (validated || budget >= min_len)
}

/// The view of a record handed over in a batch: every field of `SpecRecord` is the `SentRecord`'s own (wt-6 D10,
/// D13; F-QREC ruling R1, coordinator 2026-12-03), so `pump_step` updates the record's own path slot from exec data,
/// and the frames `pump_step` returns are the ones pushed (R6, coordinator 2026-12-06).
pub open spec fn rec_matches(p: SentRecord, r: SpecRecord) -> bool {
    &&& p.pn == r.pn
    &&& p.time == r.time
    &&& p.size == r.size
    &&& p.ack_eliciting == r.ack_eliciting
    &&& p.path == r.path
    &&& p.epoch == r.epoch
    &&& p.path_datagram == r.path_datagram
    &&& p.acked_before == r.acked_before
    &&& p.frames@ == r.frames
}

// ---------------------------------------------------------------------------------------------------------------------
// The backlog's accounting (F-QREC rulings R2-R4, coordinator 2026-12-03): what `push_batch`, `on_discard` and
// `on_ack_sample` require of their caller, which the connection proves from its `wf_rec` (QC-6). Without them a batch
// of records `on_sent` never counted could be pushed and processed, leaving `rec_inv` false (the counterexample in
// the F-QREC report).
// ---------------------------------------------------------------------------------------------------------------------

/// The records of batch `b` not yet processed.
pub open spec fn left_of(b: SpecRecBatch) -> Seq<SpecRecord> {
    b.records.skip(b.next as int)
}

/// The bytes of `recs` sent on path `q`.
pub open spec fn bytes_on(recs: Seq<SpecRecord>, q: PathId) -> nat
    decreases recs.len(),
{
    if recs.len() == 0 {
        0
    } else {
        (if recs[0].path == q {
            recs[0].size as nat
        } else {
            0
        }) + bytes_on(recs.skip(1), q)
    }
}

/// Batch `b` is of space `i` and its space was not discarded since it was pushed.
pub open spec fn bl_live(b: SpecRecBatch, gens: Seq<u32>, i: nat) -> bool {
    b.space == i && b.gen == gens[i as int]
}

pub open spec fn bl_count_s(s: Seq<SpecRecBatch>, gens: Seq<u32>, i: nat) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        (if bl_live(s[0], gens, i) {
            left_of(s[0]).len()
        } else {
            0
        }) + bl_count_s(s.skip(1), gens, i)
    }
}

pub open spec fn bl_bytes_s(s: Seq<SpecRecBatch>, gens: Seq<u32>, i: nat, q: PathId) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        (if bl_live(s[0], gens, i) {
            bytes_on(left_of(s[0]), q)
        } else {
            0
        }) + bl_bytes_s(s.skip(1), gens, i, q)
    }
}

/// The unprocessed records of space `k`'s live batches: counted by `space_count[k]`, not yet in the store.
pub open spec fn bl_count(v: SpecRecovery, k: PacketKind) -> nat {
    bl_count_s(v.backlog, v.space_gen, sp(k) as nat)
}

/// Their bytes on path `q`: part of `space_bytes[k][q]`.
pub open spec fn bl_bytes(v: SpecRecovery, k: PacketKind, q: PathId) -> nat {
    bl_bytes_s(v.backlog, v.space_gen, sp(k) as nat, q)
}

/// Every backlog record on path `q`, processed or not, was sent at or before `now` (R4: a first RTT sample on `q`
/// then makes none of them a persistent-congestion candidate, §7.6.2's "sent after the first RTT sample").
pub open spec fn sent_by(backlog: Seq<SpecRecBatch>, q: PathId, now: u64) -> bool {
    forall|i: int, j: int|
        0 <= i < backlog.len() && 0 <= j < backlog[i].records.len() && (#[trigger] backlog[i].records[j]).path == q
            ==> backlog[i].records[j].time <= now
}

pub trait RecoveryApi: Sized {
    spec fn view(&self) -> SpecRecovery;

    spec fn wf(&self) -> bool;

    spec fn mem_len(&self) -> nat;

    proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            rec_inv(self.view()),
            self.mem_len() <= rec_mem_cap(),
    ;

    /// The state of a new connection: one slot, for the handshake path (D13).
    fn new(first: PathId, Tracked(b): Tracked<&mut Budget>) -> (r: Self)
        requires
            old(b).n() >= x_rec_new(),
        ensures
            r.wf(),
            r.view() == rec_init(first),
            old(b).n() - final(b).n() <= x_rec_new(),
        final(b).asked() <= old(b).asked() + rec_new_ask(),
    ;

    /// A path slot for `q` with initial values, when `Paths` adds it (D13). A path that replaces an evicted one
    /// takes that one's slot by `on_path_validated` instead, which keeps its bytes in flight.
    fn add_path(&mut self, q: PathId, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            !old(self).view().cc.contains_key(q),
            old(self).view().cc.dom().len() < MAX_PATHS,
            old(b).n() >= x_rec(0),
        ensures
            final(self).wf(),
            rec_step_add_path(old(self).view(), final(self).view(), q),
            old(b).n() - final(b).n() <= x_rec(0),
        final(b).asked() <= old(b).asked(),
    ;

    fn on_path_validated(&mut self, q: PathId, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).view().cc.contains_key(q),
            old(self).view().cc[q].epoch < u32::MAX,
            old(b).n() >= x_rec(0),
        ensures
            final(self).wf(),
            rec_step_validated(old(self).view(), final(self).view(), q),
            old(b).n() - final(b).n() <= x_rec(0),
        final(b).asked() <= old(b).asked(),
    ;

    /// The bytes a non-probe in-flight packet on `q` may take (P-cc, OD3, D9).
    fn send_room(&self, q: PathId, Tracked(b): Tracked<&mut Budget>) -> (r: u64)
        requires
            self.wf(),
            self.view().cc.contains_key(q),
            old(b).n() >= x_rec(0),
        ensures
            r == send_room_spec(self.view(), q),
            old(b).n() - final(b).n() <= x_rec(0),
        final(b).asked() <= old(b).asked(),
    ;

    /// Whether a probe can be armed (D9, §6.2.2.1).
    fn probe_ok(&self, budget: u64, min_len: u64, validated: bool, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_rec(0),
        ensures
            r == probe_ok_spec(self.view(), budget, min_len, validated),
            old(b).n() - final(b).n() <= x_rec(0),
        final(b).asked() <= old(b).asked(),
    ;

    /// A packet of space `k` sent on `q` (`in_flight`: ack-eliciting or padded, RFC 9002 §2). P-cc: a non-probe in-flight
    /// packet fits the window and the burst limit; a probe needs only a free record (§7.5).
    fn on_sent(
        &mut self,
        k: PacketKind,
        pn: u64,
        time: u64,
        q: PathId,
        size: u64,
        in_flight: bool,
        probe: bool,
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            old(self).wf(),
            old(self).view().cc.contains_key(q),
            size <= MAX_DATAGRAM,
            in_flight ==> old(self).view().records_total < MAX_RECORDS,
            in_flight ==> old(self).view().space_gen[sp(k)] == 0,
            in_flight && !probe ==> size <= cc_room_spec(old(self).view(), q),
            old(b).n() >= x_rec(0),
        ensures
            final(self).wf(),
            rec_step_sent(old(self).view(), final(self).view(), k, pn, time, q, size, in_flight, probe),
            old(b).n() - final(b).n() <= x_rec(0),
        final(b).asked() <= old(b).asked(),
    ;

    /// An RTT sample of space `k` on path `q` (D5: the connection takes it only when §5.1 allows), with the peer's
    /// reported delay `ack_delay` and `max_ack_delay` `mad`.
    fn on_ack_sample(
        &mut self,
        k: PacketKind,
        q: PathId,
        latest: u64,
        ack_delay: u64,
        mad: u64,
        now: u64,
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            old(self).wf(),
            old(self).view().rtt.contains_key(q),
            // R4: the clock does not go back past a record still held.
            !old(self).view().rtt[q].has_sample ==> sent_by(old(self).view().backlog, q, now),
            old(b).n() >= x_rec(0),
        ensures
            final(self).wf(),
            rec_step_sample(old(self).view(), final(self).view(), k, q, latest, ack_delay, mad, now),
            old(b).n() - final(b).n() <= x_rec(0),
        final(b).asked() <= old(b).asked(),
    ;

    /// An ACK frame newly acknowledged a packet (the server's case: the backoff always resets).
    fn on_ack_newly(&mut self, k: PacketKind, now: u64, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_rec(0),
        ensures
            final(self).wf(),
            rec_step_newly(old(self).view(), final(self).view(), k, now),
            old(b).n() - final(b).n() <= x_rec(0),
        final(b).asked() <= old(b).asked(),
    ;

    /// An ACK frame of space `k` covered the ACK-only slot's packet (D5): a later frame cannot sample from it.
    fn ack_only_clear(&mut self, k: PacketKind, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_rec(0),
        ensures
            final(self).wf(),
            rec_step_ack_only_clear(old(self).view(), final(self).view(), k),
            old(b).n() - final(b).n() <= x_rec(0),
        final(b).asked() <= old(b).asked(),
    ;

    /// D6: space `k`'s loss time, computed by its store (the earliest record below the largest acknowledged, plus
    /// `loss_delay`).
    fn set_loss_time(&mut self, k: PacketKind, t: Option<u64>, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_rec(0),
        ensures
            final(self).wf(),
            rec_step_loss_time(old(self).view(), final(self).view(), k, t),
            old(b).n() - final(b).n() <= x_rec(0),
        final(b).asked() <= old(b).asked(),
    ;

    /// §6.1.2's loss delay on the active path.
    fn loss_delay(&self, active: PathId, Tracked(b): Tracked<&mut Budget>) -> (r: u64)
        requires
            self.wf(),
            self.view().rtt.contains_key(active),
            old(b).n() >= x_rec(0),
        ensures
            r == loss_delay_spec(self.view().rtt[active]),
            r >= K_GRANULARITY_US,
            old(b).n() - final(b).n() <= x_rec(0),
        final(b).asked() <= old(b).asked(),
    ;

    /// P-pto: space `k`'s PTO period on the active path.
    fn pto_period(&self, k: PacketKind, active: PathId, mad: u64, Tracked(b): Tracked<&mut Budget>) -> (r: u64)
        requires
            self.wf(),
            self.view().rtt.contains_key(active),
            old(b).n() >= x_rec(0),
        ensures
            r == pto_period_spec(self.view(), active, k, mad),
            r >= K_GRANULARITY_US,
            old(b).n() - final(b).n() <= x_rec(0),
        final(b).asked() <= old(b).asked(),
    ;

    /// D7: the PTO of space `k` fired (armed only with no probe owed there); `others[j]`: space `j` also has records in
    /// flight and every owed probe fits (`probe_ok_all`).
    fn on_pto_fired(&mut self, k: PacketKind, others: [bool; 3], Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_rec(0),
        ensures
            final(self).wf(),
            rec_step_pto_fired(old(self).view(), final(self).view(), k, others@),
            old(b).n() - final(b).n() <= x_rec(0),
        final(b).asked() <= old(b).asked(),
    ;

    /// D7: an owed probe that can no longer go (its `probe_ok` failed, its space was discarded, the connection left
    /// Open) is dropped, so the PTO term of `k` is defined again (P-exit).
    fn drop_probe(&mut self, k: PacketKind, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_rec(0),
        ensures
            final(self).wf(),
            rec_step_drop_probe(old(self).view(), final(self).view(), k),
            old(b).n() - final(b).n() <= x_rec(0),
        final(b).asked() <= old(b).asked(),
    ;

    /// OD3: an input call (`on_datagram`, `on_timeout`) opens a new burst allowance.
    fn burst_reset(&mut self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= x_rec(0),
        ensures
            final(self).wf(),
            rec_step_burst_reset(old(self).view(), final(self).view()),
            old(b).n() - final(b).n() <= x_rec(0),
        final(b).asked() <= old(b).asked(),
    ;

    /// D8: whether `q` is application-limited (§7.8).
    fn set_app_limited(&mut self, q: PathId, limited: bool, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).view().cc.contains_key(q),
            old(b).n() >= x_rec(0),
        ensures
            final(self).wf(),
            rec_step_app_limited(old(self).view(), final(self).view(), q, limited),
            old(b).n() - final(b).n() <= x_rec(0),
        final(b).asked() <= old(b).asked(),
    ;

    /// D6, D18: a batch of space `k`'s records, split out of its store by an ACK frame's range (acknowledged) or the
    /// loss pass (lost), joins the backlog in O(1).
    fn push_batch(
        &mut self,
        k: PacketKind,
        lost: bool,
        tree: Tree<SentRecord>,
        mad: u64,
        recs: Ghost<Seq<SpecRecord>>,
        Tracked(b): Tracked<&mut Budget>,
    )
        requires
            old(self).wf(),
            // R7: the FIFO's room is not the caller's to show; it follows from the counts below (`lemma_push_room`).
            0 < recs@.len(),
            recs@.len() == seq(tree).len(),
            forall|i: int| 0 <= i < recs@.len() ==> rec_matches(#[trigger] seq(tree)[i].1, recs@[i]),
            forall|i: int|
                0 <= i < recs@.len() ==> old(self).view().cc.contains_key(#[trigger] recs@[i].path) && recs@[i].size
                    <= MAX_DATAGRAM,
            // R2: a search tree of records with exact frame buffers (D10, D19), each sent in its slot's epoch or an
            // earlier one (D13).
            avl_wf(tree),
            forall|i: int| 0 <= i < seq(tree).len() ==> (#[trigger] seq(tree)[i]).1.rec_ok(),
            forall|i: int|
                0 <= i < recs@.len() ==> (#[trigger] recs@[i]).epoch <= old(self).view().cc[recs@[i].path].epoch,
            // R2: the records were counted by `on_sent` in space `k` and are not already in the backlog (P-acct):
            // their count and bytes fit what the space holds outside the backlog, and what stays outside averages at
            // most a datagram per record.
            bl_count(old(self).view(), k) + recs@.len() <= old(self).view().space_count[sp(k)],
            forall|q: PathId|
                bl_bytes(old(self).view(), k, q) + bytes_on(recs@, q) <= #[trigger] sb(old(self).view(), sp(k), q),
            forall|q: PathId|
                #[trigger] sb(old(self).view(), sp(k), q) - bl_bytes(old(self).view(), k, q) - bytes_on(recs@, q)
                    <= MAX_DATAGRAM * (old(self).view().space_count[sp(k)] - bl_count(old(self).view(), k)
                    - recs@.len()),
            old(b).n() >= x_rec(0),
        ensures
            final(self).wf(),
            rec_step_push(old(self).view(), final(self).view(), k, lost, recs@, mad),
            old(b).n() - final(b).n() <= x_rec(0),
        final(b).asked() <= old(b).asked(),
    ;

    /// D11: space `k` discarded (Initial or Handshake with its keys; 1-RTT at Closed, N8); its store moves to the
    /// teardown in O(1).
    fn on_discard(&mut self, k: PacketKind, store: Tree<SentRecord>, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).view().space_gen[sp(k)] < u32::MAX,
            // R3: keys are discarded once per space (RFC 9001 §4.9); the store is a search tree of exact records, and
            // with the space's live backlog it is what `space_count[k]` counts.
            old(self).view().space_gen[sp(k)] == 0,
            avl_wf(store),
            forall|i: int| 0 <= i < seq(store).len() ==> (#[trigger] seq(store)[i]).1.rec_ok(),
            seq(store).len() + bl_count(old(self).view(), k) <= old(self).view().space_count[sp(k)],
            old(b).n() >= x_rec(0),
        ensures
            final(self).wf(),
            rec_step_discard(old(self).view(), final(self).view(), k, seq(store).len()),
            old(b).n() - final(b).n() <= x_rec(0),
        final(b).asked() <= old(b).asked(),
    ;

    /// D18: one step of the backlog at `now` (`mad` for §7.6.1's duration). It returns the record it processed, whose
    /// frames the connection reports acknowledged or lost (D19: at most `MAX_REC_FRAMES` of them); while the backlog
    /// is not empty the measure falls.
    fn pump_step(&mut self, mad: u64, now: u64, Tracked(b): Tracked<&mut Budget>) -> (r: Option<(bool, SentRecord)>)
        requires
            old(self).wf(),
            old(b).n() >= x_rec(2),
        ensures
            final(self).wf(),
            rec_step_pump(old(self).view(), final(self).view(), mad, now),
            match (r, pump_report(old(self).view())) {
                (None, None) => true,
                (Some((l, p)), Some((l2, rec))) => l == l2 && rec_matches(p, rec) && p.rec_ok(),
                _ => false,
            },
            rec_has_backlog(old(self).view()) ==> rec_measure(final(self).view()) < rec_measure(old(self).view()),
            old(b).n() - final(b).n() <= x_rec(2),
        final(b).asked() <= old(b).asked(),
    ;

    fn has_backlog(&self, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(b).n() >= x_rec(0),
        ensures
            r == rec_has_backlog(self.view()),
            old(b).n() - final(b).n() <= x_rec(0),
        final(b).asked() <= old(b).asked(),
    ;
}

// =====================================================================================================================
// The satisfiability witness (§7.3)
// =====================================================================================================================

/// The record the witness sends and then has acknowledged: 1200 bytes on path 0, ack-eliciting.
pub open spec fn sat_rec() -> SpecRecord {
    SpecRecord {
        pn: 0,
        time: 0,
        path: 0,
        size: MAX_DATAGRAM as u64,
        ack_eliciting: true,
        epoch: 0,
        path_datagram: false,
        acked_before: false,
        frames: seq![],
    }
}

/// The witness's chain from `v0 = rec_init(0)`: the record sent (`v1`), pushed as an acknowledged batch (`v2`),
/// processed (`v3`). Each is its relation's own expression.
pub open spec fn sat_v1() -> SpecRecovery {
    let old = rec_init(0);
    let i = 0int;
    let q = 0u64;
    let size = MAX_DATAGRAM as u64;
    SpecRecovery {
        cc: old.cc.insert(q, SpecPathCc { bytes_in_flight: (old.cc[q].bytes_in_flight + size) as u64, ..old.cc[q] }),
        space_bytes: old.space_bytes.update(i, old.space_bytes[i].insert(q, (sb(old, i, q) + size) as u64)),
        space_count: old.space_count.update(i, old.space_count[i] + 1),
        records_total: old.records_total + 1,
        mark_next: old.mark_next.update(i, false),
        last_sent: old.last_sent.update(i, 0),
        burst_sent: sat_add(old.burst_sent, size),
        probes_owed: old.probes_owed,
        probe_first: old.probe_first,
        ..old
    }
}

/// `sat_v1` once a packet is received: a new burst allowance (RFC 9002 §7.7).
pub open spec fn sat_v1r() -> SpecRecovery {
    SpecRecovery { burst_sent: 0, ..sat_v1() }
}

pub open spec fn sat_batch() -> SpecRecBatch {
    SpecRecBatch { lost: false, space: 0, gen: 0, records: seq![sat_rec()], next: 0, floor: 0, est: rec_init(0).rtt, mad: 0 }
}

pub open spec fn sat_v2() -> SpecRecovery {
    SpecRecovery { backlog: sat_v1().backlog.push(sat_batch()), ..sat_v1() }
}

pub open spec fn sat_v3() -> SpecRecovery {
    SpecRecovery { backlog: sat_v2().backlog.skip(1), ..pump_account(sat_v2(), sat_batch(), sat_rec(), 0) }
}

/// The acknowledged record's `SentRecord` with frame buffer `f`, in a one-node store.
pub open spec fn sat_tree_of(f: byteq::capvec::CapVec<crate::sent::RecFrame>) -> Tree<SentRecord> {
    Some(
        Box::new(
            byteq::avl::Node {
                key: 0,
                val: SentRecord {
                    pn: 0,
                    time: 0,
                    size: MAX_DATAGRAM as u64,
                    path: 0,
                    epoch: 0,
                    ack_eliciting: true,
                    path_datagram: false,
                    acked_before: false,
                    frames: f,
                },
                h: 1,
                left: None,
                right: None,
            },
        ),
    )
}

pub open spec fn sat_tree() -> Tree<SentRecord> {
    sat_tree_of(arbitrary())
}

proof fn lemma_sat_rec_v0()
    ensures
        rec_inv(rec_init(0)),
        rec_inv(SpecRecovery {
            rtt: rec_init(0).rtt.insert(1, rtt_init()),
            cc: rec_init(0).cc.insert(1, cc_init(0)),
            ..rec_init(0)
        }),
{
    let v = rec_init(0);
    assert(v.cc.dom() =~= set![0u64]);
    assert(v.rtt.dom() =~= set![0u64]);
    assert(set![0u64].len() == 1) by {
        assert(set![0u64] =~= Set::<u64>::empty().insert(0));
    }
    let w = SpecRecovery { rtt: v.rtt.insert(1, rtt_init()), cc: v.cc.insert(1, cc_init(0)), ..v };
    assert(w.cc.dom() =~= set![0u64, 1u64]);
    assert(w.rtt.dom() =~= set![0u64, 1u64]);
    assert(set![0u64, 1u64].len() == 2) by {
        assert(set![0u64, 1u64] =~= Set::<u64>::empty().insert(0).insert(1));
    }
}

/// `rec_init(0)` once the Initial and Handshake spaces were discarded (`rec_completed`).
pub open spec fn sat_rec_done() -> SpecRecovery {
    SpecRecovery { space_gen: seq![1, 1, 0], ..rec_init(0) }
}

pub proof fn lemma_sat_rec_chain()
    ensures
        rec_weight(sat_v1()) == rec_weight(sat_v2()),
        rec_weight(sat_v3()) < rec_weight(sat_v2()),
        rec_step_sent(rec_init(0), sat_v1(), PacketKind::Initial, 0, 0, 0, MAX_DATAGRAM as u64, true, false),
        MAX_DATAGRAM <= send_room_spec(rec_init(0), 0),
        rec_inv(sat_v1()),
        rec_inv(sat_v1r()),
        rec_weight(sat_v1r()) == rec_weight(sat_v1()),
        rec_step_burst_reset(sat_v1(), sat_v1r()),
        rec_step_push(sat_v1(), sat_v2(), PacketKind::Initial, false, seq![sat_rec()], 0),
        rec_inv(sat_v2()),
        seq(sat_tree()).len() == 1,
        // R6: the record's frames are its buffer's; an empty one (`sat_rec_tree` builds it) matches `sat_rec`.
        forall|f: byteq::capvec::CapVec<crate::sent::RecFrame>|
            f@ == Seq::<crate::sent::RecFrame>::empty() ==> rec_matches(#[trigger] seq(sat_tree_of(f))[0].1, sat_rec()),
        rec_step_pump(sat_v2(), sat_v3(), 0, 0),
        pump_report(sat_v2()) == Some((false, sat_rec())),
        rec_measure(sat_v3()) < rec_measure(sat_v2()),
        rec_inv(sat_v3()),
        // RFC 9002 §6.2.2: the handshake's completion, from `rec_init(0)`.
        rec_completed(rec_init(0), sat_rec_done(), true, true),
        rec_measure(sat_rec_done()) == rec_measure(rec_init(0)),
        rec_measure(sat_v1()) == rec_measure(sat_rec_done()),
        burst_ok(sat_rec_done(), true),
{
    lemma_sat_rec_v0();
    let v0 = rec_init(0);
    let vd = sat_rec_done();
    lemma_burst_open(vd);
    assert(seq![sat_rec()].last() == sat_rec());
    assert(sat_v1().acked_sent.update(0, max64(sat_v1().acked_sent[0], 0)) =~= sat_v1().acked_sent);
    assert(rec_completed(v0, vd, true, true)) by {
        reveal(rec_completed);
        let m = SpecRecovery { space_gen: seq![1, 0, 0], ..v0 };
        let cc = |v: SpecRecovery, i: int| Map::new(
            v.cc.dom(),
            |q: PathId| SpecPathCc { bytes_in_flight: sub0(v.cc[q].bytes_in_flight, sb(v, i, q)), ..v.cc[q] },
        );
        assert(cc(v0, 0) =~= v0.cc);
        assert(cc(m, 1) =~= m.cc);
        assert forall|i: int| 0 <= i < 2 implies #[trigger] v0.space_bytes.update(i, Map::empty()) =~= v0.space_bytes by {
            assert(v0.space_bytes[i] == Map::<PathId, u64>::empty());
        }
        assert forall|i: int| 0 <= i < 2 implies #[trigger] v0.loss_time.update(i, None) =~= v0.loss_time
            && v0.last_sent.update(i, 0) =~= v0.last_sent && v0.probes_owed.update(i, 0) =~= v0.probes_owed
            && v0.ack_only_last.update(i, None) =~= v0.ack_only_last && v0.mark_next.update(i, false) =~= v0.mark_next
            && v0.space_count.update(i, 0) =~= v0.space_count by {}
        assert(v0.space_gen.update(0, 1) =~= m.space_gen);
        assert(m.space_gen.update(1, 1) =~= vd.space_gen);
        assert(rec_discard_if(v0, m, PacketKind::Initial, 0, true));
        assert(rec_discard_if(m, vd, PacketKind::Handshake, 0, true));
    }
    assert(!lost_pending(v0));
    let v1 = sat_v1();
    assert(v1.cc.dom() =~= v0.cc.dom());
    assert(v1.space_bytes[0].contains_key(0));
    let v2 = sat_v2();
    assert(v2.backlog =~= seq![sat_batch()]);
    let t = sat_tree();
    assert(seq(t) =~= seq![(0u64, t.unwrap().val)]) by {
        assert(seq::<SentRecord>(None) =~= Seq::empty());
    }
    assert forall|f: byteq::capvec::CapVec<crate::sent::RecFrame>|
        f@ == Seq::<crate::sent::RecFrame>::empty() implies rec_matches(
        #[trigger] seq(sat_tree_of(f))[0].1,
        sat_rec(),
    ) by {
        let tf = sat_tree_of(f);
        assert(seq(tf) =~= seq![(0u64, tf.unwrap().val)]) by {
            assert(seq::<SentRecord>(None) =~= Seq::empty());
        }
    }
    let v3 = sat_v3();
    // `rec_weight`: v1 and v2 count the record twice (its space's count); the pump drops it.
    assert(stale_left(v1) == 0);
    assert(stale_left(v2) == 0) by {
        reveal_with_fuel(stale_left_s, 2);
        assert(v2.backlog.skip(1) =~= Seq::<SpecRecBatch>::empty());
    }
    assert(v3.backlog =~= Seq::<SpecRecBatch>::empty());
    assert(stale_left(v3) == 0);
    assert(sat_v1r().backlog == v1.backlog && sat_v1r().space_gen == v1.space_gen);
    assert(stale_left(sat_v1r()) == 0);
    assert forall|i: int, q: u64| #[trigger] sb(sat_v1r(), i, q) == sb(v1, i, q) by {}
    assert(v3.teardown == v1.teardown && v2.teardown == v1.teardown);
    assert(v3.space_count == v1.space_count.update(0, 0));
    assert(v3.cc.dom() =~= v0.cc.dom());
    assert(backlog_left(v3.backlog) == 0);
    assert(v2.backlog.skip(1) =~= Seq::<SpecRecBatch>::empty());
    assert(backlog_left(v2.backlog) == 1);
}

/// The amended requires (R2-R4) hold of the witness's inputs: the push of `sat_v1`'s one record, the discard of its
/// space with an empty store, a first RTT sample with an empty backlog.
proof fn lemma_sat_rec_amended()
    ensures
        avl_wf(sat_tree()),
        sat_rec().epoch <= sat_v1().cc[sat_rec().path].epoch,
        bl_count(sat_v1(), PacketKind::Initial) + 1 <= sat_v1().space_count[0],
        forall|q: PathId|
            bl_bytes(sat_v1(), PacketKind::Initial, q) + bytes_on(seq![sat_rec()], q) <= #[trigger] sb(sat_v1(), 0, q),
        forall|q: PathId|
            #[trigger] sb(sat_v1(), 0, q) - bl_bytes(sat_v1(), PacketKind::Initial, q) - bytes_on(seq![sat_rec()], q)
                <= MAX_DATAGRAM * (sat_v1().space_count[0] - bl_count(sat_v1(), PacketKind::Initial) - 1),
        avl_wf::<SentRecord>(None),
        seq::<SentRecord>(None).len() + bl_count(sat_v1(), PacketKind::Initial) <= sat_v1().space_count[0],
        sat_v1().space_gen[0] == 0,
        sent_by(rec_init(0).backlog, 0, 0),
{
    let v1 = sat_v1();
    assert(v1.backlog =~= Seq::<SpecRecBatch>::empty());
    assert(seq::<SentRecord>(None) =~= Seq::empty());
    assert(avl_wf::<SentRecord>(None));
    reveal_with_fuel(byteq::avl::wf, 2);
    assert(byteq::avl::keys_lt::<SentRecord>(None, 0) && byteq::avl::keys_gt::<SentRecord>(None, 0));
    let r = seq![sat_rec()];
    assert(r.skip(1) =~= Seq::<SpecRecord>::empty());
    assert forall|q: PathId| bytes_on(r, q) == if q == 0 { 1200nat } else { 0nat } by {
        assert(bytes_on(r.skip(1), q) == 0);
    }
    assert forall|q: PathId| sb(v1, 0, q) == if q == 0 { 1200u64 } else { 0u64 } by {
        assert(v1.space_bytes[0] =~= Map::<PathId, u64>::empty().insert(0, 1200));
    }
}

/// The record `sat_tree` names exists with an exact, empty frame buffer (`rec_ok`, R5/D19): `CapVec`'s fields are
/// closed, so its constructor shows it (as T20's `sat_ConnApi`). Never called; the plain build drops it.
#[cfg(verus_keep_ghost)]
pub fn sat_rec_tree() -> (t: Tree<SentRecord>)
    ensures
        avl_wf(t),
        seq(t).len() == 1,
        rec_matches(seq(t)[0].1, sat_rec()),
        seq(t)[0].1.rec_ok(),
        t == sat_tree_of(seq(t)[0].1.frames),
{
    let frames = byteq::capvec::CapVec::<crate::sent::RecFrame>::new(0);
    let p = SentRecord {
        pn: 0,
        time: 0,
        size: MAX_DATAGRAM as u64,
        path: 0,
        epoch: 0,
        ack_eliciting: true,
        path_datagram: false,
        acked_before: false,
        frames,
    };
    let t = Some(Box::new(byteq::avl::Node { key: 0, val: p, h: 1, left: None, right: None }));
    proof {
        assert(seq::<SentRecord>(None) =~= Seq::empty());
        assert(seq(t) =~= seq![(0u64, p)]);
        assert(frames@ =~= seq![]);
        assert(avl_wf::<SentRecord>(None));
        reveal_with_fuel(byteq::avl::wf, 2);
        assert(byteq::avl::keys_lt::<SentRecord>(None, 0) && byteq::avl::keys_gt::<SentRecord>(None, 0));
    }
    t
}

/// The other relations, each from `rec_init(0)` or `sat_v1()`: the result is its relation's expression and meets
/// `rec_inv`.
proof fn lemma_sat_rec_steps()
    ensures
        ({
            let v0 = rec_init(0);
            let w = SpecRecovery {
                rtt: v0.rtt.insert(0, rtt_init()),
                cc: v0.cc.insert(
                    0,
                    SpecPathCc { bytes_in_flight: v0.cc[0].bytes_in_flight, ..cc_init((v0.cc[0].epoch + 1) as u32) },
                ),
                ..v0
            };
            rec_step_validated(v0, w, 0) && rec_inv(w)
        }),
        ({
            let v0 = rec_init(0);
            let w = SpecRecovery {
                rtt: v0.rtt.insert(0, rtt_update(v0.rtt[0], 1000, rtt_ack_delay(PacketKind::Initial, 0, 25), 0)),
                ..v0
            };
            rec_inv(w)
        }),
        ({
            let v0 = rec_init(0);
            let w = SpecRecovery {
                pto_count: 1,
                probes_owed: Seq::new(
                    3,
                    |j: int|
                        if (j == sp(PacketKind::Initial) || seq![false, false, false][j]) && v0.space_gen[j] == 0 {
                            1nat
                        } else {
                            v0.probes_owed[j]
                        },
                ),
                probe_first: Some(PacketKind::Initial),
                ..v0
            };
            rec_step_pto_fired(v0, w, PacketKind::Initial, seq![false, false, false]) && rec_inv(w)
        }),
        ({
            let old = sat_v1();
            let k = PacketKind::Initial;
            let i = 0int;
            let w = SpecRecovery {
                cc: Map::new(
                    old.cc.dom(),
                    |q: PathId| SpecPathCc { bytes_in_flight: sub0(old.cc[q].bytes_in_flight, sb(old, i, q)), ..old.cc[q] },
                ),
                loss_time: old.loss_time.update(i, None),
                last_sent: old.last_sent.update(i, 0),
                probes_owed: old.probes_owed.update(i, 0),
                probe_first: old.probe_first,
                ack_only_last: old.ack_only_last.update(i, None),
                mark_next: old.mark_next.update(i, false),
                pto_count: 0,
                space_bytes: old.space_bytes.update(i, Map::empty()),
                space_count: old.space_count.update(i, 0),
                space_gen: old.space_gen.update(i, (old.space_gen[i] + 1) as u32),
                teardown: old.teardown + 0,
                burst_sent: 0,
                ..old
            };
            rec_step_discard(old, w, k, 0) && rec_inv(w)
        }),
        loss_delay_spec(rec_init(0).rtt[0]) >= K_GRANULARITY_US,
        pto_period_spec(rec_init(0), 0, PacketKind::Initial, 25) >= K_GRANULARITY_US,
{
    lemma_sat_rec_v0();
    let v0 = rec_init(0);
    let w = SpecRecovery {
        rtt: v0.rtt.insert(0, rtt_init()),
        cc: v0.cc.insert(
            0,
            SpecPathCc { bytes_in_flight: v0.cc[0].bytes_in_flight, ..cc_init((v0.cc[0].epoch + 1) as u32) },
        ),
        ..v0
    };
    assert(w.cc.dom() =~= v0.cc.dom());
    assert(w.rtt.dom() =~= v0.rtt.dom());
    let w2 = SpecRecovery {
        rtt: v0.rtt.insert(0, rtt_update(v0.rtt[0], 1000, rtt_ack_delay(PacketKind::Initial, 0, 25), 0)),
        ..v0
    };
    assert(w2.rtt.dom() =~= v0.rtt.dom());
    lemma_sat_rec_chain();
    let old = sat_v1();
    let w4 = SpecRecovery {
        cc: Map::new(
            old.cc.dom(),
            |q: PathId| SpecPathCc { bytes_in_flight: sub0(old.cc[q].bytes_in_flight, sb(old, 0, q)), ..old.cc[q] },
        ),
        loss_time: old.loss_time.update(0, None),
        last_sent: old.last_sent.update(0, 0),
        probes_owed: old.probes_owed.update(0, 0),
        probe_first: old.probe_first,
        ack_only_last: old.ack_only_last.update(0, None),
        mark_next: old.mark_next.update(0, false),
        pto_count: 0,
        space_bytes: old.space_bytes.update(0, Map::empty()),
        space_count: old.space_count.update(0, 0),
        space_gen: old.space_gen.update(0, (old.space_gen[0] + 1) as u32),
        teardown: old.teardown + 0,
        burst_sent: 0,
        ..old
    };
    assert(w4.cc.dom() =~= old.cc.dom());
    assert(old.cc.dom() =~= v0.cc.dom());
    assert(sat_shl(rtt_base(v0.rtt[0], 25, PacketKind::Initial), 0) == rtt_base(v0.rtt[0], 25, PacketKind::Initial));
}

/// `RecoveryApi`'s satisfiability witness (§7.3): `rec_init(0)` meets `rec_inv`, and each method has an input and a
/// result meeting its ensures under its requires (a call may tick nothing, so every cost clause holds with no work;
/// the queries return their spec values; `on_ack_newly`, `ack_only_clear`, `set_loss_time`, `drop_probe`,
/// `burst_reset` and `set_app_limited` keep `rec_init(0)`'s invariant, which they leave but for a field `rec_inv`
/// reads only through `probe_first`).
pub proof fn sat_RecoveryApi()
    ensures
        rec_inv(rec_init(0)),
        rec_inv(SpecRecovery {
            rtt: rec_init(0).rtt.insert(1, rtt_init()),
            cc: rec_init(0).cc.insert(1, cc_init(0)),
            ..rec_init(0)
        }),
        rec_step_sent(rec_init(0), sat_v1(), PacketKind::Initial, 0, 0, 0, MAX_DATAGRAM as u64, true, false),
        MAX_DATAGRAM <= send_room_spec(rec_init(0), 0),
        rec_inv(sat_v1()),
        rec_step_push(sat_v1(), sat_v2(), PacketKind::Initial, false, seq![sat_rec()], 0),
        seq(sat_tree()).len() == 1,
        // R6: the record's frames are its buffer's; an empty one (`sat_rec_tree` builds it) matches `sat_rec`.
        forall|f: byteq::capvec::CapVec<crate::sent::RecFrame>|
            f@ == Seq::<crate::sent::RecFrame>::empty() ==> rec_matches(#[trigger] seq(sat_tree_of(f))[0].1, sat_rec()),
        rec_inv(sat_v2()),
        rec_step_pump(sat_v2(), sat_v3(), 0, 0),
        pump_report(sat_v2()) == Some((false, sat_rec())),
        rec_measure(sat_v3()) < rec_measure(sat_v2()),
        rec_inv(sat_v3()),
        rec_inv(SpecRecovery { pto_count: 0, ..rec_init(0) }),
        rec_inv(SpecRecovery { ack_only_last: rec_init(0).ack_only_last.update(0, None), ..rec_init(0) }),
        rec_inv(SpecRecovery { loss_time: rec_init(0).loss_time.update(0, Some(1)), ..rec_init(0) }),
        rec_inv(SpecRecovery { probes_owed: rec_init(0).probes_owed.update(0, 0), ..rec_init(0) }),
        rec_inv(SpecRecovery { burst_sent: 0, ..rec_init(0) }),
        rec_inv(SpecRecovery {
            cc: rec_init(0).cc.insert(0, SpecPathCc { app_limited: true, ..rec_init(0).cc[0] }),
            ..rec_init(0)
        }),
        loss_delay_spec(rec_init(0).rtt[0]) >= K_GRANULARITY_US,
        pto_period_spec(rec_init(0), 0, PacketKind::Initial, 25) >= K_GRANULARITY_US,
        // R2-R4 (with `sat_rec_tree` for R5's exact frames).
        avl_wf(sat_tree()),
        sat_rec().epoch <= sat_v1().cc[sat_rec().path].epoch,
        bl_count(sat_v1(), PacketKind::Initial) + 1 <= sat_v1().space_count[0],
        forall|q: PathId|
            bl_bytes(sat_v1(), PacketKind::Initial, q) + bytes_on(seq![sat_rec()], q) <= #[trigger] sb(sat_v1(), 0, q),
        forall|q: PathId|
            #[trigger] sb(sat_v1(), 0, q) - bl_bytes(sat_v1(), PacketKind::Initial, q) - bytes_on(seq![sat_rec()], q)
                <= MAX_DATAGRAM * (sat_v1().space_count[0] - bl_count(sat_v1(), PacketKind::Initial) - 1),
        avl_wf::<SentRecord>(None),
        seq::<SentRecord>(None).len() + bl_count(sat_v1(), PacketKind::Initial) <= sat_v1().space_count[0],
        sat_v1().space_gen[0] == 0,
        sent_by(rec_init(0).backlog, 0, 0),
{
    lemma_sat_rec_v0();
    lemma_sat_rec_chain();
    lemma_sat_rec_steps();
    lemma_sat_rec_amended();
    let v0 = rec_init(0);
    assert(v0.ack_only_last.update(0, None) =~= v0.ack_only_last);
    assert(v0.probes_owed.update(0, 0) =~= v0.probes_owed);
    let w = SpecRecovery { cc: v0.cc.insert(0, SpecPathCc { app_limited: true, ..v0.cc[0] }), ..v0 };
    assert(w.cc.dom() =~= v0.cc.dom());
}

} // verus!
