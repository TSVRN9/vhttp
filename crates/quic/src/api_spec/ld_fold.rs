//! RFC 9002's variables as folds over a connection's whole history (`ld_run`): a path's congestion window and RTT estimate
//! and the PTO backoff are what Appendix A and B compute from the events that move them, and from nothing else.
//!
//! A packet's fate is detected by an ACK or the timer and declared by a later pump step, one packet a step, in the order
//! detected (`theorem_declared_in_order`). The window moves at the declaration. Until then nothing goes out but a probe
//! (`cwnd_gate`): no packet is sent by a window that a loss has ended (`theorem_none_on_stale_window_rfc9002_7_3_2`).
use super::ld_run::*;
use crate::api::ld_timer::*;
use crate::api::recovery::*;
use crate::api_spec::conn_api::*;
use crate::datagram::PathId;
use crate::payload::PacketKind;
use vstd::prelude::*;

verus! {

/// What moves a path's window or RTT estimate. A path is its recovery slot.
pub enum RecEv {
    /// Path `q` starts, or starts again after a validation or an eviction (RFC 9000 §9.4).
    Start { q: PathId, again: bool },
    /// Path `q` sampled a round trip `latest`, the peer's delay `delay` in it, at `now`.
    Sample { q: PathId, latest: u64, delay: u64, now: u64 },
    /// Whether path `q`'s window is underused.
    Limited { q: PathId, on: bool },
    /// Every path's window but `on`'s marked underused.
    Lapse { on: PathId },
    /// Packet `r` declared acknowledged.
    Acked { r: SpecRecord },
    /// Packet `r` declared lost at `now`.
    Lost { r: SpecRecord, now: u64 },
    /// Persistent congestion on the paths `hit`.
    Persist { hit: Set<PathId> },
}

/// A window without its bytes in flight, which are the packets' (`theorem_window_rfc9002_7`).
pub open spec fn window(c: SpecPathCc) -> SpecPathCc {
    SpecPathCc { bytes_in_flight: 0, ..c }
}

/// Path `q`'s window after `e` (RFC 9002 B.4 to B.8).
pub open spec fn window_ev(c: SpecPathCc, q: PathId, e: RecEv) -> SpecPathCc {
    match e {
        RecEv::Start { q: p, again } if p == q => cc_init(if again { (c.epoch + 1) as u32 } else { 0 }),
        RecEv::Limited { q: p, on } if p == q => SpecPathCc { app_limited: on, ..c },
        RecEv::Lapse { on } if on != q => SpecPathCc { app_limited: true, ..c },
        RecEv::Acked { r } if r.path == q => window(cc_on_acked(c, r)),
        RecEv::Lost { r, now } if r.path == q => window(cc_on_lost(c, r, now)),
        //= https://www.rfc-editor.org/rfc/rfc9002#section-7.6.2
        //# When persistent congestion is declared, the sender's congestion
        //# window MUST be reduced to the minimum congestion window
        //# (kMinimumWindow), similar to a TCP sender's response on an RTO
        //# [RFC5681].
        RecEv::Persist { hit } if hit.contains(q) => SpecPathCc { cwnd: MIN_CWND, recovery_start: None, ca_acked: 0, ..c },
        _ => c,
    }
}

/// Path `q`'s RTT estimate after `e` (RFC 9002 §5, A.7).
pub open spec fn rtt_ev(r: SpecPathRtt, q: PathId, e: RecEv) -> SpecPathRtt {
    match e {
        RecEv::Start { q: p, .. } if p == q => rtt_init(),
        RecEv::Sample { q: p, latest, delay, now } if p == q => rtt_update(r, latest, delay, now),
        //= https://www.rfc-editor.org/rfc/rfc9002#section-5.2
        //# Endpoints SHOULD set the min_rtt to the newest RTT sample after
        //# persistent congestion is established.
        RecEv::Persist { hit } if hit.contains(q) => SpecPathRtt { min: r.latest, ..r },
        _ => r,
    }
}

pub open spec fn window_run(es: Seq<RecEv>, q: PathId) -> SpecPathCc
    decreases es.len(),
{
    if es.len() == 0 { cc_init(0) } else { window_ev(window_run(es.drop_last(), q), q, es.last()) }
}

pub open spec fn rtt_run(es: Seq<RecEv>, q: PathId) -> SpecPathRtt
    decreases es.len(),
{
    if es.len() == 0 { rtt_init() } else { rtt_ev(rtt_run(es.drop_last(), q), q, es.last()) }
}

/// The paths on which the take of the next record of the lost batch `b`, in `v`, shows persistent congestion (§7.6.2).
pub open spec fn persists(v: SpecRecovery, b: SpecRecBatch) -> Set<PathId> {
    v.cc.dom().filter(|q: PathId| pc_hit(pc_before(b), pc_upto(b), q, v.cc[q], pc_rtt(v.rtt[q], b.floor), est_dur(b.est, q, b.mad)))
}

/// The events of step `act` from `v`.
pub open spec fn act_evs(v: SpecRecovery, act: LdAct) -> Seq<RecEv> {
    match act {
        LdAct::Path { q } => seq![RecEv::Start { q, again: false }],
        LdAct::Reset { q } => seq![RecEv::Start { q, again: true }],
        LdAct::Limited { q } => seq![RecEv::Limited { q, on: under_used(v, q) }],
        LdAct::Lapse { on } => seq![RecEv::Lapse { on }],
        LdAct::Sample { k, r, ack_delay, mad, now } => seq![
            RecEv::Sample { q: r.path, latest: sub0(now, r.time), delay: rtt_ack_delay(k, ack_delay, mad), now },
        ],
        LdAct::Pump { mad, now } => match controller_takes(v) {
            Some((lost, r)) => {
                let b = v.backlog[0];
                let e = if lost { RecEv::Lost { r, now } } else { RecEv::Acked { r } };
                if lost && pc_takes(b) {
                    seq![e, RecEv::Persist { hit: if pc_due(v, b) { persists(pump_mid(v, b, r, now), b) } else { Set::empty() } }]
                } else {
                    seq![e]
                }
            },
            None => Seq::empty(),
        },
        _ => Seq::empty(),
    }
}

/// The events of the first `m` steps.
pub open spec fn events(r: LdRun, m: int) -> Seq<RecEv>
    decreases m,
{
    if m <= 0 { Seq::empty() } else { events(r, m - 1) + act_evs(r.at(m - 1).v, r.steps[m - 1].act) }
}

/// `x` after the events `es`.
spec fn window_evs(x: SpecPathCc, q: PathId, es: Seq<RecEv>) -> SpecPathCc {
    if es.len() == 0 { x } else if es.len() == 1 { window_ev(x, q, es[0]) } else { window_ev(window_ev(x, q, es[0]), q, es[1]) }
}

spec fn rtt_evs(x: SpecPathRtt, q: PathId, es: Seq<RecEv>) -> SpecPathRtt {
    if es.len() == 0 { x } else if es.len() == 1 { rtt_ev(x, q, es[0]) } else { rtt_ev(rtt_ev(x, q, es[0]), q, es[1]) }
}

proof fn lemma_runs_push(a: Seq<RecEv>, e: RecEv, q: PathId)
    ensures
        window_run(a.push(e), q) == window_ev(window_run(a, q), q, e),
        rtt_run(a.push(e), q) == rtt_ev(rtt_run(a, q), q, e),
{
    hide(window_ev);
    hide(rtt_ev);
    assert(a.push(e).drop_last() =~= a);
}

proof fn lemma_runs_cat(a: Seq<RecEv>, b: Seq<RecEv>, q: PathId)
    requires
        b.len() <= 2,
    ensures
        window_run(a + b, q) == window_evs(window_run(a, q), q, b),
        rtt_run(a + b, q) == rtt_evs(rtt_run(a, q), q, b),
{
    hide(window_ev);
    hide(rtt_ev);
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_runs_push(a, b[0], q);
        if b.len() == 1 {
            assert(a + b =~= a.push(b[0]));
        } else {
            lemma_runs_push(a.push(b[0]), b[1], q);
            assert(a + b =~= a.push(b[0]).push(b[1]));
        }
    }
}

/// `lemma_pump_evs` for the RTT estimate.
proof fn lemma_pump_rtt(v: SpecRecovery, w: SpecRecovery, mad: u64, now: u64, q: PathId)
    requires
        rec_inv(v),
        rec_step_pump(v, w, mad, now),
    ensures
        v.cc.contains_key(q) ==> w.rtt[q] == rtt_evs(v.rtt[q], q, act_evs(v, LdAct::Pump { mad, now })),
{
    hide(pc_declared);
    if v.teardown == 0 && v.backlog.len() > 0 {
        let b = v.backlog[0];
        assert(v.cc.contains_key(b.records[b.next as int].path));
    }
}

/// One packet of a batch accounted: the window of path `q` moves by its event.
proof fn lemma_account_ev(v: SpecRecovery, b: SpecRecBatch, r: SpecRecord, now: u64, q: PathId)
    requires
        v.cc.contains_key(r.path),
        v.cc.contains_key(q),
    ensures
        pump_account(v, b, r, now).cc.dom() =~= v.cc.dom(),
        window(pump_account(v, b, r, now).cc[q]) == window_ev(window(v.cc[q]), q, if b.lost { RecEv::Lost { r, now } } else {
            RecEv::Acked { r }
        }),
{
}

/// A lost batch done, from `m`: the window of path `q` moves by the persistent congestion found.
proof fn lemma_persist_ev(m: SpecRecovery, done: SpecRecovery, b: SpecRecBatch, q: PathId)
    requires
        m.cc.contains_key(q),
        done == (SpecRecovery { backlog: done.backlog, ..m }),
    ensures
        pc_apply(done, pc_before(b), pc_upto(b), b.floor, b.est, b.mad).cc.dom() == m.cc.dom(),
        window(pc_apply(done, pc_before(b), pc_upto(b), b.floor, b.est, b.mad).cc[q]) == window_ev(window(m.cc[q]), q, RecEv::Persist { hit: persists(m, b) }),
{
    hide(pc_declared);
    assert(pc_apply(done, pc_before(b), pc_upto(b), b.floor, b.est, b.mad).cc.dom() =~= m.cc.dom());
}

proof fn lemma_persist_dom(done: SpecRecovery, b: SpecRecBatch)
    ensures
        pc_apply(done, pc_before(b), pc_upto(b), b.floor, b.est, b.mad).cc.dom() =~= done.cc.dom(),
{
}

/// `lemma_pump_window` where the packet `r` of the front batch `b` is the controller's.
proof fn lemma_pump_live(v: SpecRecovery, w: SpecRecovery, b: SpecRecBatch, r: SpecRecord, mad: u64, now: u64, q: PathId)
    requires
        rec_step_pump(v, w, mad, now),
        v.teardown == 0 && v.backlog.len() > 0,
        b == v.backlog[0] && r == b.records[b.next as int],
        b.lost || b.gen == v.space_gen[b.space as int],
        v.cc.contains_key(r.path),
    ensures
        w.cc.contains_key(q) == v.cc.contains_key(q),
        v.cc.contains_key(q) ==> window(w.cc[q]) == window_evs(window(v.cc[q]), q, act_evs(v, LdAct::Pump { mad, now })),
{
    hide(pc_apply);
    hide(window_ev);
    hide(persists);
    hide(pump_mid);
    let m = pump_mid(v, b, r, now);
    let done = SpecRecovery {
        backlog: if b.next + 1 >= b.records.len() {
            v.backlog.skip(1)
        } else {
            v.backlog.update(0, SpecRecBatch { next: b.next + 1, ..b })
        },
        ..m
    };
    lemma_mid_ev(v, b, r, now, q);
    if v.cc.contains_key(q) {
        lemma_persist_ev(m, done, b, q);
        assert(window_ev(window(m.cc[q]), q, RecEv::Persist { hit: Set::empty() }) == window(m.cc[q])) by {
            reveal(window_ev);
        }
    } else {
        lemma_persist_dom(done, b);
    }
}

/// The front record the controller takes: the window of path `q` moves by its event.
proof fn lemma_mid_ev(v: SpecRecovery, b: SpecRecBatch, r: SpecRecord, now: u64, q: PathId)
    requires
        b.lost || b.gen == v.space_gen[b.space as int],
        v.cc.contains_key(r.path),
    ensures
        pump_mid(v, b, r, now).cc.dom() =~= v.cc.dom(),
        v.cc.contains_key(q) ==> window(pump_mid(v, b, r, now).cc[q]) == window_ev(window(v.cc[q]), q, if b.lost { RecEv::Lost { r, now } } else {
            RecEv::Acked { r }
        }),
{
    if v.cc.contains_key(q) && b.gen == v.space_gen[b.space as int] {
        lemma_account_ev(v, b, r, now, q);
    }
}

/// `lemma_pump_evs` for the window.
proof fn lemma_pump_window(v: SpecRecovery, w: SpecRecovery, mad: u64, now: u64, q: PathId)
    requires
        rec_inv(v),
        rec_step_pump(v, w, mad, now),
    ensures
        w.cc.contains_key(q) == v.cc.contains_key(q),
        v.cc.contains_key(q) ==> window(w.cc[q]) == window_evs(window(v.cc[q]), q, act_evs(v, LdAct::Pump { mad, now })),
{
    if v.teardown == 0 && v.backlog.len() > 0 {
        let b = v.backlog[0];
        let r = b.records[b.next as int];
        assert(v.cc.contains_key(r.path));
        if b.lost || b.gen == v.space_gen[b.space as int] {
            lemma_pump_live(v, w, b, r, mad, now, q);
        }
    }
}

/// A pump step moves the windows and estimates by its events.
proof fn lemma_pump_evs(v: SpecRecovery, w: SpecRecovery, mad: u64, now: u64, q: PathId)
    requires
        rec_inv(v),
        rec_step_pump(v, w, mad, now),
    ensures
        w.cc.contains_key(q) == v.cc.contains_key(q),
        v.cc.contains_key(q) ==> window(w.cc[q]) == window_evs(window(v.cc[q]), q, act_evs(v, LdAct::Pump { mad, now })),
        v.cc.contains_key(q) ==> w.rtt[q] == rtt_evs(v.rtt[q], q, act_evs(v, LdAct::Pump { mad, now })),
{
    lemma_pump_rtt(v, w, mad, now, q);
    lemma_pump_window(v, w, mad, now, q);
}

/// What a step that is a packet's leaves alone.
pub open spec fn of_packet(act: LdAct) -> bool {
    act is Number || act is Sent || act is Named || act is Acked || act is Lost || act is Evicted || act is Discard
}

#[verifier::spinoff_prover]
proof fn lemma_packet_evs(a: LdState, act: LdAct, b: LdState, q: PathId)
    requires
        ld_step(a, act, b),
        of_packet(act),
    ensures
        act_evs(a.v, act).len() == 0,
        b.v.cc.contains_key(q) == a.v.cc.contains_key(q),
        a.v.cc.contains_key(q) ==> window(b.v.cc[q]) == window(a.v.cc[q]),
        b.v.rtt == a.v.rtt,
{
    hide(rec_act);
    hide(first_lost);
    hide(in_range);
    hide(may_send);
}

#[verifier::spinoff_prover]
proof fn lemma_rec_evs(a: LdState, act: LdAct, b: LdState, q: PathId)
    requires
        rec_act(a.v, b.v, a, act),
        a.v.cc.dom() == a.v.rtt.dom(),
        !(act is Pump),
        b.v.cc.contains_key(q),
    ensures
        !a.v.cc.contains_key(q) ==> act == (LdAct::Path { q }),
        a.v.cc.contains_key(q) ==> window(b.v.cc[q]) == window_evs(window(a.v.cc[q]), q, act_evs(a.v, act)),
        a.v.cc.contains_key(q) ==> b.v.rtt[q] == rtt_evs(a.v.rtt[q], q, act_evs(a.v, act)),
        act == (LdAct::Path { q }) ==> window(b.v.cc[q]) == cc_init(0) && b.v.rtt[q] == rtt_init(),
{
    hide(rec_step_pump);
    hide(rtt_update);
    hide(rtt_ack_delay);
    hide(under_used);
    hide(rfc_loss_at);
    hide(rfc_loss_time_and_space);
    hide(rfc_pto_time_and_space);
    hide(rfc_probe_spaces);
}

/// A step moves the windows and estimates by its events.
proof fn lemma_step_evs(a: LdState, act: LdAct, b: LdState, q: PathId)
    requires
        ld_step(a, act, b),
        ld_fit(a),
        b.v.cc.contains_key(q),
    ensures
        !a.v.cc.contains_key(q) ==> act == (LdAct::Path { q }),
        a.v.cc.contains_key(q) ==> window(b.v.cc[q]) == window_evs(window(a.v.cc[q]), q, act_evs(a.v, act)),
        a.v.cc.contains_key(q) ==> b.v.rtt[q] == rtt_evs(a.v.rtt[q], q, act_evs(a.v, act)),
        act == (LdAct::Path { q }) ==> window(b.v.cc[q]) == cc_init(0) && b.v.rtt[q] == rtt_init(),
{
    hide(rec_step_pump);
    hide(rec_inv);
    hide(window);
    hide(window_ev);
    hide(rtt_ev);
    assert(rec_inv(a.v)) by { reveal(ld_fit); }
    if of_packet(act) {
        lemma_packet_evs(a, act, b, q);
    } else if let LdAct::Pump { mad, now } = act {
        assert(rec_act(a.v, b.v, a, act));
        lemma_pump_evs(a.v, b.v, mad, now, q);
    } else {
        assert(a.v.cc.dom() == a.v.rtt.dom()) by { reveal(rec_inv); }
        lemma_rec_evs(a, act, b, q);
    }
}

proof fn lemma_at(r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
    ensures
        ld_step(r.at(i), r.steps[i].act, r.at(i + 1)),
        ld_fit(r.at(i)),
{
    reveal(ld_ok);
    assert(r.steps[i] == r.steps[i]);
    if i == 0 {
        lemma_ld_init_fit(r.first);
    } else {
        assert(ld_fit(r.steps[i - 1].to));
    }
}

/// A path that joins starts anew, whatever the events before it.
proof fn lemma_started(es: Seq<RecEv>, v: SpecRecovery, q: PathId)
    ensures
        window_run(es + act_evs(v, LdAct::Path { q }), q) == cc_init(0),
        rtt_run(es + act_evs(v, LdAct::Path { q }), q) == rtt_init(),
{
    lemma_runs_cat(es, act_evs(v, LdAct::Path { q }), q);
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.3.1
//# The sender MUST exit slow start and enter a recovery period when a
//# packet is lost or when the ECN-CE count reported by its peer
//# increases.
//
//= https://www.rfc-editor.org/rfc/rfc9002#section-7.3.2
//# On entering a recovery period, a sender MUST set the slow start
//# threshold to half the value of the congestion window when loss is
//# detected.
/// Over the whole connection, a path's window, threshold and recovery period are NewReno's of its declared packets, and its
/// RTT estimate is §5's of its samples.
pub proof fn theorem_window_run_rfc9002_7(r: LdRun, m: int, q: PathId)
    requires
        ld_ok(r),
        0 <= m <= r.steps.len(),
        r.at(m).v.cc.contains_key(q),
    ensures
        window(r.at(m).v.cc[q]) == window_run(events(r, m), q),
        r.at(m).v.rtt[q] == rtt_run(events(r, m), q),
    decreases m,
{
    hide(ld_step);
    hide(window);
    hide(act_evs);
    hide(window_evs);
    hide(rtt_evs);
    assert(window(cc_init(0)) == cc_init(0)) by { reveal(window); }
    if m > 0 {
        let i = m - 1;
        let (a, act) = (r.at(i), r.steps[i].act);
        lemma_at(r, i);
        lemma_step_evs(a, act, r.at(m), q);
        assert(act_evs(a.v, act).len() <= 2) by { reveal(act_evs); }
        lemma_runs_cat(events(r, i), act_evs(a.v, act), q);
        if a.v.cc.contains_key(q) {
            theorem_window_run_rfc9002_7(r, i, q);
        } else {
            lemma_started(events(r, i), a.v, q);
        }
    }
}

/// The PTOs that expired in the first `m` steps since the backoff was last reset: by an ACK that newly acknowledged a packet,
/// or by keys discarded.
pub open spec fn ptos_since(r: LdRun, m: int) -> nat
    decreases m,
{
    if m <= 0 {
        0
    } else {
        match r.steps[m - 1].act {
            LdAct::Newly { .. } | LdAct::Discard { .. } => 0,
            LdAct::Pto { .. } => ptos_since(r, m - 1) + 1,
            _ => ptos_since(r, m - 1),
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.1
//# When a PTO timer expires, the PTO backoff MUST be increased,
//# resulting in the PTO period being set to twice its current value.
//
//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.2
//# When
//# Initial or Handshake keys are discarded, the PTO and loss detection
//# timers MUST be reset, because discarding keys indicates forward
//# progress and the loss detection timer might have been set for a now-
//# discarded packet number space.
/// The backoff is the count of PTOs since its last reset, over the whole connection (at 64 doublings a period is past every
/// time the clock can hold).
pub proof fn theorem_backoff_rfc9002_6_2_1(r: LdRun, m: int)
    requires
        ld_ok(r),
        0 <= m <= r.steps.len(),
    ensures
        r.at(m).v.pto_count == if ptos_since(r, m) < MAX_PTO_SHIFT { ptos_since(r, m) } else { MAX_PTO_SHIFT as nat },
    decreases m,
{
    if m > 0 {
        theorem_backoff_rfc9002_6_2_1(r, m - 1);
        lemma_at(r, m - 1);
        lemma_backoff_step(r.at(m - 1), r.steps[m - 1].act, r.at(m));
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_backoff_step(a: LdState, act: LdAct, b: LdState)
    requires
        ld_step(a, act, b),
    ensures
        b.v.pto_count == match act {
            LdAct::Newly { .. } | LdAct::Discard { .. } => 0u32,
            LdAct::Pto { .. } => if a.v.pto_count < MAX_PTO_SHIFT { (a.v.pto_count + 1) as u32 } else { MAX_PTO_SHIFT },
            _ => a.v.pto_count,
        },
{
    hide(rfc_loss_at);
}

/// A detected packet: its fate, its space and generation.
pub struct Fate {
    pub lost: bool,
    pub space: nat,
    pub gen: u32,
    pub r: SpecRecord,
}

pub open spec fn fates(lost: bool, space: nat, gen: u32, recs: Seq<SpecRecord>) -> Seq<Fate> {
    recs.map_values(|r: SpecRecord| Fate { lost, space, gen, r })
}

/// The packets detected and not declared yet, the oldest first.
pub open spec fn waiting(b: Seq<SpecRecBatch>) -> Seq<Fate>
    decreases b.len(),
{
    if b.len() == 0 {
        Seq::empty()
    } else {
        waiting(b.drop_last()) + fates(b.last().lost, b.last().space, b.last().gen, b.last().records.skip(b.last().next as int))
    }
}

/// The packets step `act` detects from `a`.
pub open spec fn detects(a: LdState, act: LdAct) -> Seq<Fate> {
    match act {
        LdAct::Acked { k, i, j, .. } => fates(false, sp(k) as nat, a.v.space_gen[sp(k)], a.fl[sp(k)].subrange(i, j)),
        LdAct::Lost { k, n, .. } => fates(true, sp(k) as nat, a.v.space_gen[sp(k)], a.fl[sp(k)].take(n)),
        LdAct::Evicted { k, .. } => fates(true, sp(k) as nat, a.v.space_gen[sp(k)], a.fl[sp(k)].subrange(1, 1 + evict_n(a, k))),
        _ => Seq::empty(),
    }
}

/// The packet step `act` takes from the backlog: declared, unless its space's keys were discarded since (§6.4).
pub open spec fn takes(a: LdState, act: LdAct) -> Seq<Fate> {
    if act is Pump && a.v.teardown == 0 && a.v.backlog.len() > 0 {
        let b = a.v.backlog[0];
        seq![Fate { lost: b.lost, space: b.space, gen: b.gen, r: b.records[b.next as int] }]
    } else {
        Seq::empty()
    }
}

pub open spec fn detected(r: LdRun, m: int) -> Seq<Fate>
    decreases m,
{
    if m <= 0 { Seq::empty() } else { detected(r, m - 1) + detects(r.at(m - 1), r.steps[m - 1].act) }
}

pub open spec fn taken(r: LdRun, m: int) -> Seq<Fate>
    decreases m,
{
    if m <= 0 { Seq::empty() } else { taken(r, m - 1) + takes(r.at(m - 1), r.steps[m - 1].act) }
}

/// The queue is its front batch's packets, then the rest's.
proof fn lemma_waiting_split(b: Seq<SpecRecBatch>)
    requires
        b.len() > 0,
    ensures
        waiting(b) == fates(b[0].lost, b[0].space, b[0].gen, b[0].records.skip(b[0].next as int)) + waiting(b.skip(1)),
    decreases b.len(),
{
    let h = fates(b[0].lost, b[0].space, b[0].gen, b[0].records.skip(b[0].next as int));
    let d = b.drop_last();
    if b.len() == 1 {
        assert(b.skip(1) =~= Seq::empty() && d =~= Seq::empty());
        assert(waiting(d) =~= Seq::<Fate>::empty() && waiting(b.skip(1)) =~= Seq::<Fate>::empty());
        assert(waiting(b) =~= h + waiting(b.skip(1)));
    } else {
        lemma_waiting_split(d);
        assert(b.skip(1).drop_last() =~= d.skip(1) && b.skip(1).last() == b.last());
        let t = fates(b.last().lost, b.last().space, b.last().gen, b.last().records.skip(b.last().next as int));
        assert(waiting(b.skip(1)) == waiting(d.skip(1)) + t);
        assert(waiting(b) =~= h + waiting(b.skip(1)));
    }
}

/// The oldest waiting packet is the front batch's next.
#[verifier::spinoff_prover]
proof fn lemma_waiting_front(b: Seq<SpecRecBatch>)
    requires
        b.len() > 0,
        b[0].next < b[0].records.len(),
    ensures
        ({
            let f = Fate { lost: b[0].lost, space: b[0].space, gen: b[0].gen, r: b[0].records[b[0].next as int] };
            &&& b[0].next + 1 >= b[0].records.len() ==> waiting(b) == seq![f] + waiting(b.skip(1))
            &&& waiting(b) == seq![f] + waiting(b.update(0, SpecRecBatch { next: b[0].next + 1, ..b[0] }))
        }),
{
    let x = b[0];
    let y = SpecRecBatch { next: x.next + 1, ..x };
    let f = Fate { lost: x.lost, space: x.space, gen: x.gen, r: x.records[x.next as int] };
    let c = b.update(0, y);
    let w = waiting(b.skip(1));
    lemma_waiting_split(b);
    lemma_waiting_split(c);
    assert(c.skip(1) =~= b.skip(1));
    let g = fates(x.lost, x.space, x.gen, x.records.skip(x.next as int + 1));
    assert(fates(x.lost, x.space, x.gen, x.records.skip(x.next as int)) =~= seq![f] + g);
    assert((seq![f] + g) + w =~= seq![f] + (g + w));
    if x.next + 1 >= x.records.len() {
        assert(g + w =~= w);
    }
}

proof fn lemma_front_open(v: SpecRecovery)
    requires
        rec_inv(v),
        v.backlog.len() > 0,
    ensures
        v.backlog[0].next < v.backlog[0].records.len(),
{
}

/// A push queues its packets last; a pump step takes the oldest; nothing else touches the queue.
#[verifier::spinoff_prover]
pub proof fn lemma_queue_step(a: LdState, act: LdAct, b: LdState)
    requires
        ld_step(a, act, b),
        rec_inv(a.v),
    ensures
        waiting(a.v.backlog) + detects(a, act) == takes(a, act) + waiting(b.v.backlog),
{
    let (p, q) = (a.v.backlog, b.v.backlog);
    let none = Seq::<Fate>::empty();
    if act is Acked || act is Lost || act is Evicted {
        let d = detects(a, act);
        if q == p {
            assert(d =~= none);
        } else {
            assert(q.drop_last() =~= p);
            assert(q.last().records.skip(0) =~= q.last().records);
            assert(waiting(q) =~= waiting(p) + d);
        }
        assert(waiting(p) + d =~= none + waiting(q));
    } else if act is Pump {
        if a.v.teardown == 0 && p.len() > 0 {
            lemma_front_open(a.v);
            lemma_waiting_front(p);
            lemma_pump_queue(a.v, b.v, act->Pump_mad, act->Pump_now);
        } else {
            lemma_pump_queue(a.v, b.v, act->Pump_mad, act->Pump_now);
        }
        assert(waiting(p) + none =~= waiting(p));
        assert(none + waiting(q) =~= waiting(q));
    } else {
        assert(q == p) by { lemma_queue_kept(a, act, b); }
        assert(waiting(p) + none =~= none + waiting(q));
    }
}

pub proof fn lemma_queue_kept(a: LdState, act: LdAct, b: LdState)
    requires
        ld_step(a, act, b),
        !(act is Acked || act is Lost || act is Evicted || act is Pump),
    ensures
        b.v.backlog == a.v.backlog,
{
}

pub proof fn lemma_pump_queue(v: SpecRecovery, w: SpecRecovery, mad: u64, now: u64)
    requires
        rec_step_pump(v, w, mad, now),
    ensures
        v.teardown > 0 || v.backlog.len() == 0 ==> w.backlog == v.backlog,
        v.teardown == 0 && v.backlog.len() > 0 ==> w.backlog == if v.backlog[0].next + 1 >= v.backlog[0].records.len() {
            v.backlog.skip(1)
        } else {
            v.backlog.update(0, SpecRecBatch { next: v.backlog[0].next + 1, ..v.backlog[0] })
        },
{
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.4
//# Endpoints MUST NOT ignore the loss of packets that were sent after
//# the earliest acknowledged packet in a given packet number space.
/// Over the whole connection, the packets detected acknowledged or lost are those taken for the window, in that order and each
/// once, then those still waiting: none is lost sight of, and none counts twice.
pub proof fn theorem_declared_in_order(r: LdRun, m: int)
    requires
        ld_ok(r),
        0 <= m <= r.steps.len(),
    ensures
        detected(r, m) == taken(r, m) + waiting(r.at(m).v.backlog),
    decreases m,
{
    if m > 0 {
        let i = m - 1;
        theorem_declared_in_order(r, i);
        lemma_at(r, i);
        reveal(ld_fit);
        let (a, act, b) = (r.at(i), r.steps[i].act, r.at(m));
        lemma_queue_step(a, act, b);
        let (t, w, d, k) = (taken(r, i), waiting(a.v.backlog), detects(a, act), takes(a, act));
        assert((t + w) + d =~= t + (w + d));
        assert(t + (k + waiting(b.v.backlog)) =~= (t + k) + waiting(b.v.backlog));
    } else {
        assert(detected(r, m) =~= taken(r, m) + waiting(r.at(m).v.backlog));
    }
}

/// Every packet waiting is one of its batch's.
pub proof fn lemma_waiting_in(b: Seq<SpecRecBatch>, x: int)
    requires
        0 <= x < waiting(b).len(),
    ensures
        exists|i: int| 0 <= i < b.len() && (#[trigger] b[i]).lost == waiting(b)[x].lost && b[i].space == waiting(b)[x].space
            && b[i].gen == waiting(b)[x].gen,
    decreases b.len(),
{
    if b.len() > 0 {
        let (d, l) = (b.drop_last(), b.last());
        if x < waiting(d).len() {
            lemma_waiting_in(d, x);
            let i = choose|i: int| 0 <= i < d.len() && (#[trigger] d[i]).lost == waiting(d)[x].lost && d[i].space == waiting(d)[x].space
                && d[i].gen == waiting(d)[x].gen;
            assert(b[i] == d[i]);
        } else {
            assert(b[b.len() - 1] == l);
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.3.2
//# The congestion window MUST be set to the reduced value of
//# the slow start threshold before exiting the recovery period.
//
//= https://www.rfc-editor.org/rfc/rfc9002#section-7.6.2
//# When persistent congestion is declared, the sender's congestion
//# window MUST be reduced to the minimum congestion window
//# (kMinimumWindow), similar to a TCP sender's response on an RTO
//# [RFC5681].
/// No packet but an owed probe is sent by a window that a loss has ended: whatever was detected lost before it is declared, also
/// in a space whose keys were discarded since (§6.4). With `theorem_declared_in_order`, the window it went by is `window_run` over every loss.
pub proof fn theorem_none_on_stale_window_rfc9002_7_3_2(r: LdRun, i: int, k: PacketKind, p: SpecRecord, x: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        r.steps[i].act == (LdAct::Sent { k, r: p, probe: false }),
        p.size > 0,
        0 <= x < waiting(r.at(i).v.backlog).len(),
    ensures
        !waiting(r.at(i).v.backlog)[x].lost,
{
    lemma_at(r, i);
    lemma_waiting_in(r.at(i).v.backlog, x);
    let v = r.at(i).v;
    assert(!lost_pending(v));
}

} // verus!
