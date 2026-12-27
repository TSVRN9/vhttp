//! No time that loss recovery reckons saturates while the clock is under `LONG` microseconds (some 146,000 years): the round trips measured
//! are no longer than the clock (`sampled_by`), so a loss time is a time (`theorem_sane`; RFC 9002 §6.1.2, D6).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::ld_frames::*;
use super::ld_heard::*;
use super::ld_last::*;
use super::ld_path::{lemma_frames_led, no_answer, rx_step};
use super::ld_rtt::lemma_steps_kept;
use super::ld_run::*;
use super::ld_thm::lemma_at;
use super::ld_after::*;
use crate::ack::SpecAck;
use crate::api_spec::conn_api::SpecPathRtt;
use crate::datagram::PathId;
use super::ld_fate::lemma_fit;
use crate::api::recovery::*;
use crate::frame::SpecFrame;
use crate::payload::PacketKind;
use crate::recovery::sat_add;

verus! {

/// 2^62.
pub open spec fn long_time() -> int {
    0x4000_0000_0000_0000
}

/// Every round trip was measured by `t`.
#[verifier::opaque]
pub open spec fn sampled_by(r: LdRun, t: u64) -> bool {
    forall|i: int| 0 <= i < r.steps.len() ==> ((#[trigger] r.steps[i]).act matches LdAct::Sample { now, .. } ==> now <= t)
}

pub proof fn lemma_sampled_new(r: LdRun, t: u64)
    requires
        r.steps.len() == 0,
    ensures
        sampled_by(r, t),
{
    reveal(sampled_by);
}

pub proof fn lemma_sampled_later(r: LdRun, t: u64, t2: u64)
    requires
        sampled_by(r, t),
        t <= t2,
    ensures
        sampled_by(r, t2),
{
    reveal(sampled_by);
}

/// Steps that measure none.
pub proof fn lemma_sampled_on(o: LdRun, n: LdRun, t: u64)
    requires
        sampled_by(o, t),
        n.grew(o),
        forall|i: int| o.steps.len() <= i < n.steps.len() ==> !((#[trigger] n.steps[i]).act is Sample),
    ensures
        sampled_by(n, t),
{
    reveal(sampled_by);
    lemma_grew_refl(n);
    lemma_steps_kept(o, n, n);
    assert forall|i: int| 0 <= i < n.steps.len() implies ((#[trigger] n.steps[i]).act matches LdAct::Sample { now, .. } ==> now <= t) by {
        if i < o.steps.len() {
            assert(o.steps[i] == n.steps[i]);
        }
    }
}

proof fn lemma_clock_step(a: LdState, act: LdAct, b: LdState)
    requires
        ld_step(a, act, b),
    ensures
        a.clock <= b.clock,
        !(act is Sent) ==> a.clock == b.clock,
{
}

/// The clock of a run is its last packet's.
pub proof fn lemma_clock_range(r: LdRun, i: int, j: int)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
    ensures
        r.at(i).clock <= r.at(j).clock,
        (forall|v: int| i <= v < j ==> !((#[trigger] r.steps[v]).act is Sent)) ==> r.at(i).clock == r.at(j).clock,
    decreases j - i,
{
    if i < j {
        lemma_clock_range(r, i, j - 1);
        lemma_at(r, j - 1);
        lemma_clock_step(r.at(j - 1), r.steps[j - 1].act, r.at(j));
    }
}

/// An ACK frame's steps measure at its time.
proof fn lemma_sampled_ack(o: LdRun, n: LdRun, k: PacketKind, a: SpecAck, now: u64, mad: u64, t: u64)
    requires
        ld_ack(o, n, k, a, now, mad),
        sampled_by(o, t),
        now <= t,
    ensures
        sampled_by(n, t),
{
    reveal(ld_ack);
    reveal(ld_by);
    let (m, q) = choose|m: LdRun, q: u64| #[trigger] ld_by(m, n, LdCause::Ack { k, a, now, q, mad }) && did_one(o, m, LdAct::Named { k, largest: a.largest });
    let c = LdCause::Ack { k, a, now, q, mad };
    lemma_heard_one_grew(o, m, LdAct::Named { k, largest: a.largest });
    lemma_sampled_on(o, m, t);
    lemma_steps_kept(o, m, n);
    reveal(sampled_by);
    assert forall|i: int| 0 <= i < n.steps.len() implies ((#[trigger] n.steps[i]).act matches LdAct::Sample { now, .. } ==> now <= t) by {
        if i < m.steps.len() {
            assert(m.steps[i] == n.steps[i]);
        } else {
            assert(caused(c, n.steps[i].act));
        }
    }
}

/// A packet's frames, processed by `t`.
#[verifier::spinoff_prover]
pub proof fn lemma_sampled_frames(o: LdRun, n: LdRun, xs: Seq<(PacketKind, SpecFrame)>, now: u64, tp: AckTp, t: u64)
    requires
        ld_ok(n),
        ld_frames(o, n, xs, now, tp),
        no_answer(xs),
        sampled_by(o, t),
        now <= t && n.now_state().clock <= t,
    ensures
        sampled_by(n, t),
    decreases xs.len(),
{
    reveal_with_fuel(ld_frames, 1);
    if xs.len() == 0 {
        lemma_sampled_idle(o, n, t);
    } else {
        let (a, b) = choose|a: LdRun, b: LdRun| ld_frames(o, a, xs.drop_last(), now, tp) && #[trigger] ld_frame(a, b, xs.last(), now, tp) && ld_idle(b, n);
        lemma_frames_grew(o, a, xs.drop_last(), now, tp);
        lemma_frame_grew(a, b, xs.last(), now, tp);
        lemma_idle_grew(b, n);
        lemma_grew_trans(a, b, n);
        lemma_before(o, a, n);
        lemma_clock_range(n, a.steps.len() as int, n.steps.len() as int);
        assert(no_answer(xs.drop_last())) by {
            assert forall|i: int| 0 <= i < xs.drop_last().len() implies !((#[trigger] xs.drop_last()[i]).1 is PathResponse) by {
                assert(xs.drop_last()[i] == xs[i]);
            }
        }
        lemma_sampled_frames(o, a, xs.drop_last(), now, tp, t);
        assert(!(xs[xs.len() - 1].1 is PathResponse));
        if let SpecFrame::Ack(f) = xs.last().1 {
            lemma_sampled_ack(a, b, xs.last().0, f, clamped(now, a.now_state().clock), tp.mad, t);
        }
        lemma_sampled_idle(b, n, t);
    }
}

pub proof fn lemma_sampled_idle(o: LdRun, n: LdRun, t: u64)
    requires
        ld_idle(o, n),
        sampled_by(o, t),
    ensures
        sampled_by(n, t),
{
    lemma_idle_grew(o, n);
    assert forall|i: int| o.steps.len() <= i < n.steps.len() implies !((#[trigger] n.steps[i]).act is Sample) by {
        reveal(ld_idle);
        assert(no_frames(n.steps[i].act));
    }
    lemma_sampled_on(o, n, t);
}

/// The estimate is no longer than the clock, or the first one.
pub open spec fn short_rtt(r: SpecPathRtt, t: u64) -> bool {
    r.latest <= max64(t, K_INITIAL_RTT_US) && r.smoothed <= max64(t, K_INITIAL_RTT_US)
}

/// The times of a state are times: each estimate is short, and no loss time saturated.
#[verifier::opaque]
pub open spec fn sane(s: LdState, t: u64) -> bool {
    &&& forall|q: PathId| #[trigger] s.v.rtt.contains_key(q) ==> short_rtt(s.v.rtt[q], t)
    &&& forall|k: PacketKind| (#[trigger] s.v.loss_time[sp(k)]) matches Some(x) ==> x < u64::MAX
}

proof fn lemma_short_update(r: SpecPathRtt, latest: u64, d: u64, now: u64, t: u64)
    requires
        short_rtt(r, t),
        latest <= t,
    ensures
        short_rtt(rtt_update(r, latest, d, now), t),
{
}

proof fn lemma_short_delay(r: SpecPathRtt, t: u64, x: u64)
    requires
        short_rtt(r, t),
        t < long_time(),
        x <= t,
    ensures
        sat_add(x, loss_delay_spec(r)) < u64::MAX,
{
}

/// Such a step that measures a round trip.
#[verifier::spinoff_prover]
proof fn lemma_sane_sample(a: LdState, act: LdAct, b: LdState, t: u64)
    requires
        act is Sample,
        ld_step(a, act, b),
        sized(a),
        sane(a, t),
        a.v.cc.dom() == a.v.rtt.dom(),
        forall|k: PacketKind| #[trigger] by_last(a, k),
        a.clock <= t < long_time(),
        act matches LdAct::Sample { now, .. } ==> now <= t,
    ensures
        sane(b, t),
{
    reveal(sane);
    if let LdAct::Sample { k, r, ack_delay, mad, now } = act {
        assert(a.v.cc.dom().contains(r.path) && a.v.rtt.contains_key(r.path));
        lemma_short_update(a.v.rtt[r.path], sub0(now, r.time), rtt_ack_delay(k, ack_delay, mad), now, t);
    }
}

/// Such a step that sets a loss time.
#[verifier::spinoff_prover]
proof fn lemma_sane_time(a: LdState, act: LdAct, b: LdState, t: u64)
    requires
        act is LossTime,
        ld_step(a, act, b),
        sized(a),
        sane(a, t),
        a.v.cc.dom() == a.v.rtt.dom(),
        forall|k: PacketKind| #[trigger] by_last(a, k),
        a.clock <= t < long_time(),
        act matches LdAct::Sample { now, .. } ==> now <= t,
    ensures
        sane(b, t),
{
    reveal(sane);
    if let LdAct::LossTime { k, q } = act {
        let f = a.fl[sp(k)];
        assert(by_last(a, k));
        assert(a.v.rtt.contains_key(q));
        if f.len() > 0 {
            assert(f[0].time <= t);
            lemma_short_delay(a.v.rtt[q], t, f[0].time);
        }
        assert(b.v.rtt == a.v.rtt);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_sane_step(a: LdState, act: LdAct, b: LdState, t: u64)
    requires
        ld_step(a, act, b),
        sized(a),
        sane(a, t),
        a.v.cc.dom() == a.v.rtt.dom(),
        forall|k: PacketKind| #[trigger] by_last(a, k),
        a.clock <= t < long_time(),
        act matches LdAct::Sample { now, .. } ==> now <= t,
    ensures
        sane(b, t),
{
    if act is Sample {
        lemma_sane_sample(a, act, b, t);
    } else if act is LossTime {
        lemma_sane_time(a, act, b, t);
    } else {
        reveal(sane);
    }
}

/// While the clock is short of `long_time`, no time saturated.
pub proof fn theorem_sane(r: LdRun, i: int, t: u64)
    requires
        ld_ok(r),
        sampled_by(r, t),
        r.now_state().clock <= t < long_time(),
        0 <= i <= r.steps.len(),
    ensures
        sane(r.at(i), t),
    decreases i,
{
    if i == 0 {
        reveal(sane);
    } else {
        theorem_sane(r, i - 1, t);
        lemma_at(r, i - 1);
        lemma_sized(r, i - 1);
        lemma_clock_range(r, i - 1, r.steps.len() as int);
        assert(r.at(i - 1).v.cc.dom() == r.at(i - 1).v.rtt.dom()) by {
            lemma_fit(r, i - 1);
        }
        assert forall|k: PacketKind| #[trigger] by_last(r.at(i - 1), k) by {
            theorem_last_sent(r, i - 1, k);
        }
        assert(r.steps[i - 1].act matches LdAct::Sample { now, .. } ==> now <= t) by {
            reveal(sampled_by);
        }
        lemma_sane_step(r.at(i - 1), r.steps[i - 1].act, r.at(i), t);
    }
}

} // verus!
