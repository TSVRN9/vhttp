//! The loss timer is never set later than it must run (RFC 9002 §6.1.2, A.8, A.10): a space's loss time is no later than any packet in
//! flight there was sent, and the time threshold after. So a server that sleeps no longer than its timer says finds every overdue packet.
use vstd::prelude::*;

use crate::ack::SpecAck;
use crate::api::recovery::{loss_delay_spec, sp, AckTp};
use crate::api_spec::conn_api::SpecRecord;
use crate::api_spec::ld_after::*;
use crate::api_spec::ld_heard::acks_new;
use crate::api_spec::ld_last::{lemma_sized, sized};
use crate::api_spec::ld_path::{homed, lemma_homed};
use crate::api_spec::ld_run::*;
use crate::api_spec::ld_thm::lemma_at;
use crate::datagram::PathId;
use crate::payload::PacketKind;

verus! {

/// The packets in flight left in their order, and by the clock.
pub open spec fn aged(s: LdState, k: PacketKind) -> bool {
    let f = s.fl[sp(k)];
    &&& forall|x: int, y: int| 0 <= x < y < f.len() ==> (#[trigger] f[x]).time <= (#[trigger] f[y]).time
    &&& forall|x: int| 0 <= x < f.len() ==> (#[trigger] f[x]).time <= s.clock
}

/// The loss time of `k`, if one is set, is no later than `d` after any packet in flight there, or yet to be, left.
pub open spec fn near(s: LdState, k: PacketKind, d: u64) -> bool {
    s.v.loss_time[sp(k)] matches Some(u) ==> {
        &&& u <= s.clock + d
        &&& forall|x: int| 0 <= x < s.fl[sp(k)].len() ==> u <= (#[trigger] s.fl[sp(k)][x]).time + d
    }
}

/// The step sets the loss time of `k`.
pub open spec fn sets(act: LdAct, k: PacketKind) -> bool {
    act matches LdAct::LossTime { k: j, .. } && sp(j) == sp(k)
}

spec fn sorted(f: Seq<SpecRecord>, c: u64) -> bool {
    &&& forall|x: int, y: int| 0 <= x < y < f.len() ==> (#[trigger] f[x]).time <= (#[trigger] f[y]).time
    &&& forall|x: int| 0 <= x < f.len() ==> (#[trigger] f[x]).time <= c
}

proof fn lemma_sorted_acked(s: Seq<SpecRecord>, i: int, n: int, c: u64)
    requires
        sorted(s, c),
        0 <= i <= n <= s.len(),
    ensures
        sorted(s.subrange(0, i) + first_after_acked(s.subrange(n, s.len() as int)), c),
{
    let t = s.subrange(0, i) + first_after_acked(s.subrange(n, s.len() as int));
    assert forall|x: int| 0 <= x < t.len() implies (#[trigger] t[x]).time == s[if x < i { x } else { x - i + n }].time by {}
    assert forall|x: int, y: int| 0 <= x < y < t.len() implies (#[trigger] t[x]).time <= (#[trigger] t[y]).time by {
        assert(s[if x < i { x } else { x - i + n }].time <= s[if y < i { y } else { y - i + n }].time);
    }
}

proof fn lemma_sorted_skip(s: Seq<SpecRecord>, n: int, c: u64)
    requires
        sorted(s, c),
        0 <= n <= s.len(),
    ensures
        sorted(s.skip(n), c),
{
}

proof fn lemma_sorted_evicted(s: Seq<SpecRecord>, n: int, c: u64)
    requires
        sorted(s, c),
        0 <= n,
        s.len() >= n + 2,
    ensures
        sorted(evict_recs(s, n), c),
{
    let t = evict_recs(s, n);
    lemma_evict_recs(s, n);
    assert forall|x: int| 0 <= x < t.len() implies (#[trigger] t[x]).time == s[if x < 1 { x } else { x + n }].time by {}
    assert forall|x: int, y: int| 0 <= x < y < t.len() implies (#[trigger] t[x]).time <= (#[trigger] t[y]).time by {
        assert(s[if x < 1 { x } else { x + n }].time <= s[if y < 1 { y } else { y + n }].time);
    }
}

/// What a step makes of the packets in flight.
proof fn lemma_flight_step(a: LdState, act: LdAct, b: LdState, k: PacketKind)
    requires
        ld_step(a, act, b),
        sized(a),
    ensures
        a.clock <= b.clock,
        ({
            let (s, t) = (a.fl[sp(k)], b.fl[sp(k)]);
            ||| t == s
            ||| t.len() == 0
            ||| act matches LdAct::Sent { r, .. } && t == s.push(r) && a.clock <= r.time && b.clock == r.time
            ||| act matches LdAct::Acked { i, j: n, .. } && 0 <= i <= n <= s.len() && t == s.subrange(0, i) + first_after_acked(s.subrange(n, s.len() as int))
            ||| act matches LdAct::Lost { n, .. } && 0 <= n <= s.len() && t == s.skip(n)
            ||| act matches LdAct::Evicted { k: j, .. } && s.len() >= evict_n(a, j) + 2 && t == evict_recs(s, evict_n(a, j))
        }),
{
}

#[verifier::spinoff_prover]
proof fn lemma_aged_step(a: LdState, act: LdAct, b: LdState, k: PacketKind)
    requires
        ld_step(a, act, b),
        sized(a),
        aged(a, k),
    ensures
        aged(b, k),
{
    hide(ld_step);
    lemma_flight_step(a, act, b, k);
    let (s, t) = (a.fl[sp(k)], b.fl[sp(k)]);
    assert(sorted(s, a.clock));
    if t != s && t.len() > 0 {
        match act {
            LdAct::Sent { r, .. } => { assert(t == s.push(r)); },
            LdAct::Acked { i, j: n, .. } => { lemma_sorted_acked(s, i, n, a.clock); },
            LdAct::Lost { n, .. } => { lemma_sorted_skip(s, n, a.clock); },
            LdAct::Evicted { k: j, .. } => { lemma_sorted_evicted(s, evict_n(a, j), a.clock); },
            _ => {},
        }
    }
    assert(sorted(t, b.clock));
}

pub proof fn lemma_aged(r: LdRun, i: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
    ensures
        aged(r.at(i), k),
    decreases i,
{
    if i > 0 {
        lemma_aged(r, i - 1, k);
        lemma_sized(r, i - 1);
        lemma_at(r, i - 1);
        lemma_aged_step(r.at(i - 1), r.steps[i - 1].act, r.at(i), k);
    }
}

/// What a step makes of the loss time of `k`, and of what is in flight there.
/// What is in flight left in order (RFC 9000 §12.3).
pub proof fn lemma_times_rise(r: LdRun, i: int, k: PacketKind, x: int, y: int)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
        0 <= x <= y < r.at(i).fl[sp(k)].len(),
    ensures
        r.at(i).fl[sp(k)][x].time <= r.at(i).fl[sp(k)][y].time,
{
    lemma_aged(r, i, k);
    assert(sorted(r.at(i).fl[sp(k)], r.at(i).clock));
}

#[verifier::spinoff_prover]
proof fn lemma_near_step(a: LdState, act: LdAct, b: LdState, k: PacketKind, d: u64)
    requires
        ld_step(a, act, b),
        sized(a) && sized(b),
        near(a, k, d),
        !sets(act, k),
    ensures
        near(b, k, d),
{
    let (s, t) = (a.fl[sp(k)], b.fl[sp(k)]);
    lemma_time_step(a, act, b, k);
    match act {
        LdAct::Acked { k: j, i, j: n, .. } if sp(j) == sp(k) => {
            let tail = s.subrange(n, s.len() as int);
            assert(t == s.subrange(0, i) + first_after_acked(tail));
            assert forall|x: int| 0 <= x < t.len() implies (#[trigger] t[x]).time == s[if x < i { x } else { x - i + n }].time by {}
        },
        LdAct::Lost { k: j, n, .. } if sp(j) == sp(k) => {
            assert forall|x: int| 0 <= x < t.len() implies #[trigger] t[x] == s[x + n] by {}
        },
        LdAct::Evicted { k: j, .. } if sp(j) == sp(k) => {
            lemma_evict_recs(s, evict_n(a, j));
            assert forall|x: int| 0 <= x < t.len() implies (#[trigger] t[x]).time == s[if x < 1 { x } else { x + evict_n(a, j) }].time by {}
        },
        _ => {},
    }
}

/// No other step sets it.
proof fn lemma_time_step(a: LdState, act: LdAct, b: LdState, k: PacketKind)
    requires
        ld_step(a, act, b),
        sized(a),
        !sets(act, k),
    ensures
        b.v.loss_time[sp(k)] == a.v.loss_time[sp(k)] || b.v.loss_time[sp(k)] is None,
{
}

/// The step that sets it.
proof fn lemma_near_set(a: LdState, act: LdAct, b: LdState, k: PacketKind, z: PathId, d: u64)
    requires
        ld_step(a, act, b),
        sized(a),
        aged(a, k),
        sets(act, k),
        a.v.rtt.dom() == set![z],
        loss_delay_spec(a.v.rtt[z]) <= d,
    ensures
        near(b, k, d),
{
    let q = act->LossTime_q;
    assert(a.v.rtt.dom().contains(q));
    assert(q == z);
    let f = a.fl[sp(k)];
    assert(b.fl == a.fl && b.clock == a.clock);
    if f.len() > 0 {
        assert(f[0].time <= a.clock);
        assert forall|x: int| 0 <= x < f.len() implies f[0].time <= (#[trigger] f[x]).time by {}
    }
}

/// One step of a run whose one path is `z`: while the threshold is no more than `d`.
pub proof fn lemma_near_on(r: LdRun, i: int, k: PacketKind, z: PathId, d: u64)
    requires
        ld_ok(r),
        homed(r, z),
        0 <= i < r.steps.len(),
        near(r.at(i), k, d),
        sets(r.steps[i].act, k) ==> loss_delay_spec(r.at(i).v.rtt[z]) <= d,
    ensures
        near(r.at(i + 1), k, d),
{
    lemma_sized(r, i);
    lemma_sized(r, i + 1);
    lemma_at(r, i);
    if sets(r.steps[i].act, k) {
        lemma_homed(r, z, i);
        lemma_aged(r, i, k);
        lemma_near_set(r.at(i), r.steps[i].act, r.at(i + 1), k, z, d);
    } else {
        lemma_near_step(r.at(i), r.steps[i].act, r.at(i + 1), k, d);
    }
}

/// Steps that set none keep it.
pub proof fn lemma_near_still(r: LdRun, i: int, j: int, k: PacketKind, d: u64)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        near(r.at(i), k, d),
        forall|v: int| i <= v < j ==> !sets((#[trigger] r.steps[v]).act, k),
    ensures
        near(r.at(j), k, d),
    decreases j - i,
{
    if i < j {
        lemma_near_still(r, i, j - 1, k, d);
        lemma_sized(r, j - 1);
        lemma_sized(r, j);
        lemma_at(r, j - 1);
        lemma_near_step(r.at(j - 1), r.steps[j - 1].act, r.at(j), k, d);
    }
}

/// An ACK frame of space `k` leaves another space's as it was, and its own unless it is news.
pub proof fn lemma_near_told(s: LdState, n: LdState, k: PacketKind, a: SpecAck, t: u64, tp: AckTp, q: PathId, j: PacketKind, d: u64)
    requires
        ack_told(s, n, k, a, t, tp, q),
        sized(s) && sized(n),
        near(s, j, d),
        sp(j) == sp(k) ==> !acks_new(s, k, a),
    ensures
        near(n, j, d),
{
    reveal(ack_told);
    if sp(j) == sp(k) {
        let (f, e) = (s.fl[sp(k)], n.fl[sp(k)]);
        assert forall|x: int| 0 <= x < e.len() && s.v.loss_time[sp(j)] is Some implies s.v.loss_time[sp(j)]->0 <= (#[trigger] e[x]).time + d by {
            assert(has(f, e[x]));
        }
    }
}

/// News sets it by the threshold that the frame's own sample leaves.
pub proof fn lemma_near_news(s: LdState, n: LdState, k: PacketKind, a: SpecAck, t: u64, tp: AckTp, q: PathId)
    requires
        ack_told(s, n, k, a, t, tp, q),
        sized(s) && sized(n),
        acks_new(s, k, a),
        aged(n, k),
    ensures
        near(n, k, loss_delay_spec(n.v.rtt[q])),
{
    reveal(ack_told);
    let f = n.fl[sp(k)];
    if f.len() > 0 {
        assert forall|x: int| 0 <= x < f.len() implies f[0].time <= (#[trigger] f[x]).time by {}
    }
}

/// A packet in flight is one that recovery counts in flight.
pub proof fn lemma_in_flight(r: LdRun, k: PacketKind)
    requires
        ld_ok(r),
        r.now_state().fl[sp(k)].len() > 0,
    ensures
        crate::api::recovery::rec_flight(r.now_state().v, k),
{
    let (s, i) = (r.now_state(), r.steps.len() as int);
    assert(ld_fit(s)) by {
        reveal(ld_ok);
        if i > 0 {
            assert(ld_fit(r.steps[i - 1].to));
        } else {
            lemma_ld_init_fit(r.first);
        }
    }
    assert(crate::rec_link::store_link(s.v, k, s.fl[sp(k)])) by {
        reveal(ld_fit);
    }
}

/// A loss time is set only once an ACK frame came.
pub open spec fn heard_first(s: LdState, k: PacketKind) -> bool {
    s.v.loss_time[sp(k)] is Some ==> s.la[sp(k)] is Some
}

proof fn lemma_heard_step(a: LdState, act: LdAct, b: LdState, k: PacketKind)
    requires
        ld_step(a, act, b),
        sized(a),
        heard_first(a, k),
    ensures
        heard_first(b, k),
{
    if !sets(act, k) {
        lemma_time_step(a, act, b, k);
    }
}

pub proof fn lemma_heard_first(r: LdRun, i: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
    ensures
        heard_first(r.at(i), k),
    decreases i,
{
    if i > 0 {
        lemma_heard_first(r, i - 1, k);
        lemma_sized(r, i - 1);
        lemma_at(r, i - 1);
        lemma_heard_step(r.at(i - 1), r.steps[i - 1].act, r.at(i), k);
    }
}

} // verus!
