//! The floor of a lost batch (`pc_floor`) is past every packet of another space that was acknowledged, unless a packet of a later space came since
//! (RFC 9002 §7.6.2: "across all packet number spaces, none of the packets sent between the send times of these two packets are acknowledged"):
//! `floors`, kept by a packet's frames (`lemma_floors_frames`) and by what no packet does (`lemma_floors_on`);
//! and the recovery owes nothing between two packets (`kept_up`).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::ld_fence::*;
use super::ld_frames::*;
use super::ld_heard::*;
use super::ld_last::*;
use super::ld_named::by_ack;
use super::ld_path::no_answer;
use super::ld_rtt::lemma_steps_kept;
use super::ld_run::*;
use super::ld_sane::lemma_clock_range;
use super::ld_thm::*;
use super::ld_after::*;
use crate::ack::{ack_contains, SpecAck};
use crate::api::recovery::*;
use crate::api_spec::conn_api::*;
use crate::datagram::PathId;
use crate::frame::SpecFrame;
use crate::payload::PacketKind;

verus! {

/// `acked_at` of `k` after `n` steps is past every packet of `k` acknowledged, and no earlier than the clock at each step that
/// acknowledged one.
#[verifier::opaque]
pub open spec fn stamped(r: LdRun, n: int, k: PacketKind) -> bool {
    forall|v: int, x: int| 0 <= v < n && #[trigger] acks_at(r, v, k, x) ==> r.at(v).fl[sp(k)][x].time <= r.at(n).v.acked_at[sp(k)]
        && r.at(v).clock <= r.at(n).v.acked_at[sp(k)]
}

/// An ACK frame came in a space after `i`.
pub open spec fn later(s: LdState, i: nat) -> bool {
    exists|k: PacketKind| sp(k) > i && (#[trigger] s.la[sp(k)]) is Some
}

/// Two packets lost together, at least: those of a loss pass, or those one eviction gives up in an acknowledged space.
pub open spec fn big(b: SpecRecBatch) -> bool {
    b.lost && b.records.len() >= 2
}

#[verifier::opaque]
pub open spec fn floor_ok(r: LdRun, n: int, b: SpecRecBatch) -> bool {
    forall|k: PacketKind, v: int, x: int| 0 <= v < n && #[trigger] acks_at(r, v, k, x) && sp(k) != b.space ==> r.at(v).fl[sp(k)][x].time <= b.floor || later(
        r.at(n),
        b.space,
    )
}

/// The space of each big batch had an ACK frame.
pub open spec fn led_by(s: LdState, b: SpecRecBatch) -> bool {
    exists|k: PacketKind| sp(k) == b.space && (#[trigger] s.la[sp(k)]) is Some
}

#[verifier::opaque]
pub open spec fn floored(r: LdRun, n: int) -> bool {
    forall|i: int| 0 <= i < r.at(n).v.backlog.len() && big(#[trigger] r.at(n).v.backlog[i]) ==> floor_ok(r, n, r.at(n).v.backlog[i]) && led_by(
        r.at(n),
        r.at(n).v.backlog[i],
    )
}

/// The space whose lost lot the step queues.
pub open spec fn pushes(act: LdAct) -> Option<PacketKind> {
    match act {
        LdAct::Lost { k, .. } => Some(k),
        LdAct::Evicted { k, .. } => Some(k),
        _ => None,
    }
}

/// Where step `g` queued a lost lot, no packet of another space that was acknowledged had been sent after the lot's floor; and the
/// controller takes a record only with every ACK stamped.
pub open spec fn aged_at(r: LdRun, g: int) -> bool {
    &&& pushes(r.steps[g].act) matches Some(k) ==> sent_floor(r.at(g).v, k) <= pc_floor(r.at(g).v, k)
    &&& r.steps[g].act is Pump ==> forall|k: PacketKind| #[trigger] stamped(r, g, k)
}

#[verifier::opaque]
pub open spec fn aged(r: LdRun, n: int) -> bool {
    forall|g: int| 0 <= g < n ==> #[trigger] aged_at(r, g)
}

#[verifier::opaque]
pub open spec fn floors(r: LdRun) -> bool {
    &&& forall|k: PacketKind| #[trigger] stamped(r, r.steps.len() as int, k)
    &&& floored(r, r.steps.len() as int)
    &&& aged(r, r.steps.len() as int)
    &&& kept_up(r)
}

/// The recovery owes nothing: each loss pass set its space's loss time, the controller took each packet given up, and no ACK frame's news
/// waits for its loss pass.
pub open spec fn kept_up(r: LdRun) -> bool {
    &&& timed_anew(r, 0)
    &&& paid(r, 0)
    &&& forall|k: PacketKind| !#[trigger] newly(r.steps, k)
}

pub proof fn lemma_newly_at(r: LdRun, i: int, k: PacketKind)
    requires
        0 <= i < r.steps.len(),
    ensures
        newly(r.steps.take(i + 1), k) == newly_by(r.steps[i].act, k, newly(r.steps.take(i), k)),
{
    reveal_with_fuel(newly, 2);
    assert(r.steps.take(i + 1).drop_last() =~= r.steps.take(i));
    assert(r.steps.take(i + 1).last() == r.steps[i]);
}

/// Steps that acknowledge nothing in flight in `k` bring no news.
pub proof fn lemma_no_news(r: LdRun, i: int, j: int, k: PacketKind)
    requires
        0 <= i <= j <= r.steps.len(),
        !newly(r.steps.take(i), k),
        forall|v: int, x: int| i <= v < j ==> !#[trigger] acks_at(r, v, k, x),
        ld_ok(r),
    ensures
        !newly(r.steps.take(j), k),
    decreases j - i,
{
    if i < j {
        let v = j - 1;
        lemma_no_news(r, i, v, k);
        lemma_newly_at(r, v, k);
        lemma_at(r, v);
        if let LdAct::Acked { k: k2, i: a, j: b, .. } = r.steps[v].act {
            match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
            match k2 { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
            if k2 == k && a < b {
                assert(acks_at(r, v, k, a));
            }
        }
    }
}

/// The recovery owes nothing after the steps that no packet does.
proof fn lemma_kept_on(o: LdRun, n: LdRun)
    requires
        ld_ok(n),
        n.grew(o),
        kept_up(o),
        timed_anew(n, o.steps.len() as int),
        paid(n, o.steps.len() as int),
        forall|v: int| o.steps.len() <= v < n.steps.len() ==> !((#[trigger] n.steps[v]).act is Acked),
    ensures
        kept_up(n),
{
    let i = o.steps.len() as int;
    lemma_anew_on(o, n, 0);
    lemma_paid_on(o, n, 0);
    assert forall|k: PacketKind| !#[trigger] newly(n.steps, k) by {
        assert(i <= n.steps.len() && n.steps.take(i) =~= o.steps) by {
            reveal(LdRun::grew);
        }
        assert(!newly(o.steps, k));
        lemma_no_news(n, i, n.steps.len() as int, k);
        assert(n.steps.take(n.steps.len() as int) =~= n.steps);
    }
}

/// No ACK frame of a space after `k` came.
pub open spec fn last_space(s: LdState, k: PacketKind) -> bool {
    forall|j: PacketKind| sp(j) > sp(k) ==> (#[trigger] s.la[sp(j)]) is None
}

pub proof fn lemma_floors_new(r: LdRun)
    requires
        r.steps.len() == 0,
    ensures
        floors(r),
{
    reveal(floors);
    assert(kept_up(r)) by {
        lemma_timed_none(r, 0);
        lemma_paid_none(r, 0);
        reveal(newly);
    }
    reveal(floored);
    reveal(aged);
    assert forall|k: PacketKind| #[trigger] stamped(r, 0, k) by {
        reveal(stamped);
    }
}

/// What a step does to `la` and `acked_at`.
#[verifier::spinoff_prover]
proof fn lemma_marks_step(a: LdState, act: LdAct, b: LdState, k: PacketKind)
    requires
        ld_step(a, act, b),
        sized(a),
        a.v.acked_at.len() == 3,
        a.v.acked_sent.len() == 3,
        a.v.space_gen.len() == 3,
    ensures
        b.v.acked_sent[sp(k)] >= a.v.acked_sent[sp(k)],
        b.v.space_gen[sp(k)] >= a.v.space_gen[sp(k)],
        !(act is Named && act->Named_k == k) ==> b.la[sp(k)] == a.la[sp(k)],
        a.la[sp(k)] is Some ==> b.la[sp(k)] is Some,
        b.v.acked_at[sp(k)] >= a.v.acked_at[sp(k)],
        act matches LdAct::Newly { k: j, now } ==> j == k ==> b.v.acked_at[sp(k)] >= now,
        act is Lost && act->Lost_n > 0 ==> a.la[sp(act->Lost_k)] is Some,
{
    match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
    if act is Pump {
        super::ld_fence::lemma_pump_from(a.v, b.v, act->Pump_mad, act->Pump_now);
    }
}

proof fn lemma_stamps(r: LdRun, n: int)
    requires
        ld_ok(r),
        0 <= n <= r.steps.len(),
    ensures
        r.at(n).v.acked_at.len() == 3,
        r.at(n).v.acked_sent.len() == 3,
        r.at(n).v.space_gen.len() == 3,
{
    reveal(ld_ok);
    reveal(ld_fit);
    reveal(rec_inv);
    if n > 0 {
        assert(ld_fit(r.steps[n - 1].to));
    }
}

/// Of the space `kc`'s frame, if any, each step is; and then no later space had an ACK frame.
pub open spec fn step_of(s: LdState, act: LdAct, kc: Option<PacketKind>) -> bool {
    &&& act is Acked ==> kc == Some(act->Acked_k) && s.la[sp(act->Acked_k)] is Some && last_space(s, act->Acked_k)
    &&& act is Lost && kc is Some ==> kc == Some(act->Lost_k)
    &&& act is Evicted ==> kc is None
}

proof fn lemma_stamped_step(r: LdRun, i: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        stamped(r, i, k),
        !(r.steps[i].act is Acked && r.steps[i].act->Acked_k == k),
    ensures
        stamped(r, i + 1, k),
{
    lemma_at(r, i);
    lemma_sized(r, i);
    lemma_stamps(r, i);
    lemma_marks_step(r.at(i), r.steps[i].act, r.at(i + 1), k);
    reveal(stamped);
    assert forall|v: int, x: int| 0 <= v < i + 1 && #[trigger] acks_at(r, v, k, x) implies r.at(v).fl[sp(k)][x].time <= r.at(i + 1).v.acked_at[sp(k)] by {
        assert(v != i);
    }
}

/// Steps that acknowledge nothing keep `acked_at` past what was.
proof fn lemma_stamped_range(r: LdRun, i: int, j: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        stamped(r, i, k),
        forall|n: int| i <= n < j ==> !((#[trigger] r.steps[n]).act is Acked),
    ensures
        stamped(r, j, k),
    decreases j - i,
{
    if i < j {
        lemma_stamped_range(r, i, j - 1, k);
        assert(!(r.steps[j - 1].act is Acked));
        lemma_stamped_step(r, j - 1, k);
    }
}

proof fn lemma_floored_step(r: LdRun, i: int, kc: Option<PacketKind>)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        floored(r, i),
        forall|k: PacketKind| kc != Some(k) ==> #[trigger] stamped(r, i, k),
        step_of(r.at(i), r.steps[i].act, kc),
    ensures
        floored(r, i + 1),
{
    let (a, act, b) = (r.at(i), r.steps[i].act, r.at(i + 1));
    lemma_at(r, i);
    lemma_sized(r, i);
    lemma_stamps(r, i);
    lemma_queue_from(a, act, b);
    assert forall|k: PacketKind| a.la[sp(k)] is Some implies (#[trigger] b.la[sp(k)]) is Some by {
        lemma_marks_step(a, act, b, k);
    }
    reveal(floored);
    assert forall|m: int| 0 <= m < b.v.backlog.len() && big(#[trigger] b.v.backlog[m]) implies floor_ok(r, i + 1, b.v.backlog[m]) && led_by(
        b,
        b.v.backlog[m],
    ) by {
        let c = b.v.backlog[m];
        if exists|j: int| 0 <= j < a.v.backlog.len() && same_batch(#[trigger] a.v.backlog[j], c) {
            let j = choose|j: int| 0 <= j < a.v.backlog.len() && same_batch(#[trigger] a.v.backlog[j], c);
            let d = a.v.backlog[j];
            assert(big(d) && floor_ok(r, i, d) && led_by(a, d));
            let k0 = choose|k: PacketKind| sp(k) == d.space && (#[trigger] a.la[sp(k)]) is Some;
            assert(b.la[sp(k0)] is Some);
            lemma_floor_old(r, i, d, c, kc);
        } else {
            assert(pushed(a, act, c));
            assert(act is Lost || act is Evicted);
            let j = if act is Lost { act->Lost_k } else { act->Evicted_k };
            assert(act is Evicted ==> a.fl[sp(j)].len() >= evict_n(a, j) && c.records.len() == evict_n(a, j));
            assert(a.la[sp(j)] is Some);
            lemma_marks_step(a, act, b, j);
            assert(b.la[sp(j)] is Some);
            lemma_floor_new(r, i, c, kc);
        }
    }
}

proof fn lemma_floor_old(r: LdRun, i: int, d: SpecRecBatch, c: SpecRecBatch, kc: Option<PacketKind>)
    requires
        0 <= i < r.steps.len(),
        floor_ok(r, i, d),
        led_by(r.at(i), d),
        same_batch(d, c),
        step_of(r.at(i), r.steps[i].act, kc),
        forall|k: PacketKind| r.at(i).la[sp(k)] is Some ==> (#[trigger] r.at(i + 1).la[sp(k)]) is Some,
    ensures
        floor_ok(r, i + 1, c),
{
    reveal(floor_ok);
    let (a, b) = (r.at(i), r.at(i + 1));
    assert(later(a, d.space) ==> later(b, c.space)) by {
        if later(a, d.space) {
            let k = choose|k: PacketKind| sp(k) > d.space && (#[trigger] a.la[sp(k)]) is Some;
            assert(b.la[sp(k)] is Some);
        }
    }
    assert forall|k: PacketKind, v: int, x: int| 0 <= v < i + 1 && #[trigger] acks_at(r, v, k, x) && sp(k) != c.space implies r.at(v).fl[sp(k)][x].time <= c.floor
        || later(b, c.space) by {
        if v == i {
            let k0 = choose|k0: PacketKind| sp(k0) == d.space && (#[trigger] a.la[sp(k0)]) is Some;
            assert(!(sp(k0) > sp(k)));
            assert(b.la[sp(k)] is Some);
        }
    }
}

proof fn lemma_floor_new(r: LdRun, i: int, c: SpecRecBatch, kc: Option<PacketKind>)
    requires
        0 <= i < r.steps.len(),
        r.at(i).v.acked_at.len() == 3,
        pushed(r.at(i), r.steps[i].act, c),
        r.steps[i].act is Lost || r.steps[i].act is Evicted,
        forall|k: PacketKind| kc != Some(k) ==> #[trigger] stamped(r, i, k),
        step_of(r.at(i), r.steps[i].act, kc),
    ensures
        floor_ok(r, i + 1, c),
{
    reveal(floor_ok);
    let j = if r.steps[i].act is Lost { r.steps[i].act->Lost_k } else { r.steps[i].act->Evicted_k };
    assert forall|k: PacketKind, v: int, x: int| 0 <= v < i + 1 && #[trigger] acks_at(r, v, k, x) && sp(k) != c.space implies r.at(v).fl[sp(k)][x].time <= c.floor
        by {
        assert(v != i);
        assert(stamped(r, i, k));
        reveal(stamped);
        match (j, k) {
            (PacketKind::Initial, _) => {},
            (PacketKind::Handshake, _) => {},
            (PacketKind::OneRtt, _) => {},
        }
    }
}

/// Steps `i` to `j`, of `kc`'s frame or of none.
proof fn lemma_floored_range(r: LdRun, i: int, j: int, kc: Option<PacketKind>)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        floored(r, i),
        forall|k: PacketKind| kc != Some(k) ==> #[trigger] stamped(r, i, k),
        kc matches Some(k) ==> r.at(i).la[sp(k)] is Some && last_space(r.at(i), k),
        forall|v: int| i <= v < j ==> !((#[trigger] r.steps[v]).act is Named) && (r.steps[v].act is Acked ==> kc == Some(r.steps[v].act->Acked_k)) && (
        r.steps[v].act is Lost && kc is Some ==> kc == Some(r.steps[v].act->Lost_k)) && (r.steps[v].act is Evicted ==> kc is None),
    ensures
        floored(r, j),
        forall|k: PacketKind| kc != Some(k) ==> #[trigger] stamped(r, j, k),
        forall|k: PacketKind| (#[trigger] r.at(j).la[sp(k)]) == r.at(i).la[sp(k)],
    decreases j - i,
{
    if i < j {
        let n = j - 1;
        lemma_floored_range(r, i, n, kc);
        assert(kc matches Some(k) ==> r.at(n).la[sp(k)] is Some && last_space(r.at(n), k));
        lemma_floored_step(r, n, kc);
        assert forall|k: PacketKind| kc != Some(k) implies #[trigger] stamped(r, j, k) by {
            assert(stamped(r, n, k));
            lemma_stamped_step(r, n, k);
        }
        lemma_at(r, n);
        lemma_sized(r, n);
        lemma_stamps(r, n);
        assert forall|k: PacketKind| (#[trigger] r.at(j).la[sp(k)]) == r.at(i).la[sp(k)] by {
            lemma_marks_step(r.at(n), r.steps[n].act, r.at(j), k);
            assert(r.at(n).la[sp(k)] == r.at(i).la[sp(k)]);
        }
    }
}

/// `acked_sent` is the send time of a packet acknowledged, or nothing.
pub proof fn lemma_sent_from(r: LdRun, n: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= n <= r.steps.len(),
    ensures
        r.at(n).v.acked_sent.len() == 3,
        r.at(n).v.acked_sent[sp(k)] > 0 ==> exists|w: int, x: int| 0 <= w < n && #[trigger] acks_at(r, w, k, x) && r.at(w).fl[sp(k)][x].time
            == r.at(n).v.acked_sent[sp(k)],
    decreases n,
{
    match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
    if n == 0 {
        assert(r.at(0).v.acked_sent =~= seq![0u64, 0, 0]) by {
            reveal(ld_ok);
        }
    } else {
        let i = n - 1;
        let (a, act, b) = (r.at(i), r.steps[i].act, r.at(n));
        lemma_at(r, i);
        lemma_sized(r, i);
        lemma_sent_from(r, i, k);
        if act is Pump {
            super::ld_fence::lemma_pump_from(a.v, b.v, act->Pump_mad, act->Pump_now);
        }
        if b.v.acked_sent[sp(k)] == a.v.acked_sent[sp(k)] {
            if a.v.acked_sent[sp(k)] > 0 {
                let (w, x) = choose|w: int, x: int| 0 <= w < i && #[trigger] acks_at(r, w, k, x) && r.at(w).fl[sp(k)][x].time == a.v.acked_sent[sp(k)];
                assert(acks_at(r, w, k, x));
            }
        } else {
            assert(act is Acked && sp(act->Acked_k) == sp(k));
            assert(act->Acked_k == k);
            let (from, to) = (act->Acked_i, act->Acked_j);
            let recs = a.fl[sp(k)].subrange(from, to);
            assert(recs.len() > 0 && recs.last() == a.fl[sp(k)][to - 1]);
            assert(acks_at(r, i, k, to - 1));
        }
    }
}

/// A state that has every ACK of the spaces but `k` stamped has none of them sent after `k`'s floor.
proof fn lemma_aged_push(r: LdRun, g: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= g < r.steps.len(),
        pushes(r.steps[g].act) == Some(k),
        forall|j: PacketKind| j != k ==> #[trigger] stamped(r, g, j),
    ensures
        sent_floor(r.at(g).v, k) <= pc_floor(r.at(g).v, k),
{
    assert forall|j: PacketKind| j != k implies r.at(g).v.acked_sent[sp(j)] <= #[trigger] r.at(g).v.acked_at[sp(j)] by {
        lemma_sent_from(r, g, j);
        if r.at(g).v.acked_sent[sp(j)] > 0 {
            let (w, x) = choose|w: int, x: int| 0 <= w < g && #[trigger] acks_at(r, w, j, x) && r.at(w).fl[sp(j)][x].time == r.at(g).v.acked_sent[sp(j)];
            assert(stamped(r, g, j));
            reveal(stamped);
        }
    }
    let (i, h, o) = (PacketKind::Initial, PacketKind::Handshake, PacketKind::OneRtt);
    assert(sp(i) == 0 && sp(h) == 1 && sp(o) == 2);
    match k {
        PacketKind::Initial => {
            assert(r.at(g).v.acked_sent[sp(h)] <= r.at(g).v.acked_at[sp(h)]);
            assert(r.at(g).v.acked_sent[sp(o)] <= r.at(g).v.acked_at[sp(o)]);
        },
        PacketKind::Handshake => {
            assert(r.at(g).v.acked_sent[sp(i)] <= r.at(g).v.acked_at[sp(i)]);
            assert(r.at(g).v.acked_sent[sp(o)] <= r.at(g).v.acked_at[sp(o)]);
        },
        PacketKind::OneRtt => {
            assert(r.at(g).v.acked_sent[sp(i)] <= r.at(g).v.acked_at[sp(i)]);
            assert(r.at(g).v.acked_sent[sp(h)] <= r.at(g).v.acked_at[sp(h)]);
        },
    }
}

/// Steps `i` to `j`, of `kc`'s frame or of none, keep every queued lot's floor.
proof fn lemma_aged_range(r: LdRun, i: int, j: int, kc: Option<PacketKind>)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        aged(r, i),
        floored(r, i),
        forall|k: PacketKind| kc != Some(k) ==> #[trigger] stamped(r, i, k),
        kc matches Some(k) ==> r.at(i).la[sp(k)] is Some && last_space(r.at(i), k),
        forall|v: int| i <= v < j ==> !((#[trigger] r.steps[v]).act is Named) && (r.steps[v].act is Acked ==> kc == Some(r.steps[v].act->Acked_k)) && (
        r.steps[v].act is Lost && kc is Some ==> kc == Some(r.steps[v].act->Lost_k)) && (r.steps[v].act is Evicted ==> kc is None),
        // the controller takes nothing within an ACK frame
        kc is Some ==> forall|v: int| i <= v < j ==> !((#[trigger] r.steps[v]).act is Pump),
    ensures
        aged(r, j),
{
    assert forall|g: int| 0 <= g < j implies #[trigger] aged_at(r, g) by {
        if g < i {
            reveal(aged);
        } else {
            if r.steps[g].act is Pump {
                lemma_floored_range(r, i, g, kc);
                assert forall|k: PacketKind| #[trigger] stamped(r, g, k) by {
                    assert(kc is None);
                }
            }
            if let Some(k) = pushes(r.steps[g].act) {
                lemma_floored_range(r, i, g, kc);
                assert(kc is Some ==> kc == Some(k));
                lemma_aged_push(r, g, k);
            }
        }
    }
    reveal(aged);
}

/// Steps that no packet does.
pub proof fn lemma_floors_on(o: LdRun, n: LdRun)
    requires
        ld_ok(n),
        n.grew(o),
        timed_anew(n, o.steps.len() as int),
        paid(n, o.steps.len() as int),
        floors(o),
        forall|v: int| o.steps.len() <= v < n.steps.len() ==> !((#[trigger] n.steps[v]).act is Named) && !(n.steps[v].act is Acked),
    ensures
        floors(n),
        forall|k: PacketKind| (#[trigger] n.now_state().la[sp(k)]) == o.now_state().la[sp(k)],
{
    let i = o.steps.len() as int;
    lemma_floors_in(o, n);
    lemma_same_at(o, n, i);
    lemma_floored_range(n, i, n.steps.len() as int, None);
    reveal(floors);
    lemma_aged_range(n, i, n.steps.len() as int, None);
    lemma_kept_on(o, n);
}

/// ... and at each step between.
pub proof fn lemma_floors_cut(o: LdRun, r: LdRun, v: int)
    requires
        ld_ok(r),
        r.grew(o),
        floors(o),
        o.steps.len() <= v <= r.steps.len(),
        forall|n: int| o.steps.len() <= n < v ==> !((#[trigger] r.steps[n]).act is Named) && !(r.steps[n].act is Acked),
    ensures
        floored(r, v),
        forall|k: PacketKind| #[trigger] stamped(r, v, k),
        r.at(o.steps.len() as int) == o.now_state(),
        forall|k: PacketKind| (#[trigger] r.at(v).la[sp(k)]) == o.now_state().la[sp(k)],
{
    let i = o.steps.len() as int;
    lemma_floors_in(o, r);
    lemma_same_at(o, r, i);
    lemma_floored_range(r, i, v, None);
    assert forall|k: PacketKind| #[trigger] stamped(r, v, k) by {
        assert(stamped(r, i, k));
        lemma_stamped_range(r, i, v, k);
    }
}

proof fn lemma_same_at(o: LdRun, n: LdRun, i: int)
    requires
        n.grew(o),
        0 <= i <= o.steps.len(),
    ensures
        n.at(i) == o.at(i),
        o.steps.len() <= n.steps.len(),
        i < o.steps.len() ==> n.steps[i] == o.steps[i],
{
    reveal(LdRun::grew);
    if i > 0 {
        assert(n.steps.subrange(0, o.steps.len() as int)[i - 1] == o.steps[i - 1]);
    }
    if i < o.steps.len() {
        assert(n.steps.subrange(0, o.steps.len() as int)[i] == o.steps[i]);
    }
}

/// The longer history says of its first steps what the shorter does.
proof fn lemma_floors_in(o: LdRun, n: LdRun)
    requires
        n.grew(o),
        floors(o),
    ensures
        floored(n, o.steps.len() as int),
        aged(n, o.steps.len() as int),
        forall|k: PacketKind| #[trigger] stamped(n, o.steps.len() as int, k),
{
    let i = o.steps.len() as int;
    reveal(floors);
    lemma_same_at(o, n, i);
    assert forall|v: int, k: PacketKind, x: int| 0 <= v < i implies #[trigger] acks_at(n, v, k, x) == acks_at(o, v, k, x) && n.at(v) == o.at(v) by {
        lemma_same_at(o, n, v);
    }
    assert forall|g: int, k: PacketKind| 0 <= g <= i && #[trigger] stamped(o, g, k) implies #[trigger] stamped(n, g, k) by {
        lemma_same_at(o, n, g);
        reveal(stamped);
        assert forall|v: int, x: int| 0 <= v < g && #[trigger] acks_at(n, v, k, x) implies acks_at(o, v, k, x) && n.at(v) == o.at(v) by {
            lemma_same_at(o, n, v);
        }
    }
    assert forall|k: PacketKind| #[trigger] stamped(n, i, k) by {
        assert(stamped(o, i, k));
    }
    assert(aged(n, i)) by {
        reveal(aged);
        assert forall|g: int| 0 <= g < i implies #[trigger] aged_at(n, g) by {
            lemma_same_at(o, n, g);
            assert(n.steps.take(g) =~= o.steps.take(g)) by {
                reveal(LdRun::grew);
            }
            assert(aged_at(o, g));
            assert forall|k: PacketKind| n.steps[g].act is Pump implies #[trigger] stamped(n, g, k) by {
                assert(stamped(o, g, k));
            }
        }
    }
    reveal(floored);
    assert forall|m: int| 0 <= m < n.at(i).v.backlog.len() && big(#[trigger] n.at(i).v.backlog[m]) implies floor_ok(n, i, n.at(i).v.backlog[m]) && led_by(
        n.at(i),
        n.at(i).v.backlog[m],
    ) by {
        assert(floor_ok(o, i, o.at(i).v.backlog[m]));
        reveal(floor_ok);
    }
}

// =====================================================================================================================
// A packet
// =====================================================================================================================

/// While nothing is sent, what is in flight was.
proof fn lemma_drawn_range(r: LdRun, i: int, j: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        forall|v: int| i <= v < j ==> !((#[trigger] r.steps[v]).act is Sent),
    ensures
        drawn(r.at(j).fl[sp(k)], r.at(i).fl[sp(k)]),
    decreases j - i,
{
    if i < j {
        let n = j - 1;
        lemma_drawn_range(r, i, n, k);
        lemma_at(r, n);
        lemma_shaped(r, n);
        lemma_drawn_step(r.at(n), r.steps[n].act, r.at(j), k);
        let (f, g, e) = (r.at(j).fl[sp(k)], r.at(n).fl[sp(k)], r.at(i).fl[sp(k)]);
        reveal(drawn);
        assert forall|y: int| 0 <= y < f.len() implies has_pn(e, (#[trigger] f[y]).pn) by {
            assert(has_pn(g, f[y].pn));
            let u = choose|u: int| 0 <= u < g.len() && (#[trigger] g[u]).pn == f[y].pn;
            assert(has_pn(e, g[u].pn));
            let z = choose|z: int| 0 <= z < e.len() && (#[trigger] e[z]).pn == g[u].pn;
            assert(e[z].pn == f[y].pn);
        }
    } else {
        reveal(drawn);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_drawn_step(a: LdState, act: LdAct, b: LdState, k: PacketKind)
    requires
        ld_step(a, act, b),
        shaped(a),
        !(act is Sent),
    ensures
        drawn(b.fl[sp(k)], a.fl[sp(k)]),
{
    reveal(drawn);
    let (f, g) = (b.fl[sp(k)], a.fl[sp(k)]);
    let d: int = match act {
        LdAct::Lost { k: j, n, .. } if j == k => n,
        _ => 0,
    };
    assert forall|y: int| 0 <= y < f.len() implies has_pn(g, (#[trigger] f[y]).pn) by {
        match act {
            LdAct::Acked { k: j, i: u, j: w, .. } if j == k => {
                if y < u {
                    assert(g[y].pn == f[y].pn);
                } else {
                    assert(g.subrange(w, g.len() as int)[y - u] == g[y - u + w]);
                    assert(g[y - u + w].pn == f[y].pn);
                }
            },
            LdAct::Evicted { k: j, .. } if j == k => {
                lemma_evict_recs(g, evict_n(a, k));
                assert(g[if y < 1 { y } else { y + evict_n(a, k) }].pn == f[y].pn);
            },
            _ => {
                match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
                assert(g[y + d].pn == f[y].pn);
            },
        }
    }
}

/// An ACK frame of `k`.
proof fn lemma_floors_ack(o: LdRun, n: LdRun, k: PacketKind, a: SpecAck, now: u64, tp: AckTp)
    requires
        ld_ok(n),
        ld_acked(o, n, k, a, now, tp),
        floors(o),
        last_space(o.now_state(), k),
    ensures
        n.grew(o),
        floors(n),
        forall|j: PacketKind| j != k ==> (#[trigger] n.now_state().la[sp(j)]) == o.now_state().la[sp(j)],
{
    let t = clamped(now, o.now_state().clock);
    reveal(ld_ack);
    let (m, q) = choose|m: LdRun, q: u64| #[trigger] ld_by(m, n, LdCause::Ack { k, a, now: t, q, mad: tp.mad }) && did_one(
        o,
        m,
        LdAct::Named { k, largest: a.largest },
    );
    let c = LdCause::Ack { k, a, now: t, q, mad: tp.mad };
    lemma_heard_one_grew(o, m, LdAct::Named { k, largest: a.largest });
    assert(n.grew(m) && forall|v: int| m.steps.len() <= v < n.steps.len() ==> caused(c, (#[trigger] n.steps[v]).act)) by {
        reveal(ld_by);
    }
    lemma_grew_trans(o, m, n);
    let (i, z) = (o.steps.len() as int, n.steps.len() as int);
    lemma_floors_in(o, n);
    lemma_same_at(o, n, i);
    assert(m.steps.len() == i + 1 && m.steps[i].act == LdAct::Named { k, largest: a.largest }) by {
        lemma_did_len(o, m, LdAct::Named { k, largest: a.largest });
    }
    lemma_same_at(m, n, i);
    lemma_at(n, i);
    lemma_sized(n, i);
    lemma_stamps(n, i);
    assert forall|j: PacketKind| kc_not(j, k) implies #[trigger] n.at(i + 1).la[sp(j)] == o.now_state().la[sp(j)] by {
        lemma_marks_step(n.at(i), n.steps[i].act, n.at(i + 1), j);
    }
    assert(n.at(i + 1).la[sp(k)] is Some);
    lemma_floored_step(n, i, None);
    assert forall|j: PacketKind| #[trigger] stamped(n, i + 1, j) by {
        assert(stamped(n, i, j));
        lemma_stamped_step(n, i, j);
    }
    assert(last_space(n.at(i + 1), k)) by {
        assert forall|j: PacketKind| sp(j) > sp(k) implies (#[trigger] n.at(i + 1).la[sp(j)]) is None by {
            assert(kc_not(j, k));
        }
    }
    lemma_floored_range(n, i + 1, z, Some(k));
    assert(aged(n, i + 1)) by {
        reveal(aged);
        assert(aged_at(n, i));
        assert forall|g: int| 0 <= g < i + 1 implies #[trigger] aged_at(n, g) by {}
    }
    assert forall|v: int| i + 1 <= v < z implies !((#[trigger] n.steps[v]).act is Pump) by {
        assert(caused(c, n.steps[v].act));
    }
    lemma_aged_range(n, i + 1, z, Some(k));
    lemma_ack_stamped(o, n, k, a, t, tp, c);
    assert(kept_up(o)) by {
        reveal(floors);
    }
    lemma_kept_ack(o, m, n, k, a, t, tp, c);
    reveal(floors);
    assert forall|j: PacketKind| #[trigger] stamped(n, z, j) by {}
    assert forall|j: PacketKind| j != k implies (#[trigger] n.now_state().la[sp(j)]) == o.now_state().la[sp(j)] by {
        assert(kc_not(j, k));
        assert(n.at(z).la[sp(j)] == n.at(i + 1).la[sp(j)]);
    }
}

/// ... and after an ACK frame.
#[verifier::spinoff_prover]
proof fn lemma_kept_ack(o: LdRun, m: LdRun, n: LdRun, k: PacketKind, a: SpecAck, t: u64, tp: AckTp, c: LdCause)
    requires
        ld_ok(n),
        kept_up(o),
        n.grew(o) && m.grew(o) && n.grew(m),
        did_one(o, m, LdAct::Named { k, largest: a.largest }),
        ld_by(m, n, c),
        ld_ran(o, n, k, a, t, tp),
        c matches LdCause::Ack { k: j, a: b, .. } && j == k && b == a,
    ensures
        kept_up(n),
{
    let (i, z) = (o.steps.len() as int, n.steps.len() as int);
    lemma_did_len(o, m, LdAct::Named { k, largest: a.largest });
    lemma_same_at(o, n, i);
    lemma_same_at(m, n, i);
    assert(timed_anew(n, i + 1) && forall|v: int| i < v < z ==> caused(c, (#[trigger] n.steps[v]).act)) by {
        reveal(ld_by);
    }
    assert(timed_anew(n, i)) by {
        reveal(timed_anew);
        assert(n.steps[i].act is Named);
    }
    lemma_anew_on(o, n, 0);
    lemma_paid_none(n, i);
    lemma_paid_on(o, n, 0);
    assert(n.steps.take(z) =~= n.steps);
    assert(n.steps.take(i) =~= o.steps) by {
        reveal(LdRun::grew);
    }
    if acks_new(o.now_state(), k, a) {
        let q = choose|q: u64| #[trigger] ended(n.steps, k, t, q);
        reveal(ld_ran);
        assert forall|j: PacketKind| !#[trigger] newly(n.steps, j) by {
            lemma_newly_at(n, z - 2, j);
            lemma_newly_at(n, z - 1, j);
        }
    } else {
        assert forall|j: PacketKind| !#[trigger] newly(n.steps, j) by {
            assert(!newly(o.steps, j));
            lemma_newly_at(n, i, j);
            assert forall|v: int, x: int| i < v < z implies !#[trigger] acks_at(n, v, j, x) by {
                assert(caused(c, n.steps[v].act));
                if acks_at(n, v, j, x) {
                    lemma_no_old(o, n, k, a, c, v, x);
                }
            }
            lemma_no_news(n, i + 1, z, j);
        }
    }
}

pub open spec fn kc_not(j: PacketKind, k: PacketKind) -> bool {
    j != k
}

pub proof fn lemma_did_len(o: LdRun, m: LdRun, act: LdAct)
    requires
        did_one(o, m, act),
    ensures
        m.steps.len() == o.steps.len() + 1,
        m.steps[o.steps.len() as int].act == act,
{
}

/// A frame that names no packet in flight acknowledges none.
proof fn lemma_no_old(o: LdRun, n: LdRun, k: PacketKind, a: SpecAck, c: LdCause, v: int, x: int)
    requires
        ld_ok(n),
        n.grew(o),
        !acks_new(o.now_state(), k, a),
        c matches LdCause::Ack { k: j, a: b, .. } && j == k && b == a,
        o.steps.len() < n.steps.len(),
        n.steps[o.steps.len() as int].act is Named,
        forall|v: int| o.steps.len() < v < n.steps.len() ==> caused(c, (#[trigger] n.steps[v]).act),
        o.steps.len() < v < n.steps.len(),
        acks_at(n, v, k, x),
    ensures
        false,
{
    let i = o.steps.len() as int;
    lemma_same_at(o, n, i);
    assert forall|w: int| i <= w < n.steps.len() implies !((#[trigger] n.steps[w]).act is Sent) by {
        if w > i {
            assert(caused(c, n.steps[w].act));
        }
    }
    assert(caused(c, n.steps[v].act));
    lemma_drawn_range(n, i, v, k);
    lemma_at(n, v);
    reveal(drawn);
    let f = n.at(v).fl[sp(k)];
    assert(has_pn(n.at(i).fl[sp(k)], f[x].pn));
    let y = choose|y: int| 0 <= y < o.now_state().fl[sp(k)].len() && (#[trigger] o.now_state().fl[sp(k)][y]).pn == f[x].pn;
    assert(ack_contains(a, f[x].pn));
    assert(ack_contains(a, o.now_state().fl[sp(k)][y].pn));
}

/// ... and its own space's: the backoff's reset notes the time.
#[verifier::spinoff_prover]
/// No step lets the controller judge a batch that it would not judge before: what was acknowledged does not fall, and a space
/// given up does not come back.
pub proof fn theorem_due_back(r: LdRun, i: int, c: SpecRecBatch)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        r.at(i).v.backlog.contains(c),
        pc_due(r.at(i + 1).v, c),
    ensures
        pc_due(r.at(i).v, c),
{
    let m = choose|m: int| 0 <= m < r.at(i).v.backlog.len() && r.at(i).v.backlog[m] == c;
    lemma_at(r, i);
    lemma_sized(r, i);
    lemma_stamps(r, i);
    assert(c.space < 3 && c.gen <= r.at(i).v.space_gen[c.space as int]) by {
        reveal(rec_inv);
        super::ld_fate::lemma_fit(r, i);
    }
    let k = if c.space == 0 {
        PacketKind::Initial
    } else if c.space == 1 {
        PacketKind::Handshake
    } else {
        PacketKind::OneRtt
    };
    assert(sp(k) == c.space);
    lemma_marks_step(r.at(i), r.steps[i].act, r.at(i + 1), PacketKind::Initial);
    lemma_marks_step(r.at(i), r.steps[i].act, r.at(i + 1), PacketKind::Handshake);
    lemma_marks_step(r.at(i), r.steps[i].act, r.at(i + 1), PacketKind::OneRtt);
    lemma_marks_step(r.at(i), r.steps[i].act, r.at(i + 1), k);
    reveal(pc_due);
}

/// `acked_at` never falls.
pub proof fn lemma_acked_at_rises(r: LdRun, i: int, j: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
    ensures
        r.at(i).v.acked_at[sp(k)] <= r.at(j).v.acked_at[sp(k)],
    decreases j - i,
{
    if i < j {
        let n = j - 1;
        lemma_acked_at_rises(r, i, n, k);
        lemma_at(r, n);
        lemma_sized(r, n);
        lemma_stamps(r, n);
        lemma_marks_step(r.at(n), r.steps[n].act, r.at(j), k);
    }
}

proof fn lemma_ack_stamped(o: LdRun, n: LdRun, k: PacketKind, a: SpecAck, t: u64, tp: AckTp, c: LdCause)
    requires
        ld_ok(n),
        n.grew(o),
        ld_ran(o, n, k, a, t, tp),
        o.now_state().clock <= t,
        c matches LdCause::Ack { k: j, a: b, .. } && j == k && b == a,
        o.steps.len() < n.steps.len(),
        n.steps[o.steps.len() as int].act is Named,
        forall|v: int| o.steps.len() < v < n.steps.len() ==> caused(c, (#[trigger] n.steps[v]).act),
        stamped(n, o.steps.len() as int + 1, k),
    ensures
        stamped(n, n.steps.len() as int, k),
{
    let (i, z) = (o.steps.len() as int, n.steps.len() as int);
    lemma_same_at(o, n, i);
    assert forall|v: int| i <= v < z implies !((#[trigger] n.steps[v]).act is Sent) by {
        if v > i {
            assert(caused(c, n.steps[v].act));
        }
    }
    reveal(ld_ran);
    reveal(stamped);
    lemma_sized(n, i + 1);
    if acks_new(o.now_state(), k, a) {
        let q = choose|q: u64| #[trigger] ended(n.steps, k, t, q);
        lemma_at(n, z - 3);
        lemma_at(n, z - 2);
        lemma_at(n, z - 1);
        lemma_sized(n, z - 3);
        lemma_sized(n, z - 2);
        lemma_sized(n, z - 1);
        lemma_stamps(n, z - 3);
        lemma_stamps(n, z - 2);
        lemma_stamps(n, z - 1);
        lemma_marks_step(n.at(z - 3), n.steps[z - 3].act, n.at(z - 2), k);
        lemma_marks_step(n.at(z - 2), n.steps[z - 2].act, n.at(z - 1), k);
        lemma_marks_step(n.at(z - 1), n.steps[z - 1].act, n.at(z), k);
        assert(n.at(z).v.acked_at[sp(k)] >= t);
        assert(n.at(i + 1).v.acked_at[sp(k)] <= n.at(z).v.acked_at[sp(k)]) by {
            lemma_acked_at_rises(n, i + 1, z, k);
        }
        assert forall|v: int, x: int| 0 <= v < z && #[trigger] acks_at(n, v, k, x) implies n.at(v).fl[sp(k)][x].time <= n.at(z).v.acked_at[sp(k)]
            && n.at(v).clock <= n.at(z).v.acked_at[sp(k)] by {
            theorem_last_sent(n, v, k);
            lemma_clock_range(n, v, z);
            lemma_clock_range(n, i, z);
            if v <= i {
                assert(n.at(v).clock <= n.at(i).clock) by {
                    lemma_clock_range(n, v, i);
                }
            } else {
                lemma_clock_range(n, i, v);
                assert forall|w: int| i <= w < v implies !((#[trigger] n.steps[w]).act is Sent) by {
                    if w > i {
                        assert(caused(c, n.steps[w].act));
                    }
                }
            }
        }
    } else {
        assert forall|v: int, x: int| i < v < z implies !#[trigger] acks_at(n, v, k, x) by {
            if acks_at(n, v, k, x) {
                lemma_no_old(o, n, k, a, c, v, x);
            }
        }
        lemma_stamped_quiet(n, i + 1, z, k);
    }
}

proof fn lemma_stamped_quiet(r: LdRun, i: int, j: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        stamped(r, i, k),
        forall|v: int, x: int| i <= v < j ==> !#[trigger] acks_at(r, v, k, x),
    ensures
        stamped(r, j, k),
    decreases j - i,
{
    if i < j {
        let n = j - 1;
        lemma_stamped_quiet(r, i, n, k);
        lemma_at(r, n);
        lemma_sized(r, n);
        lemma_stamps(r, n);
        lemma_marks_step(r.at(n), r.steps[n].act, r.at(j), k);
        reveal(stamped);
        assert forall|v: int, x: int| 0 <= v < j && #[trigger] acks_at(r, v, k, x) implies r.at(v).fl[sp(k)][x].time <= r.at(j).v.acked_at[sp(k)] by {
            assert(v != n);
        }
    }
}

/// A packet of `k`, no later space's having come with an ACK frame.
pub proof fn lemma_floors_frames(o: LdRun, n: LdRun, k: PacketKind, xs: Seq<(PacketKind, SpecFrame)>, now: u64, tp: AckTp)
    requires
        ld_ok(n),
        ld_frames(o, n, xs, now, tp),
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]).0 == k,
        floors(o),
        last_space(o.now_state(), k),
    ensures
        floors(n),
        forall|j: PacketKind| j != k ==> (#[trigger] n.now_state().la[sp(j)]) == o.now_state().la[sp(j)],
    decreases xs.len(),
{
    reveal_with_fuel(ld_frames, 1);
    if xs.len() == 0 {
        lemma_floors_idle(o, n);
    } else {
        let ys = xs.drop_last();
        let (a, b) = choose|a: LdRun, b: LdRun| ld_frames(o, a, ys, now, tp) && #[trigger] ld_frame(a, b, xs.last(), now, tp) && ld_idle(b, n);
        lemma_frames_grew(o, a, ys, now, tp);
        lemma_frame_grew(a, b, xs.last(), now, tp);
        lemma_idle_grew(b, n);
        lemma_grew_trans(a, b, n);
        lemma_before(o, a, n);
        lemma_before(a, b, n);
        assert forall|i: int| 0 <= i < ys.len() implies (#[trigger] ys[i]).0 == k by {
            assert(ys[i] == xs[i]);
        }
        lemma_floors_frames(o, a, k, ys, now, tp);
        assert(xs[xs.len() - 1].0 == k);
        assert(last_space(a.now_state(), k)) by {
            assert forall|j: PacketKind| sp(j) > sp(k) implies (#[trigger] a.now_state().la[sp(j)]) is None by {
                assert(o.now_state().la[sp(j)] is None);
                assert(a.now_state().la[sp(j)] == o.now_state().la[sp(j)]);
            }
        }
        if let SpecFrame::Ack(f) = xs.last().1 {
            lemma_floors_ack(a, b, k, f, now, tp);
        } else if b != a {
            // a PATH_RESPONSE starts a path again (RFC 9000 §9.4), which leaves the lost batches and `la` as they are
            let q = choose|q: u64| #[trigger] did_one(a, b, LdAct::Reset { q });
            assert(b.steps.len() == a.steps.len() + 1 && b.steps[a.steps.len() as int].act == LdAct::Reset { q });
            super::ld_run::lemma_timed_none(b, a.steps.len() as int);
            assert(paid(b, a.steps.len() as int)) by {
                reveal(super::ld_run::paid);
            }
            lemma_floors_on(a, b);
        }
        lemma_floors_idle(b, n);
        assert forall|j: PacketKind| j != k implies (#[trigger] n.now_state().la[sp(j)]) == o.now_state().la[sp(j)] by {
            assert(n.now_state().la[sp(j)] == b.now_state().la[sp(j)]);
            assert(b.now_state().la[sp(j)] == a.now_state().la[sp(j)]);
            assert(a.now_state().la[sp(j)] == o.now_state().la[sp(j)]);
        }
    }
}

pub proof fn lemma_floors_idle(o: LdRun, n: LdRun)
    requires
        ld_ok(n),
        ld_idle(o, n),
        floors(o),
    ensures
        floors(n),
        forall|k: PacketKind| (#[trigger] n.now_state().la[sp(k)]) == o.now_state().la[sp(k)],
{
    lemma_idle_grew(o, n);
    assert forall|v: int| o.steps.len() <= v < n.steps.len() implies !((#[trigger] n.steps[v]).act is Named) && !(n.steps[v].act is Acked) by {
        reveal(ld_idle);
        assert(no_frames(n.steps[v].act));
    }
    assert forall|v: int| o.steps.len() <= v < n.steps.len() implies !((#[trigger] n.steps[v]).act is Lost) && !(n.steps[v].act is Evicted) by {
        reveal(ld_idle);
        assert(no_frames(n.steps[v].act));
    }
    lemma_timed_none(n, o.steps.len() as int);
    lemma_paid_none(n, o.steps.len() as int);
    lemma_floors_on(o, n);
}

/// The recovery owes nothing after the steps of no frame, whatever its floors.
pub proof fn lemma_owed_idle(o: LdRun, n: LdRun)
    requires
        ld_ok(n),
        ld_idle(o, n),
        kept_up(o),
    ensures
        n.grew(o),
        kept_up(n),
{
    lemma_idle_grew(o, n);
    assert forall|v: int| o.steps.len() <= v < n.steps.len() implies !((#[trigger] n.steps[v]).act is Acked) by {
        reveal(ld_idle);
        assert(no_frames(n.steps[v].act));
    }
    assert forall|v: int| o.steps.len() <= v < n.steps.len() implies !((#[trigger] n.steps[v]).act is Lost) && !(n.steps[v].act is Evicted) by {
        reveal(ld_idle);
        assert(no_frames(n.steps[v].act));
    }
    lemma_timed_none(n, o.steps.len() as int);
    lemma_paid_none(n, o.steps.len() as int);
    lemma_kept_on(o, n);
}

/// ... and after an ACK frame: its loss pass took its news.
#[verifier::spinoff_prover]
proof fn lemma_owed_by_ack(o: LdRun, n: LdRun, k: PacketKind, a: SpecAck, now: u64, tp: AckTp)
    requires
        ld_ok(n),
        ld_acked(o, n, k, a, now, tp),
        kept_up(o),
    ensures
        n.grew(o),
        kept_up(n),
{
    let t = clamped(now, o.now_state().clock);
    reveal(ld_ack);
    let (m, q) = choose|m: LdRun, q: u64| #[trigger] ld_by(m, n, LdCause::Ack { k, a, now: t, q, mad: tp.mad }) && did_one(
        o,
        m,
        LdAct::Named { k, largest: a.largest },
    );
    let c = LdCause::Ack { k, a, now: t, q, mad: tp.mad };
    lemma_heard_one_grew(o, m, LdAct::Named { k, largest: a.largest });
    assert(n.grew(m)) by {
        reveal(ld_by);
    }
    lemma_grew_trans(o, m, n);
    lemma_kept_ack(o, m, n, k, a, t, tp, c);
}

/// ... and after the frames of a packet, none an answer to a path's challenge.
pub proof fn lemma_owed_frames(o: LdRun, n: LdRun, xs: Seq<(PacketKind, SpecFrame)>, now: u64, tp: AckTp)
    requires
        ld_ok(n),
        ld_frames(o, n, xs, now, tp),
        no_answer(xs),
        kept_up(o),
    ensures
        kept_up(n),
    decreases xs.len(),
{
    reveal_with_fuel(ld_frames, 1);
    if xs.len() == 0 {
        lemma_owed_idle(o, n);
    } else {
        let ys = xs.drop_last();
        let (a, b) = choose|a: LdRun, b: LdRun| ld_frames(o, a, ys, now, tp) && #[trigger] ld_frame(a, b, xs.last(), now, tp) && ld_idle(b, n);
        lemma_frames_grew(o, a, ys, now, tp);
        lemma_frame_grew(a, b, xs.last(), now, tp);
        lemma_idle_grew(b, n);
        lemma_grew_trans(a, b, n);
        lemma_before(o, a, n);
        lemma_before(a, b, n);
        assert forall|i: int| 0 <= i < ys.len() implies !((#[trigger] ys[i]).1 is PathResponse) by {
            assert(ys[i] == xs[i]);
        }
        lemma_owed_frames(o, a, ys, now, tp);
        assert(!(xs[xs.len() - 1].1 is PathResponse));
        if let SpecFrame::Ack(f) = xs.last().1 {
            lemma_owed_by_ack(a, b, xs.last().0, f, now, tp);
        } else {
            assert(b == a);
        }
        lemma_owed_idle(b, n);
    }
}

} // verus!
