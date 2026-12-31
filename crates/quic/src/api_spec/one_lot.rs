//! No second eviction before a packet is sent, and no second loss pass finds anything: the orderings of
//! a timer's losses and an eviction's that `master::lost_together`'s second arm asks about. An eviction of a lot (RFC 9002
//! §6.2.4) leaves room, and only a send takes it again.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::conn_api::{SpecRecBatch, SpecRecovery, SpecRecord};
#[cfg(verus_keep_ghost)]
use super::ld_run::*;
#[cfg(verus_keep_ghost)]
use crate::api::recovery::*;
#[cfg(verus_keep_ghost)]
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use crate::datagram::PathId;
#[cfg(verus_keep_ghost)]
use vstd::seq_lib::*;

verus! {

/// The records that count and are in no queue: those that only a send can add to.
pub open spec fn held_room(v: SpecRecovery) -> int {
    v.records_total - backlog_left(v.backlog) - v.teardown
}

proof fn lemma_left_push(b: Seq<SpecRecBatch>, x: SpecRecBatch)
    ensures
        backlog_left(b.push(x)) == backlog_left(b) + (x.records.len() - x.next) as nat,
    decreases b.len(),
{
    reveal_with_fuel(backlog_left, 2);
    if b.len() == 0 {
        assert(b.push(x).skip(1) =~= Seq::<SpecRecBatch>::empty());
        assert(b.push(x)[0] == x);
    } else {
        assert(b.push(x).skip(1) =~= b.skip(1).push(x));
        lemma_left_push(b.skip(1), x);
    }
}

/// A queue with a record left is counted.
proof fn lemma_front_counted(a: LdState)
    requires
        ld_fit(a),
        a.v.backlog.len() > 0,
        a.v.teardown == 0,
    ensures
        a.v.records_total >= 1,
{
    reveal(ld_fit);
    let x = a.v.backlog[0];
    assert(x.next < x.records.len() && x.space < 3);
    if x.gen != a.v.space_gen[x.space as int] {
        crate::api::recovery_inv::lemma_front_stale(a.v);
    } else {
        let i = x.space as int;
        let k = if i == 0 {
            PacketKind::Initial
        } else if i == 1 {
            PacketKind::Handshake
        } else {
            PacketKind::OneRtt
        };
        assert(sp(k) == i);
        let q = x.records[x.next as int].path;
        crate::api::recovery_inv::lemma_sums_front(a.v.backlog, x, a.v.space_gen, i as nat, q);
        crate::api::recovery_inv::lemma_left_step(x, q);
        assert(bl_count(a.v, k) >= 1);
        assert(crate::rec_link::store_link(a.v, k, a.fl[sp(k)]));
        assert(a.v.space_count[i] <= a.v.records_total);
    }
}

/// What a step that sends nothing does to the queue and the count.
proof fn lemma_room_step(a: LdState, act: LdAct, b: LdState)
    requires
        ld_step(a, act, b),
        !(act is Sent),
        ld_fit(a),
    ensures
        held_room(b.v) <= held_room(a.v),
{
    reveal_with_fuel(backlog_left, 2);
    assert(rec_inv(a.v)) by { reveal(ld_fit); }
    match act {
        LdAct::Acked { k, lo, hi, i, j } => {
            let recs = a.fl[sp(k)].subrange(i, j);
            if recs.len() > 0 {
                lemma_left_push(a.v.backlog, b.v.backlog.last());
            }
            assert(held_room(b.v) <= held_room(a.v));
        },
        LdAct::Lost { k, now, q, n, mad } => {
            if a.fl[sp(k)].take(n).len() > 0 {
                lemma_left_push(a.v.backlog, b.v.backlog.last());
            }
            assert(held_room(b.v) <= held_room(a.v));
        },
        LdAct::Evicted { k, mad } => {
            lemma_left_push(a.v.backlog, b.v.backlog.last());
            assert(held_room(b.v) <= held_room(a.v));
        },
        LdAct::Pump { mad, now } => {
            if a.v.teardown == 0 && a.v.backlog.len() > 0 {
                lemma_front_counted(a);
                let x = a.v.backlog[0];
                assert(x.next < x.records.len());
                if x.next + 1 < x.records.len() {
                    let y = SpecRecBatch { next: x.next + 1, ..x };
                    assert(a.v.backlog.update(0, y).skip(1) =~= a.v.backlog.skip(1));
                    assert(b.v.backlog == a.v.backlog.update(0, y));
                    assert(a.v.backlog.update(0, y)[0] == y);
                    assert(backlog_left(a.v.backlog) == (x.records.len() - x.next) as nat + backlog_left(a.v.backlog.skip(1)));
                    assert(backlog_left(b.v.backlog) == (y.records.len() - y.next) as nat + backlog_left(a.v.backlog.skip(1)));
                    assert(rec_act(a.v, b.v, a, act));
                    assert(rec_step_pump(a.v, b.v, mad, now));
                    assert(b.v.records_total == a.v.records_total - 1);
                } else {
                    assert(rec_step_pump(a.v, b.v, mad, now));
                    assert(b.v.records_total == a.v.records_total - 1);
                    assert(backlog_left(a.v.backlog) == (x.records.len() - x.next) as nat + backlog_left(a.v.backlog.skip(1)));
                    assert(b.v.backlog == a.v.backlog.skip(1));
                }
            }
            assert(held_room(b.v) <= held_room(a.v));
        },
        LdAct::Discard { k } => {
            assert(held_room(b.v) == held_room(a.v) - a.fl[sp(k)].len());
        },
        LdAct::Path { .. } | LdAct::Reset { .. } | LdAct::Sample { .. } | LdAct::Newly { .. } | LdAct::LossTime { .. } | LdAct::Pto { .. }
        | LdAct::Burst | LdAct::Limited { .. } | LdAct::Lapse { .. } => {
            assert(rec_act(a.v, b.v, a, act));
            assert(b.v.backlog == a.v.backlog && b.v.teardown == a.v.teardown && b.v.records_total == a.v.records_total);
        },
        LdAct::Number { .. } | LdAct::Named { .. } => {
            assert(b.v == a.v);
        },
        LdAct::Sent { .. } => {},
    }
}

/// Steps `i` to `j` of the run send nothing.
pub open spec fn unsent(r: LdRun, i: int, j: int) -> bool {
    forall|s: int| i <= s < j ==> !((#[trigger] r.steps[s]).act is Sent)
}

/// The state before step `i` has its invariant.
proof fn lemma_inv_at(r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
    ensures
        ld_fit(r.at(i)),
        rec_inv(r.at(i).v),
        ld_step(r.at(i), r.steps[i].act, r.steps[i].to),
{
    hide(ready);
    hide(ld_step);
    reveal(ld_ok);
    assert(r.steps[i].act == r.steps[i].act);
    if i > 0 {
        assert(r.steps[i - 1].act == r.steps[i - 1].act);
        assert(ld_fit(r.steps[i - 1].to));
        assert(r.at(i) == r.steps[i - 1].to);
    } else {
        lemma_ld_init_fit(r.first);
    }
    reveal(ld_fit);
}

proof fn lemma_room_run(r: LdRun, i: int, j: int)
    requires
        ld_ok(r),
        0 <= i <= j < r.steps.len(),
        unsent(r, i, j),
    ensures
        held_room(r.at(j).v) <= held_room(r.at(i).v),
    decreases j - i,
{
    if i < j {
        lemma_room_run(r, i, j - 1);
        lemma_inv_at(r, j - 1);
        assert(!(r.steps[j - 1].act is Sent));
        lemma_room_step(r.at(j - 1), r.steps[j - 1].act, r.steps[j - 1].to);
        assert(r.at(j) == r.steps[j - 1].to);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.4
//# Alternatively, instead of sending an ack-eliciting packet, the sender
//# MAY mark any packets still in flight as lost.
/// After an eviction of a lot, three packets of a space with an acknowledgment, no other eviction comes before a packet is sent.
pub proof fn theorem_one_lot_a_send_rfc9002_6_2(r: LdRun, i: int, j: int)
    requires
        ld_ok(r),
        0 <= i < j < r.steps.len(),
        r.steps[i].act matches LdAct::Evicted { k, .. } && r.at(i).la[sp(k)] is Some,
        r.steps[j].act is Evicted,
    ensures
        !unsent(r, i + 1, j),
{
    if unsent(r, i + 1, j) {
        lemma_inv_at(r, i);
        lemma_inv_at(r, j);
        let (a, k, mad) = (r.at(i), r.steps[i].act->Evicted_k, r.steps[i].act->Evicted_mad);
        let b = r.steps[i].to;
        assert(evicted_step(a, b, k, mad));
        assert(r.at(i + 1) == b);
        assert(a.v.teardown == 0 && a.v.backlog.len() == 0);
        assert(evict_n(a, k) == 3);
        lemma_left_push(a.v.backlog, b.v.backlog.last());
        assert(backlog_left(a.v.backlog) == 0) by { reveal_with_fuel(backlog_left, 2); }
        assert(held_room(b.v) == held_room(a.v) - 3);
        lemma_room_run(r, i + 1, j);
        let c = r.at(j);
        assert(evicted_step(c, r.steps[j].to, r.steps[j].act->Evicted_k, r.steps[j].act->Evicted_mad));
        assert(backlog_left(c.v.backlog) == 0) by { reveal_with_fuel(backlog_left, 2); }
        assert(false);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.1
//# *  The packet is unacknowledged, in flight, and was sent prior to an
//#    acknowledged packet.
/// A loss pass takes every packet that is due: another at the same time, by the same delay and with no packet acknowledged in
/// between, declares none lost.
pub proof fn theorem_one_pass_rfc9002_6_1(a: LdState, b: LdState, c: LdState, d: LdState, k: PacketKind, now: u64, q: PathId, n: int,
    mad: u64, m: int, mad2: u64)
    requires
        lost_step(a, b, k, now, q, n, mad),
        lost_step(c, d, k, now, q, m, mad2),
        c.fl[sp(k)] == b.fl[sp(k)],
        c.la[sp(k)] == b.la[sp(k)],
        c.v.rtt[q] == a.v.rtt[q],
        0 <= sp(k) < a.fl.len(),
    ensures
        m == 0,
{
    let s = a.fl[sp(k)];
    assert(b.fl[sp(k)] == s.skip(n));
    assert(b.la == a.la);
    if m > 0 {
        let x = c.fl[sp(k)][0];
        assert(x == s[n]);
        assert(crate::api_spec::ld_run::first_lost(c.fl[sp(k)], c.la[sp(k)]->0, now, loss_delay_spec(c.v.rtt[q]), m));
        assert(crate::api_spec::ld_run::rfc_lost(c.fl[sp(k)][0], c.la[sp(k)]->0, now, loss_delay_spec(c.v.rtt[q])));
        assert(!crate::api_spec::ld_run::rfc_lost(s[n], a.la[sp(k)]->0, now, loss_delay_spec(a.v.rtt[q])));
    }
}

} // verus!
