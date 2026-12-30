//! The controller takes the packets of one batch, all of them, before it takes one of the next (`theorem_batch_unbroken`): when persistent
//! congestion is judged of a batch's lost ones (RFC 9002 §7.6.2), at its last packet or for a discardable space at any, no packet of a batch
//! judged later was taken. So two packets that show persistent congestion show it once. The record taken next is taken for the first time
//! (`theorem_next_undrawn`).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::ld_fate::*;
use super::ld_fence::*;
use super::ld_fold::{detected, detects, fates, lemma_pump_queue, lemma_queue_kept, taken, takes, theorem_declared_in_order, waiting, Fate};
use super::ld_persist::*;
use super::ld_run::*;
use super::ld_thm::*;
use crate::api::recovery::*;
use crate::api_spec::conn_api::*;
use crate::payload::PacketKind;

verus! {

pub open spec fn fate_of(b: SpecRecBatch, y: int) -> Fate {
    Fate { lost: b.lost, space: b.space, gen: b.gen, r: b.records[y] }
}

/// The controller took packet `pn` of `k` in the first `i` steps, or dropped it with its space's keys.
pub open spec fn drawn(r: LdRun, i: int, k: PacketKind, pn: u64) -> bool {
    exists|x: int| 0 <= x < taken(r, i).len() && (#[trigger] taken(r, i)[x]).space == sp(k) && taken(r, i)[x].r.pn == pn
}

/// Step `v` takes the last packet of a batch.
pub open spec fn ends_batch(r: LdRun, v: int) -> bool {
    let q = r.at(v).v;
    &&& 0 <= v < r.steps.len()
    &&& r.steps[v].act is Pump && q.teardown == 0 && q.backlog.len() > 0
    &&& q.backlog[0].next + 1 >= q.backlog[0].records.len()
}

/// Only the first batch is begun, and its packets taken are the last taken, `t` of them all.
pub open spec fn begun(q: Seq<SpecRecBatch>, t: Seq<Fate>) -> bool {
    &&& forall|i: int| 0 < i < q.len() ==> (#[trigger] q[i]).next == 0
    &&& q.len() > 0 ==> q[0].next <= t.len() && forall|y: int| 0 <= y < q[0].next ==> t[t.len() - q[0].next + y] == #[trigger] fate_of(q[0], y)
}

/// How a step moves the queue.
#[verifier::spinoff_prover]
pub proof fn lemma_queue_moves(a: LdState, act: LdAct, b: LdState)
    requires
        ld_step(a, act, b),
    ensures
        ({
            let (p, q, t) = (a.v.backlog, b.v.backlog, takes(a, act));
            ||| t.len() == 0 && (q == p || q.len() == p.len() + 1 && q.drop_last() == p && q.last().next == 0)
            ||| p.len() > 0 && a.v.teardown == 0 && act is Pump && t == seq![fate_of(p[0], p[0].next as int)] && q == if p[0].next + 1 >= p[0].records.len() {
                p.skip(1)
            } else {
                p.update(0, SpecRecBatch { next: p[0].next + 1, ..p[0] })
            }
        }),
{
    let (p, q) = (a.v.backlog, b.v.backlog);
    if act is Acked || act is Lost || act is Evicted {
        if q != p {
            assert(q.drop_last() =~= p);
        }
    } else if act is Pump {
        lemma_pump_queue(a.v, b.v, act->Pump_mad, act->Pump_now);
    } else {
        lemma_queue_kept(a, act, b);
    }
}

proof fn lemma_begun_step(p: Seq<SpecRecBatch>, t: Seq<Fate>)
    requires
        begun(p, t),
        p.len() > 0,
        p[0].next < p[0].records.len(),
    ensures
        begun(p.skip(1), t.push(fate_of(p[0], p[0].next as int))),
        begun(p.update(0, SpecRecBatch { next: p[0].next + 1, ..p[0] }), t.push(fate_of(p[0], p[0].next as int))),
{
    let f = fate_of(p[0], p[0].next as int);
    let u = t.push(f);
    let c = SpecRecBatch { next: p[0].next + 1, ..p[0] };
    assert forall|y: int| 0 <= y < c.next implies u[u.len() - c.next + y] == #[trigger] fate_of(c, y) by {
        assert(fate_of(c, y) == fate_of(p[0], y));
    }
}

/// All along the run.
#[verifier::spinoff_prover]
pub proof fn lemma_begun(r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
    ensures
        begun(r.at(i).v.backlog, taken(r, i)),
    decreases i,
{
    if i == 0 {
        reveal(ld_ok);
    } else {
        let n = i - 1;
        lemma_begun(r, n);
        lemma_at(r, n);
        lemma_fit(r, n);
        let (a, act, b) = (r.at(n), r.steps[n].act, r.at(i));
        let (p, q, t, s) = (a.v.backlog, b.v.backlog, taken(r, n), takes(a, act));
        lemma_queue_moves(a, act, b);
        if s.len() == 0 {
            assert(taken(r, i) =~= t);
            if q != p {
                assert forall|m: int| 0 <= m < p.len() implies q[m] == p[m] by {
                    assert(q.drop_last()[m] == q[m]);
                }
            }
        } else {
            assert(p[0].next < p[0].records.len()) by { reveal(rec_inv); }
            lemma_begun_step(p, t);
            assert(taken(r, i) =~= t.push(s[0]));
        }
    }
}

/// What was taken stays so.
pub proof fn lemma_taken_grows(r: LdRun, i: int, j: int)
    requires
        0 <= i <= j,
    ensures
        taken(r, i).is_prefix_of(taken(r, j)),
    decreases j - i,
{
    if i < j {
        lemma_taken_grows(r, i, j - 1);
    }
}

/// Where a packet detected was so.
proof fn lemma_detected_where(r: LdRun, m: int, x: int) -> (o: (int, int))
    requires
        0 <= m,
        0 <= x < detected(r, m).len(),
    ensures
        0 <= o.0 < m,
        0 <= o.1 < detects(r.at(o.0), r.steps[o.0].act).len(),
        detects(r.at(o.0), r.steps[o.0].act)[o.1] == detected(r, m)[x],
        x == detected(r, o.0).len() + o.1,
        detected(r, o.0 + 1).len() <= detected(r, m).len(),
    decreases m,
{
    let n = m - 1;
    if x < detected(r, n).len() {
        lemma_detected_where(r, n, x)
    } else {
        (n, x - detected(r, n).len())
    }
}

/// A packet that step `u` detects was in flight.
#[verifier::spinoff_prover]
proof fn lemma_detects_at(r: LdRun, u: int, y: int) -> (o: (PacketKind, int))
    requires
        ld_ok(r),
        0 <= u < r.steps.len(),
        0 <= y < detects(r.at(u), r.steps[u].act).len(),
    ensures
        detected_at(r, u, o.0, o.1),
        detects(r.at(u), r.steps[u].act)[y].space == sp(o.0),
        detects(r.at(u), r.steps[u].act)[y].r == r.at(u).fl[sp(o.0)][o.1],
{
    lemma_at(r, u);
    match r.steps[u].act {
        LdAct::Acked { k, i, j, .. } => (k, i + y),
        LdAct::Lost { k, .. } => (k, y),
        LdAct::Evicted { k, .. } => (k, 1 + y),
        _ => (PacketKind::Initial, 0),
    }
}

/// Packet `x` detected was in flight before the step that did.
pub proof fn lemma_detected_from(r: LdRun, m: int, x: int) -> (o: (int, PacketKind, int))
    requires
        ld_ok(r),
        0 <= m <= r.steps.len(),
        0 <= x < detected(r, m).len(),
    ensures
        o.0 < m,
        detected_at(r, o.0, o.1, o.2),
{
    let (u, y) = lemma_detected_where(r, m, x);
    let (k, z) = lemma_detects_at(r, u, y);
    (u, k, z)
}

/// No packet is detected twice.
#[verifier::spinoff_prover]
pub proof fn lemma_detected_apart(r: LdRun, m: int, x: int, y: int)
    requires
        ld_ok(r),
        0 <= m <= r.steps.len(),
        0 <= x < y < detected(r, m).len(),
        detected(r, m)[x].space == detected(r, m)[y].space,
    ensures
        detected(r, m)[x].r.pn != detected(r, m)[y].r.pn,
{
    let (u, a) = lemma_detected_where(r, m, x);
    let (v, b) = lemma_detected_where(r, m, y);
    if u == v {
        lemma_fate_step(r, u);
    } else {
        if v < u {
            lemma_detected_grows(r, v + 1, u);
            assert(false);
        }
        let (k, i) = lemma_detects_at(r, u, a);
        let (l, j) = lemma_detects_at(r, v, b);
        assert(k == l);
        theorem_detected_once(r, u, v, k, i, j);
    }
}

proof fn lemma_detected_grows(r: LdRun, i: int, j: int)
    requires
        0 <= i <= j,
    ensures
        detected(r, i).len() <= detected(r, j).len(),
    decreases j - i,
{
    if i < j {
        lemma_detected_grows(r, i, j - 1);
    }
}

/// After the last packet of a batch is taken at step `v`, the first batch's packets are taken later.
#[verifier::spinoff_prover]
proof fn lemma_begun_after(r: LdRun, v: int, i: int)
    requires
        ld_ok(r),
        ends_batch(r, v),
        v < i <= r.steps.len(),
        r.at(i).v.backlog.len() > 0,
    ensures
        taken(r, v + 1).len() + r.at(i).v.backlog[0].next <= taken(r, i).len(),
    decreases i,
{
    let n = i - 1;
    lemma_at(r, n);
    lemma_fit(r, n);
    lemma_begun(r, n);
    let (a, act, b) = (r.at(n), r.steps[n].act, r.at(i));
    let (p, q, s) = (a.v.backlog, b.v.backlog, takes(a, act));
    lemma_queue_moves(a, act, b);
    lemma_taken_grows(r, v + 1, i);
    if n > v {
        lemma_taken_grows(r, v + 1, n);
        if p.len() > 0 {
            lemma_begun_after(r, v, n);
            if s.len() == 0 && q != p {
                assert(q.drop_last()[0] == q[0]);
            }
        }
    }
}

/// Step `v` takes a packet of a batch of another space than `k`.
pub open spec fn takes_other(r: LdRun, v: int, k: PacketKind) -> bool {
    let q = r.at(v).v;
    &&& 0 <= v < r.steps.len()
    &&& r.steps[v].act is Pump && q.teardown == 0 && q.backlog.len() > 0
    &&& q.backlog[0].space != sp(k)
}

/// After step `v` takes a packet, the packets taken of a first batch of another space are taken later.
#[verifier::spinoff_prover]
proof fn lemma_begun_other(r: LdRun, v: int, i: int, k: PacketKind)
    requires
        ld_ok(r),
        takes_other(r, v, k),
        v < i <= r.steps.len(),
        r.at(i).v.backlog.len() > 0,
        r.at(i).v.backlog[0].space != r.at(v).v.backlog[0].space,
        r.at(i).v.backlog[0].next > 0,
    ensures
        taken(r, v + 1).len() + r.at(i).v.backlog[0].next <= taken(r, i).len(),
    decreases i,
{
    let n = i - 1;
    lemma_at(r, n);
    lemma_fit(r, n);
    lemma_begun(r, n);
    let (a, act, b) = (r.at(n), r.steps[n].act, r.at(i));
    let (p, q, s) = (a.v.backlog, b.v.backlog, takes(a, act));
    lemma_queue_moves(a, act, b);
    lemma_taken_grows(r, v + 1, i);
    if s.len() == 0 {
        if q != p {
            assert(q.drop_last()[0] == q[0]);
        }
    } else {
        lemma_taken_grows(r, v + 1, n + 1);
        assert(taken(r, i) == taken(r, n) + s);
        if p[0].next + 1 >= p[0].records.len() {
            assert(q[0] == p[1]);
        }
    }
    if n > v {
        lemma_taken_grows(r, v + 1, n);
        if p.len() > 0 && p[0].next > 0 && p[0].space != r.at(v).v.backlog[0].space {
            lemma_begun_other(r, v, n, k);
        }
    }
}

/// When step `v` had taken the last packet of a batch, or a packet of another space's, no packet was taken of the one that is first after
/// `i` steps.
#[verifier::spinoff_prover]
pub proof fn theorem_batch_unbroken(r: LdRun, v: int, i: int, k: PacketKind, y: int)
    requires
        ld_ok(r),
        ends_batch(r, v) || takes_other(r, v, k),
        v < i <= r.steps.len(),
        r.at(i).v.backlog.len() > 0,
        r.at(i).v.backlog[0].space == sp(k),
        0 <= y < r.at(i).v.backlog[0].next,
    ensures
        !drawn(r, v + 1, k, r.at(i).v.backlog[0].records[y].pn),
{
    let b = r.at(i).v.backlog[0];
    let (t, d) = (taken(r, i), detected(r, i));
    lemma_begun(r, i);
    if ends_batch(r, v) {
        lemma_begun_after(r, v, i);
    } else {
        lemma_begun_other(r, v, i, k);
    }
    lemma_taken_grows(r, v + 1, i);
    theorem_declared_in_order(r, i);
    let z = t.len() - b.next + y;
    assert(t[z] == fate_of(b, y));
    assert(d[z] == t[z]);
    if drawn(r, v + 1, k, b.records[y].pn) {
        let x = choose|x: int| 0 <= x < taken(r, v + 1).len() && (#[trigger] taken(r, v + 1)[x]).space == sp(k) && taken(r, v + 1)[x].r.pn == b.records[y].pn;
        assert(t[x] == taken(r, v + 1)[x]);
        assert(d[x] == t[x]);
        lemma_detected_apart(r, i, x, z);
    }
}

proof fn lemma_waiting_front(q: Seq<SpecRecBatch>, y: int)
    requires
        q.len() > 0,
        q[0].next <= y < q[0].records.len(),
    ensures
        y - q[0].next < waiting(q).len(),
        waiting(q)[y - q[0].next] == fate_of(q[0], y),
    decreases q.len(),
{
    let b = q.last();
    if q.len() == 1 {
        assert(q.drop_last() =~= Seq::<SpecRecBatch>::empty());
        assert(waiting(q.drop_last()) =~= Seq::<Fate>::empty());
        assert(waiting(q) =~= fates(b.lost, b.space, b.gen, b.records.skip(b.next as int)));
    } else {
        assert(q.drop_last()[0] == q[0]);
        lemma_waiting_front(q.drop_last(), y);
    }
}

/// The records the controller has yet to take of the first batch were not taken before.
#[verifier::spinoff_prover]
pub proof fn theorem_next_undrawn(r: LdRun, i: int, k: PacketKind, y: int)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
        r.at(i).v.backlog.len() > 0,
        r.at(i).v.backlog[0].space == sp(k),
        r.at(i).v.backlog[0].next <= y < r.at(i).v.backlog[0].records.len(),
    ensures
        !drawn(r, i, k, r.at(i).v.backlog[0].records[y].pn),
{
    let b = r.at(i).v.backlog[0];
    let (t, d) = (taken(r, i), detected(r, i));
    let pn = b.records[y].pn;
    theorem_declared_in_order(r, i);
    lemma_waiting_front(r.at(i).v.backlog, y);
    let z = t.len() + y - b.next;
    assert(d[z] == fate_of(b, y));
    if drawn(r, i, k, pn) {
        let x = choose|x: int| 0 <= x < taken(r, i).len() && (#[trigger] taken(r, i)[x]).space == sp(k) && taken(r, i)[x].r.pn == pn;
        assert(d[x] == t[x]);
        lemma_detected_apart(r, i, x, z);
    }
}

} // verus!
