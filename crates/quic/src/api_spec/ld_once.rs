//! RFC 9000 §13.3: at most one record ever carries HANDSHAKE_DONE at a time, so an owed one is carried by none. `lone_done` says of
//! the records of the 1-RTT space (in flight, or detected and not reported) that at most one carries the frame, and only while it
//! counts as sent; and an acknowledged one that is not reported is still among them.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::ld_held::*;
use super::ld_run::*;
#[cfg(verus_keep_ghost)]
use super::ld_sent::*;
#[cfg(verus_keep_ghost)]
use crate::api::recovery::*;
#[cfg(verus_keep_ghost)]
use super::ld_heard::did_one;
use crate::api_spec::conn_api::{SpecRecBatch, SpecRecord, SpecRecovery};
use crate::conn::HsDone;
use crate::payload::PacketKind;
use crate::sent::RecFrame;

verus! {

pub open spec fn holds_done(r: SpecRecord) -> bool {
    r.frames.contains(RecFrame::HandshakeDone)
}

/// How many of `rs` carry HANDSHAKE_DONE.
pub open spec fn done_in(rs: Seq<SpecRecord>) -> nat
    decreases rs.len(),
{
    if rs.len() == 0 {
        0
    } else {
        done_in(rs.drop_last()) + if holds_done(rs.last()) { 1nat } else { 0nat }
    }
}

/// ... of the records of batch `b` that wait for their report.
pub open spec fn batch_done(b: SpecRecBatch) -> nat {
    if b.space == 2 { done_in(b.records.skip(b.next as int)) } else { 0 }
}

pub open spec fn done_waiting(b: Seq<SpecRecBatch>) -> nat
    decreases b.len(),
{
    if b.len() == 0 {
        0
    } else {
        done_waiting(b.drop_last()) + batch_done(b.last())
    }
}

/// The records of the 1-RTT space, in flight or waiting for their report, that carry HANDSHAKE_DONE.
pub open spec fn done_held(s: LdState) -> nat {
    done_in(s.fl[2]) + done_waiting(s.v.backlog)
}

/// An acknowledged one waits for its report.
#[verifier::opaque]
pub open spec fn ack_waits(v: SpecRecovery) -> bool {
    exists|i: int, j: int|
        0 <= i < v.backlog.len() && !v.backlog[i].lost && v.backlog[i].space == 2 && v.backlog[i].next <= j < v.backlog[i].records.len()
            && holds_done(#[trigger] v.backlog[i].records[j])
}

/// The invariant after `m` steps.
#[verifier::opaque]
pub open spec fn lone_at(r: LdRun, m: int, done: HsDone) -> bool {
    let s = r.at(m);
    s.v.space_gen[2] == 0 ==> {
        &&& done_held(s) <= 1
        &&& !(done is Sent) ==> done_held(s) == 0
        &&& acked_once(r, m, Claim::Is(RecFrame::HandshakeDone)) ==> done is Acked || ack_waits(s.v)
    }
}

pub open spec fn lone_done(r: LdRun, done: HsDone) -> bool {
    lone_at(r, r.steps.len() as int, done)
}

/// A step that sends HANDSHAKE_DONE at 1-RTT.
pub open spec fn sends_done(act: LdAct) -> bool {
    act matches LdAct::Sent { k, r, .. } && k is OneRtt && holds_done(r)
}

// =====================================================================================================================
// Counting
// =====================================================================================================================

pub proof fn lemma_done_in_add(a: Seq<SpecRecord>, b: Seq<SpecRecord>)
    ensures
        done_in(a + b) == done_in(a) + done_in(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        lemma_done_in_add(a, b.drop_last());
    }
}

/// The same frames, the same count.
pub proof fn lemma_done_in_same(a: Seq<SpecRecord>, b: Seq<SpecRecord>)
    requires
        a.len() == b.len(),
        forall|x: int| 0 <= x < a.len() ==> (#[trigger] a[x]).frames == b[x].frames,
    ensures
        done_in(a) == done_in(b),
    decreases a.len(),
{
    if a.len() > 0 {
        assert(a.last().frames == b.last().frames);
        assert forall|x: int| 0 <= x < a.drop_last().len() implies (#[trigger] a.drop_last()[x]).frames == b.drop_last()[x].frames by {
            assert(a[x].frames == b[x].frames);
        }
        lemma_done_in_same(a.drop_last(), b.drop_last());
    }
}

/// One that carries it is counted.
pub proof fn lemma_done_in_has(rs: Seq<SpecRecord>, x: int)
    requires
        0 <= x < rs.len(),
        holds_done(rs[x]),
    ensures
        done_in(rs) > 0,
    decreases rs.len(),
{
    if x < rs.len() - 1 {
        assert(rs.drop_last()[x] == rs[x]);
        lemma_done_in_has(rs.drop_last(), x);
    }
}

pub proof fn lemma_waiting_push(b: Seq<SpecRecBatch>, x: SpecRecBatch)
    ensures
        done_waiting(b.push(x)) == done_waiting(b) + batch_done(x),
{
    assert(b.push(x).drop_last() =~= b);
}

/// The front batch and the rest.
pub proof fn lemma_waiting_front(b: Seq<SpecRecBatch>)
    requires
        b.len() > 0,
    ensures
        done_waiting(b) == batch_done(b[0]) + done_waiting(b.skip(1)),
    decreases b.len(),
{
    if b.len() == 1 {
        assert(b.skip(1) =~= Seq::<SpecRecBatch>::empty());
        assert(b.drop_last() =~= Seq::<SpecRecBatch>::empty());
    } else {
        lemma_waiting_front(b.drop_last());
        assert(b.skip(1).drop_last() =~= b.drop_last().skip(1));
        assert(b.skip(1).last() == b.last());
        assert(b.drop_last()[0] == b[0]);
    }
}

/// Some batch's record that waits and carries it is counted.
pub proof fn lemma_waiting_has(b: Seq<SpecRecBatch>, i: int, j: int)
    requires
        0 <= i < b.len(),
        b[i].space == 2,
        b[i].next <= j < b[i].records.len(),
        holds_done(b[i].records[j]),
    ensures
        done_waiting(b) > 0,
    decreases b.len(),
{
    if i == b.len() - 1 {
        let t = b[i].records.skip(b[i].next as int);
        assert(t[j - b[i].next] == b[i].records[j]);
        lemma_done_in_has(t, j - b[i].next);
    } else {
        assert(b.drop_last()[i] == b[i]);
        lemma_waiting_has(b.drop_last(), i, j);
    }
}

pub proof fn lemma_ack_waits_counted(v: SpecRecovery)
    requires
        ack_waits(v),
    ensures
        done_waiting(v.backlog) > 0,
{
    reveal(ack_waits);
    let (i, j) = choose|i: int, j: int|
        0 <= i < v.backlog.len() && !v.backlog[i].lost && v.backlog[i].space == 2 && v.backlog[i].next <= j < v.backlog[i].records.len()
            && holds_done(#[trigger] v.backlog[i].records[j]);
    lemma_waiting_has(v.backlog, i, j);
}

/// Detected records join the backlog: they are counted there, and what waited waits.
proof fn lemma_push_count(v: SpecRecovery, w: SpecRecovery, k: PacketKind, lost: bool, recs: Seq<SpecRecord>, mad: u64)
    requires
        detected(v, w, k, lost, recs, mad),
    ensures
        done_waiting(w.backlog) == done_waiting(v.backlog) + if k is OneRtt { done_in(recs) } else { 0nat },
        ack_waits(v) ==> ack_waits(w),
        !lost && k is OneRtt && done_in(recs) > 0 ==> ack_waits(w),
{
    if recs.len() > 0 {
        let x = SpecRecBatch { lost, space: sp(k) as nat, gen: v.space_gen[sp(k)], records: recs, next: 0, floor: lot_floor(v, k, recs), est: v.rtt, mad };
        assert(w.backlog == v.backlog.push(x));
        lemma_waiting_push(v.backlog, x);
        assert(recs.skip(0) =~= recs);
        if ack_waits(v) {
            reveal(ack_waits);
            let (i, j) = choose|i: int, j: int|
                0 <= i < v.backlog.len() && !v.backlog[i].lost && v.backlog[i].space == 2 && v.backlog[i].next <= j < v.backlog[i].records.len()
                    && holds_done(#[trigger] v.backlog[i].records[j]);
            assert(w.backlog[i] == v.backlog[i]);
            assert(holds_done(w.backlog[i].records[j]));
        }
        if !lost && k is OneRtt && done_in(recs) > 0 {
            let j = lemma_done_in_where(recs);
            reveal(ack_waits);
            let i = v.backlog.len() as int;
            assert(w.backlog[i] == x);
            assert(holds_done(w.backlog[i].records[j]));
        }
    } else {
        assert(done_in(recs) == 0);
    }
}

pub proof fn lemma_done_in_where(rs: Seq<SpecRecord>) -> (x: int)
    requires
        done_in(rs) > 0,
    ensures
        0 <= x < rs.len(),
        holds_done(rs[x]),
    decreases rs.len(),
{
    if holds_done(rs.last()) {
        rs.len() - 1
    } else {
        let x = lemma_done_in_where(rs.drop_last());
        assert(rs.drop_last()[x] == rs[x]);
        x
    }
}

// =====================================================================================================================
// One step but a report's
// =====================================================================================================================

#[verifier::spinoff_prover]
proof fn lemma_count_acked(a: LdState, b: LdState, k: PacketKind, lo: u64, hi: u64, i: int, j: int)
    requires
        a.fl.len() == 3,
        acked_step(a, b, k, lo, hi, i, j),
    ensures
        done_held(b) == done_held(a),
        ack_waits(a.v) ==> ack_waits(b.v),
        k is OneRtt && done_in(a.fl[2].subrange(i, j)) > 0 ==> ack_waits(b.v),
        b.v.space_gen == a.v.space_gen,
{
    let s = a.fl[sp(k)];
    let (x, y, z) = (s.subrange(0, i), s.subrange(i, j), s.subrange(j, s.len() as int));
    lemma_push_count(a.v, b.v, k, false, y, 0);
    if k is OneRtt {
        let z2 = first_after_acked(z);
        assert forall|q: int| 0 <= q < z2.len() implies (#[trigger] z2[q]).frames == z[q].frames by {}
        lemma_done_in_same(z2, z);
        assert(b.fl[2] == x + z2);
        assert(s =~= x + y + z);
        lemma_done_in_add(x, z2);
        lemma_done_in_add(x, y);
        lemma_done_in_add(x + y, z);
    } else {
        assert(b.fl[2] == a.fl[2]);
    }
}

/// The first `n` in flight go to the backlog as lost (`Lost`).
#[verifier::spinoff_prover]
proof fn lemma_count_lost(a: LdState, b: LdState, k: PacketKind, n: int, mad: u64)
    requires
        a.fl.len() == 3,
        0 <= n <= a.fl[sp(k)].len(),
        detected(a.v, b.v, k, true, a.fl[sp(k)].take(n), mad),
        b.fl == a.fl.update(sp(k), a.fl[sp(k)].skip(n)),
    ensures
        done_held(b) == done_held(a),
        ack_waits(a.v) ==> ack_waits(b.v),
{
    let s = a.fl[sp(k)];
    lemma_push_count(a.v, b.v, k, true, s.take(n), mad);
    if k is OneRtt {
        assert(s =~= s.take(n) + s.skip(n));
        lemma_done_in_add(s.take(n), s.skip(n));
    } else {
        assert(b.fl[2] == a.fl[2]);
    }
}

/// The lot after the oldest in flight goes there (`Evicted`).
#[verifier::spinoff_prover]
proof fn lemma_count_evicted(a: LdState, b: LdState, k: PacketKind, mad: u64)
    requires
        a.fl.len() == 3,
        evicted_step(a, b, k, mad),
    ensures
        done_held(b) == done_held(a),
        ack_waits(a.v) ==> ack_waits(b.v),
{
    let s = a.fl[sp(k)];
    let m = evict_n(a, k);
    let (x, y, z) = (s.take(1), s.subrange(1, 1 + m), s.skip(1 + m));
    lemma_evict_recs(s, m);
    lemma_push_count(a.v, b.v, k, true, y, mad);
    if k is OneRtt {
        let t = b.fl[2];
        assert forall|q: int| 0 <= q < t.len() implies (#[trigger] t[q]).frames == (x + z)[q].frames by {}
        lemma_done_in_same(t, x + z);
        assert(s =~= x + y + z);
        lemma_done_in_add(x, z);
        lemma_done_in_add(x, y);
        lemma_done_in_add(x + y, z);
    } else {
        assert(b.fl[2] == a.fl[2]);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_count_sent(a: LdState, b: LdState, k: PacketKind, r: SpecRecord, probe: bool)
    requires
        a.fl.len() == 3,
        sent_step(a, b, k, r, probe),
    ensures
        done_held(b) == done_held(a) + if sends_done(LdAct::Sent { k, r, probe }) { 1nat } else { 0nat },
        ack_waits(a.v) ==> ack_waits(b.v),
        b.v.space_gen == a.v.space_gen,
{
    assert(b.v.backlog == a.v.backlog);
    if ack_waits(a.v) {
        reveal(ack_waits);
    }
    if k is OneRtt {
        assert(b.fl[2] == a.fl[2].push(r));
        assert(a.fl[2].push(r).drop_last() =~= a.fl[2]);
    } else {
        assert(b.fl[2] == a.fl[2]);
    }
}

/// A step but a report's moves the records that carry it, and adds one only by sending it.
#[verifier::spinoff_prover]
proof fn lemma_count_step(a: LdState, act: LdAct, b: LdState)
    requires
        a.fl.len() == 3,
        a.v.space_gen.len() == 3,
        ld_step(a, act, b),
        !(act is Pump),
        b.v.space_gen[2] == 0,
    ensures
        a.v.space_gen[2] == 0,
        done_held(b) == done_held(a) + if sends_done(act) { 1nat } else { 0nat },
        ack_waits(a.v) ==> ack_waits(b.v),
        act matches LdAct::Acked { k, i, j, .. } && k is OneRtt && done_in(a.fl[2].subrange(i, j)) > 0 ==> ack_waits(b.v),
{
    match act {
        LdAct::Sent { k, r, probe } => lemma_count_sent(a, b, k, r, probe),
        LdAct::Acked { k, lo, hi, i, j } => lemma_count_acked(a, b, k, lo, hi, i, j),
        LdAct::Lost { k, now, q, n, mad } => {
            assert(b.fl == a.fl.update(sp(k), a.fl[sp(k)].skip(n)));
            lemma_count_lost(a, b, k, n, mad);
        },
        LdAct::Evicted { k, mad } => {
            lemma_count_evicted(a, b, k, mad);
        },
        _ => {
            assert(b.fl[2] == a.fl[2] && b.v.backlog == a.v.backlog);
            if ack_waits(a.v) {
                reveal(ack_waits);
            }
        },
    }
}

/// The acknowledgments of one step more.
proof fn lemma_acked_step_one(r: LdRun, t: int, f: Claim)
    requires
        acked_once(r, t + 1, f),
        !acked_once(r, t, f),
        0 <= t,
    ensures
        r.steps[t].act matches LdAct::Acked { k, i, j, .. } && k is OneRtt && exists|x: int| i <= x < j && bears(#[trigger] r.at(t).fl[2][x].frames, f),
{
    reveal(acked_once);
    let (u, x) = choose|u: int, x: int| 0 <= u < t + 1 && #[trigger] acks_rec(r, u, x) && bears(r.at(u).fl[2][x].frames, f);
    assert(u == t) by {
        if u < t {
            assert(acks_rec(r, u, x));
        }
    }
}

/// Step `t` is no report: the invariant goes on, the frame's state the same, or Sent if the step sends it while it was owed.
#[verifier::spinoff_prover]
proof fn lemma_lone_step(r: LdRun, t: int, done: HsDone, done2: HsDone)
    requires
        ld_ok(r),
        0 <= t < r.steps.len(),
        !(r.steps[t].act is Pump),
        lone_at(r, t, done),
        r.at(t + 1).v.space_gen[2] == 0,
        if sends_done(r.steps[t].act) { done is Pending && done2 is Sent } else { done2 == done },
    ensures
        lone_at(r, t + 1, done2),
{
    let (a, act, b) = (r.at(t), r.steps[t].act, r.at(t + 1));
    let f = Claim::Is(RecFrame::HandshakeDone);
    super::ld_held::lemma_at_shape(r, t);
    super::ld_thm::lemma_at(r, t);
    reveal(lone_at);
    lemma_count_step(a, act, b);
    if acked_once(r, t + 1, f) {
        if !acked_once(r, t, f) {
            lemma_acked_step_one(r, t, f);
            let (i, j) = (act->Acked_i, act->Acked_j);
            let x = choose|x: int| i <= x < j && bears(#[trigger] a.fl[2][x].frames, f);
            let y = a.fl[2].subrange(i, j);
            assert(acked_step(a, b, act->Acked_k, act->Acked_lo, act->Acked_hi, i, j));
            assert(y[x - i] == a.fl[2][x]);
            lemma_done_in_has(y, x - i);
        } else if ack_waits(a.v) {
            lemma_ack_waits_counted(a.v);
        }
    }
}

/// Along a stretch that reports nothing and sends it in no step.
pub proof fn lemma_lone_on(r: LdRun, i: int, m: int, done: HsDone)
    requires
        ld_ok(r),
        0 <= i <= m <= r.steps.len(),
        forall|t: int| i <= t < m ==> !((#[trigger] r.steps[t]).act is Pump) && !sends_done(r.steps[t].act),
        r.at(m).v.space_gen[2] == 0 ==> lone_at(r, i, done),
        r.at(m).v.space_gen[2] == 0,
    ensures
        lone_at(r, m, done),
    decreases m - i,
{
    if i < m {
        super::ld_held::lemma_gen_back(r, m - 1, m);
        lemma_lone_on(r, i, m - 1, done);
        lemma_lone_step(r, m - 1, done, done);
    }
}

/// ... and one that sends it at step `t0`.
pub proof fn lemma_lone_sent(r: LdRun, i: int, t0: int, m: int)
    requires
        ld_ok(r),
        0 <= i <= t0 < m <= r.steps.len(),
        forall|t: int| i <= t < m ==> !((#[trigger] r.steps[t]).act is Pump),
        forall|t: int| i <= t < m && t != t0 ==> !sends_done((#[trigger] r.steps[t]).act),
        sends_done(r.steps[t0].act),
        lone_at(r, i, HsDone::Pending),
        r.at(m).v.space_gen[2] == 0,
    ensures
        lone_at(r, m, HsDone::Sent),
{
    super::ld_held::lemma_gen_back(r, t0 + 1, m);
    super::ld_held::lemma_gen_back(r, t0, m);
    lemma_lone_on(r, i, t0, HsDone::Pending);
    lemma_lone_step(r, t0, HsDone::Pending, HsDone::Sent);
    lemma_lone_on(r, t0 + 1, m, HsDone::Sent);
}

/// The frame's state moves with no record: not from Sent or Acked.
pub proof fn lemma_lone_change(r: LdRun, m: int, done: HsDone, done2: HsDone)
    requires
        lone_at(r, m, done),
        done is Sent ==> done2 is Sent,
        done is Acked ==> done2 is Acked,
    ensures
        lone_at(r, m, done2),
{
    reveal(lone_at);
    let s = r.at(m);
    if s.v.space_gen[2] == 0 && ack_waits(s.v) {
        lemma_ack_waits_counted(s.v);
    }
}

/// The history went on; what was at `m` is so still.
pub proof fn lemma_lone_prefix(o: LdRun, n: LdRun, done: HsDone)
    requires
        n.grew(o),
        lone_done(o, done),
    ensures
        lone_at(n, o.steps.len() as int, done),
{
    let m = o.steps.len() as int;
    reveal(lone_at);
    super::ld_held::lemma_run_at(o, n, m);
    let f = Claim::Is(RecFrame::HandshakeDone);
    if acked_once(n, m, f) {
        reveal(acked_once);
        reveal(LdRun::grew);
        let (t, x) = choose|t: int, x: int| 0 <= t < m && #[trigger] acks_rec(n, t, x) && bears(n.at(t).fl[2][x].frames, f);
        super::ld_held::lemma_run_at(o, n, t);
        assert(n.steps.subrange(0, m)[t] == n.steps[t]);
        assert(acks_rec(o, t, x));
        assert(acked_once(o, m, f));
    }
}

/// Nothing was sent: at the start.
pub proof fn lemma_lone_start(r: LdRun, done: HsDone)
    ensures
        lone_at(r, 0, done),
{
    reveal(lone_at);
    reveal(acked_once);
    assert(r.at(0).fl[2] =~= Seq::<SpecRecord>::empty());
    assert(r.at(0).v.backlog =~= Seq::<SpecRecBatch>::empty());
}

/// A history that acknowledged nothing and holds no 1-RTT record.
proof fn lemma_lone_bare(r: LdRun, done: HsDone)
    requires
        r.now_state().fl[2].len() == 0,
        r.now_state().v.backlog.len() == 0,
        forall|t: int| 0 <= t < r.steps.len() ==> !((#[trigger] r.steps[t]).act is Acked),
    ensures
        lone_done(r, done),
{
    let m = r.steps.len() as int;
    reveal(lone_at);
    reveal(acked_once);
    assert(r.now_state().fl[2] =~= Seq::<SpecRecord>::empty());
    assert(r.now_state().v.backlog =~= Seq::<SpecRecBatch>::empty());
    if acked_once(r, m, Claim::Is(RecFrame::HandshakeDone)) {
        let (t, x) = choose|t: int, x: int| 0 <= t < m && #[trigger] acks_rec(r, t, x)
            && bears(r.at(t).fl[2][x].frames, Claim::Is(RecFrame::HandshakeDone));
        assert(r.steps[t].act is Acked);
    }
}

/// The satisfiability witnesses' histories (`ld_told::sat_run`): no 1-RTT record.
pub proof fn lemma_lone_sat(r: LdRun, done: HsDone)
    requires
        super::ld_told::sat_run(r),
    ensures
        lone_done(r, done),
{
    reveal(sat_d1);
    reveal(sat_d2);
    reveal(sat_d3);
    lemma_lone_bare(r, done);
}

// =====================================================================================================================
// A report
// =====================================================================================================================

/// The popped record leaves the count; the others stay, and what was acknowledged among them.
#[verifier::spinoff_prover]
proof fn lemma_count_pump(v: SpecRecovery, w: SpecRecovery, mad: u64, now: u64)
    requires
        rec_inv(v),
        rec_step_pump(v, w, mad, now),
        v.space_gen[2] == 0,
    ensures
        w.space_gen == v.space_gen,
        done_waiting(w.backlog) + (if pump_report(v) matches Some(p) && holds_done(p.1) && v.backlog[0].space == 2 { 1nat } else { 0nat })
            == done_waiting(v.backlog),
        ack_waits(v) && !(pump_report(v) matches Some(p) && holds_done(p.1) && !p.0) ==> ack_waits(w),
{
    if v.teardown > 0 || v.backlog.len() == 0 {
        assert(w.backlog == v.backlog);
        if ack_waits(v) {
            reveal(ack_waits);
        }
    } else {
        let b = v.backlog[0];
        assert(b.next < b.records.len());
        assert(b.gen <= v.space_gen[b.space as int]);
        let t = b.records.skip(b.next as int);
        let t2 = b.records.skip(b.next as int + 1);
        assert(t =~= seq![b.records[b.next as int]] + t2);
        lemma_done_in_add(seq![b.records[b.next as int]], t2);
        let one = seq![b.records[b.next as int]];
        assert(one.drop_last() =~= Seq::<SpecRecord>::empty());
        assert(done_in(one.drop_last()) == 0);
        assert(done_in(one) == if holds_done(b.records[b.next as int]) { 1nat } else { 0nat });
        lemma_waiting_front(v.backlog);
        if b.next + 1 >= b.records.len() {
            assert(w.backlog =~= v.backlog.skip(1));
            assert(t2 =~= Seq::<SpecRecord>::empty());
            assert(done_in(t2) == 0);
        } else {
            let b2 = SpecRecBatch { next: b.next + 1, ..b };
            assert(w.backlog =~= v.backlog.update(0, b2));
            lemma_waiting_front(w.backlog);
            assert(w.backlog.skip(1) =~= v.backlog.skip(1));
        }
        if ack_waits(v) && !(pump_report(v) matches Some(p) && holds_done(p.1) && !p.0) {
            reveal(ack_waits);
            let (i, j) = choose|i: int, j: int|
                0 <= i < v.backlog.len() && !v.backlog[i].lost && v.backlog[i].space == 2 && v.backlog[i].next <= j < v.backlog[i].records.len()
                    && holds_done(#[trigger] v.backlog[i].records[j]);
            assert(v.backlog[i].gen <= v.space_gen[2]);
            if i == 0 && j == b.next {
                // It is the popped one: the space lives, so it is reported.
                assert(b.gen == v.space_gen[2]);
            } else if b.next + 1 >= b.records.len() {
                assert(w.backlog[i - 1] == v.backlog[i]);
                assert(holds_done(w.backlog[i - 1].records[j]));
            } else {
                assert(w.backlog[i].records == v.backlog[i].records);
                assert(holds_done(w.backlog[i].records[j]));
            }
        }
    }
}

/// What a report says of a batch that is not 1-RTT's: no HANDSHAKE_DONE.
pub open spec fn reports_low(v: SpecRecovery) -> bool {
    pump_report(v) matches Some(p) ==> v.backlog[0].space == 2 || !holds_done(p.1)
}

/// A report told to the frame's state.
#[verifier::spinoff_prover]
pub proof fn lemma_lone_pump(o: LdRun, n: LdRun, act: LdAct, done: HsDone, done2: HsDone)
    requires
        ld_ok(o),
        did_one(o, n, act),
        act is Pump,
        lone_done(o, done),
        reports_low(o.now_state().v),
        done2 == (match pump_report(o.now_state().v) {
            Some(p) if holds_done(p.1) => if p.0 && !(done is Acked) { HsDone::Pending } else { HsDone::Acked },
            _ => done,
        }),
    ensures
        lone_done(n, done2),
{
    let m = o.steps.len() as int;
    let f = Claim::Is(RecFrame::HandshakeDone);
    assert(n.grew(o) && n.steps.len() == m + 1 && n.steps[m].act == act) by {
        reveal(LdRun::grew);
        assert(n.steps.subrange(0, m) =~= o.steps);
    }
    lemma_lone_prefix(o, n, done);
    super::ld_held::lemma_run_at(o, n, m);
    super::ld_thm::lemma_at(n, m);
    super::ld_held::lemma_at_shape(n, m);
    let (a, b) = (n.at(m), n.at(m + 1));
    assert(ld_step(a, act, b));
    assert(b.fl == a.fl && rec_step_pump(a.v, b.v, act->Pump_mad, act->Pump_now));
    reveal(lone_at);
    if b.v.space_gen[2] == 0 {
        assert(a.v.space_gen[2] == 0);
        lemma_count_pump(a.v, b.v, act->Pump_mad, act->Pump_now);
        if acked_once(n, m + 1, f) && !acked_once(n, m, f) {
            lemma_acked_step_one(n, m, f);
        }
        if acked_once(n, m, f) && ack_waits(a.v) {
            lemma_ack_waits_counted(a.v);
        }
    }
}

/// A report of a record that carries it is of the Sent frame.
pub proof fn lemma_report_sent(r: LdRun, done: HsDone)
    requires
        ld_ok(r),
        lone_done(r, done),
        r.now_state().v.space_gen[2] == 0,
        pump_report(r.now_state().v) matches Some(p) && holds_done(p.1),
        r.now_state().v.backlog[0].space == 2,
    ensures
        done is Sent,
{
    let v = r.now_state().v;
    super::ld_held::lemma_at_shape(r, r.steps.len() as int);
    reveal(lone_at);
    let b = v.backlog[0];
    assert(b.next < b.records.len());
    lemma_waiting_has(v.backlog, 0, b.next as int);
}

/// The invariant refuses an owed HANDSHAKE_DONE that a record carries, or that was acknowledged.
pub proof fn lemma_pending_carried_rejects(r: LdRun)
    requires
        ld_ok(r),
        r.now_state().v.space_gen[2] == 0,
        carry(r.now_state(), Claim::Is(RecFrame::HandshakeDone)) || acked_once(r, r.steps.len() as int, Claim::Is(RecFrame::HandshakeDone)),
    ensures
        !lone_done(r, HsDone::Pending),
{
    if lone_done(r, HsDone::Pending) {
        lemma_pending_bare(r, HsDone::Pending);
    }
}

/// An owed HANDSHAKE_DONE: no record carries it and none was acknowledged.
pub proof fn lemma_pending_bare(r: LdRun, done: HsDone)
    requires
        ld_ok(r),
        lone_done(r, done),
        done is Pending,
        r.now_state().v.space_gen[2] == 0,
    ensures
        !carry(r.now_state(), Claim::Is(RecFrame::HandshakeDone)),
        !acked_once(r, r.steps.len() as int, Claim::Is(RecFrame::HandshakeDone)),
{
    let (s, f) = (r.now_state(), Claim::Is(RecFrame::HandshakeDone));
    super::ld_held::lemma_at_shape(r, r.steps.len() as int);
    reveal(lone_at);
    if ack_waits(s.v) {
        lemma_ack_waits_counted(s.v);
    }
    if carry(s, f) {
        if aloft(s, f) {
            reveal(aloft);
            let x = choose|x: int| 0 <= x < s.fl[2].len() && bears((#[trigger] s.fl[2][x]).frames, f);
            lemma_done_in_has(s.fl[2], x);
        } else {
            reveal(waits);
            let (i, j) = choose|i: int, j: int|
                0 <= i < s.v.backlog.len() && s.v.backlog[i].space == 2 && s.v.backlog[i].next <= j < s.v.backlog[i].records.len()
                    && bears((#[trigger] s.v.backlog[i].records[j]).frames, f);
            lemma_waiting_has(s.v.backlog, i, j);
        }
    }
}

} // verus!
