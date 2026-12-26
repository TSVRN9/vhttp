//! What the steps of loss recovery leave of its one RTT estimator, of the largest packet numbers acknowledged, of the clock and of the
//! spaces (RFC 9002 §5, A.1): the facts that `shell::home` needs to follow a life's acts with a connection's history.
use super::ld_frames::*;
use super::ld_heard::*;
use super::ld_named::{acks, lemma_nameds_on, nameds};
use super::ld_run::*;
use super::ld_after::*;
use crate::api::recovery::*;
use crate::api_spec::conn_api::*;
use crate::datagram::PathId;
use crate::frame::SpecFrame;
use crate::payload::PacketKind;
use vstd::prelude::*;

verus! {

/// The lost batch that step `act` finishes showed persistent congestion on slot `z` (RFC 9002 §7.6), judged in the state `v`.
pub open spec fn declares(a: LdState, act: LdAct, v: SpecRecovery, z: PathId) -> bool {
    act matches LdAct::Pump { mad, .. } && a.v.teardown == 0 && a.v.backlog.len() > 0 && {
        let b = a.v.backlog[0];
        &&& b.gen == a.v.space_gen[b.space as int] && b.lost && b.next + 1 >= b.records.len()
        &&& pc_declared(b.records, z, v.cc[z], pc_rtt(v.rtt[z], b.floor), pc_duration(v.rtt[z], mad))
    }
}

pub proof fn lemma_declared_same(recs: Seq<SpecRecord>, q: PathId, c: SpecPathCc, d: SpecPathCc, r: SpecPathRtt, s: SpecPathRtt, dur: u64)
    requires
        c.epoch == d.epoch,
        r.first_sample_time == s.first_sample_time,
    ensures
        pc_declared(recs, q, c, r, dur) == pc_declared(recs, q, d, s, dur),
{
    assert forall|i: int| pc_eligible(#[trigger] recs[i], q, c, r) == pc_eligible(recs[i], q, d, s) by {}
}

/// The round trip after a step that takes no sample and starts no estimator: the same, but that persistent congestion puts the least one
/// to the latest.
#[verifier::spinoff_prover]
pub proof fn lemma_rtt_step(a: LdState, act: LdAct, b: LdState, z: PathId)
    requires
        ld_step(a, act, b),
        rec_inv(a.v),
        a.v.cc.dom() == set![z],
        a.v.space_gen.len() == 3,
        !(act is Sample) && !(act is Reset) && !(act is Path),
    ensures
        b.v.rtt[z] == if declares(a, act, b.v, z) {
            SpecPathRtt { min: a.v.rtt[z].latest, ..a.v.rtt[z] }
        } else {
            a.v.rtt[z]
        },
{
    assert(a.v.cc.contains_key(z) && a.v.rtt.contains_key(z)) by {
        assert(a.v.cc.dom().contains(z));
        assert(a.v.rtt.dom().contains(z));
    }
    if let LdAct::Pump { mad, now } = act {
        lemma_rtt_pump(a, mad, now, b, z);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_rtt_pump(a: LdState, mad: u64, now: u64, b: LdState, z: PathId)
    requires
        rec_step_pump(a.v, b.v, mad, now),
        rec_inv(a.v),
        a.v.cc.dom() == set![z],
        a.v.cc.contains_key(z) && a.v.rtt.contains_key(z),
    ensures
        b.v.rtt[z] == if declares(a, LdAct::Pump { mad, now }, b.v, z) {
            SpecPathRtt { min: a.v.rtt[z].latest, ..a.v.rtt[z] }
        } else {
            a.v.rtt[z]
        },
{
    let v = a.v;
    if v.teardown == 0 && v.backlog.len() > 0 {
        let x = v.backlog[0];
        let r = x.records[x.next as int];
        assert(v.cc.contains_key(r.path));
        assert(v.cc.dom().contains(r.path));
        if x.gen == v.space_gen[x.space as int] && x.next + 1 >= x.records.len() && x.lost {
            let done = SpecRecovery { backlog: v.backlog.skip(1), ..pump_account(v, x, r, now) };
            assert(b.v == pc_apply(done, x.records, x.floor, mad));
            assert(done.cc.contains_key(z) && done.rtt == v.rtt);
            lemma_declared_same(x.records, z, done.cc[z], b.v.cc[z], pc_rtt(done.rtt[z], x.floor), pc_rtt(b.v.rtt[z], x.floor), pc_duration(done.rtt[z], mad));
            assert(pc_duration(done.rtt[z], mad) == pc_duration(b.v.rtt[z], mad));
        }
    }
}

/// Slot `z`'s estimate, but for the least and the latest round trip: what a probe timeout is made of (RFC 9002 §6.2.1).
pub open spec fn rtt_like(v: SpecRecovery, w: SpecRecovery, z: PathId) -> bool {
    &&& w.cc.contains_key(z) && w.rtt.contains_key(z)
    &&& w.rtt[z].smoothed == v.rtt[z].smoothed && w.rtt[z].var == v.rtt[z].var
}

/// A step that takes no sample and starts no estimator, whatever other slots there are.
#[verifier::spinoff_prover]
pub proof fn lemma_rtt_like_step(a: LdState, act: LdAct, b: LdState, z: PathId)
    requires
        ld_step(a, act, b),
        rec_inv(a.v),
        a.v.cc.contains_key(z) && a.v.rtt.contains_key(z),
        !(act is Sample) && !(act is Reset),
    ensures
        rtt_like(a.v, b.v, z),
{
}

/// The steps `i` to `j` of `r`.
pub proof fn lemma_rtt_like(r: LdRun, i: int, j: int, z: PathId)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        r.at(i).v.cc.contains_key(z) && r.at(i).v.rtt.contains_key(z),
        forall|v: int| i <= v < j ==> !((#[trigger] r.steps[v]).act is Sample) && !(r.steps[v].act is Reset),
    ensures
        rtt_like(r.at(i).v, r.at(j).v, z),
    decreases j - i,
{
    if i < j {
        lemma_rtt_like(r, i, j - 1, z);
        super::ld_thm::lemma_at(r, j - 1);
        super::ld_fate::lemma_fit(r, j - 1);
        lemma_rtt_like_step(r.at(j - 1), r.steps[j - 1].act, r.at(j), z);
    }
}

/// Only a packet sent moves the clock, only an ACK frame's first step the largest acknowledged, and a space given up stays so.
pub proof fn lemma_rest_step(r: LdRun, i: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
    ensures
        !(r.steps[i].act is Sent) ==> r.at(i + 1).clock == r.at(i).clock,
        !(r.steps[i].act matches LdAct::Named { k: k2, .. } && k2 == k) ==> r.at(i + 1).la[sp(k)] == r.at(i).la[sp(k)],
        r.at(i + 1).v.space_gen[sp(k)] == 0 ==> r.at(i).v.space_gen[sp(k)] == 0,
{
    super::ld_thm::lemma_at(r, i);
    super::ld_fate::lemma_fit(r, i);
    lemma_three(r, i);
    if r.at(i + 1).v.space_gen[sp(k)] == 0 {
        super::ld_fate::lemma_live_back(r.at(i), r.steps[i].act, r.at(i + 1), k);
    }
}

/// ... over the steps `i` to `j`.
pub proof fn lemma_rest_range(r: LdRun, i: int, j: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
    ensures
        (forall|x: int| i <= x < j ==> !((#[trigger] r.steps[x]).act is Sent)) ==> r.at(j).clock == r.at(i).clock,
        (forall|x: int| i <= x < j ==> !((#[trigger] r.steps[x]).act matches LdAct::Named { k: k2, .. } && k2 == k)) ==> r.at(j).la[sp(k)] == r.at(i).la[sp(k)],
        r.at(j).v.space_gen[sp(k)] == 0 ==> r.at(i).v.space_gen[sp(k)] == 0,
    decreases j - i,
{
    if i < j {
        lemma_rest_range(r, i, j - 1, k);
        lemma_rest_step(r, j - 1, k);
    }
}

pub open spec fn ackless(xs: Seq<(PacketKind, SpecFrame)>) -> bool {
    forall|i: int| 0 <= i < xs.len() ==> !((#[trigger] xs[i]).1 is Ack)
}

proof fn lemma_split_last(xs: Seq<(PacketKind, SpecFrame)>)
    requires
        xs.len() > 0,
    ensures
        super::ld_path::no_answer(xs) ==> super::ld_path::no_answer(xs.drop_last()) && !(xs.last().1 is PathResponse),
        ackless(xs) ==> ackless(xs.drop_last()) && !(xs.last().1 is Ack),
{
    assert forall|i: int| 0 <= i < xs.len() - 1 implies #[trigger] xs.drop_last()[i] == xs[i] by {}
    assert(xs.last() == xs[xs.len() - 1]);
}

/// Frames none of which is an ACK or a PATH_RESPONSE decide no step.
pub proof fn lemma_ackless(o: LdRun, n: LdRun, xs: Seq<(PacketKind, SpecFrame)>, now: u64, tp: AckTp)
    requires
        ld_frames(o, n, xs, now, tp),
        super::ld_path::no_answer(xs),
        ackless(xs),
    ensures
        ld_idle(o, n),
    decreases xs.len(),
{
    reveal_with_fuel(ld_frames, 1);
    if xs.len() > 0 {
        let (a, b) = choose|a: LdRun, b: LdRun| ld_frames(o, a, xs.drop_last(), now, tp) && #[trigger] ld_frame(a, b, xs.last(), now, tp) && ld_idle(b, n);
        lemma_split_last(xs);
        lemma_ackless(o, a, xs.drop_last(), now, tp);
        lemma_idle_cat(o, a, n);
    }
}

/// The steps of a packet's frames: `Named` ones are of its space, and that is not given up if there was one.
#[verifier::spinoff_prover]
pub proof fn lemma_frames_of(o: LdRun, n: LdRun, k: PacketKind, xs: Seq<(PacketKind, SpecFrame)>, now: u64, tp: AckTp)
    requires
        ld_frames(o, n, xs, now, tp),
        ld_ok(n),
        super::ld_path::no_answer(xs),
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]).0 == k,
    ensures
        n.grew(o),
        forall|i: int| o.steps.len() <= i < n.steps.len() ==> ((#[trigger] n.steps[i]).act matches LdAct::Named { k: k2, .. } ==> k2 == k),
        ackless(xs) || space_kept(o, k),
    decreases xs.len(),
{
    reveal_with_fuel(ld_frames, 1);
    if xs.len() == 0 {
        lemma_idle_grew(o, n);
        reveal(ld_idle);
    } else {
        let ys = xs.drop_last();
        let (a, b) = choose|a: LdRun, b: LdRun| ld_frames(o, a, ys, now, tp) && #[trigger] ld_frame(a, b, xs.last(), now, tp) && ld_idle(b, n);
        lemma_split_last(xs);
        assert forall|i: int| 0 <= i < ys.len() implies (#[trigger] ys[i]).0 == k by {
            assert(ys[i] == xs[i]);
        }
        assert(xs.last().0 == k) by {
            assert(xs[xs.len() - 1].0 == k);
        }
        lemma_frame_grew(a, b, xs.last(), now, tp);
        lemma_idle_grew(b, n);
        lemma_grew_trans(a, b, n);
        lemma_grew_refl(a);
        lemma_before(a, a, n);
        lemma_frames_of(o, a, k, ys, now, tp);
        lemma_grew_trans(o, a, n);
        lemma_steps_kept(a, b, n);
        if let SpecFrame::Ack(f) = xs.last().1 {
            super::ld_named::lemma_ack_acts(a, b, k, f, clamped(now, a.now_state().clock), tp.mad);
            lemma_grew_refl(o);
            lemma_before(o, a, n);
            lemma_steps_kept(o, a, n);
            lemma_rest_range(n, o.steps.len() as int, a.steps.len() as int, k);
            lemma_before(o, o, n);
        }
        assert forall|i: int| o.steps.len() <= i < n.steps.len() implies ((#[trigger] n.steps[i]).act matches LdAct::Named { k: k2, .. } ==> k2 == k) by {
            if i < a.steps.len() {
                assert(a.steps[i].act == n.steps[i].act);
            } else if i < b.steps.len() {
                assert(b.steps[i].act == n.steps[i].act);
            } else {
                reveal(ld_idle);
            }
        }
        if ackless(xs) {
        } else if !(xs.last().1 is Ack) {
            assert(!ackless(ys)) by {
                let i = choose|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).1 is Ack;
                assert(ys[i] == xs[i]);
            }
        }
    }
}

/// `n` has the steps of `a` and of `b`, where they are.
pub proof fn lemma_steps_kept(a: LdRun, b: LdRun, n: LdRun)
    requires
        b.grew(a),
        n.grew(b),
    ensures
        a.steps.len() <= b.steps.len() <= n.steps.len(),
        forall|i: int| 0 <= i < a.steps.len() ==> (#[trigger] a.steps[i]) == n.steps[i],
        forall|i: int| 0 <= i < b.steps.len() ==> (#[trigger] b.steps[i]) == n.steps[i],
{
    reveal(LdRun::grew);
    assert forall|i: int| 0 <= i < b.steps.len() implies (#[trigger] b.steps[i]) == n.steps[i] by {
        assert(n.steps.subrange(0, b.steps.len() as int)[i] == n.steps[i]);
    }
    assert forall|i: int| 0 <= i < a.steps.len() implies (#[trigger] a.steps[i]) == n.steps[i] by {
        assert(b.steps.subrange(0, a.steps.len() as int)[i] == b.steps[i]);
    }
}

/// The clock never goes back.
pub proof fn lemma_clock_on(r: LdRun, i: int, j: int)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
    ensures
        r.at(i).clock <= r.at(j).clock,
    decreases j - i,
{
    if i < j {
        lemma_clock_on(r, i, j - 1);
        super::ld_thm::lemma_at(r, j - 1);
        if !(r.steps[j - 1].act is Sent) {
            lemma_rest_step(r, j - 1, PacketKind::OneRtt);
        }
    }
}

/// Every packet that the steps sent is ack-eliciting.
pub proof fn lemma_sents_eliciting(r: LdRun, m: int)
    requires
        ld_ok(r),
        0 <= m <= r.steps.len(),
    ensures
        forall|x: int| 0 <= x < sents(r.steps.take(m)).len() ==> (#[trigger] sents(r.steps.take(m))[x]).1.ack_eliciting,
    decreases m,
{
    if m == 0 {
        reveal_with_fuel(sents, 1);
    } else {
        lemma_sents_eliciting(r, m - 1);
        super::ld_fate::lemma_sents_take(r.steps, m - 1);
        super::ld_thm::lemma_at(r, m - 1);
    }
}

/// The packet in flight `y` at step `m` is the `x`th sent, by then.
#[verifier::spinoff_prover]
pub proof fn lemma_aloft_sent(r: LdRun, m: int, k: PacketKind, y: int) -> (x: int)
    requires
        ld_ok(r),
        0 <= m <= r.steps.len(),
        0 <= y < r.at(m).fl[sp(k)].len(),
    ensures
        0 <= x < sents(r.steps).len(),
        ({
            let (s, f) = (sents(r.steps)[x], r.at(m).fl[sp(k)][y]);
            s.0 == k && s.1.pn == f.pn && s.1.time == f.time && s.1.path == f.path && f.time <= r.at(m).clock
        }),
{
    super::ld_thm::lemma_flight(r, m, k);
    let f = r.at(m).fl[sp(k)][y];
    assert(super::ld_thm::sent_before(r, m, k, f));
    let (j, q) = choose|j: int, q: SpecRecord| 0 <= j < m && #[trigger] super::ld_thm::sent_at(r, j, k, q) && super::ld_thm::same_packet(q, f);
    let n = r.steps.len() as int;
    let x = sents(r.steps.take(j)).len() as int;
    super::ld_fate::lemma_sents_take(r.steps, j);
    super::ld_fate::lemma_sents_grow(r.steps, j + 1, n);
    assert(r.steps.take(n) =~= r.steps);
    assert(sents(r.steps.take(j + 1))[x] == (k, q));
    super::ld_thm::lemma_at(r, j);
    lemma_clock_on(r, j + 1, m);
    assert(sents(r.steps).take(x + 1)[x] == sents(r.steps)[x]);
    assert(after_acked(q).time == after_acked(f).time);
    x
}

// =====================================================================================================================
// How many ACK frames began
// =====================================================================================================================

pub proof fn lemma_idle_count(o: LdRun, n: LdRun)
    requires
        ld_idle(o, n),
    ensures
        nameds(n.steps) == nameds(o.steps),
{
    reveal(ld_idle);
    let (i, j) = (o.steps.len() as int, n.steps.len() as int);
    assert(n.steps.take(j) =~= n.steps);
    lemma_nameds_on(n.steps, i, j);
}

/// Each ACK frame of a packet begins with one step `Named`, and nothing else does.
#[verifier::spinoff_prover]
pub proof fn lemma_frames_count(o: LdRun, n: LdRun, xs: Seq<(PacketKind, SpecFrame)>, now: u64, tp: AckTp)
    requires
        ld_frames(o, n, xs, now, tp),
        super::ld_path::no_answer(xs),
    ensures
        nameds(n.steps) == nameds(o.steps) + acks(xs).len(),
    decreases xs.len(),
{
    reveal_with_fuel(ld_frames, 1);
    if xs.len() == 0 {
        lemma_idle_count(o, n);
    } else {
        let ys = xs.drop_last();
        let (a, b) = choose|a: LdRun, b: LdRun| ld_frames(o, a, ys, now, tp) && #[trigger] ld_frame(a, b, xs.last(), now, tp) && ld_idle(b, n);
        lemma_split_last(xs);
        lemma_frames_count(o, a, ys, now, tp);
        lemma_idle_count(b, n);
        if let SpecFrame::Ack(f) = xs.last().1 {
            super::ld_named::lemma_ack_acts(a, b, xs.last().0, f, clamped(now, a.now_state().clock), tp.mad);
            lemma_frame_grew(a, b, xs.last(), now, tp);
            let (i, j) = (a.steps.len() as int, b.steps.len() as int);
            assert(b.steps.take(i) =~= a.steps) by {
                reveal(LdRun::grew);
            }
            assert(b.steps.take(j) =~= b.steps);
            assert(b.steps.take(i + 1).drop_last() =~= b.steps.take(i));
            lemma_nameds_on(b.steps, i + 1, j);
        }
    }
}

/// Before any frame no packet was numbered.
proof fn lemma_none_numbered(r: LdRun, i: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
        forall|v: int| 0 <= v < i ==> no_frames((#[trigger] r.steps[v]).act),
    ensures
        r.at(i).next[sp(k)] == 0,
    decreases i,
{
    if i > 0 {
        lemma_none_numbered(r, i - 1, k);
        super::ld_thm::lemma_at(r, i - 1);
        super::ld_fate::lemma_fit(r, i - 1);
        assert(no_frames(r.steps[i - 1].act));
    }
}

/// The first packet with frames has no ACK: it would name a packet never sent (RFC 9000 §13.1).
#[verifier::spinoff_prover]
pub proof fn lemma_first_ackless(o: LdRun, n: LdRun, xs: Seq<(PacketKind, SpecFrame)>, now: u64, tp: AckTp)
    requires
        ld_frames(o, n, xs, now, tp),
        ld_ok(n),
        super::ld_path::no_answer(xs),
        forall|v: int| 0 <= v < o.steps.len() ==> no_frames((#[trigger] o.steps[v]).act),
    ensures
        ackless(xs),
    decreases xs.len(),
{
    reveal_with_fuel(ld_frames, 1);
    if xs.len() > 0 {
        let ys = xs.drop_last();
        let (a, b) = choose|a: LdRun, b: LdRun| ld_frames(o, a, ys, now, tp) && #[trigger] ld_frame(a, b, xs.last(), now, tp) && ld_idle(b, n);
        lemma_split_last(xs);
        lemma_frame_grew(a, b, xs.last(), now, tp);
        lemma_idle_grew(b, n);
        lemma_grew_trans(a, b, n);
        lemma_grew_refl(a);
        lemma_before(a, a, n);
        lemma_before(a, b, n);
        lemma_first_ackless(o, a, ys, now, tp);
        lemma_ackless(o, a, ys, now, tp);
        if let SpecFrame::Ack(f) = xs.last().1 {
            let k = xs.last().0;
            super::ld_named::lemma_ack_acts(a, b, k, f, clamped(now, a.now_state().clock), tp.mad);
            assert forall|v: int| 0 <= v < a.steps.len() implies no_frames((#[trigger] a.steps[v]).act) by {
                reveal(ld_idle);
                if v < o.steps.len() {
                    assert(a.steps.take(o.steps.len() as int)[v] == o.steps[v]);
                }
            }
            lemma_none_numbered(a, a.steps.len() as int, k);
            super::ld_thm::lemma_at(b, a.steps.len() as int);
            lemma_before(a, a, b);
        }
        assert forall|i: int| 0 <= i < xs.len() implies !((#[trigger] xs[i]).1 is Ack) by {
            if i < ys.len() {
                assert(ys[i] == xs[i]);
            } else {
                assert(xs[i] == xs.last());
            }
        }
    }
}

} // verus!
