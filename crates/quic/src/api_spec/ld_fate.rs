//! What one step of loss recovery (`ld_run`) does to the packets' fates: which leave the packets in flight, which join and leave the
//! detected ones that the congestion controller has yet to take, and that no packet is sent under a number already spent. The
//! layers above read a connection's history through these facts (the shell's `woven`, `judged`), not through `ld_step`.
use super::ld_fold::{detects, fates, lemma_pump_queue, lemma_queue_kept, lemma_queue_step, lemma_waiting_front, lemma_waiting_in, takes, waiting, Fate};
use super::ld_run::*;
use super::ld_thm::*;
use crate::api::recovery::*;
use crate::api_spec::conn_api::{SpecRecBatch, SpecRecord, SpecRecovery};
use crate::payload::PacketKind;
use vstd::prelude::*;

verus! {

/// The keys of the space of the detected packet `f` are not discarded since (RFC 9002 §6.4).
pub open spec fn live(v: SpecRecovery, f: Fate) -> bool {
    f.gen == v.space_gen[f.space as int]
}

/// Packet `pn` is in `s`.
pub open spec fn holds(s: Seq<SpecRecord>, pn: u64) -> bool {
    exists|y: int| 0 <= y < s.len() && (#[trigger] s[y]).pn == pn
}

/// Step `act` from `a` to `b` detects packets in flight, each once, and leaves none of them in flight.
pub open spec fn detects_flying(a: LdState, act: LdAct, b: LdState) -> bool {
    let d = detects(a, act);
    &&& forall|m: int| 0 <= m < d.len() ==> (#[trigger] d[m]).space < 3 && live(a.v, d[m]) && holds(a.fl[d[m].space as int], d[m].r.pn)
        && !holds(b.fl[d[m].space as int], d[m].r.pn)
    &&& forall|m: int, n: int| 0 <= m < n < d.len() ==> (#[trigger] d[m]).space == (#[trigger] d[n]).space && d[m].r.pn != d[n].r.pn
}

/// What waits for the controller after a step of space `f.space` waits under live keys only if it did before.
pub open spec fn live_kept(a: LdState, b: LdState) -> bool {
    forall|n: int| #![trigger waiting(b.v.backlog)[n]]
        0 <= n < waiting(b.v.backlog).len() ==> waiting(b.v.backlog)[n].space < 3 && (live(b.v, waiting(b.v.backlog)[n]) ==> live(
            a.v,
            waiting(b.v.backlog)[n],
        ))
}

/// Step `i` of `r`, by the packets' fates.
#[verifier::spinoff_prover]
pub proof fn lemma_fate_step(r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
    ensures
        waiting(r.at(i).v.backlog) + detects(r.at(i), r.steps[i].act) == takes(r.at(i), r.steps[i].act) + waiting(r.at(i + 1).v.backlog),
        detects_flying(r.at(i), r.steps[i].act, r.at(i + 1)),
        live_kept(r.at(i), r.at(i + 1)),
{
    let (a, act, b) = (r.at(i), r.steps[i].act, r.at(i + 1));
    lemma_at(r, i);
    lemma_fit(r, i);
    lemma_queue_step(a, act, b);
    lemma_detects(r, i);
    lemma_live_kept(a, act, b);
}

/// The recovery's invariant holds all the way.
pub proof fn lemma_fit(r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
    ensures
        rec_inv(r.at(i).v),
        rec_inv(r.at(i + 1).v),
{
    reveal(ld_ok);
    reveal(ld_fit);
    lemma_ld_init_fit(r.first);
    assert(r.steps[i] == r.steps[i]);
    if i > 0 {
        assert(ld_fit(r.steps[i - 1].to));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_live_kept(a: LdState, act: LdAct, b: LdState)
    requires
        ld_step(a, act, b),
        rec_inv(a.v),
        rec_inv(b.v),
        waiting(a.v.backlog) + detects(a, act) == takes(a, act) + waiting(b.v.backlog),
    ensures
        live_kept(a, b),
{
    let w = waiting(b.v.backlog);
    assert forall|n: int| 0 <= n < w.len() implies (#[trigger] w[n]).space < 3 && (live(b.v, w[n]) ==> live(a.v, w[n])) by {
        lemma_waiting_in(b.v.backlog, n);
        let i = choose|i: int| 0 <= i < b.v.backlog.len() && (#[trigger] b.v.backlog[i]).lost == w[n].lost && b.v.backlog[i].space == w[n].space
            && b.v.backlog[i].gen == w[n].gen;
        lemma_gens(a, act, b, i);
    }
}

/// The queue's front after a step. Only the front batch has packets taken: one more by a pump step, and none of a batch that steps up to the
/// front; a batch of the space's present generation was of it before. The oldest waiting packet is the front batch's next.
#[verifier::spinoff_prover]
pub proof fn lemma_queue_front(a: LdState, act: LdAct, b: LdState)
    requires
        ld_step(a, act, b),
        rec_inv(a.v),
        rec_inv(b.v),
        forall|m: int| 0 < m < a.v.backlog.len() ==> (#[trigger] a.v.backlog[m]).next == 0,
    ensures
        forall|m: int| 0 < m < b.v.backlog.len() ==> (#[trigger] b.v.backlog[m]).next == 0,
        a.v.backlog.len() > 0 ==> a.v.backlog[0].next < a.v.backlog[0].records.len() && waiting(a.v.backlog)[0] == (Fate {
            lost: a.v.backlog[0].lost,
            space: a.v.backlog[0].space,
            gen: a.v.backlog[0].gen,
            r: a.v.backlog[0].records[a.v.backlog[0].next as int],
        }),
        b.v.backlog.len() > 0 && b.v.backlog[0].next > 0 && b.v.backlog[0].gen == b.v.space_gen[b.v.backlog[0].space as int] ==> {
            &&& a.v.backlog.len() > 0
            &&& a.v.backlog[0].gen == a.v.space_gen[a.v.backlog[0].space as int]
            &&& b.v.backlog[0] == a.v.backlog[0] || (act is Pump && a.v.teardown == 0 && b.v.backlog[0] == (SpecRecBatch {
                next: a.v.backlog[0].next + 1,
                ..a.v.backlog[0]
            }))
        },
{
    let (p, q) = (a.v.backlog, b.v.backlog);
    if p.len() > 0 {
        assert(p[0].next < p[0].records.len()) by {
            reveal(rec_inv);
        }
        lemma_waiting_front(p);
    }
    if q.len() > 0 {
        lemma_gens(a, act, b, 0);
    }
    if act is Pump {
        match act {
            LdAct::Pump { mad, now, .. } => {
                lemma_pump_queue(a.v, b.v, mad, now);
            },
            _ => {},
        }
    } else if act is Acked || act is Lost || act is Evicted {
    } else {
        lemma_queue_kept(a, act, b);
    }
}

/// A batch of `b`'s backlog is of `a`'s generation if it is of `b`'s: a space's keys are discarded once.
proof fn lemma_gens(a: LdState, act: LdAct, b: LdState, i: int)
    requires
        ld_step(a, act, b),
        rec_inv(a.v),
        rec_inv(b.v),
        0 <= i < b.v.backlog.len(),
    ensures
        b.v.backlog[i].space < 3,
        b.v.backlog[i].gen == b.v.space_gen[b.v.backlog[i].space as int] ==> b.v.backlog[i].gen == a.v.space_gen[b.v.backlog[i].space as int],
{
    assert(b.v.backlog[i].space < 3);
    if act is Discard {
        assert(b.v.backlog == a.v.backlog);
        assert(a.v.backlog[i].gen <= a.v.space_gen[a.v.backlog[i].space as int]);
    } else {
        lemma_gen_same(a, act, b);
    }
}

proof fn lemma_gen_same(a: LdState, act: LdAct, b: LdState)
    requires
        ld_step(a, act, b),
        !(act is Discard),
    ensures
        b.v.space_gen == a.v.space_gen,
{
}

/// The space of the packets in flight that `act` detects, and which of them it does: `x` to `y`.
pub open spec fn picks(act: LdAct) -> Option<(PacketKind, int, int)> {
    match act {
        LdAct::Acked { k, i, j, .. } => Some((k, i, j)),
        LdAct::Lost { k, n, .. } => Some((k, 0, n)),
        LdAct::Evicted { k } => Some((k, 0, 1)),
        _ => None,
    }
}

#[verifier::spinoff_prover]
proof fn lemma_picks_lost(a: LdState, act: LdAct, b: LdState)
    requires
        ld_step(a, act, b),
        shaped(a),
        act is Lost,
    ensures
        match picks(act) {
            Some((k, x, y)) => cut(a.fl[sp(k)], b.fl[sp(k)], x, y) && exists|lost: bool| detects(a, act) == #[trigger] fates(
                lost,
                sp(k) as nat,
                a.v.space_gen[sp(k)],
                a.fl[sp(k)].subrange(x, y),
            ),
            None => detects(a, act).len() == 0,
        },
{
    let (k, n) = (act->Lost_k, act->Lost_n);
    assert(a.fl[sp(k)].subrange(0, n) =~= a.fl[sp(k)].take(n));
    assert(detects(a, act) == fates(true, sp(k) as nat, a.v.space_gen[sp(k)], a.fl[sp(k)].subrange(0, n)));
}

#[verifier::spinoff_prover]
proof fn lemma_picks_evicted(a: LdState, act: LdAct, b: LdState)
    requires
        ld_step(a, act, b),
        shaped(a),
        act is Evicted,
    ensures
        match picks(act) {
            Some((k, x, y)) => cut(a.fl[sp(k)], b.fl[sp(k)], x, y) && exists|lost: bool| detects(a, act) == #[trigger] fates(
                lost,
                sp(k) as nat,
                a.v.space_gen[sp(k)],
                a.fl[sp(k)].subrange(x, y),
            ),
            None => detects(a, act).len() == 0,
        },
{
    let k = act->Evicted_k;
    assert(a.fl[sp(k)].subrange(0, 1) =~= a.fl[sp(k)].take(1));
    assert(detects(a, act) == fates(true, sp(k) as nat, a.v.space_gen[sp(k)], a.fl[sp(k)].subrange(0, 1)));
}

#[verifier::spinoff_prover]
proof fn lemma_picks_acked(a: LdState, act: LdAct, b: LdState)
    requires
        ld_step(a, act, b),
        shaped(a),
        act is Acked,
    ensures
        match picks(act) {
            Some((k, x, y)) => cut(a.fl[sp(k)], b.fl[sp(k)], x, y) && exists|lost: bool| detects(a, act) == #[trigger] fates(
                lost,
                sp(k) as nat,
                a.v.space_gen[sp(k)],
                a.fl[sp(k)].subrange(x, y),
            ),
            None => detects(a, act).len() == 0,
        },
{
    let (k, i, j) = (act->Acked_k, act->Acked_i, act->Acked_j);
    assert(detects(a, act) == fates(false, sp(k) as nat, a.v.space_gen[sp(k)], a.fl[sp(k)].subrange(i, j)));
}

pub proof fn lemma_picks(a: LdState, act: LdAct, b: LdState)
    requires
        ld_step(a, act, b),
        shaped(a),
    ensures
        match picks(act) {
            Some((k, x, y)) => cut(a.fl[sp(k)], b.fl[sp(k)], x, y) && exists|lost: bool| detects(a, act) == #[trigger] fates(
                lost,
                sp(k) as nat,
                a.v.space_gen[sp(k)],
                a.fl[sp(k)].subrange(x, y),
            ),
            None => detects(a, act).len() == 0,
        },
{
    hide(ld_step);
    match act {
        LdAct::Lost { .. } => lemma_picks_lost(a, act, b),
        LdAct::Evicted { .. } => lemma_picks_evicted(a, act, b),
        LdAct::Acked { .. } => lemma_picks_acked(a, act, b),
        _ => {},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_detects(r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
    ensures
        detects_flying(r.at(i), r.steps[i].act, r.at(i + 1)),
{
    hide(ld_step);
    let (a, act, b) = (r.at(i), r.steps[i].act, r.at(i + 1));
    lemma_at(r, i);
    lemma_shaped(r, i);
    lemma_picks(a, act, b);
    if let Some((k, x, y)) = picks(act) {
        lemma_flight(r, i, k);
        let (s, t, g) = (a.fl[sp(k)], b.fl[sp(k)], a.v.space_gen[sp(k)]);
        lemma_cut(s, t, x, y);
        let lost = choose|lost: bool| detects(a, act) == #[trigger] fates(lost, sp(k) as nat, g, s.subrange(x, y));
        lemma_fates_flying(a, act, b, lost, k, x, y);
    }
}

proof fn lemma_fates_flying(a: LdState, act: LdAct, b: LdState, lost: bool, k: PacketKind, x: int, y: int)
    requires
        detects(a, act) == fates(lost, sp(k) as nat, a.v.space_gen[sp(k)], a.fl[sp(k)].subrange(x, y)),
        0 <= x <= y <= a.fl[sp(k)].len(),
        in_order(a.fl[sp(k)]),
        forall|z: int| x <= z < y ==> !holds(b.fl[sp(k)], (#[trigger] a.fl[sp(k)][z]).pn),
    ensures
        detects_flying(a, act, b),
{
    hide(detects);
    let (d, s) = (detects(a, act), a.fl[sp(k)]);
    assert forall|m: int| 0 <= m < d.len() implies (#[trigger] d[m]).space < 3 && live(a.v, d[m]) && holds(a.fl[d[m].space as int], d[m].r.pn)
        && !holds(b.fl[d[m].space as int], d[m].r.pn) by {
        assert(d[m].r == s[x + m]);
    }
    assert forall|m: int, n: int| 0 <= m < n < d.len() implies (#[trigger] d[m]).space == (#[trigger] d[n]).space && d[m].r.pn != d[n].r.pn by {
        assert(d[m].r == s[x + m] && d[n].r == s[x + n]);
    }
}

/// `t` is `s` without its packets `x` to `y`.
pub open spec fn cut(s: Seq<SpecRecord>, t: Seq<SpecRecord>, x: int, y: int) -> bool {
    &&& 0 <= x <= y <= s.len()
    &&& t.len() == s.len() - (y - x)
    &&& forall|z: int| 0 <= z < t.len() ==> (#[trigger] t[z]).pn == s[if z < x { z } else { z - x + y }].pn
}

proof fn lemma_cut(s: Seq<SpecRecord>, t: Seq<SpecRecord>, x: int, y: int)
    requires
        in_order(s),
        cut(s, t, x, y),
    ensures
        forall|z: int| x <= z < y ==> !holds(t, (#[trigger] s[z]).pn),
{
    assert forall|z: int| x <= z < y implies !holds(t, (#[trigger] s[z]).pn) by {
        if holds(t, s[z].pn) {
            let w = choose|w: int| 0 <= w < t.len() && (#[trigger] t[w]).pn == s[z].pn;
            let v = if w < x { w } else { w - x + y };
            assert(s[v].pn == s[z].pn);
        }
    }
}

/// What is in flight in space `k` after step `i` was before it, or left in it under a number that was not spent.
#[verifier::spinoff_prover]
pub proof fn lemma_flight_step(r: LdRun, i: int, k: PacketKind, pn: u64)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        holds(r.at(i + 1).fl[sp(k)], pn),
    ensures
        holds(r.at(i).fl[sp(k)], pn) || !spent(r, i, k, pn),
{
    lemma_at(r, i);
    lemma_shaped(r, i);
    let (s, t) = (r.at(i).fl[sp(k)], r.at(i + 1).fl[sp(k)]);
    let z = choose|z: int| 0 <= z < t.len() && (#[trigger] t[z]).pn == pn;
    match r.steps[i].act {
        LdAct::Sent { k: k2, r: p, .. } if sp(k2) == sp(k) => {
            if z < s.len() {
                assert(s[z].pn == pn);
            } else {
                assert(k2 == k);
                assert(sent_at(r, i, k, p));
                lemma_sent_spent(r, i, k, p);
            }
        },
        LdAct::Acked { k: k2, i: x, j: y, .. } if sp(k2) == sp(k) => {
            assert(s[if z < x { z } else { z - x + y }].pn == pn);
        },
        LdAct::Lost { k: k2, n, .. } if sp(k2) == sp(k) => {
            assert(s[z + n].pn == pn);
        },
        LdAct::Evicted { k: k2 } if sp(k2) == sp(k) => {
            assert(s[z + 1].pn == pn);
        },
        _ => {
            lemma_other_space(r.at(i), r.steps[i].act, r.at(i + 1), k);
            assert(s[z].pn == pn);
        },
    }
}

proof fn lemma_other_space(a: LdState, act: LdAct, b: LdState, k: PacketKind)
    requires
        ld_step(a, act, b),
        shaped(a),
        !(act matches LdAct::Sent { k: k2, .. } && sp(k2) == sp(k)),
        !(act matches LdAct::Acked { k: k2, .. } && sp(k2) == sp(k)),
        !(act matches LdAct::Lost { k: k2, .. } && sp(k2) == sp(k)),
        !(act matches LdAct::Evicted { k: k2 } && sp(k2) == sp(k)),
        b.fl[sp(k)].len() > 0,
    ensures
        b.fl[sp(k)] == a.fl[sp(k)],
{
}

/// Packet `pn` of `k` was sent in flight in the first `i` steps.
pub open spec fn sent_in(r: LdRun, i: int, k: PacketKind, pn: u64) -> bool {
    exists|x: int| 0 <= x < sents(r.steps.take(i)).len() && (#[trigger] sents(r.steps.take(i))[x]).0 == k && sents(r.steps.take(i))[x].1.pn == pn
}

/// What was sent and is not in flight after step `i`, its keys still there, was not before it either, or the step detected it.
#[verifier::spinoff_prover]
pub proof fn lemma_left_step(r: LdRun, i: int, k: PacketKind, pn: u64)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        sent_in(r, i + 1, k, pn),
        r.at(i + 1).v.space_gen[sp(k)] == 0,
        !holds(r.at(i + 1).fl[sp(k)], pn),
    ensures
        r.at(i).v.space_gen[sp(k)] == 0,
        sent_in(r, i, k, pn),
        !holds(r.at(i).fl[sp(k)], pn) || exists|m: int| 0 <= m < detects(r.at(i), r.steps[i].act).len() && (#[trigger] detects(r.at(i), r.steps[i].act)[m]).space
            == sp(k) && detects(r.at(i), r.steps[i].act)[m].r.pn == pn,
{
    lemma_at(r, i);
    lemma_shaped(r, i);
    lemma_fit(r, i);
    lemma_sents_take(r.steps, i);
    let (a, act, b) = (r.at(i), r.steps[i].act, r.at(i + 1));
    let (s, t) = (a.fl[sp(k)], b.fl[sp(k)]);
    lemma_live_back(a, act, b, k);
    assert(sent_in(r, i, k, pn)) by {
        let (xs, ys) = (sents(r.steps.take(i)), sents(r.steps.take(i + 1)));
        let x = choose|x: int| 0 <= x < ys.len() && (#[trigger] ys[x]).0 == k && ys[x].1.pn == pn;
        if x < xs.len() {
            assert(xs[x] == ys[x]);
        } else {
            assert(ys[x] == act_sent(act)[x - xs.len()]);
            assert(t[t.len() - 1].pn == pn);
        }
    }
    if holds(s, pn) {
        let z = choose|z: int| 0 <= z < s.len() && (#[trigger] s[z]).pn == pn;
        lemma_left_cut(a, act, b, k, z);
    }
}

pub proof fn lemma_live_back(a: LdState, act: LdAct, b: LdState, k: PacketKind)
    requires
        ld_step(a, act, b),
        rec_inv(a.v),
        b.v.space_gen[sp(k)] == 0,
    ensures
        a.v.space_gen[sp(k)] == 0,
        !(act matches LdAct::Discard { k: k2 } && sp(k2) == sp(k)),
{
}

/// The packet `z` in flight stays, or the step detects it.
#[verifier::spinoff_prover]
proof fn lemma_left_cut(a: LdState, act: LdAct, b: LdState, k: PacketKind, z: int)
    requires
        ld_step(a, act, b),
        shaped(a),
        rec_inv(a.v),
        b.v.space_gen[sp(k)] == 0,
        0 <= z < a.fl[sp(k)].len(),
        !holds(b.fl[sp(k)], a.fl[sp(k)][z].pn),
    ensures
        exists|m: int| 0 <= m < detects(a, act).len() && (#[trigger] detects(a, act)[m]).space == sp(k) && detects(a, act)[m].r.pn == a.fl[sp(k)][z].pn,
{
    lemma_live_back(a, act, b, k);
    let (s, t) = (a.fl[sp(k)], b.fl[sp(k)]);
    lemma_picks(a, act, b);
    if let Some((k2, x, y)) = picks(act) {
        if sp(k2) == sp(k) {
            if z < x {
                assert(t[z].pn == s[z].pn);
            } else if z >= y {
                assert(t[z - (y - x)].pn == s[z].pn);
            } else {
                let lost = choose|lost: bool| detects(a, act) == #[trigger] fates(lost, sp(k2) as nat, a.v.space_gen[sp(k2)], s.subrange(x, y));
                assert(detects(a, act)[z - x].r == s[z]);
            }
        } else {
            assert(t[z].pn == s[z].pn);
        }
    } else {
        assert(t[z].pn == s[z].pn);
    }
}

/// The steps sent `x`th the packet that is in flight at step `m`.
#[verifier::spinoff_prover]
pub proof fn lemma_flying_sent(r: LdRun, m: int, k: PacketKind, pn: u64) -> (x: int)
    requires
        ld_ok(r),
        0 <= m <= r.steps.len(),
        holds(r.at(m).fl[sp(k)], pn),
    ensures
        0 <= x < sents(r.steps.take(m)).len(),
        x < sents(r.steps).len(),
        sents(r.steps)[x].0 == k,
        sents(r.steps)[x].1.pn == pn,
        sents(r.steps)[x].1.ack_eliciting,
        forall|z: int| 0 <= z < r.at(m).fl[sp(k)].len() && (#[trigger] r.at(m).fl[sp(k)][z]).pn == pn ==> same_packet(sents(r.steps)[x].1, r.at(m).fl[sp(k)][z]),
{
    lemma_flight(r, m, k);
    let s = r.at(m).fl[sp(k)];
    let z = choose|z: int| 0 <= z < s.len() && (#[trigger] s[z]).pn == pn;
    let (j, q) = choose|j: int, q: SpecRecord| 0 <= j < m && #[trigger] sent_at(r, j, k, q) && same_packet(q, s[z]);
    assert(q.pn == after_acked(q).pn && s[z].pn == after_acked(s[z]).pn);
    let n = r.steps.len() as int;
    let x = sents(r.steps.take(j)).len() as int;
    lemma_sents_take(r.steps, j);
    lemma_sents_grow(r.steps, j + 1, m);
    lemma_sents_grow(r.steps, j + 1, n);
    assert(r.steps.take(n) =~= r.steps);
    assert(sents(r.steps.take(j + 1))[x] == (k, q));
    lemma_at(r, j);
    assert(sents(r.steps).take(x + 1)[x] == sents(r.steps)[x]);
    x
}

pub proof fn lemma_sents_take(s: Seq<LdStep>, j: int)
    requires
        0 <= j < s.len(),
    ensures
        sents(s.take(j + 1)) == sents(s.take(j)) + act_sent(s[j].act),
{
    reveal_with_fuel(sents, 2);
    assert(s.take(j + 1).drop_last() =~= s.take(j));
    assert(s.take(j + 1).last() == s[j]);
}

/// What was sent stays the beginning of what is.
pub proof fn lemma_sents_grow(s: Seq<LdStep>, i: int, j: int)
    requires
        0 <= i <= j <= s.len(),
    ensures
        sents(s.take(i)).len() <= sents(s.take(j)).len(),
        sents(s.take(j)).take(sents(s.take(i)).len() as int) == sents(s.take(i)),
    decreases j - i,
{
    let n = sents(s.take(i)).len() as int;
    if i == j {
        assert(sents(s.take(i)).take(n) =~= sents(s.take(i)));
    } else {
        lemma_sents_grow(s, i, j - 1);
        lemma_sents_take(s, j - 1);
        assert(sents(s.take(j)).take(n) =~= sents(s.take(j - 1)).take(n));
    }
}

} // verus!
