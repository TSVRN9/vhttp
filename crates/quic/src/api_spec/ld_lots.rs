//! Two steps that declare packets of one space lost have something between them that the packets' fates show: a packet newly acknowledged, or one
//! that the controller took (`theorem_lots`). So the packets declared lost with nothing between are of one lot (RFC 9002 §7.6.2, B.8).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::ld_anew::lemma_queue_moves;
use super::ld_fate::*;
use super::ld_fence::*;
use super::ld_floor::*;
use super::ld_fold::takes;
use super::ld_gone::given_up;
use super::ld_late::*;
use super::ld_path::{homed, lemma_homed, unreset};
use super::ld_persist::*;
use super::ld_run::*;
use super::ld_last::lemma_sized;
use super::ld_due::lemma_aged;
use super::ld_sane::lemma_clock_range;
use super::ld_thm::*;
use crate::api::recovery::*;
use crate::api_spec::conn_api::*;
use crate::datagram::PathId;
use crate::payload::PacketKind;

verus! {

/// The controller takes a packet of a space in use.
pub open spec fn takes_live(a: LdState, act: LdAct) -> bool {
    takes(a, act).len() > 0 && a.v.backlog[0].gen == a.v.space_gen[a.v.backlog[0].space as int]
}

/// Step `w` acknowledges a packet in flight, or the controller takes one.
pub open spec fn speaks(r: LdRun, w: int) -> bool {
    takes_live(r.at(w), r.steps[w].act) || (r.steps[w].act matches LdAct::Acked { i, j, .. } && i < j)
}

/// A batch of `k`, whose keys are there, waits for the controller.
pub open spec fn waits(s: LdState, k: PacketKind) -> bool {
    exists|i: int| 0 <= i < s.v.backlog.len() && (#[trigger] s.v.backlog[i]).space == sp(k) && s.v.backlog[i].gen == s.v.space_gen[sp(k)]
}

/// The loss time of `k` is none, or after `t`.
pub open spec fn off(s: LdState, k: PacketKind, t: u64) -> bool {
    s.v.loss_time[sp(k)] matches Some(x) ==> t < x || x == u64::MAX
}

#[verifier::spinoff_prover]
proof fn lemma_waits_step(a: LdState, act: LdAct, b: LdState, k: PacketKind)
    requires
        ld_step(a, act, b),
        rec_inv(a.v),
        rec_inv(b.v),
        waits(a, k),
        !takes_live(a, act),
        !given_up(b, k),
    ensures
        waits(b, k),
{
    lemma_queue_moves(a, act, b);
    let (p, q) = (a.v.backlog, b.v.backlog);
    let i = choose|i: int| 0 <= i < p.len() && (#[trigger] p[i]).space == sp(k) && p[i].gen == a.v.space_gen[sp(k)];
    let j = if takes(a, act).len() == 0 {
        if q != p {
            assert(q.drop_last()[i] == q[i]);
        }
        i
    } else {
        assert(i != 0);
        if p[0].next + 1 >= p[0].records.len() { i - 1 } else { i }
    };
    assert(q[j].space == p[i].space && q[j].gen == p[i].gen);
    assert(b.v.space_gen[sp(k)] == a.v.space_gen[sp(k)]) by {
        match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        match act {
            LdAct::Discard { k: j } => {
                match j { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
            },
            _ => {},
        }
    }
}

/// A step that loses a packet of `k` leaves a batch of it.
proof fn lemma_loses_waits(r: LdRun, u: int, k: PacketKind, y: int)
    requires
        ld_ok(r),
        0 <= u < r.steps.len(),
        loses_at(r, u, k, y),
    ensures
        waits(r.at(u + 1), k),
        !given_up(r.at(u), k),
        r.steps[u].act is Evicted ==> takes_live(r.at(u + 1), LdAct::Pump { mad: 0, now: 0 }) && r.at(u + 1).v.backlog.len() == 1,
{
    lemma_at(r, u);
    lemma_fit(r, u);
    lemma_flight_live(r, u, k);
    let (a, b) = (r.at(u), r.at(u + 1));
    let i = b.v.backlog.len() - 1;
    match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
    assert(b.v.backlog[i].space == sp(k) && b.v.backlog[i].gen == b.v.space_gen[sp(k)]);
}

/// While nothing speaks, it waits.
proof fn lemma_waits_on(r: LdRun, u: int, v: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= u <= v <= r.steps.len(),
        waits(r.at(u), k),
        !given_up(r.at(v), k),
        forall|w: int| u <= w < v ==> !#[trigger] speaks(r, w),
    ensures
        waits(r.at(v), k),
    decreases v - u,
{
    if u < v {
        let n = v - 1;
        lemma_at(r, n);
        lemma_fit(r, n);
        assert(!given_up(r.at(n), k)) by {
            super::ld_gone::lemma_gone_range(r, n, v, k);
        }
        lemma_waits_on(r, u, n, k);
        assert(!speaks(r, n));
        lemma_waits_step(r.at(n), r.steps[n].act, r.at(v), k);
    }
}

/// The loss pass of `k` at `t`, then its loss time.
#[verifier::spinoff_prover]
proof fn lemma_off_pass(r: LdRun, w: int, k: PacketKind, t: u64)
    requires
        ld_ok(r),
        0 <= w,
        w + 1 < r.steps.len(),
        r.steps[w].act matches LdAct::Lost { k: j, now, q, .. } && j == k && now == t && r.steps[w + 1].act == (LdAct::LossTime { k, q }),
    ensures
        off(r.at(w + 2), k, t),
{
    lemma_at(r, w);
    lemma_at(r, w + 1);
    lemma_shaped(r, w);
    lemma_fit(r, w);
    lemma_fit(r, w + 1);
    if let LdAct::Lost { q, n, .. } = r.steps[w].act {
        let (a, b, c) = (r.at(w), r.at(w + 1), r.at(w + 2));
        match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        let (s, f) = (a.fl[sp(k)], b.fl[sp(k)]);
        assert(b.v.rtt == a.v.rtt);
        assert(f == s.skip(n));
        if f.len() > 0 {
            assert(f[0] == s[n]);
            assert(!rfc_lost(s[n], a.la[sp(k)]->0, t, loss_delay_spec(a.v.rtt[q])));
        }
        assert(c.v.loss_time[sp(k)] == rfc_loss_at(f, b.la[sp(k)], loss_delay_spec(b.v.rtt[q])));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_off_step(r: LdRun, w: int, k: PacketKind, t: u64)
    requires
        ld_ok(r),
        0 <= w < r.steps.len(),
        off(r.at(w), k, t),
        !(r.steps[w].act matches LdAct::LossTime { k: j, .. } && j == k),
    ensures
        off(r.at(w + 1), k, t),
{
    hide(cc_on_lost);
    hide(cc_on_acked);
    lemma_at(r, w);
    lemma_fit(r, w);
    match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
    match r.steps[w].act {
        LdAct::Discard { k: j } => {
            match j { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        },
        LdAct::LossTime { k: j, .. } => {
            match j { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        },
        _ => {},
    }
}

/// After step `u`'s loss pass at `t`, and others at that time, the loss time stays off.
proof fn lemma_off_on(r: LdRun, u: int, w: int, k: PacketKind, t: u64)
    requires
        ld_ok(r),
        0 <= u,
        u + 2 <= w <= r.steps.len(),
        timed_anew(r, u),
        r.steps[u].act is Lost && r.steps[u].act->Lost_k == k,
        forall|x: int| u <= x < w ==> ((#[trigger] r.steps[x]).act matches LdAct::Lost { now, .. } ==> now == t),
    ensures
        off(r.at(w), k, t),
    decreases w,
{
    if w == u + 2 {
        assert(timed_at(r, r.steps[u].act, u + 1)) by {
            reveal(timed_anew);
        }
        lemma_off_pass(r, u, k, t);
    } else {
        let n = w - 1;
        lemma_off_on(r, u, n, k, t);
        if r.steps[n].act matches LdAct::LossTime { k: j, .. } && j == k {
            lemma_at(r, n);
            assert(r.steps.take(n).last() == r.steps[n - 1]);
            if r.steps[n - 1].act is Lost {
                assert(timed_at(r, r.steps[n - 1].act, n)) by {
                    reveal(timed_anew);
                }
                lemma_off_pass(r, n - 1, k, t);
            } else {
                assert(r.steps[n - 1].to == r.at(n));
                assert(put_off(r.at(n), k, r.steps[n].act->LossTime_q));
                lemma_fit(r, n);
                match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
            }
        } else {
            lemma_off_step(r, n, k, t);
        }
    }
}

/// Steps `u` and `v` lose packets of `k`, each loss pass from the one to the other at `t`: something between them speaks.
#[verifier::spinoff_prover]
pub proof fn theorem_lots(r: LdRun, u: int, v: int, k: PacketKind, y: int, z: int, t: u64) -> (w: int)
    requires
        ld_ok(r),
        0 <= u < v < r.steps.len(),
        timed_anew(r, u),
        paid(r, u),
        loses_at(r, u, k, y),
        loses_at(r, v, k, z),
        forall|x: int| u <= x <= v ==> ((#[trigger] r.steps[x]).act matches LdAct::Lost { now, .. } ==> now == t),
    ensures
        u < w < v,
        speaks(r, w),
{
    if exists|w: int| u < w < v && #[trigger] speaks(r, w) {
        choose|w: int| u < w < v && #[trigger] speaks(r, w)
    } else {
        lemma_at(r, u);
        lemma_at(r, v);
        lemma_loses_waits(r, u, k, y);
        lemma_loses_waits(r, v, k, z);
        match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        if r.steps[u].act is Evicted {
            assert(paid_at(r, u)) by {
                reveal(paid);
            }
            if r.steps[u + 1].act is Pump {
                assert(speaks(r, u + 1));
            } else {
                lemma_at(r, u + 1);
                lemma_fit(r, u + 1);
                assert(r.at(u + 2).v.backlog == r.at(u + 1).v.backlog);
                assert(speaks(r, u + 2));
            }
        } else if r.steps[v].act is Evicted {
            lemma_waits_on(r, u + 1, v, k);
        } else {
            assert(r.steps[u].act is Lost && r.steps[v].act is Lost);
            assert(timed_at(r, r.steps[u].act, u + 1)) by {
                reveal(timed_anew);
            }
            lemma_newly_at(r, u, k);
            if newly(r.steps.take(v), k) {
                assert forall|w: int, x: int| u + 1 <= w < v implies !#[trigger] acks_at(r, w, k, x) by {
                    if acks_at(r, w, k, x) {
                        assert(speaks(r, w));
                    }
                }
                lemma_no_news(r, u + 1, v, k);
            } else {
                lemma_off_on(r, u, v, k, t);
                assert(r.steps.take(v).last() == r.steps[v - 1]);
                assert(r.steps[v - 1].to == r.at(v));
            }
        }
        assert(false);
        0
    }
}

/// The batch `c` is of the packets of `k` that step `u` detected, all of them.
pub open spec fn whole_of(r: LdRun, u: int, k: PacketKind, c: SpecRecBatch) -> bool {
    &&& 0 <= u < r.steps.len()
    &&& c.space == sp(k)
    &&& pushed(r.at(u), r.steps[u].act, c)
    &&& all_of(r, u, k, c.records, c.lost)
}

pub open spec fn all_of(r: LdRun, u: int, k: PacketKind, s: Seq<SpecRecord>, lost: bool) -> bool {
    &&& s.len() + (if lost { lot_lo(r.steps[u].act) } else { 0 }) <= r.at(u).fl[sp(k)].len()
    &&& !lost ==> r.steps[u].act is Acked && forall|y: int| 0 <= y < s.len() ==> acks_at(r, u, k, r.steps[u].act->Acked_i + y) && (
    #[trigger] s[y]) == r.at(u).fl[sp(k)][r.steps[u].act->Acked_i + y]
    &&& lost ==> forall|y: int| #[trigger] loses_at(r, u, k, y) == (lot_lo(r.steps[u].act) <= y < lot_lo(r.steps[u].act) + s.len())
    &&& lost ==> forall|y: int| 0 <= y < s.len() ==> (#[trigger] s[y]) == r.at(u).fl[sp(k)][lot_lo(r.steps[u].act) + y]
}

proof fn lemma_pushed_whole(r: LdRun, u: int, c: SpecRecBatch) -> (k: PacketKind)
    requires
        ld_ok(r),
        0 <= u < r.steps.len(),
        pushed(r.at(u), r.steps[u].act, c),
    ensures
        whole_of(r, u, k, c),
{
    hide(rec_act);
    lemma_at(r, u);
    lemma_shaped(r, u);
    match r.steps[u].act {
        LdAct::Acked { k, .. } => k,
        LdAct::Lost { k, .. } => k,
        LdAct::Evicted { k, .. } => k,
        _ => arbitrary(),
    }
}

/// Where a batch that waits came from: the step that detected its packets, all of them.
pub proof fn lemma_batch_whole(r: LdRun, n: int, m: int) -> (z: (int, PacketKind))
    requires
        ld_ok(r),
        0 <= n <= r.steps.len(),
        0 <= m < r.at(n).v.backlog.len(),
    ensures
        0 <= z.0 < n,
        whole_of(r, z.0, z.1, r.at(n).v.backlog[m]),
    decreases n,
{
    hide(whole_of);
    if n == 0 {
        assert(false);
        arbitrary()
    } else {
        let i = n - 1;
        let (a, act, b) = (r.at(i), r.steps[i].act, r.at(n));
        let c = b.v.backlog[m];
        lemma_at(r, i);
        lemma_queue_from(a, act, b);
        if exists|j: int| 0 <= j < a.v.backlog.len() && same_batch(#[trigger] a.v.backlog[j], c) {
            let j = choose|j: int| 0 <= j < a.v.backlog.len() && same_batch(#[trigger] a.v.backlog[j], c);
            let z = lemma_batch_whole(r, i, j);
            lemma_whole_same(r, z.0, z.1, a.v.backlog[j], c);
            z
        } else {
            (i, lemma_pushed_whole(r, i, c))
        }
    }
}

proof fn lemma_whole_same(r: LdRun, u: int, k: PacketKind, c: SpecRecBatch, d: SpecRecBatch)
    requires
        whole_of(r, u, k, c),
        same_batch(c, d),
    ensures
        whole_of(r, u, k, d),
{
    hide(all_of);
}

proof fn lemma_first_step(r: LdRun, i: int, z: PathId)
    requires
        ld_ok(r),
        homed(r, z),
        unreset(r),
        0 <= i < r.steps.len(),
    ensures
        ({
            let (a, b) = (r.at(i).v.rtt[z], r.at(i + 1).v.rtt[z]);
            ||| b.first_sample_time == a.first_sample_time && b.has_sample == a.has_sample
            ||| b.has_sample && (a.has_sample ==> b.first_sample_time == a.first_sample_time)
        }),
{
    hide(cc_on_lost);
    hide(cc_on_acked);
    lemma_at(r, i);
    lemma_fit(r, i);
    lemma_homed(r, z, i);
    assert(!(r.steps[i].act is Reset)) by {
        reveal(unreset);
    }
    if let LdAct::Sample { r: q, .. } = r.steps[i].act {
        assert(r.at(i).v.cc.dom().contains(q.path) ==> q.path == z);
    } else {
        super::ld_rtt::lemma_rtt_step(r.at(i), r.steps[i].act, r.at(i + 1), z);
    }
}

proof fn lemma_first_has(r: LdRun, i: int, z: PathId)
    requires
        ld_ok(r),
        homed(r, z),
        unreset(r),
        0 <= i <= r.steps.len(),
    ensures
        r.at(i).v.rtt[z].first_sample_time is Some ==> r.at(i).v.rtt[z].has_sample,
    decreases i,
{
    if i > 0 {
        lemma_first_has(r, i - 1, z);
        lemma_first_step(r, i - 1, z);
    } else {
        lemma_homed(r, z, 0);
        assert(r.at(0).v.rtt.dom().contains(z));
    }
}

/// The first sample stays the first, on a path whose estimator never starts again.
pub proof fn lemma_first_kept(r: LdRun, i: int, z: PathId)
    requires
        ld_ok(r),
        homed(r, z),
        unreset(r),
        0 <= i < r.steps.len(),
        r.at(i).v.rtt[z].first_sample_time is Some,
    ensures
        r.at(i + 1).v.rtt[z].first_sample_time == r.at(i).v.rtt[z].first_sample_time,
{
    lemma_first_has(r, i, z);
    lemma_first_step(r, i, z);
}

/// The path's first sample comes after each packet of a lost lot begun: none of the lot counts for persistent congestion by it.
#[verifier::spinoff_prover]
pub proof fn lemma_late_sample(r: LdRun, i: int, z: PathId)
    requires
        ld_ok(r),
        homed(r, z),
        unreset(r),
        0 <= i < r.steps.len(),
        r.at(i).v.rtt[z].first_sample_time is None,
        r.at(i + 1).v.rtt[z].first_sample_time is Some,
        r.at(i).v.backlog.len() > 0,
        r.at(i).v.backlog[0].lost,
    ensures
        forall|w: int| 0 <= w < r.at(i).v.backlog[0].records.len() ==> (#[trigger] r.at(i).v.backlog[0].records[w]).time
            <= r.at(i + 1).v.rtt[z].first_sample_time->0,
{
    hide(cc_on_lost);
    hide(cc_on_acked);
    lemma_at(r, i);
    lemma_fit(r, i);
    lemma_homed(r, z, i);
    assert(!(r.steps[i].act is Reset)) by {
        reveal(unreset);
    }
    let now = r.at(i + 1).v.rtt[z].first_sample_time->0;
    if let LdAct::Sample { r: q, .. } = r.steps[i].act {
        assert(r.at(i).v.cc.dom().contains(q.path) ==> q.path == z);
    } else {
        super::ld_rtt::lemma_rtt_step(r.at(i), r.steps[i].act, r.at(i + 1), z);
    }
    assert(r.at(i).clock <= now);
    let c = r.at(i).v.backlog[0];
    let (g, k) = lemma_batch_whole(r, i, 0);
    assert forall|w: int| 0 <= w < c.records.len() implies (#[trigger] c.records[w]).time <= now by {
        assert(c.records[w] == r.at(g).fl[sp(k)][lot_lo(r.steps[g].act) + w]);
        super::ld_due::lemma_aged(r, g, k);
        super::ld_rtt::lemma_clock_on(r, g, i);
    }
}

/// Lots and marks of the steps from the start are those of the steps from `u`.
pub proof fn lemma_kept_from(r: LdRun, u: int)
    requires
        timed_anew(r, 0),
        paid(r, 0),
        0 <= u,
    ensures
        timed_anew(r, u),
        paid(r, u),
{
    reveal(timed_anew);
    reveal(paid);
}

/// `acked_sent` of `k` moves only where a packet of `k` is acknowledged.
proof fn lemma_sent_kept(r: LdRun, i: int, j: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        forall|w: int| i <= w < j ==> !((#[trigger] r.steps[w]).act is Acked && r.steps[w].act->Acked_k == k && r.steps[w].act->Acked_i < r.steps[w].act->Acked_j),
    ensures
        r.at(j).v.acked_sent[sp(k)] == r.at(i).v.acked_sent[sp(k)],
    decreases j - i,
{
    if i < j {
        let n = j - 1;
        lemma_sent_kept(r, i, n, k);
        let (a, act, b) = (r.at(n), r.steps[n].act, r.at(j));
        lemma_at(r, n);
        lemma_sized(r, n);
        match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        if act is Pump {
            super::ld_fence::lemma_pump_from(a.v, b.v, act->Pump_mad, act->Pump_now);
        }
        if b.v.acked_sent[sp(k)] != a.v.acked_sent[sp(k)] {
            assert(act is Acked && sp(act->Acked_k) == sp(k));
            assert(act->Acked_k == k);
            assert(act->Acked_i < act->Acked_j);
        }
    }
}

/// A lost batch that waits was declared by a step `u`; if a packet of another space has been acknowledged that was sent after its floor
/// (`pc_due` then refuses it a space given up), that ACK was read by a step after `u`.
pub proof fn theorem_sent_since(r: LdRun, n: int, m: int) -> (z: (int, PacketKind, int))
    requires
        ld_ok(r),
        0 <= n <= r.steps.len(),
        aged(r, n),
        0 <= m < r.at(n).v.backlog.len(),
        r.at(n).v.backlog[m].lost,
    ensures
        0 <= z.0 < n,
        whole_of(r, z.0, z.1, r.at(n).v.backlog[m]),
        sent_floor(r.at(n).v, z.1) > r.at(n).v.backlog[m].floor ==> z.0 < z.2 < n && r.steps[z.2].act is Acked && r.steps[z.2].act->Acked_k != z.1
            && r.steps[z.2].act->Acked_i < r.steps[z.2].act->Acked_j,
{
    let c = r.at(n).v.backlog[m];
    let (u, k) = lemma_batch_whole(r, n, m);
    assert(pushed(r.at(u), r.steps[u].act, c));
    assert(pushes(r.steps[u].act) == Some(k) && c.floor >= pc_floor(r.at(u).v, k));
    assert(aged_at(r, u)) by {
        reveal(aged);
    }
    if sent_floor(r.at(n).v, k) > c.floor {
        let other = |w: int| u <= w < n && (#[trigger] r.steps[w]).act is Acked && r.steps[w].act->Acked_k != k && r.steps[w].act->Acked_i < r.steps[w].act->Acked_j;
        if !exists|w: int| #[trigger] other(w) {
            assert forall|j: PacketKind| j != k implies r.at(n).v.acked_sent[sp(j)] == #[trigger] r.at(u).v.acked_sent[sp(j)] by {
                assert forall|w: int| u <= w < n implies !((#[trigger] r.steps[w]).act is Acked && r.steps[w].act->Acked_k == j && r.steps[w].act->Acked_i < r.steps[w].act->Acked_j) by {
                    assert(!other(w));
                }
                lemma_sent_kept(r, u, n, j);
            }
            let (i, h, o) = (PacketKind::Initial, PacketKind::Handshake, PacketKind::OneRtt);
            assert(sp(i) == 0 && sp(h) == 1 && sp(o) == 2);
            match k {
                PacketKind::Initial => {
                    assert(r.at(n).v.acked_sent[sp(h)] == r.at(u).v.acked_sent[sp(h)]);
                    assert(r.at(n).v.acked_sent[sp(o)] == r.at(u).v.acked_sent[sp(o)]);
                },
                PacketKind::Handshake => {
                    assert(r.at(n).v.acked_sent[sp(i)] == r.at(u).v.acked_sent[sp(i)]);
                    assert(r.at(n).v.acked_sent[sp(o)] == r.at(u).v.acked_sent[sp(o)]);
                },
                PacketKind::OneRtt => {
                    assert(r.at(n).v.acked_sent[sp(i)] == r.at(u).v.acked_sent[sp(i)]);
                    assert(r.at(n).v.acked_sent[sp(h)] == r.at(u).v.acked_sent[sp(h)]);
                },
            }
            assert(false);
        }
        let w = choose|w: int| #[trigger] other(w);
        (u, k, w)
    } else {
        (u, k, 0)
    }
}

/// Where the controller takes a record of a lost batch that `pc_due` may refuse for another space's ACK: that space's last news is
/// timed no earlier than the batch's last record was sent.
pub proof fn theorem_acked_since(r: LdRun, n: int) -> (j: PacketKind)
    requires
        ld_ok(r),
        0 <= n < r.steps.len(),
        aged(r, n + 1),
        r.steps[n].act is Pump,
        r.at(n).v.backlog.len() > 0,
        r.at(n).v.backlog[0].lost,
        r.at(n).v.backlog[0].records.len() > 0,
    ensures
        ({
            let c = r.at(n).v.backlog[0];
            forall|x: PacketKind| sp(x) == c.space && #[trigger] sent_floor(r.at(n).v, x) > c.floor ==> sp(j) != c.space && r.at(n).v.acked_at[sp(j)]
                >= c.records.last().time
        }),
{
    hide(whole_of);
    let c = r.at(n).v.backlog[0];
    assert(aged(r, n) && aged_at(r, n)) by {
        reveal(aged);
    }
    let (u, k, w) = theorem_sent_since(r, n, 0);
    assert(c.space == sp(k)) by {
        reveal(whole_of);
    }
    assert forall|x: PacketKind| sp(x) == c.space implies #[trigger] sent_floor(r.at(n).v, x) == sent_floor(r.at(n).v, k) by {
        assert(x == k) by {
            match x { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
            match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        }
    }
    if sent_floor(r.at(n).v, k) > c.floor {
        let j = r.steps[w].act->Acked_k;
        assert(stamped(r, n, j));
        lemma_at(r, w);
        assert(detected_at(r, w, j, r.steps[w].act->Acked_i));
        assert(acks_at(r, w, j, r.steps[w].act->Acked_i));
        assert(r.at(w).clock <= r.at(n).v.acked_at[sp(j)]) by {
            reveal(stamped);
        }
        lemma_clock_range(r, u, w);
        lemma_pushed_times(r, u, k, c);
        assert(sp(j) != sp(k)) by {
            match j { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        }
        j
    } else {
        k
    }
}

/// A batch's records left by the clock of the step that detected them.
proof fn lemma_pushed_times(r: LdRun, u: int, k: PacketKind, c: SpecRecBatch)
    requires
        ld_ok(r),
        whole_of(r, u, k, c),
        c.lost,
        c.records.len() > 0,
    ensures
        c.records.last().time <= r.at(u).clock,
{
    let y = c.records.len() - 1;
    lemma_aged(r, u, k);
    assert(c.records[y] == r.at(u).fl[sp(k)][lot_lo(r.steps[u].act) + y]);
}

} // verus!
