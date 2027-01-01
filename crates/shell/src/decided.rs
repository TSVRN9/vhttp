//! What loss recovery decides of a life's packets it decides once (master clauses B7 and B8, in part): each packet that a whole life
//! (`woven::whole`) says was acknowledged or lost is one it sent before, not decided yet, and each packet that the congestion controller
//! took was decided, and is taken once (`judged`). The invariant ties the acts so far to the recovery's state (`agrees`): no packet
//! in flight is decided, and each detected one that the controller has yet to take is.
#![allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::SpecRecovery;
use vstd::prelude::*;

use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::recs::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::sp;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fold::{detects, takes as pumps, waiting, Fate};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, sents};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::elic;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_thm::{lemma_at, lemma_flight, lemma_shaped, lemma_spent, spent};
#[allow(unused_imports)]
use quic::api_spec::conn_api::SpecPathRtt;
use quic::datagram::PathId;
use quic::payload::PacketKind;

verus! {

// =====================================================================================================================
// One act
// =====================================================================================================================

/// Packet `pn` of `k` left, ack-eliciting: every packet that recovery keeps is (`ld_run::sent_step`).
pub open spec fn flew(h: Seq<Ev>, a: Seq<Act>, k: PacketKind, pn: u64) -> bool {
    exists|m: int| 0 <= m < flights(h, a).len() && (#[trigger] flights(h, a)[m]).p.kind == k && flights(h, a)[m].p.pn == pn && elic(flights(h, a)[m].p)
}

pub open spec fn decided(a: Seq<Act>, k: PacketKind, pn: u64) -> bool {
    is_acked(a, k, pn) || is_lost(a, k, pn)
}

/// Act `x` after `a` decides what a packet sent became for the first time, or takes one decided for the first time.
pub open spec fn judged(h: Seq<Ev>, a: Seq<Act>, x: Act) -> bool {
    match x {
        Act::Acked { k, pn } => flew(h, a, k, pn) && !decided(a, k, pn),
        Act::Lost { k, pn, .. } => flew(h, a, k, pn) && !decided(a, k, pn),
        // RFC 9002 §7.3: the window grows for a packet acknowledged alone.
        Act::Counted { k, pn, grow } => decided(a, k, pn) && !is_counted(a, k, pn) && (grow ==> is_acked(a, k, pn)),
        _ => true,
    }
}

#[verifier::opaque]
pub open spec fn all_judged(h: Seq<Ev>, a: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < a.len() ==> judged(h, a.take(i), #[trigger] a[i])
}

/// `x` decides `pn` of `k`.
pub open spec fn decides(x: Act, k: PacketKind, pn: u64) -> bool {
    x == (Act::Acked { k, pn }) || (x matches Act::Lost { k: k2, pn: n, .. } && k2 == k && n == pn)
}

pub open spec fn counts(x: Act, k: PacketKind, pn: u64) -> bool {
    x matches Act::Counted { k: k2, pn: n, .. } && k2 == k && n == pn
}

pub proof fn lemma_one_more(a: Seq<Act>, x: Act)
    ensures
        forall|k: PacketKind, pn: u64| #[trigger] decided(a.push(x), k, pn) == (decided(a, k, pn) || decides(x, k, pn)),
        forall|k: PacketKind, pn: u64| #[trigger] is_counted(a.push(x), k, pn) == (is_counted(a, k, pn) || counts(x, k, pn)),
        forall|k: PacketKind, pn: u64| #[trigger] is_acked(a.push(x), k, pn) == (is_acked(a, k, pn) || x == (Act::Acked { k, pn })),
{
    let b = a.push(x);
    assert(b[a.len() as int] == x);
    assert forall|k: PacketKind, pn: u64| #[trigger] decided(b, k, pn) == (decided(a, k, pn) || decides(x, k, pn)) by {
        if is_acked(a, k, pn) {
            let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Acked { k: k2, pn: n, .. } && k2 == k && n == pn);
            assert(b[i] == a[i]);
        }
        if is_lost(a, k, pn) {
            let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Lost { k: k2, pn: n, .. } && k2 == k && n == pn);
            assert(b[i] == a[i]);
        }
        if decides(x, k, pn) {
            assert(b[a.len() as int] == x);
        }
    }
    assert forall|k: PacketKind, pn: u64| #[trigger] is_acked(b, k, pn) == (is_acked(a, k, pn) || x == (Act::Acked { k, pn })) by {
        if is_acked(a, k, pn) {
            let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Acked { k: k2, pn: n, .. } && k2 == k && n == pn);
            assert(b[i] == a[i]);
        }
    }
    assert forall|k: PacketKind, pn: u64| #[trigger] is_counted(b, k, pn) == (is_counted(a, k, pn) || counts(x, k, pn)) by {
        if is_counted(a, k, pn) {
            let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Counted { k: k2, pn: n, .. } && k2 == k && n == pn);
            assert(b[i] == a[i]);
        }
    }
}

pub proof fn lemma_judged_push(h: Seq<Ev>, a: Seq<Act>, x: Act)
    requires
        all_judged(h, a),
        judged(h, a, x),
    ensures
        all_judged(h, a.push(x)),
{
    reveal(all_judged);
    let b = a.push(x);
    assert forall|i: int| 0 <= i < b.len() implies judged(h, b.take(i), #[trigger] b[i]) by {
        if i < a.len() {
            assert(b.take(i) =~= a.take(i));
            assert(b[i] == a[i]);
        } else {
            assert(b.take(i) =~= a);
        }
    }
}

// =====================================================================================================================
// The acts of one step
// =====================================================================================================================

/// What the detected packet `f` became, lost by the round trips `est`.
pub open spec fn verdict(f: Fate, est: Map<PathId, SpecPathRtt>, mad: u64) -> Act {
    let (k, pn) = (space_kind(f.space), f.r.pn);
    if f.lost { Act::Lost { k, pn, est: est[f.r.path], mad } } else { Act::Acked { k, pn } }
}

/// `x` neither decides nor counts.
pub open spec fn idle_act(x: Act) -> bool {
    !(x is Acked || x is Lost || x is Counted)
}

/// The step's acts are the verdicts on what it detects, or the packet that the controller takes with nothing else of that kind.
pub proof fn lemma_step_is(a: LdState, act: LdAct, b: LdState, addrs: Map<PathId, Addr>)
    requires
        picks(a, act) matches Some((k, x, y)) ==> 0 <= x <= y <= a.fl[sp(k)].len(),
    ensures
        ({
            let (ys, d, t) = (step_acts(a, act, b, addrs), detects(a, act), pumps(a, act));
            &&& d.len() > 0 ==> t.len() == 0 && ys == Seq::new(d.len(), |m: int| verdict(d[m], a.v.rtt, act_mad(act)))
            &&& d.len() == 0 && t.len() > 0 && (t[0].lost || live(a.v, t[0])) ==> t.len() == 1 && ys.len() > 0 && counts(ys[0], space_kind(t[0].space), t[0].r.pn)
                && (ys[0]->Counted_grow ==> !t[0].lost)
                && forall|m: int| 1 <= m < ys.len() ==> idle_act(#[trigger] ys[m])
            &&& d.len() == 0 && !(t.len() > 0 && (t[0].lost || live(a.v, t[0]))) ==> t.len() <= 1 && forall|m: int| 0 <= m < ys.len() ==> idle_act(#[trigger] ys[m])
        }),
{
    let (ys, d, t) = (step_acts(a, act, b, addrs), detects(a, act), pumps(a, act));
    match act {
        LdAct::Acked { k, .. } => {
            assert(space_kind(sp(k) as nat) == k);
            assert(ys.len() == d.len());
            assert(forall|m: int| 0 <= m < d.len() ==> ys[m] == verdict(d[m], a.v.rtt, act_mad(act)));
            assert(d.len() > 0 ==> ys =~= Seq::new(d.len(), |m: int| verdict(d[m], a.v.rtt, act_mad(act))));
        },
        LdAct::Lost { k, .. } => {
            assert(space_kind(sp(k) as nat) == k);
            assert(d.len() > 0 ==> ys =~= Seq::new(d.len(), |m: int| verdict(d[m], a.v.rtt, act_mad(act))));
        },
        LdAct::Evicted { k, .. } => {
            assert(space_kind(sp(k) as nat) == k);
            assert(d.len() > 0 ==> ys =~= Seq::new(d.len(), |m: int| verdict(d[m], a.v.rtt, act_mad(act))));
        },
        LdAct::Pump { mad, .. } => {
            if a.v.backlog.len() > 0 {
                let x = a.v.backlog[0];
                lemma_persist_idle(b.v, x, addrs, x.next + 1int);
            }
        },
        _ => {},
    }
}

pub proof fn lemma_persist_idle(v: quic::api_spec::conn_api::SpecRecovery, b: quic::api_spec::conn_api::SpecRecBatch, addrs: Map<PathId, Addr>, n: int)
    ensures
        forall|x: int| 0 <= x < persist_acts(v, b, addrs, n).len() ==> idle_act(#[trigger] persist_acts(v, b, addrs, n)[x]),
    decreases n,
{
    if n > 0 {
        lemma_persist_idle(v, b, addrs, n - 1);
        let (xs, ys) = (persist_acts(v, b, addrs, n - 1), persist_acts(v, b, addrs, n));
        assert forall|x: int| 0 <= x < ys.len() implies idle_act(#[trigger] ys[x]) by {
            if x < xs.len() {
                assert(ys[x] == xs[x]);
            }
        }
    }
}

// =====================================================================================================================
// The invariant
// =====================================================================================================================

/// The detected packet `f` waits: it is decided, acknowledged unless lost, and the controller has not taken it.
pub open spec fn waits(a: Seq<Act>, f: Fate) -> bool {
    &&& decided(a, space_kind(f.space), f.r.pn) && !is_counted(a, space_kind(f.space), f.r.pn)
    &&& !f.lost ==> is_acked(a, space_kind(f.space), f.r.pn)
}

pub open spec fn apart(f: Fate, g: Fate) -> bool {
    f.space == g.space ==> f.r.pn != g.r.pn
}

/// Every packet sent in the first `i` steps, its keys still there, is decided in `a` or in flight.
pub open spec fn all_there(a: Seq<Act>, r: LdRun, i: int) -> bool {
    forall|k: PacketKind, pn: u64| #[trigger] sent_in(r, i, k, pn) && r.at(i).v.space_gen[sp(k)] == 0 ==> decided(a, k, pn) || holds(
        r.at(i).fl[sp(k)],
        pn,
    )
}

/// Packet `pn` of `k` waits for the controller, its keys still there.
pub open spec fn in_queue(s: LdState, k: PacketKind, pn: u64) -> bool {
    exists|n: int| 0 <= n < waiting(s.v.backlog).len() && (#[trigger] waiting(s.v.backlog)[n]).space == sp(k) && waiting(s.v.backlog)[n].r.pn == pn && live(
        s.v,
        waiting(s.v.backlog)[n],
    )
}

/// What is decided and not counted waits for the controller, unless its keys are gone.
pub open spec fn all_queued(a: Seq<Act>, s: LdState) -> bool {
    forall|k: PacketKind, pn: u64| #[trigger] decided(a, k, pn) && !is_counted(a, k, pn) && s.v.space_gen[sp(k)] == 0 ==> in_queue(s, k, pn)
}

/// Step `t` acknowledged packet `pn` of `k`, its record the `x`th in flight.
pub open spec fn acked_at_step(r: LdRun, t: int, x: int, k: PacketKind, pn: u64) -> bool {
    r.steps[t].act matches LdAct::Acked { k: k2, i, j, .. } && k2 == k && 0 <= i <= x < j <= r.at(t).fl[sp(k)].len() && r.at(t).fl[sp(k)][x].pn == pn
}

/// One of the first `i` steps acknowledged packet `pn` of `k`.
pub open spec fn ack_stepped(r: LdRun, i: int, k: PacketKind, pn: u64) -> bool {
    exists|t: int, x: int| 0 <= t < i && #[trigger] acked_at_step(r, t, x, k, pn)
}

/// The controller has yet to hear of `f`: a loss it hears of though the keys of its space went since (`quic::api::recovery::controller_takes`).
pub open spec fn due(v: SpecRecovery, f: Fate) -> bool {
    f.lost || live(v, f)
}

/// The acts `a` say of the packets what the recovery's state after `i` steps does.
#[verifier::opaque]
pub open spec fn agrees(a: Seq<Act>, r: LdRun, i: int) -> bool {
    let v = r.at(i).v;
    let w = waiting(v.backlog);
    &&& forall|k: PacketKind, pn: u64| #[trigger] decided(a, k, pn) ==> spent(r, i, k, pn) && !holds(r.at(i).fl[sp(k)], pn)
    &&& forall|k: PacketKind, pn: u64| #[trigger] is_counted(a, k, pn) ==> decided(a, k, pn)
    &&& forall|n: int| 0 <= n < w.len() && due(v, w[n]) ==> waits(a, #[trigger] w[n])
    &&& forall|m: int, n: int| 0 <= m < n < w.len() && due(v, w[m]) && due(v, w[n]) ==> apart(#[trigger] w[m], #[trigger] w[n])
    &&& all_there(a, r, i)
    &&& all_queued(a, r.at(i))
    // nothing counts as acknowledged but by a step of recovery's that did
    &&& forall|k: PacketKind, pn: u64| #[trigger] is_acked(a, k, pn) ==> ack_stepped(r, i, k, pn)
}

/// What is past the packets taken from the queue waits in the queue that is left.
proof fn lemma_waits_past(w: Seq<Fate>, d: Seq<Fate>, p: Seq<Fate>, t: LdState, k: PacketKind, pn: u64, n: int)
    requires
        w + d == p + waiting(t.v.backlog),
        p.len() <= n < w.len() + d.len(),
        (w + d)[n].space == sp(k) && (w + d)[n].r.pn == pn,
        live(t.v, (w + d)[n]),
    ensures
        in_queue(t, k, pn),
{
    let w2 = waiting(t.v.backlog);
    assert((w + d).len() == w.len() + d.len() && (p + w2).len() == p.len() + w2.len());
    assert((p + w2)[n] == w2[n - p.len()]);
}

/// What step `i` detects waits after it.
#[verifier::spinoff_prover]
proof fn lemma_queue_joins(r: LdRun, i: int, k: PacketKind, pn: u64)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        r.at(i + 1).v.space_gen[sp(k)] == 0,
        exists|m: int| 0 <= m < detects(r.at(i), r.steps[i].act).len() && (#[trigger] detects(r.at(i), r.steps[i].act)[m]).space == sp(k)
            && detects(r.at(i), r.steps[i].act)[m].r.pn == pn,
    ensures
        in_queue(r.at(i + 1), k, pn),
{
    let (s, act, t) = (r.at(i), r.steps[i].act, r.at(i + 1));
    let (d, p, w) = (detects(s, act), pumps(s, act), waiting(s.v.backlog));
    lemma_fate_step(r, i);
    lemma_at(r, i);
    lemma_fit(r, i);
    lemma_live_back(s, act, t, k);
    let m = choose|m: int| 0 <= m < d.len() && (#[trigger] d[m]).space == sp(k) && d[m].r.pn == pn;
    assert(p.len() <= w.len());
    assert((w + d)[w.len() + m] == d[m]);
    assert(live(s.v, d[m]));
    lemma_waits_past(w, d, p, t, k, pn, w.len() + m);
}

/// What waits, and is not the packet that the controller takes at step `i`, waits after it.
proof fn lemma_queue_stays(r: LdRun, i: int, k: PacketKind, pn: u64)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        r.at(i + 1).v.space_gen[sp(k)] == 0,
        in_queue(r.at(i), k, pn) && !(pumps(r.at(i), r.steps[i].act).len() > 0 && live(r.at(i).v, pumps(r.at(i), r.steps[i].act)[0]) && pumps(
            r.at(i),
            r.steps[i].act,
        )[0].space == sp(k) && pumps(r.at(i), r.steps[i].act)[0].r.pn == pn),
    ensures
        in_queue(r.at(i + 1), k, pn),
{
    let (s, act, t) = (r.at(i), r.steps[i].act, r.at(i + 1));
    let (d, p, w) = (detects(s, act), pumps(s, act), waiting(s.v.backlog));
    lemma_fate_step(r, i);
    lemma_at(r, i);
    lemma_fit(r, i);
    lemma_live_back(s, act, t, k);
    let n = choose|n: int| 0 <= n < w.len() && (#[trigger] w[n]).space == sp(k) && w[n].r.pn == pn && live(s.v, w[n]);
    assert(p.len() <= 1);
    assert((w + d)[n] == w[n]);
    if n < p.len() {
        assert(p[0] == (p + waiting(t.v.backlog))[0]);
    }
    lemma_waits_past(w, d, p, t, k, pn, n);
}

/// Step `i` leaves in the queue what waits there, but for the packet that the controller takes; and what it detects joins it.
proof fn lemma_queue_on(r: LdRun, i: int, k: PacketKind, pn: u64)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        r.at(i + 1).v.space_gen[sp(k)] == 0,
        in_queue(r.at(i), k, pn) && !(pumps(r.at(i), r.steps[i].act).len() > 0 && live(r.at(i).v, pumps(r.at(i), r.steps[i].act)[0]) && pumps(
            r.at(i),
            r.steps[i].act,
        )[0].space == sp(k) && pumps(r.at(i), r.steps[i].act)[0].r.pn == pn) || exists|m: int| 0 <= m < detects(r.at(i), r.steps[i].act).len() && (
        #[trigger] detects(r.at(i), r.steps[i].act)[m]).space == sp(k) && detects(r.at(i), r.steps[i].act)[m].r.pn == pn,
    ensures
        in_queue(r.at(i + 1), k, pn),
{
    if exists|m: int| 0 <= m < detects(r.at(i), r.steps[i].act).len() && (#[trigger] detects(r.at(i), r.steps[i].act)[m]).space == sp(k)
        && detects(r.at(i), r.steps[i].act)[m].r.pn == pn {
        lemma_queue_joins(r, i, k, pn);
    } else {
        lemma_queue_stays(r, i, k, pn);
    }
}

/// So for all.
proof fn lemma_queued_step(a: Seq<Act>, b: Seq<Act>, r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        agrees(a, r, i),
        forall|k: PacketKind, pn: u64| #[trigger] decided(b, k, pn) ==> decided(a, k, pn) || exists|m: int| 0 <= m < detects(r.at(i), r.steps[i].act).len()
            && (#[trigger] detects(r.at(i), r.steps[i].act)[m]).space == sp(k) && detects(r.at(i), r.steps[i].act)[m].r.pn == pn,
        forall|k: PacketKind, pn: u64| #[trigger] is_counted(a, k, pn) ==> is_counted(b, k, pn),
        pumps(r.at(i), r.steps[i].act).len() > 0 && live(r.at(i).v, pumps(r.at(i), r.steps[i].act)[0]) ==> is_counted(
            b,
            space_kind(pumps(r.at(i), r.steps[i].act)[0].space),
            pumps(r.at(i), r.steps[i].act)[0].r.pn,
        ),
    ensures
        all_queued(b, r.at(i + 1)),
{
    reveal(agrees);
    lemma_at(r, i);
    lemma_fit(r, i);
    assert forall|k: PacketKind, pn: u64| #[trigger] decided(b, k, pn) && !is_counted(b, k, pn) && r.at(i + 1).v.space_gen[sp(k)] == 0 implies in_queue(
        r.at(i + 1),
        k,
        pn,
    ) by {
        lemma_live_back(r.at(i), r.steps[i].act, r.at(i + 1), k);
        assert(space_kind(sp(k) as nat) == k);
        assert(decided(a, k, pn) ==> in_queue(r.at(i), k, pn));
        lemma_queue_on(r, i, k, pn);
    }
}

/// One step more: what it detects is decided after it.
proof fn lemma_there_step(a: Seq<Act>, b: Seq<Act>, r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        agrees(a, r, i),
        forall|k: PacketKind, pn: u64| #[trigger] decided(a, k, pn) ==> decided(b, k, pn),
        forall|m: int| 0 <= m < detects(r.at(i), r.steps[i].act).len() ==> decided(
            b,
            space_kind((#[trigger] detects(r.at(i), r.steps[i].act)[m]).space),
            detects(r.at(i), r.steps[i].act)[m].r.pn,
        ),
    ensures
        all_there(b, r, i + 1),
{
    reveal(agrees);
    assert forall|k: PacketKind, pn: u64| #[trigger] sent_in(r, i + 1, k, pn) && r.at(i + 1).v.space_gen[sp(k)] == 0 implies decided(b, k, pn) || holds(
        r.at(i + 1).fl[sp(k)],
        pn,
    ) by {
        if !holds(r.at(i + 1).fl[sp(k)], pn) {
            lemma_left_step(r, i, k, pn);
            if holds(r.at(i).fl[sp(k)], pn) {
                let d = detects(r.at(i), r.steps[i].act);
                let m = choose|m: int| 0 <= m < d.len() && (#[trigger] d[m]).space == sp(k) && d[m].r.pn == pn;
                assert(space_kind(d[m].space) == k);
            } else {
                assert(decided(a, k, pn));
            }
        }
    }
}

pub proof fn lemma_waits(a: Seq<Act>, r: LdRun, i: int, n: int)
    requires
        agrees(a, r, i),
        0 <= n < waiting(r.at(i).v.backlog).len(),
        due(r.at(i).v, waiting(r.at(i).v.backlog)[n]),
    ensures
        waits(a, waiting(r.at(i).v.backlog)[n]),
{
    reveal(agrees);
}

proof fn lemma_waits_apart(a: Seq<Act>, r: LdRun, i: int, m: int, n: int)
    requires
        agrees(a, r, i),
        0 <= m < n < waiting(r.at(i).v.backlog).len(),
        due(r.at(i).v, waiting(r.at(i).v.backlog)[m]),
        due(r.at(i).v, waiting(r.at(i).v.backlog)[n]),
    ensures
        apart(waiting(r.at(i).v.backlog)[m], waiting(r.at(i).v.backlog)[n]),
{
    reveal(agrees);
}

/// Only what the acts decided and counted matters.
pub proof fn lemma_agrees_as(a: Seq<Act>, b: Seq<Act>, r: LdRun, i: int)
    requires
        agrees(a, r, i),
        forall|k: PacketKind, pn: u64| #[trigger] decided(b, k, pn) == decided(a, k, pn),
        forall|k: PacketKind, pn: u64| #[trigger] is_counted(b, k, pn) == is_counted(a, k, pn),
        forall|k: PacketKind, pn: u64| #[trigger] is_acked(a, k, pn) == is_acked(b, k, pn),
    ensures
        agrees(b, r, i),
{
    reveal(agrees);
    assert forall|k: PacketKind, pn: u64| #[trigger] is_acked(b, k, pn) implies ack_stepped(r, i, k, pn) by {
        assert(is_acked(a, k, pn));
    }
    let (s, w) = (r.at(i), waiting(r.at(i).v.backlog));
    assert forall|k: PacketKind, pn: u64| #[trigger] decided(b, k, pn) implies spent(r, i, k, pn) && !holds(s.fl[sp(k)], pn) by {
        assert(decided(a, k, pn));
    }
    assert forall|n: int| 0 <= n < w.len() && due(s.v, w[n]) implies waits(b, #[trigger] w[n]) by {
        assert(waits(a, w[n]));
    }
    assert(all_there(b, r, i)) by {
        assert forall|k: PacketKind, pn: u64| #[trigger] sent_in(r, i, k, pn) && r.at(i).v.space_gen[sp(k)] == 0 implies decided(b, k, pn) || holds(
            s.fl[sp(k)],
            pn,
        ) by {
            assert(decided(b, k, pn) == decided(a, k, pn));
        }
    }
    assert(all_queued(b, s)) by {
        assert forall|k: PacketKind, pn: u64| #[trigger] decided(b, k, pn) && !is_counted(b, k, pn) && s.v.space_gen[sp(k)] == 0 implies in_queue(s, k, pn) by {
            assert(decided(a, k, pn) && !is_counted(a, k, pn));
        }
    }
}

/// Acts that neither decide nor count.
pub proof fn lemma_idle_acts(h: Seq<Ev>, a: Seq<Act>, ys: Seq<Act>)
    requires
        all_judged(h, a),
        forall|m: int| 0 <= m < ys.len() ==> idle_act(#[trigger] ys[m]),
    ensures
        all_judged(h, a + ys),
        forall|k: PacketKind, pn: u64| #[trigger] decided(a + ys, k, pn) == decided(a, k, pn),
        forall|k: PacketKind, pn: u64| #[trigger] is_counted(a + ys, k, pn) == is_counted(a, k, pn),
        forall|k: PacketKind, pn: u64| #[trigger] is_acked(a + ys, k, pn) == is_acked(a, k, pn),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert forall|m: int| 0 <= m < zs.len() implies idle_act(#[trigger] zs[m]) by {
            assert(zs[m] == ys[m]);
        }
        lemma_idle_acts(h, a, zs);
        let x = ys[ys.len() - 1];
        assert(idle_act(x));
        assert(a + ys =~= (a + zs).push(x));
        lemma_one_more(a + zs, x);
        lemma_judged_push(h, a + zs, x);
        assert forall|k: PacketKind, pn: u64| #[trigger] decided(a + ys, k, pn) == decided(a, k, pn) by {
            assert(decided((a + zs).push(x), k, pn) == decided(a + zs, k, pn));
        }
        assert forall|k: PacketKind, pn: u64| #[trigger] is_counted(a + ys, k, pn) == is_counted(a, k, pn) by {
            assert(is_counted((a + zs).push(x), k, pn) == is_counted(a + zs, k, pn));
        }
        assert forall|k: PacketKind, pn: u64| #[trigger] is_acked(a + ys, k, pn) == is_acked(a, k, pn) by {
            assert(is_acked((a + zs).push(x), k, pn) == is_acked(a + zs, k, pn));
        }
    }
}

/// Recovery's acts send nothing.
pub proof fn lemma_flights_rec(h: Seq<Ev>, a: Seq<Act>, ys: Seq<Act>)
    requires
        forall|m: int| 0 <= m < ys.len() ==> is_rec(#[trigger] ys[m]),
    ensures
        flights(h, a + ys) == flights(h, a),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert forall|m: int| 0 <= m < zs.len() implies is_rec(#[trigger] zs[m]) by {
            assert(zs[m] == ys[m]);
        }
        lemma_flights_rec(h, a, zs);
        assert((a + ys).drop_last() =~= a + zs);
        assert((a + ys).last() == ys[ys.len() - 1]);
    }
}

/// `d` was detected: each once, none decided before.
pub open spec fn news_all(h: Seq<Ev>, a: Seq<Act>, d: Seq<Fate>) -> bool {
    &&& forall|m: int| 0 <= m < d.len() ==> ({
        let k = space_kind((#[trigger] d[m]).space);
        flew(h, a, k, d[m].r.pn) && !decided(a, k, d[m].r.pn)
    })
    &&& forall|m: int, n: int| 0 <= m < n < d.len() ==> (#[trigger] d[m]).space == (#[trigger] d[n]).space && d[m].r.pn != d[n].r.pn
}

pub open spec fn among(d: Seq<Fate>, n: int, k: PacketKind, pn: u64) -> bool {
    exists|m: int| 0 <= m < n && space_kind((#[trigger] d[m]).space) == k && d[m].r.pn == pn
}

pub open spec fn verdicts(d: Seq<Fate>, est: Map<PathId, SpecPathRtt>, mad: u64, n: int) -> Seq<Act> {
    Seq::new(n as nat, |m: int| verdict(d[m], est, mad))
}

/// The verdicts on the first `n` of them.
#[verifier::spinoff_prover]
proof fn lemma_verdicts(h: Seq<Ev>, a: Seq<Act>, d: Seq<Fate>, est: Map<PathId, SpecPathRtt>, mad: u64, n: int)
    requires
        all_judged(h, a),
        news_all(h, a, d),
        0 <= n <= d.len(),
    ensures
        all_judged(h, a + verdicts(d, est, mad, n)),
        forall|k: PacketKind, pn: u64| #[trigger] decided(a + verdicts(d, est, mad, n), k, pn) == (decided(a, k, pn) || among(d, n, k, pn)),
        forall|k: PacketKind, pn: u64| #[trigger] is_counted(a + verdicts(d, est, mad, n), k, pn) == is_counted(a, k, pn),
        forall|k: PacketKind, pn: u64| #[trigger] is_acked(a, k, pn) ==> is_acked(a + verdicts(d, est, mad, n), k, pn),
        forall|m: int| 0 <= m < n && !(#[trigger] d[m]).lost ==> is_acked(a + verdicts(d, est, mad, n), space_kind(d[m].space), d[m].r.pn),
        forall|k: PacketKind, pn: u64| #[trigger] is_acked(a + verdicts(d, est, mad, n), k, pn) ==> is_acked(a, k, pn) || exists|m: int|
            0 <= m < n && !(#[trigger] d[m]).lost && space_kind(d[m].space) == k && d[m].r.pn == pn,
    decreases n,
{
    if n == 0 {
        assert(a + verdicts(d, est, mad, n) =~= a);
    } else {
        lemma_verdicts(h, a, d, est, mad, n - 1);
        let (b, x, f) = (a + verdicts(d, est, mad, n - 1), verdict(d[n - 1], est, mad), d[n - 1]);
        let k0 = space_kind(f.space);
        assert(a + verdicts(d, est, mad, n) =~= b.push(x));
        lemma_one_more(b, x);
        assert(judged(h, b, x)) by {
            assert(!among(d, n - 1, k0, f.r.pn)) by {
                if among(d, n - 1, k0, f.r.pn) {
                    let m = choose|m: int| 0 <= m < n - 1 && space_kind((#[trigger] d[m]).space) == k0 && d[m].r.pn == f.r.pn;
                    assert(d[m].space == d[n - 1].space);
                }
            }
            assert(!decided(b, k0, f.r.pn));
            assert forall|m: int| 0 <= m < verdicts(d, est, mad, n - 1).len() implies is_rec(#[trigger] verdicts(d, est, mad, n - 1)[m]) by {}
            lemma_flights_rec(h, a, verdicts(d, est, mad, n - 1));
            assert(flew(h, a, k0, f.r.pn));
        }
        lemma_judged_push(h, b, x);
        assert forall|k: PacketKind, pn: u64| #[trigger] decided(a + verdicts(d, est, mad, n), k, pn) == (decided(a, k, pn) || among(d, n, k, pn)) by {
            assert(decided(b.push(x), k, pn) == (decided(b, k, pn) || decides(x, k, pn)));
            assert(among(d, n, k, pn) == (among(d, n - 1, k, pn) || (k == k0 && pn == f.r.pn))) by {
                if among(d, n - 1, k, pn) {
                    let m = choose|m: int| 0 <= m < n - 1 && space_kind((#[trigger] d[m]).space) == k && d[m].r.pn == pn;
                    assert(space_kind(d[m].space) == k);
                }
                if k == k0 && pn == f.r.pn {
                    assert(space_kind(d[n - 1].space) == k);
                }
            }
        }
        assert forall|k: PacketKind, pn: u64| #[trigger] is_counted(a + verdicts(d, est, mad, n), k, pn) == is_counted(a, k, pn) by {
            assert(is_counted(b.push(x), k, pn) == is_counted(b, k, pn));
        }
        assert forall|k: PacketKind, pn: u64| #[trigger] is_acked(a, k, pn) implies is_acked(a + verdicts(d, est, mad, n), k, pn) by {
            assert(is_acked(b, k, pn));
            assert(is_acked(b.push(x), k, pn));
        }
        assert forall|m: int| 0 <= m < n && !(#[trigger] d[m]).lost implies is_acked(a + verdicts(d, est, mad, n), space_kind(d[m].space), d[m].r.pn) by {
            assert(is_acked(b.push(x), space_kind(d[m].space), d[m].r.pn));
        }
        assert forall|k: PacketKind, pn: u64| #[trigger] is_acked(a + verdicts(d, est, mad, n), k, pn) implies is_acked(a, k, pn) || exists|m: int|
            0 <= m < n && !(#[trigger] d[m]).lost && space_kind(d[m].space) == k && d[m].r.pn == pn by {
            assert(is_acked(b.push(x), k, pn) == (is_acked(b, k, pn) || x == (Act::Acked { k, pn })));
            if !is_acked(b, k, pn) {
                assert(!d[n - 1].lost && space_kind(d[n - 1].space) == k && d[n - 1].r.pn == pn);
            }
        }
    }
}

// =====================================================================================================================
// One step
// =====================================================================================================================

/// Every packet sent in the first `i` steps left in the acts `a`; all that left in them is `fs`.
pub open spec fn sent_by(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, fs: Seq<Flown>, addrs: Map<PathId, Addr>) -> bool {
    &&& tied(sents(r.steps), fs, addrs)
    &&& flights(h, a).is_prefix_of(fs)
    &&& sents(r.steps.take(i)).len() <= flights(h, a).len()
}

pub(crate) proof fn lemma_flew(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, fs: Seq<Flown>, addrs: Map<PathId, Addr>, k: PacketKind, pn: u64)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
        sent_by(h, a, r, i, fs, addrs),
        holds(r.at(i).fl[sp(k)], pn),
    ensures
        flew(h, a, k, pn),
{
    let x = lemma_flying_sent(r, i, k, pn);
    reveal(tied);
    assert(recorded(sents(r.steps)[x], fs[x], addrs));
    assert(flights(h, a)[x] == fs[x]);
    assert(sents(r.steps)[x].1.ack_eliciting);
}

/// The packet that a step takes is of one of the three spaces.
proof fn lemma_front_space(r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        pumps(r.at(i), r.steps[i].act).len() > 0,
    ensures
        pumps(r.at(i), r.steps[i].act)[0].space < 3,
{
    lemma_fit(r, i);
    assert(r.at(i).v.backlog[0].space < 3);
}

/// A packet detected as not lost is one the step acknowledged.
proof fn lemma_detect_acked(r: LdRun, i: int, y: int)
    requires
        0 <= i < r.steps.len(),
        picks(r.at(i), r.steps[i].act) matches Some((k, m, n)) ==> 0 <= m <= n <= r.at(i).fl[sp(k)].len(),
        0 <= y < detects(r.at(i), r.steps[i].act).len(),
        !detects(r.at(i), r.steps[i].act)[y].lost,
    ensures
        ({
            let f = detects(r.at(i), r.steps[i].act)[y];
            ack_stepped(r, i + 1, space_kind(f.space), f.r.pn)
        }),
{
    let (s, act) = (r.at(i), r.steps[i].act);
    let f = detects(s, act)[y];
    if let LdAct::Acked { k, i: m, j: n, .. } = act {
        assert(space_kind(sp(k) as nat) == k);
        assert(f.r == s.fl[sp(k)][m + y]);
        assert(acked_at_step(r, i, m + y, k, f.r.pn));
    }
}

/// Step `i`.
#[verifier::spinoff_prover]
pub proof fn lemma_judged_step(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, fs: Seq<Flown>, m: Map<PathId, Addr>, addrs: Map<PathId, Addr>)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        sent_by(h, a, r, i, fs, m),
        all_judged(h, a),
        agrees(a, r, i),
    ensures
        ({
            let b = a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, addrs);
            all_judged(h, b) && agrees(b, r, i + 1)
        }),
{
    let (s, act, t) = (r.at(i), r.steps[i].act, r.at(i + 1));
    let (ys, d, p) = (step_acts(s, act, t, addrs), detects(s, act), pumps(s, act));
    let (w, w2) = (waiting(s.v.backlog), waiting(t.v.backlog));
    lemma_at(r, i);
    lemma_shaped(r, i);
    lemma_picks(s, act, t);
    lemma_step_is(s, act, t, addrs);
    lemma_fate_step(r, i);
    if d.len() > 0 {
        assert(news_all(h, a, d)) by {
            assert forall|x: int| 0 <= x < d.len() implies ({
                let k = space_kind((#[trigger] d[x]).space);
                flew(h, a, k, d[x].r.pn) && !decided(a, k, d[x].r.pn)
            }) by {
                let k = space_kind(d[x].space);
                assert(sp(k) == d[x].space);
                lemma_flew(h, a, r, i, fs, m, k, d[x].r.pn);
                reveal(agrees);
            }
        }
        lemma_verdicts(h, a, d, s.v.rtt, act_mad(act), d.len() as int);
        assert(ys =~= verdicts(d, s.v.rtt, act_mad(act), d.len() as int));
        assert(w2 =~= w + d);
        assert forall|k: PacketKind, pn: u64| #[trigger] is_acked(a + ys, k, pn) implies is_acked(a, k, pn) || ack_stepped(r, i + 1, k, pn) by {
            if !is_acked(a, k, pn) {
                let y = choose|y: int| 0 <= y < d.len() && !(#[trigger] d[y]).lost && space_kind(d[y].space) == k && d[y].r.pn == pn;
                lemma_detect_acked(r, i, y);
            }
        }
        lemma_agrees_detect(a, a + ys, r, i, d);
    } else if p.len() > 0 && due(s.v, p[0]) {
        lemma_front_space(r, i);
        assert(w =~= seq![p[0]] + w2);
        let (x, zs) = (ys[0], ys.skip(1));
        lemma_one_more(a, x);
        assert(waits(a, p[0])) by {
            assert(w[0] == p[0]);
            lemma_waits(a, r, i, 0);
        }
        lemma_judged_push(h, a, x);
        assert forall|n: int| 0 <= n < zs.len() implies idle_act(#[trigger] zs[n]) by {
            assert(zs[n] == ys[n + 1]);
        }
        lemma_idle_acts(h, a.push(x), zs);
        assert(a + ys =~= a.push(x) + zs);
        lemma_agrees_pump(a, a.push(x), r, i, p[0]);
        lemma_agrees_as(a.push(x), a + ys, r, i + 1);
    } else {
        lemma_idle_acts(h, a, ys);
        lemma_agrees_idle(a, r, i);
        lemma_agrees_as(a, a + ys, r, i + 1);
    }
}

/// What the same first steps acknowledged.
pub proof fn lemma_stepped_as(o: LdRun, r: LdRun, i: int)
    requires
        0 <= i <= o.steps.len(),
        i <= r.steps.len(),
        r.first == o.first,
        r.steps.take(i) == o.steps.take(i),
    ensures
        forall|k: PacketKind, pn: u64| #[trigger] ack_stepped(o, i, k, pn) ==> ack_stepped(r, i, k, pn),
{
    assert forall|k: PacketKind, pn: u64| #[trigger] ack_stepped(o, i, k, pn) implies ack_stepped(r, i, k, pn) by {
        let (t, x) = choose|t: int, x: int| 0 <= t < i && #[trigger] acked_at_step(o, t, x, k, pn);
        assert(r.steps[t] == r.steps.take(i)[t] && o.steps[t] == o.steps.take(i)[t]);
        if t > 0 {
            assert(r.steps[t - 1] == r.steps.take(i)[t - 1] && o.steps[t - 1] == o.steps.take(i)[t - 1]);
            assert(r.at(t) == r.steps[t - 1].to && o.at(t) == o.steps[t - 1].to);
        } else {
            assert(t == 0 && r.at(t) == quic::api_spec::ld_run::ld_init(r.first) && o.at(t) == quic::api_spec::ld_run::ld_init(o.first));
        }
        assert(r.at(t) == o.at(t));
        assert(acked_at_step(r, t, x, k, pn));
    }
}

/// A step that adds no acknowledgment.
proof fn lemma_acks_on(a: Seq<Act>, b: Seq<Act>, r: LdRun, i: int)
    requires
        agrees(a, r, i),
        forall|k: PacketKind, pn: u64| #[trigger] is_acked(a, k, pn) == is_acked(b, k, pn),
    ensures
        forall|k: PacketKind, pn: u64| #[trigger] is_acked(b, k, pn) ==> ack_stepped(r, i + 1, k, pn),
{
    reveal(agrees);
    assert forall|k: PacketKind, pn: u64| #[trigger] is_acked(b, k, pn) implies ack_stepped(r, i + 1, k, pn) by {
        assert(is_acked(a, k, pn));
        let (t, x) = choose|t: int, x: int| 0 <= t < i && #[trigger] acked_at_step(r, t, x, k, pn);
        assert(acked_at_step(r, t, x, k, pn));
    }
}

/// What is decided after a step is not in flight, and stays spent.
proof fn lemma_still_spent(a: Seq<Act>, b: Seq<Act>, r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        agrees(a, r, i),
        forall|k: PacketKind, pn: u64| #[trigger] decided(b, k, pn) ==> decided(a, k, pn) || holds(r.at(i).fl[sp(k)], pn) && !holds(
            r.at(i + 1).fl[sp(k)],
            pn,
        ),
    ensures
        forall|k: PacketKind, pn: u64| #[trigger] decided(b, k, pn) ==> spent(r, i + 1, k, pn) && !holds(r.at(i + 1).fl[sp(k)], pn),
{
    reveal(agrees);
    assert forall|k: PacketKind, pn: u64| #[trigger] decided(b, k, pn) implies spent(r, i + 1, k, pn) && !holds(r.at(i + 1).fl[sp(k)], pn) by {
        if decided(a, k, pn) {
            if holds(r.at(i + 1).fl[sp(k)], pn) {
                lemma_flight_step(r, i, k, pn);
            }
        } else {
            lemma_flight(r, i, k);
        }
        lemma_spent(r, i, i + 1, k, pn);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_agrees_detect(a: Seq<Act>, b: Seq<Act>, r: LdRun, i: int, d: Seq<Fate>)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        agrees(a, r, i),
        d == detects(r.at(i), r.steps[i].act),
        pumps(r.at(i), r.steps[i].act).len() == 0,
        waiting(r.at(i + 1).v.backlog) == waiting(r.at(i).v.backlog) + d,
        detects_flying(r.at(i), r.steps[i].act, r.at(i + 1)),
        live_kept(r.at(i), r.at(i + 1)),
        forall|k: PacketKind, pn: u64| #[trigger] decided(b, k, pn) == (decided(a, k, pn) || among(d, d.len() as int, k, pn)),
        forall|k: PacketKind, pn: u64| #[trigger] is_counted(b, k, pn) == is_counted(a, k, pn),
        forall|k: PacketKind, pn: u64| #[trigger] is_acked(a, k, pn) ==> is_acked(b, k, pn),
        forall|m: int| 0 <= m < d.len() && !(#[trigger] d[m]).lost ==> is_acked(b, space_kind(d[m].space), d[m].r.pn),
        forall|k: PacketKind, pn: u64| #[trigger] is_acked(b, k, pn) ==> is_acked(a, k, pn) || ack_stepped(r, i + 1, k, pn),
    ensures
        agrees(b, r, i + 1),
{
    let (s, t) = (r.at(i), r.at(i + 1));
    assert(forall|k: PacketKind, pn: u64| #[trigger] is_counted(a, k, pn) ==> decided(a, k, pn)) by {
        reveal(agrees);
    }
    let (w, w2) = (waiting(s.v.backlog), waiting(t.v.backlog));
    assert forall|k: PacketKind, pn: u64| #[trigger] decided(b, k, pn) implies decided(a, k, pn) || holds(s.fl[sp(k)], pn) && !holds(t.fl[sp(k)], pn) by {
        if among(d, d.len() as int, k, pn) {
            let m = choose|m: int| 0 <= m < d.len() && space_kind((#[trigger] d[m]).space) == k && d[m].r.pn == pn;
            assert(sp(k) == d[m].space);
        }
    }
    lemma_still_spent(a, b, r, i);
    assert forall|m: int| 0 <= m < d.len() implies !decided(a, space_kind(d[m].space), (#[trigger] d[m]).r.pn) by {
        reveal(agrees);
        assert(sp(space_kind(d[m].space)) == d[m].space);
    }
    assert forall|n: int| 0 <= n < w2.len() && due(t.v, w2[n]) implies waits(b, #[trigger] w2[n]) by {
        if n < w.len() {
            assert(w2[n] == w[n]);
            lemma_waits(a, r, i, n);
        } else {
            let m = n - w.len();
            assert(w2[n] == d[m]);
            assert(among(d, d.len() as int, space_kind(d[m].space), d[m].r.pn));
        }
    }
    assert forall|m: int, n: int| 0 <= m < n < w2.len() && due(t.v, w2[m]) && due(t.v, w2[n]) implies apart(#[trigger] w2[m], #[trigger] w2[n]) by {
        if n < w.len() {
            assert(w2[m] == w[m] && w2[n] == w[n]);
            lemma_waits_apart(a, r, i, m, n);
        } else if m < w.len() {
            assert(w2[m] == w[m] && w2[n] == d[n - w.len()]);
            lemma_waits(a, r, i, m);
        } else {
            assert(w2[m] == d[m - w.len()] && w2[n] == d[n - w.len()]);
        }
    }
    assert forall|m: int| 0 <= m < d.len() implies decided(b, space_kind((#[trigger] d[m]).space), d[m].r.pn) by {
        assert(among(d, d.len() as int, space_kind(d[m].space), d[m].r.pn));
    }
    lemma_there_step(a, b, r, i);
    lemma_queued_step(a, b, r, i);
    reveal(agrees);
}

/// The controller took the oldest that waited, `f`.
proof fn lemma_agrees_pump(a: Seq<Act>, b: Seq<Act>, r: LdRun, i: int, f: Fate)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        agrees(a, r, i),
        due(r.at(i).v, f),
        f.space < 3,
        detects(r.at(i), r.steps[i].act).len() == 0,
        pumps(r.at(i), r.steps[i].act).len() == 1 && pumps(r.at(i), r.steps[i].act)[0] == f,
        waiting(r.at(i).v.backlog) == seq![f] + waiting(r.at(i + 1).v.backlog),
        live_kept(r.at(i), r.at(i + 1)),
        forall|k: PacketKind, pn: u64| #[trigger] decided(b, k, pn) == decided(a, k, pn),
        forall|k: PacketKind, pn: u64| #[trigger] is_counted(b, k, pn) == (is_counted(a, k, pn) || k == space_kind(f.space) && pn == f.r.pn),
        forall|k: PacketKind, pn: u64| #[trigger] is_acked(a, k, pn) == is_acked(b, k, pn),
    ensures
        agrees(b, r, i + 1),
{
    let (s, t) = (r.at(i), r.at(i + 1));
    let (w, w2) = (waiting(s.v.backlog), waiting(t.v.backlog));
    lemma_acks_on(a, b, r, i);
    lemma_still_spent(a, b, r, i);
    assert(w[0] == f);
    assert forall|n: int| 0 <= n < w2.len() && due(t.v, w2[n]) implies waits(b, #[trigger] w2[n]) by {
        assert(w2[n] == w[n + 1]);
        lemma_waits(a, r, i, n + 1);
        lemma_waits_apart(a, r, i, 0, n + 1);
    }
    assert forall|m: int, n: int| 0 <= m < n < w2.len() && due(t.v, w2[m]) && due(t.v, w2[n]) implies apart(#[trigger] w2[m], #[trigger] w2[n]) by {
        assert(w2[m] == w[m + 1] && w2[n] == w[n + 1]);
        lemma_waits_apart(a, r, i, m + 1, n + 1);
    }
    lemma_there_step(a, b, r, i);
    lemma_queued_step(a, b, r, i);
    reveal(agrees);
}

/// A step that detects nothing and hands the controller nothing.
#[verifier::spinoff_prover]
proof fn lemma_agrees_idle(a: Seq<Act>, r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        agrees(a, r, i),
        detects(r.at(i), r.steps[i].act).len() == 0,
        pumps(r.at(i), r.steps[i].act).len() <= 1,
        pumps(r.at(i), r.steps[i].act).len() > 0 ==> !due(r.at(i).v, pumps(r.at(i), r.steps[i].act)[0]),
        waiting(r.at(i).v.backlog) + detects(r.at(i), r.steps[i].act) == pumps(r.at(i), r.steps[i].act) + waiting(r.at(i + 1).v.backlog),
        live_kept(r.at(i), r.at(i + 1)),
    ensures
        agrees(a, r, i + 1),
{
    let (s, t) = (r.at(i), r.at(i + 1));
    let (w, w2, p) = (waiting(s.v.backlog), waiting(t.v.backlog), pumps(s, r.steps[i].act));
    lemma_still_spent(a, a, r, i);
    let c = p.len() as int;
    assert(w =~= p + w2);
    lemma_acks_on(a, a, r, i);
    assert forall|n: int| 0 <= n < w2.len() && due(t.v, w2[n]) implies waits(a, #[trigger] w2[n]) by {
        assert(w2[n] == w[n + c]);
        lemma_waits(a, r, i, n + c);
    }
    assert forall|m: int, n: int| 0 <= m < n < w2.len() && due(t.v, w2[m]) && due(t.v, w2[n]) implies apart(#[trigger] w2[m], #[trigger] w2[n]) by {
        assert(w2[m] == w[m + c] && w2[n] == w[n + c]);
        lemma_waits_apart(a, r, i, m + c, n + c);
    }
    lemma_there_step(a, a, r, i);
    lemma_queued_step(a, a, r, i);
    reveal(agrees);
}

} // verus!
