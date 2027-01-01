//! What persistent congestion the acts of a life show was counted (`master::persistent_seen`, `persisted`; RFC 9002 §7.6), of the whole lives of a run
//! whose client stays: the converse of `home_lasting.rs`. Losses with only losses between are of one step (`lotted`, from `ld_lots::theorem_lots`), so
//! of one batch of the controller's; what a batch's floor is of, the acts acknowledged (`stamps`); and once two packets of it were judged, they wait
//! in the batch begun until its last packet is taken, which counts them (`judged_all`, from `ld_judged::theorem_judged`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::home::*;
use crate::flags::*;
use crate::home_ack::*;
use crate::home_cc::*;
use crate::home_lasting::*;
use crate::home_run::lemma_time_rec;
use crate::master::*;
use crate::recs::{flights, flown, recorded, tied, Flown};
use crate::strip::is_rec;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::pc_due;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_aloft::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_anew::lemma_queue_moves;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::lemma_fit;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fence::{acked, acks_at, lemma_queue_from, pushed, same_batch};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_floor::lemma_newly_at;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fold::takes;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_gone::{given_up, lemma_gone_range};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_judged::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_lots::{all_of, lemma_batch_whole, lemma_first_kept, lemma_kept_from, speaks, takes_live, theorem_lots};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_order::lemma_sents_rise;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::{homed, lemma_homed, lemma_unreset, unreset};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_persist::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_rtt::{declares, lemma_sents_eliciting};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{evict_n, ld_ok, newly, paid, sents, timed_anew};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_thm::*;
use quic::api_spec::conn_api::{SpecPathRtt, SpecRecBatch, SpecRecord, SpecRecovery};
use quic::datagram::PathId;
use quic::payload::PacketKind;

verus! {

// =====================================================================================================================
// Losses with only losses between are of one step
// =====================================================================================================================

/// The step takes a packet whose batch is judged at its end: one of a space in use, or a lost one that `pc_due` allows.
pub open spec fn takes_judged(a: LdState, act: LdAct) -> bool {
    takes_live(a, act) || (takes(a, act).len() > 0 && a.v.backlog[0].lost && pc_due(a.v, a.v.backlog[0]))
}

/// Step `u` lost packet `pn` of `k`.
pub open spec fn lost_by_step(r: LdRun, u: int, k: PacketKind, pn: u64) -> bool {
    exists|y: int| #[trigger] loses_at(r, u, k, y) && r.at(u).fl[sp(k)][y].pn == pn
}

pub open spec fn all_lost(a: Seq<Act>, m: int, n: int) -> bool {
    forall|i: int| m <= i < n ==> (#[trigger] a[i]) is Lost
}

/// No step after `u` and before `i` acknowledged a packet or had the controller take one, and each loss pass from `u` on was at `t`.
pub open spec fn still_from(r: LdRun, u: int, i: int, t: u64) -> bool {
    &&& forall|w: int| u < w < i ==> !#[trigger] speaks(r, w)
    &&& forall|w: int| u <= w < i ==> ((#[trigger] r.steps[w]).act matches LdAct::Lost { now, .. } ==> now == t)
}

/// Each loss of the acts' last run of them is of a step after which nothing else came.
pub open spec fn trails(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int) -> bool {
    forall|m: int| 0 <= m < a.len() && (#[trigger] a[m]) is Lost && all_lost(a, m, a.len() as int) ==> exists|u: int| 0 <= u < i && #[trigger] lost_by_step(
        r, u, a[m]->Lost_k, a[m]->Lost_pn) && still_from(r, u, i, time_of(h, a))
}

/// Two losses of one space with only losses between are of one step.
pub open spec fn lots(a: Seq<Act>, r: LdRun, i: int) -> bool {
    forall|m: int, n: int| 0 <= m <= n < a.len() && (#[trigger] a[m]) is Lost && (#[trigger] a[n]) is Lost && all_lost(a, m, n + 1) && a[m]->Lost_k == a[n]->Lost_k
        ==> exists|u: int| 0 <= u < i && #[trigger] lost_by_step(r, u, a[m]->Lost_k, a[m]->Lost_pn) && lost_by_step(r, u, a[n]->Lost_k, a[n]->Lost_pn)
}

#[verifier::opaque]
pub open spec fn lotted(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int) -> bool {
    trails(h, a, r, i) && lots(a, r, i)
}

/// A loss pass, and the backoff's reset for an ACK frame, are at the time `t`.
pub open spec fn on_time(act: LdAct, t: u64) -> bool {
    &&& act matches LdAct::Lost { now, .. } ==> now == t
    &&& act matches LdAct::Newly { now, .. } ==> now == t
}

/// A step that acknowledges a packet in flight, or takes one of a space in use, has an act.
proof fn lemma_spoken(r: LdRun, i: int, m: Map<PathId, Addr>)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        speaks(r, i),
    ensures
        step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m).len() > 0,
        !(r.steps[i].act is Lost) && !(r.steps[i].act is Evicted),
{
    if takes_judged(r.at(i), r.steps[i].act) {
        lemma_taken_act(r.at(i), r.steps[i].act, r.steps[i].to, m);
    }
}

/// The loss acts of step `i`.
proof fn lemma_step_loses(r: LdRun, i: int, m: Map<PathId, Addr>, e: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        0 <= e < step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m).len(),
        step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m)[e] is Lost,
    ensures
        r.steps[i].act is Lost || r.steps[i].act is Evicted,
        ({
            let y = step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m)[e];
            lost_by_step(r, i, y->Lost_k, y->Lost_pn)
        }),
{
    lemma_only_lost(r.at(i), r.steps[i].act, r.steps[i].to, m, e);
    lemma_at(r, i);
    lemma_shaped(r, i);
    let k = if r.steps[i].act is Lost { r.steps[i].act->Lost_k } else { r.steps[i].act->Evicted_k };
    assert(loses_at(r, i, k, quic::api_spec::ld_run::lot_lo(r.steps[i].act) + e));
}

#[verifier::spinoff_prover]
pub proof fn lemma_lotted_step(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>)
    requires
        ld_ok(r),
        timed_anew(r, 0),
        paid(r, 0),
        0 <= i < r.steps.len(),
        a.len() > 0,
        lotted(h, a, r, i),
        on_time(r.steps[i].act, time_of(h, a)),
    ensures
        lotted(h, a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m), r, i + 1),
{
    hide(speaks);
    hide(step_acts);
    reveal(lotted);
    let ys = step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m);
    let b = a + ys;
    let t = time_of(h, a);
    lemma_step_rec(r.at(i), r.steps[i].act, r.steps[i].to, m);
    lemma_time_rec(h, a, ys);
    assert(speaks(r, i) ==> ys.len() > 0 && !(r.steps[i].act is Lost) && !(r.steps[i].act is Evicted)) by {
        if speaks(r, i) {
            lemma_spoken(r, i, m);
        }
    }
    assert forall|n: int| a.len() <= n < b.len() && (#[trigger] b[n]) is Lost implies lost_by_step(r, i, b[n]->Lost_k, b[n]->Lost_pn) && (r.steps[i].act is Lost
        || r.steps[i].act is Evicted) by {
        assert(b[n] == ys[n - a.len()]);
        lemma_step_loses(r, i, m, n - a.len());
    }
    // a loss of `a` that only losses follow, to the end of `b`
    assert forall|q: int| 0 <= q < a.len() && (#[trigger] b[q]) is Lost && all_lost(b, q, b.len() as int) implies exists|u: int|
        0 <= u < i && #[trigger] lost_by_step(r, u, b[q]->Lost_k, b[q]->Lost_pn) && still_from(r, u, i + 1, t) by {
        assert(a[q] == b[q]);
        assert(all_lost(a, q, a.len() as int)) by {
            assert forall|j: int| q <= j < a.len() implies (#[trigger] a[j]) is Lost by {
                assert(b[j] == a[j]);
            }
        }
        let u = choose|u: int| 0 <= u < i && #[trigger] lost_by_step(r, u, a[q]->Lost_k, a[q]->Lost_pn) && still_from(r, u, i, t);
        if ys.len() > 0 {
            assert(b[b.len() - 1] is Lost);
        }
        assert(!speaks(r, i));
        assert(still_from(r, u, i + 1, t));
    }
    assert(trails(h, b, r, i + 1)) by {
        assert forall|q: int| 0 <= q < b.len() && (#[trigger] b[q]) is Lost && all_lost(b, q, b.len() as int) implies exists|u: int|
            0 <= u < i + 1 && #[trigger] lost_by_step(r, u, b[q]->Lost_k, b[q]->Lost_pn) && still_from(r, u, i + 1, t) by {
            if q >= a.len() {
                assert(lost_by_step(r, i, b[q]->Lost_k, b[q]->Lost_pn) && still_from(r, i, i + 1, t));
            }
        }
    }
    assert forall|p: int, q: int| 0 <= p <= q < b.len() && (#[trigger] b[p]) is Lost && (#[trigger] b[q]) is Lost && all_lost(b, p, q + 1) && b[p]->Lost_k == b[q]->Lost_k
        implies exists|u: int| 0 <= u < i + 1 && #[trigger] lost_by_step(r, u, b[p]->Lost_k, b[p]->Lost_pn) && lost_by_step(r, u, b[q]->Lost_k, b[q]->Lost_pn) by {
        if q < a.len() {
            assert(a[p] == b[p] && a[q] == b[q]);
            assert(all_lost(a, p, q + 1)) by {
                assert forall|j: int| p <= j < q + 1 implies (#[trigger] a[j]) is Lost by {
                    assert(b[j] == a[j]);
                }
            }
            let u = choose|u: int| 0 <= u < i && #[trigger] lost_by_step(r, u, a[p]->Lost_k, a[p]->Lost_pn) && lost_by_step(r, u, a[q]->Lost_k, a[q]->Lost_pn);
            assert(lost_by_step(r, u, b[p]->Lost_k, b[p]->Lost_pn));
        } else if p >= a.len() {
            assert(lost_by_step(r, i, b[p]->Lost_k, b[p]->Lost_pn));
        } else {
            assert(a[p] == b[p]);
            assert(all_lost(a, p, a.len() as int)) by {
                assert forall|j: int| p <= j < a.len() implies (#[trigger] a[j]) is Lost by {
                    assert(b[j] == a[j]);
                }
            }
            let k = a[p]->Lost_k;
            let u = choose|u: int| 0 <= u < i && #[trigger] lost_by_step(r, u, k, a[p]->Lost_pn) && still_from(r, u, i, t);
            assert(lost_by_step(r, i, k, b[q]->Lost_pn));
            let y = choose|y: int| #[trigger] loses_at(r, u, k, y) && r.at(u).fl[sp(k)][y].pn == a[p]->Lost_pn;
            let z = choose|z: int| #[trigger] loses_at(r, i, k, z) && r.at(i).fl[sp(k)][z].pn == b[q]->Lost_pn;
            lemma_kept_from(r, u);
            let w = theorem_lots(r, u, i, k, y, z, t);
            assert(false);
        }
    }
}

/// Acts that lose nothing.
pub proof fn lemma_lotted_more(h: Seq<Ev>, a: Seq<Act>, ys: Seq<Act>, r: LdRun, i: int)
    requires
        lotted(h, a, r, i),
        forall|n: int| 0 <= n < ys.len() ==> !((#[trigger] ys[n]) is Lost),
    ensures
        lotted(h, a + ys, r, i),
{
    reveal(lotted);
    let b = a + ys;
    if ys.len() == 0 {
        assert(b =~= a);
    } else {
        assert(b[b.len() - 1] == ys[ys.len() - 1]);
        assert forall|p: int, q: int| 0 <= p <= q < b.len() && (#[trigger] b[p]) is Lost && (#[trigger] b[q]) is Lost && all_lost(b, p, q + 1) && b[p]->Lost_k
            == b[q]->Lost_k implies exists|u: int| 0 <= u < i && #[trigger] lost_by_step(r, u, b[p]->Lost_k, b[p]->Lost_pn) && lost_by_step(
            r,
            u,
            b[q]->Lost_k,
            b[q]->Lost_pn,
        ) by {
            if q >= a.len() {
                assert(b[q] == ys[q - a.len()]);
            }
            assert(a[p] == b[p] && a[q] == b[q]);
            assert(all_lost(a, p, q + 1)) by {
                assert forall|j: int| p <= j < q + 1 implies (#[trigger] a[j]) is Lost by {
                    assert(b[j] == a[j]);
                }
            }
        }
    }
}

// =====================================================================================================================
// When a space was last acknowledged
// =====================================================================================================================

/// A packet of `k` was acknowledged at `t` or later.
pub open spec fn acked_since(h: Seq<Ev>, a: Seq<Act>, k: PacketKind, t: u64) -> bool {
    exists|n: int| 0 <= n < a.len() && ((#[trigger] a[n]) matches Act::Acked { k: j, .. } && j == k) && t <= time_of(h, a.take(n))
}

/// A lost batch's floor is before its first record left (`lot_floor`), or a packet of another space was acknowledged at it or
/// later.
pub open spec fn floor_shown(h: Seq<Ev>, a: Seq<Act>, b: SpecRecBatch) -> bool {
    b.lost && b.records.len() > 1 && b.floor > 0 ==> b.floor < b.records[0].time || exists|j: PacketKind| sp(j) != b.space
        && #[trigger] acked_since(h, a, j, b.floor)
}

#[verifier::opaque]
pub open spec fn stamps(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int) -> bool {
    &&& forall|k: PacketKind| (#[trigger] r.at(i).v.acked_at[sp(k)]) > 0 ==> acked_since(h, a, k, r.at(i).v.acked_at[sp(k)])
    &&& forall|k: PacketKind| #[trigger] newly(r.steps.take(i), k) ==> acked_since(h, a, k, time_of(h, a))
    &&& forall|c: int| 0 <= c < r.at(i).v.backlog.len() ==> floor_shown(h, a, #[trigger] r.at(i).v.backlog[c])
    &&& forall|c: int| 0 <= c < r.at(i).v.backlog.len() ==> flags_early(a, #[trigger] r.at(i).v.backlog[c])
}

proof fn lemma_since_more(h: Seq<Ev>, a: Seq<Act>, ys: Seq<Act>, k: PacketKind, t: u64)
    requires
        acked_since(h, a, k, t),
    ensures
        acked_since(h, a + ys, k, t),
{
    let n = choose|n: int| 0 <= n < a.len() && ((#[trigger] a[n]) matches Act::Acked { k: j, .. } && j == k) && t <= time_of(h, a.take(n));
    assert((a + ys)[n] == a[n]);
    assert((a + ys).take(n) =~= a.take(n));
}

/// What a step does to the times.
#[verifier::spinoff_prover]
pub proof fn lemma_acked_at_step(a: LdState, act: LdAct, b: LdState, k: PacketKind)
    requires
        quic::api_spec::ld_run::ld_step(a, act, b),
        rec_inv(a.v),
    ensures
        b.v.acked_at[sp(k)] == if act matches LdAct::Newly { k: j, now } && j == k {
            max64(a.v.acked_at[sp(k)], act->Newly_now)
        } else {
            a.v.acked_at[sp(k)]
        },
{
    hide(cc_on_lost);
    hide(cc_on_acked);
}

#[verifier::spinoff_prover]
pub proof fn lemma_stamps_step(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        a.len() > 0,
        stamps(h, a, r, i),
        on_time(r.steps[i].act, time_of(h, a)),
        linked(a, r, i),
        crate::home_judged::heard_to(a, r, i),
    ensures
        stamps(h, a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m), r, i + 1),
{
    hide(cc_on_lost);
    hide(cc_on_acked);
    hide(rec_inv);
    hide(quic::api_spec::ld_run::ld_step);
    reveal(stamps);
    let (s, act, z) = (r.at(i), r.steps[i].act, r.at(i + 1));
    let ys = step_acts(s, act, r.steps[i].to, m);
    let b = a + ys;
    let t = time_of(h, a);
    lemma_step_rec(s, act, r.steps[i].to, m);
    lemma_time_rec(h, a, ys);
    lemma_at(r, i);
    lemma_fit(r, i);
    assert forall|k: PacketKind| (#[trigger] z.v.acked_at[sp(k)]) > 0 implies acked_since(h, b, k, z.v.acked_at[sp(k)]) by {
        lemma_acked_at_step(s, act, z, k);
        if s.v.acked_at[sp(k)] > 0 {
            lemma_since_more(h, a, ys, k, s.v.acked_at[sp(k)]);
        }
        if act matches LdAct::Newly { k: j, .. } && j == k {
            assert(newly(r.steps.take(i), k));
            lemma_since_more(h, a, ys, k, t);
        }
    }
    assert forall|k: PacketKind| #[trigger] newly(r.steps.take(i + 1), k) implies acked_since(h, b, k, t) by {
        lemma_newly_at(r, i, k);
        if newly(r.steps.take(i), k) {
            lemma_since_more(h, a, ys, k, t);
        } else {
            let n = a.len() as int;
            assert(sp(act->Acked_k) == sp(k));
            assert(act->Acked_k == k) by {
                match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
            }
            assert(b[n] == ys[0]);
            assert(b.take(n) =~= a);
        }
    }
    lemma_queue_from(s, act, z);
    assert forall|c: int| 0 <= c < z.v.backlog.len() implies flags_early(b, #[trigger] z.v.backlog[c]) by {
        let d = z.v.backlog[c];
        if d.lost {
            if exists|j: int| 0 <= j < s.v.backlog.len() && same_batch(#[trigger] s.v.backlog[j], d) {
                let j = choose|j: int| 0 <= j < s.v.backlog.len() && same_batch(#[trigger] s.v.backlog[j], d);
                assert(flags_early(a, s.v.backlog[j]));
                assert(flags_early(a, d));
            } else {
                assert(pushed(s, act, d));
                let k = if act is Lost { act->Lost_k } else { act->Evicted_k };
                lemma_flags_new(a, r, i, d, k);
            }
            lemma_flags_more(a, ys, d);
        }
    }
    assert forall|c: int| 0 <= c < z.v.backlog.len() implies floor_shown(h, b, #[trigger] z.v.backlog[c]) by {
        let d = z.v.backlog[c];
        if d.lost && d.records.len() > 1 && d.floor > 0 && !(d.floor < d.records[0].time) {
            if exists|j: int| 0 <= j < s.v.backlog.len() && same_batch(#[trigger] s.v.backlog[j], d) {
                let j = choose|j: int| 0 <= j < s.v.backlog.len() && same_batch(#[trigger] s.v.backlog[j], d);
                assert(floor_shown(h, a, s.v.backlog[j]));
                let g = choose|g: PacketKind| sp(g) != d.space && #[trigger] acked_since(h, a, g, d.floor);
                lemma_since_more(h, a, ys, g, d.floor);
            } else {
                assert(pushed(s, act, d));
                assert(act is Lost || act is Evicted);
                let k = if act is Lost { act->Lost_k } else { act->Evicted_k };
                let (e, f) = match k {
                    PacketKind::Initial => (PacketKind::Handshake, PacketKind::OneRtt),
                    PacketKind::Handshake => (PacketKind::Initial, PacketKind::OneRtt),
                    PacketKind::OneRtt => (PacketKind::Initial, PacketKind::Handshake),
                };
                assert(d.floor == max64(s.v.acked_at[sp(e)], s.v.acked_at[sp(f)]));
                let g = if d.floor == s.v.acked_at[sp(e)] { e } else { f };
                assert(d.floor == s.v.acked_at[sp(g)] && sp(g) != d.space);
                lemma_since_more(h, a, ys, g, d.floor);
            }
        }
    }
}

/// Acts that no step gave, at the same time, or while no ACK frame's news waits.
pub proof fn lemma_stamps_more(h: Seq<Ev>, a: Seq<Act>, ys: Seq<Act>, r: LdRun, i: int)
    requires
        stamps(h, a, r, i),
        time_of(h, a + ys) == time_of(h, a) || forall|k: PacketKind| !#[trigger] newly(r.steps.take(i), k),
    ensures
        stamps(h, a + ys, r, i),
{
    reveal(stamps);
    let b = a + ys;
    let s = r.at(i);
    assert forall|k: PacketKind| (#[trigger] s.v.acked_at[sp(k)]) > 0 implies acked_since(h, b, k, s.v.acked_at[sp(k)]) by {
        lemma_since_more(h, a, ys, k, s.v.acked_at[sp(k)]);
    }
    assert forall|k: PacketKind| #[trigger] newly(r.steps.take(i), k) implies acked_since(h, b, k, time_of(h, b)) by {
        lemma_since_more(h, a, ys, k, time_of(h, a));
    }
    assert forall|c: int| 0 <= c < s.v.backlog.len() implies floor_shown(h, b, #[trigger] s.v.backlog[c]) by {
        let d = s.v.backlog[c];
        assert(floor_shown(h, a, d));
        if d.lost && d.records.len() > 1 && d.floor > 0 && !(d.floor < d.records[0].time) {
            let g = choose|g: PacketKind| sp(g) != d.space && #[trigger] acked_since(h, a, g, d.floor);
            lemma_since_more(h, a, ys, g, d.floor);
        }
    }
    assert forall|c: int| 0 <= c < s.v.backlog.len() implies flags_early(b, #[trigger] s.v.backlog[c]) by {
        lemma_flags_more(a, ys, s.v.backlog[c]);
    }
}

} // verus!
