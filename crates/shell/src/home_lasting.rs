//! Persistent congestion is shown when it is counted (`master::lasts_anew`; RFC 9002 §7.6; master clause B7), of the whole lives of a run whose client
//! stays: the acts before a `Persist` acknowledged and lost what its connection's steps did (`linked`), and `ld_persist::theorem_persistent` finds
//! the two packets among the steps (`lemma_shown`), of a batch that no earlier `Persist` had begun (`ld_anew::theorem_batch_unbroken`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::home::*;
use crate::home_ack::*;
use crate::home_cc::*;
use crate::home_end::lemma_transmit_acts;
use crate::home_run::{home_slot, hushed};
use crate::home_run::lemma_heard_home;
use crate::decided::*;
use crate::judged_run::*;
use crate::master::*;
use crate::recs::{flights, flown, recorded, tied, Flown};
use crate::strip::is_rec;
use crate::theorem::*;
use crate::woven::step_acts;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_aloft::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fold::detects;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{acked_step, ld_polled, ld_step, rec_act};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fence::{acked, acks_at};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_floor::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fold::{detected, taken, takes, takes as pumps, theorem_declared_in_order, waiting, Fate};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_anew::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_order::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::{homed, lemma_homed, lemma_unreset, unreset};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_persist::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_rtt::{declares, lemma_rtt_step};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{after_acked, ld_ok, sents};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState, LdStep};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::{carries, elic, flying, on_path, path_alone};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_thm::{lemma_at, lemma_shaped, same_packet, lemma_flight, theorem_detected_once};
use quic::api_spec::conn_api::{SpecPathCc, SpecPathRtt, SpecRecBatch, SpecRecord, SpecRecovery};
use quic::datagram::{PathId, SpecOutPacket};
use quic::payload::PacketKind;
use crate::home_unit::*;
use crate::home_rtt::*;
use crate::home_tally::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::outs::*;
use crate::wrote::*;
use crate::home_fired::*;
use crate::home_log::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_late::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::{calm, lemma_calm_refl};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{clamped, lemma_grew_refl, lemma_grew_trans};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_after::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_gone::given_up;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::{acts_ok, done_at};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_floor::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_gone::gone_told;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_held::log_ext;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_link::initials_early;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::got_pkts;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_ran::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_tls::{ran_ok, tls_fold};
#[cfg(verus_keep_ghost)]
use quictls::qsg::went::*;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::glue::TlsCall;
use quic::route::ConnId;

#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::rx_step;
#[cfg(verus_keep_ghost)]
use crate::home_full::goes_on;

verus! {

// =====================================================================================================================
// What the acts decided, and what the steps did
// =====================================================================================================================

/// What is lost stays so, by the round trip it was lost by.
proof fn lemma_lost_on(a: Seq<Act>, ys: Seq<Act>, k: PacketKind, pn: u64)
    requires
        is_lost(a, k, pn),
    ensures
        is_lost(a + ys, k, pn),
        est_of(a + ys, k, pn) == est_of(a, k, pn),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        lemma_lost_on(a, zs, k, pn);
        assert((a + ys).drop_last() =~= a + zs);
        let n = choose|n: int| 0 <= n < a.len() && ((#[trigger] a[n]) matches Act::Lost { k: k2, pn: p, .. } && k2 == k && p == pn);
        assert((a + ys)[n] == a[n]);
    }
}

/// The first act that loses a packet says by which.
proof fn lemma_lost_first(a: Seq<Act>, ys: Seq<Act>, y: int, k: PacketKind, pn: u64)
    requires
        !is_lost(a, k, pn),
        0 <= y < ys.len(),
        ys[y] matches Act::Lost { k: k2, pn: p, .. } && k2 == k && p == pn,
        forall|e: int| 0 <= e < y ==> !((#[trigger] ys[e]) matches Act::Lost { k: k2, pn: p, .. } && k2 == k && p == pn),
    ensures
        is_lost(a + ys, k, pn),
        est_of(a + ys, k, pn) == ys[y]->Lost_est,
{
    let c = a + ys.take(y);
    let d = c.push(ys[y]);
    assert(!is_lost(c, k, pn)) by {
        if is_lost(c, k, pn) {
            let n = choose|n: int| 0 <= n < c.len() && ((#[trigger] c[n]) matches Act::Lost { k: k2, pn: p, .. } && k2 == k && p == pn);
            if n < a.len() {
                assert(a[n] == c[n]);
            } else {
                assert(c[n] == ys[n - a.len()]);
            }
        }
    }
    assert(d.drop_last() =~= c && d[c.len() as int] == ys[y]);
    assert(is_lost(d, k, pn));
    lemma_lost_on(d, ys.skip(y + 1), k, pn);
    assert(d + ys.skip(y + 1) =~= a + ys);
}

/// Only a loss gives `Lost` acts.
proof fn lemma_only_lost(s: LdState, act: LdAct, t: LdState, m: Map<PathId, Addr>, e: int)
    requires
        0 <= e < step_acts(s, act, t, m).len(),
        step_acts(s, act, t, m)[e] is Lost,
    ensures
        act is Lost || act is Evicted,
{
    if let LdAct::Pump { mad, .. } = act {
        if s.v.backlog.len() > 0 {
            lemma_persist_kind(t.v, s.v.backlog[0], mad, m, s.v.backlog[0].records.len() as int);
        }
    }
}

/// The acts `a` acknowledged what the first `i` steps did, and lost what those did, by the round trips of then.
#[verifier::opaque]
pub open spec fn known(a: Seq<Act>, r: LdRun, i: int) -> bool {
    &&& forall|k: PacketKind, pn: u64| #[trigger] is_acked(a, k, pn) ==> acked(r, i, k).contains(pn)
    &&& forall|u: int, k: PacketKind, y: int| 0 <= u < i && #[trigger] loses_at(r, u, k, y) ==> is_lost(a, k, r.at(u).fl[sp(k)][y].pn) && est_of(
        a,
        k,
        r.at(u).fl[sp(k)][y].pn,
    ) == r.at(u).v.rtt[r.at(u).fl[sp(k)][y].path]
    &&& forall|u: int, k: PacketKind, y: int| 0 <= u < i && #[trigger] acks_at(r, u, k, y) ==> is_acked(a, k, r.at(u).fl[sp(k)][y].pn)
    &&& forall|k: PacketKind, pn: u64| #[trigger] is_lost(a, k, pn) ==> exists|u: int, y: int| 0 <= u < i && #[trigger] loses_at(r, u, k, y) && r.at(u).fl[sp(k)][y].pn == pn
}

/// Packet `y` of those in flight in `k` before step `i`, acknowledged or lost by that step, is so by the step's acts.
#[verifier::spinoff_prover]
proof fn lemma_known_step(a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        known(a, r, i),
    ensures
        known(a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m), r, i + 1),
{
    reveal(known);
    let (s, act, t) = (r.at(i), r.steps[i].act, r.steps[i].to);
    let ys = step_acts(s, act, t, m);
    let b = a + ys;
    lemma_at(r, i);
    lemma_shaped(r, i);
    lemma_picks(s, act, r.at(i + 1));
    assert forall|k: PacketKind, pn: u64| #[trigger] is_acked(b, k, pn) implies acked(r, i + 1, k).contains(pn) by {
        let n = choose|n: int| 0 <= n < b.len() && ((#[trigger] b[n]) matches Act::Acked { k: k2, pn: p, .. } && k2 == k && p == pn);
        if n < a.len() {
            assert(a[n] == b[n]);
            assert(is_acked(a, k, pn));
            assert(acked(r, i, k).contains(pn));
            let (v, x) = choose|v: int, x: int| 0 <= v < i && #[trigger] acks_at(r, v, k, x) && r.at(v).fl[sp(k)][x].pn == pn;
            assert(acks_at(r, v, k, x));
        } else {
            let e = n - a.len();
            assert(b[n] == ys[e]);
            lemma_only_acked(s, act, t, m, e);
            let x = act->Acked_i + e;
            assert(acks_at(r, i, k, x));
        }
    }
    assert forall|u: int, k: PacketKind, y: int| 0 <= u < i + 1 && #[trigger] loses_at(r, u, k, y) implies is_lost(b, k, r.at(u).fl[sp(k)][y].pn) && est_of(
        b,
        k,
        r.at(u).fl[sp(k)][y].pn,
    ) == r.at(u).v.rtt[r.at(u).fl[sp(k)][y].path] by {
        let pn = r.at(u).fl[sp(k)][y].pn;
        if u < i {
            lemma_lost_on(a, ys, k, pn);
        } else {
            let f = s.fl[sp(k)];
            // an eviction takes the second packet in flight, a loss pass a prefix
            let o: int = if act is Evicted { 1 } else { 0 };
            let j = y - o;
            assert(ys[j] == (Act::Lost { k, pn, est: s.v.rtt[f[y].path] }));
            if is_lost(a, k, pn) {
                let (v, x) = choose|v: int, x: int| 0 <= v < i && #[trigger] loses_at(r, v, k, x) && r.at(v).fl[sp(k)][x].pn == pn;
                theorem_detected_once(r, v, i, k, x, y);
            }
            assert forall|e: int| 0 <= e < j implies !((#[trigger] ys[e]) matches Act::Lost { k: k2, pn: p, .. } && k2 == k && p == pn) by {
                assert(ys[e] == (Act::Lost { k, pn: f[e + o].pn, est: s.v.rtt[f[e + o].path] }));
                lemma_flight(r, i, k);
                assert(f[e + o].pn < f[y].pn);
            }
            lemma_lost_first(a, ys, j, k, pn);
        }
    }
    assert forall|k: PacketKind, pn: u64| #[trigger] is_lost(b, k, pn) implies exists|u: int, y: int|
        0 <= u < i + 1 && #[trigger] loses_at(r, u, k, y) && r.at(u).fl[sp(k)][y].pn == pn by {
        let n = choose|n: int| 0 <= n < b.len() && ((#[trigger] b[n]) matches Act::Lost { k: k2, pn: p, .. } && k2 == k && p == pn);
        if n < a.len() {
            assert(a[n] == b[n]);
            assert(is_lost(a, k, pn));
            let (v, x) = choose|v: int, x: int| 0 <= v < i && #[trigger] loses_at(r, v, k, x) && r.at(v).fl[sp(k)][x].pn == pn;
            assert(loses_at(r, v, k, x));
        } else {
            let e = n - a.len();
            assert(b[n] == ys[e]);
            lemma_only_lost(s, act, t, m, e);
            let o: int = if act is Evicted { 1 } else { 0 };
            assert(loses_at(r, i, k, e + o));
        }
    }
    assert forall|u: int, k: PacketKind, y: int| 0 <= u < i + 1 && #[trigger] acks_at(r, u, k, y) implies is_acked(b, k, r.at(u).fl[sp(k)][y].pn) by {
        let pn = r.at(u).fl[sp(k)][y].pn;
        if u < i {
            assert(is_acked(a, k, pn));
            lemma_acked_on(a, ys, k, pn);
        } else {
            let e = y - act->Acked_i;
            assert(b[a.len() + e] == ys[e]);
            assert(ys[e] == (Act::Acked { k, pn }));
        }
    }
}

proof fn lemma_acked_on(a: Seq<Act>, ys: Seq<Act>, k: PacketKind, pn: u64)
    requires
        is_acked(a, k, pn),
    ensures
        is_acked(a + ys, k, pn),
{
    let n = choose|n: int| 0 <= n < a.len() && ((#[trigger] a[n]) matches Act::Acked { k: k2, pn: p, .. } && k2 == k && p == pn);
    assert((a + ys)[n] == a[n]);
}

/// Only an acknowledgement's step gives `Acked` acts.
proof fn lemma_only_acked(s: LdState, act: LdAct, t: LdState, m: Map<PathId, Addr>, e: int)
    requires
        0 <= e < step_acts(s, act, t, m).len(),
        step_acts(s, act, t, m)[e] is Acked,
    ensures
        act is Acked,
{
    if let LdAct::Pump { mad, .. } = act {
        if s.v.backlog.len() > 0 {
            lemma_persist_kind(t.v, s.v.backlog[0], mad, m, s.v.backlog[0].records.len() as int);
        }
    }
}

/// Acts that acknowledge and lose nothing.
pub proof fn lemma_known_more(a: Seq<Act>, ys: Seq<Act>, r: LdRun, i: int)
    requires
        known(a, r, i),
        forall|n: int| 0 <= n < ys.len() ==> !((#[trigger] ys[n]) is Acked) && !(ys[n] is Lost),
    ensures
        known(a + ys, r, i),
{
    reveal(known);
    let b = a + ys;
    assert forall|k: PacketKind, pn: u64| #[trigger] is_acked(b, k, pn) implies acked(r, i, k).contains(pn) by {
        let n = choose|n: int| 0 <= n < b.len() && ((#[trigger] b[n]) matches Act::Acked { k: k2, pn: p, .. } && k2 == k && p == pn);
        if n < a.len() {
            assert(a[n] == b[n]);
        } else {
            assert(b[n] == ys[n - a.len()]);
        }
        assert(is_acked(a, k, pn));
    }
    assert forall|u: int, k: PacketKind, y: int| 0 <= u < i && #[trigger] loses_at(r, u, k, y) implies is_lost(b, k, r.at(u).fl[sp(k)][y].pn) && est_of(
        b,
        k,
        r.at(u).fl[sp(k)][y].pn,
    ) == r.at(u).v.rtt[r.at(u).fl[sp(k)][y].path] by {
        lemma_lost_on(a, ys, k, r.at(u).fl[sp(k)][y].pn);
    }
    assert forall|k: PacketKind, pn: u64| #[trigger] is_lost(b, k, pn) implies is_lost(a, k, pn) by {
        let n = choose|n: int| 0 <= n < b.len() && ((#[trigger] b[n]) matches Act::Lost { k: k2, pn: p, .. } && k2 == k && p == pn);
        if n < a.len() {
            assert(a[n] == b[n]);
        } else {
            assert(b[n] == ys[n - a.len()]);
        }
    }
    assert forall|u: int, k: PacketKind, y: int| 0 <= u < i && #[trigger] acks_at(r, u, k, y) implies is_acked(b, k, r.at(u).fl[sp(k)][y].pn) by {
        lemma_acked_on(a, ys, k, r.at(u).fl[sp(k)][y].pn);
    }
}

/// Step `v` took a batch's last packet, and what the acts counted before their `n`th was taken by then.
pub open spec fn shown_by(a: Seq<Act>, r: LdRun, n: int, v: int) -> bool {
    &&& ends_batch(r, v)
    &&& forall|k: PacketKind, pn: u64| #[trigger] is_counted(a.take(n), k, pn) ==> drawn(r, v + 1, k, pn)
}

/// The packets of the batch begun are counted, only what the first `i` steps took is, and each persistent congestion is of a batch that one of
/// them ended.
#[verifier::opaque]
pub open spec fn tallied(a: Seq<Act>, r: LdRun, i: int) -> bool {
    &&& begun_counted(a, r.at(i).v)
    &&& forall|k: PacketKind, pn: u64| #[trigger] is_counted(a, k, pn) ==> drawn(r, i, k, pn)
    &&& forall|n: int| 0 <= n < a.len() && (#[trigger] a[n]) is Persist ==> exists|v: int| v < i && #[trigger] shown_by(a, r, n, v)
}

pub open spec fn begun_counted(a: Seq<Act>, v: SpecRecovery) -> bool {
    let b = v.backlog[0];
    v.backlog.len() > 0 && b.gen == v.space_gen[b.space as int] ==> forall|y: int| 0 <= y < b.next ==> is_counted(a, space_kind(b.space), (#[trigger] b.records[y]).pn)
}

/// The acts and the steps decided alike, and the controller took the same packets.
#[verifier::opaque]
pub open spec fn linked(a: Seq<Act>, r: LdRun, i: int) -> bool {
    known(a, r, i) && tallied(a, r, i) && counts(a, r, i)
}

/// While the 1-RTT keys are kept, each 1-RTT packet taken from the queue is counted.
pub open spec fn counts(a: Seq<Act>, r: LdRun, i: int) -> bool {
    r.at(i).v.space_gen[2] == 0 ==> forall|x: int| 0 <= x < taken(r, i).len() && (#[trigger] taken(r, i)[x]).space == 2
        ==> is_counted(a, PacketKind::OneRtt, taken(r, i)[x].r.pn)
}

proof fn lemma_counts_more(a: Seq<Act>, ys: Seq<Act>, r: LdRun, i: int)
    requires
        counts(a, r, i),
    ensures
        counts(a + ys, r, i),
{
    lemma_counted_cat(a, ys);
}

proof fn lemma_counts_step(a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        counts(a, r, i),
    ensures
        counts(a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m), r, i + 1),
{
    let (s, act, t) = (r.at(i), r.steps[i].act, r.steps[i].to);
    let ys = step_acts(s, act, t, m);
    let b = a + ys;
    lemma_at(r, i);
    lemma_fit(r, i);
    lemma_front_moves(r, i);
    lemma_counted_cat(a, ys);
    if r.at(i + 1).v.space_gen[2] == 0 {
        assert(s.v.space_gen[2] == 0) by {
            if !(act is Discard && act->Discard_k is OneRtt) {
                lemma_data_gen(s, act, r.at(i + 1));
            }
        }
        assert forall|x: int| 0 <= x < taken(r, i + 1).len() && (#[trigger] taken(r, i + 1)[x]).space == 2 implies is_counted(
            b,
            PacketKind::OneRtt,
            taken(r, i + 1)[x].r.pn,
        ) by {
            assert(taken(r, i + 1) == taken(r, i) + takes(s, act));
            if x >= taken(r, i).len() {
                let c = s.v.backlog[0];
                assert(taken(r, i + 1)[x] == fate_of(c, c.next as int));
                lemma_front_gen(s.v);
                lemma_taken_act(s, act, t, m);
                assert(ys[0] == b[a.len() as int]);
            } else {
                assert(taken(r, i + 1)[x] == taken(r, i)[x]);
            }
        }
    }
}

/// No act that moves no packet moves a generation.
#[verifier::spinoff_prover]
proof fn lemma_rec_gen(a: LdState, act: LdAct, w: SpecRecovery)
    requires
        rec_act(a.v, w, a, act),
    ensures
        w.space_gen == a.v.space_gen,
{
}

/// Only a discard of the 1-RTT keys moves their generation.
#[verifier::spinoff_prover]
proof fn lemma_data_gen(a: LdState, act: LdAct, b: LdState)
    requires
        ld_step(a, act, b),
        !(act is Discard && act->Discard_k is OneRtt),
    ensures
        b.v.space_gen[2] == a.v.space_gen[2],
{
    hide(rec_act);
    if rec_act(a.v, b.v, a, act) {
        lemma_rec_gen(a, act, b.v);
    }
}

proof fn lemma_front_gen(v: SpecRecovery)
    requires
        rec_inv(v),
        v.backlog.len() > 0,
    ensures
        v.backlog[0].gen <= v.space_gen[v.backlog[0].space as int],
{
}

/// What is counted stays so, and only a `Counted` counts.
proof fn lemma_counted_cat(a: Seq<Act>, ys: Seq<Act>)
    ensures
        forall|k: PacketKind, pn: u64| #[trigger] is_counted(a, k, pn) ==> is_counted(a + ys, k, pn),
        forall|k: PacketKind, pn: u64| #[trigger] is_counted(a + ys, k, pn) ==> is_counted(a, k, pn) || is_counted(ys, k, pn),
{
    let b = a + ys;
    assert forall|k: PacketKind, pn: u64| #[trigger] is_counted(a, k, pn) implies is_counted(b, k, pn) by {
        let n = choose|n: int| 0 <= n < a.len() && ((#[trigger] a[n]) matches Act::Counted { k: k2, pn: p, .. } && k2 == k && p == pn);
        assert(b[n] == a[n]);
    }
    assert forall|k: PacketKind, pn: u64| #[trigger] is_counted(b, k, pn) implies is_counted(a, k, pn) || is_counted(ys, k, pn) by {
        let n = choose|n: int| 0 <= n < b.len() && ((#[trigger] b[n]) matches Act::Counted { k: k2, pn: p, .. } && k2 == k && p == pn);
        if n < a.len() {
            assert(b[n] == a[n]);
        } else {
            assert(b[n] == ys[n - a.len()]);
        }
    }
}

proof fn lemma_drawn_grows(r: LdRun, i: int, j: int)
    requires
        0 <= i <= j,
    ensures
        forall|k: PacketKind, pn: u64| #[trigger] drawn(r, i, k, pn) ==> drawn(r, j, k, pn),
{
    lemma_taken_grows(r, i, j);
    assert forall|k: PacketKind, pn: u64| #[trigger] drawn(r, i, k, pn) implies drawn(r, j, k, pn) by {
        let x = choose|x: int| 0 <= x < taken(r, i).len() && (#[trigger] taken(r, i)[x]).space == sp(k) && taken(r, i)[x].r.pn == pn;
        assert(taken(r, j)[x] == taken(r, i)[x]);
    }
}

/// Each persistent congestion of the acts `a` stays that of a batch ended, with the acts `ys` after them.
proof fn lemma_shown_cat(a: Seq<Act>, ys: Seq<Act>, r: LdRun, i: int, n: int)
    requires
        tallied(a, r, i),
        0 <= n < a.len(),
        a[n] is Persist,
    ensures
        exists|v: int| v < i && #[trigger] shown_by(a + ys, r, n, v),
{
    reveal(tallied);
    let v = choose|v: int| v < i && #[trigger] shown_by(a, r, n, v);
    assert((a + ys).take(n) =~= a.take(n));
    assert(shown_by(a + ys, r, n, v));
}

/// Acts that neither count nor show persistent congestion.
proof fn lemma_tallied_more(a: Seq<Act>, ys: Seq<Act>, r: LdRun, i: int)
    requires
        tallied(a, r, i),
        forall|n: int| 0 <= n < ys.len() ==> !((#[trigger] ys[n]) is Counted || ys[n] is Persist),
    ensures
        tallied(a + ys, r, i),
{
    lemma_counted_cat(a, ys);
    assert forall|n: int| 0 <= n < (a + ys).len() && (#[trigger] (a + ys)[n]) is Persist implies exists|v: int| v < i && #[trigger] shown_by(a + ys, r, n, v) by {
        if n < a.len() {
            assert(a[n] == (a + ys)[n]);
            lemma_shown_cat(a, ys, r, i, n);
        } else {
            assert((a + ys)[n] == ys[n - a.len()]);
        }
    }
    reveal(tallied);
}

/// The controller takes a packet whose keys are still there: it is counted, and the persistent congestion, if any, is of the batch it ends.
#[verifier::spinoff_prover]
proof fn lemma_tallied_step(a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        tallied(a, r, i),
    ensures
        tallied(a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m), r, i + 1),
{
    let (s, act, t) = (r.at(i), r.steps[i].act, r.steps[i].to);
    let ys = step_acts(s, act, t, m);
    let b = a + ys;
    lemma_at(r, i);
    lemma_fit(r, i);
    lemma_front_moves(r, i);
    lemma_counted_cat(a, ys);
    lemma_drawn_grows(r, i, i + 1);
    let live_front = takes(s, act).len() > 0 && s.v.backlog[0].gen == s.v.space_gen[s.v.backlog[0].space as int];
    if live_front {
        let c = s.v.backlog[0];
        let f = c.records[c.next as int];
        let k = space_kind(c.space);
        lemma_taken_act(s, act, t, m);
        assert(taken(r, i + 1)[taken(r, i).len() as int] == fate_of(c, c.next as int));
        assert(drawn(r, i + 1, k, f.pn));
        assert(ys[0] == b[a.len() as int]);
        assert(is_counted(b, k, f.pn));
        assert(begun_counted(b, r.at(i + 1).v)) by {
            reveal(tallied);
        }
        assert forall|k2: PacketKind, pn: u64| #[trigger] is_counted(b, k2, pn) implies drawn(r, i + 1, k2, pn) by {
            reveal(tallied);
            if !is_counted(a, k2, pn) {
                let n = choose|n: int| 0 <= n < ys.len() && ((#[trigger] ys[n]) matches Act::Counted { k: k3, pn: p, .. } && k3 == k2 && p == pn);
                assert(n == 0);
            }
        }
        assert forall|n: int| 0 <= n < b.len() && (#[trigger] b[n]) is Persist implies exists|v: int| v < i + 1 && #[trigger] shown_by(b, r, n, v) by {
            if n < a.len() {
                assert(a[n] == b[n]);
                lemma_shown_cat(a, ys, r, i, n);
            } else {
                assert(b[n] == ys[n - a.len()]);
                assert(ends_batch(r, i));
                assert forall|k2: PacketKind, pn: u64| #[trigger] is_counted(b.take(n), k2, pn) implies drawn(r, i + 1, k2, pn) by {
                    lemma_counted_cat(b.take(n), b.skip(n));
                    assert(b.take(n) + b.skip(n) =~= b);
                    assert(is_counted(b, k2, pn));
                }
                assert(shown_by(b, r, n, i));
            }
        }
        reveal(tallied);
    } else {
        lemma_untaken_acts(s, act, t, m);
        lemma_tallied_more(a, ys, r, i);
        assert(begun_counted(b, r.at(i + 1).v) && (forall|k: PacketKind, pn: u64| #[trigger] is_counted(b, k, pn) ==> drawn(r, i + 1, k, pn)) && forall|n: int|
            0 <= n < b.len() && (#[trigger] b[n]) is Persist ==> exists|v: int| v < i + 1 && #[trigger] shown_by(b, r, n, v)) by {
            reveal(tallied);
        }
        reveal(tallied);
    }
}

/// How a step moves the front of the queue.
#[verifier::spinoff_prover]
proof fn lemma_front_moves(r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
    ensures
        ({
            let (p, q, t) = (r.at(i).v, r.at(i + 1).v, takes(r.at(i), r.steps[i].act));
            &&& q.backlog.len() > 0 && q.backlog[0].next > 0 ==> p.backlog.len() > 0 && q.backlog[0] == (SpecRecBatch { next: p.backlog[0].next + t.len(), ..p.backlog[0] })
                && (q.backlog[0].gen == q.space_gen[q.backlog[0].space as int] ==> p.backlog[0].gen == p.space_gen[p.backlog[0].space as int])
            &&& t.len() > 0 ==> r.steps[i].act is Pump && p.teardown == 0 && p.backlog.len() > 0 && t == seq![fate_of(p.backlog[0], p.backlog[0].next as int)]
                && p.backlog[0].next < p.backlog[0].records.len()
        }),
{
    hide(rec_inv);
    lemma_at(r, i);
    lemma_fit(r, i);
    let (a, act, b) = (r.at(i), r.steps[i].act, r.at(i + 1));
    let (p, q) = (a.v.backlog, b.v.backlog);
    lemma_queue_moves(a, act, b);
    lemma_begun(r, i);
    if p.len() > 0 {
        assert(p[0].next < p[0].records.len()) by { reveal(rec_inv); }
    }
    if q.len() > 0 {
        lemma_gens(a, act, b, 0);
        if q != p && takes(a, act).len() == 0 {
            if p.len() > 0 {
                assert(q.drop_last()[0] == q[0]);
            }
        }
    }
}

/// The acts of a step that takes a packet whose keys are there: it is counted first, and the rest are of the batch it ends.
#[verifier::spinoff_prover]
proof fn lemma_taken_act(s: LdState, act: LdAct, t: LdState, m: Map<PathId, Addr>)
    requires
        takes(s, act).len() > 0,
        s.v.backlog[0].gen == s.v.space_gen[s.v.backlog[0].space as int],
    ensures
        ({
            let (ys, c) = (step_acts(s, act, t, m), s.v.backlog[0]);
            &&& ys.len() > 0
            &&& ys[0] matches Act::Counted { k, pn, .. } && k == space_kind(c.space) && pn == c.records[c.next as int].pn
            &&& ys.len() > 1 ==> c.next + 1 >= c.records.len()
            &&& forall|n: int| 1 <= n < ys.len() ==> (#[trigger] ys[n]) is Persist
        }),
{
    lemma_persist_kind(t.v, s.v.backlog[0], act->Pump_mad, m, s.v.backlog[0].records.len() as int);
}

#[verifier::spinoff_prover]
proof fn lemma_untaken_acts(s: LdState, act: LdAct, t: LdState, m: Map<PathId, Addr>)
    requires
        !(takes(s, act).len() > 0 && s.v.backlog[0].gen == s.v.space_gen[s.v.backlog[0].space as int]),
    ensures
        forall|n: int| 0 <= n < step_acts(s, act, t, m).len() ==> !((#[trigger] step_acts(s, act, t, m)[n]) is Counted || step_acts(s, act, t, m)[n] is Persist),
{
}

pub proof fn lemma_linked_step(a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        linked(a, r, i),
    ensures
        linked(a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m), r, i + 1),
{
    reveal(linked);
    lemma_known_step(a, r, i, m);
    lemma_tallied_step(a, r, i, m);
    lemma_counts_step(a, r, i, m);
}

/// With no acknowledged packet waiting in recovery's queue and the 1-RTT keys kept, each 1-RTT packet acknowledged is counted.
pub proof fn lemma_acked_counted(a: Seq<Act>, r: LdRun, i: int, pn: u64)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
        linked(a, r, i),
        forall|x: int| 0 <= x < waiting(r.at(i).v.backlog).len() ==> (#[trigger] waiting(r.at(i).v.backlog)[x]).lost,
        r.at(i).v.space_gen[2] == 0,
        is_acked(a, PacketKind::OneRtt, pn),
    ensures
        is_counted(a, PacketKind::OneRtt, pn),
{
    reveal(linked);
    reveal(known);
    let k = PacketKind::OneRtt;
    assert(acked(r, i, k).contains(pn));
    let (v, x) = choose|v: int, x: int| 0 <= v < i && #[trigger] acks_at(r, v, k, x) && r.at(v).fl[sp(k)][x].pn == pn;
    lemma_at(r, v);
    let act = r.steps[v].act;
    assert(acked_step(r.at(v), r.at(v + 1), k, act->Acked_lo, act->Acked_hi, act->Acked_i, act->Acked_j));
    let d = detects(r.at(v), act);
    let y = x - act->Acked_i;
    assert(d[y].space == 2 && d[y].r.pn == pn);
    let z = lemma_detected_in(r, i, v, y);
    theorem_declared_in_order(r, i);
    assert(!d[y].lost);
    let n = taken(r, i).len() as int;
    if z >= n {
        assert(detected(r, i)[z] == waiting(r.at(i).v.backlog)[z - n]);
    }
    assert(taken(r, i)[z] == d[y]);
}

/// A poll goes on from where the history was, and takes no acknowledgment in.
#[verifier::spinoff_prover]
proof fn lemma_polls_on_from(o: LdRun, n: LdRun, mad: u64, none: bool)
    requires
        ld_ok(o),
        ld_polled(o, n, mad, none),
    ensures
        ld_ok(n),
        o.steps.len() <= n.steps.len(),
        forall|v: int| 0 <= v <= o.steps.len() ==> #[trigger] n.at(v) == o.at(v),
        forall|v: int| 0 <= v < o.steps.len() ==> #[trigger] n.steps[v] == o.steps[v],
        forall|v: int| o.steps.len() <= v < n.steps.len() ==> !((#[trigger] n.steps[v]).act is Acked),
{
    reveal(ld_polled);
    reveal(LdRun::grew);
    let i = o.steps.len() as int;
    assert forall|v: int| 0 <= v < i implies #[trigger] n.steps[v] == o.steps[v] by {
        assert(n.steps.subrange(0, i)[v] == o.steps[v]);
    }
}

/// A poll gives up packets as lost alone: an acknowledged one that did not wait before it does not wait after it.
#[verifier::spinoff_prover]
pub proof fn lemma_polls_counted(o: LdRun, n: LdRun, mad: u64, none: bool)
    requires
        ld_ok(o),
        ld_polled(o, n, mad, none),
        forall|x: int| 0 <= x < waiting(o.now_state().v.backlog).len() ==> (#[trigger] waiting(o.now_state().v.backlog)[x]).lost,
    ensures
        ld_ok(n),
        forall|x: int| 0 <= x < waiting(n.now_state().v.backlog).len() ==> (#[trigger] waiting(n.now_state().v.backlog)[x]).lost,
{
    lemma_polls_on_from(o, n, mad, none);
    let (i, m) = (o.steps.len() as int, n.steps.len() as int);
    lemma_lost_since(o, n, i, m);
    theorem_declared_in_order(o, i);
    theorem_declared_in_order(n, m);
    lemma_taken_longer(o, n, i, m);
    assert forall|x: int| 0 <= x < waiting(n.now_state().v.backlog).len() implies (#[trigger] waiting(n.now_state().v.backlog)[x]).lost by {
        let z = taken(n, m).len() + x;
        assert(detected(n, m)[z] == waiting(n.now_state().v.backlog)[x]);
        if z < detected(o, i).len() {
            assert(detected(o, i)[z] == waiting(o.now_state().v.backlog)[z - taken(o, i).len()]);
        }
    }
}

/// What was detected and taken by step `i` of `o` stays so in `n`, and what `n` detects past it is lost.
proof fn lemma_lost_since(o: LdRun, n: LdRun, i: int, m: int)
    requires
        0 <= i <= m <= n.steps.len(),
        i == o.steps.len(),
        forall|v: int| 0 <= v <= i ==> #[trigger] n.at(v) == o.at(v),
        forall|v: int| 0 <= v < i ==> #[trigger] n.steps[v] == o.steps[v],
        forall|v: int| i <= v < m ==> !((#[trigger] n.steps[v]).act is Acked),
    ensures
        detected(o, i).len() <= detected(n, m).len(),
        forall|z: int| 0 <= z < detected(o, i).len() ==> #[trigger] detected(n, m)[z] == detected(o, i)[z],
        forall|z: int| detected(o, i).len() <= z < detected(n, m).len() ==> (#[trigger] detected(n, m)[z]).lost,
    decreases m,
{
    if m == i {
        lemma_same_queue(o, n, i);
    } else {
        lemma_lost_since(o, n, i, m - 1);
        assert(!(n.steps[m - 1].act is Acked));
    }
}

proof fn lemma_same_queue(o: LdRun, n: LdRun, i: int)
    requires
        0 <= i <= o.steps.len(),
        i <= n.steps.len(),
        forall|v: int| 0 <= v <= i ==> #[trigger] n.at(v) == o.at(v),
        forall|v: int| 0 <= v < i ==> #[trigger] n.steps[v] == o.steps[v],
    ensures
        detected(n, i) == detected(o, i),
        taken(n, i) == taken(o, i),
    decreases i,
{
    if i > 0 {
        lemma_same_queue(o, n, i - 1);
        assert(n.at(i - 1) == o.at(i - 1));
        assert(n.steps[i - 1] == o.steps[i - 1]);
    }
}

proof fn lemma_taken_longer(o: LdRun, n: LdRun, i: int, m: int)
    requires
        0 <= i <= m <= n.steps.len(),
        i <= o.steps.len(),
        forall|v: int| 0 <= v <= i ==> #[trigger] n.at(v) == o.at(v),
        forall|v: int| 0 <= v < i ==> #[trigger] n.steps[v] == o.steps[v],
    ensures
        taken(o, i).len() <= taken(n, m).len(),
    decreases m,
{
    if m == i {
        lemma_same_queue(o, n, i);
    } else {
        lemma_taken_longer(o, n, i, m - 1);
    }
}

/// What a step detects stays among the detected.
proof fn lemma_detected_in(r: LdRun, m: int, v: int, y: int) -> (z: int)
    requires
        0 <= v < m,
        0 <= y < detects(r.at(v), r.steps[v].act).len(),
    ensures
        0 <= z < detected(r, m).len(),
        detected(r, m)[z] == detects(r.at(v), r.steps[v].act)[y],
    decreases m,
{
    if v == m - 1 {
        detected(r, m - 1).len() + y
    } else {
        lemma_detected_in(r, m - 1, v, y)
    }
}

/// Acts that acknowledge, lose and count nothing.
pub proof fn lemma_linked_more(a: Seq<Act>, ys: Seq<Act>, r: LdRun, i: int)
    requires
        linked(a, r, i),
        forall|n: int| 0 <= n < ys.len() ==> !((#[trigger] ys[n]) is Acked || ys[n] is Lost || ys[n] is Counted || ys[n] is Persist),
    ensures
        linked(a + ys, r, i),
{
    reveal(linked);
    lemma_known_more(a, ys, r, i);
    lemma_tallied_more(a, ys, r, i);
    lemma_counts_more(a, ys, r, i);
}

/// So do the acts of the steps `i` to `j`.
pub proof fn lemma_linked_steps(a: Seq<Act>, r: LdRun, i: int, j: int, m: Map<PathId, Addr>)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        linked(a, r, i),
    ensures
        linked(a + run_acts(r, m, i, j), r, j),
    decreases j - i,
{
    if i == j {
        assert(a + run_acts(r, m, i, j) =~= a);
    } else {
        lemma_linked_steps(a, r, i, j - 1, m);
        let zs = run_acts(r, m, i, j - 1);
        lemma_linked_step(a + zs, r, j - 1, m);
        assert((a + zs) + step_acts(r.at(j - 1), r.steps[j - 1].act, r.steps[j - 1].to, m) =~= a + run_acts(r, m, i, j));
    }
}

/// The acts of a transmit up to its `n`th datagram.
#[verifier::spinoff_prover]
pub proof fn lemma_linked_weave(h: Seq<Ev>, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int)
    requires
        starts_at(h, r, true, o, b, xs, m),
        linked(b, r, o),
        b.len() > 0,
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Sent,
        0 <= n <= xs.len(),
    ensures
        linked(weave(r, m, true, o, b, xs, n), r, stop(r, true, o, xs, n)),
        weave(r, m, true, o, b, xs, n).len() > 0,
    decreases n,
{
    let j = stop(r, true, o, xs, n);
    lemma_far(h, r, true, o, b, xs, m, n);
    assert(ld_ok(r) && 0 <= o) by {
        reveal(starts_at);
    }
    if n == 0 {
        lemma_linked_steps(b, r, o, j, m);
    } else {
        lemma_linked_weave(h, r, o, b, xs, m, n - 1);
        lemma_far(h, r, true, o, b, xs, m, n - 1);
        let (a, y) = (weave(r, m, true, o, b, xs, n - 1), xs[n - 1]);
        let ys = seq![moved(a, y)];
        assert(y is Sent);
        assert(put(a, y) =~= a + ys);
        let i = stop(r, true, o, xs, n - 1);
        lemma_linked_more(a, ys, r, i);
        lemma_linked_steps(put(a, y), r, i, j, m);
    }
}

/// The two packets of a batch that show persistent congestion are counted, and were not both at an earlier one.
pub open spec fn counted_anew(b: Seq<Act>, c: SpecRecBatch) -> bool {
    let k = space_kind(c.space);
    &&& forall|y: int| 0 <= y < c.records.len() ==> is_counted(b, k, (#[trigger] c.records[y]).pn)
    &&& forall|y: int, n: int| 0 <= y < c.records.len() - 1 && 0 <= n < b.len() && (#[trigger] b[n]) is Persist ==> !is_counted(b.take(n), k, (#[trigger] c.records[y]).pn)
}

/// So it is once the last packet of the batch is taken.
#[verifier::spinoff_prover]
pub proof fn lemma_counted_anew(a: Seq<Act>, c: Act, r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        tallied(a, r, i),
        ends_batch(r, i),
        r.at(i).v.backlog[0].gen == r.at(i).v.space_gen[r.at(i).v.backlog[0].space as int],
        c matches Act::Counted { k, pn, .. } && k == space_kind(r.at(i).v.backlog[0].space) && pn == r.at(i).v.backlog[0].records[r.at(i).v.backlog[0].next as int].pn,
    ensures
        counted_anew(a + seq![c], r.at(i).v.backlog[0]),
{
    let q = r.at(i).v.backlog[0];
    let k = space_kind(q.space);
    let b = a + seq![c];
    lemma_fit(r, i);
    assert(q.space < 3 && q.next < q.records.len()) by { reveal(rec_inv); }
    lemma_counted_cat(a, seq![c]);
    assert(b[a.len() as int] == c);
    reveal(tallied);
    assert forall|y: int, n: int| 0 <= y < q.records.len() - 1 && 0 <= n < b.len() && (#[trigger] b[n]) is Persist implies !is_counted(
        b.take(n),
        k,
        (#[trigger] q.records[y]).pn,
    ) by {
        assert(a[n] == b[n]);
        assert(b.take(n) =~= a.take(n));
        let v = choose|v: int| v < i && #[trigger] shown_by(a, r, n, v);
        theorem_batch_unbroken(r, v, i, k, y);
    }
}

/// While nothing was sent, nothing is acknowledged or lost.
pub proof fn lemma_linked_none(r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
        n_sent(r, i) == 0,
    ensures
        linked(Seq::empty(), r, i),
{
    reveal(linked);
    reveal(known);
    assert forall|u: int, k: PacketKind, y: int| 0 <= u < i && #[trigger] loses_at(r, u, k, y) implies false by {
        lemma_sents_grow(r.steps, u, i);
        let x = lemma_in_sents(r, u, k, y);
    }
    assert forall|u: int, k: PacketKind, y: int| 0 <= u < i && #[trigger] acks_at(r, u, k, y) implies false by {
        lemma_sents_grow(r.steps, u, i);
        let x = lemma_in_sents(r, u, k, y);
    }
    lemma_begun(r, i);
    theorem_declared_in_order(r, i);
    if detected(r, i).len() > 0 {
        let (u, k, y) = lemma_detected_from(r, i, 0);
        lemma_sents_grow(r.steps, u, i);
        let x = lemma_in_sents(r, u, k, y);
    }
    assert(taken(r, i).len() == 0);
    reveal(tallied);
    assert(counts(Seq::<Act>::empty(), r, i));
}

// =====================================================================================================================
// The packets, in order
// =====================================================================================================================

proof fn lemma_flying_two(ps: Seq<SpecOutPacket>, m: int, n: int) -> (o: (int, int))
    requires
        0 <= m < n < flying(ps).len(),
    ensures
        0 <= o.0 < o.1 < ps.len(),
        ps[o.0] == flying(ps)[m],
        ps[o.1] == flying(ps)[n],
    decreases ps.len(),
{
    let d = ps.drop_last();
    if n < flying(d).len() {
        let (i, j) = lemma_flying_two(d, m, n);
        assert(d[i] == ps[i] && d[j] == ps[j]);
        (i, j)
    } else {
        let i = lemma_flying_from(d, m);
        assert(d[i] == ps[i]);
        (i, ps.len() - 1)
    }
}

/// Of two ack-eliciting packets that left in flight, the one that left first is the acts' first.
#[verifier::spinoff_prover]
pub proof fn lemma_flown_two(h: Seq<Ev>, a: Seq<Act>, m: int, n: int) -> (o: (int, int))
    requires
        0 <= m < n < flights(h, a).len(),
        elic(flights(h, a)[m].p) && elic(flights(h, a)[n].p),
    ensures
        0 <= o.0 < o.1 < pkts(h, a).len(),
        flew_as(flights(h, a)[m], pkts(h, a)[o.0]),
        flew_as(flights(h, a)[n], pkts(h, a)[o.1]),
    decreases a.len(),
{
    let b = a.drop_last();
    let (g, f) = (flights(h, b), flights(h, a));
    let c = pkts(h, b).len() as int;
    if n < g.len() {
        let (i, j) = lemma_flown_two(h, b, m, n);
        assert(pkts(h, a)[i] == pkts(h, b)[i] && pkts(h, a)[j] == pkts(h, b)[j]);
        assert(g[m] == f[m] && g[n] == f[n]);
        (i, j)
    } else {
        let ps = a.last()->Sent_ps;
        let at = a.last()->Sent_at;
        let (t, to) = (ev_now(h[at]), ev_peer(h[at]));
        if m < g.len() {
            let i = lemma_flown_pkt(h, b, m);
            assert(g[m] == f[m]);
            let j = lemma_flying_from(ps, n - g.len());
            lemma_as_pkt(ps[j], t, to);
            assert(pkts(h, a)[i] == pkts(h, b)[i]);
            assert(pkts(h, a)[c + j] == pkt_of(t, to, ps[j]));
            assert(f[n] == flown(h[at], ps)[n - g.len()]);
            (i, c + j)
        } else {
            let (i, j) = lemma_flying_two(ps, m - g.len(), n - g.len());
            lemma_as_pkt(ps[i], t, to);
            lemma_as_pkt(ps[j], t, to);
            assert(pkts(h, a)[c + i] == pkt_of(t, to, ps[i]));
            assert(pkts(h, a)[c + j] == pkt_of(t, to, ps[j]));
            assert(f[m] == flown(h[at], ps)[m - g.len()]);
            assert(f[n] == flown(h[at], ps)[n - g.len()]);
            (c + i, c + j)
        }
    }
}

/// Packet `i` of the acts is the one that left in flight as `m`.
pub open spec fn placed(h: Seq<Ev>, a: Seq<Act>, m: int, i: int) -> bool {
    0 <= m < flights(h, a).len() && 0 <= i < pkts(h, a).len() && flew_as(flights(h, a)[m], pkts(h, a)[i])
}

/// The order of the one is that of the other.
pub proof fn lemma_placed(h: Seq<Ev>, a: Seq<Act>, m: int, i: int, n: int, j: int)
    requires
        apart_all(pkts(h, a)),
        elic(flights(h, a)[m].p) && elic(flights(h, a)[n].p),
        placed(h, a, m, i),
        placed(h, a, n, j),
    ensures
        m < n ==> i < j,
        i <= j ==> m <= n,
{
    if m < n {
        let (u, v) = lemma_flown_two(h, a, m, n);
        lemma_apart_at(pkts(h, a), u, i);
        lemma_apart_at(pkts(h, a), v, j);
    } else if n < m {
        let (v, u) = lemma_flown_two(h, a, n, m);
        lemma_apart_at(pkts(h, a), u, i);
        lemma_apart_at(pkts(h, a), v, j);
    }
}

pub proof fn lemma_apart_at(xs: Seq<Pkt>, i: int, j: int)
    requires
        apart_all(xs),
        0 <= i < xs.len(),
        0 <= j < xs.len(),
        xs[i].k == xs[j].k && xs[i].pn == xs[j].pn,
    ensures
        i == j,
{
    if i < j {
        assert(xs[i].k == xs[j].k);
    } else if j < i {
        assert(xs[j].k == xs[i].k);
    }
}

/// The packet `y` of those in flight in `k` at step `u`, among the acts': as `m` of those that left in flight, and as `i`.
pub open spec fn found_at(h: Seq<Ev>, a: Seq<Act>, r: LdRun, x: Addr, k: PacketKind, q: SpecRecord, o: (int, int)) -> bool {
    let (m, i) = o;
    let y = pkts(h, a)[i];
    &&& placed(h, a, m, i)
    &&& m < sents(r.steps).len()
    &&& sents(r.steps)[m].0 == k && sents(r.steps)[m].1.pn == q.pn && sents(r.steps)[m].1.time == q.time
    &&& elic(flights(h, a)[m].p)
    &&& y.k == k && y.pn == q.pn && y.time == q.time && y.to == x && y.probe == q.path_datagram && y.eliciting
}

proof fn lemma_found_at(h: Seq<Ev>, a: Seq<Act>, r: LdRun, fs: Seq<Flown>, m: Map<PathId, Addr>, x: Addr, v: int, u: int, k: PacketKind, y: int) -> (o: (int, int))
    requires
        beside(h, a, r, fs, m, x),
        0 <= u <= v <= r.steps.len(),
        n_sent(r, v) <= flights(h, a).len(),
        0 <= y < r.at(u).fl[sp(k)].len(),
    ensures
        found_at(h, a, r, x, k, r.at(u).fl[sp(k)][y], o),
        o.0 < n_sent(r, v),
{
    lemma_beside_elic(h, a, r, fs, m, x);
    reveal(beside);
    reveal(tied);
    lemma_sents_grow(r.steps, u, v);
    let n = lemma_in_sents(r, u, k, y);
    let s = sents(r.steps)[n];
    let q = r.at(u).fl[sp(k)][y];
    assert(flights(h, a)[n] == fs[n]);
    assert(recorded(s, fs[n], m));
    let i = lemma_flown_pkt(h, a, n);
    lemma_probe_is(fs[n].p);
    assert(s.1.pn == after_acked(s.1).pn && q.pn == after_acked(q).pn);
    assert(s.1.time == after_acked(s.1).time && q.time == after_acked(q).time);
    assert(s.1.path_datagram == after_acked(s.1).path_datagram && q.path_datagram == after_acked(q).path_datagram);
    (n, i)
}

// =====================================================================================================================
// Persistent congestion
// =====================================================================================================================

/// The acts' estimate for `x` is `e` but for the least round trip, which persistent congestion itself moves, and their client's `max_ack_delay` is `mad`.
#[verifier::opaque]
pub open spec fn level(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, e: SpecPathRtt, mad: u64) -> bool {
    &&& rtt(h, cfg, l, a, x) == (SpecPathRtt { min: rtt(h, cfg, l, a, x).min, ..e })
    &&& their_mad(tls(h, cfg, l, a).1) == mad
}

/// None of the packets from the one to the other was acknowledged.
proof fn lemma_none_acked(h: Seq<Ev>, a: Seq<Act>, r: LdRun, fs: Seq<Flown>, m: Map<PathId, Addr>, x: Addr, v: int, k: PacketKind, p: SpecRecord, q: SpecRecord, o: (int, int), w: (int, int), n: int)
    requires
        beside(h, a, r, fs, m, x),
        0 <= v <= r.steps.len(),
        n_sent(r, v) <= flights(h, a).len(),
        known(a, r, v),
        found_at(h, a, r, x, k, p, o),
        found_at(h, a, r, x, k, q, w),
        o.0 < n_sent(r, v) && w.0 < n_sent(r, v),
        forall|pn: u64| p.pn <= pn <= q.pn ==> !#[trigger] acked(r, v, k).contains(pn),
        forall|j: PacketKind, g: int, y: int| 0 <= g < v && #[trigger] acks_at(r, g, j, y) && j != k ==> r.at(g).fl[sp(j)][y].time < p.time,
        o.1 <= n <= w.1,
    ensures
        !is_acked(a, pkts(h, a)[n].k, pkts(h, a)[n].pn),
{
    let z = pkts(h, a)[n];
    if is_acked(a, z.k, z.pn) {
        assert(acked(r, v, z.k).contains(z.pn)) by {
            reveal(known);
        }
        let (g, y) = choose|g: int, y: int| 0 <= g < v && #[trigger] acks_at(r, g, z.k, y) && r.at(g).fl[sp(z.k)][y].pn == z.pn;
        let c = lemma_found_at(h, a, r, fs, m, x, v, g, z.k, y);
        assert(ld_ok(r) && apart_all(pkts(h, a))) by {
            reveal(beside);
        }
        lemma_apart_at(pkts(h, a), c.1, n);
        lemma_placed(h, a, o.0, o.1, c.0, c.1);
        lemma_placed(h, a, c.0, c.1, w.0, w.1);
        lemma_sents_rise(r, v, o.0, c.0);
        lemma_sents_rise(r, v, c.0, w.0);
        assert(false);
    }
}

/// The duration by the round trip that packet `z` of step `u` was lost by.
#[verifier::spinoff_prover]
proof fn lemma_est_told(a: Seq<Act>, r: LdRun, v: int, u: int, k: PacketKind, z: int, mad: u64)
    requires
        ld_ok(r),
        homed(r, 0),
        known(a, r, v),
        0 <= u < v <= r.steps.len(),
        loses_at(r, u, k, z),
        r.at(u).fl[sp(k)][z].path == 0,
    ensures
        pc_duration(est_of(a, k, r.at(u).fl[sp(k)][z].pn), mad) == est_dur(r.at(u).v.rtt, 0, mad),
{
    reveal(known);
    lemma_homed(r, 0, u);
    lemma_est_dur(r.at(u).v.rtt, 0, mad);
}

/// Step `v` declares persistent congestion: the acts `a` show it, which stand where that step does.
#[verifier::spinoff_prover]
pub proof fn lemma_shown(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, v: int, fs: Seq<Flown>, m: Map<PathId, Addr>, x: Addr)
    requires
        beside(h, a, r, fs, m, x),
        0 <= v < r.steps.len(),
        n_sent(r, v) <= flights(h, a).len(),
        known(a, r, v),
        declares(r.at(v), r.steps[v].act, r.at(v + 1).v, 0),
        floored(r, v),
        ordered(r.at(v)),
        level(h, cfg, l, a, x, r.at(v + 1).v.rtt[0], r.steps[v].act->Pump_mad),
        counted_anew(a, r.at(v).v.backlog[0]),
    ensures
        lasts_anew(h, cfg, l, a, x),
{
    hide(declares);
    hide(est_of);
    hide(est_dur);
    let t = r.at(v + 1).v;
    let mad = r.steps[v].act->Pump_mad;
    assert(ld_ok(r) && homebody(h, a, x) && apart_all(pkts(h, a))) by {
        reveal(beside);
    }
    let (u, k, y, z) = theorem_persistent(r, v, 0, t);
    let (p, q) = (r.at(u).fl[sp(k)][y], r.at(u).fl[sp(k)][z]);
    let o = lemma_found_at(h, a, r, fs, m, x, v, u, k, y);
    let w = lemma_found_at(h, a, r, fs, m, x, v, u, k, z);
    if w.0 < o.0 {
        lemma_sents_rise(r, v, w.0, o.0);
    }
    assert(o.0 < w.0);
    lemma_placed(h, a, o.0, o.1, w.0, w.1);
    let (i, j) = (o.1, w.1);
    let xs = pkts(h, a);
    assert forall|n: int| i <= n <= j implies !is_acked(a, (#[trigger] xs[n]).k, xs[n].pn) by {
        lemma_none_acked(h, a, r, fs, m, x, v, k, p, q, o, w, n);
    }
    assert(is_lost(a, k, p.pn) && is_lost(a, k, q.pn)) by {
        reveal(known);
        assert(loses_at(r, u, k, y) && loses_at(r, u, k, z));
    }
    lemma_home_old(h, a, x, xs[i]);
    reveal(level);
    assert(homed(r, 0)) by {
        reveal(beside);
    }
    lemma_est_told(a, r, v, u, k, z, mad);
    assert(persistent_loss(h, cfg, l, a, x, i, j));
    assert(persist_new(h, a, x, i, j)) by {
        let c = r.at(v).v.backlog[0];
        assert(c.records[y] == p && c.records[z] == q);
        assert(space_kind(c.space) == k);
    }
    reveal(lasts_anew);
}

// =====================================================================================================================
// Along the steps
// =====================================================================================================================

/// Every persistent congestion among the acts was shown.
#[verifier::opaque]
pub open spec fn all_lasting(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|n: int| 0 <= n < a.len() ==> ((#[trigger] a[n]) matches Act::Persist { to } ==> lasts_anew(h, cfg, l, a.take(n), to))
}

/// The acts `ys` count no persistent congestion.
pub proof fn lemma_lasting_more(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ys: Seq<Act>)
    requires
        all_lasting(h, cfg, l, a),
        forall|n: int| 0 <= n < ys.len() ==> !((#[trigger] ys[n]) is Persist),
    ensures
        all_lasting(h, cfg, l, a + ys),
{
    reveal(all_lasting);
    let b = a + ys;
    assert forall|n: int| 0 <= n < b.len() implies ((#[trigger] b[n]) matches Act::Persist { to } ==> lasts_anew(h, cfg, l, b.take(n), to)) by {
        if n < a.len() {
            assert(b[n] == a[n]);
            assert(b.take(n) =~= a.take(n));
        } else {
            assert(b[n] == ys[n - a.len()]);
        }
    }
}

/// None of the steps from `p` on hands the controller a packet.
#[verifier::opaque]
pub open spec fn unpumped_from(r: LdRun, p: int) -> bool {
    forall|v: int| p <= v < r.steps.len() ==> !((#[trigger] r.steps[v]).act is Pump)
}

/// What a step that declares persistent congestion goes by: the floors, the order of the spaces, the estimate `e` but for the least round trip, and
/// the client's `max_ack_delay`.
#[verifier::opaque]
pub open spec fn ripe_in(r: LdRun, i: int, j: int, e: SpecPathRtt, mad: u64) -> bool {
    forall|v: int| i <= v < j && (#[trigger] r.steps[v]).act is Pump ==> {
        &&& floored(r, v)
        &&& ordered(r.at(v))
        &&& r.at(v + 1).v.rtt[0] == (SpecPathRtt { min: r.at(v + 1).v.rtt[0].min, ..e })
        &&& r.steps[v].act->Pump_mad == mad
    }
}

/// An act that leaves the estimate, but for the least round trip, and TLS alone.
pub open spec fn even_act(y: Act) -> bool {
    !(y is Opened) && !(y is Dropped) && !(y is Tls)
}

pub proof fn lemma_level_add(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ys: Seq<Act>, x: Addr, e: SpecPathRtt, mad: u64)
    requires
        level(h, cfg, l, a, x, e, mad),
        forall|n: int| 0 <= n < ys.len() ==> even_act(#[trigger] ys[n]),
    ensures
        level(h, cfg, l, a + ys, x, e, mad),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert forall|n: int| 0 <= n < zs.len() implies even_act(#[trigger] zs[n]) by {
            assert(zs[n] == ys[n]);
        }
        lemma_level_add(h, cfg, l, a, zs, x, e, mad);
        let y = ys[ys.len() - 1];
        assert(even_act(y));
        let b = a + zs;
        assert(a + ys =~= b.push(y));
        lemma_mute_push(h, cfg, l, b, y, x);
        assert(b.push(y).drop_last() =~= b);
        assert(tls(h, cfg, l, b.push(y)) == tls(h, cfg, l, b));
        reveal(level);
    }
}

/// A step that declares none gives no `Persist`.
proof fn lemma_undeclared(r: LdRun, i: int, m: Map<PathId, Addr>)
    requires
        ld_ok(r),
        homed(r, 0),
        unreset(r),
        0 <= i < r.steps.len(),
        !(r.steps[i].act is Pump && declares(r.at(i), r.steps[i].act, r.at(i + 1).v, 0)),
    ensures
        forall|n: int| 0 <= n < step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m).len() ==> !((#[trigger] step_acts(
            r.at(i),
            r.steps[i].act,
            r.steps[i].to,
            m,
        )[n]) is Persist),
{
    hide(declares);
    let (s, act, t) = (r.at(i), r.steps[i].act, r.at(i + 1));
    let p = pumps(s, act);
    if p.len() > 0 && live(s.v, p[0]) {
        lemma_take_front(r, i);
        lemma_take_acts(s, act, t, m);
    }
}

proof fn lemma_declared_live(r: LdRun, i: int)
    requires
        declares(r.at(i), r.steps[i].act, r.at(i + 1).v, 0),
    ensures
        r.steps[i].act is Pump,
        pumps(r.at(i), r.steps[i].act).len() > 0 && live(r.at(i).v, pumps(r.at(i), r.steps[i].act)[0]),
{
}

proof fn lemma_lasting_push(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, x: Addr)
    requires
        all_lasting(h, cfg, l, b),
        lasts_anew(h, cfg, l, b, x),
    ensures
        all_lasting(h, cfg, l, b.push(Act::Persist { to: x })),
{
    reveal(all_lasting);
    let g = b.push(Act::Persist { to: x });
    assert forall|n: int| 0 <= n < g.len() implies ((#[trigger] g[n]) matches Act::Persist { to } ==> lasts_anew(h, cfg, l, g.take(n), to)) by {
        if n < b.len() {
            assert(g[n] == b[n]);
            assert(g.take(n) =~= b.take(n));
        } else {
            assert(g.take(n) =~= b);
        }
    }
}

/// The acts of a step that declares persistent congestion: the packet taken, and that.
#[verifier::spinoff_prover]
proof fn lemma_declared_acts(r: LdRun, i: int, m: Map<PathId, Addr>, x: Addr) -> (c: Act)
    requires
        ld_ok(r),
        homed(r, 0),
        unreset(r),
        0 <= i < r.steps.len(),
        slot_addr(m, 0) == x,
        declares(r.at(i), r.steps[i].act, r.at(i + 1).v, 0),
    ensures
        c matches Act::Counted { k, pn, .. } && k == space_kind(r.at(i).v.backlog[0].space) && pn == r.at(i).v.backlog[0].records[r.at(i).v.backlog[0].next as int].pn,
        step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m) == seq![c, Act::Persist { to: x }],
{
    hide(declares);
    hide(step_acts);
    hide(slot_addr);
    hide(rec_inv);
    hide(cc_on_lost);
    hide(cc_on_acked);
    let (s, act, t) = (r.at(i), r.steps[i].act, r.at(i + 1));
    lemma_declared_live(r, i);
    lemma_take_front(r, i);
    lemma_take_acts(s, act, t, m);
    let f = pumps(s, act)[0];
    Act::Counted { k: space_kind(f.space), pn: f.r.pn, grow: !f.lost && !s.v.cc[0].app_limited }
}

/// Step `i` declares persistent congestion.
#[verifier::spinoff_prover]
proof fn lemma_lasting_declared(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, fs: Seq<Flown>, m: Map<PathId, Addr>, x: Addr,
    e: SpecPathRtt, mad: u64)
    requires
        beside(h, a, r, fs, m, x),
        0 <= i < r.steps.len(),
        n_sent(r, i) <= flights(h, a).len(),
        linked(a, r, i),
        all_lasting(h, cfg, l, a),
        slot_addr(m, 0) == x,
        declares(r.at(i), r.steps[i].act, r.at(i + 1).v, 0),
        level(h, cfg, l, a, x, e, mad),
        ripe_in(r, i, i + 1, e, mad),
    ensures
        all_lasting(h, cfg, l, a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m)),
{
    hide(declares);
    hide(step_acts);
    hide(slot_addr);
    let (act, t) = (r.steps[i].act, r.at(i + 1));
    assert(ld_ok(r) && homed(r, 0) && unreset(r)) by {
        reveal(beside);
    }
    lemma_declared_live(r, i);
    let c = lemma_declared_acts(r, i, m, x);
    let d = Act::Persist { to: x };
    let cs = seq![c];
    let b = a + cs;
    lemma_beside_rec(h, a, cs, r, fs, m, x);
    reveal(linked);
    lemma_known_more(a, cs, r, i);
    assert(counted_anew(b, r.at(i).v.backlog[0])) by {
        reveal(declares);
        lemma_fit(r, i);
        lemma_counted_anew(a, c, r, i);
    }
    lemma_level_add(h, cfg, l, a, cs, x, e, mad);
    assert(floored(r, i) && ordered(r.at(i)) && level(h, cfg, l, b, x, t.v.rtt[0], act->Pump_mad)) by {
        reveal(ripe_in);
        reveal(level);
    }
    lemma_shown(h, cfg, l, b, r, i, fs, m, x);
    lemma_lasting_more(h, cfg, l, a, cs);
    lemma_lasting_push(h, cfg, l, b, x);
    assert(a + seq![c, d] =~= b.push(d));
}

/// Step `i`.
proof fn lemma_lasting_step(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, fs: Seq<Flown>, m: Map<PathId, Addr>, x: Addr, e: SpecPathRtt,
    mad: u64)
    requires
        beside(h, a, r, fs, m, x),
        0 <= i < r.steps.len(),
        n_sent(r, i) <= flights(h, a).len(),
        linked(a, r, i),
        all_lasting(h, cfg, l, a),
        slot_addr(m, 0) == x,
        r.steps[i].act is Pump ==> level(h, cfg, l, a, x, e, mad) && ripe_in(r, i, i + 1, e, mad),
    ensures
        all_lasting(h, cfg, l, a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m)),
        linked(a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m), r, i + 1),
{
    hide(declares);
    hide(step_acts);
    hide(slot_addr);
    assert(ld_ok(r) && homed(r, 0) && unreset(r)) by {
        reveal(beside);
    }
    lemma_linked_step(a, r, i, m);
    if r.steps[i].act is Pump && declares(r.at(i), r.steps[i].act, r.at(i + 1).v, 0) {
        lemma_lasting_declared(h, cfg, l, a, r, i, fs, m, x, e, mad);
    } else {
        lemma_undeclared(r, i, m);
        lemma_lasting_more(h, cfg, l, a, step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m));
    }
}

pub proof fn lemma_rec_even(ys: Seq<Act>)
    requires
        forall|n: int| 0 <= n < ys.len() ==> is_rec(#[trigger] ys[n]),
    ensures
        forall|n: int| 0 <= n < ys.len() ==> even_act(#[trigger] ys[n]),
{
    assert forall|n: int| 0 <= n < ys.len() implies even_act(#[trigger] ys[n]) by {
        assert(is_rec(ys[n]));
    }
}

/// The steps from `i` to `j`; from `p` on none is the controller's.
proof fn lemma_lasting_range(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, j: int, p: int, fs: Seq<Flown>, m: Map<PathId, Addr>, x: Addr,
    e: SpecPathRtt, mad: u64)
    requires
        beside(h, a, r, fs, m, x),
        0 <= i <= j <= r.steps.len(),
        n_sent(r, j) <= flights(h, a).len(),
        linked(a, r, i),
        all_lasting(h, cfg, l, a),
        slot_addr(m, 0) == x,
        unpumped_from(r, p),
        p > i ==> level(h, cfg, l, a, x, e, mad) && ripe_in(r, i, j, e, mad),
    ensures
        all_lasting(h, cfg, l, a + run_acts(r, m, i, j)),
        linked(a + run_acts(r, m, i, j), r, j),
        p > i ==> level(h, cfg, l, a + run_acts(r, m, i, j), x, e, mad),
    decreases j - i,
{
    if i == j {
        assert(a + run_acts(r, m, i, j) =~= a);
    } else {
        let n = j - 1;
        lemma_sents_grow(r.steps, n, j);
        assert(p > i ==> ripe_in(r, i, n, e, mad) && ripe_in(r, n, n + 1, e, mad)) by {
            reveal(ripe_in);
        }
        lemma_lasting_range(h, cfg, l, a, r, i, n, p, fs, m, x, e, mad);
        let zs = run_acts(r, m, i, n);
        let b = a + zs;
        lemma_steps_rec(r, m, i, n);
        lemma_not_dropped(r, m, i, n);
        lemma_beside_rec(h, a, zs, r, fs, m, x);
        assert(p <= i ==> !(r.steps[n].act is Pump)) by {
            reveal(unpumped_from);
        }
        lemma_lasting_step(h, cfg, l, b, r, n, fs, m, x, e, mad);
        assert(a + run_acts(r, m, i, j) =~= b + step_acts(r.at(n), r.steps[n].act, r.steps[n].to, m));
        lemma_steps_rec(r, m, i, j);
        lemma_rec_even(run_acts(r, m, i, j));
        if p > i {
            lemma_level_add(h, cfg, l, a, run_acts(r, m, i, j), x, e, mad);
        }
    }
}

/// ... joined to the acts `a`.
proof fn lemma_lasting_join(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, j: int, p: int, fs: Seq<Flown>, m: Map<PathId, Addr>, x: Addr,
    e: SpecPathRtt, mad: u64)
    requires
        ld_ok(r),
        stayed_by(h, join(a, run_acts(r, m, i, j)), r, m, x),
        tied(sents(r.steps), fs, m),
        flights(h, a).is_prefix_of(fs),
        0 <= i <= j <= r.steps.len(),
        n_sent(r, j) <= flights(h, a).len(),
        linked(a, r, i),
        all_lasting(h, cfg, l, a),
        unpumped_from(r, p),
        p > i ==> level(h, cfg, l, a, x, e, mad) && ripe_in(r, i, j, e, mad),
    ensures
        all_lasting(h, cfg, l, join(a, run_acts(r, m, i, j))),
        linked(join(a, run_acts(r, m, i, j)), r, j),
        p > i ==> level(h, cfg, l, join(a, run_acts(r, m, i, j)), x, e, mad),
{
    let ys = run_acts(r, m, i, j);
    if a.len() == 0 {
        assert(a =~= Seq::<Act>::empty());
        lemma_linked_none(r, j);
    } else {
        lemma_stayed_first(h, a, ys, a + ys, r, m, x);
        reveal(stayed_by);
        assert(beside(h, a, r, fs, m, x)) by {
            reveal(beside);
        }
        lemma_lasting_range(h, cfg, l, a, r, i, j, p, fs, m, x, e, mad);
    }
}

// =====================================================================================================================
// A unit
// =====================================================================================================================

/// The acts `xs` are none that opens a packet or hands TLS bytes.
pub open spec fn all_said(xs: Seq<Act>) -> bool {
    forall|v: int| 0 <= v < xs.len() ==> even_act(#[trigger] xs[v])
}

/// What the woven acts of a unit go by: with them the acts `b` stand at step `o`, and the controller takes a packet only before the unit's first
/// act or in a unit that opens none.
#[verifier::opaque]
pub open spec fn lasting_from(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, x: Addr, p: int, e: SpecPathRtt, mad: u64) -> bool {
    &&& linked(b, r, o)
    &&& all_lasting(h, cfg, l, b)
    &&& unpumped_from(r, p)
    &&& p > o ==> level(h, cfg, l, b, x, e, mad) && ripe_in(r, o, r.steps.len() as int, e, mad)
    &&& all_said(xs) || p <= stop(r, tx, o, xs, 0)
}

/// An act that is not recovery's joins.
proof fn lemma_lasting_put(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, r: LdRun, i: int, x: Addr, e: SpecPathRtt, mad: u64)
    requires
        linked(a, r, i),
        all_lasting(h, cfg, l, a),
    ensures
        linked(put(a, y), r, i),
        all_lasting(h, cfg, l, put(a, y)),
        even_act(y) && level(h, cfg, l, a, x, e, mad) ==> level(h, cfg, l, put(a, y), x, e, mad),
{
    if !is_rec(y) {
        let ys = seq![moved(a, y)];
        assert(put(a, y) =~= a + ys);
        lemma_linked_more(a, ys, r, i);
        lemma_lasting_more(h, cfg, l, a, ys);
        if even_act(y) && level(h, cfg, l, a, x, e, mad) {
            assert(even_act(ys[0]));
            lemma_level_add(h, cfg, l, a, ys, x, e, mad);
        }
    }
}

proof fn lemma_ripe_part(r: LdRun, i: int, j: int, u: int, v: int, e: SpecPathRtt, mad: u64)
    requires
        ripe_in(r, i, j, e, mad),
        i <= u,
        v <= j,
    ensures
        ripe_in(r, u, v, e, mad),
{
    reveal(ripe_in);
}

#[verifier::spinoff_prover]
proof fn lemma_lasting_weave(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int, x: Addr, p: int,
    e: SpecPathRtt, mad: u64)
    requires
        starts_at(h, r, tx, o, b, xs, m),
        lasting_from(h, cfg, l, r, tx, o, b, xs, x, p, e, mad),
        0 <= n <= xs.len(),
        stayed_by(h, weave(r, m, tx, o, b, xs, n), r, m, x),
    ensures
        linked(weave(r, m, tx, o, b, xs, n), r, stop(r, tx, o, xs, n)),
        all_lasting(h, cfg, l, weave(r, m, tx, o, b, xs, n)),
        p > o && (n == 0 || all_said(xs)) ==> level(h, cfg, l, weave(r, m, tx, o, b, xs, n), x, e, mad),
        p > stop(r, tx, o, xs, n) ==> all_said(xs) && p > o,
    decreases n,
{
    let fs = flights(h, b) + flights(h, xs);
    let j = stop(r, tx, o, xs, n);
    let k = r.steps.len() as int;
    lemma_starts_flights(h, r, tx, o, b, xs, m, n);
    lemma_far(h, r, tx, o, b, xs, m, n);
    reveal(lasting_from);
    if n == 0 {
        assert(xs.take(0) =~= Seq::<Act>::empty());
        assert(flights(h, b) + flights(h, xs.take(0)) =~= flights(h, b));
        if p > o {
            lemma_ripe_part(r, o, k, o, j, e, mad);
        }
        lemma_lasting_join(h, cfg, l, b, r, o, j, p, fs, m, x, e, mad);
    } else {
        let (a, y) = (weave(r, m, tx, o, b, xs, n - 1), xs[n - 1]);
        let i = stop(r, tx, o, xs, n - 1);
        let d = put(a, y);
        let ys = run_acts(r, m, i, j);
        let c = join(d, ys);
        lemma_judged_weave(h, r, m, tx, o, b, xs, m, n - 1);
        lemma_far(h, r, tx, o, b, xs, m, n - 1);
        lemma_flights_marks(h, xs, n - 1);
        lemma_flights_put(h, a, y);
        assert(flights(h, d) =~= flights(h, b) + flights(h, xs.take(n)));
        let zs = if d.len() == 0 { Seq::<Act>::empty() } else { ys };
        assert(d + zs =~= c);
        lemma_stayed_first(h, d, zs, c, r, m, x);
        assert(a + d.skip(a.len() as int) =~= d);
        lemma_stayed_first(h, a, d.skip(a.len() as int), d, r, m, x);
        lemma_lasting_weave(h, cfg, l, r, tx, o, b, xs, m, n - 1, x, p, e, mad);
        lemma_lasting_put(h, cfg, l, a, y, r, i, x, e, mad);
        if p > o {
            lemma_ripe_part(r, o, k, i, j, e, mad);
        }
        if all_said(xs) && p > o && p <= i {
            // the acts stay level where no step needs it
            lemma_lasting_join(h, cfg, l, d, r, i, j, p, fs, m, x, e, mad);
            lemma_steps_rec(r, m, i, j);
            lemma_rec_even(ys);
            if d.len() > 0 {
                lemma_level_add(h, cfg, l, d, ys, x, e, mad);
            }
        } else {
            lemma_lasting_join(h, cfg, l, d, r, i, j, p, fs, m, x, e, mad);
        }
    }
}

/// After a unit, too, every persistent congestion among the acts was shown, and they and the steps decided alike.
pub proof fn lemma_lasting_woven(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, x: Addr, p: int,
    e: SpecPathRtt, mad: u64)
    requires
        starts_at(h, r, tx, o, b, xs, m),
        lasting_from(h, cfg, l, r, tx, o, b, xs, x, p, e, mad),
        stayed_by(h, woven(r, m, tx, o, b, xs), r, m, x),
    ensures
        linked(woven(r, m, tx, o, b, xs), r, r.steps.len() as int),
        all_lasting(h, cfg, l, woven(r, m, tx, o, b, xs)),
{
    let n = xs.len() as int;
    let k = r.steps.len() as int;
    let fs = flights(h, b) + flights(h, xs);
    let i = stop(r, tx, o, xs, n);
    let a = weave(r, m, tx, o, b, xs, n);
    let ys = run_acts(r, m, i, k);
    lemma_starts_flights(h, r, tx, o, b, xs, m, n);
    lemma_far(h, r, tx, o, b, xs, m, n);
    lemma_judged_weave(h, r, m, tx, o, b, xs, m, n);
    assert(xs.take(n) =~= xs);
    let zs = if a.len() == 0 { Seq::<Act>::empty() } else { ys };
    assert(a + zs =~= join(a, ys));
    lemma_stayed_first(h, a, zs, join(a, ys), r, m, x);
    lemma_lasting_weave(h, cfg, l, r, tx, o, b, xs, m, n, x, p, e, mad);
    assert(unpumped_from(r, p) && (p > o ==> ripe_in(r, o, k, e, mad))) by {
        reveal(lasting_from);
    }
    if p > i {
        lemma_ripe_part(r, o, k, i, k, e, mad);
    }
    assert(fs.take(fs.len() as int) =~= fs);
    lemma_lasting_join(h, cfg, l, a, r, i, k, p, fs, m, x, e, mad);
}

// =====================================================================================================================
// What a unit's steps give
// =====================================================================================================================

/// The round trip after steps of which none was a frame's, but for the least.
proof fn lemma_rtt_calm(r: LdRun, i: int, j: int)
    requires
        ld_ok(r),
        homed(r, 0),
        0 <= i <= j <= r.steps.len(),
        forall|v: int| i <= v < j ==> !((#[trigger] r.steps[v]).act is Sample) && !(r.steps[v].act is Reset),
    ensures
        r.at(j).v.rtt[0] == (SpecPathRtt { min: r.at(j).v.rtt[0].min, ..r.at(i).v.rtt[0] }),
    decreases j - i,
{
    if i < j {
        let n = j - 1;
        lemma_rtt_calm(r, i, n);
        lemma_homed(r, 0, n);
        lemma_homed(r, 0, j);
        lemma_at(r, n);
        lemma_fit(r, n);
        lemma_rtt_step(r.at(n), r.steps[n].act, r.at(j), 0);
    }
}

/// The steps that `r` went on by from the history `e` of a view, up to `p`, and no packet for the controller after.
proof fn lemma_ripe_in(e: LdRun, r: LdRun, p: int, mad: u64)
    requires
        ld_ok(r),
        homed(r, 0),
        r.grew(e),
        floors(e),
        ordered(e.now_state()),
        e.steps.len() <= p <= r.steps.len(),
        forall|v: int| e.steps.len() <= v < p ==> !((#[trigger] r.steps[v]).act is Named) && !(r.steps[v].act is Acked) && !(r.steps[v].act is Sample) && !(
        r.steps[v].act is Reset),
        forall|v: int| e.steps.len() <= v < p ==> ((#[trigger] r.steps[v]).act matches LdAct::Pump { mad: m, .. } ==> m == mad),
        unpumped_from(r, p),
    ensures
        ripe_in(r, e.steps.len() as int, r.steps.len() as int, e.now_state().v.rtt[0], mad),
{
    let o = e.steps.len() as int;
    reveal(ripe_in);
    assert forall|v: int| o <= v < r.steps.len() && (#[trigger] r.steps[v]).act is Pump implies {
        &&& floored(r, v)
        &&& ordered(r.at(v))
        &&& r.at(v + 1).v.rtt[0] == (SpecPathRtt { min: r.at(v + 1).v.rtt[0].min, ..e.now_state().v.rtt[0] })
        &&& r.steps[v].act->Pump_mad == mad
    } by {
        assert(v < p) by {
            reveal(unpumped_from);
        }
        lemma_ripe(e, r, v);
        lemma_floors_cut(e, r, o);
        lemma_rtt_calm(r, o, v + 1);
    }
}

/// What a slot whose connection is open has of its life's acts `a`: they decided what its steps did, each persistent congestion among them was shown,
/// and the floors of its lost batches are in order.
#[verifier::opaque]
pub open spec fn lasting_slot(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, q: SpecQuicServer) -> bool {
    let r = q.h3s.conn.ld;
    &&& linked(a, r, r.steps.len() as int)
    &&& all_lasting(h, cfg, l, a)
    &&& floors(r)
    &&& named_got(r.now_state(), q.log)
}

/// What an open connection's log is.
#[verifier::opaque]
pub open spec fn log_good(q: SpecQuicServer) -> bool {
    &&& acts_ok(q.tls.cfg, q.tls.tp, q.log)
    &&& initials_early(got_pkts(q.log))
    &&& tls_fold(q.tls.cfg, q.tls.tp, q.log).2 is None
    &&& done_at(q.tls.cfg, q.tls.tp, q.log) ==> q.tls.hs.phase is Complete
    &&& gone_told(q)
}

pub proof fn lemma_good_ordered(q: SpecQuicServer)
    requires
        log_good(q),
        q.h3s.conn.v_phase_spec() is Open,
        named_got(q.h3s.conn.ld.now_state(), q.log),
    ensures
        ordered(q.h3s.conn.ld.now_state()),
{
    reveal(log_good);
    lemma_ordered(q.tls.cfg, q.tls.tp, q);
}

/// The unit's steps, of a slot that took no packet, or took some.
pub open spec fn went_on(s: SpecSlot, n: SpecSlot, p: int) -> bool {
    let (e, r) = (s.q.h3s.conn.ld, n.q.h3s.conn.ld);
    &&& e.steps.len() <= p <= r.steps.len()
    &&& unpumped_from(r, p)
    &&& ripe_in(r, e.steps.len() as int, r.steps.len() as int, e.now_state().v.rtt[0], ack_tp_in(s.q.log).mad)
    &&& floors(r)
    &&& named_got(r.now_state(), n.q.log)
}

pub proof fn lemma_quiet_went(s: SpecSlot, n: SpecSlot)
    requires
        quiet_on(s, n),
        ld_ok(n.q.h3s.conn.ld),
        homed(n.q.h3s.conn.ld, 0),
        floors(s.q.h3s.conn.ld),
        ordered(s.q.h3s.conn.ld.now_state()),
        named_got(s.q.h3s.conn.ld.now_state(), s.q.log),
    ensures
        went_on(s, n, n.q.h3s.conn.ld.steps.len() as int),
{
    let (e, r) = (s.q.h3s.conn.ld, n.q.h3s.conn.ld);
    let k = r.steps.len() as int;
    reveal(hushed);
    reveal(mads_by);
    assert(unpumped_from(r, k)) by {
        reveal(unpumped_from);
    }
    assert(e.steps.len() <= k) by {
        reveal(LdRun::grew);
    }
    lemma_ripe_in(e, r, k, ack_tp_in(s.q.log).mad);
    lemma_floors_on(e, r);
    lemma_named_kept(e, r, s.q.log);
}

pub proof fn lemma_named_kept(e: LdRun, r: LdRun, log: Seq<TlsCall>)
    requires
        named_got(e.now_state(), log),
        forall|k: PacketKind| (#[trigger] r.now_state().la[sp(k)]) == e.now_state().la[sp(k)],
    ensures
        named_got(r.now_state(), log),
{
    reveal(named_got);
    assert forall|k: PacketKind| (#[trigger] r.now_state().la[sp(k)]) is Some implies some_got(log, k) by {
        assert(e.now_state().la[sp(k)] is Some);
    }
}

pub proof fn lemma_no_named(s: Seq<LdStep>, i: int, p: int)
    requires
        0 <= i <= p <= s.len(),
        forall|v: int| i <= v < p ==> !((#[trigger] s[v]).act is Named),
    ensures
        p <= nth_mark(s, false, i, 0),
    decreases p - i,
{
    if i < p {
        lemma_no_named(s, i + 1, p);
    } else if i < s.len() {
        lemma_nth_mono(s, false, i, 0, 0);
    }
}

/// The steps before the first packet: as in the calm history `m`.
proof fn lemma_calm_ripe(e: LdRun, m: LdRun, r: LdRun, mad: u64)
    requires
        ld_ok(r),
        homed(r, 0),
        calm(e, m),
        mads_by(m, e.steps.len() as int, mad),
        r.grew(e) && r.grew(m),
        unpumped(m, r),
        floors(e),
        ordered(e.now_state()),
    ensures
        e.steps.len() <= m.steps.len() <= r.steps.len(),
        unpumped_from(r, m.steps.len() as int),
        ripe_in(r, e.steps.len() as int, r.steps.len() as int, e.now_state().v.rtt[0], mad),
        m.steps.len() <= nth_mark(r.steps, false, e.steps.len() as int, 0),
{
    let p = m.steps.len() as int;
    assert(e.steps.len() <= p <= r.steps.len() && forall|v: int| 0 <= v < p ==> #[trigger] r.steps[v] == m.steps[v]) by {
        reveal(calm);
        reveal(LdRun::grew);
        assert(r.steps.subrange(0, p) == m.steps);
        assert forall|v: int| 0 <= v < p implies #[trigger] r.steps[v] == m.steps[v] by {
            assert(r.steps.subrange(0, p)[v] == r.steps[v]);
        }
    }
    assert(unpumped_from(r, p)) by {
        reveal(unpumped_from);
    }
    assert forall|v: int| e.steps.len() <= v < p implies !((#[trigger] r.steps[v]).act is Named) && !(r.steps[v].act is Acked) && !(r.steps[v].act is Sample)
        && !(r.steps[v].act is Reset) && (r.steps[v].act matches LdAct::Pump { mad: g, .. } ==> g == mad) by {
        reveal(calm);
        reveal(mads_by);
        assert(r.steps[v] == m.steps[v]);
    }
    lemma_ripe_in(e, r, p, mad);
    lemma_no_named(r.steps, e.steps.len() as int, p);
}

/// The packets that the call heard.
pub proof fn lemma_heard_floors(q: SpecQuicServer, m: LdRun, i: nat, now: u64)
    requires
        log_good(q),
        ld_ok(q.h3s.conn.ld),
        log_ran(m, q.h3s.conn.ld, q.log, i, now),
        i <= q.log.len(),
        floors(m),
        named_got(m.now_state(), q.log.take(i as int)),
    ensures
        q.h3s.conn.ld.grew(m),
        unpumped(m, q.h3s.conn.ld),
        floors(q.h3s.conn.ld),
        named_got(q.h3s.conn.ld.now_state(), q.log),
{
    let b = q.log;
    assert(b.take(b.len() as int) =~= b);
    reveal(log_good);
    lemma_ran_floors(q.tls.cfg, q.tls.tp, b, m, q.h3s.conn.ld, b, i, now);
}

proof fn lemma_heard_went(s: SpecSlot, n: SpecSlot, t: u64) -> (p: int)
    requires
        heard_on(s.q, n.q, t),
        s.q.h3s.conn.v_phase_spec() is Open && n.q.h3s.conn.v_phase_spec() is Open,
        ld_ok(n.q.h3s.conn.ld),
        homed(n.q.h3s.conn.ld, 0),
        log_good(n.q),
        forall|k: int| s.q.log.len() <= k < n.q.log.len() && (#[trigger] n.q.log[k]) is Got ==> no_reply(n.q.log[k]->Got_p.frames),
        floors(s.q.h3s.conn.ld),
        ordered(s.q.h3s.conn.ld.now_state()),
        named_got(s.q.h3s.conn.ld.now_state(), s.q.log),
    ensures
        went_on(s, n, p),
        p <= nth_mark(n.q.h3s.conn.ld.steps, false, s.q.h3s.conn.ld.steps.len() as int, 0),
{
    let (e, r, b) = (s.q.h3s.conn.ld, n.q.h3s.conn.ld, n.q.log);
    let i = s.q.log.len();
    let now = clamped(t, s.q.h3s.conn.now);
    let mad = ack_tp_in(s.q.log).mad;
    let m = choose|m: LdRun| #[trigger] calm(e, m) && log_ran(m, r, b, i, now) && lossless(m, e.steps.len() as int) && mads_by(m, e.steps.len() as int, mad);
    lemma_calm_floors(e, m, r, b, i, now, s.q.log);
    lemma_heard_floors(n.q, m, i, now);
    lemma_grew_trans(e, m, r);
    lemma_calm_ripe(e, m, r, mad);
    m.steps.len() as int
}

/// The floors where the packets begin.
pub proof fn lemma_calm_floors(e: LdRun, m: LdRun, r: LdRun, b: Seq<TlsCall>, i: nat, now: u64, log: Seq<TlsCall>)
    requires
        ld_ok(r),
        calm(e, m),
        log_ran(m, r, b, i, now),
        log_ext(log, b),
        i == log.len(),
        floors(e),
        named_got(e.now_state(), log),
    ensures
        m.grew(e),
        i <= b.len(),
        floors(m),
        named_got(m.now_state(), b.take(i as int)),
{
    assert(m.grew(e) && forall|v: int| e.steps.len() <= v < m.steps.len() ==> !((#[trigger] m.steps[v]).act is Named) && !(m.steps[v].act is Acked)) by {
        reveal(calm);
    }
    lemma_ran_grew(m, r, b, i, now);
    lemma_before(e, m, r);
    assert(b.take(i as int) =~= log && i <= b.len()) by {
        reveal(log_ext);
    }
    lemma_floors_on(e, m);
    lemma_named_kept(e, m, log);
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// What a connection open at view `k` has taken, in order.
pub proof fn lemma_log_good(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        log_good(run[k].slots[c].q),
{
    hide(server_ok_run);
    lemma_slot_gone(h, cfg, ls, run, units, k, c);
    lemma_slot_told(h, cfg, run, units, k, c);
    let (s, w) = (run[k], led_of(run, units, k).0);
    lemma_told_log(s.hist, s.cfg, w.ls[w.who[c]], s.slots[c].q);
}

proof fn lemma_slot_gone(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        gone_told(run[k].slots[c].q),
{
    hide(server_ok_run);
    let (w, fs) = (led_of(run, units, k).0, whole_of(run, units, k));
    lemma_tally_upto(h, cfg, ls, run, units, k);
    assert(tally_slot(h, cfg, ls[w.who[c]], fs[w.who[c]], run[k].slots[c].q)) by {
        reveal(tally_at);
    }
    reveal(tally_slot);
}

proof fn lemma_slot_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        slot_told(run[k].hist, run[k].cfg, led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]], run[k].slots[c].q),
{
    hide(server_ok_run);
    hide(slot_told);
    let (s, w, fs) = (run[k], led_of(run, units, k).0, whole_of(run, units, k));
    lemma_viewed_seen(h, cfg, run, units, k);
    lemma_good_told(h, cfg, s, w, fs, c);
}

proof fn lemma_good_told(h: Seq<Ev>, cfg: SpecConfig, s: SpecServer, w: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        view_good(h, cfg, s, w, fs),
        w.who.contains_key(c),
    ensures
        slot_told(s.hist, s.cfg, w.ls[w.who[c]], s.slots[c].q),
{
    reveal(view_good);
    reveal(heard_ok);
}

/// ... from what the acts of its life say.
proof fn lemma_told_log(h: Seq<Ev>, cfg: SpecConfig, m: Life, q: SpecQuicServer)
    requires
        slot_told(h, cfg, m, q),
        gone_told(q),
        q.h3s.conn.v_phase_spec() is Open,
    ensures
        log_good(q),
{
    hide(tls::server::spec_on_crypto);
    reveal(log_good);
    assert(acts_ok(q.tls.cfg, q.tls.tp, q.log)) by {
        reveal(told_by);
    }
    reveal(gone_told);
    reveal(ran_ok);
}

/// What the first steps took is the same in the longer history.
proof fn lemma_taken_on(e: LdRun, r: LdRun, i: int)
    requires
        r.grew(e),
        0 <= i <= e.steps.len(),
    ensures
        taken(r, i) == taken(e, i),
    decreases i,
{
    if i > 0 {
        lemma_taken_on(e, r, i - 1);
        lemma_same_step(e, r, i - 1);
    }
}

proof fn lemma_tallied_on(a: Seq<Act>, e: LdRun, r: LdRun)
    requires
        tallied(a, e, e.steps.len() as int),
        r.grew(e),
        r.at(e.steps.len() as int) == e.at(e.steps.len() as int),
    ensures
        tallied(a, r, e.steps.len() as int),
{
    let o = e.steps.len() as int;
    reveal(tallied);
    lemma_taken_on(e, r, o);
    assert forall|n: int| 0 <= n < a.len() && (#[trigger] a[n]) is Persist implies exists|v: int| v < o && #[trigger] shown_by(a, r, n, v) by {
        let v = choose|v: int| v < o && #[trigger] shown_by(a, e, n, v);
        lemma_taken_on(e, r, v + 1);
        lemma_same_step(e, r, v);
        assert(shown_by(a, r, n, v));
    }
}

/// What the first steps decided is the same in the longer history.
pub proof fn lemma_linked_on(a: Seq<Act>, e: LdRun, r: LdRun)
    requires
        linked(a, e, e.steps.len() as int),
        r.grew(e),
    ensures
        linked(a, r, e.steps.len() as int),
{
    let o = e.steps.len() as int;
    reveal(linked);
    reveal(known);
    if o > 0 {
        lemma_same_step(e, r, o - 1);
    } else {
        reveal(LdRun::grew);
    }
    lemma_tallied_on(a, e, r);
    lemma_taken_on(e, r, o);
    assert(r.at(o) == e.at(o));
    assert(counts(a, r, o));
    assert forall|v: int, k: PacketKind, x: int| 0 <= v < o implies #[trigger] acks_at(r, v, k, x) == acks_at(e, v, k, x) && loses_at(r, v, k, x) == loses_at(e, v, k, x)
        && r.at(v) == e.at(v) by {
        lemma_same_step(e, r, v);
    }
    assert forall|k: PacketKind, pn: u64| #[trigger] is_acked(a, k, pn) implies acked(r, o, k).contains(pn) by {
        assert(acked(e, o, k).contains(pn));
        let (v, x) = choose|v: int, x: int| 0 <= v < o && #[trigger] acks_at(e, v, k, x) && e.at(v).fl[sp(k)][x].pn == pn;
        assert(acks_at(r, v, k, x));
    }
    assert forall|u: int, k: PacketKind, y: int| 0 <= u < o && #[trigger] loses_at(r, u, k, y) implies is_lost(a, k, r.at(u).fl[sp(k)][y].pn) && est_of(
        a,
        k,
        r.at(u).fl[sp(k)][y].pn,
    ) == r.at(u).v.rtt[r.at(u).fl[sp(k)][y].path] by {
        lemma_same_step(e, r, u);
        assert(loses_at(e, u, k, y));
    }
    assert forall|k: PacketKind, pn: u64| #[trigger] is_lost(a, k, pn) implies exists|u: int, y: int|
        0 <= u < o && #[trigger] loses_at(r, u, k, y) && r.at(u).fl[sp(k)][y].pn == pn by {
        let (v, x) = choose|v: int, x: int| 0 <= v < o && #[trigger] loses_at(e, v, k, x) && e.at(v).fl[sp(k)][x].pn == pn;
        lemma_same_step(e, r, v);
        assert(loses_at(r, v, k, x));
    }
    assert forall|u: int, k: PacketKind, y: int| 0 <= u < o && #[trigger] acks_at(r, u, k, y) implies is_acked(a, k, r.at(u).fl[sp(k)][y].pn) by {
        lemma_same_step(e, r, u);
        assert(acks_at(e, u, k, y));
    }
}

proof fn lemma_same_step(e: LdRun, r: LdRun, v: int)
    requires
        r.grew(e),
        0 <= v < e.steps.len(),
    ensures
        r.at(v) == e.at(v),
        r.steps[v] == e.steps[v],
        e.steps.len() <= r.steps.len(),
{
    reveal(LdRun::grew);
    let o = e.steps.len() as int;
    assert(r.steps.subrange(0, o) == e.steps);
    assert(r.steps.subrange(0, o)[v] == r.steps[v]);
    if v > 0 {
        assert(r.steps.subrange(0, o)[v - 1] == r.steps[v - 1]);
    }
}

/// The packets that a call hears hold no PATH_RESPONSE.
#[verifier::spinoff_prover]
proof fn lemma_heard_plain(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, x: Addr)
    requires
        unit_at(h, old, u, new, w, w2),
        acts_as(w2, acts_next(old, u, new, w)),
        w.who.contains_key(c) && w2.who.contains_key(c),
        hears(old, u, new, c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, w2, w2.who[c], x),
        ld_ok(new.slots[c].q.h3s.conn.ld),
    ensures
        heard_on(old.slots[c].q, new.slots[c].q, old.last_now),
        !(u is Transmit),
        forall|k: int| old.slots[c].q.log.len() <= k < new.slots[c].q.log.len() && (#[trigger] new.slots[c].q.log[k]) is Got ==> no_reply(
            new.slots[c].q.log[k]->Got_p.frames,
        ),
{
    hide(delivered);
    let j = w.who[c];
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    lemma_same_who(h, old, u, new, w, w2, c);
    assert(unit_ok(old, u, new) && unit_turn(old, u) && world_ok(old, w)) by {
        reveal(unit_at);
    }
    assert(p.h3s.conn.rs is Some) by {
        lemma_unit_before(h, old, u, new, w, w2, c);
        reveal(crate::recs::conn_rec);
    }
    let ss = lemma_more_heard(old, u, new, w, w2, c);
    let at = if u is Datagram { old.hist.len() as int } else { stash_ix(old.hist, w.owner, j, old.slots[c]) };
    let ys = heard_more(w.ls[j], p.log, q.log, at, draw_ix(old.hist));
    assert(homebody(h, w2.ls[j].acts, x)) by {
        reveal(stayed);
    }
    let n = w.ls[j].acts.len() as int;
    lemma_home_skip(h, w2.ls[j].acts, n, x);
    lemma_home_skip(h, w2.ls[j].acts.skip(n), ys.len() as int, x);
    assert(w2.ls[j].acts.skip(n).take(ys.len() as int) =~= ys);
    lemma_heard_ran(old, u, new, c);
    assert(!(u is Transmit)) by {
        reveal(hears);
    }
    assert forall|k: int| p.log.len() <= k < q.log.len() && (#[trigger] q.log[k]) is Got implies no_reply(q.log[k]->Got_p.frames) by {
        lemma_heard_home(h, q.log, p.log.len() as int, at, draw_ix(old.hist), w.ls[j].acts.len(), x, k);
    }
}

/// What a unit's acts, woven, go by, of a slot that was there.
#[verifier::spinoff_prover]
proof fn lemma_lasting_on(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, l: Life, a: Seq<Act>, t: u64, c: ConnId, x: Addr) -> (p: int)
    requires
        unit_at(h, old, u, new, w, w2),
        acts_as(w2, acts_next(old, u, new, w)),
        w.who.contains_key(c) && w2.who.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, w2, w2.who[c], x),
        ld_ok(new.slots[c].q.h3s.conn.ld),
        homed(new.slots[c].q.h3s.conn.ld, 0),
        viewed(h, cfg, l, old.slots[c], a, t, x),
        lasting_slot(h, cfg, l, a, old.slots[c].q),
        log_good(old.slots[c].q),
        log_good(new.slots[c].q),
    ensures
        ({
            let (e, r) = (old.slots[c].q.h3s.conn.ld, new.slots[c].q.h3s.conn.ld);
            let xs = w2.ls[w.who[c]].acts.skip(w.ls[w.who[c]].acts.len() as int);
            &&& lasting_from(h, cfg, l, r, u is Transmit, e.steps.len() as int, a, xs, x, p, e.now_state().v.rtt[0], ack_tp_in(old.slots[c].q.log).mad)
            &&& floors(r)
            &&& named_got(r.now_state(), new.slots[c].q.log)
        }),
{
    let (s, n) = (old.slots[c], new.slots[c]);
    let (e, r) = (s.q.h3s.conn.ld, n.q.h3s.conn.ld);
    let xs = w2.ls[w.who[c]].acts.skip(w.ls[w.who[c]].acts.len() as int);
    let o = e.steps.len() as int;
    let mad = ack_tp_in(s.q.log).mad;
    lemma_same_who(h, old, u, new, w, w2, c);
    lemma_unit_before(h, old, u, new, w, w2, c);
    assert(unit_ok(old, u, new) && unit_turn(old, u) && world_ok(old, w)) by {
        reveal(unit_at);
    }
    assert(linked(a, e, o) && all_lasting(h, cfg, l, a) && floors(e) && named_got(e.now_state(), s.q.log)) by {
        reveal(lasting_slot);
    }
    lemma_good_ordered(s.q);
    assert(level(h, cfg, l, a, x, e.now_state().v.rtt[0], mad)) by {
        reveal(home_slot);
        reveal(sync);
        reveal(level);
    }
    let p = if hears(old, u, new, c) {
        lemma_heard_plain(h, old, u, new, w, w2, c, x);
        assert(r.grew(e)) by {
            lemma_heard_grew(s.q, n.q, old.last_now);
        }
        let p = lemma_heard_went(s, n, old.last_now);
        assert(marks_in(xs, false, 0) == 0);
        p
    } else {
        lemma_unit_quiet(old, u, new, c);
        lemma_quiet_went(s, n);
        lemma_more_quiet(old, u, new, w, w2, c);
        assert(all_said(xs)) by {
            assert forall|v: int| 0 <= v < xs.len() implies even_act(#[trigger] xs[v]) by {
                if !(u is Observe && u->e is Clock) {
                    assert(crate::home_run::sent_or_said(xs[v]));
                }
            }
        }
        r.steps.len() as int
    };
    lemma_linked_on(a, e, r);
    reveal(lasting_from);
    p
}

proof fn lemma_heard_grew(a: SpecQuicServer, b: SpecQuicServer, t: u64)
    requires
        heard_on(a, b, t),
        b.h3s.conn.v_phase_spec() is Open,
        forall|k: int| a.log.len() <= k < b.log.len() && (#[trigger] b.log[k]) is Got ==> no_reply(b.log[k]->Got_p.frames),
    ensures
        b.h3s.conn.ld.grew(a.h3s.conn.ld),
{
    let (e, r) = (a.h3s.conn.ld, b.h3s.conn.ld);
    let now = clamped(t, a.h3s.conn.now);
    let m = choose|m: LdRun| #[trigger] calm(e, m) && log_ran(m, r, b.log, a.log.len(), now) && lossless(m, e.steps.len() as int) && mads_by(m, e.steps.len() as int, ack_tp_in(a.log).mad);
    assert(m.grew(e)) by {
        reveal(calm);
    }
    crate::home_run::lemma_ran_unreset(m, r, b.log, a.log.len(), now);
    lemma_grew_trans(e, m, r);
}

/// A unit keeps it for a slot that was there and is open.
#[verifier::spinoff_prover]
proof fn lemma_unit_lasting(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i + 1).0.who[c], x),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open ==> lasting_slot(
            h,
            cfg,
            ls[led_of(run, units, i).0.who[c]],
            whole_of(run, units, i)[led_of(run, units, i).0.who[c]],
            run[i].slots[c].q,
        ),
    ensures
        ({
            let j = led_of(run, units, i + 1).0.who[c];
            lasting_slot(h, cfg, ls[j], whole_of(run, units, i + 1)[j], run[i + 1].slots[c].q)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let j = w.who[c];
    let (a, s, n) = (fs[j], old.slots[c], new.slots[c]);
    let (e, r) = (s.q.h3s.conn.ld, n.q.h3s.conn.ld);
    let o = e.steps.len() as int;
    lemma_unit_at(h, cfg, run, units, i);
    lemma_cfg_upto(h, cfg, run, units, i);
    lemma_seen_at(h, cfg, run, units, i);
    lemma_view_back(h, cfg, ls, run, units, i, c, x);
    lemma_view_stayed(h, cfg, ls, run, units, i + 1, c, x);
    lemma_viewed(h, cfg, ls, run, units, i, c, x);
    lemma_log_good(h, cfg, ls, run, units, i, c);
    lemma_log_good(h, cfg, ls, run, units, i + 1, c);
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    lemma_next_woven(h, old, u, new, w, w2, fs, c, x);
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(led_next);
    }
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    lemma_same_who(h, old, u, new, w, w2, c);
    assert(whole_of(run, units, i + 1)[j] == woven(r, n.addrs, u is Transmit, o, a, xs));
    assert(homed(r, 0)) by {
        reveal(stayed_by);
    }
    let p = lemma_lasting_on(h, cfg, old, u, new, w, w2, ls[j], a, old.last_now, c, x);
    lemma_lasting_woven(h, cfg, ls[j], r, u is Transmit, o, a, xs, n.addrs, x, p, e.now_state().v.rtt[0], ack_tp_in(s.q.log).mad);
    reveal(lasting_slot);
}

/// ... and gives it to a slot that the datagram made.
#[verifier::spinoff_prover]
proof fn lemma_born_lasting(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        !led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i + 1).0.who[c], x),
    ensures
        ({
            let j = led_of(run, units, i + 1).0.who[c];
            lasting_slot(h, cfg, ls[j], whole_of(run, units, i + 1)[j], run[i + 1].slots[c].q)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let j = w2.who[c];
    let (n, q) = (new.slots[c], new.slots[c].q);
    let r = q.h3s.conn.ld;
    let b = Seq::<Act>::empty();
    lemma_unit_at(h, cfg, run, units, i);
    lemma_cfg_upto(h, cfg, run, units, i);
    lemma_seen_at(h, cfg, run, units, i);
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(led_next);
    }
    lemma_view_stayed(h, cfg, ls, run, units, i + 1, c, x);
    lemma_log_good(h, cfg, ls, run, units, i + 1, c);
    lemma_born_given(h, old, u, new, w, w2, c, x);
    lemma_unit_new(h, old, u, new, w, w2, c);
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    lemma_next_woven(h, old, u, new, w, w2, fs, c, x);
    let xs = w2.ls[j].acts.skip(0);
    assert(whole_of(run, units, i + 1)[j] == woven(r, n.addrs, u is Transmit, 0, b, xs));
    lemma_born_from(h, cfg, ls[j], r, u is Transmit, xs, x);
    lemma_lasting_woven(h, cfg, ls[j], r, u is Transmit, 0, b, xs, n.addrs, x, 0, r.at(0).v.rtt[0], 0);
    reveal(lasting_slot);
}

/// The first datagram's packets.
proof fn lemma_born_given(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, x: Addr)
    requires
        unit_at(h, old, u, new, w, w2),
        acts_as(w2, acts_next(old, u, new, w)),
        old.hist.len() > 0 && old.hist[0] is Start,
        !w.who.contains_key(c) && w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, w2, w2.who[c], x),
        log_good(new.slots[c].q),
        ld_ok(new.slots[c].q.h3s.conn.ld),
    ensures
        floors(new.slots[c].q.h3s.conn.ld),
        named_got(new.slots[c].q.h3s.conn.ld.now_state(), new.slots[c].q.log),
        unpumped_from(new.slots[c].q.h3s.conn.ld, 0),
        w2.who[c] >= w.ls.len(),
{
    lemma_born_plain(h, old, u, new, w, w2, c, x);
    lemma_unit_new(h, old, u, new, w, w2, c);
    let o = lemma_accept_says(old, u, new, c);
    lemma_born_floors(new.slots[c].q, o, u->Datagram_now);
}

/// ... hold no PATH_RESPONSE.
#[verifier::spinoff_prover]
proof fn lemma_born_plain(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, x: Addr)
    requires
        unit_at(h, old, u, new, w, w2),
        acts_as(w2, acts_next(old, u, new, w)),
        old.hist.len() > 0 && old.hist[0] is Start,
        !w.who.contains_key(c) && w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, w2, w2.who[c], x),
    ensures
        1 <= new.slots[c].q.log.len(),
        forall|k: int| 1 <= k < new.slots[c].q.log.len() && (#[trigger] new.slots[c].q.log[k]) is Got ==> no_reply(new.slots[c].q.log[k]->Got_p.frames),
        w2.who[c] >= w.ls.len(),
{
    let (j, q) = (w2.who[c], new.slots[c].q);
    let ss = lemma_born_place(h, old, u, new, w, w2, c, x);
    lemma_unit_new(h, old, u, new, w, w2, c);
    let o = lemma_accept_says(old, u, new, c);
    lemma_born_len(q.log, u->Datagram_d, u->Datagram_rnd.tls);
    lemma_plain_log(h, q.log, w2.ls[j].acts, old.hist.len() as int, draw_ix(old.hist), x);
}

proof fn lemma_plain_log(h: Seq<Ev>, log: Seq<TlsCall>, a: Seq<Act>, at: int, rd: int, x: Addr)
    requires
        homebody(h, a, x),
        log_acts(log, 1, log.len() as int, at, rd, 0).is_prefix_of(a),
    ensures
        forall|k: int| 1 <= k < log.len() && (#[trigger] log[k]) is Got ==> no_reply(log[k]->Got_p.frames),
{
    let ys = log_acts(log, 1, log.len() as int, at, rd, 0);
    lemma_home_skip(h, a, ys.len() as int, x);
    assert(a.take(ys.len() as int) =~= ys);
    assert forall|k: int| 1 <= k < log.len() && (#[trigger] log[k]) is Got implies no_reply(log[k]->Got_p.frames) by {
        lemma_heard_home(h, log, 1, at, rd, 0, x, k);
    }
}

pub proof fn lemma_born_len(log: Seq<TlsCall>, d: Seq<u8>, rt: Seq<u8>)
    requires
        quictls::api_spec::qs_heard::born_by(log, d, rt),
    ensures
        1 <= log.len(),
{
    reveal(quictls::api_spec::qs_heard::born_by);
    reveal(quictls::api_spec::qs_taken::first_entry);
}

pub proof fn lemma_born_floors(q: SpecQuicServer, o: LdRun, now: u64)
    requires
        o.steps.len() == 0,
        log_ran(o, q.h3s.conn.ld, q.log, 1, now),
        1 <= q.log.len(),
        log_good(q),
        ld_ok(q.h3s.conn.ld),
    ensures
        floors(q.h3s.conn.ld),
        named_got(q.h3s.conn.ld.now_state(), q.log),
        unpumped_from(q.h3s.conn.ld, 0),
{
    lemma_floors_new(o);
    assert(named_got(o.now_state(), q.log.take(1))) by {
        reveal(named_got);
    }
    lemma_heard_floors(q, o, 1, now);
    reveal(unpumped_from);
}

proof fn lemma_born_from(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, tx: bool, xs: Seq<Act>, x: Addr)
    requires
        ld_ok(r),
        unpumped_from(r, 0),
    ensures
        lasting_from(h, cfg, l, r, tx, 0, Seq::empty(), xs, x, 0, r.at(0).v.rtt[0], 0),
{
    assert(n_sent(r, 0) == 0) by {
        assert(r.steps.take(0) =~= Seq::<LdStep>::empty());
        reveal_with_fuel(sents, 1);
    }
    lemma_linked_none(r, 0);
    lemma_nth_mono(r.steps, tx, 0, 0, 0);
    reveal(all_lasting);
    reveal(lasting_from);
}

pub proof fn lemma_put_all_lasting(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, xs: Seq<Act>)
    requires
        all_lasting(h, cfg, l, b),
    ensures
        all_lasting(h, cfg, l, put_all(b, xs)),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let a = put_all(b, xs.drop_last());
        let y = xs.last();
        lemma_put_all_lasting(h, cfg, l, b, xs.drop_last());
        if !is_rec(y) {
            let ys = seq![moved(a, y)];
            assert(put(a, y) =~= a + ys);
            lemma_lasting_more(h, cfg, l, a, ys);
        }
    }
}

/// ... of a life whose connection is not open after the unit.
#[verifier::spinoff_prover]
proof fn lemma_lasting_closed(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        !(led(led_of(run, units, i + 1).0, j) && run[i + 1].slots[leader(led_of(run, units, i + 1).0, j)].q.h3s.conn.v_phase_spec() is Open),
        ({
            let (w, fs) = (led_of(run, units, i).0, whole_of(run, units, i));
            j < w.ls.len() ==> {
                &&& stayed(h, w, j, x)
                &&& tps_as(w, ls)
                &&& all_lasting(h, cfg, ls[j], fs[j])
                &&& forall|c: ConnId| #[trigger] w.who.contains_key(c) && w.who[c] == j && run[i].slots[c].q.h3s.conn.v_phase_spec() is Open
                    ==> lasting_slot(h, cfg, ls[j], fs[j], run[i].slots[c].q)
            }
        }),
    ensures
        all_lasting(h, cfg, ls[j], whole_of(run, units, i + 1)[j]),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    lemma_unit_at(h, cfg, run, units, i);
    let (b, n) = if j < w.ls.len() { (fs[j], w.ls[j].acts.len() as int) } else { (Seq::empty(), 0) };
    let xs = w2.ls[j].acts.skip(n);
    let ended = u is Transmit && j < w.ls.len() && w.who.contains_key(u->Transmit_slot) && w.who[u->Transmit_slot] == j
        && old.slots[u->Transmit_slot].q.h3s.conn.v_phase_spec() is Open && !(new.slots[u->Transmit_slot].q.h3s.conn.v_phase_spec() is Open);
    if ended {
        let c = u->Transmit_slot;
        assert(lasting_slot(h, cfg, ls[j], fs[j], old.slots[c].q));
        crate::ending_home::lemma_ended_lasting(h, cfg, ls, run, units, i, c, x);
    } else if crate::ending_heard::cuts_here(old, u, new, w2, j) {
        let c = leader(w2, j);
        crate::home_fired::lemma_cut_view(h, cfg, ls, run, units, i, j, x);
        assert(j < w.ls.len() && w.who.contains_key(c) && w.who[c] == j && run[i].slots[c].q.h3s.conn.v_phase_spec() is Open);
        assert(lasting_slot(h, cfg, ls[j], fs[j], run[i].slots[c].q));
        lemma_cut_lasting(h, cfg, ls, run, units, i, j, x);
    } else {
        assert(!crate::judged_run::ends_here(old, u, new, w2, j)) by {
            if crate::judged_run::ends_here(old, u, new, w2, j) {
                lemma_transmit_acts(h, cfg, run, units, i, j);
                assert(w2.who[leader(w2, j)] == j);
            }
        }
        crate::judged_run::lemma_put_shape(old, u, new, w, w2, fs, j);
        assert(all_lasting(h, cfg, ls[j], b)) by {
            if j >= w.ls.len() {
                reveal(all_lasting);
            }
        }
        lemma_put_all_lasting(h, cfg, ls[j], b, xs);
    }
}

/// ... or that a datagram ended: the controller took no packet up to the ending one.
#[verifier::spinoff_prover]
proof fn lemma_cut_lasting(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        crate::ending_heard::cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
        ({
            let (w, fs) = (led_of(run, units, i).0, whole_of(run, units, i));
            j < w.ls.len() ==> {
                &&& all_lasting(h, cfg, ls[j], fs[j])
                &&& lasting_slot(h, cfg, ls[j], fs[j], run[i].slots[leader(led_of(run, units, i + 1).0, j)].q)
            }
        }),
    ensures
        all_lasting(h, cfg, ls[j], whole_of(run, units, i + 1)[j]),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let c = leader(w2, j);
    crate::home_fired::lemma_cut_view(h, cfg, ls, run, units, i, j, x);
    lemma_cut_apart(h, cfg, ls, run, units, i, j, x);
    let (e, z) = (old.slots[c].q.h3s.conn.ld, weave_ld(old, u, new, c));
    let b = fs[j];
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    lemma_unit_at(h, cfg, run, units, i);
    crate::ending_heard::lemma_cuts_shape(h, old, u, new, w, w2, fs, j);
    crate::judged_run::lemma_judged_upto(h, cfg, run, units, i);
    crate::woven::lemma_wholes_upto(h, cfg, run, units, i, i);
    crate::ending_heard::lemma_cut_starts(h, old, u, new, w, w2, fs, j);
    crate::home_cc::lemma_view_stayed(h, cfg, ls, run, units, i, c, x);
    assert(homebody(h, b, x)) by {
        reveal(crate::home_cc::stayed_by);
    }
    lemma_cut_homebody(h, old, u, new, w, w2, j, x);
    let (p, mad) = lemma_cut_from_at(h, cfg, ls, run, units, i, j, x);
    lemma_cut_woven_lasting(h, cfg, ls[j], e, z, new.slots[c].addrs, b, xs, x, old.slots[c].q, p, mad);
}

/// Where the history before the ending packet takes its first frame at the earliest: at once for a datagram, and after the backlog's step
/// for a pump, which took that step by the view's estimate.
#[verifier::spinoff_prover]
proof fn lemma_cut_from_at(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr) -> (res: (int, u64))
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        crate::ending_heard::cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
        ({
            let (w, fs) = (led_of(run, units, i).0, whole_of(run, units, i));
            j < w.ls.len() ==> lasting_slot(h, cfg, ls[j], fs[j], run[i].slots[leader(led_of(run, units, i + 1).0, j)].q)
        }),
    ensures
        ({
            let c = leader(led_of(run, units, i + 1).0, j);
            let e = run[i].slots[c].q.h3s.conn.ld;
            let z = weave_ld(run[i], units[i], run[i + 1], c);
            let b = whole_of(run, units, i)[j];
            let w = led_of(run, units, i).0;
            let xs = led_of(run, units, i + 1).0.ls[j].acts.skip(w.ls[j].acts.len() as int);
            let (p, mad) = res;
            &&& e.steps.len() <= p <= stop(z, false, e.steps.len() as int, xs, 0)
            &&& unpumped_from(z, p)
            &&& p > e.steps.len() ==> level(h, cfg, ls[j], b, x, e.now_state().v.rtt[0], mad) && ripe_in(z, e.steps.len() as int,
                z.steps.len() as int, e.now_state().v.rtt[0], mad)
        }),
{
    if units[i] is Datagram {
        lemma_cut_from_dgram(h, cfg, ls, run, units, i, j, x)
    } else {
        assert(units[i] is Pump);
        lemma_cut_from_pump(h, cfg, ls, run, units, i, j, x)
    }
}

/// ... of a datagram.
#[verifier::spinoff_prover]
proof fn lemma_cut_from_dgram(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr) -> (res: (int, u64))
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        crate::ending_heard::cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
        ({
            let (w, fs) = (led_of(run, units, i).0, whole_of(run, units, i));
            j < w.ls.len() ==> lasting_slot(h, cfg, ls[j], fs[j], run[i].slots[leader(led_of(run, units, i + 1).0, j)].q)
        }),
        units[i] is Datagram,
    ensures
        ({
            let c = leader(led_of(run, units, i + 1).0, j);
            let e = run[i].slots[c].q.h3s.conn.ld;
            let z = weave_ld(run[i], units[i], run[i + 1], c);
            let b = whole_of(run, units, i)[j];
            let w = led_of(run, units, i).0;
            let xs = led_of(run, units, i + 1).0.ls[j].acts.skip(w.ls[j].acts.len() as int);
            let (p, mad) = res;
            &&& e.steps.len() <= p <= stop(z, false, e.steps.len() as int, xs, 0)
            &&& unpumped_from(z, p)
            &&& p > e.steps.len() ==> level(h, cfg, ls[j], b, x, e.now_state().v.rtt[0], mad) && ripe_in(z, e.steps.len() as int,
                z.steps.len() as int, e.now_state().v.rtt[0], mad)
        }),
{
    lemma_dgram_untaken(h, cfg, ls, run, units, i, j, x);
    let c = leader(led_of(run, units, i + 1).0, j);
    (run[i].slots[c].q.h3s.conn.ld.steps.len() as int, 0)
}

/// The history before a datagram's ending packet takes no step of the backlog's.
#[verifier::spinoff_prover]
proof fn lemma_dgram_untaken(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        crate::ending_heard::cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
        units[i] is Datagram,
    ensures
        ({
            let c = leader(led_of(run, units, i + 1).0, j);
            let e = run[i].slots[c].q.h3s.conn.ld;
            let z = weave_ld(run[i], units[i], run[i + 1], c);
            let w = led_of(run, units, i).0;
            let xs = led_of(run, units, i + 1).0.ls[j].acts.skip(w.ls[j].acts.len() as int);
            &&& e.steps.len() <= stop(z, false, e.steps.len() as int, xs, 0)
            &&& unpumped_from(z, e.steps.len() as int)
        }),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let c = leader(w2, j);
    crate::home_fired::lemma_cut_view(h, cfg, ls, run, units, i, j, x);
    let z = weave_ld(run[i], units[i], run[i + 1], c);
    let o = run[i].slots[c].q.h3s.conn.ld.steps.len() as int;
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    lemma_rx_unpumped(z, o, xs);
}

/// ... of a pump.
#[verifier::spinoff_prover]
proof fn lemma_cut_from_pump(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr) -> (res: (int, u64))
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        crate::ending_heard::cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
        ({
            let (w, fs) = (led_of(run, units, i).0, whole_of(run, units, i));
            j < w.ls.len() ==> lasting_slot(h, cfg, ls[j], fs[j], run[i].slots[leader(led_of(run, units, i + 1).0, j)].q)
        }),
        units[i] is Pump,
    ensures
        ({
            let c = leader(led_of(run, units, i + 1).0, j);
            let e = run[i].slots[c].q.h3s.conn.ld;
            let z = weave_ld(run[i], units[i], run[i + 1], c);
            let b = whole_of(run, units, i)[j];
            let w = led_of(run, units, i).0;
            let xs = led_of(run, units, i + 1).0.ls[j].acts.skip(w.ls[j].acts.len() as int);
            let (p, mad) = res;
            &&& e.steps.len() <= p <= stop(z, false, e.steps.len() as int, xs, 0)
            &&& unpumped_from(z, p)
            &&& p > e.steps.len() ==> level(h, cfg, ls[j], b, x, e.now_state().v.rtt[0], mad) && ripe_in(z, e.steps.len() as int,
                z.steps.len() as int, e.now_state().v.rtt[0], mad)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let c = leader(led_of(run, units, i + 1).0, j);
    let b = whole_of(run, units, i)[j];
    lemma_unit_is_ok(h, cfg, run, units, i);
    lemma_cut_who(h, cfg, ls, run, units, i, j, x);
    crate::home_room::lemma_has_rs(h, cfg, run, units, i, c);
    crate::home_fired::lemma_viewed(h, cfg, ls, run, units, i, c, x);
    assert(home_slot(h, cfg, ls[j], old.slots[c], b, old.last_now, x) && lone(old.slots[c].q, 0)) by {
        reveal(home_slot);
    }
    lemma_log_good(h, cfg, ls, run, units, i, c);
    assert(floors(old.slots[c].q.h3s.conn.ld) && named_got(old.slots[c].q.h3s.conn.ld.now_state(), old.slots[c].q.log)) by {
        reveal(lasting_slot);
    }
    lemma_good_ordered(old.slots[c].q);
    assert(level(h, cfg, ls[j], b, x, old.slots[c].q.h3s.conn.ld.now_state().v.rtt[0], ack_tp_in(old.slots[c].q.log).mad)) by {
        reveal(crate::home_fired::viewed);
        reveal(home_slot);
        reveal(sync);
        reveal(level);
    }
    let p = lemma_pump_from(h, cfg, ls[j], old, u, new, c, b, x);
    let xs = led_of(run, units, i + 1).0.ls[j].acts.skip(led_of(run, units, i).0.ls[j].acts.len() as int);
    assert(marks_in(xs, false, 0) == 0);
    (p, ack_tp_in(old.slots[c].q.log).mad)
}

/// A life that a unit ends was there before it, at its leading connection.
#[verifier::spinoff_prover]
proof fn lemma_cut_who(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        crate::ending_heard::cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
    ensures
        ({
            let w = led_of(run, units, i).0;
            let c = leader(led_of(run, units, i + 1).0, j);
            &&& j < w.ls.len() && w.who.contains_key(c) && w.who[c] == j
            &&& tps_as(w, ls) && stayed(h, w, j, x)
            &&& run[i].slots[c].q.h3s.conn.v_phase_spec() is Open
        }),
{
    hide(server_ok_run);
    crate::home_fired::lemma_cut_view(h, cfg, ls, run, units, i, j, x);
}

/// A unit of the run is a step of the server's.
#[verifier::spinoff_prover]
proof fn lemma_unit_is_ok(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        unit_ok(run[i], units[i], run[i + 1]),
{
    lemma_unit_at(h, cfg, run, units, i);
    reveal(unit_at);
}

/// Steps of packets received take none of the backlog's.
#[verifier::spinoff_prover]
proof fn lemma_rx_unpumped(z: LdRun, o: int, xs: Seq<Act>)
    requires
        0 <= o <= z.steps.len(),
        forall|v: int| o <= v < z.steps.len() ==> rx_step((#[trigger] z.steps[v]).act),
    ensures
        unpumped_from(z, o),
        o <= stop(z, false, o, xs, 0),
{
    assert(unpumped_from(z, o)) by {
        reveal(unpumped_from);
        assert forall|v: int| o <= v < z.steps.len() implies !((#[trigger] z.steps[v]).act is Pump) by {
            assert(rx_step(z.steps[v].act));
        }
    }
    crate::judged_run::lemma_nth_mono(z.steps, false, o, 0, 0);
    assert(marks_in(xs, false, 0) == 0);
}

/// ... of a pump, from the slot alone.
#[verifier::spinoff_prover]
proof fn lemma_pump_from(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, b: Seq<Act>, x: Addr) -> (p: int)
    requires
        unit_ok(old, u, new),
        u is Pump,
        ending_unit(old, new, c),
        crate::woven::pump_there(old, u->Pump_now, new, c),
        lone(old.slots[c].q, 0),
        old.slots[c].q.h3s.conn.rs is Some,
        level(h, cfg, l, b, x, old.slots[c].q.h3s.conn.ld.now_state().v.rtt[0], ack_tp_in(old.slots[c].q.log).mad),
        floors(old.slots[c].q.h3s.conn.ld),
        ordered(old.slots[c].q.h3s.conn.ld.now_state()),
    ensures
        ({
            let e = old.slots[c].q.h3s.conn.ld;
            let z = crate::woven::pump_ld(old, u->Pump_now, new, c);
            let mad = ack_tp_in(old.slots[c].q.log).mad;
            &&& e.steps.len() <= p <= nth_mark(z.steps, false, e.steps.len() as int, 0)
            &&& unpumped_from(z, p)
            &&& ripe_in(z, e.steps.len() as int, z.steps.len() as int, e.now_state().v.rtt[0], mad)
        }),
{
    hide(unit_ok);
    let (k, m) = crate::ending_heard::lemma_pump_cut_there(old, u, new, c);
    let s = old.slots[c];
    let z = crate::woven::pump_ld(old, u->Pump_now, new, c);
    let log = new.slots[c].q.log.take(k);
    lemma_pump_run(s.q.h3s.conn.ld, m, z, log, s.q.log.len(), clamped(u->Pump_now, s.q.h3s.conn.now), ack_tp_in(s.q.log).mad)
}

/// The steps of the history `z` that went on by the backlog's step to `m`, and then by a log's entries.
#[verifier::spinoff_prover]
proof fn lemma_pump_run(e: LdRun, m: LdRun, z: LdRun, log: Seq<TlsCall>, i: nat, now: u64, mad: u64) -> (p: int)
    requires
        ld_ok(z),
        homed(z, 0),
        z.grew(e),
        calm(e, m),
        mads_by(m, e.steps.len() as int, mad),
        log_ran(m, z, log, i, now),
        floors(e),
        ordered(e.now_state()),
    ensures
        e.steps.len() <= p <= nth_mark(z.steps, false, e.steps.len() as int, 0),
        unpumped_from(z, p),
        ripe_in(z, e.steps.len() as int, z.steps.len() as int, e.now_state().v.rtt[0], mad),
{
    let (o, p) = (e.steps.len() as int, m.steps.len() as int);
    assert(m.grew(e)) by {
        reveal(calm);
    }
    lemma_log_unpumped(m, z, log, i, now);
    lemma_ran_grew(m, z, log, i, now);
    assert(unpumped_from(z, p) && e.steps.len() <= p <= z.steps.len()) by {
        reveal(unpumped_from);
        reveal(LdRun::grew);
    }
    assert forall|v: int| o <= v < p implies !((#[trigger] z.steps[v]).act is Named) && !(z.steps[v].act is Acked) && !(z.steps[v].act is Sample) && !(
    z.steps[v].act is Reset) && (z.steps[v].act matches LdAct::Pump { mad: g, .. } ==> g == mad) by {
        assert(z.steps[v] == m.steps[v]) by {
            reveal(LdRun::grew);
            assert(z.steps.subrange(0, p)[v] == z.steps[v]);
        }
        reveal(calm);
        reveal(mads_by);
    }
    lemma_ripe_in(e, z, p, mad);
    lemma_no_named(z.steps, o, p);
    p
}

/// The entries of a log take no step of the backlog's.
proof fn lemma_log_unpumped(o: LdRun, n: LdRun, b: Seq<TlsCall>, i: nat, now: u64)
    requires
        log_ran(o, n, b, i, now),
    ensures
        unpumped(o, n),
    decreases b.len(),
{
    reveal_with_fuel(log_ran, 1);
    if b.len() <= i {
        lemma_idle_unpumped(o, n);
    } else {
        let m = choose|m: LdRun| log_ran(o, m, b.drop_last(), i, now) && #[trigger] entry_ran(m, n, b.drop_last(), b.last(), now);
        lemma_log_unpumped(o, m, b.drop_last(), i, now);
        lemma_ran_grew(o, m, b.drop_last(), i, now);
        match b.last() {
            TlsCall::Got { p, seen, .. } => {
                let xs = quic::api_spec::ld_frames::of_kind(p.kind, p.frames);
                let tp = ack_tp_in(b.drop_last().take(seen as int));
                lemma_frames_unpumped(m, n, xs, now, tp);
                lemma_frames_grew(m, n, xs, now, tp);
            },
            _ => {
                lemma_idle_unpumped(m, n);
                lemma_idle_grew(m, n);
            },
        }
        lemma_unpumped_cat(o, m, n);
    }
}

/// What the unit did of the life went to the client's address.
#[verifier::spinoff_prover]
proof fn lemma_cut_homebody(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, j: int, x: Addr)
    requires
        unit_at(h, old, u, new, w, w2),
        0 <= j < w.ls.len() && j < w2.ls.len(),
        stayed(h, w2, j, x),
    ensures
        homebody(h, w2.ls[j].acts.skip(w.ls[j].acts.len() as int), x),
{
    assert(grows(w.ls, w2.ls)) by {
        reveal(unit_at);
    }
    assert(life_grows(w.ls[j], w2.ls[j]));
    assert(homebody(h, w2.ls[j].acts, x)) by {
        reveal(stayed);
    }
    crate::home_unit::lemma_home_skip(h, w2.ls[j].acts, w.ls[j].acts.len() as int, x);
}

/// The packets of the whole life are apart.
#[verifier::spinoff_prover]
proof fn lemma_cut_apart(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
    ensures
        apart_all(pkts(h, whole_of(run, units, i + 1)[j])),
{
    hide(server_ok_run);
    let (new, w2) = (run[i + 1], led_of(run, units, i + 1).0);
    crate::home_rtt::lemma_cfg_upto(h, cfg, run, units, i + 1);
    crate::home_rtt::lemma_seen_at(h, cfg, run, units, i + 1);
    crate::home_pto::lemma_view_in(h, cfg, run, units, i + 1);
    crate::home_pto::lemma_view_rises(h, cfg, ls[j], new, w2, whole_of(run, units, i + 1), j);
    crate::home_full::lemma_rise_apart(h, Life { acts: whole_of(run, units, i + 1)[j], ..ls[j] });
}

/// ... of the histories alone.
#[verifier::spinoff_prover]
proof fn lemma_cut_woven_lasting(h: Seq<Ev>, cfg: SpecConfig, l: Life, e: LdRun, z: LdRun, addrs: Map<PathId, Addr>, b: Seq<Act>, xs: Seq<Act>, x: Addr, q: SpecQuicServer, p: int, mad: u64)
    requires
        e == q.h3s.conn.ld,
        // no step of the backlog's from `p` on, and no frame's mark before it
        e.steps.len() <= p,
        unpumped_from(z, p),
        p <= stop(z, false, e.steps.len() as int, xs, 0),
        p > e.steps.len() ==> level(h, cfg, l, b, x, e.now_state().v.rtt[0], mad) && ripe_in(z, e.steps.len() as int, z.steps.len() as int,
            e.now_state().v.rtt[0], mad),
        lasting_slot(h, cfg, l, b, q),
        starts_at(h, z, false, e.steps.len() as int, b, xs, addrs),
        ld_ok(z),
        homed(z, 0),
        unreset(z),
        z.grew(e),
        0 <= e.steps.len() <= z.steps.len(),
        forall|v: int| e.steps.len() <= v < z.steps.len() ==> rx_step((#[trigger] z.steps[v]).act) || z.steps[v].act is Pump,
        one_addr(addrs, 0, x),
        homebody(h, b, x),
        homebody(h, xs, x),
        apart_all(pkts(h, woven(z, addrs, false, e.steps.len() as int, b, xs))),
    ensures
        all_lasting(h, cfg, l, woven(z, addrs, false, e.steps.len() as int, b, xs)),
{
    let o = e.steps.len() as int;
    let g = woven(z, addrs, false, o, b, xs);
    assert(linked(b, e, o) && all_lasting(h, cfg, l, b)) by {
        reveal(lasting_slot);
    }
    lemma_linked_on(b, e, z);
    let rtt = e.now_state().v.rtt[0];
    assert(lasting_from(h, cfg, l, z, false, o, b, xs, x, p, rtt, mad)) by {
        reveal(lasting_from);
    }
    crate::home_rtt::lemma_woven_home(h, z, addrs, false, o, b, xs, x);
    assert(homebody(h, g, x)) by {
        lemma_goes_home(h, b, g, x);
    }
    crate::home_run::lemma_slot_zero();
    assert(slot_addr(addrs, 0) == x) by {
        assert(holds_slot(addrs, 0, 0));
    }
    assert(stayed_by(h, g, z, addrs, x)) by {
        reveal(crate::home_cc::stayed_by);
    }
    lemma_lasting_woven(h, cfg, l, z, false, o, b, xs, addrs, x, p, rtt, mad);
}

/// Acts that went on from acts at home by acts at home.
proof fn lemma_goes_home(h: Seq<Ev>, b: Seq<Act>, g: Seq<Act>, x: Addr)
    requires
        homebody(h, b, x),
        goes_on(b, g, |y: Act| home_act(h, y, x)),
    ensures
        homebody(h, g, x),
{
    reveal(homebody);
    reveal(goes_on);
    assert forall|i: int| 0 <= i < g.len() implies home_act(h, #[trigger] g[i], x) by {
        if i < b.len() {
            assert(g.take(b.len() as int)[i] == b[i]);
        }
    }
}

/// At every view each persistent congestion among the acts of a life whose client stayed was shown.
#[verifier::spinoff_prover]
pub proof fn lemma_lasting_upto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        0 <= j < led_of(run, units, k).0.ls.len(),
        stayed(h, led_of(run, units, k).0, j, x),
    ensures
        all_lasting(h, cfg, ls[j], whole_of(run, units, k)[j]),
        forall|c: ConnId| #[trigger] led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j && run[k].slots[c].q.h3s.conn.v_phase_spec() is Open
            ==> lasting_slot(h, cfg, ls[j], whole_of(run, units, k)[j], run[k].slots[c].q),
    decreases k,
{
    hide(server_ok_run);
    let w2 = led_of(run, units, k).0;
    if k == 0 {
        assert(false);
    } else {
        let i = k - 1;
        let (old, u, new) = (run[i], units[i], run[k]);
        let (w, fs) = (led_of(run, units, i).0, whole_of(run, units, i));
        lemma_unit_at(h, cfg, run, units, i);
        assert(world_ok(old, w) && world_ok(new, w2) && grows(w.ls, w2.ls)) by {
            reveal(unit_at);
        }
        assert(acts_as(w2, acts_next(old, u, new, w))) by {
            reveal(led_next);
        }
        if j < w.ls.len() {
            lemma_stayed_back(h, old, u, new, w, w2, j, x);
            assert forall|m: int| 0 <= m < w.ls.len() implies (#[trigger] w.ls[m]).tp == ls[m].tp by {
                assert(life_grows(w.ls[m], w2.ls[m]));
            }
            lemma_lasting_upto(h, cfg, ls, run, units, i, j, x);
        }
        assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) && w2.who[c] == j && new.slots[c].q.h3s.conn.v_phase_spec() is Open implies lasting_slot(
            h,
            cfg,
            ls[j],
            whole_of(run, units, k)[j],
            new.slots[c].q,
        ) by {
            if w.who.contains_key(c) {
                lemma_same_who(h, old, u, new, w, w2, c);
                lemma_unit_lasting(h, cfg, ls, run, units, i, c, x);
            } else {
                lemma_born_lasting(h, cfg, ls, run, units, i, c, x);
            }
        }
        if led(w2, j) && new.slots[leader(w2, j)].q.h3s.conn.v_phase_spec() is Open {
            let c = leader(w2, j);
            assert(w2.who.contains_key(c) && w2.who[c] == j);
            assert(lasting_slot(h, cfg, ls[j], whole_of(run, units, k)[j], new.slots[c].q));
            reveal(lasting_slot);
        } else {
            lemma_lasting_closed(h, cfg, ls, run, units, i, j, x);
        }
    }
}

} // verus!
