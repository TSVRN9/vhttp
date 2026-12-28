//! Persistent congestion is shown when it is counted, by packets not counted for it before (`master::lasts_anew`; RFC 9002 §7.6; master
//! clause B7), of the whole lives of a run whose client
//! stays: the acts before a `Persist` acknowledged and lost what its connection's steps did (`linked`), and `ld_persist::theorem_persistent` finds
//! the two packets among the steps (`lemma_shown`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::home::*;
use crate::home_ack::*;
use crate::home_cc::*;
use crate::home_run::{home_slot, hushed};
use crate::home_run::lemma_heard_home;
use crate::decided::*;
use crate::judged_run::*;
use crate::master::*;
use crate::priced::*;
use crate::home_rtt::lemma_unit_lost;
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
use quic::api_spec::ld_fate::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fence::{acked, acks_at};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_floor::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fold::{lemma_waiting_front, takes as pumps, waiting, Fate};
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
use quic::api_spec::ld_thm::{lemma_at, lemma_shaped, same_packet};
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
use quic::api_spec::ld_path::{calm, lemma_calm_refl, no_answer};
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

verus! {

// =====================================================================================================================
// What the acts decided, and what the steps did
// =====================================================================================================================

/// The acts `a` acknowledged what the first `i` steps did, and lost all that those did.
#[verifier::opaque]
pub open spec fn linked(a: Seq<Act>, r: LdRun, i: int) -> bool {
    &&& forall|k: PacketKind, pn: u64| #[trigger] is_acked(a, k, pn) ==> acked(r, i, k).contains(pn)
    &&& forall|u: int, k: PacketKind, y: int| 0 <= u < i && #[trigger] loses_at(r, u, k, y) ==> is_lost(a, k, r.at(u).fl[sp(k)][y].pn)
    &&& forall|u: int, k: PacketKind, y: int| 0 <= u < i && #[trigger] acks_at(r, u, k, y) ==> is_acked(a, k, r.at(u).fl[sp(k)][y].pn)
}

/// Packet `y` of those in flight in `k` before step `i`, acknowledged or lost by that step, is so by the step's acts.
#[verifier::spinoff_prover]
proof fn lemma_linked_step(a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        linked(a, r, i),
    ensures
        linked(a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m), r, i + 1),
{
    reveal(linked);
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
    assert forall|u: int, k: PacketKind, y: int| 0 <= u < i + 1 && #[trigger] loses_at(r, u, k, y) implies is_lost(b, k, r.at(u).fl[sp(k)][y].pn) by {
        let pn = r.at(u).fl[sp(k)][y].pn;
        if u < i {
            assert(is_lost(a, k, pn));
            let n = choose|n: int| 0 <= n < a.len() && ((#[trigger] a[n]) matches Act::Lost { k: k2, pn: p } && k2 == k && p == pn);
            assert(b[n] == a[n]);
        } else {
            assert(b[a.len() + y] == ys[y]);
            assert(ys[y] == (Act::Lost { k, pn }));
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
    if let LdAct::Pump { .. } = act {
        if s.v.backlog.len() > 0 {
            lemma_persist_kind(t.v, s.v.backlog[0], m, s.v.backlog[0].records.len() as int);
        }
    }
}

/// Acts that acknowledge and lose nothing.
proof fn lemma_linked_more(a: Seq<Act>, ys: Seq<Act>, r: LdRun, i: int)
    requires
        linked(a, r, i),
        forall|n: int| 0 <= n < ys.len() ==> !((#[trigger] ys[n]) is Acked),
    ensures
        linked(a + ys, r, i),
{
    reveal(linked);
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
    assert forall|u: int, k: PacketKind, y: int| 0 <= u < i && #[trigger] loses_at(r, u, k, y) implies is_lost(b, k, r.at(u).fl[sp(k)][y].pn) by {
        let pn = r.at(u).fl[sp(k)][y].pn;
        assert(is_lost(a, k, pn));
        let n = choose|n: int| 0 <= n < a.len() && ((#[trigger] a[n]) matches Act::Lost { k: k2, pn: p } && k2 == k && p == pn);
        assert(b[n] == a[n]);
    }
    assert forall|u: int, k: PacketKind, y: int| 0 <= u < i && #[trigger] acks_at(r, u, k, y) implies is_acked(b, k, r.at(u).fl[sp(k)][y].pn) by {
        lemma_acked_on(a, ys, k, r.at(u).fl[sp(k)][y].pn);
    }
}

/// While nothing was sent, nothing is acknowledged or lost.
proof fn lemma_linked_none(r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
        n_sent(r, i) == 0,
    ensures
        linked(Seq::empty(), r, i),
{
    reveal(linked);
    assert forall|u: int, k: PacketKind, y: int| 0 <= u < i && #[trigger] loses_at(r, u, k, y) implies false by {
        lemma_sents_grow(r.steps, u, i);
        let x = lemma_in_sents(r, u, k, y);
    }
    assert forall|u: int, k: PacketKind, y: int| 0 <= u < i && #[trigger] acks_at(r, u, k, y) implies false by {
        lemma_sents_grow(r.steps, u, i);
        let x = lemma_in_sents(r, u, k, y);
    }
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
proof fn lemma_placed(h: Seq<Ev>, a: Seq<Act>, m: int, i: int, n: int, j: int)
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

proof fn lemma_apart_at(xs: Seq<Pkt>, i: int, j: int)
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

/// Packet `pn` of `k` was counted, and no persistent congestion since.
pub open spec fn counted_new(a: Seq<Act>, k: PacketKind, pn: u64) -> bool {
    &&& is_counted(a, k, pn)
    &&& forall|n: int| 0 <= n < a.len() && (#[trigger] a[n]) is Persist ==> !is_counted(a.take(n), k, pn)
}

/// The packets that the controller has taken of the batch it is at, its keys still there, were counted, and no persistent congestion since:
/// it is judged after its last, and no packet of it before (RFC 9002 B.8).
#[verifier::opaque]
pub open spec fn taken_new(a: Seq<Act>, v: SpecRecovery) -> bool {
    v.backlog.len() > 0 && v.backlog[0].gen == v.space_gen[v.backlog[0].space as int] ==> forall|t: int|
        0 <= t < v.backlog[0].next ==> counted_new(a, space_kind(v.backlog[0].space), (#[trigger] v.backlog[0].records[t]).pn)
}

/// What was taken at a history's end was at that step of a history that went on from it.
proof fn lemma_taken_on(a: Seq<Act>, e: LdRun, r: LdRun)
    requires
        taken_new(a, e.now_state().v),
        r.grew(e),
    ensures
        taken_new(a, r.at(e.steps.len() as int).v),
{
    assert(r.at(e.steps.len() as int) == e.now_state()) by {
        reveal(LdRun::grew);
    }
}

/// Only the front batch has packets taken.
proof fn lemma_fronts(r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
    ensures
        forall|m: int| 0 < m < r.at(i).v.backlog.len() ==> (#[trigger] r.at(i).v.backlog[m]).next == 0,
    decreases i,
{
    if i > 0 {
        lemma_fronts(r, i - 1);
        lemma_at(r, i - 1);
        lemma_fit(r, i - 1);
        lemma_queue_front(r.at(i - 1), r.steps[i - 1].act, r.at(i));
    }
}

proof fn lemma_counted_more(a: Seq<Act>, ys: Seq<Act>, k: PacketKind, pn: u64)
    requires
        counted_new(a, k, pn),
        forall|n: int| 0 <= n < ys.len() ==> !((#[trigger] ys[n]) is Persist),
    ensures
        counted_new(a + ys, k, pn),
{
    let b = a + ys;
    let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Counted { k: k2, pn: n, .. } && k2 == k && n == pn);
    assert(b[i] == a[i]);
    assert forall|n: int| 0 <= n < b.len() && (#[trigger] b[n]) is Persist implies !is_counted(b.take(n), k, pn) by {
        if n < a.len() {
            assert(a[n] == b[n]);
            assert(b.take(n) =~= a.take(n));
        } else {
            assert(b[n] == ys[n - a.len()]);
        }
    }
}

/// A packet counted now for the first time.
proof fn lemma_counted_now(a: Seq<Act>, k: PacketKind, pn: u64, c: Act)
    requires
        !is_counted(a, k, pn),
        c matches Act::Counted { k: k2, pn: p, .. } && k2 == k && p == pn,
    ensures
        counted_new(a + seq![c], k, pn),
{
    let b = a + seq![c];
    assert(b[a.len() as int] == c);
    assert forall|n: int| 0 <= n < b.len() && (#[trigger] b[n]) is Persist implies !is_counted(b.take(n), k, pn) by {
        assert(n < a.len());
        let z = b.take(n);
        if is_counted(z, k, pn) {
            let i = choose|i: int| 0 <= i < z.len() && ((#[trigger] z[i]) matches Act::Counted { k: k2, pn: p, .. } && k2 == k && p == pn);
            assert(a[i] == z[i]);
        }
    }
}

/// Acts that count no persistent congestion keep what was taken.
proof fn lemma_taken_quiet(a: Seq<Act>, ys: Seq<Act>, v: SpecRecovery)
    requires
        taken_new(a, v),
        forall|n: int| 0 <= n < ys.len() ==> !((#[trigger] ys[n]) is Persist),
    ensures
        taken_new(a + ys, v),
{
    reveal(taken_new);
    if v.backlog.len() > 0 && v.backlog[0].gen == v.space_gen[v.backlog[0].space as int] {
        let k = space_kind(v.backlog[0].space);
        assert forall|t: int| 0 <= t < v.backlog[0].next implies counted_new(a + ys, k, (#[trigger] v.backlog[0].records[t]).pn) by {
            assert(counted_new(a, k, v.backlog[0].records[t].pn));
            lemma_counted_more(a, ys, k, v.backlog[0].records[t].pn);
        }
    }
}

/// No act: no packet of a live batch waits, so none has been taken either.
proof fn lemma_taken_none(r: LdRun, j: int)
    requires
        ld_ok(r),
        0 <= j <= r.steps.len(),
        agrees(Seq::empty(), r, j),
    ensures
        taken_new(Seq::empty(), r.at(j).v),
{
    reveal(taken_new);
    let v = r.at(j).v;
    if v.backlog.len() > 0 && v.backlog[0].gen == v.space_gen[v.backlog[0].space as int] {
        assert(j > 0);
        lemma_fit(r, j - 1);
        assert(v.backlog[0].next < v.backlog[0].records.len()) by {
            reveal(rec_inv);
        }
        lemma_waiting_front(v.backlog);
        lemma_waits(Seq::empty(), r, j, 0);
        assert(false);
    }
}

/// The front batch after step `i`.
#[verifier::spinoff_prover]
proof fn lemma_taken_step(a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>)
    requires
        ld_ok(r),
        homed(r, 0),
        unreset(r),
        0 <= i < r.steps.len(),
        agrees(a, r, i),
        taken_new(a, r.at(i).v),
    ensures
        taken_new(a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m), r.at(i + 1).v),
{
    hide(pc_declared);
    reveal(taken_new);
    let (s, act, t) = (r.at(i), r.steps[i].act, r.at(i + 1));
    let ys = step_acts(s, act, r.steps[i].to, m);
    let v = t.v;
    if v.backlog.len() > 0 && v.backlog[0].gen == v.space_gen[v.backlog[0].space as int] && v.backlog[0].next > 0 {
        lemma_fronts(r, i);
        lemma_at(r, i);
        lemma_fit(r, i);
        lemma_queue_front(s, act, t);
        let k = space_kind(v.backlog[0].space);
        let f = pumps(s, act);
        if act is Pump && f.len() > 0 && live(s.v, f[0]) {
            lemma_take_front(r, i);
            lemma_take_acts(s, act, t, m);
            let c = ys[0];
            let n = s.v.backlog[0].next as int;
            assert(v.backlog[0].next == n + 1);
            assert(!declares(s, act, t.v, 0));
            assert(ys =~= seq![c]);
            lemma_waits(a, r, i, 0);
            assert forall|x: int| 0 <= x < v.backlog[0].next implies counted_new(a + ys, k, (#[trigger] v.backlog[0].records[x]).pn) by {
                if x < n {
                    assert(counted_new(a, k, s.v.backlog[0].records[x].pn));
                    lemma_counted_more(a, ys, k, v.backlog[0].records[x].pn);
                } else {
                    lemma_counted_now(a, k, v.backlog[0].records[x].pn, c);
                }
            }
        } else {
            assert(v.backlog[0] == s.v.backlog[0]);
            assert forall|x: int| 0 <= x < ys.len() implies !((#[trigger] ys[x]) is Persist) by {
                if act is Pump {
                    assert(ys.len() == 0);
                }
            }
            assert forall|x: int| 0 <= x < v.backlog[0].next implies counted_new(a + ys, k, (#[trigger] v.backlog[0].records[x]).pn) by {
                assert(counted_new(a, k, s.v.backlog[0].records[x].pn));
                lemma_counted_more(a, ys, k, v.backlog[0].records[x].pn);
            }
        }
    }
}

/// Every packet of the batch `b` was counted, and no persistent congestion since.
#[verifier::opaque]
pub open spec fn batch_new(a: Seq<Act>, b: SpecRecBatch) -> bool {
    forall|t: int| 0 <= t < b.records.len() ==> counted_new(a, space_kind(b.space), (#[trigger] b.records[t]).pn)
}

/// The batch that a step declaring persistent congestion judged: every packet of it counted, none since persistent congestion.
#[verifier::spinoff_prover]
proof fn lemma_taken_all(a: Seq<Act>, r: LdRun, i: int, c: Act)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        agrees(a, r, i),
        taken_new(a, r.at(i).v),
        declares(r.at(i), r.steps[i].act, r.at(i + 1).v, 0),
        c matches Act::Counted { k, pn, .. } && k == space_kind(r.at(i).v.backlog[0].space) && pn == r.at(i).v.backlog[0].records[r.at(i).v.backlog[0].next as int].pn,
    ensures
        batch_new(a + seq![c], r.at(i).v.backlog[0]),
{
    reveal(batch_new);
    reveal(taken_new);
    let v = r.at(i).v;
    let b = v.backlog[0];
    assert(b.next < b.records.len()) by {
        lemma_fit(r, i);
        reveal(rec_inv);
    }
    lemma_waiting_front(v.backlog);
    lemma_waits(a, r, i, 0);
    assert forall|t: int| 0 <= t < b.records.len() implies counted_new(a + seq![c], space_kind(b.space), (#[trigger] b.records[t]).pn) by {
        if t < b.next {
            lemma_counted_more(a, seq![c], space_kind(b.space), b.records[t].pn);
        } else {
            lemma_counted_now(a, space_kind(b.space), b.records[t].pn, c);
        }
    }
}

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
        linked(a, r, v),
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
            reveal(linked);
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

/// Step `v` declares persistent congestion: the acts `a` show it, which stand where that step does.
#[verifier::spinoff_prover]
pub proof fn lemma_shown(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, v: int, fs: Seq<Flown>, m: Map<PathId, Addr>, x: Addr, c: Seq<Act>)
    requires
        beside(h, a, r, fs, m, x),
        0 <= v < r.steps.len(),
        n_sent(r, v) <= flights(h, a).len(),
        linked(a, r, v),
        declares(r.at(v), r.steps[v].act, r.at(v + 1).v, 0),
        floored(r, v),
        ordered(r.at(v)),
        level(h, cfg, l, a, x, r.at(v + 1).v.rtt[0], their_mad(tls(h, cfg, l, a).1)),
        a.is_prefix_of(c),
        priced(h, cfg, l, c, r.at(v), 0, x),
        batch_new(a, r.at(v).v.backlog[0]),
    ensures
        lasts_anew(h, cfg, l, a, x),
{
    let t = r.at(v + 1).v;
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
        reveal(linked);
        assert(loses_at(r, u, k, y) && loses_at(r, u, k, z));
    }
    lemma_home_old(h, a, x, xs[i]);
    reveal(level);
    let b = r.at(v).v.backlog[0];
    assert(q.pn == b.records[z].pn && b.lost && b.records.len() >= 2);
    lemma_batch_price(h, cfg, l, a, c, r.at(v), z, k, q.pn, x);
    assert(q.time - p.time > lost_duration(h, cfg, l, a, k, q.pn, x));
    assert(persistent_loss(h, cfg, l, a, x, i, j));
    assert(space_kind(b.space) == k);
    assert(counted_new(a, k, b.records[y].pn) && counted_new(a, k, b.records[z].pn)) by {
        reveal(batch_new);
    }
    lemma_counted_shows(h, a, x, i, j);
}

/// Two packets counted anew show persistent congestion not yet counted.
proof fn lemma_counted_shows(h: Seq<Ev>, a: Seq<Act>, x: Addr, i: int, j: int)
    requires
        counted_new(a, pkts(h, a)[i].k, pkts(h, a)[i].pn),
        counted_new(a, pkts(h, a)[j].k, pkts(h, a)[j].pn),
    ensures
        persist_new(h, a, x, i, j),
{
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
    hide(lasts_anew);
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
    }
}

/// Where the steps from `i` to `j` have the controller take a packet, the lost batches are priced as the acts `c` price them.
#[verifier::opaque]
pub open spec fn priced_pumps(h: Seq<Ev>, cfg: SpecConfig, l: Life, c: Seq<Act>, r: LdRun, i: int, j: int, x: Addr) -> bool {
    forall|v: int| i <= v < j && (#[trigger] r.steps[v]).act is Pump ==> priced(h, cfg, l, c, r.at(v), 0, x)
}

proof fn lemma_pumps_part(h: Seq<Ev>, cfg: SpecConfig, l: Life, c: Seq<Act>, r: LdRun, i: int, j: int, u: int, v: int, x: Addr)
    requires
        priced_pumps(h, cfg, l, c, r, i, j, x),
        i <= u,
        v <= j,
    ensures
        priced_pumps(h, cfg, l, c, r, u, v, x),
{
    reveal(priced_pumps);
}

/// A state priced by `a`, then steps that `c` prices up to `p`, and no packet for the controller after.
proof fn lemma_pumps(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, c: Seq<Act>, r: LdRun, o: int, p: int, x: Addr)
    requires
        ld_ok(r),
        homed(r, 0),
        0 <= o <= p <= r.steps.len(),
        a.is_prefix_of(c),
        priced(h, cfg, l, a, r.at(o), 0, x),
        lost_priced(h, cfg, l, c, r, o, p, 0, x),
        unpumped_from(r, p),
    ensures
        priced_pumps(h, cfg, l, c, r, o, r.steps.len() as int, x),
{
    assert(a + c.skip(a.len() as int) =~= c);
    lemma_priced_more(h, cfg, l, a, c.skip(a.len() as int), r.at(o), 0, x);
    reveal(priced_pumps);
    assert forall|v: int| o <= v < r.steps.len() && (#[trigger] r.steps[v]).act is Pump implies priced(h, cfg, l, c, r.at(v), 0, x) by {
        assert(v < p) by {
            reveal(unpumped_from);
        }
        assert forall|w: int| o <= w < v implies (#[trigger] r.at(w)).v.rtt.contains_key(0) by {
            lemma_homed(r, 0, w);
        }
        assert(lost_priced(h, cfg, l, c, r, o, v, 0, x)) by {
            reveal(lost_priced);
        }
        lemma_priced_walk(h, cfg, l, c, r, o, v, 0, x);
    }
}

/// An act that leaves the estimate, but for the least round trip, and TLS alone.
pub open spec fn even_act(y: Act) -> bool {
    !(y is Opened) && !(y is Dropped) && !(y is Tls)
}

proof fn lemma_level_add(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ys: Seq<Act>, x: Addr, e: SpecPathRtt, mad: u64)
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
    hide(lasts_anew);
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

/// ... and every packet of the batch judged was counted then, none since persistent congestion.
#[verifier::spinoff_prover]
proof fn lemma_declared_new(a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>, x: Addr) -> (c: Act)
    requires
        ld_ok(r),
        homed(r, 0),
        unreset(r),
        0 <= i < r.steps.len(),
        slot_addr(m, 0) == x,
        declares(r.at(i), r.steps[i].act, r.at(i + 1).v, 0),
        agrees(a, r, i),
        taken_new(a, r.at(i).v),
    ensures
        c is Counted,
        step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m) == seq![c, Act::Persist { to: x }],
        batch_new(a + seq![c], r.at(i).v.backlog[0]),
{
    hide(declares);
    hide(step_acts);
    hide(slot_addr);
    let c = lemma_declared_acts(r, i, m, x);
    lemma_taken_all(a, r, i, c);
    c
}

/// Step `i` declares persistent congestion.
#[verifier::spinoff_prover]
proof fn lemma_lasting_declared(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, fs: Seq<Flown>, m: Map<PathId, Addr>, x: Addr,
    e: SpecPathRtt, mad: u64, g: Seq<Act>)
    requires
        beside(h, a, r, fs, m, x),
        0 <= i < r.steps.len(),
        n_sent(r, i) <= flights(h, a).len(),
        linked(a, r, i),
        all_lasting(h, cfg, l, a),
        agrees(a, r, i),
        taken_new(a, r.at(i).v),
        slot_addr(m, 0) == x,
        r.steps[i].act is Pump,
        declares(r.at(i), r.steps[i].act, r.at(i + 1).v, 0),
        level(h, cfg, l, a, x, e, mad),
        ripe_in(r, i, i + 1, e, mad),
        (a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m)).is_prefix_of(g),
        priced_pumps(h, cfg, l, g, r, i, i + 1, x),
    ensures
        all_lasting(h, cfg, l, a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m)),
{
    let (act, t) = (r.steps[i].act, r.at(i + 1));
    assert(ld_ok(r) && homed(r, 0) && unreset(r)) by {
        reveal(beside);
    }
    lemma_declared_live(r, i);
    let c = lemma_declared_new(a, r, i, m, x);
    let d = Act::Persist { to: x };
    let cs = seq![c];
    let b = a + cs;
    lemma_beside_rec(h, a, cs, r, fs, m, x);
    lemma_linked_more(a, cs, r, i);
    lemma_level_add(h, cfg, l, a, cs, x, e, mad);
    assert(floored(r, i) && ordered(r.at(i)) && level(h, cfg, l, b, x, t.v.rtt[0], mad)) by {
        reveal(ripe_in);
        reveal(level);
    }
    assert(priced(h, cfg, l, g, r.at(i), 0, x)) by {
        reveal(priced_pumps);
    }
    assert(b.is_prefix_of(g)) by {
        assert(a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m) =~= b.push(d)) by {
            assert(a + seq![c, d] =~= b.push(d));
        }
        assert(g.take(b.len() as int) =~= b.push(d).take(b.len() as int));
    }
    assert(level(h, cfg, l, b, x, r.at(i + 1).v.rtt[0], their_mad(tls(h, cfg, l, b).1))) by {
        reveal(level);
    }
    lemma_shown(h, cfg, l, b, r, i, fs, m, x, g);
    lemma_lasting_more(h, cfg, l, a, cs);
    lemma_lasting_push(h, cfg, l, b, x);
    assert(a + seq![c, d] =~= b.push(d));
}

/// Step `i`.
proof fn lemma_lasting_step(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, fs: Seq<Flown>, m: Map<PathId, Addr>, x: Addr, e: SpecPathRtt,
    mad: u64, g: Seq<Act>)
    requires
        beside(h, a, r, fs, m, x),
        0 <= i < r.steps.len(),
        n_sent(r, i) <= flights(h, a).len(),
        linked(a, r, i),
        all_lasting(h, cfg, l, a),
        agrees(a, r, i),
        taken_new(a, r.at(i).v),
        slot_addr(m, 0) == x,
        r.steps[i].act is Pump ==> level(h, cfg, l, a, x, e, mad) && ripe_in(r, i, i + 1, e, mad) && priced_pumps(h, cfg, l, g, r, i, i + 1, x)
            && (a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m)).is_prefix_of(g),
    ensures
        taken_new(a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m), r.at(i + 1).v),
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
    lemma_taken_step(a, r, i, m);
    if r.steps[i].act is Pump && declares(r.at(i), r.steps[i].act, r.at(i + 1).v, 0) {
        lemma_lasting_declared(h, cfg, l, a, r, i, fs, m, x, e, mad, g);
    } else {
        lemma_undeclared(r, i, m);
        lemma_lasting_more(h, cfg, l, a, step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m));
    }
}

proof fn lemma_rec_even(ys: Seq<Act>)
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
    e: SpecPathRtt, mad: u64, g: Seq<Act>)
    requires
        beside(h, a, r, fs, m, x),
        0 <= i <= j <= r.steps.len(),
        n_sent(r, j) <= flights(h, a).len(),
        linked(a, r, i),
        all_lasting(h, cfg, l, a),
        all_judged(h, a),
        agrees(a, r, i),
        taken_new(a, r.at(i).v),
        slot_addr(m, 0) == x,
        unpumped_from(r, p),
        p > i ==> level(h, cfg, l, a, x, e, mad) && ripe_in(r, i, j, e, mad) && priced_pumps(h, cfg, l, g, r, i, j, x) && (a + run_acts(r, m, i, j)).is_prefix_of(g),
    ensures
        taken_new(a + run_acts(r, m, i, j), r.at(j).v),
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
        let ws = step_acts(r.at(n), r.steps[n].act, r.steps[n].to, m);
        assert(a + run_acts(r, m, i, j) =~= (a + run_acts(r, m, i, n)) + ws);
        if p > i {
            lemma_pumps_part(h, cfg, l, g, r, i, j, i, n, x);
            lemma_pumps_part(h, cfg, l, g, r, i, j, n, n + 1, x);
            assert(g.take((a + run_acts(r, m, i, n)).len() as int) =~= (a + run_acts(r, m, i, j)).take((a + run_acts(r, m, i, n)).len() as int));
            assert((a + run_acts(r, m, i, n)).is_prefix_of(g));
        }
        lemma_lasting_range(h, cfg, l, a, r, i, n, p, fs, m, x, e, mad, g);
        let zs = run_acts(r, m, i, n);
        let b = a + zs;
        lemma_steps_rec(r, m, i, n);
        lemma_not_dropped(r, m, i, n);
        lemma_beside_rec(h, a, zs, r, fs, m, x);
        assert(p <= i ==> !(r.steps[n].act is Pump)) by {
            reveal(unpumped_from);
        }
        assert(agrees(b, r, n)) by {
            assert(ld_ok(r)) by {
                reveal(beside);
            }
            assert(crate::decided::sent_by(h, a, r, n, fs, m)) by {
                reveal(beside);
            }
            lemma_judged_range(h, a, r, m, i, n, fs, m);
        }
        assert(p > i && r.steps[n].act is Pump ==> (b + ws).is_prefix_of(g));
        lemma_lasting_step(h, cfg, l, b, r, n, fs, m, x, e, mad, g);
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
    e: SpecPathRtt, mad: u64, g: Seq<Act>)
    requires
        ld_ok(r),
        stayed_by(h, join(a, run_acts(r, m, i, j)), r, m, x),
        tied(sents(r.steps), fs, m),
        flights(h, a).is_prefix_of(fs),
        0 <= i <= j <= r.steps.len(),
        n_sent(r, j) <= flights(h, a).len(),
        linked(a, r, i),
        all_lasting(h, cfg, l, a),
        all_judged(h, a),
        agrees(a, r, i),
        taken_new(a, r.at(i).v),
        unpumped_from(r, p),
        p > i ==> level(h, cfg, l, a, x, e, mad) && ripe_in(r, i, j, e, mad) && priced_pumps(h, cfg, l, g, r, i, j, x),
        join(a, run_acts(r, m, i, j)).is_prefix_of(g),
    ensures
        taken_new(join(a, run_acts(r, m, i, j)), r.at(j).v),
        all_lasting(h, cfg, l, join(a, run_acts(r, m, i, j))),
        linked(join(a, run_acts(r, m, i, j)), r, j),
        p > i ==> level(h, cfg, l, join(a, run_acts(r, m, i, j)), x, e, mad),
{
    let ys = run_acts(r, m, i, j);
    assert(crate::decided::sent_by(h, a, r, j, fs, m));
    lemma_judged_add(h, a, r, m, i, j, fs, m);
    if a.len() == 0 {
        assert(a =~= Seq::<Act>::empty());
        lemma_linked_none(r, j);
        lemma_taken_none(r, j);
    } else {
        lemma_stayed_first(h, a, ys, a + ys, r, m, x);
        reveal(stayed_by);
        assert(beside(h, a, r, fs, m, x)) by {
            reveal(beside);
        }
        lemma_lasting_range(h, cfg, l, a, r, i, j, p, fs, m, x, e, mad, g);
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
pub open spec fn lasting_from(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, x: Addr, p: int, e: SpecPathRtt, mad: u64,
    g: Seq<Act>) -> bool {
    &&& linked(b, r, o)
    &&& all_lasting(h, cfg, l, b)
    &&& taken_new(b, r.at(o).v)
    &&& unpumped_from(r, p)
    &&& p > o ==> level(h, cfg, l, b, x, e, mad) && ripe_in(r, o, r.steps.len() as int, e, mad) && priced_pumps(h, cfg, l, g, r, o, r.steps.len() as int, x)
    &&& all_said(xs) || p <= stop(r, tx, o, xs, 0)
}

/// An act that is not recovery's joins.
proof fn lemma_lasting_put(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, r: LdRun, i: int, x: Addr, e: SpecPathRtt, mad: u64)
    requires
        linked(a, r, i),
        all_lasting(h, cfg, l, a),
        taken_new(a, r.at(i).v),
    ensures
        taken_new(put(a, y), r.at(i).v),
        linked(put(a, y), r, i),
        all_lasting(h, cfg, l, put(a, y)),
        even_act(y) && level(h, cfg, l, a, x, e, mad) ==> level(h, cfg, l, put(a, y), x, e, mad),
{
    if !is_rec(y) {
        let ys = seq![moved(a, y)];
        assert(put(a, y) =~= a + ys);
        lemma_linked_more(a, ys, r, i);
        lemma_lasting_more(h, cfg, l, a, ys);
        lemma_taken_quiet(a, ys, r.at(i).v);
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
    e: SpecPathRtt, mad: u64, g: Seq<Act>)
    requires
        starts_at(h, r, tx, o, b, xs, m),
        lasting_from(h, cfg, l, r, tx, o, b, xs, x, p, e, mad, g),
        weave(r, m, tx, o, b, xs, n).is_prefix_of(g),
        0 <= n <= xs.len(),
        stayed_by(h, weave(r, m, tx, o, b, xs, n), r, m, x),
    ensures
        linked(weave(r, m, tx, o, b, xs, n), r, stop(r, tx, o, xs, n)),
        taken_new(weave(r, m, tx, o, b, xs, n), r.at(stop(r, tx, o, xs, n)).v),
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
        assert(ld_ok(r) && all_judged(h, b) && agrees(b, r, o)) by {
            reveal(starts_at);
        }
        if p > o {
            lemma_ripe_part(r, o, k, o, j, e, mad);
            lemma_pumps_part(h, cfg, l, g, r, o, k, o, j, x);
        }
        lemma_lasting_join(h, cfg, l, b, r, o, j, p, fs, m, x, e, mad, g);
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
        assert(a.is_prefix_of(g) && d.is_prefix_of(g)) by {
            assert(weave(r, m, tx, o, b, xs, n) == c);
            assert(g.take(d.len() as int) =~= c.take(d.len() as int));
            assert(g.take(a.len() as int) =~= d.take(a.len() as int));
        }
        lemma_lasting_weave(h, cfg, l, r, tx, o, b, xs, m, n - 1, x, p, e, mad, g);
        lemma_lasting_put(h, cfg, l, a, y, r, i, x, e, mad);
        lemma_judged_put(h, a, y);
        assert(ld_ok(r)) by {
            reveal(starts_at);
        }
        if p > o {
            lemma_ripe_part(r, o, k, i, j, e, mad);
            lemma_pumps_part(h, cfg, l, g, r, o, k, i, j, x);
        }
        if all_said(xs) && p > o && p <= i {
            // the acts stay level where no step needs it
            lemma_lasting_join(h, cfg, l, d, r, i, j, p, fs, m, x, e, mad, g);
            lemma_steps_rec(r, m, i, j);
            lemma_rec_even(ys);
            if d.len() > 0 {
                lemma_level_add(h, cfg, l, d, ys, x, e, mad);
            }
        } else {
            lemma_lasting_join(h, cfg, l, d, r, i, j, p, fs, m, x, e, mad, g);
        }
    }
}

/// After a unit, too, every persistent congestion among the acts was shown, and they and the steps decided alike.
pub proof fn lemma_lasting_woven(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, x: Addr, p: int,
    e: SpecPathRtt, mad: u64)
    requires
        starts_at(h, r, tx, o, b, xs, m),
        lasting_from(h, cfg, l, r, tx, o, b, xs, x, p, e, mad, woven(r, m, tx, o, b, xs)),
        stayed_by(h, woven(r, m, tx, o, b, xs), r, m, x),
    ensures
        linked(woven(r, m, tx, o, b, xs), r, r.steps.len() as int),
        taken_new(woven(r, m, tx, o, b, xs), r.at(r.steps.len() as int).v),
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
    let g = woven(r, m, tx, o, b, xs);
    assert(g == join(a, ys));
    assert(a.is_prefix_of(g)) by {
        assert(g.take(a.len() as int) =~= a);
    }
    lemma_lasting_weave(h, cfg, l, r, tx, o, b, xs, m, n, x, p, e, mad, g);
    assert(ld_ok(r)) by {
        reveal(starts_at);
    }
    assert(unpumped_from(r, p) && (p > o ==> ripe_in(r, o, k, e, mad))) by {
        reveal(lasting_from);
    }
    if p > i {
        lemma_ripe_part(r, o, k, i, k, e, mad);
        assert(priced_pumps(h, cfg, l, g, r, o, k, x)) by {
            reveal(lasting_from);
        }
        lemma_pumps_part(h, cfg, l, g, r, o, k, i, k, x);
    }
    assert(fs.take(fs.len() as int) =~= fs);
    lemma_lasting_join(h, cfg, l, a, r, i, k, p, fs, m, x, e, mad, g);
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
    &&& taken_new(a, r.now_state().v)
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

proof fn lemma_good_ordered(q: SpecQuicServer)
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

proof fn lemma_quiet_went(s: SpecSlot, n: SpecSlot)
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

proof fn lemma_named_kept(e: LdRun, r: LdRun, log: Seq<TlsCall>)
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

proof fn lemma_no_named(s: Seq<LdStep>, i: int, p: int)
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
        && !(r.steps[v].act is Reset) by {
        reveal(calm);
        reveal(mads_by);
        assert(r.steps[v] == m.steps[v]);
    }
    lemma_ripe_in(e, r, p, mad);
    lemma_no_named(r.steps, e.steps.len() as int, p);
}

/// The packets that the call heard.
proof fn lemma_heard_floors(q: SpecQuicServer, m: LdRun, i: nat, now: u64)
    requires
        log_good(q),
        ld_ok(q.h3s.conn.ld),
        log_ran(m, q.h3s.conn.ld, q.log, i, now),
        i <= q.log.len(),
        forall|k: int| i <= k < q.log.len() && (#[trigger] q.log[k]) is Got ==> no_reply(q.log[k]->Got_p.frames),
        floors(m),
        named_got(m.now_state(), q.log.take(i as int)),
    ensures
        q.h3s.conn.ld.grew(m),
        unpumped(m, q.h3s.conn.ld),
        floors(q.h3s.conn.ld),
        named_got(q.h3s.conn.ld.now_state(), q.log),
{
    let b = q.log;
    assert forall|k: int| i <= k < b.len() && (#[trigger] b[k]) is Got implies no_answer(of_kind(b[k]->Got_p.kind, b[k]->Got_p.frames)) by {
        let fs = b[k]->Got_p.frames;
        assert(no_reply(fs));
        assert forall|j: int| 0 <= j < fs.len() implies !((#[trigger] of_kind(b[k]->Got_p.kind, fs)[j]).1 is PathResponse) by {
            assert(!(fs[j] is PathResponse));
        }
    }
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
        forall|v: int| s.q.h3s.conn.ld.steps.len() <= v < p ==> !((#[trigger] n.q.h3s.conn.ld.steps[v]).act is Lost),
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
    assert forall|v: int| e.steps.len() <= v < m.steps.len() implies !((#[trigger] r.steps[v]).act is Lost) by {
        reveal(lossless);
        reveal(LdRun::grew);
        assert(r.steps.subrange(0, m.steps.len() as int)[v] == r.steps[v]);
        assert(r.steps[v] == m.steps[v]);
    }
    m.steps.len() as int
}

/// The floors where the packets begin.
proof fn lemma_calm_floors(e: LdRun, m: LdRun, r: LdRun, b: Seq<TlsCall>, i: nat, now: u64, log: Seq<TlsCall>)
    requires
        ld_ok(r),
        calm(e, m),
        log_ran(m, r, b, i, now),
        log_ext(log, b),
        i == log.len(),
        forall|k: int| i <= k < b.len() && (#[trigger] b[k]) is Got ==> no_reply(b[k]->Got_p.frames),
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
    crate::home_run::lemma_ran_unreset(m, r, b, i, now);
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
proof fn lemma_log_good(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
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

/// What the first steps decided is the same in the longer history.
proof fn lemma_linked_on(a: Seq<Act>, e: LdRun, r: LdRun)
    requires
        linked(a, e, e.steps.len() as int),
        r.grew(e),
    ensures
        linked(a, r, e.steps.len() as int),
{
    let o = e.steps.len() as int;
    reveal(linked);
    assert forall|v: int, k: PacketKind, x: int| 0 <= v < o implies #[trigger] acks_at(r, v, k, x) == acks_at(e, v, k, x) && loses_at(r, v, k, x) == loses_at(e, v, k, x)
        && r.at(v) == e.at(v) by {
        lemma_same_step(e, r, v);
    }
    assert forall|k: PacketKind, pn: u64| #[trigger] is_acked(a, k, pn) implies acked(r, o, k).contains(pn) by {
        assert(acked(e, o, k).contains(pn));
        let (v, x) = choose|v: int, x: int| 0 <= v < o && #[trigger] acks_at(e, v, k, x) && e.at(v).fl[sp(k)][x].pn == pn;
        assert(acks_at(r, v, k, x));
    }
    assert forall|u: int, k: PacketKind, y: int| 0 <= u < o && #[trigger] loses_at(r, u, k, y) implies is_lost(a, k, r.at(u).fl[sp(k)][y].pn) by {
        lemma_same_step(e, r, u);
        assert(loses_at(e, u, k, y));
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

/// The lost batches that a unit's steps take are priced as its acts price them: a slot that heard lost nothing before `p`, and one that did not
/// priced each loss.
#[verifier::spinoff_prover]
proof fn lemma_woven_pumps(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, a: Seq<Act>, xs: Seq<Act>, p: int,
    heard: bool, x: Addr)
    requires
        ld_ok(r),
        homed(r, 0),
        0 <= o < p <= r.steps.len(),
        unpumped_from(r, p),
        priced(h, cfg, l, a, r.at(o), 0, x),
        heard ==> forall|v: int| o <= v < p ==> !((#[trigger] r.steps[v]).act is Lost),
        !heard ==> p == r.steps.len() && lost_priced(h, cfg, l, woven(r, m, tx, o, a, xs), r, o, r.steps.len() as int, 0, x),
    ensures
        priced_pumps(h, cfg, l, woven(r, m, tx, o, a, xs), r, o, r.steps.len() as int, x),
{
    let g = woven(r, m, tx, o, a, xs);
    let i = stop(r, tx, o, xs, xs.len() as int);
    let b = weave(r, m, tx, o, a, xs, xs.len() as int);
    crate::woven::lemma_weave_strip(r, m, tx, o, a, xs, xs.len() as int);
    assert(g == join(b, run_acts(r, m, i, r.steps.len() as int)));
    assert(a.is_prefix_of(g)) by {
        assert(g.take(a.len() as int) =~= b.take(a.len() as int));
    }
    if heard {
        lemma_lost_none(h, cfg, l, g, r, o, p, 0, x);
    }
    lemma_pumps(h, cfg, l, a, g, r, o, p, x);
}

/// Each loss that a unit's steps, from `o` on, declared by a timeout is priced as the acts it leaves price it.
#[verifier::opaque]
pub open spec fn unit_priced(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, a: Seq<Act>, xs: Seq<Act>, x: Addr) -> bool {
    lost_priced(h, cfg, l, woven(r, m, tx, o, a, xs), r, o, r.steps.len() as int, 0, x)
}

/// A unit's steps go by what the walk asks: what the slot's history `e` had, its steps `r` went on from up to `p`, where the packets begin.
#[verifier::spinoff_prover]
proof fn lemma_lasting_made(h: Seq<Ev>, cfg: SpecConfig, l: Life, e: LdRun, r: LdRun, m: Map<PathId, Addr>, tx: bool, a: Seq<Act>, xs: Seq<Act>, p: int,
    heard: bool, x: Addr, mad: u64)
    requires
        ld_ok(r),
        homed(r, 0),
        r.grew(e),
        e.steps.len() <= p <= r.steps.len(),
        unpumped_from(r, p),
        ripe_in(r, e.steps.len() as int, r.steps.len() as int, e.now_state().v.rtt[0], mad),
        linked(a, e, e.steps.len() as int),
        taken_new(a, e.now_state().v),
        all_lasting(h, cfg, l, a),
        level(h, cfg, l, a, x, e.now_state().v.rtt[0], mad),
        priced(h, cfg, l, a, e.now_state(), 0, x),
        all_said(xs) || p <= stop(r, tx, e.steps.len() as int, xs, 0),
        heard ==> forall|v: int| e.steps.len() <= v < p ==> !((#[trigger] r.steps[v]).act is Lost),
        !heard ==> p == r.steps.len() && unit_priced(h, cfg, l, r, m, tx, e.steps.len() as int, a, xs, x),
    ensures
        lasting_from(h, cfg, l, r, tx, e.steps.len() as int, a, xs, x, p, e.now_state().v.rtt[0], mad, woven(r, m, tx, e.steps.len() as int, a, xs)),
{
    let o = e.steps.len() as int;
    lemma_linked_on(a, e, r);
    lemma_taken_on(a, e, r);
    if p > o {
        assert(priced(h, cfg, l, a, r.at(o), 0, x)) by {
            reveal(LdRun::grew);
            assert(r.steps.subrange(0, o) == e.steps);
            assert(r.at(o) == e.now_state()) by {
                assert(r.steps.take(o) =~= e.steps);
            }
        }
        if !heard {
            reveal(unit_priced);
        }
        lemma_woven_pumps(h, cfg, l, r, m, tx, o, a, xs, p, heard, x);
    }
    reveal(lasting_from);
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
        !hears(old, u, new, c) ==> unit_priced(h, cfg, l, new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, u is Transmit, old.slots[c].q.h3s.conn.ld.steps.len() as int, a,
            w2.ls[w.who[c]].acts.skip(w.ls[w.who[c]].acts.len() as int), x),
    ensures
        ({
            let (e, r) = (old.slots[c].q.h3s.conn.ld, new.slots[c].q.h3s.conn.ld);
            let xs = w2.ls[w.who[c]].acts.skip(w.ls[w.who[c]].acts.len() as int);
            &&& lasting_from(h, cfg, l, r, u is Transmit, e.steps.len() as int, a, xs, x, p, e.now_state().v.rtt[0], ack_tp_in(old.slots[c].q.log).mad,
                woven(r, new.slots[c].addrs, u is Transmit, e.steps.len() as int, a, xs))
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
    assert(linked(a, e, o) && taken_new(a, e.now_state().v) && all_lasting(h, cfg, l, a) && floors(e) && named_got(e.now_state(), s.q.log)) by {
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
    assert(priced(h, cfg, l, a, e.now_state(), 0, x)) by {
        reveal(home_slot);
        reveal(sync);
    }
    lemma_lasting_made(h, cfg, l, e, r, n.addrs, u is Transmit, a, xs, p, hears(old, u, new, c), x, mad);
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
    if !hears(old, u, new, c) {
        lemma_unit_lost(h, cfg, ls, run, units, i, c, x);
        assert(unit_priced(h, cfg, ls[j], r, n.addrs, u is Transmit, o, a, xs, x)) by {
            reveal(unit_priced);
        }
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
    lemma_born_from(h, cfg, ls[j], r, u is Transmit, xs, x, woven(r, n.addrs, u is Transmit, 0, b, xs));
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

proof fn lemma_born_len(log: Seq<TlsCall>, d: Seq<u8>, rt: Seq<u8>)
    requires
        quictls::api_spec::qs_heard::born_by(log, d, rt),
    ensures
        1 <= log.len(),
{
    reveal(quictls::api_spec::qs_heard::born_by);
    reveal(quictls::api_spec::qs_taken::first_entry);
}

proof fn lemma_born_floors(q: SpecQuicServer, o: LdRun, now: u64)
    requires
        o.steps.len() == 0,
        log_ran(o, q.h3s.conn.ld, q.log, 1, now),
        1 <= q.log.len(),
        log_good(q),
        ld_ok(q.h3s.conn.ld),
        forall|k: int| 1 <= k < q.log.len() && (#[trigger] q.log[k]) is Got ==> no_reply(q.log[k]->Got_p.frames),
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

proof fn lemma_born_from(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, tx: bool, xs: Seq<Act>, x: Addr, g: Seq<Act>)
    requires
        ld_ok(r),
        unpumped_from(r, 0),
    ensures
        lasting_from(h, cfg, l, r, tx, 0, Seq::empty(), xs, x, 0, r.at(0).v.rtt[0], 0, g),
{
    assert(n_sent(r, 0) == 0) by {
        assert(r.steps.take(0) =~= Seq::<LdStep>::empty());
        reveal_with_fuel(sents, 1);
    }
    lemma_linked_none(r, 0);
    assert(taken_new(Seq::empty(), r.at(0).v)) by {
        reveal(taken_new);
    }
    lemma_nth_mono(r.steps, tx, 0, 0, 0);
    reveal(all_lasting);
    reveal(lasting_from);
}

proof fn lemma_put_all_lasting(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, xs: Seq<Act>)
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
            let (b, n) = if j < w.ls.len() { (fs[j], w.ls[j].acts.len() as int) } else { (Seq::empty(), 0) };
            let xs = w2.ls[j].acts.skip(n);
            assert(whole_of(run, units, k)[j] == put_all(b, xs)) by {
                reveal(whole_next);
            }
            assert(all_lasting(h, cfg, ls[j], b)) by {
                if j >= w.ls.len() {
                    reveal(all_lasting);
                }
            }
            lemma_put_all_lasting(h, cfg, ls[j], b, xs);
        }
    }
}

} // verus!
