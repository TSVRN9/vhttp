//! The window grows only where it was used (`master::grows_met`; RFC 9002 §7.8), of a connection with any number of paths, of one unit's acts
//! and steps (row mm-rec-paths). What `home_full` proves of a client with one address: a path's mark is down only if the window to its address
//! was found full after every packet to it that the acts say acknowledged; a poll that sends nothing marks the active path by what it finds and
//! every other one up, so no fact of which path a unit sends on is needed.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::addrs_apart;
use crate::decided::{all_judged, judged};
use crate::exact::*;
use crate::fated::*;
use crate::home::*;
use crate::home_full::*;
use crate::home_ack::*;
#[cfg(verus_keep_ghost)]
use crate::judged_run::{lemma_flights_cat, lemma_judged_woven, starts_at};
use crate::master::*;
use crate::recs::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{burst_spent, rec_limited, under_used, BURST};
use quic::api_spec::conn_paths::others_limited;
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_aloft::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fold::{fates, waiting, Fate};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_marks::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, sents};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState, LdStep};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_after::lemma_step_at;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_thm::same_packet;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::{carries, elic};
use quic::api_spec::conn_api::SpecRecovery;
use quic::datagram::{PathId, MAX_DATAGRAM};
use quic::payload::PacketKind;

verus! {

/// Path `q`'s mark lets its window grow.
pub open spec fn lets_on(s: LdState, q: PathId) -> bool {
    s.v.cc.contains_key(q) && !s.v.cc[q].app_limited
}

/// Some packet to `x` the acts `a` say acknowledged.
pub open spec fn heard_of(h: Seq<Ev>, a: Seq<Act>, x: Addr) -> bool {
    exists|k: PacketKind, pn: u64| #[trigger] is_acked(a, k, pn) && left(h, a, k, pn, x)
}

/// Some packet went to `x`.
pub open spec fn flown_to(h: Seq<Ev>, a: Seq<Act>, x: Addr) -> bool {
    exists|m: int| 0 <= m < flights(h, a).len() && (#[trigger] flights(h, a)[m]).to == x
}

/// The window to `x` was found full after the first `n` acts, and every packet to it acknowledged since had left by then.
pub open spec fn full_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, n: int) -> bool {
    &&& 0 <= n <= a.len()
    &&& window_full(h, cfg, l, a.take(n), x)
    &&& forall|k: PacketKind, pn: u64| #[trigger] is_acked(a, k, pn) && left(h, a, k, pn, x) ==> left(h, a.take(n), k, pn, x)
}

/// ... and every packet to it at all.
pub open spec fn all_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, n: int) -> bool {
    &&& 0 <= n <= a.len()
    &&& window_full(h, cfg, l, a.take(n), x)
    &&& forall|m: int| 0 <= m < flights(h, a).len() && (#[trigger] flights(h, a)[m]).to == x ==> m < flights(h, a.take(n)).len()
}

/// Every packet to `x` that the acts `a` say acknowledged left before the window to `x` was found full.
#[verifier::opaque]
pub open spec fn met_to(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr) -> bool {
    heard_of(h, a, x) ==> exists|n: int| #[trigger] full_at(h, cfg, l, a, x, n)
}

/// ... and so did every packet to it at all.
#[verifier::opaque]
pub open spec fn just_to(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr) -> bool {
    flown_to(h, a, x) ==> exists|n: int| #[trigger] all_at(h, cfg, l, a, x, n)
}

/// The window grew, so far, for no packet but one the connection sent before it had used the window.
#[verifier::opaque]
pub open spec fn all_grown(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Counted { k, pn, grow } ==> grow ==> is_acked(a.take(i), k, pn)
        && window_met(h, cfg, l, a.take(i), k, pn))
}

/// What the slot with table `m` leaves of each path: `spent` if it is not in the midst of a poll.
#[verifier::opaque]
pub open spec fn paths_met(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: LdState, m: Map<PathId, Addr>, spent: bool) -> bool {
    forall|q: PathId| #[trigger] m.contains_key(q) && lets_on(s, path_slot(q)) ==> met_to(h, cfg, l, a, m[q]) && (spent ==> just_to(h, cfg, l, a, m[q]))
}

/// The window to each path's address is the one loss recovery keeps.
pub open spec fn weighs_paths(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, v: SpecRecovery, m: Map<PathId, Addr>) -> bool {
    forall|q: PathId| #[trigger] m.contains_key(q) && v.cc.contains_key(path_slot(q)) ==> flight_bytes(h, cfg, l, a, m[q]) == v.cc[path_slot(q)].bytes_in_flight
        && cc(h, a, m[q]).cwnd == v.cc[path_slot(q)].cwnd
}

/// A poll that sent nothing marked some path by what it found, and every other one up.
pub open spec fn marked_one(v: SpecRecovery) -> bool {
    exists|p: PathId| #[trigger] rec_limited(v, p) && others_limited(v, p)
}

// =====================================================================================================================
// The front of the backlog
// =====================================================================================================================

/// The first of what waits is the next record of the first batch.
proof fn lemma_front(b: Seq<quic::api_spec::conn_api::SpecRecBatch>)
    requires
        b.len() > 0,
        b[0].next < b[0].records.len(),
    ensures
        waiting(b).len() > 0,
        waiting(b)[0] == fates(b[0].lost, b[0].space, b[0].gen, b[0].records.skip(b[0].next as int))[0],
    decreases b.len(),
{
    let f = |x: quic::api_spec::conn_api::SpecRecBatch| fates(x.lost, x.space, x.gen, x.records.skip(x.next as int));
    assert(fates(b[0].lost, b[0].space, b[0].gen, b[0].records.skip(b[0].next as int)).len() == b[0].records.len() - b[0].next);
    if b.len() > 1 {
        let c = b.drop_last();
        assert(c[0] == b[0]);
        lemma_front(c);
    } else {
        assert(b.drop_last() =~= Seq::empty());
        assert(waiting(b.drop_last()) =~= Seq::empty());
    }
}

// =====================================================================================================================
// A step that lets the window grow
// =====================================================================================================================

/// `y` lets no window grow, or it takes a packet of a path whose mark was down after `o` steps, sent to that path's address; and `calm`, it
/// acknowledges none.
pub open spec fn grows_on(h: Seq<Ev>, g: Seq<Act>, r: LdRun, o: int, m: Map<PathId, Addr>, calm: bool, y: Act) -> bool {
    &&& y matches Act::Counted { k, pn, grow } ==> grow ==> exists|q: PathId| #[trigger] m.contains_key(q) && lets_on(r.at(o), path_slot(q))
        && left(h, g, k, pn, m[q])
    &&& calm ==> !(y is Acked)
}

/// The acts of step `v`.
proof fn lemma_step_grows(h: Seq<Ev>, g: Seq<Act>, r: LdRun, o: int, m: Map<PathId, Addr>, calm: bool, v: int, y: Act)
    requires
        ld_ok(r),
        tied(sents(r.steps), flights(h, g), m),
        0 <= o <= v < r.steps.len(),
        marks_last(r, o),
        calm ==> forall|w: int| o <= w < r.steps.len() ==> !((#[trigger] r.steps[w]).act is Acked),
        step_acts(r.at(v), r.steps[v].act, r.steps[v].to, m).contains(y),
    ensures
        grows_on(h, g, r, o, m, calm, y),
{
    let (a, act) = (r.at(v), r.steps[v].act);
    let ys = step_acts(a, act, r.steps[v].to, m);
    let i = choose|i: int| 0 <= i < ys.len() && ys[i] == y;
    if act is Pump {
        let mad = act->Pump_mad;
        let w = a.v;
        if !(w.teardown > 0 || w.backlog.len() == 0 || w.backlog[0].gen != w.space_gen[w.backlog[0].space as int]) {
            let b = w.backlog[0];
            if i > 0 {
                crate::home_cc::lemma_persist_kind(r.steps[v].to.v, b, mad, m, b.records.len() as int);
            } else if y->Counted_grow {
                let rec = b.records[b.next as int];
                assert(!b.lost && lets_on(a, rec.path));
                assert forall|u: int| o <= u < v implies !((#[trigger] r.steps[u]).act is Limited) by {
                    reveal(marks_last);
                }
                lemma_flag_back(r, o, v, rec.path);
                lemma_step_at(r, v);
                quic::api_spec::ld_fate::lemma_fit(r, v);
                assert(b.next < b.records.len());
                lemma_front(w.backlog);
                let f = waiting(w.backlog)[0];
                assert(b.records.skip(b.next as int)[0] == rec);
                assert(f.r == rec && f.space == b.space && f.gen == b.gen);
                lemma_queued_ok(r, v);
                reveal(queued_ok);
                assert(queued_sent(r, v, waiting(w.backlog)));
                let x = choose|x: int| 0 <= x < n_sent(r, v) && #[trigger] is_sent(r, x, f);
                reveal(tied);
                let fl = flights(h, g);
                assert(recorded(sents(r.steps)[x], fl[x], m));
                let q = choose|q: PathId| #[trigger] m.contains_key(q) && m[q] == fl[x].to && carries(sents(r.steps)[x], fl[x].p, path_slot(q), fl[x].t);
                assert(same_packet(sents(r.steps)[x].1, rec));
                assert(sents(r.steps)[x].1.path == rec.path && sents(r.steps)[x].1.pn == rec.pn);
                assert(rec.path == path_slot(q));
                assert(sents(r.steps)[x].1.ack_eliciting);
                assert(elic(fl[x].p));
                assert(left(h, g, y->Counted_k, y->Counted_pn, m[q]));
            }
        }
    }
    if calm && y is Acked {
        if act is Pump && i > 0 {
            let b = a.v.backlog[0];
            crate::home_cc::lemma_persist_kind(r.steps[v].to.v, b, act->Pump_mad, m, b.records.len() as int);
        }
        assert(act is Acked);
    }
}

// =====================================================================================================================
// One unit
// =====================================================================================================================

proof fn lemma_acked_once(h: Seq<Ev>, g: Seq<Act>, k: PacketKind, pn: u64) -> (z: (int, Addr))
    requires
        all_judged(h, g),
        is_acked(g, k, pn),
    ensures
        0 <= z.0 <= g.len(),
        left(h, g.take(z.0), k, pn, z.1),
        left(h, g, k, pn, z.1),
{
    let i = choose|i: int| 0 <= i < g.len() && ((#[trigger] g[i]) matches Act::Acked { k: k2, pn: n, .. } && k2 == k && n == pn);
    assert(judged(h, g.take(i), g[i])) by {
        reveal(all_judged);
    }
    let b = g.take(i);
    let m = choose|m: int| 0 <= m < flights(h, b).len() && (#[trigger] flights(h, b)[m]).p.kind == k && flights(h, b)[m].p.pn == pn && elic(flights(h, b)[m].p);
    let x = flights(h, b)[m].to;
    lemma_first_flights(h, g, i);
    assert(flights(h, g)[m] == flights(h, b)[m]);
    (i, x)
}

proof fn lemma_first_flights(h: Seq<Ev>, g: Seq<Act>, i: int)
    requires
        0 <= i <= g.len(),
    ensures
        flights(h, g.take(i)).is_prefix_of(flights(h, g)),
{
    lemma_flights_cat(h, g.take(i), g.skip(i));
    assert(g.take(i) + g.skip(i) =~= g);
    let (p, q) = (flights(h, g.take(i)), flights(h, g));
    assert(q.take(p.len() as int) =~= p);
}

/// A packet left to one address only.
proof fn lemma_left_one(h: Seq<Ev>, g: Seq<Act>, k: PacketKind, pn: u64, x: Addr, y: Addr)
    requires
        left(h, g, k, pn, x),
        left(h, g, k, pn, y),
        apart_all(pkts(h, g)),
    ensures
        x == y,
{
    let m = choose|m: int| 0 <= m < flights(h, g).len() && (#[trigger] flights(h, g)[m]).p.kind == k && flights(h, g)[m].p.pn == pn && elic(flights(h, g)[m].p)
        && flights(h, g)[m].to == x;
    let n = choose|n: int| 0 <= n < flights(h, g).len() && (#[trigger] flights(h, g)[n]).p.kind == k && flights(h, g)[n].p.pn == pn && elic(flights(h, g)[n].p)
        && flights(h, g)[n].to == y;
    let e = lemma_flown_pkt(h, g, m);
    let f = lemma_flown_pkt(h, g, n);
    if e < f {
        assert(pkts(h, g)[e].k == k && pkts(h, g)[f].k == k);
    } else if f < e {
        assert(pkts(h, g)[f].k == k && pkts(h, g)[e].k == k);
    }
}

/// How the unit found path `q`: its mark down only as `paths_met` says.
pub open spec fn found_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, xs: Seq<Act>, x: Addr, calm: bool) -> bool {
    if calm {
        met_to(h, cfg, l, b, x)
    } else {
        just_to(h, cfg, l, b, x) && flights(h, xs).len() == 0
    }
}

/// So what was acknowledged, by any moment of the unit, left before the window to `x` was full.
proof fn lemma_to_met(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, g: Seq<Act>, xs: Seq<Act>, x: Addr, calm: bool) -> (n: int)
    requires
        found_on(h, cfg, l, b, xs, x, calm),
        b.is_prefix_of(g),
        flights(h, g) == flights(h, b) + flights(h, xs),
        calm ==> forall|i: int| b.len() <= i < g.len() ==> !((#[trigger] g[i]) is Acked),
        all_judged(h, g),
        apart_all(pkts(h, g)),
        calm ==> heard_of(h, g, x),
        !calm ==> flown_to(h, g, x),
    ensures
        full_at(h, cfg, l, g, x, n),
        n <= b.len(),
        !calm ==> all_at(h, cfg, l, g, x, n),
{
    assert(g.take(b.len() as int) =~= b);
    if calm {
        let (k0, pn0) = choose|k: PacketKind, pn: u64| #[trigger] is_acked(g, k, pn) && left(h, g, k, pn, x);
        lemma_heard_before(h, b, g, xs, x, k0, pn0);
        reveal(met_to);
        let n = choose|n: int| #[trigger] full_at(h, cfg, l, b, x, n);
        assert(g.take(n) =~= b.take(n));
        assert forall|k: PacketKind, pn: u64| #[trigger] is_acked(g, k, pn) && left(h, g, k, pn, x) implies left(h, g.take(n), k, pn, x) by {
            lemma_heard_before(h, b, g, xs, x, k, pn);
        }
        n
    } else {
        assert(flights(h, g) =~= flights(h, b));
        reveal(just_to);
        let m0 = choose|m: int| 0 <= m < flights(h, g).len() && (#[trigger] flights(h, g)[m]).to == x;
        assert(flights(h, b)[m0].to == x);
        let n = choose|n: int| #[trigger] all_at(h, cfg, l, b, x, n);
        assert(g.take(n) =~= b.take(n));
        assert forall|k: PacketKind, pn: u64| #[trigger] is_acked(g, k, pn) && left(h, g, k, pn, x) implies left(h, g.take(n), k, pn, x) by {
            let m = choose|m: int| 0 <= m < flights(h, g).len() && (#[trigger] flights(h, g)[m]).p.kind == k && flights(h, g)[m].p.pn == pn && elic(
                flights(h, g)[m].p) && flights(h, g)[m].to == x;
            assert(flights(h, b)[m].to == x);
            assert(m < flights(h, b.take(n)).len());
            lemma_first_flights(h, b, n);
            assert(flights(h, b.take(n))[m] == flights(h, b)[m]);
        }
        n
    }
}

/// A unit that acknowledges nothing: what the acts `g` say acknowledged to `x`, those before it did.
proof fn lemma_heard_before(h: Seq<Ev>, b: Seq<Act>, g: Seq<Act>, xs: Seq<Act>, x: Addr, k: PacketKind, pn: u64)
    requires
        b.is_prefix_of(g),
        flights(h, g) == flights(h, b) + flights(h, xs),
        forall|i: int| b.len() <= i < g.len() ==> !((#[trigger] g[i]) is Acked),
        all_judged(h, g),
        apart_all(pkts(h, g)),
        is_acked(g, k, pn),
        left(h, g, k, pn, x),
    ensures
        is_acked(b, k, pn),
        left(h, b, k, pn, x),
{
    let i = choose|i: int| 0 <= i < g.len() && ((#[trigger] g[i]) matches Act::Acked { k: k2, pn: n, .. } && k2 == k && n == pn);
    if i >= b.len() {
        assert(!(g[i] is Acked));
    }
    assert(g.take(b.len() as int) =~= b);
    assert(b[i] == g[i]);
    assert(is_acked(b, k, pn));
    assert(all_judged(h, b)) by {
        reveal(all_judged);
        assert forall|t: int| 0 <= t < b.len() implies judged(h, b.take(t), #[trigger] b[t]) by {
            assert(b.take(t) =~= g.take(t));
            assert(b[t] == g[t]);
        }
    }
    let z = lemma_acked_once(h, b, k, pn);
    assert(left(h, g, k, pn, z.1)) by {
        let t = choose|t: int| 0 <= t < flights(h, b).len() && (#[trigger] flights(h, b)[t]).p.kind == k && flights(h, b)[t].p.pn == pn && elic(
            flights(h, b)[t].p) && flights(h, b)[t].to == z.1;
        assert(flights(h, g)[t] == flights(h, b)[t]);
    }
    lemma_left_one(h, g, k, pn, x, z.1);
}

/// The window to `x` found full now, every packet to `x` left before it.
proof fn lemma_full_here(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr)
    requires
        window_full(h, cfg, l, a, x),
    ensures
        met_to(h, cfg, l, a, x),
        just_to(h, cfg, l, a, x),
{
    reveal(met_to);
    reveal(just_to);
    let n = a.len() as int;
    assert(a.take(n) =~= a);
    assert(full_at(h, cfg, l, a, x, n));
    assert(all_at(h, cfg, l, a, x, n));
}

/// A unit's growths.
#[verifier::spinoff_prover]
pub proof fn lemma_grown_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, g: Seq<Act>, xs: Seq<Act>, r: LdRun, o: int, m: Map<PathId, Addr>, calm: bool)
    requires
        all_grown(h, cfg, l, b),
        forall|q: PathId| #[trigger] m.contains_key(q) && lets_on(r.at(o), path_slot(q)) ==> found_on(h, cfg, l, b, xs, m[q], calm),
        goes_on(b, g, |y: Act| grows_on(h, g, r, o, m, calm, y)),
        flights(h, g) == flights(h, b) + flights(h, xs),
        all_judged(h, g),
        apart_all(pkts(h, g)),
    ensures
        all_grown(h, cfg, l, g),
{
    reveal(all_grown);
    reveal(goes_on);
    assert(b.is_prefix_of(g)) by {
        assert(g.take(b.len() as int) =~= b);
    }
    assert forall|i: int| 0 <= i < g.len() implies ((#[trigger] g[i]) matches Act::Counted { k, pn, grow } ==> grow ==> is_acked(g.take(i), k, pn)
        && window_met(h, cfg, l, g.take(i), k, pn)) by {
        if let Act::Counted { k, pn, grow } = g[i] {
            if grow {
                if i < b.len() {
                    assert(b[i] == g[i]);
                    assert(g.take(i) =~= b.take(i));
                } else {
                    assert(judged(h, g.take(i), g[i])) by {
                        reveal(all_judged);
                    }
                    let c = g.take(i);
                    assert(is_acked(c, k, pn));
                    assert(is_acked(g, k, pn)) by {
                        let t = choose|t: int| 0 <= t < c.len() && ((#[trigger] c[t]) matches Act::Acked { k: k2, pn: n, .. } && k2 == k && n == pn);
                        assert(g[t] == c[t]);
                    }
                    assert(grows_on(h, g, r, o, m, calm, g[i]));
                    let q = choose|q: PathId| #[trigger] m.contains_key(q) && lets_on(r.at(o), path_slot(q)) && left(h, g, k, pn, m[q]);
                    let x = m[q];
                    assert(found_on(h, cfg, l, b, xs, x, calm));
                    assert(heard_of(h, g, x));
                    let n = lemma_to_met(h, cfg, l, b, g, xs, x, calm);
                    assert(n <= i);
                    assert(all_judged(h, c)) by {
                        reveal(all_judged);
                        assert forall|t: int| 0 <= t < c.len() implies judged(h, c.take(t), #[trigger] c[t]) by {
                            assert(c.take(t) =~= g.take(t));
                            assert(c[t] == g[t]);
                        }
                    }
                    assert(left(h, g.take(n), k, pn, x));
                    lemma_met_window(h, cfg, l, g, n, i, k, pn, x);
                }
            }
        }
    }
}

/// A packet that had left to `x` when the window to `x` was full.
proof fn lemma_met_window(h: Seq<Ev>, cfg: SpecConfig, l: Life, g: Seq<Act>, n: int, i: int, k: PacketKind, pn: u64, x: Addr)
    requires
        0 <= n <= i <= g.len(),
        left(h, g.take(n), k, pn, x),
        window_full(h, cfg, l, g.take(n), x),
        apart_all(pkts(h, g)),
    ensures
        window_met(h, cfg, l, g.take(i), k, pn),
{
    hide(apart_all);
    hide(find_pkt);
    lemma_left_found(h, g, n, i, k, pn, x);
    let c = g.take(i);
    assert(c.take(n) =~= g.take(n));
}

/// A unit's growths, of its acts `g`: those before it, and then none that grows but for a packet of a path whose mark was down, and
/// calm, none that acknowledges.
pub proof fn lemma_woven_goes(h: Seq<Ev>, r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, g: Seq<Act>, calm: bool)
    requires
        ld_ok(r),
        tied(sents(r.steps), flights(h, g), m),
        0 <= o <= r.steps.len(),
        marks_last(r, o),
        calm ==> forall|w: int| o <= w < r.steps.len() ==> !((#[trigger] r.steps[w]).act is Acked),
    ensures
        goes_on(b, woven(r, m, tx, o, b, xs), |y: Act| grows_on(h, g, r, o, m, calm, y)),
{
    let pred = |y: Act| grows_on(h, g, r, o, m, calm, y);
    assert(steps_all(r, m, o, pred)) by {
        reveal(steps_all);
        assert forall|v: int, y: Act| o <= v < r.steps.len() && #[trigger] step_acts(r.at(v), r.steps[v].act, r.steps[v].to, m).contains(y) implies pred(y) by {
            lemma_step_grows(h, g, r, o, m, calm, v, y);
        }
    }
    assert(puts_all(xs, pred)) by {
        reveal(puts_all);
    }
    lemma_on_woven(r, m, tx, o, b, xs, pred);
}

/// What one unit of a slot leaves: of its history `r` from step `o` on, the acts `b` before it and `g` after.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_grows(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, m: Map<PathId, Addr>, o: int, b: Seq<Act>, xs: Seq<Act>, g: Seq<Act>, calm: bool, spent: bool)
    requires
        ld_ok(r),
        0 <= o <= r.steps.len(),
        marks_last(r, o),
        goes_on(b, g, |y: Act| grows_on(h, g, r, o, m, calm, y)),
        flights(h, g) == flights(h, b) + flights(h, xs),
        all_judged(h, g),
        addrs_apart(m),
        apart_all(pkts(h, g)),
        all_grown(h, cfg, l, b),
        paths_met(h, cfg, l, b, r.at(o), m, !calm),
        !calm ==> flights(h, xs).len() == 0,
        weighs_paths(h, cfg, l, g, r.now_state().v, m),
        // The connection counts no more of a burst than the acts do.
        r.now_state().v.burst_sent <= burst_most(h, g),
        // A unit that ends a poll left a mark right and the others up.
        calm && spent ==> marked_one(r.now_state().v),
    ensures
        all_grown(h, cfg, l, g),
        paths_met(h, cfg, l, g, r.now_state(), m, spent),
{
    let z = r.steps.len() as int;
    let pred = |y: Act| grows_on(h, g, r, o, m, calm, y);
    assert(b.is_prefix_of(g)) by {
        reveal(goes_on);
        assert(g.take(b.len() as int) =~= b);
    }
    assert forall|q: PathId| #[trigger] m.contains_key(q) && lets_on(r.at(o), path_slot(q)) implies found_on(h, cfg, l, b, xs, m[q], calm) by {
        reveal(paths_met);
    }
    lemma_grown_on(h, cfg, l, b, g, xs, r, o, m, calm);
    assert(calm ==> forall|i: int| b.len() <= i < g.len() ==> !((#[trigger] g[i]) is Acked)) by {
        reveal(goes_on);
        if calm {
            assert forall|i: int| b.len() <= i < g.len() implies !((#[trigger] g[i]) is Acked) by {
                assert(pred(g[i]));
            }
        }
    }
    reveal(paths_met);
    assert forall|q: PathId| #[trigger] m.contains_key(q) && lets_on(r.now_state(), path_slot(q)) implies met_to(h, cfg, l, g, m[q]) && (spent ==> just_to(h, cfg, l, g, m[q])) by {
        let (s, x) = (path_slot(q), m[q]);
        let v = r.now_state().v;
        if rec_limited(v, s) {
            assert(under_used(v, s) == v.cc[s].app_limited);
            assert(!under_used(v, s));
            assert(weighs_paths(h, cfg, l, g, v, m));
            assert(window_full(h, cfg, l, g, x));
            lemma_full_here(h, cfg, l, g, x);
        } else {
            // No step marked path `s`.
            assert(!(calm && spent)) by {
                if calm && spent {
                    let p = choose|p: PathId| #[trigger] rec_limited(v, p) && others_limited(v, p);
                    assert(p == s);
                }
            }
            if !unmarked(r, o) {
                reveal(unmarked);
                reveal(marks_last);
                let u = choose|u: int| o <= u < z && (#[trigger] r.steps[u]).act is Limited;
                assert(u == z - 1);
                lemma_marked_path(r, u, s);
                assert(lets_on(r.at(u), s));
                assert forall|w: int| o <= w < u implies !((#[trigger] r.steps[w]).act is Limited) by {}
                lemma_flag_back(r, o, u, s);
            } else {
                assert forall|w: int| o <= w < z implies !((#[trigger] r.steps[w]).act is Limited) by {
                    reveal(unmarked);
                }
                lemma_flag_back(r, o, z, s);
            }
            assert(lets_on(r.at(o), s));
            assert(found_on(h, cfg, l, b, xs, x, calm));
            assert(met_to(h, cfg, l, g, x)) by {
                reveal(met_to);
                if heard_of(h, g, x) {
                    let n = lemma_to_met(h, cfg, l, b, g, xs, x, calm);
                }
            }
            if spent {
                assert(!calm);
                assert(just_to(h, cfg, l, g, x)) by {
                    reveal(just_to);
                    if flown_to(h, g, x) {
                        let n = lemma_to_met(h, cfg, l, b, g, xs, x, calm);
                    }
                }
            }
        }
    }
}

/// A last step that marks one path leaves it right, and leaves every other path's mark.
proof fn lemma_marked_path(r: LdRun, u: int, s: PathId)
    requires
        ld_ok(r),
        0 <= u == r.steps.len() - 1,
        r.steps[u].act is Limited,
        lets_on(r.now_state(), s),
        !rec_limited(r.now_state().v, s),
    ensures
        lets_on(r.at(u), s),
{
    lemma_step_at(r, u);
    assert(r.at(u + 1) == r.now_state());
}

} // verus!
