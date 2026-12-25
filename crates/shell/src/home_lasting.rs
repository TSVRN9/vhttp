//! Persistent congestion is shown when it is counted (`master::lasts`; RFC 9002 §7.6; master clause B7), of the whole lives of a run whose client
//! stays: the acts before a `Persist` acknowledged and lost what its connection's steps did (`linked`), and `ld_persist::theorem_persistent` finds
//! the two packets among the steps (`lemma_shown`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::home::*;
use crate::home_ack::*;
use crate::home_cc::*;
use crate::home_run::{hushed, lemma_said_rulings, sent_or_said};
use crate::judged::*;
use crate::judged_run::*;
use crate::master::*;
use crate::recs::{flights, flown, recorded, tied, Flown};
use crate::strip::is_rec;
use crate::theorem::*;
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
use quic::api_spec::ld_fold::{takes as pumps, waiting, Fate};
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

verus! {

// =====================================================================================================================
// What the acts decided, and what the steps did
// =====================================================================================================================

/// The acts `a` acknowledged only what the first `i` steps did, and lost all that those did.
#[verifier::opaque]
pub open spec fn linked(a: Seq<Act>, r: LdRun, i: int) -> bool {
    &&& forall|k: PacketKind, pn: u64| #[trigger] is_acked(a, k, pn) ==> acked(r, i, k).contains(pn)
    &&& forall|u: int, k: PacketKind, y: int| 0 <= u < i && #[trigger] loses_at(r, u, k, y) ==> is_lost(a, k, r.at(u).fl[sp(k)][y].pn)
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
proof fn lemma_flown_two(h: Seq<Ev>, a: Seq<Act>, m: int, n: int) -> (o: (int, int))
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

#[verifier::spinoff_prover]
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
#[verifier::spinoff_prover]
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
pub proof fn lemma_shown(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, v: int, fs: Seq<Flown>, m: Map<PathId, Addr>, x: Addr)
    requires
        beside(h, a, r, fs, m, x),
        0 <= v < r.steps.len(),
        n_sent(r, v) <= flights(h, a).len(),
        linked(a, r, v),
        declares(r.at(v), r.steps[v].act, r.at(v + 1).v, 0),
        floored(r, v),
        ordered(r.at(v)),
        level(h, cfg, l, a, x, r.at(v + 1).v.rtt[0], r.steps[v].act->Pump_mad),
    ensures
        lasts(h, cfg, l, a, x),
{
    hide(declares);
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
        reveal(linked);
        assert(loses_at(r, u, k, y) && loses_at(r, u, k, z));
    }
    lemma_home_old(h, a, x, xs[i]);
    reveal(level);
    let e = rtt(h, cfg, l, a, x);
    assert(pc_duration(e, mad) == pc_duration(t.rtt[0], mad));
    assert(persistent_loss(h, cfg, l, a, x, i, j));
    reveal(lasts);
}

// =====================================================================================================================
// Along the steps
// =====================================================================================================================

/// Every persistent congestion among the acts was shown.
#[verifier::opaque]
pub open spec fn all_lasting(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|n: int| 0 <= n < a.len() ==> ((#[trigger] a[n]) matches Act::Persist { to } ==> lasts(h, cfg, l, a.take(n), to))
}

/// The acts `ys` count no persistent congestion.
proof fn lemma_lasting_more(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ys: Seq<Act>)
    requires
        all_lasting(h, cfg, l, a),
        forall|n: int| 0 <= n < ys.len() ==> !((#[trigger] ys[n]) is Persist),
    ensures
        all_lasting(h, cfg, l, a + ys),
{
    reveal(all_lasting);
    let b = a + ys;
    assert forall|n: int| 0 <= n < b.len() implies ((#[trigger] b[n]) matches Act::Persist { to } ==> lasts(h, cfg, l, b.take(n), to)) by {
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
#[verifier::spinoff_prover]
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
        lasts(h, cfg, l, b, x),
    ensures
        all_lasting(h, cfg, l, b.push(Act::Persist { to: x })),
{
    reveal(all_lasting);
    let g = b.push(Act::Persist { to: x });
    assert forall|n: int| 0 <= n < g.len() implies ((#[trigger] g[n]) matches Act::Persist { to } ==> lasts(h, cfg, l, g.take(n), to)) by {
        if n < b.len() {
            assert(g[n] == b[n]);
            assert(g.take(n) =~= b.take(n));
        } else {
            assert(g.take(n) =~= b);
        }
    }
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
    let (s, act, t) = (r.at(i), r.steps[i].act, r.at(i + 1));
    let ys = step_acts(s, act, r.steps[i].to, m);
    assert(ld_ok(r) && homed(r, 0) && unreset(r)) by {
        reveal(beside);
    }
    lemma_declared_live(r, i);
    lemma_take_front(r, i);
    lemma_take_acts(s, act, t, m);
    let f = pumps(s, act)[0];
    let c = Act::Counted { k: space_kind(f.space), pn: f.r.pn, grow: !f.lost && !s.v.cc[0].app_limited };
    let d = Act::Persist { to: x };
    assert(ys == seq![c, d]);
    let cs = seq![c];
    let b = a + cs;
    assert(is_rec(c) && !(c is Dropped) && !(c is Acked) && even_act(c));
    lemma_beside_rec(h, a, cs, r, fs, m, x);
    lemma_linked_more(a, cs, r, i);
    lemma_level_add(h, cfg, l, a, cs, x, e, mad);
    assert(floored(r, i) && ordered(s) && level(h, cfg, l, b, x, t.v.rtt[0], act->Pump_mad)) by {
        reveal(ripe_in);
        reveal(level);
    }
    lemma_shown(h, cfg, l, b, r, i, fs, m, x);
    lemma_lasting_more(h, cfg, l, a, cs);
    lemma_lasting_push(h, cfg, l, b, x);
    assert(a + ys =~= b.push(d));
}

/// Step `i`.
#[verifier::spinoff_prover]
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
#[verifier::spinoff_prover]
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
#[verifier::spinoff_prover]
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

/// The acts `xs` are datagrams sent, and what HTTP/3 read and answered.
pub open spec fn all_said(xs: Seq<Act>) -> bool {
    forall|v: int| 0 <= v < xs.len() ==> sent_or_said(#[trigger] xs[v])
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
        sent_or_said(y) && level(h, cfg, l, a, x, e, mad) ==> level(h, cfg, l, put(a, y), x, e, mad),
{
    if !is_rec(y) {
        let ys = seq![moved(a, y)];
        assert(put(a, y) =~= a + ys);
        lemma_linked_more(a, ys, r, i);
        lemma_lasting_more(h, cfg, l, a, ys);
        if sent_or_said(y) && level(h, cfg, l, a, x, e, mad) {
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
#[verifier::spinoff_prover]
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

} // verus!
