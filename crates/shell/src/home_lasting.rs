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

} // verus!
