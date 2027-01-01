//! Before a datagram with a packet in flight the congestion controller has taken every loss (RFC 9002 B.8), of every life, wherever its
//! client is (`paths_home::lost_counted`; row mm-rec-paths, docs/areas/cl-recpaths.md). Recovery gates a packet that is no probe on the
//! window, which is nothing while a lost record waits (`cwnd_gate`), and what is decided and not counted waits in its queue
//! (`decided::agrees`), whichever path the packet takes.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::decided::*;
use crate::exact::*;
use crate::fits_run::{lemma_open_any, lemma_open_polled, lemma_owed_upto, lemma_unit_unsent};
use crate::home::*;
use crate::home_ack::*;
use crate::home_cc::*;
use crate::home_end::*;
use crate::home_excepted::lemma_judged_counted;
use crate::home_fits::*;
#[cfg(verus_keep_ghost)]
use crate::home_judged::{judged_all, judged_at, seen_in_run};
#[cfg(verus_keep_ghost)]
use crate::home_told::no_gap;
use crate::home_pto::lemma_view_in;
use crate::home_rtt::*;
use crate::home_tally::lemma_home_tally;
use crate::judged_run::*;
#[cfg(verus_keep_ghost)]
use crate::ending_heard::{cuts_here, lemma_cuts_shape};
use crate::lives::*;
use crate::master::*;
use crate::outs::lives_told;
use crate::paths_home::lost_counted;
#[cfg(verus_keep_ghost)]
use crate::pathed::{last_opened, lemma_last_opened, lemma_pathed_still, lemma_turned_last, on_road, pathed, road, turned};
use crate::recs::{closes_from, flights, tied};
use crate::strip::{is_rec, same_lives};
use crate::recovered::Rec;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{lost_pending, rec_inv};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_after::lemma_step_at;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_aloft::n_sent;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::lemma_fit;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fits::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_gone::given_up;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::homed;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_out::owing;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, ld_step, makes_room, scarce, sents};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::flying;
use quic::datagram::PathId;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

// =====================================================================================================================
// What a poll lets go
// =====================================================================================================================

/// One step of a poll, on any path: the records stay full once they are, the queue stands unless the step makes room, and no packet that
/// is no probe leaves while a lost record waits, nor one that takes none of the records kept for probes while they are full.
#[verifier::spinoff_prover]
proof fn lemma_poll_any(a: LdState, act: LdAct, b: LdState)
    requires
        ld_step(a, act, b),
        rec_inv(a.v),
        poll_act(act),
        makes_room(act) ==> scarce(act, a),
    ensures
        makes_room(act) || full(a.v) ==> full(b.v),
        !makes_room(act) ==> b.v.backlog == a.v.backlog && b.v.space_gen == a.v.space_gen,
        (act matches LdAct::Sent { r, probe, .. } && !probe) && act->Sent_r.size > 0 ==> !lost_pending(a.v) && (records_act(act) ==> !full(a.v)),
{
}

proof fn lemma_poll_step_at(r: LdRun, i: int, v: int)
    requires
        ld_ok(r),
        polls_on(r, i),
        0 <= i <= v < r.steps.len(),
    ensures
        ld_step(r.at(v), r.steps[v].act, r.at(v + 1)),
        rec_inv(r.at(v).v),
        poll_act(r.steps[v].act),
        makes_room(r.steps[v].act) ==> scarce(r.steps[v].act, r.at(v)),
{
    reveal(polls_on);
    lemma_step_at(r, v);
    lemma_fit(r, v);
}

/// Once a record made room, the records leave none for data.
proof fn lemma_full_since(r: LdRun, o: int, v: int, j: int)
    requires
        ld_ok(r),
        polls_on(r, o),
        0 <= o <= v < j <= r.steps.len(),
        makes_room(r.steps[v].act),
    ensures
        full(r.at(j).v),
    decreases j - v,
{
    lemma_poll_step_at(r, o, j - 1);
    lemma_poll_any(r.at(j - 1), r.steps[j - 1].act, r.at(j));
    if v < j - 1 {
        lemma_full_since(r, o, v, j - 1);
    }
}

/// Between steps that make no room the queue stands.
proof fn lemma_queue_stands(r: LdRun, o: int, p: int, j: int)
    requires
        ld_ok(r),
        polls_on(r, o),
        0 <= o <= p <= j <= r.steps.len(),
        forall|v: int| p <= v < j ==> !makes_room((#[trigger] r.steps[v]).act),
    ensures
        r.at(j).v.backlog == r.at(p).v.backlog,
        r.at(j).v.space_gen == r.at(p).v.space_gen,
    decreases j - p,
{
    if p < j {
        lemma_queue_stands(r, o, p, j - 1);
        lemma_poll_step_at(r, o, j - 1);
        lemma_poll_any(r.at(j - 1), r.steps[j - 1].act, r.at(j));
    }
}

/// A packet that is no probe and takes none of the records kept for probes left at step `u`: no step of the polls made room before it, and
/// no lost record waited at step `p`.
proof fn lemma_sent_early(r: LdRun, o: int, p: int, u: int)
    requires
        ld_ok(r),
        polls_on(r, o),
        0 <= o <= p <= u < r.steps.len(),
        r.steps[u].act matches LdAct::Sent { r, probe, .. } && r.size > 0 && !probe,
        records_act(r.steps[u].act),
    ensures
        forall|v: int| o <= v < p ==> !makes_room((#[trigger] r.steps[v]).act),
        !lost_pending(r.at(p).v),
{
    lemma_poll_step_at(r, o, u);
    lemma_poll_any(r.at(u), r.steps[u].act, r.at(u + 1));
    assert forall|v: int| o <= v < u implies !makes_room((#[trigger] r.steps[v]).act) by {
        if makes_room(r.steps[v].act) {
            lemma_full_since(r, o, v, u);
        }
    }
    lemma_queue_stands(r, o, p, u);
}

// =====================================================================================================================
// One datagram
// =====================================================================================================================

/// The clause, of one act after the acts `a`.
#[verifier::opaque]
pub open spec fn kept_act(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act) -> bool {
    y matches Act::Sent { at, ps, .. } ==> weighs_any(h, at as int, ps) ==> none_kept(h, cfg, l, a) || takes_reserve(ps) || probes(h, a) > 0 && can_probe(ps)
}

/// Datagrams alone.
#[verifier::opaque]
pub open spec fn datagrams(xs: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Sent
}

/// What a transmit of a life begins with: the acts `b` stand as the history `r` at its step `o`.
#[verifier::opaque]
pub open spec fn polls_from(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>) -> bool {
    &&& starts_at(h, r, true, o, b, xs, m)
    &&& even(h, r, o, b)
    &&& polls_on(r, o)
    &&& datagrams(xs)
    &&& owed_by(h, b, r.at(o))
    &&& forall|k: PacketKind| #[trigger] discarded(h, cfg, l, b, k) == given_up(r.at(o), k)
}

/// Datagram `n` of a transmit, after the acts before it, recovery's among them or not.
#[verifier::spinoff_prover]
proof fn lemma_kept_act(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int, f: Seq<Act>)
    requires
        polls_from(h, cfg, l, r, o, b, xs, m),
        0 <= n < xs.len(),
        f == weave(r, m, true, o, b, xs, n) || f == b + xs.take(n),
    ensures
        kept_act(h, cfg, l, f, xs[n]),
{
    hide(discarded);
    reveal(kept_act);
    let (ps, at) = (xs[n]->Sent_ps, xs[n]->Sent_at);
    let p = stop(r, true, o, xs, n);
    assert(starts_at(h, r, true, o, b, xs, m) && even(h, r, o, b) && polls_on(r, o) && owed_by(h, b, r.at(o)) && datagrams(xs)) by {
        reveal(polls_from);
    }
    assert(forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Sent) by {
        reveal(datagrams);
    }
    assert(xs[n] is Sent);
    if weighs_any(h, at as int, ps) && !takes_reserve(ps) {
        assert(ld_ok(r) && 0 <= o) by {
            reveal(starts_at);
        }
        let i = choose|i: int| 0 <= i < ps.len() && (#[trigger] pkt_of(ev_now(h[at as int]), ev_peer(h[at as int]), ps[i])).counts;
        lemma_as_pkt(ps[i], ev_now(h[at as int]), ev_peer(h[at as int]));
        let e = lemma_flying_at(ps, i);
        let u = lemma_sent_flight(h, r, o, b, xs, m, n);
        lemma_owed_weave(h, r, o, b, xs, m, n);
        let zs = xs.take(n);
        assert forall|i: int| 0 <= i < zs.len() implies (#[trigger] zs[i]) is Sent by {
            assert(zs[i] == xs[i]);
        }
        lemma_put_all_sent(b, zs);
        lemma_far(h, r, true, o, b, xs, m, n);
        assert(owing(r.at(p).v) <= probes(h, f));
        if unprobing(r, p, u + 1) {
            assert(!(r.steps[u].act->Sent_probe)) by {
                reveal(unprobing);
            }
            lemma_sent_early(r, o, p, u);
            lemma_weave_puts(h, r, m, o, b, xs, n);
            assert(f == weave(r, m, true, o, b, xs, n));
            assert(f == b + zs);
            lemma_judged_weave(h, r, m, true, o, b, xs, m, n);
            assert forall|k: PacketKind| #[trigger] discarded(h, cfg, l, f, k) == given_up(r.at(p), k) by {
                lemma_sent_keys(h, cfg, l, b, zs, k);
                lemma_polls_keys(r, o, p, k);
                assert(discarded(h, cfg, l, b, k) == given_up(r.at(o), k)) by {
                    reveal(polls_from);
                }
            }
            lemma_none_kept(h, cfg, l, f, r, p);
        } else {
            lemma_probe_let(h, r, o, b, xs, m, n, u);
        }
    }
}

/// Item 3 of docs/areas/cl-lotfloor.md, at datagram `n` of a transmit: with the acts before it judged (`lemma_judged_weave_acts`
/// of home_judged_life), every pair that persistent congestion saw there is persisted, or is of the 1-RTT space given up, unless the
/// datagram is a probe. One that takes of the records kept for probes is covered too: no record made room between its packets
/// (`rooms_between`), so it passed the window that is nothing while a lost record waits.
#[verifier::spinoff_prover]
pub proof fn lemma_persisted_sent(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int, f: Seq<Act>, x: Addr)
    requires
        polls_from(h, cfg, l, r, o, b, xs, m),
        0 <= n < xs.len(),
        f == weave(r, m, true, o, b, xs, n),
        judged_at(h, cfg, l, f, r, stop(r, true, o, xs, n), x),
        no_gap(pkts(h, f)),
        xs[n] matches Act::Sent { at, ps, .. } && weighs_any(h, at as int, ps),
        homed(r, 0),
        crate::rooms::rooms_between(h, r, o, b, xs),
    ensures
        (forall|to: Addr, i: int, j: int| #[trigger] seen_in_run(h, cfg, l, f, to, i, j) ==> persisted(h, f, to, i, j)
            || pkts(h, f)[i].k is OneRtt && given_up(r.at(stop(r, true, o, xs, n)), pkts(h, f)[i].k)) || probes(h, f) > 0 && can_probe(xs[n]->Sent_ps),
{
    hide(discarded);
    let (ps, at) = (xs[n]->Sent_ps, xs[n]->Sent_at);
    let p = stop(r, true, o, xs, n);
    assert(starts_at(h, r, true, o, b, xs, m) && even(h, r, o, b) && polls_on(r, o) && owed_by(h, b, r.at(o)) && datagrams(xs)) by {
        reveal(polls_from);
    }
    assert(ld_ok(r) && 0 <= o) by {
        reveal(starts_at);
    }
    let i = choose|i: int| 0 <= i < ps.len() && (#[trigger] pkt_of(ev_now(h[at as int]), ev_peer(h[at as int]), ps[i])).counts;
    lemma_as_pkt(ps[i], ev_now(h[at as int]), ev_peer(h[at as int]));
    let e = lemma_flying_at(ps, i);
    let u = lemma_sent_flight(h, r, o, b, xs, m, n);
    lemma_far(h, r, true, o, b, xs, m, n);
    assert(o <= p);
    if unprobing(r, p, u + 1) {
        assert(!(r.steps[u].act->Sent_probe)) by {
            reveal(unprobing);
        }
        assert(flying(ps).len() > 0);
        lemma_no_room(h, r, o, b, xs, p, u, n);
        lemma_fits_apart(r, o, p, u);
        assert(judged_all(h, cfg, l, f, r, p, x));
        lemma_judged_counted(h, cfg, l, f, r, p, x);
    } else {
        lemma_probe_let(h, r, o, b, xs, m, n, u);
        assert forall|i: int| 0 <= i < xs.len() implies (#[trigger] xs[i]) is Sent by {
            reveal(datagrams);
        }
        lemma_owed_weave(h, r, o, b, xs, m, n);
        assert(owing(r.at(p).v) <= probes(h, f));
    }
}

// =====================================================================================================================
// A predicate of every act, along what `whole_next` puts together
// =====================================================================================================================

/// `p` of every act, after those before it.
#[verifier::opaque]
pub open spec fn each_act(p: spec_fn(Seq<Act>, Act) -> bool, a: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < a.len() ==> p(a.take(i), #[trigger] a[i])
}

pub proof fn lemma_each_push(p: spec_fn(Seq<Act>, Act) -> bool, a: Seq<Act>, y: Act)
    requires
        each_act(p, a),
        p(a, y),
    ensures
        each_act(p, a.push(y)),
{
    reveal(each_act);
    let b = a.push(y);
    assert forall|i: int| 0 <= i < b.len() implies p(b.take(i), #[trigger] b[i]) by {
        if i < a.len() {
            assert(b.take(i) =~= a.take(i));
            assert(b[i] == a[i]);
        } else {
            assert(b.take(i) =~= a);
        }
    }
}

/// Recovery's acts join, where `p` holds of each of them after any.
proof fn lemma_each_recs(p: spec_fn(Seq<Act>, Act) -> bool, a: Seq<Act>, ys: Seq<Act>)
    requires
        each_act(p, a),
        forall|f: Seq<Act>, y: Act| is_rec(y) ==> #[trigger] p(f, y),
        forall|v: int| 0 <= v < ys.len() ==> is_rec(#[trigger] ys[v]),
    ensures
        each_act(p, join(a, ys)),
        each_act(p, a + ys),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert forall|v: int| 0 <= v < zs.len() implies is_rec(#[trigger] zs[v]) by {
            assert(zs[v] == ys[v]);
        }
        lemma_each_recs(p, a, zs);
        let y = ys[ys.len() - 1];
        assert(is_rec(y));
        lemma_each_push(p, a + zs, y);
        assert(a + ys =~= (a + zs).push(y));
    }
}

proof fn lemma_each_put(p: spec_fn(Seq<Act>, Act) -> bool, a: Seq<Act>, y: Act)
    requires
        each_act(p, a),
        p(a, moved(a, y)),
    ensures
        each_act(p, put(a, y)),
{
    if !is_rec(y) {
        lemma_each_push(p, a, moved(a, y));
    }
}

/// `xs`, each with recovery's acts at their places.
proof fn lemma_each_weave(p: spec_fn(Seq<Act>, Act) -> bool, r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        each_act(p, b),
        forall|f: Seq<Act>, y: Act| is_rec(y) ==> #[trigger] p(f, y),
        0 <= n <= xs.len(),
        forall|v: int| 0 <= v < xs.len() ==> p(weave(r, m, tx, o, b, xs, v), moved(weave(r, m, tx, o, b, xs, v), #[trigger] xs[v])),
    ensures
        each_act(p, weave(r, m, tx, o, b, xs, n)),
    decreases n,
{
    if n == 0 {
        lemma_steps_rec(r, m, o, stop(r, tx, o, xs, 0));
        lemma_each_recs(p, b, run_acts(r, m, o, stop(r, tx, o, xs, 0)));
    } else {
        lemma_each_weave(p, r, m, tx, o, b, xs, n - 1);
        let a = weave(r, m, tx, o, b, xs, n - 1);
        assert(p(a, moved(a, xs[n - 1])));
        lemma_each_put(p, a, xs[n - 1]);
        let (i, j) = (stop(r, tx, o, xs, n - 1), stop(r, tx, o, xs, n));
        lemma_steps_rec(r, m, i, j);
        lemma_each_recs(p, put(a, xs[n - 1]), run_acts(r, m, i, j));
    }
}

pub proof fn lemma_each_woven(p: spec_fn(Seq<Act>, Act) -> bool, r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>)
    requires
        each_act(p, b),
        forall|f: Seq<Act>, y: Act| is_rec(y) ==> #[trigger] p(f, y),
        forall|v: int| 0 <= v < xs.len() ==> p(weave(r, m, tx, o, b, xs, v), moved(weave(r, m, tx, o, b, xs, v), #[trigger] xs[v])),
    ensures
        each_act(p, woven(r, m, tx, o, b, xs)),
{
    let n = xs.len() as int;
    lemma_each_weave(p, r, m, tx, o, b, xs, n);
    let (i, j) = (stop(r, tx, o, xs, n), r.steps.len() as int);
    lemma_steps_rec(r, m, i, j);
    lemma_each_recs(p, weave(r, m, tx, o, b, xs, n), run_acts(r, m, i, j));
}

/// `xs`, and no step.
pub proof fn lemma_each_puts(p: spec_fn(Seq<Act>, Act) -> bool, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        each_act(p, b),
        0 <= n <= xs.len(),
        forall|v: int| 0 <= v < xs.len() ==> p(put_all(b, xs.take(v)), moved(put_all(b, xs.take(v)), #[trigger] xs[v])),
    ensures
        each_act(p, put_all(b, xs.take(n))),
    decreases n,
{
    if n == 0 {
        assert(xs.take(0) =~= Seq::<Act>::empty());
    } else {
        lemma_each_puts(p, b, xs, n - 1);
        let zs = xs.take(n);
        assert(zs.drop_last() =~= xs.take(n - 1));
        assert(zs.last() == xs[n - 1]);
        lemma_each_put(p, put_all(b, xs.take(n - 1)), xs[n - 1]);
    }
}

/// The act that says where the connection went on, after the first `n` acts and with no datagram past them.
pub proof fn lemma_each_pathed(p: spec_fn(Seq<Act>, Act) -> bool, h: Seq<Ev>, a: Seq<Act>, n: int, from: Addr, to: Addr)
    requires
        each_act(p, a),
        0 <= n,
        forall|f: Seq<Act>, y: Act| !(y is Sent) ==> #[trigger] p(f, y),
        forall|i: int| n <= i < a.len() ==> !((#[trigger] a[i]) is Sent),
    ensures
        each_act(p, pathed(h, a, n, from, to)),
{
    reveal(pathed);
    reveal(each_act);
    lemma_last_opened(a, n);
    let i = last_opened(a, n);
    if i > 0 {
        let g = turned(a, i, to);
        lemma_turned_last(a, i, to);
        assert forall|v: int| 0 <= v < g.len() implies p(g.take(v), #[trigger] g[v]) by {
            if v < i {
                assert(g.take(v) =~= a.take(v));
                assert(g[v] == a[v]);
            } else if v == i {
                assert(g[v] == Act::Path { to });
            } else {
                assert(g[v] == a[v - 1]);
            }
        }
    }
}

/// ... nor does the path act of a timer (`woven::strayed`).
pub proof fn lemma_each_strayed(p: spec_fn(Seq<Act>, Act) -> bool, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, g: Seq<Act>)
    requires
        each_act(p, g),
        forall|f: Seq<Act>, y: Act| !(y is Sent) ==> #[trigger] p(f, y),
    ensures
        each_act(p, strayed(old, u, new, c, g)),
{
    if strays(old, u, new, c) && g.len() > 0 {
        lemma_each_push(p, g, Act::Path { to: road(new, c) });
    }
}

/// Past the first `b` of `woven(.., b, xs)` stands no act that `q` is true of, when it is true of no act of `xs` and none of recovery's.
pub proof fn lemma_woven_past(q: spec_fn(Act) -> bool, r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>)
    requires
        forall|y: Act| is_rec(y) ==> !#[trigger] q(y),
        forall|v: int, f: Seq<Act>| 0 <= v < xs.len() ==> !q(#[trigger] moved(f, xs[v])),
    ensures
        forall|i: int| b.len() <= i < woven(r, m, tx, o, b, xs).len() ==> !q(#[trigger] woven(r, m, tx, o, b, xs)[i]),
{
    let p = |f: Seq<Act>, y: Act| f.len() >= b.len() ==> !q(y);
    assert(each_act(p, b)) by {
        reveal(each_act);
    }
    assert forall|v: int| 0 <= v < xs.len() implies p(weave(r, m, tx, o, b, xs, v), moved(weave(r, m, tx, o, b, xs, v), #[trigger] xs[v])) by {
        assert(!q(moved(weave(r, m, tx, o, b, xs, v), xs[v])));
    }
    lemma_each_woven(p, r, m, tx, o, b, xs);
    let g = woven(r, m, tx, o, b, xs);
    reveal(each_act);
    assert forall|i: int| b.len() <= i < g.len() implies !q(#[trigger] g[i]) by {
        assert(p(g.take(i), g[i]));
    }
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// The clause, as `each_act` takes it.
pub open spec fn keeps(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> spec_fn(Seq<Act>, Act) -> bool {
    |f: Seq<Act>, y: Act| kept_act(h, cfg, l, f, y)
}

/// The clause, of the acts of life `l`.
pub open spec fn kept_all(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    each_act(keeps(h, cfg, l), a)
}

proof fn lemma_keeps_unsent(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    ensures
        forall|f: Seq<Act>, y: Act| !(y is Sent) ==> #[trigger] keeps(h, cfg, l)(f, y),
        forall|f: Seq<Act>, y: Act| is_rec(y) ==> #[trigger] keeps(h, cfg, l)(f, y),
{
    assert forall|f: Seq<Act>, y: Act| !(y is Sent) implies #[trigger] keeps(h, cfg, l)(f, y) by {
        reveal(kept_act);
    }
}

/// A predicate of acts that only a datagram can break.
pub(crate) open spec fn unsent_ok(p: spec_fn(Seq<Act>, Act) -> bool) -> bool {
    &&& forall|f: Seq<Act>, y: Act| !(y is Sent) ==> #[trigger] p(f, y)
    &&& forall|f: Seq<Act>, y: Act| is_rec(y) ==> #[trigger] p(f, y)
}

/// Acts that are no datagrams keep it, woven with any steps, with the act that says where the connection went on, or without.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_each_quiet(
    p: spec_fn(Seq<Act>, Act) -> bool, r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, g: Seq<Ev>, from: Addr, to: Addr)
    requires
        unsent_ok(p),
        each_act(p, b),
        forall|v: int| 0 <= v < xs.len() ==> !((#[trigger] xs[v]) is Sent),
    ensures
        each_act(p, woven(r, m, tx, o, b, xs)),
        each_act(p, pathed(g, woven(r, m, tx, o, b, xs), b.len() as int, from, to)),
        each_act(p, put_all(b, xs)),
{
    assert forall|f: Seq<Act>, v: int| 0 <= v < xs.len() implies p(f, #[trigger] moved(f, xs[v])) && !(moved(f, xs[v]) is Sent) by {
        assert(!(xs[v] is Sent));
    }
    assert forall|v: int| 0 <= v < xs.len() implies p(weave(r, m, tx, o, b, xs, v), moved(weave(r, m, tx, o, b, xs, v), #[trigger] xs[v])) by {}
    lemma_each_woven(p, r, m, tx, o, b, xs);
    let a = woven(r, m, tx, o, b, xs);
    let q = |y: Act| y is Sent;
    assert forall|v: int, f: Seq<Act>| 0 <= v < xs.len() implies !q(#[trigger] moved(f, xs[v])) by {}
    lemma_woven_past(q, r, m, tx, o, b, xs);
    assert forall|v: int| b.len() <= v < a.len() implies !((#[trigger] a[v]) is Sent) by {
        assert(!q(a[v]));
    }
    lemma_each_pathed(p, g, a, b.len() as int, from, to);
    assert forall|v: int| 0 <= v < xs.len() implies p(put_all(b, xs.take(v)), moved(put_all(b, xs.take(v)), #[trigger] xs[v])) by {}
    lemma_each_puts(p, b, xs, xs.len() as int);
    assert(xs.take(xs.len() as int) =~= xs);
}

/// A transmit's datagrams keep what they keep at their places, recovery's acts at theirs, and open no packet.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_each_sends(
    p: spec_fn(Seq<Act>, Act) -> bool, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, g: Seq<Ev>, from: Addr, to: Addr)
    requires
        unsent_ok(p),
        each_act(p, b),
        forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v]) is Sent,
        forall|v: int| 0 <= v < xs.len() ==> p(weave(r, m, true, o, b, xs, v), moved(weave(r, m, true, o, b, xs, v), #[trigger] xs[v])),
    ensures
        each_act(p, woven(r, m, true, o, b, xs)),
        each_act(p, pathed(g, woven(r, m, true, o, b, xs), b.len() as int, from, to)),
{
    lemma_each_woven(p, r, m, true, o, b, xs);
    let a = woven(r, m, true, o, b, xs);
    let q = |y: Act| y is Opened;
    assert forall|v: int, f: Seq<Act>| 0 <= v < xs.len() implies !q(#[trigger] moved(f, xs[v])) by {
        assert(xs[v] is Sent);
    }
    lemma_woven_past(q, r, m, true, o, b, xs);
    assert forall|v: int| b.len() <= v < a.len() implies !((#[trigger] a[v]) is Opened) by {
        assert(!q(a[v]));
    }
    lemma_pathed_still(g, a, b.len() as int, from, to);
    assert(pathed(g, a, b.len() as int, from, to) == a);
}

/// A transmit's datagrams keep the clause, recovery's acts at their places, and open no packet.
#[verifier::spinoff_prover]
proof fn lemma_kept_sends(
    h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, g: Seq<Ev>, from: Addr, to: Addr)
    requires
        polls_from(h, cfg, l, r, o, b, xs, m),
        kept_all(h, cfg, l, b),
    ensures
        kept_all(h, cfg, l, woven(r, m, true, o, b, xs)),
        kept_all(h, cfg, l, pathed(g, woven(r, m, true, o, b, xs), b.len() as int, from, to)),
{
    let p = keeps(h, cfg, l);
    lemma_keeps_unsent(h, cfg, l);
    assert(forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Sent) by {
        reveal(polls_from);
        reveal(datagrams);
    }
    assert forall|v: int| 0 <= v < xs.len() implies p(weave(r, m, true, o, b, xs, v), moved(weave(r, m, true, o, b, xs, v), #[trigger] xs[v])) by {
        lemma_kept_act(h, cfg, l, r, o, b, xs, m, v, weave(r, m, true, o, b, xs, v));
        assert(xs[v] is Sent);
    }
    lemma_each_sends(p, r, o, b, xs, m, g, from, to);
}

/// The acts at a view are those at the one before with what the unit did.
pub proof fn lemma_whole_step(run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        0 <= i,
    ensures
        whole_of(run, units, i + 1) == whole_next(run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i)),
{
}

/// What `whole_next` makes of a life whose unit did no datagram of it.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_next_quiet(
    h: Seq<Ev>, p: spec_fn(Seq<Act>, Act) -> bool, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, j: int, n: int)
    requires
        unsent_ok(p),
        unit_at(h, old, u, new, w, w2),
        !ends_here(old, u, new, w2, j),
        0 <= j < w2.ls.len(),
        each_act(p, if j < w.ls.len() { fs[j] } else { Seq::empty() }),
        n == (if j < w.ls.len() { w.ls[j].acts.len() as int } else { 0 }),
        forall|v: int| 0 <= v < w2.ls[j].acts.skip(n).len() ==> !((#[trigger] w2.ls[j].acts.skip(n)[v]) is Sent),
    ensures
        each_act(p, whole_next(old, u, new, w, w2, fs)[j]),
{
    let b = if j < w.ls.len() { fs[j] } else { Seq::empty() };
    let xs = w2.ls[j].acts.skip(n);
    if ends_here(old, u, new, w2, j) {
        let c = leader(w2, j);
        lemma_ends_shape(h, old, u, new, w, w2, fs, j);
        lemma_each_quiet(p, end_ld(old, u->Transmit_now, new, c), new.slots[c].addrs, true, old.slots[c].q.h3s.conn.ld.steps.len() as int, b, xs,
            arbitrary(), arbitrary(), arbitrary());
    } else if led(w2, j) && new.slots[leader(w2, j)].q.h3s.conn.v_phase_spec() is Open {
        let c = leader(w2, j);
        let o = if old.slots.contains_key(c) { old.slots[c].q.h3s.conn.ld.steps.len() as int } else { 0 };
        lemma_next_pathed(h, old, u, new, w, w2, fs, c);
        lemma_each_quiet(p, new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, u is Transmit, o, b, xs, new.hist, road(old, c), road(new, c));
        lemma_keeps_unsent(h, cfg, l);
        lemma_each_strayed(keeps(h, cfg, l), old, u, new, c,
            pathed(new.hist, woven(new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, u is Transmit, o, b, xs), b.len() as int, road(old, c), road(new, c)));
    } else if cuts_here(old, u, new, w2, j) {
        let c = leader(w2, j);
        lemma_cuts_shape(h, old, u, new, w, w2, fs, j);
        lemma_each_quiet(p, cut_ld(old, u->Datagram_now, new, c), new.slots[c].addrs, false, old.slots[c].q.h3s.conn.ld.steps.len() as int, b, xs,
            arbitrary(), arbitrary(), arbitrary());
    } else {
        lemma_put_shape(old, u, new, w, w2, fs, j);
        lemma_each_quiet(p, arbitrary(), arbitrary(), false, 0, b, xs, arbitrary(), arbitrary(), arbitrary());
    }
}

/// ... and of one that transmitted for it, its connection open.
#[verifier::spinoff_prover]
proof fn lemma_next_sends(
    h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, j: int,
    b: Seq<Act>, xs: Seq<Act>)
    requires
        unit_at(h, old, u, new, w, w2),
        u is Transmit,
        w2.who.contains_key(c),
        old.slots.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        j == w2.who[c],
        j < w.ls.len(),
        b == fs[j],
        xs == w2.ls[j].acts.skip(w.ls[j].acts.len() as int),
        polls_from(h, cfg, l, new.slots[c].q.h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int, b, xs, new.slots[c].addrs),
        kept_all(h, cfg, l, b),
    ensures
        kept_all(h, cfg, l, whole_next(old, u, new, w, w2, fs)[j]),
{
    lemma_next_pathed(h, old, u, new, w, w2, fs, c);
    lemma_kept_sends(
        h, cfg, l, new.slots[c].q.h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int, b, xs, new.slots[c].addrs, new.hist, road(old, c), road(new, c));
}

/// A unit that is no transmit of the life's own slot.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_kept_other(h: Seq<Ev>, cfg: SpecConfig, p: spec_fn(Seq<Act>, Act) -> bool, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, b: Seq<Act>)
    requires
        unsent_ok(p),
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        !(units[i] is Transmit && led_of(run, units, i).0.who[units[i]->Transmit_slot] == j),
        b == (if j < led_of(run, units, i).0.ls.len() { whole_of(run, units, i)[j] } else { Seq::empty() }),
        each_act(p, b),
    ensures
        each_act(p, whole_of(run, units, i + 1)[j]),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let n = if j < w.ls.len() { w.ls[j].acts.len() as int } else { 0 };
    lemma_unit_unsent(h, cfg, run, units, i, j, n);
    lemma_unit_at(h, cfg, run, units, i);
    lemma_whole_step(run, units, i);
    assert(!ends_here(run[i], units[i], run[i + 1], w2, j)) by {
        if ends_here(run[i], units[i], run[i + 1], w2, j) {
            lemma_transmit_acts(h, cfg, run, units, i, j);
            assert(w2.who[leader(w2, j)] == j);
        }
    }
    lemma_next_quiet(h, p, run[i], units[i], run[i + 1], w, w2, whole_of(run, units, i), j, n);
}

/// The acts before a unit have the lives' connection ids as after it.
pub proof fn lemma_tps_back(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
    ensures
        tps_as(led_of(run, units, i).0, ls),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    lemma_led_step(h, cfg, run, units, i);
    assert forall|v: int| 0 <= v < w.ls.len() implies (#[trigger] w.ls[v]).tp == ls[v].tp by {
        assert(life_grows(w.ls[v], w2.ls[v]));
    }
}

/// A transmit unit adds datagrams alone to a life.
#[verifier::spinoff_prover]
pub proof fn lemma_adds_datagrams(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, a: Seq<Act>, a2: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Transmit,
        0 <= j < led_of(run, units, i).0.ls.len(),
        a == led_of(run, units, i).0.ls[j].acts,
        a2 == led_of(run, units, i + 1).0.ls[j].acts,
        a.len() <= a2.len(),
    ensures
        datagrams(a2.skip(a.len() as int)),
{
    hide(server_ok_run);
    lemma_transmit_acts(h, cfg, run, units, i, j);
    reveal(datagrams);
    let xs = a2.skip(a.len() as int);
    assert forall|v: int| 0 <= v < xs.len() implies (#[trigger] xs[v]) is Sent by {
        assert(xs[v] == a2[a.len() + v]);
    }
}

/// What the transmit of an open connection goes from.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_open_from(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        led_of(run, units, i + 1).0.who[c] == led_of(run, units, i).0.who[c],
        0 <= led_of(run, units, i).0.who[c] < led_of(run, units, i).0.ls.len(),
        run[i].slots.contains_key(c),
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            &&& polls_from(h, cfg, ls[j], run[i + 1].slots[c].q.h3s.conn.ld, run[i].slots[c].q.h3s.conn.ld.steps.len() as int, whole_of(run, units, i)[j],
                w2.ls[j].acts.skip(w.ls[j].acts.len() as int), run[i + 1].slots[c].addrs)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let j = w.who[c];
    let l = ls[j];
    lemma_open_any(h, cfg, run, units, i, c);
    lemma_open_polled(h, cfg, run, units, i, c);
    lemma_owed_upto(h, cfg, run, units, i, c);
    lemma_home_tally(h, cfg, ls, run, units, i, c);
    let (r, m) = (new.slots[c].q.h3s.conn.ld, new.slots[c].addrs);
    let o = old.slots[c].q.h3s.conn.ld.steps.len() as int;
    let (b, xs) = (fs[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
    lemma_adds_datagrams(h, cfg, run, units, i, j, w.ls[j].acts, w2.ls[j].acts);
    assert(polls_from(h, cfg, l, r, o, b, xs, m)) by {
        reveal(polls_from);
    }
}

/// The transmit of a connection that is open after it.
#[verifier::spinoff_prover]
proof fn lemma_kept_open(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        kept_all(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
    ensures
        kept_all(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i + 1)[led_of(run, units, i).0.who[c]]),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    lemma_open_from(h, cfg, ls, run, units, i, c);
    lemma_unit_at(h, cfg, run, units, i);
    lemma_whole_step(run, units, i);
    let j = w.who[c];
    lemma_next_sends(
        h, cfg, ls[j], run[i], units[i], run[i + 1], w, w2, whole_of(run, units, i), c, j, whole_of(run, units, i)[j],
        w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
}

/// Up to its last open datagram, the transmit that ended its connection is woven, and keeps the clause as one of an open connection does.
#[verifier::spinoff_prover]
proof fn lemma_kept_ended(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, y: Rec)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Transmit,
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        kept_all(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (j, e) = (w.who[c], run[i].slots[c].q.h3s.conn);
            let (m, a) = (w.ls[j].acts.len() as int, w2.ls[j].acts);
            &&& 0 <= j < w.ls.len() && w.ls[j].acts.is_prefix_of(a)
            &&& m < y.n <= a.len() && ld_ok(y.r) && y.r.grew(e.ld) && tied(sents(y.r.steps), flights(run[i + 1].hist, a.take(y.n)), y.addrs)
            &&& polls_on(y.r, e.ld.steps.len() as int)
        }),
        kept_all(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            let zs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int).take(y.n - w.ls[j].acts.len());
            kept_all(h, cfg, ls[j], woven(y.r, y.addrs, true, run[i].slots[c].q.h3s.conn.ld.steps.len() as int, whole_of(run, units, i)[j], zs))
        }),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let (a, a2, b, l) = (w.ls[j].acts, w2.ls[j].acts, whole_of(run, units, i)[j], ls[j]);
    let m = a.len() as int;
    let zs = a2.skip(m).take(y.n - m);
    let e = run[i].slots[c].q.h3s.conn.ld;
    let o = e.steps.len() as int;
    lemma_transmit_acts(h, cfg, run, units, i, j);
    assert forall|v: int| 0 <= v < zs.len() implies (#[trigger] zs[v]) is Sent by {
        assert(zs[v] == a2[m + v]);
    }
    lemma_ends_start(h, cfg, run, units, i, c, y);
    lemma_owed_upto(h, cfg, run, units, i, c);
    lemma_home_tally(h, cfg, ls, run, units, i, c);
    assert(y.r.at(o) == e.now_state() && y.r.steps.take(o) == e.steps) by {
        reveal(LdRun::grew);
        assert(y.r.steps.take(o) =~= e.steps);
    }
    assert(even(h, y.r, o, b)) by {
        reveal(even);
    }
    assert(polls_from(h, cfg, l, y.r, o, b, zs, y.addrs)) by {
        reveal(polls_from);
        reveal(datagrams);
    }
    lemma_kept_sends(h, cfg, l, y.r, o, b, zs, y.addrs, arbitrary(), arbitrary(), arbitrary());
}

/// A datagram that is a close weighs nothing.
proof fn lemma_kept_light(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act)
    requires
        y matches Act::Sent { ps, .. } ==> crate::recs::all_close(ps),
    ensures
        kept_act(h, cfg, l, a, y),
{
    reveal(kept_act);
    if let Act::Sent { at, ps, .. } = y {
        if weighs_any(h, at as int, ps) {
            let i = choose|i: int| 0 <= i < ps.len() && (#[trigger] pkt_of(ev_now(h[at as int]), ev_peer(h[at as int]), ps[i])).counts;
            assert(ps[i].padding == 0);
            assert(eliciting(ps[i].frames));
            assert(false);
        }
    }
}

/// The transmit that ended its connection.
#[verifier::spinoff_prover]
proof fn lemma_kept_ending(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        kept_all(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
    ensures
        kept_all(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i + 1)[led_of(run, units, i).0.who[c]]),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    lemma_unit_at(h, cfg, run, units, i);
    let (a, a2, b, l) = (w.ls[j].acts, w2.ls[j].acts, whole_of(run, units, i)[j], ls[j]);
    let m = a.len() as int;
    let xs = a2.skip(m);
    let p = keeps(h, cfg, l);
    let y = crate::ending_home::lemma_ending_split(h, cfg, run, units, i, c);
    if y.n <= m {
        assert forall|v: int| 0 <= v < xs.len() implies p(put_all(b, xs.take(v)), moved(put_all(b, xs.take(v)), #[trigger] xs[v])) by {
            assert(crate::home_end::quit_act(xs[v]));
            lemma_kept_light(h, cfg, l, put_all(b, xs.take(v)), xs[v]);
        }
        lemma_each_puts(p, b, xs, xs.len() as int);
        assert(xs.take(xs.len() as int) =~= xs);
    } else {
        let k = y.n - m;
        let (zs, us) = (xs.take(k), xs.skip(k));
        let g = woven(y.r, y.addrs, true, old.slots[c].q.h3s.conn.ld.steps.len() as int, b, zs);
        lemma_kept_ended(h, cfg, ls, run, units, i, c, y);
        assert forall|v: int| 0 <= v < us.len() implies p(put_all(g, us.take(v)), moved(put_all(g, us.take(v)), #[trigger] us[v])) by {
            assert(us[v] == xs[k + v]);
            assert(crate::home_end::quit_act(xs[k + v]));
            lemma_kept_light(h, cfg, l, put_all(g, us.take(v)), us[v]);
        }
        lemma_each_puts(p, g, us, us.len() as int);
        assert(us.take(us.len() as int) =~= us);
    }
}

/// The transmit of a connection that is not open after it.
#[verifier::spinoff_prover]
proof fn lemma_kept_shut(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        !(run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        kept_all(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
    ensures
        kept_all(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i + 1)[led_of(run, units, i).0.who[c]]),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    lemma_unit_at(h, cfg, run, units, i);
    let (a, a2, b, l) = (w.ls[j].acts, w2.ls[j].acts, whole_of(run, units, i)[j], ls[j]);
    let m = a.len() as int;
    let xs = a2.skip(m);
    let p = keeps(h, cfg, l);
    if old.slots[c].q.h3s.conn.v_phase_spec() is Open {
        lemma_kept_ending(h, cfg, ls, run, units, i, c);
    } else {
        let y = lemma_transmit_ends(h, cfg, run, units, i, c);
        assert(y.n <= m);
        lemma_transmit_acts(h, cfg, run, units, i, j);
        assert(!ends_here(old, u, new, w2, j)) by {
            if ends_here(old, u, new, w2, j) {
                lemma_leads(old, u, new, w, w2, h, c);
                reveal(ending_unit);
            }
        }
        lemma_leads(old, u, new, w, w2, h, c);
        lemma_put_shape(old, u, new, w, w2, whole_of(run, units, i), j);
        assert forall|v: int| 0 <= v < xs.len() implies p(put_all(b, xs.take(v)), moved(put_all(b, xs.take(v)), #[trigger] xs[v])) by {
            assert(xs[v] == a2[m + v]);
            assert(crate::recs::all_close(xs[v]->Sent_ps) && xs[v] is Sent) by {
                reveal(closes_from);
            }
            lemma_kept_light(h, cfg, l, put_all(b, xs.take(v)), xs[v]);
        }
        lemma_each_puts(p, b, xs, xs.len() as int);
        assert(xs.take(xs.len() as int) =~= xs);
    }
}

/// The clause at every view, of the lives as they came to be.
#[verifier::spinoff_prover]
proof fn lemma_kept_upto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        kept_all(h, cfg, ls[j], whole_of(run, units, k)[j]),
    decreases k,
{
    hide(server_ok_run);
    if k == 0 {
        assert(led_of(run, units, 0).0.ls.len() == 0);
    } else {
        let i = k - 1;
        let (u, w) = (units[i], led_of(run, units, i).0);
        let b = if j < w.ls.len() { whole_of(run, units, i)[j] } else { Seq::empty() };
        lemma_tps_back(h, cfg, ls, run, units, i);
        if j < w.ls.len() {
            lemma_kept_upto(h, cfg, ls, run, units, i, j);
        } else {
            reveal(each_act);
        }
        if u is Transmit && w.who[u->Transmit_slot] == j {
            let c = u->Transmit_slot;
            lemma_transmit_acts(h, cfg, run, units, i, j);
            if run[k].slots[c].q.h3s.conn.v_phase_spec() is Open {
                lemma_kept_open(h, cfg, ls, run, units, i, c);
            } else {
                lemma_kept_shut(h, cfg, ls, run, units, i, c);
            }
        } else {
            lemma_keeps_unsent(h, cfg, ls[j]);
            lemma_kept_other(h, cfg, keeps(h, cfg, ls[j]), run, units, i, j, b);
        }
    }
}

// =====================================================================================================================
// What callers use
// =====================================================================================================================

/// Before every datagram with a packet in flight of a whole life of a run the controller has taken every loss.
#[verifier::spinoff_prover]
pub proof fn lemma_kept_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        same_lives(ls, whole(run, units, ls)),
        accounts_woven(h, cfg, ls),
        accounts_woven(h, cfg, whole(run, units, ls)),
        0 <= j < ls.len(),
    ensures
        lost_counted(h, cfg, whole(run, units, ls)[j]),
{
    hide(server_ok_run);
    let (ms, n) = (whole(run, units, ls), units.len() as int);
    assert(led_of(run, units, n).0.ls == ls) by {
        reveal(lives_are);
    }
    assert(tps_as(led_of(run, units, n).0, ms));
    assert(ms[j].acts == whole_of(run, units, n)[j]);
    lemma_kept_upto(h, cfg, ms, run, units, n, j);
    let l = ms[j];
    assert forall|i: int| 0 <= i < l.acts.len() implies ((#[trigger] l.acts[i]) matches Act::Sent { at, ps, .. } ==> weighs_any(h, at as int, ps)
        ==> none_kept(h, cfg, l, l.acts.take(i)) || takes_reserve(ps) || probes(h, l.acts.take(i)) > 0 && can_probe(ps)) by {
        reveal(each_act);
        reveal(kept_act);
        assert(keeps(h, cfg, l)(l.acts.take(i), l.acts[i]));
    }
}

} // verus!
