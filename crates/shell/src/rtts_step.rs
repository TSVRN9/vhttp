//! The round-trip step of `road_upto` (row mm-rec-paths; docs/areas/cl-recpaths5.md): the round trips at view `m`, from the road at
//! every view up to `m`, by the walk (`paths_all::lemma_rtt_upto`). The road part of `dg_held` is read off `road_view` at the view
//! before the datagram; what that does not say is `dg_left`.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::gone_paths::{open_one, rtts_at};
use crate::lives::*;
use crate::master::*;
use crate::paths_agree::pkt_kept;
use crate::paths_all::*;
use crate::paths_heard::{dg_case, dg_of};
use crate::paths_valid::answers_kept;
use crate::paths_run::{open_led, rtt_told, rtt_view};
use crate::paths_unit::{roads_kept, Dg};
use crate::pathed::road;
use crate::road_upto::*;
use crate::slept::*;
use crate::theorem::*;
use crate::woven::*;
use quic::api_spec::ld_run::LdRun;
use quic::datagram::PathId;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quictls::glue::TlsCall;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_ran::ack_tp_in;
#[cfg(verus_keep_ghost)]
use crate::home_rtt::tps_as;
#[cfg(verus_keep_ghost)]
use crate::paths_carry::carried;

verus! {

/// Before entry `k` of a datagram nothing can have moved the acts: the path they were on as it arrived is not one that failed
/// validation (`path_failed`: a failure the server's timers have not seen), and no earlier entry is a 1-RTT packet from another
/// address. A 1-RTT packet is the last of its datagram (RFC 9000 §12.2), which is not proved of the log.
pub open spec fn calm_before(g: Dg, k: int) -> bool {
    let x = current_path(g.h, g.cfg, g.l, g.b);
    &&& g.b.len() > 0
    &&& !path_failed(g.h, g.cfg, g.l, g.b, x)
    &&& forall|j: int| g.n0 <= j < k ==> one_rtt_from(g.h, g.at, x, #[trigger] g.log[j])
}

/// Entry `e` of the datagram read at event `at`, if a 1-RTT packet, came from `x`.
pub open spec fn one_rtt_from(h: Seq<Ev>, at: int, x: Addr, e: TlsCall) -> bool {
    e matches TlsCall::Got { p, .. } ==> (p.kind is OneRtt ==> ev_peer(h[at]) == x)
}

/// What `road_view` before a datagram does not say of its packets, of entry `k`: where something can have moved them
/// (`calm_before` false) the acts before it have the connection where the acts before the datagram had it; and of a 1-RTT packet
/// no answer is lost at any of its frames (row mm-past-full).
pub open spec fn entry_left(g: Dg, k: int) -> bool {
    &&& !calm_before(g, k) ==> current_path(g.h, g.cfg, g.l, g.laid(k)) == current_path(g.h, g.cfg, g.l, g.b)
    &&& g.log[k]->Got_p.kind is OneRtt ==> pkt_kept(g.h, g.laid(k), moved(g.laid(k), g.all()[g.xs(k).len() as int]), g.m, g.state(k).0,
        g.state(k).1, g.hs, g.path, g.now, ack_tp_in(g.log.take(k).take(g.log[k]->Got_seen as int)))
}

/// Open (row mm-rec-paths), of each datagram heard on a path the slot had:
/// - no answer lost (`answers_kept`, and `entry_left`'s second part);
/// - the datagram's earlier packets leave the acts' path where it was, where `calm_before` does not give it (`entry_left`'s first
///   part, `lemma_calm_road`);
/// - a path the acts already hold failed before the datagram, the server's timers not having seen it (`road_view`'s second case),
///   is the one the acts are on.
#[verifier::opaque]
pub open spec fn dg_left(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    forall|i: int, c: ConnId|
        0 <= i < units.len() && led_of(run, units, i).0.who.contains_key(c) && open_led(run, units, i + 1, c) && dg_case(run, units, i, c)
            && carried(h, cfg, ls, run, units, i, c) ==> {
            let g = #[trigger] dg_of(cfg, ls, run, units, h, i, c);
            &&& answers_kept(h, run, units, i, c)
            &&& forall|k: int| g.n0 <= k < g.log.len() && (#[trigger] g.log[k]) is Got ==> entry_left(g, k)
            &&& path_failed(h, cfg, g.l, g.b, road(run[i], c)) ==> road(run[i], c) == current_path(h, cfg, g.l, g.b)
        }
}

/// An act that moves no connection off `x`, forgets no path and reads no clock.
pub open spec fn calm_act(h: Seq<Ev>, x: Addr, y: Act) -> bool {
    &&& !(y is Sent || y is Dropped || y is Tick || y is Path)
    &&& y matches Act::Opened { at, p, .. } ==> (p.kind is OneRtt ==> ev_peer(h[at]) == x)
}

pub open spec fn calm_from(h: Seq<Ev>, x: Addr, a: Seq<Act>, n: int) -> bool {
    forall|i: int| n <= i < a.len() ==> calm_act(h, x, #[trigger] a[i])
}

/// A life that does only such acts holds no frame or forgetting against what it had received and sent.
proof fn lemma_calm_grows(h: Seq<Ev>, b: Seq<Act>, a: Seq<Act>, x: Addr, f: SpecFrame)
    requires
        b.is_prefix_of(a),
        calm_from(h, x, a, b.len() as int),
    ensures
        times_in(frames_in(h, a), f) >= times_in(frames_in(h, b), f),
        validated(h, b, x) ==> validated(h, a, x),
        carried_full(h, b, x) ==> carried_full(h, a, x),
{
    crate::paths_valid::lemma_in_prefix(h, b, a);
    lemma_times_prefix(frames_in(h, b), frames_in(h, a), f);
    lemma_since_more(b, a, x);
    let (sb, sa) = (since_drop(b, x), since_drop(a, x));
    if answered_in(h, sb, x) {
        let (i, j) = choose|i: int, j: int| #![trigger frames_out(h, sb)[i], frames_in(h, sb)[j]]
            0 <= i < frames_out(h, sb).len() && 0 <= j < frames_in(h, sb).len() && frames_out(h, sb)[i].peer == x && (frames_out(h, sb)[i].f matches SpecFrame::PathChallenge(d)
                && frames_in(h, sb)[j].f == SpecFrame::PathResponse(d));
        let d = frames_out(h, sb)[i].f->PathChallenge_0;
        crate::amps::lemma_more_acts(h, sb, sa, x);
        assert(crate::amps::asked_to(h, sb, d, x));
        let u = choose|u: int| 0 <= u < frames_out(h, sa).len() && (#[trigger] frames_out(h, sa)[u]).peer == x && frames_out(h, sa)[u].f
            == SpecFrame::PathChallenge(d);
        crate::paths_valid::lemma_in_prefix(h, sb, sa);
        assert(frames_in(h, sa)[j] == frames_in(h, sb)[j]);
        assert(answered_in(h, sa, x));
    }
    if exists|i: int| 0 <= i < b.len() && ((#[trigger] b[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == x) {
        let i = choose|i: int| 0 <= i < b.len() && ((#[trigger] b[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == x);
        assert(a[i] == b[i]);
    }
    if exists|i: int| 0 <= i < b.len() && #[trigger] challenged(h, b, i, x, true) && ev_data(h[b[i]->Sent_at]).len() >= 1200
        && forall|m: int| i < m < b.len() ==> #[trigger] b[m] != (Act::Dropped { to: x }) {
        let i = choose|i: int| 0 <= i < b.len() && #[trigger] challenged(h, b, i, x, true) && ev_data(h[b[i]->Sent_at]).len() >= 1200
            && forall|m: int| i < m < b.len() ==> #[trigger] b[m] != (Act::Dropped { to: x });
        assert(a[i] == b[i]);
        lemma_challenged_more(h, b, a, i, x);
        assert forall|m: int| i < m < a.len() implies #[trigger] a[m] != (Act::Dropped { to: x }) by {
            if m < b.len() {
                assert(a[m] == b[m]);
            } else {
                assert(calm_act(h, x, a[m]));
            }
        }
        assert(challenged(h, a, i, x, true));
    }
}

proof fn lemma_times_prefix(a: Seq<Fr>, b: Seq<Fr>, f: SpecFrame)
    requires
        a.is_prefix_of(b),
    ensures
        times_in(b, f) >= times_in(a, f),
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        assert(a.is_prefix_of(b.drop_last())) by {
            assert(b.drop_last().take(a.len() as int) =~= b.take(a.len() as int));
        }
        lemma_times_prefix(a, b.drop_last(), f);
    }
}

/// The acts since `x` was last forgotten only grow, where no path is forgotten.
proof fn lemma_since_more(b: Seq<Act>, a: Seq<Act>, x: Addr)
    requires
        b.is_prefix_of(a),
        forall|i: int| b.len() <= i < a.len() ==> !((#[trigger] a[i]) is Dropped),
    ensures
        since_drop(b, x).is_prefix_of(since_drop(a, x)),
    decreases a.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        let q = a.drop_last();
        assert(b.is_prefix_of(q)) by {
            assert(q.take(b.len() as int) =~= a.take(b.len() as int));
        }
        assert forall|i: int| b.len() <= i < q.len() implies !((#[trigger] q[i]) is Dropped) by {
            assert(q[i] == a[i]);
        }
        lemma_since_more(b, q, x);
        assert(!(a[a.len() - 1] is Dropped));
        assert(since_drop(a, x) == since_drop(q, x).push(a.last()));
        assert(since_drop(q, x).push(a.last()).take(since_drop(b, x).len() as int) =~= since_drop(q, x).take(since_drop(b, x).len() as int));
    }
}

/// An answered challenge stays answered.
proof fn lemma_challenged_more(h: Seq<Ev>, b: Seq<Act>, a: Seq<Act>, i: int, x: Addr)
    requires
        0 <= i < b.len(),
        a[i] == b[i],
        forall|f: SpecFrame| times_in(frames_in(h, a), f) >= #[trigger] times_in(frames_in(h, b), f),
    ensures
        challenged(h, b, i, x, true) ==> challenged(h, a, i, x, true),
        challenged(h, a, i, x, false) ==> challenged(h, b, i, x, false),
{
}

/// No clock is read by those acts.
proof fn lemma_calm_time(h: Seq<Ev>, b: Seq<Act>, a: Seq<Act>, x: Addr)
    requires
        0 < b.len(),
        b.is_prefix_of(a),
        calm_from(h, x, a, b.len() as int),
    ensures
        time_of(h, a) == time_of(h, b),
    decreases a.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        let q = a.drop_last();
        lemma_calm_drop(h, b, a, x);
        lemma_calm_time(h, b, q, x);
        assert(calm_act(h, x, a[a.len() - 1]));
    }
}

proof fn lemma_calm_drop(h: Seq<Ev>, b: Seq<Act>, a: Seq<Act>, x: Addr)
    requires
        b.len() < a.len(),
        b.is_prefix_of(a),
        calm_from(h, x, a, b.len() as int),
    ensures
        b.is_prefix_of(a.drop_last()),
        calm_from(h, x, a.drop_last(), b.len() as int),
{
    let q = a.drop_last();
    assert(q.take(b.len() as int) =~= a.take(b.len() as int));
    assert forall|i: int| b.len() <= i < q.len() implies calm_act(h, x, #[trigger] q[i]) by {
        assert(q[i] == a[i]);
    }
}

/// A validation of `x` that has failed after such acts had failed before them (RFC 9000 §8.2.4): they send nothing and read no
/// clock.
proof fn lemma_calm_failed(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, a: Seq<Act>, x: Addr)
    requires
        0 < b.len(),
        b.is_prefix_of(a),
        calm_from(h, x, a, b.len() as int),
        path_failed(h, cfg, l, a, x),
    ensures
        path_failed(h, cfg, l, b, x),
{
    lemma_calm_time(h, b, a, x);
    let n = choose|n: int| 0 <= n < a.len() && #[trigger] challenged(h, a, n, x, false) && {
        let t = waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x);
        &&& t <= time_of(h, a)
        &&& forall|i: int| n < i < a.len() ==> !#[trigger] challenged(h, a, i, x, true) && !came_from(h, a, i, x, t)
        &&& !validated(h, a, x) || !carried_full(h, a, x) && ev_data(h[a[n]->Sent_at]).len() >= MIN_INITIAL_DATAGRAM
    };
    if n >= b.len() {
        assert(calm_act(h, x, a[n]));
    }
    assert(a[n] == b[n] && a.take(n) =~= b.take(n));
    assert forall|f: SpecFrame| times_in(frames_in(h, a), f) >= #[trigger] times_in(frames_in(h, b), f) by {
        lemma_calm_grows(h, b, a, x, f);
    }
    lemma_calm_grows(h, b, a, x, SpecFrame::Ping);
    lemma_challenged_more(h, b, a, n, x);
    let t = waits_until(h, cfg, l, b.take(n), ev_now(h[b[n]->Sent_at]), x);
    assert forall|i: int| n < i < b.len() implies !#[trigger] challenged(h, b, i, x, true) && !came_from(h, b, i, x, t) by {
        assert(a[i] == b[i] && a.take(i + 1) =~= b.take(i + 1));
        lemma_challenged_more(h, b, a, i, x);
        assert(!challenged(h, a, i, x, true) && !came_from(h, a, i, x, t));
    }
    assert(challenged(h, b, n, x, false));
}

/// So the connection stays on `x`.
proof fn lemma_calm_path(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, a: Seq<Act>)
    requires
        0 < b.len(),
        b.is_prefix_of(a),
        calm_from(h, current_path(h, cfg, l, b), a, b.len() as int),
        !path_failed(h, cfg, l, b, current_path(h, cfg, l, b)),
    ensures
        current_path(h, cfg, l, a) == current_path(h, cfg, l, b),
    decreases a.len(),
{
    let x = current_path(h, cfg, l, b);
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        lemma_calm_drop(h, b, a, x);
        lemma_calm_path(h, cfg, l, b, a.drop_last());
        assert(calm_act(h, x, a[a.len() - 1]));
        if path_failed(h, cfg, l, a, x) {
            lemma_calm_failed(h, cfg, l, b, a, x);
        }
    }
}

/// The acts of the first `k` entries are calm, and begin those of the first `j`.
proof fn lemma_calm_entries(g: Dg, k: int, j: int, x: Addr)
    requires
        k <= j <= g.log.len(),
        forall|i: int| g.n0 <= i < k ==> one_rtt_from(g.h, g.at, x, #[trigger] g.log[i]),
    ensures
        g.xs(k).is_prefix_of(g.xs(j)),
        calm_from(g.h, x, g.xs(k), 0),
    decreases j,
{
    if j <= g.n0 || j <= 0 {
    } else if k < j {
        lemma_calm_entries(g, k, j - 1, x);
        assert(g.xs(j) =~= g.xs(j - 1) || g.xs(j) =~= g.xs(j - 1).push(g.xs(j).last()));
        assert(g.xs(j).take(g.xs(k).len() as int) =~= g.xs(j - 1).take(g.xs(k).len() as int));
    } else {
        lemma_calm_entries(g, k - 1, k - 1, x);
        assert(g.xs(j).take(g.xs(k).len() as int) =~= g.xs(k));
        let p = g.xs(k - 1);
        assert forall|i: int| 0 <= i < g.xs(k).len() implies calm_act(g.h, x, #[trigger] g.xs(k)[i]) by {
            if i < p.len() {
                assert(g.xs(k)[i] == p[i]);
            } else {
                assert(one_rtt_from(g.h, g.at, x, g.log[k - 1]));
            }
        }
    }
}

/// Calm acts woven with recovery's stay calm (recovery sends, forgets and moves nothing).
proof fn lemma_calm_weave(h: Seq<Ev>, x: Addr, r: LdRun, m: Map<PathId, Addr>, o: int, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        0 < b.len(),
        0 <= n <= xs.len(),
        forall|i: int| 0 <= i < n ==> calm_act(h, x, #[trigger] xs[i]),
    ensures
        b.is_prefix_of(weave(r, m, false, o, b, xs, n)),
        calm_from(h, x, weave(r, m, false, o, b, xs, n), b.len() as int),
    decreases n,
{
    if n == 0 {
        let i = stop(r, false, o, xs, 0);
        crate::woven::lemma_steps_rec(r, m, o, i);
        lemma_calm_join(h, x, b, b, run_acts(r, m, o, i));
    } else {
        lemma_calm_weave(h, x, r, m, o, b, xs, n - 1);
        let w = weave(r, m, false, o, b, xs, n - 1);
        assert(calm_act(h, x, xs[n - 1]));
        let p = put(w, xs[n - 1]);
        if !crate::strip::is_rec(xs[n - 1]) {
            let y = moved(w, xs[n - 1]);
            assert(calm_act(h, x, y));
            assert(p == w.push(y));
            lemma_calm_join(h, x, b, w, seq![y]);
            assert(w + seq![y] =~= p);
        }
        let (i, j) = (stop(r, false, o, xs, n - 1), stop(r, false, o, xs, n));
        crate::woven::lemma_steps_rec(r, m, i, j);
        lemma_calm_join(h, x, b, p, run_acts(r, m, i, j));
    }
}

/// ... appended to a life that had them after `b`: recovery's, or calm ones.
proof fn lemma_calm_join(h: Seq<Ev>, x: Addr, b: Seq<Act>, w: Seq<Act>, ys: Seq<Act>)
    requires
        0 < b.len(),
        b.is_prefix_of(w),
        calm_from(h, x, w, b.len() as int),
        forall|i: int| 0 <= i < ys.len() ==> calm_act(h, x, #[trigger] ys[i]) || crate::strip::is_rec(ys[i]) && !(ys[i] is Path),
    ensures
        b.is_prefix_of(w + ys),
        calm_from(h, x, w + ys, b.len() as int),
        join(w, ys) == w + ys,
{
    assert((w + ys).take(b.len() as int) =~= w.take(b.len() as int));
    assert forall|i: int| b.len() <= i < (w + ys).len() implies calm_act(h, x, #[trigger] (w + ys)[i]) by {
        if i < w.len() {
            assert((w + ys)[i] == w[i]);
        } else {
            assert((w + ys)[i] == ys[i - w.len()]);
        }
    }
}

/// Where nothing can have moved them, the acts before a packet have the connection where the datagram found it (RFC 9000 §9.3).
pub proof fn lemma_calm_road(g: Dg, k: int)
    requires
        calm_before(g, k),
        g.n0 <= k <= g.log.len(),
    ensures
        current_path(g.h, g.cfg, g.l, g.laid(k)) == current_path(g.h, g.cfg, g.l, g.b),
{
    let x = current_path(g.h, g.cfg, g.l, g.b);
    let n = g.xs(k).len() as int;
    lemma_calm_entries(g, k, g.log.len() as int, x);
    assert forall|i: int| 0 <= i < n implies calm_act(g.h, x, #[trigger] g.all()[i]) by {
        assert(g.all().take(n)[i] == g.xs(k)[i]);
    }
    lemma_calm_weave(g.h, x, g.r, g.m, g.o, g.b, g.all(), n);
    lemma_calm_path(g.h, g.cfg, g.l, g.b, g.laid(k));
}

/// `dg_held` of the units before `m`, from the road at the views up to `m`.
#[verifier::spinoff_prover]
proof fn lemma_dg_road(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m <= units.len(),
        dg_left(h, cfg, ls, run, units),
        road_upto(h, cfg, ls, run, units, m),
    ensures
        dg_held_upto(h, cfg, ls, run, units, m),
{
    hide(server_ok_run);
    reveal(dg_held_upto);
    assert forall|i: int, c: ConnId|
        0 <= i < m && i < units.len() && led_of(run, units, i).0.who.contains_key(c) && open_led(run, units, i + 1, c) && dg_case(run, units, i, c)
            && carried(h, cfg, ls, run, units, i, c) implies answers_kept(h, run, units, i, c) && roads_kept(#[trigger] dg_of(cfg, ls, run, units, h, i, c)) by {
        crate::paths_run::lemma_was_open(h, cfg, run, units, i, c);
        assert(open_one(run, units, i, c));
        assert(road_view(h, cfg, ls, run, units, i, c)) by {
            reveal(road_upto);
        }
        lemma_roads_of(h, cfg, ls, run, units, i, c);
    }
}

/// ... of one datagram.
#[verifier::spinoff_prover]
proof fn lemma_roads_of(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        open_led(run, units, i + 1, c),
        dg_case(run, units, i, c),
        carried(h, cfg, ls, run, units, i, c),
        road_view(h, cfg, ls, run, units, i, c),
        dg_left(h, cfg, ls, run, units),
    ensures
        answers_kept(h, run, units, i, c),
        roads_kept(dg_of(cfg, ls, run, units, h, i, c)),
{
    hide(server_ok_run);
    let g = dg_of(cfg, ls, run, units, h, i, c);
    crate::paths_rtt::lemma_apart_at(h, cfg, run, units, i, c);
    reveal(dg_left);
    reveal(roads_kept);
    assert forall|k: int| g.n0 <= k < g.log.len() && (#[trigger] g.log[k]) is Got implies current_path(g.h, g.cfg, g.l, g.laid(k))
        == current_path(g.h, g.cfg, g.l, g.b) by {
        assert(entry_left(g, k));
        if calm_before(g, k) {
            lemma_calm_road(g, k);
        }
    }
    let q = run[i].slots[c].q.h3s.conn.paths.paths.active_spec();
    assert(g.b == whole_of(run, units, i)[led_of(run, units, i).0.who[c]] && g.l == ls[led_of(run, units, i).0.who[c]] && g.h == h && g.cfg == cfg);
    assert(g.m == run[i].slots[c].addrs && run[i].slots[c].addrs.contains_key(q));
    assert(g.w == q) by {
        assert(g.w == quic::api_spec::evict::path_slot(q));
        assert(q < quic::path::MAX_PATHS);
    }
    assert(g.m[g.w] == current_path(h, cfg, g.l, g.b));
}

/// The round-trip step (RFC 9002 §5).
#[verifier::spinoff_prover]
pub proof fn lemma_rtts_step(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        quiet_windows_upto(h, cfg, ls, run, units, units.len() as int),
        open_carried_upto(h, cfg, ls, run, units, units.len() as int),
        dg_left(h, cfg, ls, run, units),
    ensures
        rtts_step(h, cfg, ls, run, units),
{
    hide(server_ok_run);
    reveal(rtts_step);
    assert forall|m: int| 0 <= m <= units.len() && #[trigger] road_upto(h, cfg, ls, run, units, m) && rtts_upto(h, cfg, ls, run, units, m - 1)
        implies rtts_upto(h, cfg, ls, run, units, m) by {
        crate::resting::lemma_tps_back(h, cfg, run, units, ls, m, units.len() as int);
        lemma_upto_less(h, cfg, ls, run, units, m, units.len() as int);
        lemma_dg_road(h, cfg, ls, run, units, m);
        lemma_rtt_upto(h, cfg, ls, run, units, m);
        reveal(rtts_upto);
        assert forall|k: int, c: ConnId| 0 <= k <= m && #[trigger] open_one(run, units, k, c) implies rtts_at(h, cfg, ls, run, units, k, c) by {
            assert(open_led(run, units, k, c));
            reveal(rtts_at);
            reveal(rtt_view);
            reveal(rtt_told);
        }
    }
}

} // verus!
