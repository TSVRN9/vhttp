//! A datagram heard moves no connection off its path before its last packet (RFC 9000 §9.3; row mm-rec-paths;
//! `rtts_step::entry_left`): the entries before hold no 1-RTT packet, and what they and loss recovery do sends nothing, forgets no
//! path and reads no clock. Not where a validation of that path had failed already, the server's timers not having seen it.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::lives::*;
use crate::master::*;
use crate::paths_unit::Dg;
use crate::theorem::*;
use crate::woven::*;
use quic::api_spec::ld_run::LdRun;
use quic::codes::MIN_INITIAL_DATAGRAM;
use quic::datagram::PathId;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;

verus! {

/// Nothing can move the acts before entry `k` of a datagram: the path they were on as it arrived is not one that failed
/// validation (`path_failed`: a failure the server's timers have not seen). The entries before it hold no 1-RTT packet
/// (RFC 9000 §12.2; `quictls::one_short`).
pub open spec fn calm_before(g: Dg) -> bool {
    &&& g.b.len() > 0
    &&& !path_failed(g.h, g.cfg, g.l, g.b, current_path(g.h, g.cfg, g.l, g.b))
}

/// An act that moves no connection off `x`, forgets no path and reads no clock.
pub open spec fn calm_act(h: Seq<Ev>, x: Addr, y: Act) -> bool {
    &&& !(y is Sent || y is Dropped || y is Tick || y is Path)
    &&& y matches Act::Opened { at, p, .. } ==> (p.kind is OneRtt ==> ev_peer(h[at]) == x)
}

pub open spec fn calm_from(h: Seq<Ev>, x: Addr, a: Seq<Act>, n: int) -> bool {
    forall|i: int| n <= i < a.len() ==> calm_act(h, x, #[trigger] a[i])
}

/// A life that does only such acts has every frame it had received.
proof fn lemma_calm_frames(h: Seq<Ev>, b: Seq<Act>, a: Seq<Act>)
    requires
        b.is_prefix_of(a),
    ensures
        forall|f: SpecFrame| times_in(frames_in(h, a), f) >= #[trigger] times_in(frames_in(h, b), f),
{
    crate::paths_valid::lemma_in_prefix(h, b, a);
    assert forall|f: SpecFrame| times_in(frames_in(h, a), f) >= #[trigger] times_in(frames_in(h, b), f) by {
        lemma_times_prefix(frames_in(h, b), frames_in(h, a), f);
    }
}

/// ... and forgets nothing against what it had validated.
#[verifier::spinoff_prover]
proof fn lemma_calm_grows(h: Seq<Ev>, b: Seq<Act>, a: Seq<Act>, x: Addr)
    requires
        b.is_prefix_of(a),
        calm_from(h, x, a, b.len() as int),
    ensures
        validated(h, b, x) ==> validated(h, a, x),
        carried_full(h, b, x) ==> carried_full(h, a, x),
{
    lemma_calm_frames(h, b, a);
    lemma_since_more(b, a, x);
    let (sb, sa) = (since_drop(b, x), since_drop(a, x));
    if answered_in(h, sb, x, false) {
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
        assert(answered_in(h, sa, x, false));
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

/// The challenge of act `n` has failed (`master::path_failed`'s body).
spec fn failed_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, x: Addr) -> bool {
    &&& 0 <= n < a.len() && challenged(h, a, n, x, false)
    &&& waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x) <= time_of(h, a)
    &&& unanswered(h, a, n, x, waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x))
    &&& !validated(h, a, x) || !carried_full(h, a, x) && ev_data(h[a[n]->Sent_at]).len() >= MIN_INITIAL_DATAGRAM
}

spec fn unanswered(h: Seq<Ev>, a: Seq<Act>, n: int, x: Addr, t: int) -> bool {
    forall|i: int| n < i < a.len() ==> !#[trigger] challenged(h, a, i, x, true) && !came_from(h, a, i, x, t)
}

proof fn lemma_unanswered_less(h: Seq<Ev>, b: Seq<Act>, a: Seq<Act>, n: int, x: Addr, t: int)
    requires
        0 <= n,
        b.is_prefix_of(a),
        unanswered(h, a, n, x, t),
        forall|f: SpecFrame| times_in(frames_in(h, a), f) >= #[trigger] times_in(frames_in(h, b), f),
    ensures
        unanswered(h, b, n, x, t),
{
    hide(challenged);
    hide(came_from);
    hide(times_in);
    hide(frames_in);
    assert forall|i: int| n < i < b.len() implies !#[trigger] challenged(h, b, i, x, true) && !came_from(h, b, i, x, t) by {
        assert(a[i] == b[i]);
        lemma_challenged_more(h, b, a, i, x);
        lemma_came_same(h, b, a, i, x, t);
        assert(!challenged(h, a, i, x, true) && !came_from(h, a, i, x, t));
    }
}

proof fn lemma_failed_at_less(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, a: Seq<Act>, n: int, x: Addr)
    requires
        0 < b.len(),
        b.is_prefix_of(a),
        calm_from(h, x, a, b.len() as int),
        failed_at(h, cfg, l, a, n, x),
    ensures
        failed_at(h, cfg, l, b, n, x),
{
    hide(waits_until);
    hide(challenged);
    hide(validated);
    hide(carried_full);
    hide(unanswered);
    hide(times_in);
    hide(frames_in);
    hide(time_of);
    lemma_challenged_sent(h, a, n, x, false);
    if n >= b.len() {
        assert(calm_act(h, x, a[n]));
    }
    assert(a[n] == b[n] && a.take(n) =~= b.take(n));
    lemma_calm_time(h, b, a, x);
    lemma_calm_frames(h, b, a);
    lemma_calm_grows(h, b, a, x);
    lemma_challenged_more(h, b, a, n, x);
    lemma_unanswered_less(h, b, a, n, x, waits_until(h, cfg, l, b.take(n), ev_now(h[b[n]->Sent_at]), x));
}

/// A challenge is in a datagram sent.
proof fn lemma_challenged_sent(h: Seq<Ev>, a: Seq<Act>, n: int, x: Addr, answered: bool)
    requires
        challenged(h, a, n, x, answered),
    ensures
        a[n] is Sent,
{
}

proof fn lemma_came_same(h: Seq<Ev>, b: Seq<Act>, a: Seq<Act>, i: int, x: Addr, t: int)
    requires
        0 <= i < b.len(),
        b.is_prefix_of(a),
    ensures
        came_from(h, b, i, x, t) == came_from(h, a, i, x, t),
{
    assert(a[i] == b[i] && a.take(i + 1) =~= b.take(i + 1));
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
    hide(failed_at);
    let n = lemma_failed_which(h, cfg, l, a, x);
    lemma_failed_at_less(h, cfg, l, b, a, n, x);
    lemma_failed_so(h, cfg, l, b, n, x);
}

/// `path_failed` is `failed_at` of one of the acts.
#[verifier::spinoff_prover]
proof fn lemma_failed_which(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr) -> (n: int)
    requires
        path_failed(h, cfg, l, a, x),
    ensures
        failed_at(h, cfg, l, a, n, x),
{
    let n = choose|n: int| 0 <= n < a.len() && #[trigger] challenged(h, a, n, x, false) && waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x) <= time_of(h, a)
        && unanswered(h, a, n, x, waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x))
        && (!validated(h, a, x) || !carried_full(h, a, x) && ev_data(h[a[n]->Sent_at]).len() >= MIN_INITIAL_DATAGRAM);
    n
}

#[verifier::spinoff_prover]
proof fn lemma_failed_so(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, x: Addr)
    requires
        failed_at(h, cfg, l, a, n, x),
    ensures
        path_failed(h, cfg, l, a, x),
{
    assert(challenged(h, a, n, x, false));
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
        forall|i: int| g.n0 <= i < k && (#[trigger] g.log[i]) is Got ==> !(g.log[i]->Got_p.kind is OneRtt),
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
                assert(g.log[k - 1] is Got ==> !(g.log[k - 1]->Got_p.kind is OneRtt));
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
        calm_before(g),
        g.n0 <= k <= g.log.len(),
        forall|i: int| g.n0 <= i < k && (#[trigger] g.log[i]) is Got ==> !(g.log[i]->Got_p.kind is OneRtt),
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

} // verus!
