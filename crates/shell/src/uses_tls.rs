//! `Duty::Close` of a Closed connection that TLS ended, with no CONNECTION_CLOSE sent (the amplification limit held it back): a later
//! act of a unit than the packets shows the handshake failed. The unit that failed it left a period of three PTOs
//! (`gone_tls::lemma_ended_server`, over the run cut at the view, so also of a connection that the failing datagram created), and it has
//! passed, so `master::close_wanted` asks nothing (RFC 9000 §10.2). Part of what `uses_rest::lives_asleep_rest` asked (rows owes-lift,
//! moves-lift).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind_rest::{alike, lemma_discarded, lemma_folds};
use crate::blind_timely::{lemma_must_shut, lemma_strip_shut, lemma_them_same};
use crate::cut_run::{cut, lemma_cut_lives};
use crate::exact::*;
use crate::gone::*;
use crate::gone_closed::{lemma_upto_low};
use crate::gone_kept::*;
use crate::gone_lift::{lemma_why_state, lemma_why_told, why_state};
use crate::gone_told::*;
use crate::gone_tls::*;
use crate::home::*;
use crate::home_rtt::*;
use crate::lives::*;
use crate::master::*;
use crate::moves::*;
use crate::outs::lives_told;
use crate::resting::{lemma_cut_home, lemma_run_len};
use crate::strip::*;
use crate::still::{all_within, lemma_folds_then, within};
use crate::theorem::*;
use crate::took_run::lemma_told;
use crate::turn_lives::leads;
use crate::uses_ended::*;
use crate::wake::timer_of;
use crate::woven::*;
use crate::wrote::lemma_led_heard;
use quic::api_spec::numbered::spent_count;
use quic::payload::PacketKind;
use quic::api::recovery::rtt_base;
use quic::route::ConnId;

verus! {

/// By the acts until the clock read `h[n]` the client stayed at one address, was not reset, we sent no CONNECTION_CLOSE, and TLS failed
/// before anything else had ended the connection, with packets that leave the round trip readable.
pub open spec fn tls_shut(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int) -> bool {
    until_tick(l, n) matches Some(a) && closed_by_us(h.take(n), a) is None && !was_reset(a) && (exists|x: Addr| #[trigger] stayed_till(h, l, a, n, x))
        && exists|e: int| #[trigger] tls_failed_at(h.take(n), cfg, l, a, e) && quiet_end(h.take(n), a, e)
}

/// What is left of the life `l` with the acts `b` alone ends nothing that `l` does not end by them.
#[verifier::spinoff_prover]
proof fn lemma_ending_alike(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, b: Seq<Act>)
    requires
        m == (Life { acts: m.acts, ..l }),
        starts(b),
        ending(h, cfg, m, b),
    ensures
        ending(h, cfg, l, b),
{
    hide(must_close);
    assert(alike(m, l, b, b));
    if closed_by_them(h, b) {
    } else if must_close(h, cfg, m, b) {
        lemma_must_shut(h, cfg, m, l, b, b);
    } else if spent(h, cfg, m, b) {
        assert(alike(l, m, b, b));
        lemma_folds(h, cfg, l, m, b, b);
        assert forall|k: PacketKind| #[trigger] space_done(h, cfg, l, b, k) implies space_done(h, cfg, m, b, k) by {
            if discarded(h, cfg, l, b, k) {
                lemma_discarded(h, cfg, l, m, b, b, k);
            }
        }
        if exists|k: PacketKind| !#[trigger] space_done(h, cfg, m, b, k) && untold(h, b, k) {
            let k = choose|k: PacketKind| !#[trigger] space_done(h, cfg, m, b, k) && untold(h, b, k);
            assert(!space_done(h, cfg, l, b, k));
        }
        assert(spent(h, cfg, l, b));
    }
    assert(ending(h, cfg, l, b));
}

/// The run cut at view `i` says of the units before it what the run says.
proof fn lemma_since_cut(run: Seq<SpecServer>, units: Seq<Unit>, i: int, k: int, c: ConnId)
    requires
        run.len() == units.len() + 1,
        0 <= k <= i <= units.len(),
    ensures
        since(cut(run, units, i).0, cut(run, units, i).1, k, c) == since(run, units, k, c),
{
    let (r2, u2) = cut(run, units, i);
    assert forall|v: int| 0 <= v < k implies #[trigger] stays(r2, c, v, k) == stays(run, c, v, k) && r2[v] == run[v] && r2[v + 1] == run[v + 1] && u2[v]
        == units[v] by {
        assert forall|w: int| v <= w <= k implies #[trigger] r2[w] == run[w] by {}
        if stays(run, c, v, k) {
            assert forall|w: int| v <= w <= k implies (#[trigger] r2[w]).slots.contains_key(c) by {
                assert(run[w].slots.contains_key(c));
            }
        }
        if stays(r2, c, v, k) {
            assert forall|w: int| v <= w <= k implies (#[trigger] run[w]).slots.contains_key(c) by {
                assert(r2[w].slots.contains_key(c));
            }
        }
    }
    let (h1, h2) = (held_since(run, units, k, c), held_since(r2, u2, k, c));
    if h1 {
        let v = choose|v: int| 0 <= v < k && stays(run, c, v, k) && #[trigger] holds_back(run[v], units[v], c);
        assert(stays(r2, c, v, k) && holds_back(r2[v], u2[v], c));
    }
    if h2 {
        let v = choose|v: int| 0 <= v < k && stays(r2, c, v, k) && #[trigger] holds_back(r2[v], u2[v], c);
        assert(stays(run, c, v, k) && holds_back(run[v], units[v], c));
    }
    let (t1, t2) = (timed_since(run, units, k, c), timed_since(r2, u2, k, c));
    if t1 {
        let v = choose|v: int| 0 <= v < k && stays(run, c, v, k) && #[trigger] times_out(run[v], units[v], run[v + 1], c);
        assert(stays(r2, c, v, k) && times_out(r2[v], u2[v], r2[v + 1], c));
    }
    if t2 {
        let v = choose|v: int| 0 <= v < k && stays(r2, c, v, k) && #[trigger] times_out(r2[v], u2[v], r2[v + 1], c);
        assert(stays(run, c, v, k) && times_out(run[v], units[v], run[v + 1], c));
    }
}

/// The same of what the state tells.
proof fn lemma_told_cut(run: Seq<SpecServer>, units: Seq<Unit>, i: int, k: int, c: ConnId, t: Option<int>, h: Seq<Ev>, now: u64, q: quic::api_spec::conn_view::SpecConn)
    requires
        run.len() == units.len() + 1,
        0 <= k <= i <= units.len(),
        state_told(h, now, since_to(cut(run, units, i).0, cut(run, units, i).1, k, c, t, None), q),
    ensures
        state_told(h, now, since_to(run, units, k, c, t, None), q),
{
    lemma_since_cut(run, units, i, k, c);
}

/// The run cut at view `i`, for a connection that unit `m` ended.
#[verifier::opaque]
pub(crate) open spec fn shut_cut(g: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, r2: Seq<SpecServer>, u2: Seq<Unit>, ms: Seq<Life>, i: int,
    m: int, c: ConnId, j: int, x: Addr) -> bool {
    &&& server_ok_run(g, cfg, r2, u2) && run_ok(g, cfg, r2, u2) && i == u2.len() && ends_unit(r2, m, i, c)
    &&& r2[m] == run[m] && r2[m + 1] == run[m + 1] && r2[i] == run[i] && u2[m] == units[m]
    &&& led_of(r2, u2, i) == led_of(run, units, i) && led_of(r2, u2, m + 1) == led_of(run, units, m + 1)
    &&& whole_of(r2, u2, i) == whole_of(run, units, i) && whole_of(r2, u2, m + 1) == whole_of(run, units, m + 1)
    &&& tps_as(led_of(r2, u2, i).0, ms)
    &&& stayed(g, led_of(r2, u2, i).0, j, x)
}

#[verifier::spinoff_prover]
proof fn lemma_shut_cut(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ms: Seq<Life>, i: int, m: int, c: ConnId, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        run[i].slots.contains_key(c),
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
    ensures
        shut_cut(run[i].hist, cfg, run, units, cut(run, units, i).0, cut(run, units, i).1, ms, i, m, c, j, x),
{
    hide(server_ok_run);
    let g = run[i].hist;
    lemma_cut_home(h, cfg, run, units, i, c, x);
    let (r2, u2) = cut(run, units, i);
    lemma_run_len(h, cfg, run, units);
    lemma_cut_lives(run, units, i, m + 1);
    lemma_cut_lives(run, units, i, i);
    assert(r2[m] == run[m] && r2[m + 1] == run[m + 1] && r2[i] == run[i] && u2[m] == units[m]);
    assert(run_ok(g, cfg, r2, u2)) by {
        reveal(server_ok_run);
    }
    assert(ends_unit(r2, m, i, c)) by {
        assert forall|k: int| m + 1 <= k <= i implies #[trigger] r2[k] == run[k] by {}
        assert(stays(run, c, m + 1, i));
        assert(stays(r2, c, m + 1, i));
    }
    reveal(shut_cut);
}

/// The lives of the run cut at view `i`, each the final one with the acts it had by then.
pub(crate) open spec fn cut_lives(run: Seq<SpecServer>, units: Seq<Unit>, ms: Seq<Life>, i: int) -> Seq<Life> {
    Seq::new(ms.len(), |k: int| Life { acts: whole_of(run, units, i)[k], ..ms[k] })
}

/// What is said of the failure by the life `z` is so of the life `y` that has its acts until a view.
#[verifier::spinoff_prover]
proof fn lemma_cut_failed(g: Seq<Ev>, cfg: SpecConfig, z: Life, y: Life, a: Seq<Act>, e: int, x: Addr)
    requires
        y == (Life { acts: a, ..z }),
        starts(a) && a.len() > 0,
        homebody(g, a, x),
        tls_failed_at(g, cfg, z, a, e),
    ensures
        acts_home(g, y, x),
        tls_failed_at(g, cfg, y, a, e),
{
    hide(must_close);
    hide(spent);
    assert(acts_home(g, y, x)) by {
        reveal(homebody);
        assert forall|k: int| 0 <= k < y.acts.len() implies home_act(g, #[trigger] y.acts[k], x) by {
            assert(y.acts[k] == a[k]);
        }
    }
    lemma_blind_tls(g, cfg, z, y, a.take(e));
    lemma_blind_tls(g, cfg, y, y, a.take(e));
    assert forall|v: int| 0 <= v < e implies !ending(g, cfg, y, #[trigger] a.take(v)) by {
        if ending(g, cfg, y, a.take(v)) {
            assert(starts(a.take(v))) by {
                if a.take(v).len() > 0 {
                    assert(a.take(v)[0] == a[0]);
                }
            }
            lemma_ending_alike(g, cfg, z, y, a.take(v));
        }
    }
}

/// What `lemma_back` takes of the acts `a` of a view, the failing unit's `f` among them.
#[verifier::opaque]
spec fn back_pre(g: Seq<Ev>, cfg: SpecConfig, y: Life, a: Seq<Act>, f: Seq<Act>, e: int, x: Addr) -> bool {
    &&& starts(a) && a.len() > 0 && (a[0] is Opened || a[0] is Refused)
    &&& homebody(g, a, x)
    &&& all_within(a, g.len() as int)
    &&& 0 < e <= a.len()
    &&& e <= f.len()
    &&& f.is_prefix_of(a)
    &&& tls(g, cfg, y, a.take(e)) == tls(g, cfg, y, f)
}

/// The round trip and the failure by the cut life are those by the life.
#[verifier::spinoff_prover]
proof fn lemma_back(g: Seq<Ev>, cfg: SpecConfig, z: Life, y: Life, a: Seq<Act>, f: Seq<Act>, e: int, x: Addr)
    requires
        y == (Life { acts: a, ..z }),
        back_pre(g, cfg, y, a, f, e, x),
    ensures
        0 < e <= f.len(),
        tls(g, cfg, z, a.take(e)) == tls(g, cfg, z, f),
        rtt(g, cfg, z, a.take(e), x) == rtt(g, cfg, y, a.take(e), x),
        tls(g, cfg, z, a.take(e)) == tls(g, cfg, y, a.take(e)),
        tls(g, cfg, z, f) == tls(g, cfg, y, f),
{
    reveal(back_pre);
    assert(a.take(e).is_prefix_of(a)) by {
        assert(a.take(a.take(e).len() as int) =~= a.take(e));
    }
    assert(homebody(g, a.take(e), x)) by {
        lemma_home_take(g, a.take(e), a, x);
    }
    assert(g =~= g.take(g.len() as int));
    assert(all_within(a.take(e), g.len() as int)) by {
        assert forall|v: int| 0 <= v < a.take(e).len() implies within(#[trigger] a.take(e)[v], g.len() as int) by {
            assert(a.take(e)[v] == a[v]);
        }
    }
    assert(crate::then_rtt::begins(a.take(e))) by {
        assert(a.take(e)[0] == a[0]);
    }
    crate::then_rtt::lemma_rtt_then(g, g, cfg, z, y, a.take(e), x, x);
    lemma_blind_tls(g, cfg, z, y, a.take(e));
    lemma_blind_tls(g, cfg, y, y, a.take(e));
    lemma_blind_tls(g, cfg, z, y, f);
    lemma_blind_tls(g, cfg, y, y, f);
    assert(tls(g, cfg, z, a.take(e)) == tls(g, cfg, z, f));
}

/// TLS had failed by the view after the unit that ended the connection, at the place where it did by the view after it.
#[verifier::spinoff_prover]
proof fn lemma_cut_tls(g: Seq<Ev>, cfg: SpecConfig, r2: Seq<SpecServer>, u2: Seq<Unit>, ls2: Seq<Life>, m: int, i: int, c: ConnId, j: int, x: Addr, e: int)
    requires
        server_ok_run(g, cfg, r2, u2),
        run_ok(g, cfg, r2, u2),
        i == u2.len() && ends_unit(r2, m, i, c),
        r2[i].slots.contains_key(c),
        led_of(r2, u2, i).0.who.contains_key(c) && led_of(r2, u2, i).0.who[c] == j,
        led_of(r2, u2, m + 1).0.who.contains_key(c) && led_of(r2, u2, m + 1).0.who[c] == j,
        0 <= j < led_of(r2, u2, i).0.ls.len() && j < ls2.len(),
        0 <= j < led_of(r2, u2, m + 1).0.ls.len() && j < whole_of(r2, u2, m + 1).len(),
        tps_as(led_of(r2, u2, i).0, ls2),
        stayed(g, led_of(r2, u2, i).0, j, x),
        ({
            let (y, a) = (ls2[j], ls2[j].acts);
            &&& a == whole_of(r2, u2, i)[j]
            &&& starts(a) && a.len() > 0
            &&& acts_home(g, y, x)
            &&& whole_of(r2, u2, m + 1)[j].is_prefix_of(a)
            &&& tls_failed_at(g, cfg, y, a, e)
        }),
    ensures
        ({
            let (y, a, f) = (ls2[j], ls2[j].acts, whole_of(r2, u2, m + 1)[j]);
            &&& 0 < e <= f.len()
            &&& viewed_tls(g, cfg, r2, u2, ls2, m + 1, c, j)
            &&& tls(g, cfg, y, f).2 is Some
            &&& f.take(e) == a.take(e)
            &&& tls(g, cfg, y, f) == tls(g, cfg, y, a)
            &&& tls(g, cfg, y, a.take(e)) == tls(g, cfg, y, f)
            &&& time_of(g, f) == r2[m + 1].last_now
        }),
{
    hide(server_ok_run);
    let (y, a, f) = (ls2[j], ls2[j].acts, whole_of(r2, u2, m + 1)[j]);
    // TLS had failed by the view after unit `m`
    lemma_viewed(g, cfg, r2, u2, ls2, i, c, j, x);
    assert(r2[m + 1].slots.contains_key(c)) by {
        assert(stays(r2, c, m + 1, i));
    }
    crate::gone_told::lemma_who_back(g, cfg, r2, u2, m + 1, i, c);
    lemma_viewed(g, cfg, r2, u2, ls2, m + 1, c, j, x);
    lemma_shut_log(g, cfg, r2, u2, m + 1, i, c);
    assert(tls(g, cfg, y, f) == tls(g, cfg, y, a) && time_of(g, f) == r2[m + 1].last_now) by {
        reveal(viewed_tls);
    }
    lemma_stopped(g, cfg, y, a, e);
    assert(tls(g, cfg, y, f).2 is Some);
    assert(e <= f.len()) by {
        if f.len() < e {
            assert(f =~= a.take(f.len() as int));
            lemma_failed_ends(g, cfg, y, f);
        }
    }
    assert(f.take(e) =~= a.take(e));
}

/// Unit `m` ended the connection `c` of life `j`, which stayed at `x` by view `i`.
#[verifier::opaque]
pub(crate) open spec fn ended_pre(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ms: Seq<Life>, i: int, m: int, c: ConnId, j: int, x: Addr) -> bool {
    &&& server_ok_run(h, cfg, run, units)
    &&& 0 <= i < units.len()
    &&& ends_unit(run, m, i, c)
    &&& run[i].slots.contains_key(c)
    &&& led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j
    &&& led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j
    &&& 0 <= j < led_of(run, units, i).0.ls.len() && j < ms.len()
    &&& 0 <= j < led_of(run, units, m + 1).0.ls.len() && j < whole_of(run, units, i).len() && j < whole_of(run, units, m + 1).len()
    &&& tps_as(led_of(run, units, i).0, ms)
    &&& stayed(h, led_of(run, units, i).0, j, x)
}

/// By the history of view `i` its life shows the handshake failed, at the act `e`.
#[verifier::opaque]
pub(crate) open spec fn fail_pre(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ms: Seq<Life>, i: int, m: int, j: int, x: Addr, e: int) -> bool {
    let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
    &&& g == h.take(g.len() as int) && g.len() <= h.len()
    &&& starts(a) && a.len() > 0 && (a[0] is Opened || a[0] is Refused)
    &&& all_within(a, g.len() as int)
    &&& homebody(g, a, x)
    &&& whole_of(run, units, m + 1)[j].is_prefix_of(a)
    &&& tls_failed_at(g, cfg, ms[j], a, e) && quiet_end(g, a, e)
}

/// What `lemma_left` takes.
pub(crate) open spec fn left_pre(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ms: Seq<Life>, i: int, m: int, c: ConnId, j: int, x: Addr,
    e: int) -> bool {
    ended_pre(h, cfg, run, units, ms, i, m, c, j, x) && fail_pre(h, cfg, run, units, ms, i, m, j, x, e)
}

/// What the run cut at view `i` and its lives have, of what `lemma_left_view` says.
#[verifier::spinoff_prover]
proof fn lemma_cut_base(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ms: Seq<Life>, i: int, m: int, c: ConnId, j: int, x: Addr)
    requires
        ended_pre(h, cfg, run, units, ms, i, m, c, j, x),
    ensures
        ({
            let g = run[i].hist;
            let (r2, u2) = cut(run, units, i);
            let ls2 = cut_lives(run, units, ms, i);
            &&& ls2[j] == (Life { acts: whole_of(run, units, i)[j], ..ms[j] })
            &&& server_ok_run(g, cfg, r2, u2) && run_ok(g, cfg, r2, u2)
            &&& i == u2.len()
            &&& ends_unit(r2, m, i, c)
            &&& r2[i].slots.contains_key(c)
            &&& led_of(r2, u2, i).0.who.contains_key(c) && led_of(r2, u2, i).0.who[c] == j
            &&& led_of(r2, u2, m + 1).0.who.contains_key(c) && led_of(r2, u2, m + 1).0.who[c] == j
            &&& 0 <= j < led_of(r2, u2, i).0.ls.len() && j < led_of(r2, u2, m + 1).0.ls.len()
            &&& j < ls2.len()
            &&& ls2[j].acts == whole_of(r2, u2, u2.len() as int)[j]
            &&& ls2[j].acts == whole_of(r2, u2, i)[j]
            &&& j < whole_of(r2, u2, m + 1).len()
            &&& tps_as(led_of(r2, u2, u2.len() as int).0, ls2)
            &&& tps_as(led_of(r2, u2, i).0, ls2)
            &&& stayed(g, led_of(r2, u2, u2.len() as int).0, j, x)
            &&& stayed(g, led_of(r2, u2, i).0, j, x)
            &&& r2[m] == run[m] && r2[m + 1] == run[m + 1]
            &&& whole_of(r2, u2, m + 1) == whole_of(run, units, m + 1)
            &&& run.len() == units.len() + 1 && 0 <= i < units.len() && 0 <= m < i
        }),
{
    hide(server_ok_run);
    hide(run_ok);
    reveal(ended_pre);
    lemma_run_len(h, cfg, run, units);
    lemma_shut_cut(h, cfg, run, units, ms, i, m, c, j, x);
    let (r2, u2) = cut(run, units, i);
    reveal(shut_cut);
    let ls2 = cut_lives(run, units, ms, i);
    assert(tps_as(led_of(r2, u2, i).0, ls2)) by {
        reveal(tps_as);
        assert forall|k: int| 0 <= k < led_of(r2, u2, i).0.ls.len() implies (#[trigger] led_of(r2, u2, i).0.ls[k]).tp == ls2[k].tp by {
            assert(led_of(r2, u2, i).0.ls[k].tp == ms[k].tp);
        }
    }
}

/// What `gone_tls::lemma_ended_server` takes of the run cut at view `i`.
#[verifier::spinoff_prover]
proof fn lemma_left_view(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ms: Seq<Life>, i: int, m: int, c: ConnId, j: int, x: Addr, e: int)
    requires
        left_pre(h, cfg, run, units, ms, i, m, c, j, x, e),
    ensures
        ({
            let (g, a, f) = (run[i].hist, whole_of(run, units, i)[j], whole_of(run, units, m + 1)[j]);
            let (r2, u2) = cut(run, units, i);
            let ls2 = cut_lives(run, units, ms, i);
            &&& a.is_prefix_of(ls2[j].acts) && opened_within(whole_of(r2, u2, m + 1)[j], a)
            &&& tls_failed_at(g, cfg, ls2[j], a, e) && quiet_end(g, a, e) && acts_home(g, ls2[j], x)
            &&& viewed_tls(g, cfg, r2, u2, ls2, m + 1, c, j)
            &&& tls(g, cfg, ls2[j], whole_of(r2, u2, m + 1)[j]).2 is Some
            &&& tls(g, cfg, ls2[j], a.take(e)) == tls(g, cfg, ls2[j], whole_of(r2, u2, m + 1)[j])
            &&& back_pre(g, cfg, ls2[j], a, f, e, x)
            &&& time_of(g, f) == r2[m + 1].last_now
        }),
{
    hide(server_ok_run);
    lemma_cut_base(h, cfg, run, units, ms, i, m, c, j, x);
    reveal(fail_pre);
    let (g, a, f) = (run[i].hist, whole_of(run, units, i)[j], whole_of(run, units, m + 1)[j]);
    let (r2, u2) = cut(run, units, i);
    let ls2 = cut_lives(run, units, ms, i);
    let (z, y) = (ms[j], ls2[j]);
    lemma_cut_failed(g, cfg, z, y, a, e, x);
    lemma_cut_tls(g, cfg, r2, u2, ls2, m, i, c, j, x, e);
    reveal(opened_within);
    assert(a.is_prefix_of(y.acts));
    reveal(back_pre);
}

/// The same said of the life that has the acts until the view.
#[verifier::spinoff_prover]
proof fn lemma_left_cut(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ms: Seq<Life>, i: int, m: int, c: ConnId, j: int, x: Addr, e: int)
    requires
        left_pre(h, cfg, run, units, ms, i, m, c, j, x, e),
    ensures
        ({
            let (g, a, f) = (run[i].hist, whole_of(run, units, i)[j], whole_of(run, units, m + 1)[j]);
            let y = Life { acts: a, ..ms[j] };
            let q = run[m + 1].slots[c].q.h3s.conn;
            &&& back_pre(g, cfg, y, a, f, e, x)
            &&& run.len() == units.len() + 1 && 0 <= i < units.len() && 0 <= m < i
            &&& q.v_pto_spec() >= rtt_base(rtt(g, cfg, y, a.take(e), x), their_mad(tls(g, cfg, y, a.take(e)).1), PacketKind::OneRtt)
            &&& time_of(g, f) == run[m].last_now
            &&& state_told(run[m + 1].hist, run[m + 1].last_now, since_to(cut(run, units, i).0, cut(run, units, i).1, m + 1, c, Some(end_of(run, m, c)), None), q)
        }),
{
    hide(server_ok_run);
    lemma_cut_base(h, cfg, run, units, ms, i, m, c, j, x);
    lemma_left_view(h, cfg, run, units, ms, i, m, c, j, x, e);
    let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
    let (r2, u2) = cut(run, units, i);
    let ls2 = cut_lives(run, units, ms, i);
    lemma_ended_server(g, cfg, r2, u2, ls2, m, i, c, j, x, e, a);
}

/// The unit that failed the handshake left three PTOs that the acts until the failure give, by the history of view `i`.
#[verifier::spinoff_prover]
proof fn lemma_left(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ms: Seq<Life>, i: int, m: int, c: ConnId, j: int, x: Addr, e: int)
    requires
        left_pre(h, cfg, run, units, ms, i, m, c, j, x, e),
    ensures
        ({
            let (g, a, f) = (run[i].hist, whole_of(run, units, i)[j], whole_of(run, units, m + 1)[j]);
            let q = run[m + 1].slots[c].q.h3s.conn;
            &&& 0 < e <= f.len()
            &&& q.v_pto_spec() >= rtt_base(rtt(g, cfg, ms[j], a.take(e), x), their_mad(tls(g, cfg, ms[j], a.take(e)).1), PacketKind::OneRtt)
            &&& time_of(g, f) == run[m].last_now
            &&& state_told(run[m + 1].hist, run[m + 1].last_now, since_to(run, units, m + 1, c, Some(end_of(run, m, c)), None), q)
        }),
{
    let (g, a, f) = (run[i].hist, whole_of(run, units, i)[j], whole_of(run, units, m + 1)[j]);
    let (z, y) = (ms[j], Life { acts: whole_of(run, units, i)[j], ..ms[j] });
    lemma_left_cut(h, cfg, run, units, ms, i, m, c, j, x, e);
    lemma_back(g, cfg, z, y, a, f, e, x);
    lemma_told_cut(run, units, i, m + 1, c, Some(end_of(run, m, c)), run[m + 1].hist, run[m + 1].last_now, run[m + 1].slots[c].q.h3s.conn);
}

} // verus!
