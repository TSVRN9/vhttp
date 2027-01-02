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
use crate::gone_idle::clocked;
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
        && exists|e: int| #[trigger] tls_failed_at(h.take(n), cfg, l, a, e) && quiet_end(h.take(n), cfg, l, a, e)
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

/// A slot stays over the same views of the run cut at view `i`, and those views and their units are the run's.
proof fn lemma_stays_cut(run: Seq<SpecServer>, units: Seq<Unit>, i: int, k: int, c: ConnId)
    requires
        run.len() == units.len() + 1,
        0 <= k <= i <= units.len(),
    ensures
        forall|v: int| 0 <= v < k ==> #[trigger] stays(cut(run, units, i).0, c, v, k) == stays(run, c, v, k),
        forall|v: int| 0 <= v < k ==> #[trigger] cut(run, units, i).0[v] == run[v] && cut(run, units, i).0[v + 1] == run[v + 1] && cut(run, units,
            i).1[v] == units[v],
{
    let (r2, u2) = cut(run, units, i);
    assert forall|v: int| 0 <= v < k implies #[trigger] stays(r2, c, v, k) == stays(run, c, v, k) by {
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
}

proof fn lemma_held_cut(run: Seq<SpecServer>, units: Seq<Unit>, i: int, k: int, c: ConnId)
    requires
        run.len() == units.len() + 1,
        0 <= k <= i <= units.len(),
    ensures
        held_since(cut(run, units, i).0, cut(run, units, i).1, k, c) == held_since(run, units, k, c),
{
    let r2 = cut(run, units, i).0;
    let u2 = cut(run, units, i).1;
    lemma_stays_cut(run, units, i, k, c);
    if held_since(run, units, k, c) {
        let v = choose|v: int| 0 <= v < k && stays(run, c, v, k) && #[trigger] holds_back(run[v], units[v], c);
        assert(stays(r2, c, v, k) && holds_back(r2[v], u2[v], c));
    }
    if held_since(r2, u2, k, c) {
        let v = choose|v: int| 0 <= v < k && stays(r2, c, v, k) && #[trigger] holds_back(r2[v], u2[v], c);
        assert(stays(run, c, v, k) && holds_back(run[v], units[v], c));
    }
}

proof fn lemma_timed_cut(run: Seq<SpecServer>, units: Seq<Unit>, i: int, k: int, c: ConnId)
    requires
        run.len() == units.len() + 1,
        0 <= k <= i <= units.len(),
    ensures
        timed_since(cut(run, units, i).0, cut(run, units, i).1, k, c) == timed_since(run, units, k, c),
{
    let r2 = cut(run, units, i).0;
    let u2 = cut(run, units, i).1;
    lemma_stays_cut(run, units, i, k, c);
    if timed_since(run, units, k, c) {
        let v = choose|v: int| 0 <= v < k && stays(run, c, v, k) && #[trigger] times_out(run[v], units[v], run[v + 1], c);
        assert(stays(r2, c, v, k) && times_out(r2[v], u2[v], r2[v + 1], c));
    }
    if timed_since(r2, u2, k, c) {
        let v = choose|v: int| 0 <= v < k && stays(r2, c, v, k) && #[trigger] times_out(r2[v], u2[v], r2[v + 1], c);
        assert(stays(run, c, v, k) && times_out(run[v], units[v], run[v + 1], c));
    }
}

proof fn lemma_tok_cut(run: Seq<SpecServer>, units: Seq<Unit>, i: int, k: int, c: ConnId)
    requires
        run.len() == units.len() + 1,
        0 <= k <= i <= units.len(),
    ensures
        tok_since(cut(run, units, i).0, cut(run, units, i).1, k, c) == tok_since(run, units, k, c),
{
    let r2 = cut(run, units, i).0;
    let u2 = cut(run, units, i).1;
    lemma_stays_cut(run, units, i, k, c);
    reveal(tok_since);
    if tok_since(run, units, k, c) {
        let v = choose|v: int| 0 <= v < k && stays(run, c, v, k) && #[trigger] tok_unit(run[v], units[v], run[v + 1], c);
        assert(stays(r2, c, v, k) && tok_unit(r2[v], u2[v], r2[v + 1], c));
    }
    if tok_since(r2, u2, k, c) {
        let v = choose|v: int| 0 <= v < k && stays(r2, c, v, k) && #[trigger] tok_unit(r2[v], u2[v], r2[v + 1], c);
        assert(stays(run, c, v, k) && tok_unit(run[v], units[v], run[v + 1], c));
    }
}

/// The run cut at view `i` says of the units before it what the run says.
proof fn lemma_since_cut(run: Seq<SpecServer>, units: Seq<Unit>, i: int, k: int, c: ConnId)
    requires
        run.len() == units.len() + 1,
        0 <= k <= i <= units.len(),
    ensures
        since(cut(run, units, i).0, cut(run, units, i).1, k, c) == since(run, units, k, c),
{
    lemma_held_cut(run, units, i, k, c);
    lemma_timed_cut(run, units, i, k, c);
    lemma_tok_cut(run, units, i, k, c);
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
        quiet_end(g, cfg, z, a, e),
    ensures
        acts_home(g, y, x),
        tls_failed_at(g, cfg, y, a, e),
        quiet_end(g, cfg, y, a, e),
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
    // the lone last packet asks of the life only whether the handshake was complete
    assert(quiet_end(g, cfg, y, a, e)) by {
        assert forall|j: int| 0 <= j < a.len() implies #[trigger] crate::master::handshake::hs_complete(g, cfg, z, before_tick(a.take(j)))
            == crate::master::handshake::hs_complete(g, cfg, y, before_tick(a.take(j))) by {
            lemma_blind_tls(g, cfg, z, y, before_tick(a.take(j)));
            lemma_blind_tls(g, cfg, y, y, before_tick(a.take(j)));
        }
        reveal(crate::gone_lone::lone_last);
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
    &&& tls_failed_at(g, cfg, ms[j], a, e) && quiet_end(g, cfg, ms[j], a, e)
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
            &&& tls_failed_at(g, cfg, ls2[j], a, e) && quiet_end(g, cfg, ls2[j], a, e) && acts_home(g, ls2[j], x)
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
    assert(opened_within(whole_of(r2, u2, m + 1)[j], a)) by {
        reveal(opened_within);
    }
    assert(a.is_prefix_of(y.acts));
    assert(back_pre(g, cfg, y, a, f, e, x)) by {
        reveal(back_pre);
    }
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

/// A reset of the client that the acts `b` have is one that acts with the same rest have.
proof fn lemma_unreset(a: Seq<Act>, b: Seq<Act>)
    requires
        strip(a) == strip(b),
        !was_reset(a),
    ensures
        !was_reset(b),
{
    if was_reset(b) {
        let v = choose|v: int| 0 <= v < b.len() && (#[trigger] b[v]) is Reset;
        let n = crate::blind_rest::lemma_act_in(b, a, v);
        assert(a[n] is Reset);
    }
}

/// The two predicates of `left_pre`, from what they say.
proof fn lemma_mk_pre(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ms: Seq<Life>, i: int, m: int, c: ConnId, j: int, x: Addr, e: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[i].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len() && j < ms.len(),
        0 <= j < led_of(run, units, m + 1).0.ls.len() && j < whole_of(run, units, i).len() && j < whole_of(run, units, m + 1).len(),
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            &&& g == h.take(g.len() as int) && g.len() <= h.len()
            &&& starts(a) && a.len() > 0 && (a[0] is Opened || a[0] is Refused)
            &&& all_within(a, g.len() as int)
            &&& homebody(g, a, x)
            &&& whole_of(run, units, m + 1)[j].is_prefix_of(a)
            &&& tls_failed_at(g, cfg, ms[j], a, e) && quiet_end(g, cfg, ms[j], a, e)
        }),
    ensures
        left_pre(h, cfg, run, units, ms, i, m, c, j, x, e),
{
    reveal(ended_pre);
    reveal(fail_pre);
}

/// The lives have an entry for life `j` at view `k`.
proof fn lemma_has_life(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        j < whole_of(run, units, k).len(),
{
    hide(server_ok_run);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    reveal(wholes);
}

/// The acts of a view start as the life's do: with its first packet (split from `lemma_tls_acts` for the rlimit).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_head_of(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, a: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i).0.ls.len(),
        a.len() > 0,
        led_of(run, units, i).0.ls[j].acts.len() > 0,
        strip(a) == strip(led_of(run, units, i).0.ls[j].acts),
        starts(a),
        starts(led_of(run, units, i).0.ls[j].acts),
    ensures
        a[0] is Opened || a[0] is Refused,
{
    hide(server_ok_run);
    let b = led_of(run, units, i).0.ls[j].acts;
    assert(b[0] is Opened || b[0] is Refused) by {
        lemma_led_heard(h, cfg, run, units, i);
        assert(ticks_ok(run[i].hist, led_of(run, units, i).0.ls[j]));
    }
    let n = crate::strip::lemma_place(a, b, 0);
    crate::strip::lemma_strip_len(a.take(n));
    assert(b.take(0) =~= Seq::<Act>::empty());
    if n > 0 {
        assert(a.take(n)[0] == a[0]);
    }
}

/// The unit that ended the connection Closed at view `i`, and what the views around it say of slot `c`'s acts.
#[verifier::spinoff_prover]
proof fn lemma_tls_start(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, c: ConnId, j: int) -> (m: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= i < units.len(),
        run[i].slots.contains_key(c) && run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len() && j < ls.len(),
    ensures
        ({
            let (a, f) = (whole_of(run, units, i)[j], whole_of(run, units, m + 1)[j]);
            &&& ends_unit(run, m, i, c)
            &&& run_ok(h, cfg, run, units) && run_told(h, cfg, run, units, ls)
            &&& f.len() <= a.len() && a.take(f.len() as int) == f && f.is_prefix_of(a)
            &&& a.len() > 0 && led_of(run, units, i).0.ls[j].acts.len() > 0
            &&& led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j
            &&& j < led_of(run, units, m + 1).0.ls.len() && j < whole_of(run, units, i).len() && j < whole_of(run, units, m + 1).len()
        }),
{
    hide(server_ok_run);
    let a = whole_of(run, units, i)[j];
    let b = led_of(run, units, i).0.ls[j].acts;
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    assert(run_told(h, cfg, run, units, ls)) by {
        reveal(run_told);
    }
    lemma_run_len(h, cfg, run, units);
    let m = lemma_ends_unit(h, cfg, run, units, i, c);
    assert(run[m + 1].slots.contains_key(c)) by {
        assert(stays(run, c, m + 1, i));
    }
    crate::gone_told::lemma_who_back(h, cfg, run, units, m + 1, i, c);
    lemma_has_life(h, cfg, run, units, m + 1, j);
    lemma_has_life(h, cfg, run, units, i, j);
    lemma_ender_acts(h, cfg, run, units, ls, i, m, c, j);
    let f = whole_of(run, units, m + 1)[j];
    assert(b.len() > 0 && a.len() > 0) by {
        let b1 = led_of(run, units, m + 1).0.ls[j].acts;
        assert(b.take(b1.len() as int).len() == b1.len());
        assert(a.take(f.len() as int).len() == f.len());
    }
    m
}

/// The unit that ended it, and what the acts until then and until view `i` are.
#[verifier::spinoff_prover]
proof fn lemma_tls_acts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, c: ConnId, j: int, x: Addr,
    e: int) -> (m: int)
    requires
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        ms == whole(run, units, ls),
        0 <= i < units.len(),
        run[i].slots.contains_key(c) && run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len() && j < ls.len() && j < ms.len(),
        same_life(ls[j], ms[j]) && ticks_ok(h, ls[j]) && life_timed(h, ms[j]),
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            let b = led_of(run, units, i).0.ls[j].acts;
            &&& g.is_prefix_of(h)
            &&& g == h.take(g.len() as int) && g.len() <= h.len()
            &&& strip(a) == strip(b) && starts(a) && starts(b)
            &&& all_within(a, g.len() as int) && all_within(b, g.len() as int)
            &&& a.is_prefix_of(ms[j].acts)
            &&& closed_by_us(g, a) is None
            &&& !was_reset(a)
            &&& stayed_till(h, ms[j], a, g.len() as int, x)
            &&& tls_failed_at(g, cfg, ms[j], a, e) && quiet_end(g, cfg, ms[j], a, e)
            &&& must_close(g, cfg, ms[j], a)
            &&& !spent(g, cfg, ms[j], a)
        }),
    ensures
        ({
            let (a, f) = (whole_of(run, units, i)[j], whole_of(run, units, m + 1)[j]);
            &&& ends_unit(run, m, i, c)
            &&& run_ok(h, cfg, run, units) && run_told(h, cfg, run, units, ls)
            &&& f.len() <= a.len() && a.take(f.len() as int) == f
            &&& a.len() > 0 && (a[0] is Opened || a[0] is Refused)
            &&& clocked(h, ms[j]) && homebody(run[i].hist, a, x)
            &&& left_pre(h, cfg, run, units, ms, i, m, c, j, x, e)
        }),
{
    hide(server_ok_run);
    let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
    let (z, b) = (ms[j], led_of(run, units, i).0.ls[j].acts);
    let m = lemma_tls_start(h, cfg, run, units, ls, i, c, j);
    let f = whole_of(run, units, m + 1)[j];
    lemma_head_of(h, cfg, run, units, i, j, a);
    lemma_home_clocked(h, cfg, run, units, ls, i, j, z, a, x);
    lemma_mk_pre(h, cfg, run, units, ms, i, m, c, j, x, e);
    m
}

/// What the unit that ended it left, as view `i` has it: the period of three PTOs, and the reason the state still tells.
#[verifier::spinoff_prover]
proof fn lemma_tls_left(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, c: ConnId, j: int, x: Addr,
    e: int) -> (m: int)
    requires
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        ms == whole(run, units, ls),
        0 <= i < units.len(),
        run[i].slots.contains_key(c) && run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len() && j < ls.len() && j < ms.len(),
        same_life(ls[j], ms[j]) && ticks_ok(h, ls[j]) && life_timed(h, ms[j]),
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            let b = led_of(run, units, i).0.ls[j].acts;
            &&& g.is_prefix_of(h)
            &&& g == h.take(g.len() as int) && g.len() <= h.len()
            &&& strip(a) == strip(b) && starts(a) && starts(b)
            &&& all_within(a, g.len() as int) && all_within(b, g.len() as int)
            &&& a.is_prefix_of(ms[j].acts)
            &&& closed_by_us(g, a) is None
            &&& !was_reset(a)
            &&& stayed_till(h, ms[j], a, g.len() as int, x)
            &&& tls_failed_at(g, cfg, ms[j], a, e) && quiet_end(g, cfg, ms[j], a, e)
            &&& must_close(g, cfg, ms[j], a)
            &&& !spent(g, cfg, ms[j], a)
        }),
    ensures
        ({
            let (g, a, f) = (run[i].hist, whole_of(run, units, i)[j], whole_of(run, units, m + 1)[j]);
            let q = run[m + 1].slots[c].q.h3s.conn;
            &&& ends_unit(run, m, i, c)
            &&& run_ok(h, cfg, run, units) && run_told(h, cfg, run, units, ls)
            &&& 0 < e <= f.len() && f.len() <= a.len() && a.take(f.len() as int) == f
            &&& a.len() > 0 && (a[0] is Opened || a[0] is Refused)
            &&& clocked(h, ms[j]) && homebody(g, a, x)
            &&& q.v_pto_spec() >= rtt_base(rtt(g, cfg, ms[j], a.take(e), x), their_mad(tls(g, cfg, ms[j], a.take(e)).1), PacketKind::OneRtt)
            &&& time_of(g, f) == run[m].last_now
            &&& state_told(run[i].hist, run[i].last_now, since_to(run, units, i, c, Some(end_of(run, m, c)), None), run[i].slots[c].q.h3s.conn)
        }),
{
    hide(server_ok_run);
    let m = lemma_tls_acts(h, cfg, run, units, ls, ms, i, c, j, x, e);
    lemma_left(h, cfg, run, units, ms, i, m, c, j, x, e);
    let q = run[m + 1].slots[c].q.h3s.conn;
    lemma_kept_till(h, cfg, run, units, m, i, c);
    m
}

/// The period that the unit left is over at view `i`: the state still tells why, and no timer of it ran out.
#[verifier::spinoff_prover]
proof fn lemma_tls_why(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, c: ConnId, j: int, x: Addr,
    e: int, m: int)
    requires
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        ms == whole(run, units, ls),
        0 <= i < units.len(),
        run[i].slots.contains_key(c) && run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len() && j < ls.len() && j < ms.len(),
        same_life(ls[j], ms[j]) && ticks_ok(h, ls[j]) && life_timed(h, ms[j]),
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            let b = led_of(run, units, i).0.ls[j].acts;
            &&& g.is_prefix_of(h)
            &&& g == h.take(g.len() as int) && g.len() <= h.len()
            &&& strip(a) == strip(b) && starts(a) && starts(b)
            &&& all_within(a, g.len() as int) && all_within(b, g.len() as int)
            &&& a.is_prefix_of(ms[j].acts)
            &&& closed_by_us(g, a) is None
            &&& !was_reset(a)
            &&& stayed_till(h, ms[j], a, g.len() as int, x)
            &&& tls_failed_at(g, cfg, ms[j], a, e) && quiet_end(g, cfg, ms[j], a, e)
            &&& must_close(g, cfg, ms[j], a)
            &&& !spent(g, cfg, ms[j], a)
        }),
        ends_unit(run, m, i, c),
        run_ok(h, cfg, run, units) && run_told(h, cfg, run, units, ls),
        state_told(run[i].hist, run[i].last_now, since_to(run, units, i, c, Some(end_of(run, m, c)), None), run[i].slots[c].q.h3s.conn),
    ensures
        end_of(run, m, c) <= run[i].last_now,
{
    hide(server_ok_run);
    let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
    let (z, b) = (ms[j], led_of(run, units, i).0.ls[j].acts);
    lemma_unreset(a, b);
    assert(why_state(run, units, i, c, m, b) == since_to(run, units, i, c, Some(end_of(run, m, c)), None));
    lemma_why_told(h, cfg, run, units, ls, m, i, c, b);
    lemma_never_asked(h, cfg, run, units, i, c, j, x);
    lemma_not_these(h, cfg, ls[j], z, g, b, a);
    if exists|k: int| #[trigger] timed_slot(run, units, k, i, c) {
        let k = choose|k: int| #[trigger] timed_slot(run, units, k, i, c);
        assert(ls[j].out == z.out && ls[j].tp == z.tp && ls[j].odcid == z.odcid) by {
            reveal(same_life);
        }
        lemma_timed_none(h, cfg, run, units, ls, k, i, c, j, z, a);
    }
}

/// The acts until TLS failed are on the one path (split from `lemma_tls_case` for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_case_path(g: Seq<Ev>, cfg: SpecConfig, z: Life, a: Seq<Act>, e: int, x: Addr)
    requires
        homebody(g, a, x),
        0 < e <= a.len(),
        a[0] is Opened || a[0] is Refused,
    ensures
        current_path(g, cfg, z, a.take(e)) == x,
{
    assert(a.take(e).is_prefix_of(a)) by {
        assert(a.take(a.take(e).len() as int) =~= a.take(e));
    }
    crate::home::lemma_home_take(g, a.take(e), a, x);
    assert(a.take(e)[0] == a[0]);
    crate::home::lemma_home_path(g, cfg, z, a.take(e), x);
}

/// A close wanted at view `i`, of a connection Closed there that TLS ended with nothing sent of ours, is one that the acts make too late.
#[verifier::spinoff_prover]
proof fn lemma_tls_case(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, c: ConnId, j: int, x: Addr,
    e: int)
    requires
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        ms == whole(run, units, ls),
        0 <= i < units.len(),
        run[i].slots.contains_key(c) && run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len() && j < ls.len() && j < ms.len(),
        same_life(ls[j], ms[j]) && ticks_ok(h, ls[j]) && life_timed(h, ms[j]),
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            let b = led_of(run, units, i).0.ls[j].acts;
            &&& g.is_prefix_of(h)
            &&& g == h.take(g.len() as int) && g.len() <= h.len()
            &&& strip(a) == strip(b) && starts(a) && starts(b)
            &&& all_within(a, g.len() as int) && all_within(b, g.len() as int)
            &&& a.is_prefix_of(ms[j].acts)
            &&& closed_by_us(g, a) is None
            &&& !was_reset(a)
            &&& stayed_till(h, ms[j], a, g.len() as int, x)
            &&& tls_failed_at(g, cfg, ms[j], a, e) && quiet_end(g, cfg, ms[j], a, e)
            &&& must_close(g, cfg, ms[j], a)
            &&& !spent(g, cfg, ms[j], a)
        }),
    ensures
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            end_at(g, cfg, ms[j], a, false) matches Some(t) && t <= time_of(g, a)
        }),
{
    let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
    let (z, b) = (ms[j], led_of(run, units, i).0.ls[j].acts);
    let m = lemma_tls_left(h, cfg, run, units, ls, ms, i, c, j, x, e);
    let f = whole_of(run, units, m + 1)[j];
    let q = run[m + 1].slots[c].q.h3s.conn;
    lemma_tls_why(h, cfg, run, units, ls, ms, i, c, j, x, e, m);
    lemma_view_time(h, cfg, run, units, i, c, j, x);
    lemma_time_le(h, g, cfg, z, a, f, e);
    lemma_case_path(g, cfg, z, a, e, x);
    lemma_tls_over(g, cfg, z, a, e, x, run[m].last_now as int, q.v_pto_spec() as int);
}

/// A clock read at a prefix of the view's acts is no later than one further on (split from `lemma_tls_case` for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_time_le(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, z: Life, a: Seq<Act>, f: Seq<Act>, e: int)
    requires
        one_clock(h),
        clocked(h, z),
        0 < e <= f.len() <= a.len(),
        a.is_prefix_of(z.acts),
        a.take(f.len() as int) == f,
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(a, g.len() as int),
    ensures
        time_of(g, a.take(e)) <= time_of(g, f),
{
    assert(z.acts.take(e) =~= a.take(e)) by {
        assert forall|v: int| 0 <= v < e implies z.acts[v] == a[v] by {
            assert(a[v] == z.acts.take(a.len() as int)[v]);
        }
    }
    assert(z.acts.take(f.len() as int) =~= f) by {
        assert forall|v: int| 0 <= v < f.len() implies z.acts[v] == f[v] by {
            assert(a[v] == z.acts.take(a.len() as int)[v]);
            assert(a.take(f.len() as int)[v] == a[v]);
        }
    }
    crate::gone_idle::lemma_time_on(h, z, e, f.len() as int);
    assert(all_within(a.take(e), g.len() as int)) by {
        assert forall|v: int| 0 <= v < a.take(e).len() implies within(#[trigger] a.take(e)[v], g.len() as int) by {
            assert(a.take(e)[v] == a[v]);
        }
    }
    assert(all_within(f, g.len() as int)) by {
        assert forall|v: int| 0 <= v < f.len() implies within(#[trigger] f[v], g.len() as int) by {
            assert(a.take(f.len() as int)[v] == a[v]);
        }
    }
    lemma_folds_then(h, g, cfg, z, a.take(e));
    lemma_folds_then(h, g, cfg, z, f);
}

/// ... so `master::close_wanted` asks no CONNECTION_CLOSE for any of its packets.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_tls_close(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int, pk: PacketKind)
    requires
        told_ok(t, h, cfg, ls, ms),
        ms == whole(t.run, t.units, ls),
        lives_told(h, cfg, ls),
        one_clock(h),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        tls_shut(h, cfg, ms[j], pos(t.r, k)),
    ensures
        !owing(h, cfg, ms[j], pos(t.r, k), timer_of(t.r.views[k], c), Duty::Close(pk)),
{
    let (run, units, i, n) = (t.run, t.units, t.at[k], pos(t.r, k));
    let z = ms[j];
    let g = h.take(n);
    let a = until_tick(z, n)->0;
    lemma_ended_facts(t, h, cfg, ls, ms, j, c, k);
    let x = choose|x: Addr| #[trigger] stayed_till(h, z, a, n, x);
    let e = choose|e: int| #[trigger] tls_failed_at(g, cfg, z, a, e) && quiet_end(g, cfg, z, a, e);
    if close_wanted(g, cfg, z, a, pk) {
        lemma_tls_case(h, cfg, run, units, ls, ms, i, c, j, x, e);
    }
    reveal(owing);
}

} // verus!
