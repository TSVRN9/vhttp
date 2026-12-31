//! `Duty::Wake` of a connection that is Closing or Draining and that our CONNECTION_CLOSE was the first thing to end: the server's timer is
//! no later than the time `master::end_at` gives (RFC 9000 §10.2: the period is three probe timeouts, and the server wakes to discard the
//! state). The unit that ended it left the period three PTOs from then (`gone_exact::lemma_end_exact`), and it stays there until the view
//! (`gone_wake::lemma_run_held`): a close that restarts it goes out no later than the first act by which the lives say we closed. Part of
//! what `uses_rest::lives_asleep_rest` asked (row moves-lift).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind_timely::lemma_strip_shut;
use crate::exact::*;
use crate::fair::view_sound;
use crate::gone::*;
use crate::gone_closed::lemma_same_kept;
use crate::gone_exact::lemma_end_exact;
use crate::gone_idle::{clocked, lemma_time_on};
use crate::gone_kept::*;
use crate::gone_told::*;
use crate::gone_wake::*;
use crate::home::*;
use crate::home_rtt::*;
use crate::lives::*;
use crate::master::*;
use crate::moves::*;
use crate::outs::{lives_told, sents};
use crate::gone_late::lemma_told_at;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::rtt_base;
use crate::resting::lemma_run_len;
use crate::shut_silent::{lemma_acts_in, lemma_within_alike};
use crate::slept::{lemma_stayed_at, lemma_went_on};
use crate::still::*;
use crate::still::still;
use crate::strip::*;
use crate::theorem::*;
use crate::turn_lives::leads;
use crate::uses_ended::*;
use crate::wake::{armed, timer_of};
use crate::woven::*;
use quic::api_spec::conn_vocab::unfold::{lemma_unfold_v_phase_spec, lemma_unfold_v_timers_cover};
use crate::home_unit::acts_as;
use quic::api_spec::conn_api::route_spec;
use quic::datagram::PathId;
use quic::route::SpecRoute;
#[cfg(verus_keep_ghost)]
use quic::lifecycle::{spec_sat3, spec_sat_add, Phase};
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

/// By the acts until the clock read `h[n]` the client stayed at one address, the connection is ending, nothing had ended it by the last
/// datagram of an open connection that no packet was taken after, and it was never ending before we had sent a CONNECTION_CLOSE.
pub open spec fn closed_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int) -> bool {
    until_tick(l, n) matches Some(a) && ending(h.take(n), cfg, l, a) && (exists|x: Addr| #[trigger] stayed_till(h, l, a, n, x))
        && (exists|s: int| #[trigger] spoke_last(a, s) && unended_upto(h.take(n), cfg, l, a, s))
        && forall|i: int| 0 <= i <= a.len() && ending(h.take(n), cfg, l, #[trigger] a.take(i)) ==> closed_by_us(h.take(n), a.take(i)) is Some
}

// =====================================================================================================================
// The unit that ended it
// =====================================================================================================================

/// A unit leaves a slot with the one address its client stayed at as it is: only a datagram changes it, and only by another address.
#[verifier::spinoff_prover]
proof fn lemma_addrs_kept(g: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ms: Seq<Life>, i: int, m: int, c: ConnId, j: int, x: Addr)
    requires
        server_ok_run(g, cfg, run, units),
        0 <= m < i <= units.len(),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
        tps_as(led_of(run, units, i).0, ms),
        stayed(g, led_of(run, units, i).0, j, x),
        crate::home_ack::one_addr(run[m].slots[c].addrs, 0, x),
    ensures
        run[m + 1].slots[c].addrs == run[m].slots[c].addrs,
{
    let (old, u, new) = (run[m], units[m], run[m + 1]);
    lemma_went_on(g, cfg, run, units, m);
    assert(unit_ok(old, u, new)) by {
        reveal(crate::slept::went_on);
        reveal(crate::judged_run::unit_at);
    }
    if u is Datagram {
        if new.slots[c].addrs != old.slots[c].addrs {
            lemma_stayed_at(g, cfg, run, units, ms, m + 1, i, j, x);
            lemma_datagram_home(g, cfg, old, u, new, led_of(run, units, m).0, led_of(run, units, m + 1).0, c, j, x);
        }
    } else {
        lemma_addrs_other(old, u, new, c);
    }
}

/// No other unit changes a slot's addresses.
#[verifier::spinoff_prover]
proof fn lemma_addrs_other(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        !(u is Datagram),
        old.slots.contains_key(c) && new.slots.contains_key(c),
    ensures
        new.slots[c].addrs == old.slots[c].addrs,
{
    if let Unit::Transmit { slot, now } = u {
        assert(sent_ok(old, slot, now, new));
        if slot == c {
            let (chain, paths) = choose|chain: Seq<quictls::api_spec::qs_view::SpecQuicServer>, paths: Seq<PathId>| #[trigger]
                sends_chain(old, c, now, new, chain, paths);
        }
    }
}

/// After the unit that ended it the connection still has the one path: what it took in came from where the client stayed.
#[verifier::spinoff_prover]
proof fn lemma_one_path(g: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ms: Seq<Life>, i: int, m: int, c: ConnId, v: int, j: int, x: Addr)
    requires
        server_ok_run(g, cfg, run, units),
        0 <= i <= units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        tps_as(led_of(run, units, i).0, ms),
        stayed(g, led_of(run, units, i).0, j, x),
    ensures
        forall|q: PathId| #[trigger] run[m + 1].slots[c].addrs.contains_key(q) <==> q == 0,
{
    let (old, new) = (run[m], run[m + 1]);
    let f = whole_of(run, units, m)[j];
    crate::gone_late::lemma_stays_more(run, c, m, m);
    lemma_who_back(g, cfg, run, units, m, m + 1, c);
    lemma_who_back(g, cfg, run, units, m + 1, i, c);
    lemma_stayed_at(g, cfg, run, units, ms, m, i, j, x);
    lemma_ender_read(g, cfg, run, units, ms, m, c, x, j, f);
    lemma_counts_told(g, cfg, ms[j], f, old.slots[c], old.last_now, x);
    lemma_addrs_kept(g, cfg, run, units, ms, i, m, c, j, x);
    assert forall|q: PathId| #[trigger] new.slots[c].addrs.contains_key(q) <==> q == 0 by {}
}

/// The unit `m` that ended the connection, by the history `g` of view `i`: the acts `f` until then say how long it is kept, three of the
/// PTO the unit left, and its period ends that long after the unit.
#[verifier::spinoff_prover]
proof fn lemma_ended_deadline(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ms: Seq<Life>, i: int, m: int, c: ConnId, v: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len(),
        last_word(led_of(run, units, i).0.ls[j].acts, v, led_of(run, units, m).0.ls[j].acts.len()),
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
    ensures
        ({
            let (g, f) = (run[i].hist, whole_of(run, units, m + 1)[j]);
            let (a, b) = (run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn);
            &&& 3 * b.v_pto_spec() == kept_for(g, cfg, ms[j], f, false)
            &&& time_of(g, f) == run[m].last_now
            &&& b.v_phase_spec() is Closing || b.v_phase_spec() is Draining ==> b.lc.lc.deadline_spec() == Some(spec_sat_add(
                quic::api_spec::ld_run::clamped(run[m].last_now, a.now), spec_sat3(b.v_pto_spec())))
        }),
{
    let g = run[i].hist;
    lemma_ender_who(h, cfg, run, units, m, i, c, v, j);
    lemma_one_path(h, cfg, run, units, ms, i, m, c, v, j, x);
    lemma_cut_ready(h, cfg, run, units, ms, i, m, c, v, j, x);
    let (r2, u2) = crate::cut_run::cut(run, units, i);
    reveal(ended_cut);
    let f = whole_of(r2, u2, m + 1)[j];
    lemma_ender_who(g, cfg, r2, u2, m, i, c, v, j);
    lemma_end_exact(g, cfg, r2, u2, ms, m, i, c, v, x, j, f);
}

/// A datagram that changes the slot's addresses is its own, taken in, and came from where the client stayed: then it changes none.
#[verifier::spinoff_prover]
proof fn lemma_datagram_home(g: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, j: int, x: Addr)
    requires
        crate::slept::went_on(g, old, u, new, w, w2),
        u is Datagram,
        old.slots.contains_key(c) && new.slots.contains_key(c),
        w.who.contains_key(c) && w.who[c] == j,
        stayed(g, w2, j, x),
        crate::home_ack::one_addr(old.slots[c].addrs, 0, x),
        new.slots[c].addrs != old.slots[c].addrs,
    ensures
        false,
{
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    assert(unit_ok(old, u, new) && world_ok(old, w) && acts_as(w2, acts_next(old, u, new, w)) && old.hist.is_prefix_of(new.hist)
        && new.hist.is_prefix_of(g)) by {
        reveal(crate::slept::went_on);
        reveal(crate::judged_run::unit_at);
    }
    assert(dispatch_ok(old, d, from, now, rnd, new));
    assert(route_spec(old.route, d) == SpecRoute::Existing(c) && delivered(old, c, d, from, now, rnd, new));
    assert(crate::home_unit::hears(old, u, new, c)) by {
        reveal(crate::home_unit::hears);
    }
    crate::gone_first::lemma_from_home(g, old, u, new, w, w2, c, j, x);
    let (path, ev) = choose|path: PathId, ev: Seq<quic::h3s_event::AppEvent>|
        path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] quictls::api_spec::qs_step::receive_step(old.slots[c].q, d, path, now, rnd,
            new.slots[c].q, ev);
    assert(old.slots[c].addrs.contains_key(0) && old.slots[c].addrs[0] == x);
    assert(path == 0) by {
        if path != 0 {
            assert(!old.slots[c].addrs.contains_key(path));
        }
    }
    assert(old.slots[c].addrs.insert(0, x) =~= old.slots[c].addrs);
}

// =====================================================================================================================
// A view's acts
// =====================================================================================================================

proof fn lemma_hist_grows(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= i <= units.len(),
    ensures
        run[k].hist.len() <= run[i].hist.len(),
    decreases i - k,
{
    if k < i {
        lemma_hist_grows(h, cfg, run, units, k, i - 1);
        assert(crate::gone_late::explained(h, cfg, run, units)) by {
            reveal(crate::gone_late::explained);
        }
        crate::gone_late::lemma_unit_at(h, cfg, run, units, i - 1);
        assert(i - 1 + 1 == i);
    }
}

/// The acts `f` of a view between the unit that ended the connection and view `i`: the first of view `i`'s, up to the view's time, and by
/// them we closed just when the connection's log has a CONNECTION_CLOSE.
#[verifier::spinoff_prover]
proof fn lemma_view_acts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ms: Seq<Life>, i: int, c: ConnId, j: int, x: Addr, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= i < units.len(),
        stays(run, c, k, i),
        run[k].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len(),
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
        run[i].hist.is_prefix_of(h),
    ensures
        ({
            let (g, a, f) = (run[i].hist, whole_of(run, units, i)[j], whole_of(run, units, k)[j]);
            &&& f.is_prefix_of(a) && a.take(f.len() as int) == f
            &&& time_of(g, f) == run[k].last_now
            &&& closed_by_us(g, f) is None <==> quiet(run[k].slots[c].q)
        }),
{
    let g = run[i].hist;
    lemma_who_back(h, cfg, run, units, k, i, c);
    let (a, f) = (whole_of(run, units, i)[j], whole_of(run, units, k)[j]);
    let b = led_of(run, units, k).0.ls[j].acts;
    lemma_wholes_upto(h, cfg, run, units, k, i);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    assert(j < whole_of(run, units, k).len() && strip(f) == strip(b) && starts(f)) by {
        reveal(wholes);
    }
    assert(f.is_prefix_of(a));
    assert(a.take(f.len() as int) =~= f);
    lemma_stayed_at(h, cfg, run, units, ms, k, i, j, x);
    lemma_acts_in(h, cfg, run, units, k, c);
    let n = run[k].hist.len() as int;
    assert(starts(b)) by {
        crate::idled::lemma_idled(h, cfg, run, units, k);
        reveal(crate::idled::idled_at);
    }
    lemma_within_alike(b, f, n);
    lemma_view_time(h, cfg, run, units, k, c, j, x);
    assert(run[k].hist.is_prefix_of(h) && g.len() <= h.len() && g == h.take(g.len() as int)) by {
        crate::client_reset::lemma_prefixed(h, cfg, run, units, k);
        assert(h.take(g.len() as int) =~= g);
    }
    assert(all_within(f, g.len() as int)) by {
        assert(run[k].hist.len() <= g.len()) by {
            lemma_hist_grows(h, cfg, run, units, k, i);
        }
    }
    assert(run[k].hist == h.take(n)) by {
        assert(h.take(n) =~= run[k].hist);
    }
    lemma_folds_then(h, run[k].hist, cfg, ms[j], f);
    lemma_folds_then(h, g, cfg, ms[j], f);
    lemma_told_at(h, cfg, run, units, k, c);
    assert(sents(b) == crate::outs::sent_log(run[k].slots[c].q)) by {
        reveal(crate::outs::sends_told);
    }
    lemma_strip_shut(g, f);
    lemma_strip_shut(g, b);
    lemma_closed_sends(g, b);
    reveal(quiet);
}

// =====================================================================================================================
// Over the acts
// =====================================================================================================================

/// The last datagram of an open connection is among the acts until the unit that ended it.
proof fn lemma_said_before(a: Seq<Act>, b: Seq<Act>, f: Seq<Act>, b1: Seq<Act>, s: int)
    requires
        strip(a) == strip(b),
        strip(f) == strip(b1),
        f.len() <= a.len() && a.take(f.len() as int) == f,
        b1.len() <= b.len() && b.take(b1.len() as int) == b1,
        still(b, b1.len() as int),
        0 <= s < a.len() && a[s] is Sent && live_act(a[s]),
    ensures
        s < f.len(),
{
    let n = lemma_place(b, a, s);
    assert(b[n] == a[s]);
    if n >= b1.len() {
        assert(still_act(b[n]));
    }
    lemma_strip_take(b, n, b1.len() as int);
    if s >= f.len() {
        lemma_strip_take(a, f.len() as int, s);
    }
}

proof fn lemma_longest_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: nat, x: Addr)
    requires
        0 < n <= a.len(),
        (a[0] matches Act::Opened { at, .. } && ev_peer(h[at]) == x) || (a[0] matches Act::Refused { at, .. } && ev_peer(h[at]) == x),
    ensures
        longest_ptos(h, cfg, l, a, n) >= 3 * rtt_base(rtt(h, cfg, l, a, x), their_mad(tls(h, cfg, l, a).1), PacketKind::OneRtt),
    decreases n,
{
    if n > 1 {
        lemma_longest_first(h, cfg, l, a, (n - 1) as nat, x);
    } else {
        assert(longest_ptos(h, cfg, l, a, 0) == 0);
    }
}

proof fn lemma_upto_high(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: nat)
    ensures
        kept_upto(h, cfg, l, a, n, true) >= kept_for(h, cfg, l, a, true),
    decreases n,
{
    if n > 0 {
        lemma_upto_high(h, cfg, l, a, (n - 1) as nat);
    }
}

/// An end that no prefix of the acts puts before `d` is not before `d`.
proof fn lemma_end_at_least(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: int)
    requires
        forall|e: int| 0 <= e <= a.len() && ending(h, cfg, l, #[trigger] a.take(e)) ==> time_of(h, a.take(e)) + ended_for(h, cfg, l, a.take(e), true) >= d,
    ensures
        end_at(h, cfg, l, a, true) matches Some(t) ==> t >= d,
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        assert forall|e: int| 0 <= e <= b.len() && ending(h, cfg, l, #[trigger] b.take(e)) implies time_of(h, b.take(e)) + ended_for(h, cfg, l, b.take(e), true) >= d by {
            assert(b.take(e) =~= a.take(e));
        }
        lemma_end_at_least(h, cfg, l, b, d);
        assert(a.take(a.len() as int) =~= a);
    }
}

/// An ending connection's end is not before `d`: the server, whose timer is no later than `d`, wakes by then.
proof fn lemma_no_wake(g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, u: u64, d: int)
    requires
        ending(g, cfg, l, a),
        u <= d,
        forall|e: int| 0 <= e <= a.len() && ending(g, cfg, l, #[trigger] a.take(e)) ==> time_of(g, a.take(e)) + ended_for(g, cfg, l, a.take(e), true) >= d,
    ensures
        forall|tt: int| !#[trigger] owes(g, cfg, l, a, Some(u), Duty::Wake(tt)),
{
    lemma_end_at_least(g, cfg, l, a, d);
    assert forall|tt: int| !#[trigger] owes(g, cfg, l, a, Some(u), Duty::Wake(tt)) by {
        if due_at(g, cfg, l, a, tt) {
            assert(end_at(g, cfg, l, a, true) == Some(tt));
        }
    }
}

/// What the case has of the server's end: the timer is no later than the period.
#[verifier::spinoff_prover]
proof fn lemma_timer_by(s: SpecServer, c: ConnId, d: u64) -> (u: u64)
    requires
        armed(s, c),
        s.slots[c].q.h3s.conn.v_phase_spec() is Closing || s.slots[c].q.h3s.conn.v_phase_spec() is Draining,
        s.slots[c].q.h3s.conn.lc.lc.deadline_spec() == Some(d),
    ensures
        timer_of(s, c) == Some(u),
        u <= d,
{
    let v = s.slots[c].q.h3s.conn;
    lemma_unfold_v_phase_spec(v);
    lemma_unfold_v_timers_cover(v, timer_of(s, c));
    timer_of(s, c)->0
}

// =====================================================================================================================
// The case
// =====================================================================================================================

/// The period an end is kept for is no shorter than the one the beginning itself gives.
#[verifier::spinoff_prover]
proof fn lemma_ended_kept(g: Seq<Ev>, cfg: SpecConfig, z: Life, b: Seq<Act>)
    ensures
        ended_for(g, cfg, z, b, true) >= kept_for(g, cfg, z, b, true),
{
    hide(kept_for);
    hide(kept_upto);
    if let Act::Opened { p: q, .. } = b.last() {
        lemma_upto_high(g, cfg, z, b, q.frames.len());
    } else {
        reveal(ended_closed);
    }
}

/// An ending beginning of a life at home is kept for three of its PTO at least.
#[verifier::spinoff_prover]
proof fn lemma_kept_three(g: Seq<Ev>, cfg: SpecConfig, z: Life, a: Seq<Act>, e: int, x: Addr)
    requires
        a.len() > 0 && (a[0] is Opened || a[0] is Refused),
        homebody(g, a, x),
        0 < e <= a.len(),
        ending(g, cfg, z, a.take(e)),
    ensures
        kept_for(g, cfg, z, a.take(e), true) >= three_ptos(g, cfg, z, a.take(e)),
{
    let b = a.take(e);
    assert(b[0] == a[0]);
    assert(homebody(g, b, x)) by {
        lemma_home_take(g, b, a, x);
    }
    lemma_home_path(g, cfg, z, b, x);
    crate::gone_waited::lemma_three(g, cfg, z, b, x);
    assert(home_act(g, b[0], x)) by {
        reveal(homebody);
    }
    lemma_longest_first(g, cfg, z, b, b.len(), x);
}

/// A beginning no shorter than one with time `t1` has no earlier time.
#[verifier::spinoff_prover]
proof fn lemma_after_close(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, z: Life, a: Seq<Act>, e1: int, e: int, t1: u64)
    requires
        one_clock(h),
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(a, g.len() as int),
        clocked(h, z),
        a.is_prefix_of(z.acts),
        0 < e1 <= e <= a.len(),
        time_of(g, a.take(e1)) == t1,
    ensures
        time_of(g, a.take(e)) >= t1,
{
    let b = a.take(e);
    lemma_time_on(h, z, e1, e);
    assert(z.acts.take(e) =~= b && z.acts.take(e1) =~= a.take(e1));
    assert(all_within(b, g.len() as int) && all_within(a.take(e1), g.len() as int)) by {
        assert forall|i: int| 0 <= i < b.len() implies within(#[trigger] b[i], g.len() as int) by {
            assert(b[i] == a[i]);
        }
        assert forall|i: int| 0 <= i < e1 implies within(#[trigger] a.take(e1)[i], g.len() as int) by {
            assert(a.take(e1)[i] == a[i]);
        }
    }
    lemma_folds_then(h, g, cfg, z, b);
    lemma_folds_then(h, g, cfg, z, a.take(e1));
}

/// `lemma_ends_late` of the ending beginning of length `e` (split off for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_end_late_at(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, z: Life, a: Seq<Act>, f: Seq<Act>, s: int, e1: int, x: Addr, t1: u64, pto: u64, d: u64, e: int)
    requires
        one_clock(h),
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(a, g.len() as int),
        clocked(h, z),
        a.is_prefix_of(z.acts),
        a.len() > 0 && (a[0] is Opened || a[0] is Refused),
        homebody(g, a, x),
        quiet_after(a, s),
        unended_upto(g, cfg, z, a, s),
        f.len() <= a.len() && a.take(f.len() as int) == f,
        s < f.len(),
        3 * pto == kept_for(g, cfg, z, f, false),
        0 < e1 <= a.len(),
        time_of(g, a.take(e1)) == t1,
        forall|i: int| 0 <= i < e1 ==> closed_by_us(g, #[trigger] a.take(i)) is None,
        forall|i: int| 0 <= i <= a.len() && ending(g, cfg, z, #[trigger] a.take(i)) ==> closed_by_us(g, a.take(i)) is Some,
        d <= spec_sat_add(t1, spec_sat3(pto)),
        0 <= e <= a.len() && ending(g, cfg, z, a.take(e)),
    ensures
        time_of(g, a.take(e)) + ended_for(g, cfg, z, a.take(e), true) >= d,
{
    assert(closed_by_us(g, a.take(e)) is Some);
    assert(e >= e1);
    assert(e > s) by {
        if e <= s {
            assert(!ending(g, cfg, z, a.take(e)));
        }
    }
    assert forall|v: int| s + 1 <= v < a.len() implies !live_act(#[trigger] a[v]) && !(a[v] is Tls) by {
        assert(!heard_act(a[v]));
        if live_act(a[v]) {
            assert(works_on(a, s + 1));
        }
    }
    lemma_same_kept(g, cfg, z, a, s + 1, f.len() as int, x);
    lemma_same_kept(g, cfg, z, a, s + 1, e, x);
    let b = a.take(e);
    lemma_ended_kept(g, cfg, z, b);
    lemma_kept_three(g, cfg, z, a, e, x);
    lemma_after_close(h, g, cfg, z, a, e1, e, t1);
}

/// Every ending beginning of view `i`'s acts `a` is over no sooner than `d`: each comes no sooner than the first act by which we closed,
/// whose time is `t1`, and is kept three of the PTO `pto` that the acts `f` of the unit that ended it give.
#[verifier::spinoff_prover]
proof fn lemma_ends_late(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, z: Life, a: Seq<Act>, f: Seq<Act>, s: int, e1: int, x: Addr, t1: u64, pto: u64, d: u64)
    requires
        one_clock(h),
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(a, g.len() as int),
        clocked(h, z),
        a.is_prefix_of(z.acts),
        a.len() > 0 && (a[0] is Opened || a[0] is Refused),
        homebody(g, a, x),
        quiet_after(a, s),
        unended_upto(g, cfg, z, a, s),
        f.len() <= a.len() && a.take(f.len() as int) == f,
        s < f.len(),
        3 * pto == kept_for(g, cfg, z, f, false),
        0 < e1 <= a.len(),
        time_of(g, a.take(e1)) == t1,
        forall|i: int| 0 <= i < e1 ==> closed_by_us(g, #[trigger] a.take(i)) is None,
        forall|i: int| 0 <= i <= a.len() && ending(g, cfg, z, #[trigger] a.take(i)) ==> closed_by_us(g, a.take(i)) is Some,
        d <= spec_sat_add(t1, spec_sat3(pto)),
    ensures
        forall|e: int| 0 <= e <= a.len() && ending(g, cfg, z, #[trigger] a.take(e)) ==> time_of(g, a.take(e)) + ended_for(g, cfg, z, a.take(e), true) >= d,
{
    assert forall|e: int| 0 <= e <= a.len() && ending(g, cfg, z, #[trigger] a.take(e)) implies time_of(g, a.take(e)) + ended_for(g, cfg, z, a.take(e), true) >= d by {
        lemma_end_late_at(h, g, cfg, z, a, f, s, e1, x, t1, pto, d, e);
    }
}

/// No view from the unit that ended the connection to view `i` that has sent no close is later than the first act by which we closed.
#[verifier::spinoff_prover]
proof fn lemma_views_in_time(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ms: Seq<Life>, i: int, m: int, c: ConnId, j: int, x: Addr, e1: int)
    requires
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= m < i,
        stays(run, c, m, i),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len() && j < ms.len(),
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
        run[i].hist.is_prefix_of(h) && run[i].hist == h.take(run[i].hist.len() as int),
        all_within(whole_of(run, units, i)[j], run[i].hist.len() as int),
        clocked(h, ms[j]),
        whole_of(run, units, i)[j].is_prefix_of(ms[j].acts),
        0 < e1 <= whole_of(run, units, i)[j].len(),
        closed_by_us(run[i].hist, whole_of(run, units, i)[j].take(e1)) is Some,
    ensures
        forall|k: int| m <= k < i && quiet((#[trigger] run[k]).slots[c].q) ==> run[k].last_now <= time_of(run[i].hist, whole_of(run, units, i)[j].take(e1)),
{
    let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
    assert forall|k: int| m <= k < i && quiet((#[trigger] run[k]).slots[c].q) implies run[k].last_now <= time_of(g, a.take(e1)) by {
        lemma_view_in_time_of(h, cfg, run, units, ms, i, m, c, j, x, e1, k);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_view_in_time_of(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ms: Seq<Life>, i: int, m: int, c: ConnId, j: int, x: Addr, e1: int, k: int)
    requires
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= m <= k < i,
        stays(run, c, m, i),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len() && j < ms.len(),
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
        run[i].hist.is_prefix_of(h) && run[i].hist == h.take(run[i].hist.len() as int),
        all_within(whole_of(run, units, i)[j], run[i].hist.len() as int),
        clocked(h, ms[j]),
        whole_of(run, units, i)[j].is_prefix_of(ms[j].acts),
        0 < e1 <= whole_of(run, units, i)[j].len(),
        closed_by_us(run[i].hist, whole_of(run, units, i)[j].take(e1)) is Some,
        quiet(run[k].slots[c].q),
    ensures
        run[k].last_now <= time_of(run[i].hist, whole_of(run, units, i)[j].take(e1)),
{
    let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
    assert(stays(run, c, k, i)) by {
        assert forall|y: int| k <= y <= i implies (#[trigger] run[y]).slots.contains_key(c) by {}
    }
    assert(run[k].slots.contains_key(c));
    lemma_view_acts(h, cfg, run, units, ms, i, c, j, x, k);
    let f = whole_of(run, units, k)[j];
    assert(closed_by_us(g, f) is None);
    assert(e1 > f.len()) by {
        if e1 <= f.len() {
            lemma_closed_stays(g, a, e1, f.len() as int);
        }
    }
    lemma_time_upto(h, g, cfg, ms[j], a, f.len() as int, e1);
}

/// The period of view `i`'s connection ends no later than three of the PTO after the first act by which we closed.
#[verifier::spinoff_prover]
proof fn lemma_period_by(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ms: Seq<Life>, i: int, m: int, c: ConnId, v: int, j: int, x: Addr, e1: int)
    requires
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closing || run[i].slots[c].q.h3s.conn.v_phase_spec() is Draining,
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len() && j < ms.len(),
        last_word(led_of(run, units, i).0.ls[j].acts, v, led_of(run, units, m).0.ls[j].acts.len()),
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
        run[i].hist.is_prefix_of(h) && run[i].hist == h.take(run[i].hist.len() as int),
        all_within(whole_of(run, units, i)[j], run[i].hist.len() as int),
        clocked(h, ms[j]),
        whole_of(run, units, i)[j].is_prefix_of(ms[j].acts),
        0 < e1 <= whole_of(run, units, i)[j].len(),
        closed_by_us(run[i].hist, whole_of(run, units, i)[j].take(e1)) is Some,
    ensures
        ({
            let (g, f) = (run[i].hist, whole_of(run, units, m + 1)[j]);
            let pto = run[m + 1].slots[c].q.h3s.conn.v_pto_spec();
            let t1 = time_of(g, whole_of(run, units, i)[j].take(e1));
            &&& 3 * pto == kept_for(g, cfg, ms[j], f, false)
            &&& run[i].slots[c].q.h3s.conn.lc.lc.deadline_spec() matches Some(d) && d <= spec_sat_add(t1, spec_sat3(pto))
        }),
{
    let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
    let t1 = time_of(g, a.take(e1));
    lemma_run_len(h, cfg, run, units);
    lemma_ender_who(h, cfg, run, units, m, i, c, v, j);
    lemma_ended_deadline(h, cfg, run, units, ms, i, m, c, v, j, x);
    let (p, q) = (run[m].slots[c].q, run[m + 1].slots[c].q);
    let pto = q.h3s.conn.v_pto_spec();
    assert(stays(run, c, m, i)) by {
        assert forall|k: int| m <= k <= i implies (#[trigger] run[k]).slots.contains_key(c) by {
            if k > m {
                assert(stays(run, c, m + 1, i));
            }
        }
    }
    lemma_views_in_time(h, cfg, run, units, ms, i, m, c, j, x, e1);
    assert(run[m].slots[c].q.h3s.conn.v_phase_spec() is Open);
    lemma_open_noted(h, cfg, run, units, m, c);
    lemma_run_noted(h, cfg, run, units, m, c);
    assert(run[m].last_now <= t1) by {
        lemma_open_quiet(h, cfg, run, units, m, c);
        assert(quiet((run[m]).slots[c].q));
    }
    assert(held(q, pto, t1)) by {
        reveal(held);
        reveal(noted);
    }
    lemma_run_held(h, cfg, run, units, m + 1, i, c, pto, t1);
    assert(run[i].slots[c].q.h3s.conn.lc.lc.deadline_spec() matches Some(d) && d <= spec_sat_add(t1, spec_sat3(pto))) by {
        reveal(held);
    }
}

/// The unit `m` that ended the connection, and the act `v` of its life at view `i` that is the last of an open connection.
#[verifier::spinoff_prover]
proof fn lemma_ender_found(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, j: int, a: Seq<Act>, s: int) -> (r: (int, int))
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        !(run[i].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        strip(led_of(run, units, i).0.ls[j].acts) == strip(a),
        spoke_last(a, s),
    ensures
        ends_unit(run, r.0, i, c),
        run[r.0].slots.contains_key(c),
        last_word(led_of(run, units, i).0.ls[j].acts, r.1, led_of(run, units, r.0).0.ls[j].acts.len()),
{
    let b = led_of(run, units, i).0.ls[j].acts;
    let m = lemma_ends_unit(h, cfg, run, units, i, c);
    let v = lemma_spoke_blind(b, a, s);
    if !run[m].slots.contains_key(c) {
        lemma_born_mute(h, cfg, run, units, m, i, c, v);
    }
    (m, v)
}

/// The acts until the unit that ended the connection are the first of the view's, and the last datagram of an open connection is one.
#[verifier::spinoff_prover]
proof fn lemma_acts_before(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, m: int, c: ConnId, j: int, s: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        strip(whole_of(run, units, i)[j]) == strip(led_of(run, units, i).0.ls[j].acts),
        0 <= s < whole_of(run, units, i)[j].len() && whole_of(run, units, i)[j][s] is Sent && live_act(whole_of(run, units, i)[j][s]),
    ensures
        ({
            let (a, f) = (whole_of(run, units, i)[j], whole_of(run, units, m + 1)[j]);
            f.len() <= a.len() && a.take(f.len() as int) == f && s < f.len()
        }),
{
    let (a, f) = (whole_of(run, units, i)[j], whole_of(run, units, m + 1)[j]);
    let (b, b1) = (led_of(run, units, i).0.ls[j].acts, led_of(run, units, m + 1).0.ls[j].acts);
    lemma_ender_acts(h, cfg, run, units, ls, i, m, c, j);
    lemma_said_before(a, b, f, b1, s);
}

/// The case, over the run.
#[verifier::spinoff_prover]
proof fn lemma_wake_run(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, c: ConnId, j: int, x: Addr, s: int)
    requires
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closing || run[i].slots[c].q.h3s.conn.v_phase_spec() is Draining,
        armed(run[i], c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len() && j < ls.len() && j < ms.len(),
        same_life(ls[j], ms[j]) && ticks_ok(h, ls[j]) && life_timed(h, ms[j]),
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            let b = led_of(run, units, i).0.ls[j].acts;
            &&& g.is_prefix_of(h) && g == h.take(g.len() as int) && g.len() <= h.len()
            &&& strip(a) == strip(b) && starts(a) && starts(b)
            &&& all_within(a, g.len() as int)
            &&& a.is_prefix_of(ms[j].acts)
            &&& stayed_till(h, ms[j], a, g.len() as int, x)
            &&& spoke_last(a, s) && unended_upto(g, cfg, ms[j], a, s)
            &&& ending(g, cfg, ms[j], a)
            &&& forall|e: int| 0 <= e <= a.len() && ending(g, cfg, ms[j], #[trigger] a.take(e)) ==> closed_by_us(g, a.take(e)) is Some
        }),
    ensures
        forall|tt: int| !#[trigger] owes(run[i].hist, cfg, ms[j], whole_of(run, units, i)[j], timer_of(run[i], c), Duty::Wake(tt)),
{
    let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
    let (z, b) = (ms[j], led_of(run, units, i).0.ls[j].acts);
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    lemma_run_len(h, cfg, run, units);
    let (m, v) = lemma_ender_found(h, cfg, run, units, i, c, j, a, s);
    let f = whole_of(run, units, m + 1)[j];
    lemma_acts_before(h, cfg, run, units, ls, i, m, c, j, s);
    lemma_home_clocked(h, cfg, run, units, ls, i, j, z, a, x);
    assert(quiet_after(a, s));
    assert(a.take(a.len() as int) =~= a);
    let e1 = lemma_first_closed(g, a, a.len() as int);
    let t1 = time_of(g, a.take(e1));
    lemma_period_by(h, cfg, run, units, ms, i, m, c, v, j, x, e1);
    let pto = run[m + 1].slots[c].q.h3s.conn.v_pto_spec();
    let d = run[i].slots[c].q.h3s.conn.lc.lc.deadline_spec()->0;
    let u = lemma_timer_by(run[i], c, d);
    lemma_ends_late(h, g, cfg, z, a, f, s, e1, x, t1, pto, d);
    lemma_no_wake(g, cfg, z, a, u, d as int);
}

/// The time of fewer of the acts is no later, by the history of the view.
proof fn lemma_time_upto(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, z: Life, a: Seq<Act>, n: int, m: int)
    requires
        one_clock(h),
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(a, g.len() as int),
        clocked(h, z),
        a.is_prefix_of(z.acts),
        0 <= n <= m <= a.len(),
    ensures
        time_of(g, a.take(n)) <= time_of(g, a.take(m)),
{
    if n == 0 {
        assert(a.take(0) =~= Seq::<Act>::empty());
    } else {
        lemma_time_on(h, z, n, m);
        assert(z.acts.take(n) =~= a.take(n) && z.acts.take(m) =~= a.take(m));
        assert forall|i: int| 0 <= i < n implies within(#[trigger] a.take(n)[i], g.len() as int) by {
            assert(a.take(n)[i] == a[i]);
        }
        assert forall|i: int| 0 <= i < m implies within(#[trigger] a.take(m)[i], g.len() as int) by {
            assert(a.take(m)[i] == a[i]);
        }
        lemma_folds_then(h, g, cfg, z, a.take(n));
        lemma_folds_then(h, g, cfg, z, a.take(m));
    }
}

/// An open connection's log has no CONNECTION_CLOSE.
#[verifier::spinoff_prover]
proof fn lemma_open_quiet(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        led_of(run, units, m).0.who.contains_key(c),
        run[m].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        quiet(run[m].slots[c].q),
{
    let w = led_of(run, units, m).0;
    let b = w.ls[w.who[c]].acts;
    let g = run[m].hist;
    lemma_told_at(h, cfg, run, units, m, c);
    assert(sents(b) == crate::outs::sent_log(run[m].slots[c].q)) by {
        reveal(crate::outs::sends_told);
    }
    assert(closed_by_us(h, b) is None) by {
        crate::amps::lemma_amps_upto(h, cfg, run, units, m);
        reveal(crate::amps::amps_told);
        assert(crate::amps::slot_amp(h, run[m], w, c));
        reveal(crate::amps::amp_told);
        reveal(crate::heard_again::owes_again);
    }
    lemma_closed_sends(h, b);
    reveal(quiet);
}

/// So the count of closes it has, none, is what its log says.
#[verifier::spinoff_prover]
proof fn lemma_open_noted(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        run[m].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        led_of(run, units, m).0.who.contains_key(c),
    ensures
        noted(run[m].slots[c].q),
        run[m].slots[c].q.h3s.conn.now <= run[m].last_now,
{
    lemma_open_quiet(h, cfg, run, units, m, c);
    lemma_run_len(h, cfg, run, units);
    lemma_over(h, cfg, run, units, m, c);
    reveal(state_told);
    reveal(noted);
    reveal(unsent);
}

/// `Duty::Wake` of such a connection.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_wake_closed(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int)
    requires
        one_clock(h),
        told_ok(t, h, cfg, ls, ms),
        ms == whole(t.run, t.units, ls),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Closing || t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Draining,
        closed_first(h, cfg, ms[j], pos(t.r, k)),
    ensures
        forall|tt: int| !#[trigger] owing(h, cfg, ms[j], pos(t.r, k), timer_of(t.r.views[k], c), Duty::Wake(tt)),
{
    let (run, units, i, n) = (t.run, t.units, t.at[k], pos(t.r, k));
    let a = until_tick(ms[j], n)->0;
    let g = h.take(n);
    let x = choose|x: Addr| #[trigger] stayed_till(h, ms[j], a, n, x);
    let s = choose|s: int| #[trigger] spoke_last(a, s) && unended_upto(g, cfg, ms[j], a, s);
    lemma_ended_facts(t, h, cfg, ls, ms, j, c, k);
    let v = t.r.views[k];
    assert(armed(v, c)) by {
        crate::soon::lemma_view_at(t, h, cfg, ls, ms, j, c, k);
        assert(over_all(t.r, h)) by {
            reveal(told_ok);
        }
        assert(view_sound(v)) by {
            reveal(over_all);
        }
    }
    lemma_wake_run(h, cfg, run, units, ls, ms, i, c, j, x, s);
    assert forall|tt: int| !#[trigger] owing(h, cfg, ms[j], pos(t.r, k), timer_of(v, c), Duty::Wake(tt)) by {
        reveal(owing);
        assert(!owes(g, cfg, ms[j], a, timer_of(v, c), Duty::Wake(tt)));
    }
}

} // verus!
