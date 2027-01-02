//! `Duty::Close` of a Closed connection that ended in a step that heard nothing (a timer, a pump, a send): its closing period has run out
//! (`gone_kept::lemma_end_late`, from the unit that ended it; `gone_lift::lemma_kept_why`, at the view), so `master::close_wanted` asks
//! nothing (RFC 9000 §10.2: once the period ends the state is discarded). Part of what `uses_rest::lives_asleep_rest` asked (rows owes-lift,
//! moves-lift).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind_rest::alike;
use crate::ended_arms::{lemma_unended, unended_left};
use crate::blind_timely::{lemma_must_shut, lemma_strip_shut};
use crate::cut_run::{cut, lemma_cut_lives};
use crate::exact::*;
use crate::gone::*;
use crate::gone_closed::{lemma_end_first, lemma_first_end, lemma_same_kept, lemma_upto_low};
use crate::gone_idle::{lemma_time_on, lemma_whole_clocked};
use crate::gone_kept::*;
use crate::gone_lift::{lemma_kept_why, lemma_why_blind};
use crate::gone_told::*;
use crate::home::*;
use crate::home_rtt::*;
use crate::idled::{idled_at, lemma_idled};
use crate::lives::*;
use crate::master::*;
use crate::moves::*;
use crate::outs::lives_told;
use crate::resting::{lemma_cut_home, lemma_run_len};
use crate::shut_silent::{lemma_acts_in, lemma_still_since, lemma_still_timer, lemma_within_alike};
use crate::slept::lemma_stayed_at;
use crate::still::*;
use crate::still::still;
use crate::gone_idle::clocked;
use crate::shut_silent::ticks_in;
use crate::strip::*;
use crate::theorem::*;
use crate::took_run::{cut_at, lemma_cut_at};
use crate::uses_silent::lemma_earlier_over;
use crate::turn_lives::{leads, ticks_all};
use crate::wake::timer_of;
use crate::woven::*;
use quic::api_spec::numbered::spent_count;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

/// By the acts until the clock read `h[n]` the client stayed at one address, we sent no CONNECTION_CLOSE, and none of `arms_left` had
/// ended the connection by the last datagram of an open connection that no packet was taken after.
pub open spec fn spoke_and_ended(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int) -> bool {
    until_tick(l, n) matches Some(a) && closed_by_us(h.take(n), a) is None && (exists|x: Addr| #[trigger] stayed_till(h, l, a, n, x))
        && exists|s: int| #[trigger] spoke_last(a, s) && unended_left(h.take(n), cfg, l, a, s)
}

/// Nothing was heard after act `s`, and nothing that an open connection does was done.
pub open spec fn quiet_after(a: Seq<Act>, s: int) -> bool {
    &&& 0 <= s < a.len() && !works_on(a, s + 1)
    &&& forall|i: int| s < i < a.len() ==> !heard_act(#[trigger] a[i])
}

pub open spec fn unended_upto(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: int) -> bool {
    forall|i: int| 0 <= i <= s ==> !ending(h, cfg, l, #[trigger] a.take(i))
}

// =====================================================================================================================
// Over acts that are still
// =====================================================================================================================

/// What must close a connection after an act that is still had to before it: `still::lemma_must_still`, the other way.
#[verifier::spinoff_prover]
proof fn lemma_back_one(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act)
    requires
        a.len() > 0,
        still_act(x),
        closed_by_us(h, a.push(x)) is None,
        must_close(h, cfg, l, a.push(x)),
    ensures
        must_close(h, cfg, l, a),
        closed_by_us(h, a) is None,
{
    let b = a.push(x);
    lemma_folds_still(h, cfg, l, a, x);
    lemma_reads_still(h, cfg, l, a, x);
    crate::still::lemma_must_split(h, cfg, l, b);
    if packet_must(h, cfg, b) {
        lemma_packet_back(h, cfg, a, x);
    } else {
        assert(says_same(h, h, cfg, l, b, a)) by {
            reveal(says_same);
        }
        if app_must(h, cfg, l, b) {
            lemma_app_same(h, h, cfg, l, b, a);
        } else {
            lemma_hs_same(h, h, cfg, l, b, a);
        }
    }
    lemma_must_join(h, cfg, l, a);
}

proof fn lemma_packet_back(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>, x: Act)
    requires
        still_act(x),
        packet_must(h, cfg, a.push(x)),
    ensures
        packet_must(h, cfg, a),
{
    let b = a.push(x);
    if exists|i: int| 0 <= i < b.len() && (#[trigger] b[i]) is Refused {
        let i = choose|i: int| 0 <= i < b.len() && (#[trigger] b[i]) is Refused;
        assert(i < a.len() && a[i] is Refused);
    } else {
        let n = choose|n: int| #[trigger] act_ends(h, cfg, b, n);
        assert(n < a.len()) by {
            assert(b[n] is Opened);
        }
        assert(b.take(n) =~= a.take(n) && b.take(n + 1) =~= a.take(n + 1) && b[n] == a[n] && b[0] == a[0]);
        assert(act_ends(h, cfg, a, n));
    }
}

/// So it had to where the still acts began.
proof fn lemma_must_back(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int)
    requires
        still(a, n),
        0 < n,
        closed_by_us(h, a) is None,
        must_close(h, cfg, l, a),
    ensures
        must_close(h, cfg, l, a.take(n)),
    decreases a.len(),
{
    hide(must_close);
    if n == a.len() {
        assert(a.take(n) =~= a);
    } else {
        let (b, x) = (a.drop_last(), a.last());
        assert(b.push(x) =~= a);
        assert(b.take(n) =~= a.take(n));
        assert(still_act(a[a.len() - 1]));
        lemma_back_one(h, cfg, l, b, x);
        assert forall|i: int| n <= i < b.len() implies still_act(#[trigger] b[i]) by {
            assert(a[i] == b[i]);
        }
        lemma_must_back(h, cfg, l, b, n);
    }
}

// =====================================================================================================================
// By the history until the clock read
// =====================================================================================================================

/// The packets sent are by either history the same.
pub(crate) proof fn lemma_pkts_then(h: Seq<Ev>, g: Seq<Ev>, a: Seq<Act>)
    requires
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(a, g.len() as int),
    ensures
        pkts(g, a) == pkts(h, a),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        assert forall|i: int| 0 <= i < b.len() implies within(#[trigger] b[i], g.len() as int) by {
            assert(a[i] == b[i]);
        }
        lemma_pkts_then(h, g, b);
        assert(within(a[a.len() - 1], g.len() as int));
        if let Act::Sent { at, .. } = a.last() {
            assert(g[at] == h[at]);
        }
    }
}

/// What used its numbers up by `h` did by `g`.
#[verifier::spinoff_prover]
proof fn lemma_spent_then(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(a, g.len() as int),
        spent(h, cfg, l, a),
    ensures
        spent(g, cfg, l, a),
{
    lemma_folds_then(h, g, cfg, l, a);
    lemma_pkts_then(h, g, a);
    assert forall|k: PacketKind| #[trigger] space_done(g, cfg, l, a, k) == space_done(h, cfg, l, a, k) by {}
    if exists|k: PacketKind| !#[trigger] space_done(h, cfg, l, a, k) && untold(h, a, k) {
        let k = choose|k: PacketKind| !#[trigger] space_done(h, cfg, l, a, k) && untold(h, a, k);
        assert(sent_since_ack(g, a, k) == sent_since_ack(h, a, k));
        assert(!space_done(g, cfg, l, a, k) && untold(g, a, k));
    }
}

// =====================================================================================================================
// The period is over
// =====================================================================================================================

/// The acts `a`, whose first `p` are those until the unit that ended the connection: nothing had ended it by the datagram `a[s]`, after
/// which no packet was taken; and three PTOs have passed since the first `p`. Then what must end it has had its period out.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_end_over(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: int, p: int, x: Addr)
    requires
        one_clock(h),
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(a, g.len() as int),
        clocked(h, l),
        a.is_prefix_of(l.acts),
        a.len() > 0 && (a[0] is Opened || a[0] is Refused),
        homebody(g, a, x),
        quiet_after(a, s),
        unended_upto(g, cfg, l, a, s),
        0 < p <= a.len(),
        must_close(g, cfg, l, a.take(p)),
        time_of(g, a.take(p)) + kept_for(g, cfg, l, a.take(p), false) <= time_of(g, a),
    ensures
        end_at(g, cfg, l, a, false) matches Some(t) && t <= time_of(g, a),
{
    let e = lemma_first_end(g, cfg, l, a, p);
    if e <= s {
        assert(!ending(g, cfg, l, a.take(e)));
    }
    assert(e > 0) by {
        assert(!ending(g, cfg, l, a.take(0)));
    }
    assert forall|v: int| s + 1 <= v < a.len() implies !live_act(#[trigger] a[v]) && !(a[v] is Tls) by {
        assert(!heard_act(a[v]));
        if live_act(a[v]) {
            assert(works_on(a, s + 1));
        }
    }
    lemma_same_kept(g, cfg, l, a, s + 1, p, x);
    lemma_same_kept(g, cfg, l, a, s + 1, e, x);
    lemma_end_from(h, g, cfg, l, a, p, e);
}

/// `lemma_end_over`'s end, from the first prefix that ended the connection: split from it for the rlimit.
#[verifier::spinoff_prover]
proof fn lemma_end_from(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, p: int, e: int)
    requires
        one_clock(h),
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(a, g.len() as int),
        clocked(h, l),
        a.is_prefix_of(l.acts),
        0 < e <= p <= a.len(),
        ending(g, cfg, l, a.take(e)),
        forall|i: int| 0 <= i < e ==> !ending(g, cfg, l, #[trigger] a.take(i)),
        kept_for(g, cfg, l, a.take(p), false) == kept_for(g, cfg, l, a.take(e), false),
        time_of(g, a.take(p)) + kept_for(g, cfg, l, a.take(p), false) <= time_of(g, a),
    ensures
        end_at(g, cfg, l, a, false) matches Some(t) && t <= time_of(g, a),
{
    let b = a.take(e);
    assert(ended_for(g, cfg, l, b, false) <= kept_for(g, cfg, l, b, false)) by {
        if let Act::Opened { p: q, .. } = b.last() {
            lemma_upto_low(g, cfg, l, b, q.frames.len());
        } else {
            crate::closing_period::lemma_closed_bound(g, cfg, l, b, false);
        }
    }
    assert(time_of(g, b) <= time_of(g, a.take(p))) by {
        lemma_time_on(h, l, e, p);
        assert(l.acts.take(e) =~= b && l.acts.take(p) =~= a.take(p));
        lemma_within_take(a, g.len() as int, e);
        lemma_within_take(a, g.len() as int, p);
        lemma_folds_then(h, g, cfg, l, b);
        lemma_folds_then(h, g, cfg, l, a.take(p));
    }
    lemma_end_first(g, cfg, l, a, e);
}

proof fn lemma_within_take(a: Seq<Act>, n: int, k: int)
    requires
        all_within(a, n),
        0 <= k <= a.len(),
    ensures
        all_within(a.take(k), n),
{
    assert forall|i: int| 0 <= i < k implies within(#[trigger] a.take(k)[i], n) by {
        assert(a.take(k)[i] == a[i]);
    }
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// Unit `m` of the run ended the connection, by the run cut at view `i`: what `gone_kept::lemma_end_late` asks of it.
#[verifier::opaque]
pub(crate) open spec fn ended_cut(g: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, r2: Seq<SpecServer>, u2: Seq<Unit>, ms: Seq<Life>, i: int, m: int,
    c: ConnId, v: int, j: int, x: Addr) -> bool {
    &&& server_ok_run(g, cfg, r2, u2) && run_ok(g, cfg, r2, u2) && i == u2.len() && ends_unit(r2, m, i, c)
    &&& r2[m] == run[m] && r2[m + 1] == run[m + 1] && r2[m].slots.contains_key(c) && u2[m] == units[m]
    &&& led_of(r2, u2, i).0.who[c] == j
    &&& led_of(r2, u2, m) == led_of(run, units, m) && led_of(r2, u2, m + 1) == led_of(run, units, m + 1)
    &&& whole_of(r2, u2, m + 1)[j] == whole_of(run, units, m + 1)[j]
    &&& whole_of(r2, u2, m)[j] == whole_of(run, units, m)[j]
    &&& led_of(r2, u2, i) == led_of(run, units, i)
    &&& last_word(led_of(r2, u2, i).0.ls[j].acts, v, led_of(r2, u2, m).0.ls[j].acts.len())
    &&& tps_as(led_of(r2, u2, m).0, ms)
    &&& stayed(g, led_of(r2, u2, m).0, j, x)
    &&& homebody(g, led_of(r2, u2, m + 1).0.ls[j].acts, x)
}

/// The slot held it from unit `m` on.
proof fn lemma_stays_back(run: Seq<SpecServer>, c: ConnId, m: int, i: int)
    requires
        m < i,
        stays(run, c, m + 1, i),
        run[m].slots.contains_key(c),
    ensures
        stays(run, c, m, i),
        stays(run, c, m + 1, m + 1),
{
    assert(run[m + 1].slots.contains_key(c));
    assert forall|k: int| m <= k <= i implies (#[trigger] run[k]).slots.contains_key(c) by {
        if k > m {
            assert(run[k].slots.contains_key(c));
        }
    }
}

/// ... and by the run cut there.
proof fn lemma_stays_cut(run: Seq<SpecServer>, units: Seq<Unit>, c: ConnId, m: int, i: int)
    requires
        0 <= m <= i < run.len(),
        stays(run, c, m, i),
    ensures
        stays(cut(run, units, i).0, c, m, i),
{
    let r2 = cut(run, units, i).0;
    assert forall|k: int| m <= k <= i implies (#[trigger] r2[k]).slots.contains_key(c) by {
        assert(r2[k] == run[k]);
    }
}

/// Where the client had stayed by view `i`, it had by each view before.
#[verifier::spinoff_prover]
proof fn lemma_stayed_twice(g: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ms: Seq<Life>, m: int, i: int, j: int, x: Addr)
    requires
        server_ok_run(g, cfg, run, units),
        0 <= m < i <= units.len(),
        0 <= j < led_of(run, units, m).0.ls.len() && j < led_of(run, units, m + 1).0.ls.len(),
        tps_as(led_of(run, units, i).0, ms),
        stayed(g, led_of(run, units, i).0, j, x),
    ensures
        tps_as(led_of(run, units, m).0, ms),
        stayed(g, led_of(run, units, m).0, j, x),
        homebody(g, led_of(run, units, m + 1).0.ls[j].acts, x),
{
    hide(server_ok_run);
    lemma_stayed_at(g, cfg, run, units, ms, m, i, j, x);
    lemma_stayed_at(g, cfg, run, units, ms, m + 1, i, j, x);
    reveal(stayed);
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_cut_ready(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ms: Seq<Life>, i: int, m: int, c: ConnId, v: int, j: int, x: Addr)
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
        ended_cut(run[i].hist, cfg, run, units, cut(run, units, i).0, cut(run, units, i).1, ms, i, m, c, v, j, x),
{
    hide(server_ok_run);
    let g = run[i].hist;
    let (r2, u2) = cut(run, units, i);
    lemma_cut_at(h, cfg, run, units, ms, i, m, c, j, x);
    reveal(cut_at);
    lemma_stays_back(run, c, m, i);
    lemma_run_len(h, cfg, run, units);
    lemma_stays_cut(run, units, c, m, i);
    crate::gone_told::lemma_who_back(g, cfg, r2, u2, m, i, c);
    crate::gone_told::lemma_who_back(g, cfg, r2, u2, m + 1, i, c);
    lemma_stayed_twice(g, cfg, r2, u2, ms, m, i, j, x);
    reveal(ended_cut);
}

/// The three PTOs, by the history of view `i`: the unit `m` that ended the connection left its period that long, and it has passed.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_waited(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ms: Seq<Life>, i: int, m: int, c: ConnId, v: int, j: int, x: Addr)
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
        end_of(run, m, c) <= run[i].last_now,
    ensures
        ({
            let (g, f) = (run[i].hist, whole_of(run, units, m + 1)[j]);
            &&& time_of(g, f) + kept_for(g, cfg, ms[j], f, false) <= run[i].last_now
            &&& time_of(g, f) == run[m].last_now
        }),
{
    hide(server_ok_run);
    let g = run[i].hist;
    lemma_cut_ready(h, cfg, run, units, ms, i, m, c, v, j, x);
    let (r2, u2) = cut(run, units, i);
    reveal(ended_cut);
    let f = whole_of(r2, u2, m + 1)[j];
    lemma_end_late(g, cfg, r2, u2, ms, m, i, c, v, x, j, f);
    assert(end_of(r2, m, c) == end_of(run, m, c));
}

/// The acts until the unit that ended the connection are the first of the view's, and the view's are still from there on.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_ender_acts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, m: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
    ensures
        ({
            let (a, f) = (whole_of(run, units, i)[j], whole_of(run, units, m + 1)[j]);
            let (b, b1) = (led_of(run, units, i).0.ls[j].acts, led_of(run, units, m + 1).0.ls[j].acts);
            &&& f.is_prefix_of(a) && a.take(f.len() as int) == f && strip(f) == strip(b1) && starts(f) && starts(b1) && f.len() > 0 && b1.len() > 0
            &&& still(b, b1.len() as int) && b.take(b1.len() as int) == b1
        }),
{
    hide(server_ok_run);
    let (a, f) = (whole_of(run, units, i)[j], whole_of(run, units, m + 1)[j]);
    let (b, b1) = (led_of(run, units, i).0.ls[j].acts, led_of(run, units, m + 1).0.ls[j].acts);
    lemma_run_len(h, cfg, run, units);
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    assert(stays(run, c, m + 1, i) && run[m + 1].slots.contains_key(c));
    crate::gone_told::lemma_who_back(h, cfg, run, units, m + 1, i, c);
    lemma_wholes_upto(h, cfg, run, units, m + 1, i);
    lemma_wholes_upto(h, cfg, run, units, m + 1, m + 1);
    lemma_acts_in(h, cfg, run, units, m + 1, c);
    assert(b1.len() > 0);
    assert(j < whole_of(run, units, m + 1).len() && strip(f) == strip(b1) && starts(f) && starts(b1)) by {
        reveal(wholes);
    }
    assert(f.is_prefix_of(a));
    crate::strip::lemma_strip_len(b1);
    crate::strip::lemma_strip_len(f);
    assert(a.take(f.len() as int) =~= f);
    lemma_still_since(h, cfg, run, units, ls, m + 1, i, c);
    assert(b.take(b1.len() as int) =~= b1);
}

/// The time of view `i` by the acts of its connection.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_view_time(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        stayed(h, led_of(run, units, i).0, j, x),
        ({
            let (a, b) = (whole_of(run, units, i)[j], led_of(run, units, i).0.ls[j].acts);
            strip(a) == strip(b) && starts(a) && starts(b)
        }),
    ensures
        time_of(run[i].hist, whole_of(run, units, i)[j]) == run[i].last_now,
{
    hide(server_ok_run);
    let g = run[i].hist;
    let (a, b) = (whole_of(run, units, i)[j], led_of(run, units, i).0.ls[j].acts);
    lemma_cut_home(h, cfg, run, units, i, c, x);
    let (r2, u2) = cut(run, units, i);
    assert(run_ok(g, cfg, r2, u2)) by {
        reveal(server_ok_run);
    }
    lemma_idled(g, cfg, r2, u2, i);
    reveal(idled_at);
    lemma_why_blind(g, b, a, 0);
}

/// What must close it by all the view's acts had to by those until `f`, after which they are still.
#[verifier::spinoff_prover]
proof fn lemma_must_there(g: Seq<Ev>, cfg: SpecConfig, z: Life, a: Seq<Act>, b: Seq<Act>, f: Seq<Act>, b1: Seq<Act>)
    requires
        strip(a) == strip(b) && starts(a) && starts(b),
        strip(f) == strip(b1) && starts(f) && starts(b1),
        b1.len() > 0,
        still(b, b1.len() as int),
        b.take(b1.len() as int) == b1,
        closed_by_us(g, a) is None,
        must_close(g, cfg, z, a),
    ensures
        must_close(g, cfg, z, f),
{
    let y = Life { acts: b, ..z };
    assert(alike(z, y, a, b));
    lemma_must_shut(g, cfg, z, y, a, b);
    lemma_strip_shut(g, a);
    lemma_strip_shut(g, b);
    lemma_must_back(g, cfg, y, b, b1.len() as int);
    assert(alike(y, z, b1, f));
    lemma_must_shut(g, cfg, y, z, b1, f);
}

/// The view's acts are of one address, and the life's are timed.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_home_clocked(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, j: int, z: Life, a: Seq<Act>, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i).0.ls.len() && j < ls.len(),
        same_life(ls[j], z),
        ticks_ok(h, ls[j]),
        life_timed(h, z),
        ({
            let (g, b) = (run[i].hist, led_of(run, units, i).0.ls[j].acts);
            &&& g == h.take(g.len() as int) && g.len() <= h.len()
            &&& strip(a) == strip(b) && starts(a) && starts(b) && a.len() > 0
            &&& all_within(a, g.len() as int)
            &&& a.is_prefix_of(z.acts)
            &&& stayed_till(h, z, a, g.len() as int, x)
        }),
    ensures
        clocked(h, z),
        homebody(run[i].hist, a, x),
{
    hide(server_ok_run);
    let (g, b) = (run[i].hist, led_of(run, units, i).0.ls[j].acts);
    assert(b.is_prefix_of(ls[j].acts)) by {
        crate::uses_close::lemma_grew_life(h, cfg, run, units, ls, i, j);
    }
    crate::strip::lemma_strip_len(a);
    crate::strip::lemma_strip_len(b);
    assert(b.len() > 0);
    assert(b[0] == ls[j].acts[0]);
    assert(starts(ls[j].acts));
    assert(starts(z.acts)) by {
        assert(z.acts[0] == a[0]);
    }
    assert(strip(ls[j].acts) == strip(z.acts)) by {
        reveal(same_life);
    }
    lemma_whole_clocked(h, ls[j], z);
    assert(homebody(g, a, x)) by {
        reveal(homebody);
        assert forall|k: int| 0 <= k < a.len() implies home_act(g, #[trigger] a[k], x) by {
            assert(within(a[k], g.len() as int));
        }
    }
}

/// The closing period that unit `m` began is over at view `i`, so a close is wanted of no connection that must be closed.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_period_over(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, m: int, c: ConnId, v: int,
    j: int, x: Addr, s: int)
    requires
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        ms == whole(run, units, ls),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len() && j < ms.len() && j < ls.len(),
        same_life(ls[j], ms[j]),
        ticks_ok(h, ls[j]),
        life_timed(h, ms[j]),
        last_word(led_of(run, units, i).0.ls[j].acts, v, led_of(run, units, m).0.ls[j].acts.len()),
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
        end_of(run, m, c) <= run[i].last_now,
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            let b = led_of(run, units, i).0.ls[j].acts;
            &&& g == h.take(g.len() as int) && g.len() <= h.len()
            &&& strip(a) == strip(b) && starts(a) && starts(b)
            &&& all_within(a, g.len() as int) && all_within(b, g.len() as int)
            &&& a.is_prefix_of(ms[j].acts)
            &&& closed_by_us(g, a) is None
            &&& stayed_till(h, ms[j], a, g.len() as int, x)
            &&& quiet_after(a, s) && unended_upto(g, cfg, ms[j], a, s)
            &&& must_close(g, cfg, ms[j], a)
        }),
    ensures
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            end_at(g, cfg, ms[j], a, false) matches Some(t) && t <= time_of(g, a)
        }),
{
    hide(server_ok_run);
    let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
    let (z, b) = (ms[j], led_of(run, units, i).0.ls[j].acts);
    lemma_run_len(h, cfg, run, units);
    lemma_waited(h, cfg, run, units, ms, i, m, c, v, j, x);
    lemma_view_time(h, cfg, run, units, i, c, j, x);
    lemma_ender_acts(h, cfg, run, units, ls, i, m, c, j);
    let f = whole_of(run, units, m + 1)[j];
    let b1 = led_of(run, units, m + 1).0.ls[j].acts;
    lemma_still_since(h, cfg, run, units, ls, m + 1, i, c);
    lemma_must_there(g, cfg, z, a, b, f, b1);
    lemma_home_clocked(h, cfg, run, units, ls, i, j, z, a, x);
    lemma_end_over(h, g, cfg, z, a, s, f.len() as int, x);
}

/// The acts of the life in slot `c` were all heard by the history of view `k`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_acts_heard_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
    ensures
        ({
            let w = led_of(run, units, k).0;
            crate::heard::acts_in(run[k].hist, w.ls[w.who[c]].acts)
        }),
{
    hide(server_ok_run);
    crate::owed::lemma_slot_known(h, cfg, run, units, k, c);
    let (s, w) = (run[k], led_of(run, units, k).0);
    let l = w.ls[w.who[c]];
    assert(crate::heard_step::slot_told(s.hist, s.cfg, l, s.slots[c].q)) by {
        reveal(crate::owed::known);
    }
    reveal(crate::heard::told_by);
}

/// A timer that closed an open connection finds nothing that had to end it, nor does anything since.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_timed_none(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, i: int, c: ConnId, j: int, z: Life,
    a: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        timed_slot(run, units, k, i, c),
        i < units.len(),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len() && j < ls.len(),
        ls[j].out == z.out && ls[j].tp == z.tp && ls[j].odcid == z.odcid,
        ({
            let (g, b) = (run[i].hist, led_of(run, units, i).0.ls[j].acts);
            &&& g.is_prefix_of(h)
            &&& strip(a) == strip(b) && starts(a) && starts(b)
            &&& closed_by_us(g, a) is None
        }),
    ensures
        !must_close(run[i].hist, cfg, z, a),
{
    hide(server_ok_run);
    let (g, b) = (run[i].hist, led_of(run, units, i).0.ls[j].acts);
    if must_close(g, cfg, z, a) {
        let y = Life { acts: b, ..z };
        assert(run_ok(h, cfg, run, units)) by {
            reveal(server_ok_run);
        }
        lemma_run_len(h, cfg, run, units);
        crate::gone_told::lemma_who_back(h, cfg, run, units, k, i, c);
        assert(alike(z, y, a, b));
        lemma_must_shut(g, cfg, z, y, a, b);
        lemma_strip_shut(g, a);
        lemma_strip_shut(g, b);
        lemma_still_timer(h, cfg, run, units, ls, k, i, c);
        let b0 = led_of(run, units, k).0.ls[j].acts;
        lemma_acts_in(h, cfg, run, units, k, c);
        assert(ticks_in(h, b0) && b0.len() > 0);
        lemma_must_back(g, cfg, y, b, b0.len() as int);
        assert(b.take(b0.len() as int) =~= b0);
        let gk = run[k].hist;
        if gk.len() > 0 {
            crate::soon::lemma_hist_kept(h, cfg, run, units, k, i);
        }
        assert(gk =~= g.take(gk.len() as int));
        lemma_must_then(g, gk, cfg, y, b0);
        lemma_acts_heard_at(h, cfg, run, units, k, c);
        assert(gk.is_prefix_of(h)) by {
            crate::home_tally::lemma_hist_in(h, cfg, run, units, k);
        }
        assert(crate::turn_lives::leads(run, units, k, c, j));
        crate::uses_close::lemma_open_facts(h, gk, cfg, run, units, ls, k, j, c);
        let l0 = led_of(run, units, k).0.ls[j];
        assert(crate::parted::wrote_on(l0, ls[j]));
        assert(false) by {
            lemma_no_must(gk, cfg, l0, ls[j], y);
        }
    }
}

/// `timely::no_end` of the life `l`, for the life `y` that wrote what `m` did.
proof fn lemma_no_must(g: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, y: Life)
    requires
        crate::timely::no_end(g, cfg, l, l.acts),
        crate::timely::tp_known(g, cfg, l.tp),
        crate::parted::wrote_on(l, m),
        m.out == y.out,
        l.tp == y.tp && l.odcid == y.odcid,
    ensures
        !must_close(g, cfg, y, l.acts),
{
    reveal(crate::timely::no_end);
    if l.out.contains_key(3) {
        let gs = choose|gs: Seq<u64>| #[trigger] crate::parted::wrote_these(m, gs);
        assert(crate::parted::wrote_these(y, gs));
    }
    assert(crate::parted::wrote_on(l, y));
}

/// **A Closed connection that ended in a step that heard nothing owes no close.**
#[verifier::spinoff_prover]
pub proof fn lemma_ended_close(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int, pk: PacketKind)
    requires
        told_ok(t, h, cfg, ls, ms),
        ms == whole(t.run, t.units, ls),
        lives_told(h, cfg, ls),
        one_clock(h),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        spoke_and_ended(h, cfg, ms[j], pos(t.r, k)),
    ensures
        !owing(h, cfg, ms[j], pos(t.r, k), timer_of(t.r.views[k], c), Duty::Close(pk)),
{
    let (run, units, i, n) = (t.run, t.units, t.at[k], pos(t.r, k));
    let v = t.r.views[k];
    let z = ms[j];
    let g = h.take(n);
    let a = until_tick(z, n)->0;
    lemma_ended_facts(t, h, cfg, ls, ms, j, c, k);
    let b = led_of(run, units, i).0.ls[j].acts;
    let x = choose|x: Addr| #[trigger] stayed_till(h, z, a, n, x);
    let s = choose|s: int| #[trigger] spoke_last(a, s) && unended_left(g, cfg, z, a, s);
    if close_wanted(g, cfg, z, a, pk) {
        assert(errors_end(h, cfg, z)) by {
            assert(run_ok(h, cfg, run, units)) by {
                reveal(server_ok_run);
            }
            crate::lifted::lemma_lift_each(h, cfg, run, units, ls, j);
            crate::blind_rest::lemma_rest_errors(h, cfg, ls[j], z);
        }
        assert(reads_heard(h, z)) by {
            assert(run_ok(h, cfg, run, units)) by {
                reveal(server_ok_run);
            }
            crate::lifted::lemma_lift_each(h, cfg, run, units, ls, j);
            crate::blind::lemma_blind_heard(h, cfg, ls[j], z);
        }
        lemma_unended(h, g, cfg, z, a, s);
        lemma_ended_case(h, cfg, run, units, ls, ms, i, c, j, x, s);
    }
    reveal(owing);
}

/// What the lemmas on the run have of the view.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_ended_facts(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int)
    requires
        told_ok(t, h, cfg, ls, ms),
        ms == whole(t.run, t.units, ls),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        until_tick(ms[j], pos(t.r, k)) is Some,
        exists|x: Addr| #[trigger] stayed_till(h, ms[j], until_tick(ms[j], pos(t.r, k))->0, pos(t.r, k), x),
    ensures
        ({
            let (run, units, i, n) = (t.run, t.units, t.at[k], pos(t.r, k));
            let (a, b) = (until_tick(ms[j], n)->0, led_of(run, units, i).0.ls[j].acts);
            let g = h.take(n);
            &&& server_ok_run(h, cfg, run, units) && lives_are(run, units, ls)
            &&& 0 <= i < units.len() && run[i].hist == g && run[i] == t.r.views[k]
            &&& led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j
            &&& 0 <= j < led_of(run, units, i).0.ls.len() && j < ls.len()
            &&& same_life(ls[j], ms[j]) && ticks_ok(h, ls[j]) && life_timed(h, ms[j])
            &&& a == whole_of(run, units, i)[j]
            &&& a.is_prefix_of(ms[j].acts)
            &&& g.is_prefix_of(h) && g == h.take(g.len() as int) && g.len() == n <= h.len()
            &&& strip(a) == strip(b) && starts(a) && starts(b)
            &&& all_within(a, n) && all_within(b, n)
            &&& tps_as(led_of(run, units, i).0, ms)
            &&& forall|x: Addr| #[trigger] stayed_till(h, ms[j], a, n, x) ==> stayed(h, led_of(run, units, i).0, j, x)
        }),
{
    hide(server_ok_run);
    let (run, units, i, n) = (t.run, t.units, t.at[k], pos(t.r, k));
    crate::soon::lemma_view_at(t, h, cfg, ls, ms, j, c, k);
    crate::uses_rest::lemma_read_step(t, h, cfg, ls, ms, k);
    assert(life_timed(h, ms[j]) && ms.len() == ls.len()) by {
        reveal(told_ok);
        reveal(same_lives);
    }
    assert(life_timed(h, ls[j]) && same_life(ls[j], ms[j]) && ticks_ok(h, ls[j])) by {
        reveal(told_ok);
        reveal(same_lives);
        reveal(crate::turn_lives::ticks_all);
    }
    crate::uses_rest::lemma_acts_now(h, cfg, run, units, ls, ms, i, c, j);
    lemma_run_len(h, cfg, run, units);
    let a = whole_of(run, units, i)[j];
    let b = led_of(run, units, i).0.ls[j].acts;
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    lemma_acts_in(h, cfg, run, units, i, c);
    lemma_within_alike(b, a, n);
    crate::timely::lemma_view_logs(h, cfg, run, units, i);
    lemma_facts_lives(t, h, cfg, ls, ms, i, j, n);
    lemma_wholes_upto(h, cfg, run, units, i, units.len() as int);
    assert(a.is_prefix_of(ms[j].acts)) by {
        reveal(wholes);
    }
}

/// The lives at view `i` against the final ones.
#[verifier::spinoff_prover]
proof fn lemma_facts_lives(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, i: int, j: int, n: int)
    requires
        told_ok(t, h, cfg, ls, ms),
        server_ok_run(h, cfg, t.run, t.units),
        lives_are(t.run, t.units, ls),
        ms == whole(t.run, t.units, ls),
        0 <= i < t.units.len(),
        0 <= j < ms.len(),
        ms.len() == ls.len(),
        j < led_of(t.run, t.units, i).0.ls.len(),
        t.run[i].hist.len() == n,
    ensures
        tps_as(led_of(t.run, t.units, i).0, ms),
        forall|x: Addr| #[trigger] stayed_till(h, ms[j], whole_of(t.run, t.units, i)[j], n, x) ==> stayed(h, led_of(t.run, t.units, i).0, j, x),
{
    hide(server_ok_run);
    let (run, units) = (t.run, t.units);
    assert forall|jj: int| 0 <= jj < led_of(run, units, i).0.ls.len() implies (#[trigger] led_of(run, units, i).0.ls[jj]).tp == ms[jj].tp by {
        crate::uses_close::lemma_grew_life(h, cfg, run, units, ls, i, jj);
        reveal(same_lives);
        reveal(same_life);
    }
    assert(led_of(run, units, i).0.ls.len() <= ms.len()) by {
        if led_of(run, units, i).0.ls.len() > 0 {
            crate::uses_close::lemma_grew_life(h, cfg, run, units, ls, i, led_of(run, units, i).0.ls.len() - 1);
        }
    }
    assert(ticks_all(h, ls) && same_lives(ls, ms) && life_timed(h, ms[j]) && life_timed(h, ls[j])) by {
        reveal(told_ok);
        reveal(same_lives);
    }
    assert forall|x: Addr| #[trigger] stayed_till(h, ms[j], whole_of(run, units, i)[j], n, x) implies stayed(h, led_of(run, units, i).0, j, x) by {
        crate::uses_rest::lemma_stayed_here(h, cfg, run, units, ls, ms, i, j, x);
    }
}

/// By view `i` the client of slot `c`, at one address, has asked nothing that only a moved client does.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_never_asked(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i <= units.len(),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len(),
        stayed(h, led_of(run, units, i).0, j, x),
    ensures
        !asked_ever(run[i].hist, led_of(run, units, i).0.ls[j].acts),
{
    hide(server_ok_run);
    let g = run[i].hist;
    lemma_cut_home(h, cfg, run, units, i, c, x);
    let (r2, u2) = cut(run, units, i);
    let w = led_of(run, units, i).0.ls;
    let b = w[j].acts;
    assert(run_ok(g, cfg, r2, u2)) by {
        reveal(server_ok_run);
    }
    assert(homebody(g, b, x)) by {
        reveal(stayed);
    }
    assert(lives_are(r2, u2, w)) by {
        reveal(lives_are);
    }
    crate::gone_unasked::lemma_unasked_first(g, cfg, r2, u2, w, j, b.len() as int, x);
    assert(b.take(b.len() as int) =~= b);
}

/// Neither of `gone_lift::lemma_kept_why`'s first two ways out is open to it: the client did not move, and numbers are left.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_not_these(h: Seq<Ev>, cfg: SpecConfig, l: Life, z: Life, g: Seq<Ev>, b: Seq<Act>, a: Seq<Act>)
    requires
        same_life(l, z),
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(a, g.len() as int) && all_within(b, g.len() as int),
        strip(a) == strip(b) && starts(a) && starts(b),
        !asked_ever(g, b),
        !spent(g, cfg, z, a),
    ensures
        !asked_ever(h, b),
        !(spent(h, cfg, l, b) && exists|q: PacketKind| #[trigger] count_of(pkts(h, b), q) >= spent_count(q)),
{
    hide(spent);
    assert(!asked_ever(h, b)) by {
        lemma_folds_then(h, g, cfg, z, b);
    }
    if spent(h, cfg, l, b) && exists|q: PacketKind| #[trigger] count_of(pkts(h, b), q) >= spent_count(q) {
        assert(alike(l, z, b, a)) by {
            reveal(same_life);
        }
        crate::gone_pn::lemma_rest_is_spent(h, cfg, l, z, b, a);
        lemma_spent_then(h, g, cfg, z, a);
    }
}

/// A close wanted at view `i`, of a connection Closed there, is one that the acts make too late or not needed.
#[verifier::spinoff_prover]
proof fn lemma_ended_case(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, c: ConnId, j: int, x: Addr,
    s: int)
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
            &&& g.is_prefix_of(h) && g == h.take(g.len() as int) && g.len() <= h.len()
            &&& strip(a) == strip(b) && starts(a) && starts(b)
            &&& all_within(a, g.len() as int) && all_within(b, g.len() as int)
            &&& a.is_prefix_of(ms[j].acts)
            &&& closed_by_us(g, a) is None
            &&& stayed_till(h, ms[j], a, g.len() as int, x)
            &&& spoke_last(a, s) && unended_upto(g, cfg, ms[j], a, s)
            &&& must_close(g, cfg, ms[j], a)
            &&& !spent(g, cfg, ms[j], a)
        }),
    ensures
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            end_at(g, cfg, ms[j], a, false) matches Some(t) && t <= time_of(g, a)
        }),
{
    hide(server_ok_run);
    let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
    let (z, b) = (ms[j], led_of(run, units, i).0.ls[j].acts);
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    assert(run_told(h, cfg, run, units, ls)) by {
        reveal(run_told);
    }
    lemma_run_len(h, cfg, run, units);
    let m = lemma_ends_unit(h, cfg, run, units, i, c);
    let v = lemma_spoke_blind(b, a, s);
    if !run[m].slots.contains_key(c) {
        lemma_born_mute(h, cfg, run, units, m, i, c, v);
    }
    assert(last_word(b, v, led_of(run, units, m).0.ls[j].acts.len()));
    assert(quiet_after(a, s));
    lemma_earlier_over(h, cfg, run, units, ls, ms, i, m, c, v, j, x, s);
}

} // verus!
