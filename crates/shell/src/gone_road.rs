//! `master::gone_ok` of a connection whose client may have moved (row e5-deadlines, docs/areas/cl-gonemoved.md): the timer's, the stop's
//! and our close's arms, over the road premise (`gone_closed::stays`: from the act on, the connection is on one path and forgets it not)
//! in place of one address. The views' facts are those of `gone_paths` (`rtts_told`, `ends_road`, and of a client that moved
//! `never_held`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::gone::*;
use crate::gone_closed::stays;
use crate::gone_idle::{clocked, lemma_mute_after, lemma_mute_past, lemma_timer_acts};
use crate::gone_kept::*;
use crate::gone_paths::{ends_road, lemma_paths_else, lemma_paths_kept, lemma_timer_due, never_held, rtts_at, rtts_told};
use crate::gone_stop::{closed_by_stop, lemma_part_after, lemma_stop_cases, lemma_took_blind, stop_close_at};
use crate::gone_lift::kept_or_why;
use crate::blind_gone::lemma_rest_last;
use crate::gone_told::*;
use crate::gone_waited::{lemma_timer_now, lemma_waited_on};
use crate::home_rtt::tps_as;
use crate::lives::*;
use crate::master::*;
use crate::resting::lemma_tps_back;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
use quic::route::ConnId;

verus! {

// =====================================================================================================================
// What the views tell
// =====================================================================================================================

/// The walk's round trips at each view (`paths_run::lemma_paths_views`) are what the arms ask (`gone_paths::rtts_told`).
#[verifier::spinoff_prover]
pub proof fn lemma_views_rtts(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        forall|k: int, c: ConnId| 0 <= k <= units.len() && #[trigger] crate::paths_run::open_led(run, units, k, c) ==> crate::paths_run::view_told(
            h,
            cfg,
            ls,
            run,
            units,
            k,
            c,
        ),
    ensures
        rtts_told(h, cfg, ls, run, units),
{
    reveal(rtts_told);
    assert forall|k: int, c: ConnId| 0 <= k < units.len() && #[trigger] crate::gone_paths::open_one(run, units, k, c) implies rtts_at(
        h,
        cfg,
        ls,
        run,
        units,
        k,
        c,
    ) by {
        assert(crate::paths_run::open_led(run, units, k, c));
        reveal(crate::paths_run::view_told);
        reveal(crate::paths_run::rtt_view);
        reveal(crate::paths_run::rtt_told);
        reveal(rtts_at);
    }
}

// =====================================================================================================================
// A timer that ran out
// =====================================================================================================================

/// The wait that had run out at the timer's unit `m`, said of the whole acts, however often the client moved.
#[verifier::spinoff_prover]
proof fn lemma_road_waited(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, m: int, i: int, c: ConnId,
    j: int)
    requires
        run_told(h, cfg, run, units, ts),
        i <= units.len(),
        timed_slot(run, units, m, i, c),
        led_of(run, units, i).0.who[c] == j,
        ts == led_of(run, units, units.len() as int).0.ls,
        0 <= j < ts.len() && j < ls.len(),
        ts[j].acts.len() > 0 && ts[j].acts.last() is Gone && ts[j].acts.drop_last() == led_of(run, units, i).0.ls[j].acts,
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        strip(ls[j].acts) == strip(ts[j].acts) && strip(ls[j].acts.drop_last()) == strip(ts[j].acts.drop_last()),
        starts(ts[j].acts.drop_last()) && starts(ls[j].acts.drop_last()),
        tps_as(led_of(run, units, units.len() as int).0, ts),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        rtts_told(h, cfg, ls, run, units),
        ends_road(h, cfg, ls, run, units),
    ensures
        ({
            let (g, f) = (ls[j].acts.drop_last(), whole_of(run, units, m)[j]);
            &&& 0 < f.len() < ls[j].acts.len()
            &&& waited_at(h, cfg, ls[j], g, f.len() as int)
            &&& forall|v: int| f.len() <= v < g.len() ==> !live_act(#[trigger] g[v]) && !(g[v] is Tls)
        }),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ts)) by {
        reveal(run_told);
    }
    let n = units.len() as int;
    let (b, g) = (ts[j].acts, ls[j].acts);
    lemma_timer_now(h, cfg, run, units, ts, m, i, c);
    crate::gone_waited::lemma_timer_acts(h, cfg, run, units, m, i, c, b, g);
    let f = whole_of(run, units, m)[j];
    lemma_tps_back(h, cfg, run, units, ts, m, n);
    lemma_tps_back(h, cfg, run, units, ls, m, n);
    lemma_timer_due(h, cfg, run, units, ts, ls, m, i, c, j);
    lemma_waited_on(h, cfg, ls[j], f, g.drop_last());
    // no packet was taken and TLS was not called since
    lemma_timer_acts(h, cfg, run, units, m, i, c);
    lemma_mute_after(h, cfg, run, units, ts, m, i, c);
    let a0 = led_of(run, units, m).0.ls[j].acts;
    lemma_strip_len(f);
    lemma_strip_len(a0);
    crate::gone_waited::lemma_before_gone(a0, b, f, g);
    lemma_mute_past(ts[j], a0, f, g.drop_last());
    assert(!works_on(g.drop_last(), f.len() as int));
    assert forall|v: int| f.len() <= v < g.drop_last().len() implies !live_act(#[trigger] g.drop_last()[v]) && !(g.drop_last()[v] is Tls) by {}
}

/// `gone_ok` of a connection a timer closed, whatever addresses its client used, while it stays on the path it was on when the timer ran.
#[verifier::spinoff_prover]
pub proof fn lemma_road_timer(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, m: int, i: int, c: ConnId,
    j: int)
    requires
        run_told(h, cfg, run, units, ts),
        one_clock(h),
        i <= units.len(),
        timed_slot(run, units, m, i, c),
        led_of(run, units, i).0.who[c] == j,
        ts == led_of(run, units, units.len() as int).0.ls,
        0 <= j < ts.len() && j < ls.len(),
        ts[j].acts.len() > 0 && ts[j].acts.last() is Gone && ts[j].acts.drop_last() == led_of(run, units, i).0.ls[j].acts,
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        clocked(h, ls[j]),
        strip(ls[j].acts) == strip(ts[j].acts) && strip(ls[j].acts.drop_last()) == strip(ts[j].acts.drop_last()),
        starts(ts[j].acts.drop_last()) && starts(ls[j].acts.drop_last()),
        tps_as(led_of(run, units, units.len() as int).0, ts),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        rtts_told(h, cfg, ls, run, units),
        ends_road(h, cfg, ls, run, units),
        stays(h, cfg, ls[j], ls[j].acts.drop_last(), whole_of(run, units, m)[j].len() as int),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    lemma_road_waited(h, cfg, run, units, ts, ls, m, i, c, j);
    let n = whole_of(run, units, m)[j].len() as int;
    crate::gone_closed::lemma_waited_stays(h, cfg, ls[j], n - 1, n);
}

// =====================================================================================================================
// The stop's close, and ours
// =====================================================================================================================

/// `gone_stop::lemma_gone_stop`, whatever addresses the client used.
#[verifier::spinoff_prover]
pub proof fn lemma_road_stop(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int)
    requires
        run_told(h, cfg, run, units, ts),
        ts == led_of(run, units, units.len() as int).0.ls,
        tps_as(led_of(run, units, units.len() as int).0, ts),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ts.len() && j < ls.len(),
        same_life(ts[j], ls[j]),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        one_clock(h),
        clocked(h, ls[j]),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        closed_by_stop(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at),
        rtts_told(h, cfg, ls, run, units),
        ends_road(h, cfg, ls, run, units),
        moved_about(h, ts[j]) ==> never_held(run, units, j),
        forall|s: int| #[trigger] stop_close_at(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at, s) ==> stays(
            h,
            cfg,
            ls[j],
            ls[j].acts.drop_last(),
            s + 1,
        ),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    hide(server_ok_run);
    let n = units.len() as int;
    let (l, z) = (ts[j], ls[j]);
    let (g, at) = (z.acts.drop_last(), z.acts.last()->Gone_at);
    let s = choose|s: int| #[trigger] stop_close_at(h, cfg, z, g, at, s);
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    crate::blind_gone::lemma_rest_last(l, z);
    let (i, c) = lemma_gone_unit(h, cfg, run, units, n, j);
    assert(l.acts.drop_last() =~= led_of(run, units, i).0.ls[j].acts);
    assert(strip(z.acts) == strip(l.acts)) by {
        reveal(same_life);
    }
    let a = l.acts.drop_last();
    let v = lemma_took_blind(a, g, s);
    assert(closed_by_us(h, a) == closed_by_us(h, g)) by {
        crate::gone_stop::lemma_closed_blind(h, a);
        crate::gone_stop::lemma_closed_blind(h, g);
    }
    let m = lemma_ends_unit(h, cfg, run, units, i, c);
    lemma_part_after(h, cfg, run, units, m, i, c, v);
    lemma_paths_else(h, cfg, run, units, ts, ls, m, i, c, v, j, l.acts, z.acts);
    assert(at == run[i].hist.len() as int);
    lemma_stop_cases(h, cfg, z, s);
}

/// `gone_closed::lemma_moved_ours` of a life of the run: `gone_kept` is `gone_paths`'.
#[verifier::spinoff_prover]
pub proof fn lemma_road_ours(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int)
    requires
        run_told(h, cfg, run, units, ts),
        ts == led_of(run, units, units.len() as int).0.ls,
        tps_as(led_of(run, units, units.len() as int).0, ts),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ts.len() && j < ls.len(),
        same_life(ts[j], ls[j]),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        one_clock(h),
        clocked(h, ls[j]),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        crate::gone_closed::closed_by_server(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at),
        rtts_told(h, cfg, ls, run, units),
        ends_road(h, cfg, ls, run, units),
        moved_about(h, ts[j]) ==> never_held(run, units, j),
        forall|s: int| #[trigger] crate::gone_closed::server_close_at(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at, s) ==> stays(
            h,
            cfg,
            ls[j],
            ls[j].acts.drop_last(),
            s + 1,
        ),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    lemma_paths_kept(h, cfg, run, units, ts, ls, j);
    crate::gone_closed::lemma_moved_ours(h, cfg, ls[j]);
}

} // verus!
