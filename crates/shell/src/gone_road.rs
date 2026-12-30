//! `master::gone_ok` of a connection whose client may have moved (row e5-deadlines, docs/areas/cl-gonemoved.md): the timer's, the stop's
//! our close's and the held close's arms, over the road premise (`gone_closed::stays`: from the act on, the connection is on one path and forgets it not)
//! in place of one address. The views' facts are those of `gone_paths` (`rtts_told`, `ends_road`, and of a client that moved
//! `never_held`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::gone::*;
use crate::gone_closed::stays;
use crate::gone_first::took_far;
use crate::gone_held::{held_close_at, lemma_held_time, lemma_held_unsaid, lemma_held_waited, lemma_quiet_after, lemma_unfit, lemma_why_closed};
use crate::gone_idle::{clocked, lemma_mute_after, lemma_mute_past, lemma_timer_acts};
use crate::gone_kept::*;
use crate::gone_first::took_or_why;
use crate::gone_paths_took::cuts_told;
use crate::gone_paths::{ends_road, lemma_paths_else, lemma_paths_kept, lemma_timer_due, never_held, rtts_at, rtts_told};
use crate::gone_stop::{closed_by_stop, lemma_part_after, lemma_stop_cases, lemma_took_blind, stop_close_at};
use crate::gone_lift::kept_or_why;
use crate::blind_gone::lemma_rest_last;
use crate::gone_pn::{gone_else_dry, unretired};
use crate::gone_told::*;
use crate::wrote::lemma_led_heard;
use quic::payload::PacketKind;
use quic::api_spec::numbered::spent_count;
use crate::gone_waited::{lemma_timer_now, lemma_waited_on};
use crate::home_rtt::tps_as;
use crate::lives::*;
use crate::master::*;
use crate::resting::lemma_tps_back;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_budget_at;
use quic::conn::CLOSE_DATAGRAM_MAX;
use quic::amp::lacks_room;
use quic::api_spec::path_heard::tr;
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

/// Where the timer arm's `timed_slot` comes from, whatever addresses the client used: of a life never found holding its close back and
/// whose slot no retirement left without an ID, whose acts give no other reason for its end, a timer ran out.
#[verifier::spinoff_prover]
pub proof fn lemma_road_timed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, j: int) -> (r: (int, ConnId))
    requires
        run_told(h, cfg, run, units, ts),
        one_clock(h),
        ts == led_of(run, units, units.len() as int).0.ls,
        0 <= j < ts.len(),
        ts[j].acts.len() > 0 && ts[j].acts.last() is Gone,
        never_held(run, units, j),
        forall|c: ConnId, i: int| 0 <= i < units.len() && led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j
            ==> #[trigger] unretired(run, c, i),
    ensures
        0 <= r.0 < units.len(),
        led_of(run, units, r.0).0.who.contains_key(r.1) && led_of(run, units, r.0).0.who[r.1] == j,
        led_of(run, units, r.0).0.ls[j].acts == ts[j].acts.drop_last(),
        !gone_else_dry(h, cfg, ts[j], ts[j].acts.drop_last(), ts[j].acts.last()->Gone_at) && !spent(h, cfg, ts[j], ts[j].acts.drop_last())
            && !failed_shut(h, cfg, ts[j], ts[j].acts.drop_last()) ==> exists|m: int| #[trigger] timed_slot(run, units, m, r.0, r.1),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
    }
    let n = units.len() as int;
    let (i, c) = lemma_gone_unit(h, cfg, run, units, n, j);
    lemma_led_heard(h, cfg, run, units, i);
    assert(unretired(run, c, i));
    crate::gone_pn::lemma_how_unheld(h, cfg, run, units, ts, i, c);
    assert(ts[j].acts.drop_last() =~= led_of(run, units, i).0.ls[j].acts);
    (i, c)
}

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

/// The unit, view and slot of the timer that closed it, the life's at both.
#[verifier::spinoff_prover]
proof fn lemma_road_timer_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, j: int) -> (r: (int, int, ConnId))
    requires
        run_told(h, cfg, run, units, ts),
        one_clock(h),
        ts == led_of(run, units, units.len() as int).0.ls,
        0 <= j < ts.len(),
        ts[j].acts.len() > 0 && ts[j].acts.last() is Gone,
        never_held(run, units, j),
        forall|c: ConnId, i: int| 0 <= i < units.len() && led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j
            ==> #[trigger] unretired(run, c, i),
        !gone_else_dry(h, cfg, ts[j], ts[j].acts.drop_last(), ts[j].acts.last()->Gone_at),
        !spent(h, cfg, ts[j], ts[j].acts.drop_last()),
        !failed_shut(h, cfg, ts[j], ts[j].acts.drop_last()),
    ensures
        0 <= r.1 < units.len(),
        timed_slot(run, units, r.0, r.1, r.2),
        led_of(run, units, r.1).0.who.contains_key(r.2) && led_of(run, units, r.1).0.who[r.2] == j,
        led_of(run, units, r.1).0.ls[j].acts == ts[j].acts.drop_last(),
        led_of(run, units, r.0).0.who.contains_key(r.2) && led_of(run, units, r.0).0.who[r.2] == j,
{
    let (i, c) = lemma_road_timed(h, cfg, run, units, ts, j);
    let m = choose|m: int| #[trigger] timed_slot(run, units, m, i, c);
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    assert(crate::gone::stays(run, c, m, i));
    crate::gone_told::lemma_who_back(h, cfg, run, units, m, i, c);
    (m, i, c)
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

// =====================================================================================================================
// The close held back
// =====================================================================================================================

/// `gone_held::lemma_held_ok` by what `gone_paths_took::lemma_held_one` leaves of the packet, in place of `took_whole`.
#[verifier::spinoff_prover]
proof fn lemma_road_held_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: int)
    requires
        one_clock(h),
        clocked(h, l),
        l.acts.len() > 0 && l.acts.last() is Gone,
        stays(h, cfg, l, l.acts.drop_last(), s + 1),
        took_or_why(h, cfg, l, l.acts.drop_last(), s) || kept_or_why(h, cfg, l, l.acts.drop_last()),
        held_close_at(h, cfg, l, l.acts.drop_last(), l.acts.last()->Gone_at, s),
        !spent(h, cfg, l, l.acts.drop_last()),
        forall|k: PacketKind| #[trigger] count_of(pkts(h, l.acts.drop_last()), k) < spent_count(k),
        last_tick(l.acts.drop_last()) matches Some(t) && !close_fits(h, cfg, l, l.acts.drop_last(), t as nat, current_path(h, cfg, l, l.acts.drop_last())),
    ensures
        gone_ok(h, cfg, l, l.acts.drop_last()),
{
    let a = l.acts.drop_last();
    assert(took_last(a, s));
    assert(!asked_ever(h, a));
    lemma_quiet_after(a, s);
    if exists|n: int| #[trigger] waited_at(h, cfg, l, a, n) {
        let n = choose|n: int| #[trigger] waited_at(h, cfg, l, a, n);
        lemma_held_waited(h, cfg, l, s, n);
    } else {
        if !lasted_for(h, cfg, l, a, s + 1) {
            let n = choose|n: int| #[trigger] lasted_at(h, cfg, l, a, n);
            assert(0 <= n <= a.len() && !works_on(a, n));
            assert(s < n);
            lemma_held_time(h, cfg, l, s, n);
        }
        lemma_held_unsaid(h, cfg, l, s);
    }
}

/// A slot found holding its close back on its first path has no room on it.
proof fn lemma_road_lacks(run: Seq<SpecServer>, units: Seq<Unit>, p: int, c: ConnId)
    requires
        holds_back(run[p], units[p], c),
        quic::api::conn::conn_inv(run[p].slots[c].q.h3s.conn),
        run[p].slots[c].q.h3s.conn.paths.paths.active_spec() == 0,
    ensures
        lacks_room(tr(run[p].slots[c].q.h3s.conn.paths.paths, 0), CLOSE_DATAGRAM_MAX as nat),
{
    let v = run[p].slots[c].q.h3s.conn;
    let g = v.paths.paths;
    quic::api_spec::conn_paths::lemma_conn_paths(v);
    assert(g.wf());
    g.lemma_wf();
    assert(g.has(g.active_spec()));
    lemma_unfold_v_budget_at(v, g.active_spec());
    assert(g.ever(0));
    g.lemma_lacks_room(0, CLOSE_DATAGRAM_MAX as nat);
}

/// At the view `p` that found the close held back, on the connection's first path: that path has no room.
#[verifier::spinoff_prover]
proof fn lemma_road_room(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, p: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= p < units.len(),
        run[p].slots.contains_key(c),
        holds_back(run[p], units[p], c),
        run[p].slots[c].q.h3s.conn.paths.paths.active_spec() == 0,
    ensures
        lacks_room(tr(run[p].slots[c].q.h3s.conn.paths.paths, 0), CLOSE_DATAGRAM_MAX as nat),
{
    let v = run[p].slots[c].q.h3s.conn;
    assert(unit_ok(run[p], units[p], run[p + 1]));
    assert(quic::api::conn::conn_inv(v)) by {
        reveal(crate::settled::clocked_ok);
        reveal(crate::dropped::slots_sound);
        reveal(crate::dropped::slot_sound);
    }
    lemma_road_lacks(run, units, p, c);
}

/// ... and its address is that of the life's first datagram. Once the handshake is complete the premise names the path.
#[verifier::spinoff_prover]
proof fn lemma_road_found(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, j: int, p: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ts),
        ts == led_of(run, units, units.len() as int).0.ls,
        0 <= j < ts.len(),
        0 <= p < units.len(),
        holds_back(run[p], units[p], c),
        run[p].slots.contains_key(c),
        led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j,
        run[p].slots[c].q.h3s.conn.live.complete ==> run[p].slots[c].q.h3s.conn.paths.paths.active_spec() == 0,
    ensures
        run[p].slots[c].addrs.contains_key(0) && run[p].slots[c].addrs[0] == ev_peer(h[born(ts[j])]),
        run[p].slots[c].q.h3s.conn.paths.paths.active_spec() == 0,
{
    hide(server_ok_run);
    hide(run_ok);
    if !run[p].slots[c].q.h3s.conn.live.complete {
        assert(units[p] is Observe && units[p]->e is Clock) by {
            reveal(holds_back);
        }
        crate::gone_paths::lemma_first_active(h, cfg, run, units, p, c);
    }
    crate::amps_named::lemma_slot_home(h, cfg, run, units, ts, p, j, c);
    assert(run[p].slots[c].addrs.contains_key(0) && run[p].slots[c].addrs[0] == ev_peer(h[born(ts[j])])) by {
        reveal(crate::amps_named::home_is);
    }
}

/// The view that found the close held back: the slot is the life's, it has no room, and it goes where the life's first datagram came from.
proof fn lemma_road_view(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, l: Life, j: int, i: int, c: ConnId) -> (p: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ts),
        ts == led_of(run, units, units.len() as int).0.ls,
        0 <= j < ts.len(),
        same_life(ts[j], l),
        ticks_ok(h, ts[j]),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        held_since(run, units, i, c),
        forall|p: int| 0 <= p < i && #[trigger] holds_back(run[p], units[p], c) && led_of(run, units, p).0.who.contains_key(c)
            && led_of(run, units, p).0.who[c] == j && run[p].slots[c].q.h3s.conn.live.complete
            ==> run[p].slots[c].q.h3s.conn.paths.paths.active_spec() == 0,
    ensures
        0 <= p < i,
        crate::gone::stays(run, c, p, i),
        holds_back(run[p], units[p], c),
        run[p].slots.contains_key(c),
        run[p].slots[c].addrs.contains_key(0) && run[p].slots[c].addrs[0] == ev_peer(h[born(l)]),
        lacks_room(tr(run[p].slots[c].q.h3s.conn.paths.paths, 0), CLOSE_DATAGRAM_MAX as nat),
{
    let p = choose|p: int| 0 <= p < i && crate::gone::stays(run, c, p, i) && #[trigger] holds_back(run[p], units[p], c);
    crate::resting::lemma_run_len(h, cfg, run, units);
    assert(run[p].slots.contains_key(c) && led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j
        && j < led_of(run, units, p).0.ls.len()) by {
        crate::gone_told::lemma_who_back(h, cfg, run, units, p, i, c);
        lemma_led_heard(h, cfg, run, units, p);
        reveal(world_ok);
    }
    lemma_road_found(h, cfg, run, units, ts, j, p, c);
    lemma_road_room(h, cfg, run, units, p, c);
    assert(born(ts[j]) == born(l)) by {
        crate::gone_held::lemma_same_born(ts[j], l);
    }
    p
}

/// The slot was found holding the close back, on its first path: `gone_held::lemma_held_back`, however the client moved.
#[verifier::spinoff_prover]
proof fn lemma_road_held_back(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, i: int, c: ConnId, s: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ts),
        ts == led_of(run, units, units.len() as int).0.ls,
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ts.len(),
        ticks_ok(h, ts[j]),
        same_life(ts[j], ls[j]),
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        one_clock(h),
        clocked(h, ls[j]),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        took_or_why(h, cfg, ls[j], ls[j].acts.drop_last(), s) || kept_or_why(h, cfg, ls[j], ls[j].acts.drop_last()),
        held_close_at(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at, s),
        forall|k: PacketKind| #[trigger] count_of(pkts(h, ls[j].acts.drop_last()), k) < spent_count(k),
        !spent(h, cfg, ls[j], ls[j].acts.drop_last()),
        stays(h, cfg, ls[j], ls[j].acts.drop_last(), s + 1),
        current_path(h, cfg, ls[j], ls[j].acts.drop_last()) == ev_peer(h[born(ls[j])]),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        strip(ls[j].acts.drop_last()) == strip(led_of(run, units, i).0.ls[j].acts),
        held_since(run, units, i, c),
        // the views that found it held back: on the first path
        forall|p: int| 0 <= p < i && #[trigger] holds_back(run[p], units[p], c) && led_of(run, units, p).0.who.contains_key(c)
            && led_of(run, units, p).0.who[c] == j && run[p].slots[c].q.h3s.conn.live.complete
            ==> run[p].slots[c].q.h3s.conn.paths.paths.active_spec() == 0,
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    let l = ls[j];
    let a = l.acts.drop_last();
    assert(took_last(a, s));
    let x = current_path(h, cfg, l, a);
    let p = lemma_road_view(h, cfg, run, units, ts, l, j, i, c);
    lemma_unfit(h, cfg, run, units, ts, ls, p, i, c, j, x, s);
    lemma_road_held_ok(h, cfg, l, s);
}

/// What a close held back after a packet leaves, whatever addresses the client used and whatever the packet asked
/// (`gone_paths_took::lemma_held_one`).
#[verifier::spinoff_prover]
proof fn lemma_road_held_why(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, i: int, c: ConnId, s: int)
    requires
        run_told(h, cfg, run, units, ts),
        tps_as(led_of(run, units, units.len() as int).0, ts),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ts.len() && j < ls.len(),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        ts[j].acts.len() > 0 && ts[j].acts.last() is Gone && ts[j].acts.drop_last() == led_of(run, units, i).0.ls[j].acts,
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        ls[j].acts.len() > 0,
        strip(ls[j].acts) == strip(ts[j].acts) && strip(ls[j].acts.drop_last()) == strip(ts[j].acts.drop_last()),
        starts(ts[j].acts.drop_last()) && starts(ls[j].acts.drop_last()),
        took_last(ls[j].acts.drop_last(), s),
        forall|w: int| s < w < ls[j].acts.drop_last().len() ==> !((#[trigger] ls[j].acts.drop_last()[w]) is Sent),
        rtts_told(h, cfg, ls, run, units),
        ends_road(h, cfg, ls, run, units),
        cuts_told(h, cfg, ls, run, units),
        held_since(run, units, i, c),
    ensures
        took_or_why(h, cfg, ls[j], ls[j].acts.drop_last(), s) || kept_or_why(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    let p = choose|p: int| 0 <= p < i && crate::gone::stays(run, c, p, i) && #[trigger] holds_back(run[p], units[p], c);
    assert(run[p].slots.contains_key(c));
    assert(run[p].slots[c].q.h3s.conn.v_phase_spec() is Closing) by {
        reveal(holds_back);
    }
    crate::gone_paths_took::lemma_held_one(h, cfg, run, units, ts, ls, p, i, c, j, ts[j].acts, ls[j].acts, s);
}

/// The held arm where a timer closed it instead.
#[verifier::spinoff_prover]
proof fn lemma_road_held_timed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, i: int, c: ConnId, j: int)
    requires
        run_told(h, cfg, run, units, ts),
        one_clock(h),
        0 <= i < units.len(),
        exists|m: int| #[trigger] timed_slot(run, units, m, i, c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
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
        forall|m: int, c: ConnId| 0 <= m < units.len() && led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j
            ==> stays(h, cfg, ls[j], ls[j].acts.drop_last(), #[trigger] whole_of(run, units, m)[led_of(run, units, m).0.who[c]].len() as int),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    let m = choose|m: int| #[trigger] timed_slot(run, units, m, i, c);
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    let (b, l) = (ts[j], ls[j]);
    let a = l.acts.drop_last();
    lemma_timer_now(h, cfg, run, units, ts, m, i, c);
    crate::gone_waited::lemma_timer_acts(h, cfg, run, units, m, i, c, b.acts, l.acts);
    assert(stays(h, cfg, l, a, whole_of(run, units, m)[j].len() as int));
    lemma_road_timer(h, cfg, run, units, ts, ls, m, i, c, j);
}

/// The unit, view and slot of a life whose close was held back after act `s`, and why the view's slot is Closed.
#[verifier::spinoff_prover]
proof fn lemma_road_held_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, l: Life, j: int, s: int) -> (r: (int, ConnId))
    requires
        run_told(h, cfg, run, units, ts),
        one_clock(h),
        ts == led_of(run, units, units.len() as int).0.ls,
        0 <= j < ts.len(),
        same_life(ts[j], l),
        life_timed(h, ts[j]),
        life_timed(h, l),
        l.acts.len() > 0 && l.acts.last() is Gone,
        held_close_at(h, cfg, l, l.acts.drop_last(), l.acts.last()->Gone_at, s),
    ensures
        0 <= r.0 < units.len(),
        led_of(run, units, r.0).0.who.contains_key(r.1) && led_of(run, units, r.0).0.who[r.1] == j,
        run[r.0].slots.contains_key(r.1),
        run[r.0].slots[r.1].q.h3s.conn.v_phase_spec() is Closed,
        ts[j].acts.len() > 0 && ts[j].acts.last() is Gone && ts[j].acts.drop_last() == led_of(run, units, r.0).0.ls[j].acts,
        strip(l.acts) == strip(ts[j].acts) && strip(l.acts.drop_last()) == strip(ts[j].acts.drop_last()),
        starts(ts[j].acts.drop_last()) && starts(l.acts.drop_last()),
        took_last(l.acts.drop_last(), s),
        forall|w: int| s < w < l.acts.drop_last().len() ==> !((#[trigger] l.acts.drop_last()[w]) is Sent),
        held_since(run, units, r.0, r.1) || exists|m: int| #[trigger] timed_slot(run, units, m, r.0, r.1),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ts)) by {
        reveal(run_told);
    }
    let n = units.len() as int;
    let b = ts[j];
    let (a, at) = (l.acts.drop_last(), l.acts.last()->Gone_at);
    lemma_rest_last(b, l);
    let (i, c) = lemma_gone_unit(h, cfg, run, units, n, j);
    assert(b.acts.drop_last() =~= led_of(run, units, i).0.ls[j].acts);
    assert(strip(l.acts) == strip(b.acts)) by {
        reveal(same_life);
    }
    let a0 = led_of(run, units, i).0.ls[j].acts;
    assert(at == run[i].hist.len() as int);
    assert(strip(a) == strip(a0) && starts(a) && starts(a0));
    assert(took_last(a, s) && !end_told(h, a, at) && !asked_ever(h, a) && time_of(h, a) < u64::MAX);
    assert(j < led_of(run, units, i).0.ls.len()) by {
        lemma_led_heard(h, cfg, run, units, i);
        reveal(world_ok);
    }
    lemma_why_closed(h, cfg, run, units, ts, i, c, j, a);
    (i, c)
}

/// `gone_held::lemma_gone_held`, whatever addresses the client used, of a close held back on the connection's first path, after a packet
/// that does not have us retire IDs.
#[verifier::spinoff_prover]
pub proof fn lemma_road_held(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int)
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
        ticks_ok(h, ts[j]),
        one_clock(h),
        clocked(h, ls[j]),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        !spent(h, cfg, ls[j], ls[j].acts.drop_last()),
        forall|k: PacketKind| #[trigger] count_of(pkts(h, ls[j].acts.drop_last()), k) < spent_count(k),
        crate::gone_held::closed_held(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at),
        cuts_told(h, cfg, ls, run, units),
        rtts_told(h, cfg, ls, run, units),
        ends_road(h, cfg, ls, run, units),
        // the road: from the packet, or the timer's unit, on; and the close was held back on the first path
        forall|s: int| #[trigger] held_close_at(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at, s) ==> {
            &&& stays(h, cfg, ls[j], ls[j].acts.drop_last(), s + 1)
            &&& current_path(h, cfg, ls[j], ls[j].acts.drop_last()) == ev_peer(h[born(ls[j])])
        },
        forall|m: int, c: ConnId| 0 <= m < units.len() && led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j
            ==> stays(h, cfg, ls[j], ls[j].acts.drop_last(), #[trigger] whole_of(run, units, m)[led_of(run, units, m).0.who[c]].len() as int),
        forall|p: int, c: ConnId| 0 <= p < units.len() && #[trigger] holds_back(run[p], units[p], c) && led_of(run, units, p).0.who.contains_key(c)
            && led_of(run, units, p).0.who[c] == j && run[p].slots[c].q.h3s.conn.live.complete
            ==> run[p].slots[c].q.h3s.conn.paths.paths.active_spec() == 0,
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    hide(server_ok_run);
    let l = ls[j];
    let s = choose|s: int| #[trigger] held_close_at(h, cfg, l, l.acts.drop_last(), l.acts.last()->Gone_at, s);
    let (i, c) = lemma_road_held_at(h, cfg, run, units, ts, l, j, s);
    if held_since(run, units, i, c) {
        lemma_road_held_why(h, cfg, run, units, ts, ls, j, i, c, s);
        assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ts)) by {
            reveal(run_told);
        }
        lemma_road_held_back(h, cfg, run, units, ts, ls, j, i, c, s);
    } else {
        lemma_road_held_timed(h, cfg, run, units, ts, ls, i, c, j);
    }
}

} // verus!
