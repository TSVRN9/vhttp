//! `master::gone_kept` of the server's own lives (`lemma_lift_kept`): from the unit that ended a connection (gone_kept.rs), its first close
//! (gone_tied.rs), to the unit that dropped its state.
#![allow(unused_imports)]
use crate::gone_pn::numbers_out;
use vstd::prelude::*;

use crate::blind_gone::*;
use crate::client_reset::lemma_view_told;
use crate::exact::*;
use crate::gone::*;
use crate::gone_kept::*;
use crate::gone_tied::*;
use crate::gone_told::*;
use crate::gone_waited::*;
use crate::h3_told::is_said;
use crate::heard::*;
use crate::home::*;
use crate::home_ack::*;
use crate::home_fired::viewed;
use crate::home_rtt::*;
use crate::home_run::*;
use crate::home_unit::*;
use crate::idled::{idled_at, lemma_idled, lemma_sent_now};
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::slept::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::*;
use quic::api_spec::numbered::{spent_all, spent_count};
use quic::datagram::SpecOutDatagram;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

// =====================================================================================================================
// The drop
// =====================================================================================================================

/// Why the connection of slot `c`, that unit `m` ended, is Closed at view `i`: `kept_till` over the acts of its life.
#[verifier::spinoff_prover]
pub proof fn lemma_why_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, i: int, c: ConnId, a: Seq<Act>)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        a == led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts,
        state_told(run[i].hist, run[i].last_now, why_state(run, units, i, c, m, a), run[i].slots[c].q.h3s.conn),
    ensures
        ({
            ||| end_of(run, m, c) <= run[i].last_now
            ||| asked_ever(h, a)
            ||| exists|k: int| #[trigger] timed_slot(run, units, k, i, c)
        }),
{
    let x = why_state(run, units, i, c, m, a);
    lemma_why_till(h, cfg, run, units, ls, i, c, a, x, end_of(run, m, c));
}

/// ... for any time `d` it was kept until.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_why_till(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, c: ConnId, a: Seq<Act>, x: Else, d: int)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        a == led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts,
        state_told(run[i].hist, run[i].last_now, x, run[i].slots[c].q.h3s.conn),
        x.till == Some(d),
        x.timed ==> exists|k: int| 0 <= k < i && stays(run, c, k, i) && #[trigger] times_out(run[k], units[k], run[k + 1], c),
    ensures
        ({
            ||| d <= run[i].last_now
            ||| asked_ever(h, a)
            ||| exists|k: int| #[trigger] timed_slot(run, units, k, i, c)
        }),
{
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
    }
    let q = run[i].slots[c].q.h3s.conn;
    assert(kept_till(run[i].hist, run[i].last_now, x, q, d)) by {
        reveal(state_told);
    }
    crate::taken::lemma_prefix(h, cfg, run, units, i);
    crate::master_proof::lemma_clock_low(h, cfg, run, units, i);
    lemma_who_back(h, cfg, run, units, i, i, c);
    lemma_view_told(h, cfg, run, units, i, c);
    lemma_logs_as(h, run[i], led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]], run[i].slots[c].q);
    if x.timed {
        let k = choose|k: int| 0 <= k < i && stays(run, c, k, i) && #[trigger] times_out(run[k], units[k], run[k + 1], c);
        if !timed_slot(run, units, k, i, c) {
            lemma_ever_told(h, cfg, run, units, ls, k, i, c);
        }
    }
}

/// What the connection is kept with: a reset that ended it made it drain from open. (One that reached it while it was closing did not:
/// what it is kept until was set by its own close, and is told of it as of any that closed.)
pub open spec fn why_state(run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, m: int, a: Seq<Act>) -> Else {
    let x = since_to(run, units, i, c, Some(end_of(run, m, c)), None);
    if was_reset(a) && run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Draining {
        drained(x)
    } else {
        x
    }
}

/// The state that unit `m` left is told so at view `i`.
pub proof fn lemma_why_state(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, a: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        run[i].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c),
        a == led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts,
        state_told(run[i].hist, run[i].last_now, since_to(run, units, i, c, Some(end_of(run, m, c)), None), run[i].slots[c].q.h3s.conn),
        run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Draining ==> state_told(run[i].hist, run[i].last_now,
            drained(since_to(run, units, i, c, Some(end_of(run, m, c)), None)), run[i].slots[c].q.h3s.conn),
    ensures
        state_told(run[i].hist, run[i].last_now, why_state(run, units, i, c, m, a), run[i].slots[c].q.h3s.conn),
{
}

/// One its numbers closed at once: its acts, and any that differ from them only by loss recovery's, have that many packets.
#[verifier::spinoff_prover]
pub proof fn lemma_dry_why(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, i: int, c: ConnId, a: Seq<Act>)
    requires
        one_clock(h),
        run_told(h, cfg, run, units, ls),
        i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        !times_out(run[m], units[m], run[m + 1], c),
        !(quictls::resets::last_retires(run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn) && quic::conn::conn_two_paths(run[m + 1].slots[c].q.h3s.conn)),
        a == led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts,
    ensures
        spent(h, cfg, ls[led_of(run, units, i).0.who[c]], a) && exists|k: PacketKind| #[trigger] count_of(pkts(h, a), k) >= spent_count(k),
{
    assert(stays(run, c, m, i));
    crate::gone_pn::lemma_dry_ender(h, cfg, run, units, ls, m, i, c);
}

/// ... where its numbers did not close it at once.
#[verifier::spinoff_prover]
proof fn lemma_kept_why_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, i: int, c: ConnId, v: int, a: Seq<Act>)
    requires
        run_told(h, cfg, run, units, ls),
        i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        a == led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts,
        last_word(a, v, led_of(run, units, m).0.ls[led_of(run, units, i).0.who[c]].acts.len()),
        run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Closed ==> times_out(run[m], units[m], run[m + 1], c),
    ensures
        ({
            ||| end_of(run, m, c) <= run[i].last_now
            ||| asked_ever(h, a)
            ||| exists|k: int| #[trigger] timed_slot(run, units, k, i, c)
        }),
{
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
    }
    lemma_kept_view(h, cfg, run, units, m, i, c, v);
    lemma_who_back(h, cfg, run, units, i, i, c);
    lemma_why_state(h, cfg, run, units, m, i, c, a);
    lemma_why_told(h, cfg, run, units, ls, m, i, c, a);
}

/// ... that ended for nothing it heard.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_kept_why(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, i: int, c: ConnId, v: int, a: Seq<Act>)
    requires
        one_clock(h),
        run_told(h, cfg, run, units, ls),
        i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        a == led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts,
        last_word(a, v, led_of(run, units, m).0.ls[led_of(run, units, i).0.who[c]].acts.len()),
    ensures
        ({
            ||| end_of(run, m, c) <= run[i].last_now
            ||| spent(h, cfg, ls[led_of(run, units, i).0.who[c]], a) && exists|k: PacketKind| #[trigger] count_of(pkts(h, a), k) >= spent_count(k)
            ||| asked_ever(h, a)
            ||| exists|k: int| #[trigger] timed_slot(run, units, k, i, c)
        }),
{
    if run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Closed && !times_out(run[m], units[m], run[m + 1], c) {
        assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
            reveal(run_told);
        }
        crate::gone_kept::lemma_ender_unretired(h, cfg, run, units, m, i, c, v);
        lemma_dry_why(h, cfg, run, units, ls, m, i, c, a);
    } else {
        lemma_kept_why_told(h, cfg, run, units, ls, m, i, c, v, a);
    }
}

/// Those of them that are of the acts are of the whole acts too.
pub proof fn lemma_why_blind(h: Seq<Ev>, a: Seq<Act>, g: Seq<Act>, at: int)
    requires
        strip(a) == strip(g),
        starts(a) && starts(g),
    ensures
        token_came(h, a, at) ==> token_came(h, g, at),
        asked_ever(h, a) ==> asked_ever(h, g),
        pkts(h, a) == pkts(h, g),
        time_of(h, a) == time_of(h, g),
        was_reset(a) == was_reset(g),
{
    lemma_blind(h, a);
    lemma_blind(h, g);
    crate::gone_told::lemma_token_blind(h, a, g, at);
    lemma_strip_reset(a);
    lemma_strip_reset(g);
}

/// Loss recovery's acts are no reset.
pub(crate) proof fn lemma_strip_reset(a: Seq<Act>)
    ensures
        was_reset(strip(a)) == was_reset(a),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        lemma_strip_reset(b);
        assert(was_reset(a) == (was_reset(b) || a.last() is Reset)) by {
            if was_reset(a) {
                let i = choose|i: int| 0 <= i < a.len() && #[trigger] a[i] is Reset;
                if i < b.len() {
                    assert(b[i] is Reset);
                }
            }
            if was_reset(b) {
                let i = choose|i: int| 0 <= i < b.len() && #[trigger] b[i] is Reset;
                assert(a[i] is Reset);
            }
            if a.last() is Reset {
                assert(a[a.len() - 1] is Reset);
            }
        }
        if !is_rec(a.last()) {
            let (s, t) = (strip(b), strip(b).push(blank(a.last())));
            assert(was_reset(t) == (was_reset(s) || blank(a.last()) is Reset)) by {
                if was_reset(t) {
                    let i = choose|i: int| 0 <= i < t.len() && #[trigger] t[i] is Reset;
                    if i < s.len() {
                        assert(s[i] is Reset);
                    }
                }
                if was_reset(s) {
                    let i = choose|i: int| 0 <= i < s.len() && #[trigger] s[i] is Reset;
                    assert(t[i] is Reset);
                }
                if blank(a.last()) is Reset {
                    assert(t[s.len() as int] is Reset);
                }
            }
        }
    }
}

/// The whole acts of the life at view `m`, where its connection was not open: the first of `g`, all but the last of its acts, and the rest are
/// no open connection's.
proof fn lemma_shut_acts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, j: int, b: Seq<Act>, g: Seq<Act>, f: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m <= i <= units.len(),
        stays(run, c, m, i),
        !(run[m].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m).0.who[c] == j,
        b.len() > 0 && b.last() is Gone && b.drop_last() == led_of(run, units, i).0.ls[j].acts,
        g == whole_of(run, units, units.len() as int)[j],
        strip(g) == strip(b) && strip(g.drop_last()) == strip(b.drop_last()),
        f == whole_of(run, units, m)[j],
    ensures
        f.len() < g.len(),
        g.drop_last().take(f.len() as int) == f,
        !works_on(g.drop_last(), f.len() as int),
        led_of(run, units, m).0.ls[j].acts.len() <= b.len() - 1,
        strip(b.drop_last().take(led_of(run, units, m).0.ls[j].acts.len() as int)) == strip(f),
{
    let n = units.len() as int;
    let (a0, a) = (led_of(run, units, m).0.ls[j].acts, b.drop_last());
    assert(run[m].slots.contains_key(c));
    lemma_who_back(h, cfg, run, units, m, m, c);
    lemma_led_heard(h, cfg, run, units, m);
    lemma_shut_alone(run[m], led_of(run, units, m).0, c);
    lemma_quiet_since(h, cfg, run, units, m, i, j);
    assert(a0.is_prefix_of(a) && !works_on(a, a0.len() as int)) by {
        reveal(quiet_since);
    }
    lemma_wholes_upto(h, cfg, run, units, m, m);
    lemma_wholes_upto(h, cfg, run, units, m, n);
    assert(strip(f) == strip(a0) && f.is_prefix_of(g)) by {
        reveal(wholes);
    }
    lemma_before_gone(a0, b, f, g);
    assert(a.take(a0.len() as int) == a0);
    if works_on(g.drop_last(), f.len() as int) {
        lemma_blind_works(a, g.drop_last(), a0.len() as int, f.len() as int);
    }
}

/// The parts of `lasted_at`.
pub(crate) proof fn lemma_lasted(h: Seq<Ev>, cfg: SpecConfig, l: Life, g: Seq<Act>, f: Seq<Act>, now: u64)
    requires
        f.len() <= g.len(),
        g.take(f.len() as int) == f,
        !works_on(g, f.len() as int),
        now >= time_of(h, f) + kept_for(h, cfg, l, f, false),
        time_of(h, g) == now,
        unproved(g) || tied(h, g, f.len() as int, time_of(h, f)),
    ensures
        lasted_at(h, cfg, l, g, f.len() as int),
{
    reveal(tied);
}

/// The tie of the whole acts `e`.
proof fn lemma_whole_tied(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, m: int, i: int, c: ConnId, j: int, a: Seq<Act>, e: Seq<Act>, k: int)
    requires
        run_told(h, cfg, run, units, ts),
        0 <= m <= i <= units.len(),
        stays(run, c, m, i),
        !(run[m].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m).0.who[c] == j,
        a == led_of(run, units, i).0.ls[j].acts,
        strip(a) == strip(e),
        starts(a) && starts(e),
        0 <= k <= e.len(),
        led_of(run, units, m).0.ls[j].acts.len() <= a.len(),
        strip(a.take(led_of(run, units, m).0.ls[j].acts.len() as int)) == strip(e.take(k)),
        moved_about(h, ts[j]) ==> !held_in(run, units, m, i, c),
    ensures
        unproved(e) || tied(h, e, k, run[m].last_now),
{
    lemma_tied(h, cfg, run, units, ts, m, i, c, j);
    if unproved(a) {
        lemma_unproved_blind(a, e);
    } else {
        lemma_tied_blind(h, a, e, led_of(run, units, m).0.ls[j].acts.len() as int, k, run[m].last_now);
    }
}

/// From the unit `m` that ended the connection to `i`, which dropped its state, by the whole acts `g`: those up to unit `m` come first, the rest are
/// no open connection's, and a first close among them went at the time of the unit.
#[verifier::spinoff_prover]
pub proof fn lemma_drop_side(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, m: int, i: int, c: ConnId, j: int, b: Seq<Act>, g: Seq<Act>)
    requires
        run_told(h, cfg, run, units, ts),
        i < units.len(),
        ends_unit(run, m, i, c),
        led_of(run, units, m + 1).0.who[c] == j,
        led_of(run, units, i).0.who[c] == j,
        b.len() > 0 && b.last() is Gone && b.drop_last() == led_of(run, units, i).0.ls[j].acts,
        g == whole_of(run, units, units.len() as int)[j],
        strip(g) == strip(b) && strip(g.drop_last()) == strip(b.drop_last()),
        starts(b.drop_last()) && starts(g.drop_last()),
        moved_about(h, ts[j]) ==> !held_in(run, units, m + 1, i, c),
    ensures
        ({
            let (e, f) = (g.drop_last(), whole_of(run, units, m + 1)[j]);
            &&& f.len() < g.len() && e.take(f.len() as int) == f
            &&& !works_on(e, f.len() as int)
            &&& time_of(h, e) == run[i].last_now
            &&& unproved(e) || tied(h, e, f.len() as int, run[m + 1].last_now)
        }),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
    }
    let (a, e) = (b.drop_last(), g.drop_last());
    let f = whole_of(run, units, m + 1)[j];
    lemma_shut_acts(h, cfg, run, units, m + 1, i, c, j, b, g, f);
    lemma_why_blind(h, a, e, 0);
    assert(time_of(h, a) == run[i].last_now) by {
        assert(run[i].slots.contains_key(c));
        lemma_who_back(h, cfg, run, units, i, i, c);
        lemma_idled(h, cfg, run, units, i);
        reveal(idled_at);
    }
    lemma_whole_tied(h, cfg, run, units, ts, m + 1, i, c, j, a, e, f.len() as int);
}

/// `lemma_drop_side` where nothing went out after the unit's acts: whatever the client's addresses, and a close held back or not.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_drop_side_quiet(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, m: int, i: int, c: ConnId, j: int, b: Seq<Act>, g: Seq<Act>)
    requires
        run_told(h, cfg, run, units, ts),
        i < units.len(),
        ends_unit(run, m, i, c),
        led_of(run, units, m + 1).0.who[c] == j,
        led_of(run, units, i).0.who[c] == j,
        b.len() > 0 && b.last() is Gone && b.drop_last() == led_of(run, units, i).0.ls[j].acts,
        g == whole_of(run, units, units.len() as int)[j],
        strip(g) == strip(b) && strip(g.drop_last()) == strip(b.drop_last()),
        starts(b.drop_last()) && starts(g.drop_last()),
    ensures
        ({
            let (e, f) = (g.drop_last(), whole_of(run, units, m + 1)[j]);
            &&& f.len() < g.len() && e.take(f.len() as int) == f
            &&& !works_on(e, f.len() as int)
            &&& time_of(h, e) == run[i].last_now
            &&& (forall|v: int| f.len() <= v < e.len() ==> !((#[trigger] e[v]) is Sent)) ==> tied(h, e, f.len() as int, run[m + 1].last_now)
        }),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
    }
    let (a, e) = (b.drop_last(), g.drop_last());
    let f = whole_of(run, units, m + 1)[j];
    lemma_shut_acts(h, cfg, run, units, m + 1, i, c, j, b, g, f);
    lemma_why_blind(h, a, e, 0);
    assert(time_of(h, a) == run[i].last_now) by {
        assert(run[i].slots.contains_key(c));
        lemma_who_back(h, cfg, run, units, i, i, c);
        lemma_idled(h, cfg, run, units, i);
        reveal(idled_at);
    }
    if forall|v: int| f.len() <= v < e.len() ==> !((#[trigger] e[v]) is Sent) {
        assert(crate::gone_tied::tied(h, e, f.len() as int, run[m + 1].last_now)) by {
            reveal(crate::gone_tied::tied);
        }
    }
}

/// `lemma_end_late` of a client that stayed at `x`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_lasts_pto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, i: int, c: ConnId, v: int, x: Addr, j: int, f: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        led_of(run, units, i).0.who[c] == j,
        last_word(led_of(run, units, i).0.ls[j].acts, v, led_of(run, units, m).0.ls[j].acts.len()),
        f == whole_of(run, units, m + 1)[j],
        tps_as(led_of(run, units, units.len() as int).0, ls),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        end_of(run, m, c) <= run[i].last_now,
    ensures
        time_of(h, f) + kept_for(h, cfg, ls[j], f, false) <= run[i].last_now,
        time_of(h, f) == run[m].last_now,
{
    hide(server_ok_run);
    lemma_ender_who(h, cfg, run, units, m, i, c, v, j);
    lemma_led_heard(h, cfg, run, units, m);
    lemma_stayed_at(h, cfg, run, units, ls, m, units.len() as int, j, x);
    lemma_led_heard(h, cfg, run, units, m + 1);
    lemma_stayed_at(h, cfg, run, units, ls, m + 1, units.len() as int, j, x);
    assert(homebody(h, led_of(run, units, m + 1).0.ls[j].acts, x)) by {
        reveal(stayed);
    }
    lemma_end_late(h, cfg, run, units, ls, m, i, c, v, x, j, f);
}

/// It was kept for three times its PTO.
#[verifier::spinoff_prover]
proof fn lemma_lasts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, m: int, i: int, c: ConnId, v: int, x: Addr, j: int,
    b: Seq<Act>, g: Seq<Act>)
    requires
        run_told(h, cfg, run, units, ts),
        i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        led_of(run, units, i).0.who[c] == j,
        b.len() > 0 && b.last() is Gone && b.drop_last() == led_of(run, units, i).0.ls[j].acts,
        last_word(b.drop_last(), v, led_of(run, units, m).0.ls[j].acts.len()),
        g == whole_of(run, units, units.len() as int)[j],
        strip(g) == strip(b) && strip(g.drop_last()) == strip(b.drop_last()),
        starts(b.drop_last()) && starts(g.drop_last()),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        !moved_about(h, ts[j]),
        end_of(run, m, c) <= run[i].last_now,
    ensures
        exists|n: int| #[trigger] lasted_at(h, cfg, ls[j], g.drop_last(), n),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
    }
    let e = g.drop_last();
    let f = whole_of(run, units, m + 1)[j];
    lemma_ender_who(h, cfg, run, units, m, i, c, v, j);
    lemma_lasts_pto(h, cfg, run, units, ls, m, i, c, v, x, j, f);
    lemma_drop_side(h, cfg, run, units, ts, m, i, c, j, b, g);
    lemma_ender_now(h, cfg, run, units, m, i, c, v);
    lemma_lasted(h, cfg, ls[j], e, f, run[i].last_now);
}

/// The unit that ended it is no clock read.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_ender_now(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, v: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        i <= units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        last_word(led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts, v, led_of(run, units, m).0.ls[led_of(run, units, i).0.who[c]].acts.len()),
    ensures
        run[m + 1].last_now == run[m].last_now,
{
    lemma_ender(h, cfg, run, units, m, i, c, v);
    lemma_unit_of(h, cfg, run, units, m);
    lemma_quiet_now(run[m], units[m], run[m + 1]);
}

/// What `gone_kept` says of the acts `a` of life `l`, whose state went.
pub open spec fn kept_or_why(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    ||| exists|n: int| #[trigger] waited_at(h, cfg, l, a, n)
    ||| exists|n: int| #[trigger] lasted_at(h, cfg, l, a, n)
    ||| spent(h, cfg, l, a) && exists|k: PacketKind| #[trigger] count_of(pkts(h, a), k) >= spent_count(k)
    ||| asked_ever(h, a)
}

/// Life `j`, over with the drop of slot `c` in unit `i`: `ts` are the lives, `ls` the same whole.
#[verifier::opaque]
pub open spec fn lift_from(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId) -> bool {
    let (n, l, z) = (units.len() as int, ts[j], ls[j]);
    &&& run_told(h, cfg, run, units, ts)
    &&& ts == led_of(run, units, n).0.ls
    &&& tps_as(led_of(run, units, n).0, ls)
    &&& z.acts == whole_of(run, units, n)[j]
    &&& same_life(l, z)
    &&& stayed(h, led_of(run, units, n).0, j, x)
    &&& l.acts.len() > 0 && l.acts.last() is Gone && z.acts.len() > 0 && z.acts.last() == (Act::Gone { at: run[i].hist.len() as int })
    &&& strip(z.acts) == strip(l.acts) && strip(z.acts.drop_last()) == strip(l.acts.drop_last())
    &&& starts(l.acts.drop_last()) && starts(z.acts.drop_last())
    &&& l.acts.drop_last() == led_of(run, units, i).0.ls[j].acts
    &&& 0 <= i < units.len() && run[i].slots.contains_key(c) && led_of(run, units, i).0.who[c] == j
    &&& led_of(run, units, i).0.who.contains_key(c)
    &&& run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed
    &&& !moved_about(h, l)
}

/// The unit that dropped the state of a life that is over.
#[verifier::spinoff_prover]
pub proof fn lemma_lift_from(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr) -> (r: (int, ConnId))
    requires
        run_told(h, cfg, run, units, ts),
        ts == led_of(run, units, units.len() as int).0.ls,
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        one_address(h, ls[j], x),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
    ensures
        lift_from(h, cfg, run, units, ts, ls, j, x, r.0, r.1),
{
    let n = units.len() as int;
    let (l, z) = (ts[j], ls[j]);
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    lemma_rest_last(l, z);
    let (i, c) = lemma_gone_unit(h, cfg, run, units, n, j);
    assert(l.acts.drop_last() =~= led_of(run, units, i).0.ls[j].acts);
    assert(strip(z.acts) == strip(l.acts)) by {
        reveal(same_life);
    }
    if moved_about(h, l) {
        lemma_moved(h, l, z);
        assert(false);
    }
    reveal(lift_from);
    (i, c)
}

/// Of a life whose connection unit `m` ended while it heard nothing.
#[verifier::spinoff_prover]
pub proof fn lemma_kept_else(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId, m: int,
    v: int)
    requires
        one_clock(h),
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        last_word(ts[j].acts.drop_last(), v, led_of(run, units, m).0.ls[j].acts.len()),
    ensures
        kept_or_why(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    reveal(lift_from);
    let n = units.len() as int;
    let (l, z) = (ts[j], ls[j]);
    let (a, g) = (l.acts.drop_last(), z.acts.drop_last());
    lemma_kept_why(h, cfg, run, units, ts, m, i, c, v, a);
    lemma_why_blind(h, a, g, run[i].hist.len() as int);
    if spent(h, cfg, l, a) && numbers_out(h, a) {
        // its numbers are used up: the clause's own ground
        lemma_rest_last(l, z);
        crate::gone_pn::lemma_rest_is_spent(h, cfg, l, z, a, g);
        return;
    }
    if end_of(run, m, c) <= run[i].last_now {
        lemma_lasts(h, cfg, run, units, ts, ls, m, i, c, v, x, j, l.acts, z.acts);
    } else if exists|k: int| #[trigger] timed_slot(run, units, k, i, c) {
        let k = choose|k: int| #[trigger] timed_slot(run, units, k, i, c);
        assert(tps_as(led_of(run, units, n).0, ts));
        lemma_timed_waited(h, cfg, run, units, ts, ls, k, i, c, x, l.acts, z.acts);
    }
}

/// Of the whole life of a connection to `x`: `ts` are the lives, `ls` the same whole. And of one whose last packet was taken before the
/// unit that ended it, whoever had the last word: it was waited for or kept in full (`gone_later`).
#[verifier::spinoff_prover]
pub proof fn lemma_lift_kept(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr)
    requires
        one_clock(h),
        run_told(h, cfg, run, units, ts),
        ts == led_of(run, units, units.len() as int).0.ls,
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        one_address(h, ls[j], x),
    ensures
        gone_kept(h, cfg, ls[j]),
        forall|i: int, c: ConnId, m: int, s: int|
            lift_from(h, cfg, run, units, ts, ls, j, x, i, c) && #[trigger] ends_unit(run, m, i, c) && run[m].slots.contains_key(c)
                && #[trigger] crate::gone_first::took_far(ts[j].acts.drop_last(), s) && s < led_of(run, units, m).0.ls[j].acts.len() && !spent(
                h,
                cfg,
                ls[j],
                ls[j].acts.drop_last(),
            ) && !asked_ever(h, ls[j].acts.drop_last()) ==> (exists|n: int| #[trigger] waited_at(h, cfg, ls[j], ls[j].acts.drop_last(), n))
                || exists|n: int| #[trigger] lasted_at(h, cfg, ls[j], ls[j].acts.drop_last(), n),
{
    assert forall|i: int, c: ConnId, m: int, s: int|
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c) && #[trigger] ends_unit(run, m, i, c) && run[m].slots.contains_key(c)
            && #[trigger] crate::gone_first::took_far(ts[j].acts.drop_last(), s) && s < led_of(run, units, m).0.ls[j].acts.len() && !spent(
            h,
            cfg,
            ls[j],
            ls[j].acts.drop_last(),
        ) && !asked_ever(h, ls[j].acts.drop_last()) implies (exists|n: int| #[trigger] waited_at(h, cfg, ls[j], ls[j].acts.drop_last(), n))
        || exists|n: int| #[trigger] lasted_at(h, cfg, ls[j], ls[j].acts.drop_last(), n) by {
        crate::gone_later::lemma_later_call(h, cfg, run, units, ts, ls, j, x, i, c, m, s);
    }
    let g = ls[j].acts.drop_last();
    if ls[j].acts.len() > 0 && ls[j].acts.last() is Gone && exists|s: int| #[trigger] spoke_last(g, s) {
        let s = choose|s: int| #[trigger] spoke_last(g, s);
        let (i, c) = lemma_lift_from(h, cfg, run, units, ts, ls, j, x);
        reveal(lift_from);
        assert(server_ok_run(h, cfg, run, units)) by {
            reveal(run_told);
        }
        let v = lemma_spoke_blind(ts[j].acts.drop_last(), g, s);
        let m = lemma_ends_unit(h, cfg, run, units, i, c);
        if !run[m].slots.contains_key(c) {
            lemma_born_mute(h, cfg, run, units, m, i, c, v);
        }
        lemma_kept_else(h, cfg, run, units, ts, ls, j, x, i, c, m, v);
    }
}

} // verus!
