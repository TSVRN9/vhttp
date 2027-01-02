//! `uses_drain`'s case where the end only shows at a later `Read`: the packet was the last thing heard, and what it brought did not yet
//! have to end the connection by the acts up to it; a `Read` of the same unit, before the clock was read again, did. The unit that took
//! the packet left three PTOs no longer than the whole packet gives (`gone_first::whole_pto`), by which the period of the reading act is
//! counted as well (`master::end_at`). Only for a connection whose close the server had to make, or that has none: a send restarts
//! nothing.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::ended_arms::unended_left;
use crate::ended_took::{lemma_took_not_before, lemma_took_unended};
use crate::exact::*;
use crate::gone::*;
use crate::gone_first::{app_closing, lemma_first_before, lemma_took_blind, took_far};
use crate::gone_kept::*;
use crate::gone_told::*;
use crate::gone_took::lemma_longest_first;
use crate::gone_wake::*;
use crate::home::*;
use crate::home_rtt::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::lives_told;
use crate::resting::lemma_run_len;
use crate::still::all_within;
use crate::strip::*;
use crate::theorem::*;
use crate::took_case::lemma_was_there;
use crate::took_read::{lemma_calm_kept, lemma_read_app, lemma_read_far, read_far};
use crate::uses_drain::{left_in_time, lemma_left_place};
use crate::uses_ended::*;
use crate::uses_took::{ended_first_at, reads_on};
use crate::uses_wake::{lemma_ended_deadline, lemma_one_path};
use crate::woven::*;
use crate::wrote::lemma_led_heard;
#[cfg(verus_keep_ghost)]
use quic::lifecycle::{spec_sat3, spec_sat_add, Phase};
use quic::datagram::PathId;
use quic::route::ConnId;

verus! {

/// What the unit that took the packet `a[s]` left, by what the acts until the packet say.
spec fn left_by(g: Seq<Ev>, cfg: SpecConfig, z: Life, a: Seq<Act>, s: int, n: SpecSlot) -> bool {
    let b = n.q.h3s.conn;
    &&& !(b.v_phase_spec() is Open)
    &&& 3 * b.v_pto_spec() <= kept_for(g, cfg, z, a.take(s + 1), false)
    &&& b.v_phase_spec() is Closing || b.v_phase_spec() is Draining ==> (b.lc.lc.deadline_spec() matches Some(d) && d <= spec_sat_add(
        time_of(g, a.take(s + 1)), spec_sat3(b.v_pto_spec())))
}

/// The unit that ended the connection took the packet itself.
#[verifier::spinoff_prover]
proof fn lemma_left_new(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, m: int, c: ConnId, v: int, j: int,
    x: Addr, s: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        ms == whole(run, units, ls),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len() && j < ls.len() && j < ms.len(),
        same_life(ls[j], ms[j]),
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
        took_far(led_of(run, units, i).0.ls[j].acts, v),
        led_of(run, units, m).0.ls[j].acts.len() <= v,
        app_closing(run[m + 1].slots[c].q.h3s.conn),
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            let b = led_of(run, units, i).0.ls[j].acts;
            &&& g.is_prefix_of(h) && g == h.take(g.len() as int) && g.len() <= h.len()
            &&& strip(a) == strip(b) && starts(a) && starts(b)
            &&& a.is_prefix_of(ms[j].acts)
            &&& took_far(a, s) && strip(b.take(v)) == strip(a.take(s))
        }),
    ensures
        left_by(run[i].hist, cfg, ms[j], whole_of(run, units, i)[j], s, run[m + 1].slots[c]),
{
    hide(server_ok_run);
    let y = led_of(run, units, i).0.ls[j].acts[v];
    lemma_left_place(h, cfg, run, units, ls, ms, i, m, c, v, j, x, s);
    assert(run[m + 1].slots.contains_key(c)) by {
        assert(stays(run, c, m + 1, i));
    }
    lemma_one_path(h, cfg, run, units, ms, i, m, c, v, j, x);
    lemma_view_clock(h, cfg, run, units, m, c);
    lemma_left_taken(run[i].hist, cfg, run, units, ms[j], m, c, j, y, whole_of(run, units, i)[j], s);
}

/// What `took_in` says of a packet all of whose frames were taken.
#[verifier::spinoff_prover]
proof fn lemma_left_taken(g: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, z: Life, m: int, c: ConnId, j: int, y: Act, a: Seq<Act>, s: int)
    requires
        crate::took_run::took_in(g, cfg, run, units, z, m, c, j, y),
        a.take(s + 1) == whole_of(run, units, m)[j].push(moved(whole_of(run, units, m)[j], y)),
        time_of(g, a.take(s + 1)) == time_of(g, whole_of(run, units, m)[j]),
        forall|q: PathId| #[trigger] run[m + 1].slots[c].addrs.contains_key(q) <==> q == 0,
        app_closing(run[m + 1].slots[c].q.h3s.conn),
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        !(run[m].slots[c].q.h3s.conn.v_phase_spec() is Closed) ==> run[m].slots[c].q.h3s.conn.now <= run[m].last_now,
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        left_by(g, cfg, z, a, s, run[m + 1].slots[c]),
{
    reveal(crate::took_run::took_in);
    let p1 = run[m + 1].slots[c].q.h3s.conn;
    assert(3 * p1.v_pto_spec() <= kept_for(g, cfg, z, a.take(s + 1), false));
    reveal(quictls::ends::ended_in);
}

/// What the ending unit left, counted by the acts it began at: three PTOs of it are what they say, from their time.
spec fn period_of(g: Seq<Ev>, cfg: SpecConfig, z: Life, f: Seq<Act>, o: SpecSlot, n: SpecSlot, now: u64) -> bool {
    let b = n.q.h3s.conn;
    &&& !(b.v_phase_spec() is Open)
    &&& 3 * b.v_pto_spec() == kept_for(g, cfg, z, f, false)
    &&& time_of(g, f) == now
    &&& b.v_phase_spec() is Closing || b.v_phase_spec() is Draining ==> b.lc.lc.deadline_spec() == Some(spec_sat_add(
        quic::api_spec::ld_run::clamped(now, o.q.h3s.conn.now), spec_sat3(b.v_pto_spec())))
}

#[verifier::spinoff_prover]
proof fn lemma_early_period(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ms: Seq<Life>, i: int, m: int, c: ConnId, v: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len(),
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
        took_far(led_of(run, units, i).0.ls[j].acts, v),
        led_of(run, units, i).0.ls[j].acts[v] is Opened,
        v < led_of(run, units, m).0.ls[j].acts.len(),
    ensures
        period_of(run[i].hist, cfg, ms[j], whole_of(run, units, m)[j], run[m].slots[c], run[m + 1].slots[c], run[m].last_now),
{
    hide(server_ok_run);
    let (g, b) = (run[i].hist, led_of(run, units, i).0.ls[j].acts);
    let f = whole_of(run, units, m)[j];
    assert(last_word(b, v, led_of(run, units, m).0.ls[j].acts.len())) by {
        assert(took_far(b, v));
    }
    lemma_ended_deadline(h, cfg, run, units, ms, i, m, c, v, j, x);
    assert(kept_for(g, cfg, ms[j], f, false) == kept_for(g, cfg, ms[j], whole_of(run, units, m + 1)[j], false) && time_of(g, f) == run[m].last_now) by {
        reveal(crate::gone_exact::same_end);
    }
    assert(!(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open)) by {
        assert(stays(run, c, m + 1, i));
    }
}

/// And the acts the ending unit began at say what those until the packet do.
#[verifier::spinoff_prover]
proof fn lemma_early_same(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, z: Life, i: int, m: int, c: ConnId, v: int, j: int,
    x: Addr, s: int, t: int, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len(),
        0 <= j < led_of(run, units, m).0.ls.len(),
        took_far(led_of(run, units, i).0.ls[j].acts, v),
        v < led_of(run, units, m).0.ls[j].acts.len() <= n < led_of(run, units, i).0.ls[j].acts.len(),
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            let b = led_of(run, units, i).0.ls[j].acts;
            &&& took_far(a, s) && strip(b.take(v)) == strip(a.take(s))
            &&& reads_on(a, s, t) && s < t && strip(b.take(n)) == strip(a.take(t))
            &&& read_far(g, a, s, t, x)
        }),
    ensures
        ({
            let (g, a, f) = (run[i].hist, whole_of(run, units, i)[j], whole_of(run, units, m)[j]);
            &&& kept_for(g, cfg, z, f, false) == kept_for(g, cfg, z, a.take(s + 1), false)
            &&& time_of(g, f) == time_of(g, a.take(s + 1))
        }),
{
    hide(server_ok_run);
    let (g, a, f) = (run[i].hist, whole_of(run, units, i)[j], whole_of(run, units, m)[j]);
    assert(0 <= t < a.len() && !is_rec(a[t]) && 0 < s) by {
        assert(reads_on(a, s, t) && took_far(a, s));
    }
    lemma_front_short(h, cfg, run, units, ls, i, m, c, v, j, s, t, n);
    lemma_calm_front(g, cfg, z, a, f, s, t, x);
}

/// The unit that ended the connection found the packet taken already.
#[verifier::spinoff_prover]
proof fn lemma_left_early(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, m: int, c: ConnId, v: int, j: int,
    x: Addr, s: int, t: int, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        ms == whole(run, units, ls),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        run[m + 1].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len() && j < ls.len() && j < ms.len(),
        0 <= j < led_of(run, units, m).0.ls.len(),
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
        took_far(led_of(run, units, i).0.ls[j].acts, v),
        v < led_of(run, units, m).0.ls[j].acts.len() <= n < led_of(run, units, i).0.ls[j].acts.len(),
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            let b = led_of(run, units, i).0.ls[j].acts;
            &&& g.is_prefix_of(h) && g == h.take(g.len() as int) && g.len() <= h.len()
            &&& starts(a) && starts(b)
            &&& a[0] is Opened || a[0] is Refused
            &&& took_far(a, s) && strip(b.take(v)) == strip(a.take(s))
            &&& reads_on(a, s, t) && s < t && strip(b.take(n)) == strip(a.take(t))
            &&& read_far(g, a, s, t, x)
        }),
    ensures
        left_by(run[i].hist, cfg, ms[j], whole_of(run, units, i)[j], s, run[m + 1].slots[c]),
{
    hide(server_ok_run);
    let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
    let z = ms[j];
    let f = whole_of(run, units, m)[j];
    assert(led_of(run, units, i).0.ls[j].acts[v] is Opened) by {
        assert(took_far(led_of(run, units, i).0.ls[j].acts, v));
    }
    lemma_early_period(h, cfg, run, units, ms, i, m, c, v, j, x);
    lemma_early_same(h, cfg, run, units, ls, z, i, m, c, v, j, x, s, t, n);
    lemma_view_clock(h, cfg, run, units, m, c);
    assert(quic::api_spec::ld_run::clamped(run[m].last_now, run[m].slots[c].q.h3s.conn.now) == run[m].last_now) by {
        reveal(quic::api_spec::ld_run::clamped);
    }
}

/// The acts the ending unit began at are a part of the view's that reaches past the packet and not to the `Read`.
#[verifier::spinoff_prover]
proof fn lemma_front_short(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, m: int, c: ConnId, v: int, j: int, s: int,
    t: int, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len(),
        0 <= j < led_of(run, units, m).0.ls.len(),
        took_far(led_of(run, units, i).0.ls[j].acts, v),
        v < led_of(run, units, m).0.ls[j].acts.len() <= n < led_of(run, units, i).0.ls[j].acts.len(),
        ({
            let a = whole_of(run, units, i)[j];
            let b = led_of(run, units, i).0.ls[j].acts;
            &&& took_far(a, s) && strip(b.take(v)) == strip(a.take(s))
            &&& 0 <= t < a.len() && !is_rec(a[t]) && strip(b.take(n)) == strip(a.take(t))
        }),
    ensures
        ({
            let (a, f) = (whole_of(run, units, i)[j], whole_of(run, units, m)[j]);
            &&& f.is_prefix_of(a) && s < f.len() <= t
        }),
{
    hide(server_ok_run);
    let (a, b) = (whole_of(run, units, i)[j], led_of(run, units, i).0.ls[j].acts);
    let (f, b0) = (whole_of(run, units, m)[j], led_of(run, units, m).0.ls[j].acts);
    assert(live_act(b[v])) by {
        assert(took_far(b, v));
    }
    lemma_first_before(h, cfg, run, units, m, i, c, j, v);
    lemma_ender_acts(h, cfg, run, units, ls, i, m, c, j);
    let b1 = led_of(run, units, m + 1).0.ls[j].acts;
    assert(b0 =~= b.take(b0.len() as int)) by {
        assert(b1.is_prefix_of(b));
    }
    lemma_wholes_upto(h, cfg, run, units, m, i);
    lemma_wholes_upto(h, cfg, run, units, m, m);
    assert(j < whole_of(run, units, m).len()) by {
        reveal(wholes);
    }
    assert(f.is_prefix_of(a));
    assert(a.take(f.len() as int) =~= f);
    assert(b0[v] == b[v] && b0.take(v) =~= b.take(v));
    assert(!is_rec(b0[v]) && !is_rec(a[s])) by {
        assert(took_far(b, v) && took_far(a, s));
    }
    // the packet is among them
    let k = lemma_place(f, b0, v);
    assert(f[k] == a[k] && f.take(k) =~= a.take(k));
    if k < s {
        lemma_place_order(a, a, k, s, s, k);
    } else if s < k {
        lemma_place_order(a, a, s, k, k, s);
    }
    // and the `Read` is not
    if t < f.len() {
        lemma_strip_take(a, t, f.len() as int);
        lemma_strip_take(b, b0.len() as int, n);
        assert(b.take(b0.len() as int) =~= b0);
        assert(a.take(f.len() as int) =~= f);
    }
}

/// Nothing between the packet and the `Read` changes how long the connection is kept, or the time.
#[verifier::spinoff_prover]
proof fn lemma_calm_front(g: Seq<Ev>, cfg: SpecConfig, z: Life, a: Seq<Act>, f: Seq<Act>, s: int, t: int, x: Addr)
    requires
        read_far(g, a, s, t, x),
        0 < s,
        f.is_prefix_of(a),
        s < f.len() <= t + 1,
    ensures
        kept_for(g, cfg, z, f, false) == kept_for(g, cfg, z, a.take(s + 1), false),
        time_of(g, f) == time_of(g, a.take(s + 1)),
{
    reveal(read_far);
    let d = a.take(t + 1);
    assert(f.is_prefix_of(d)) by {
        assert(d.take(f.len() as int) =~= f) by {
            assert(a.take(f.len() as int) =~= f);
        }
    }
    lemma_home_take(g, f, d, x);
    assert forall|k: int| s + 1 <= k < f.len() implies !((#[trigger] f[k]) is Opened) && !(f[k] is Tls) && !(f[k] is Tick) by {
        assert(a.take(f.len() as int)[k] == a[k]);
        assert(f[k] == a[k]);
    }
    assert(f[0] == a[0]) by {
        assert(a.take(f.len() as int)[0] == a[0]);
    }
    lemma_calm_kept(g, cfg, z, f, s + 1, x);
    assert(f.take(s + 1) =~= a.take(s + 1));
}

/// So the period of the reading act is long enough for what the unit left.
#[verifier::spinoff_prover]
proof fn lemma_by_read(g: Seq<Ev>, cfg: SpecConfig, z: Life, a: Seq<Act>, s: int, t: int, x: Addr, n: SpecSlot)
    requires
        read_far(g, a, s, t, x),
        s < t,
        0 < s,
        left_by(g, cfg, z, a, s, n),
    ensures
        left_in_time(g, cfg, z, a, t, n.q),
{
    let d = a.take(t + 1);
    let p = a.take(s + 1);
    reveal(read_far);
    assert(d.take(s + 1) =~= p);
    lemma_calm_front(g, cfg, z, a, d, s, t, x);
    assert(d[0] == a[0] && d.last() == a[t] && a[t] is Read);
    assert((d[0] matches Act::Opened { at, .. } && ev_peer(g[at]) == x) || (d[0] matches Act::Refused { at, .. } && ev_peer(g[at]) == x)) by {
        reveal(homebody);
        assert(home_act(g, d[0], x));
    }
    lemma_longest_first(g, cfg, z, d, d.len(), x);
    lemma_home_path(g, cfg, z, d, x);
    assert(ended_for(g, cfg, z, d, true) == kept_for(g, cfg, z, d, true)) by {
        reveal(ended_closed);
    }
    assert(3 * n.q.h3s.conn.v_pto_spec() <= ended_for(g, cfg, z, d, true) && time_of(g, d) == time_of(g, p));
    reveal(left_in_time);
}

/// A `Read` that had to end the connection was not among the acts of the view the ending unit began at: so HTTP/3 closed in that unit or before.
#[verifier::spinoff_prover]
proof fn lemma_read_late(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, m: int, c: ConnId,
    n: int, j: int, x: Addr, t: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        ms == whole(run, units, ls),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        0 <= j < led_of(run, units, i).0.ls.len() && j < ls.len() && j < ms.len(),
        same_life(ls[j], ms[j]),
        reads_heard(h, ms[j]),
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            let b = led_of(run, units, i).0.ls[j].acts;
            &&& g.is_prefix_of(h) && g == h.take(g.len() as int) && g.len() <= h.len()
            &&& starts(a) && starts(b)
            &&& all_within(a, g.len() as int)
            &&& a.is_prefix_of(ms[j].acts)
            &&& 0 < t < a.len() && strip(b.take(n)) == strip(a.take(t))
            &&& a[t] is Read && b[n] is Read && blank(b[n]) == blank(a[t]) && 0 < n < b.len()
            &&& closed_by_them(g, a.take(t + 1)) || must_close(g, cfg, ms[j], a.take(t + 1))
        }),
    ensures
        led_of(run, units, m).0.ls[j].acts.len() <= n,
        app_closing(run[m + 1].slots[c].q.h3s.conn),
{
    hide(server_ok_run);
    if n < led_of(run, units, m).0.ls[j].acts.len() {
        lemma_took_not_before(h, cfg, run, units, ls, ms, i, m, c, n, j, x, t);
    }
    lemma_read_app(h, cfg, run, units, m, i, c, j, n);
}

/// The unit `m` that ended it, the packet's place `v` among the life's acts of view `i`, and the `Read`'s, `n`: the unit or a later one made
/// the `Read`.
#[verifier::spinoff_prover]
proof fn lemma_read_found(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, c: ConnId, j: int,
    x: Addr, s: int, t: int) -> (mvn: (int, int, int))
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        ms == whole(run, units, ls),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        !(run[i].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len() && j < ls.len() && j < ms.len(),
        reads_heard(h, ms[j]),
        same_life(ls[j], ms[j]) && ticks_ok(h, ls[j]),
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            let b = led_of(run, units, i).0.ls[j].acts;
            &&& g.is_prefix_of(h) && g == h.take(g.len() as int) && g.len() <= h.len()
            &&& strip(a) == strip(b) && starts(a) && starts(b)
            &&& a[0] is Opened || a[0] is Refused
            &&& all_within(a, g.len() as int)
            &&& a.is_prefix_of(ms[j].acts)
            &&& stayed_till(h, ms[j], a, g.len() as int, x)
            &&& 0 <= s <= a.len() && closed_by_us(g, a.take(s)) is None
            &&& took_far(a, s) && unended_left(g, cfg, ms[j], a, s)
            &&& reads_on(a, s, t) && s < t && ended_first_at(g, cfg, ms[j], a, s, t)
            &&& closed_by_them(g, a.take(t + 1)) || must_close(g, cfg, ms[j], a.take(t + 1))
        }),
    ensures
        ({
            let (m, v, n) = mvn;
            let (g, a, b) = (run[i].hist, whole_of(run, units, i)[j], led_of(run, units, i).0.ls[j].acts);
            &&& ends_unit(run, m, i, c)
            &&& run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c)
            &&& run[m].slots[c].q.h3s.conn.v_phase_spec() is Open
            &&& led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j && 0 <= j < led_of(run, units, m).0.ls.len()
            &&& run_ok(h, cfg, run, units)
            &&& 0 < s < t < a.len() && took_far(b, v) && strip(b.take(v)) == strip(a.take(s))
            &&& led_of(run, units, m).0.ls[j].acts.len() <= n < b.len() && v < n && strip(b.take(n)) == strip(a.take(t))
            &&& app_closing(run[m + 1].slots[c].q.h3s.conn)
            &&& unended_upto(g, cfg, ms[j], a, t)
        }),
{
    hide(run_ok);
    let (g, a, b) = (run[i].hist, whole_of(run, units, i)[j], led_of(run, units, i).0.ls[j].acts);
    let z = ms[j];
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    lemma_run_len(h, cfg, run, units);
    let m = lemma_ends_unit(h, cfg, run, units, i, c);
    let v = lemma_took_blind(b, a, s);
    assert(b[0] is Opened || b[0] is Refused) by {
        lemma_led_heard(h, cfg, run, units, i);
        assert(ticks_ok(run[i].hist, led_of(run, units, i).0.ls[j]));
    }
    lemma_was_there(h, cfg, run, units, i, m, c, v, j);
    assert(0 < s < a.len() && 0 < v < b.len()) by {
        assert(took_far(a, s) && took_far(b, v));
    }
    lemma_took_unended(h, cfg, run, units, ls, ms, i, m, c, v, j, x, s);
    assert(unended_upto(g, cfg, z, a, t)) by {
        assert forall|k: int| 0 <= k <= t implies !ending(g, cfg, z, #[trigger] a.take(k)) by {
            if k <= s {
                assert(unended_upto(g, cfg, z, a, s));
            }
        }
    }
    assert(a[t] is Read && !is_rec(a[t]));
    let n = lemma_place(b, a, t);
    assert(v < n) by {
        lemma_place_order(b, a, s, t, v, n);
    }
    assert(b[n] is Read);
    lemma_read_late(h, cfg, run, units, ls, ms, i, m, c, n, j, x, t);
    assert(run[m + 1].slots.contains_key(c)) by {
        assert(stays(run, c, m + 1, i));
    }
    (m, v, n)
}

/// The unit `m` that ended the connection, and what it left: a period that ends no later than the acts up to the `Read` say.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_read_left(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, c: ConnId, j: int,
    x: Addr, s: int, t: int) -> (m: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        ms == whole(run, units, ls),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        !(run[i].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len() && j < ls.len() && j < ms.len(),
        reads_heard(h, ms[j]),
        same_life(ls[j], ms[j]) && ticks_ok(h, ls[j]),
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            let b = led_of(run, units, i).0.ls[j].acts;
            &&& g.is_prefix_of(h) && g == h.take(g.len() as int) && g.len() <= h.len()
            &&& strip(a) == strip(b) && starts(a) && starts(b)
            &&& a[0] is Opened || a[0] is Refused
            &&& all_within(a, g.len() as int)
            &&& a.is_prefix_of(ms[j].acts)
            &&& stayed_till(h, ms[j], a, g.len() as int, x)
            &&& 0 <= s <= a.len() && closed_by_us(g, a.take(s)) is None
            &&& took_far(a, s) && unended_left(g, cfg, ms[j], a, s)
            &&& reads_on(a, s, t) && s < t && ended_first_at(g, cfg, ms[j], a, s, t)
            &&& closed_by_them(g, a.take(t + 1)) || must_close(g, cfg, ms[j], a.take(t + 1))
        }),
    ensures
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        led_of(run, units, m).0.who.contains_key(c),
        left_in_time(run[i].hist, cfg, ms[j], whole_of(run, units, i)[j], t, run[m + 1].slots[c].q),
        unended_upto(run[i].hist, cfg, ms[j], whole_of(run, units, i)[j], t),
{
    hide(server_ok_run);
    let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
    let z = ms[j];
    let (m, v, n) = lemma_read_found(h, cfg, run, units, ls, ms, i, c, j, x, s, t);
    lemma_read_far(h, z, a, g, s, t, x);
    if led_of(run, units, m).0.ls[j].acts.len() <= v {
        lemma_left_new(h, cfg, run, units, ls, ms, i, m, c, v, j, x, s);
    } else {
        lemma_left_early(h, cfg, run, units, ls, ms, i, m, c, v, j, x, s, t, n);
    }
    lemma_by_read(g, cfg, z, a, s, t, x, run[m + 1].slots[c]);
    m
}

} // verus!
