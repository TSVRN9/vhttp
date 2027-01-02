//! `Duty::Wake` of a connection that is Closing or Draining and that a packet ended: one that sent no CONNECTION_CLOSE (the client closed,
//! or the packet had to end it and the amplification limit holds the close back), or whose close is none the server was free not to send
//! (there also where only a later `Read` of the packet's unit shows the end, `drain_read`),
//! so that it leaves the period's end where the packet's unit put it, whenever it goes (`shut_for_good`). The unit that took the packet left the period three PTOs from
//! then, by a PTO no longer than the longest the acts allow (`gone_first::long_pto`), and with no close sent nothing moves it (RFC 9000
//! §10.2: a closing or draining period ends when it was to end; only a first close restarts it). So the server's timer is no later than the
//! time `master::end_at` gives. Part of what `uses_rest::lives_asleep_rest` asked (row moves-lift).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::cut_run::cut;
use crate::ended_arms::{lemma_must_on, lemma_them_on, unended_left};
use crate::ended_took::{lemma_took_not_before, lemma_took_unended};
use crate::exact::*;
use crate::fair::view_sound;
use crate::gone::*;
use crate::gone_closed::lemma_same_kept;
use crate::gone_first::{ended_first, lemma_first_before, lemma_first_place, lemma_took_blind, long_pto, took_far};
use crate::gone_idle::clocked;
use crate::gone_kept::*;
use crate::gone_late::lemma_unit_at;
use crate::gone_told::*;
use crate::gone_wake::*;
use crate::home::*;
use crate::home_rtt::*;
use crate::lives::*;
use crate::master::*;
use crate::moves::*;
use crate::outs::lives_told;
use crate::resting::lemma_run_len;
use crate::still::all_within;
use crate::uses_tls::lemma_head_of;
use crate::strip::*;
use crate::theorem::*;
use crate::took_case::lemma_was_there;
use crate::took_run::{lemma_cut_at, lemma_packet_first, lemma_took_in, took_in};
use crate::turn_lives::leads;
use crate::uses_took::{ended_first_at, reads_on};
use crate::uses_ended::*;
use crate::outs::sent_log;
use crate::uses_wake::{lemma_one_path, lemma_open_noted, lemma_timer_by, lemma_view_acts, lemma_views_in_time};
use crate::wake::{armed, timer_of};
use crate::woven::*;
use crate::wrote::lemma_led_heard;
#[cfg(verus_keep_ghost)]
use quic::lifecycle::{spec_sat3, spec_sat_add, Phase};
use quic::datagram::PathId;
use quic::route::ConnId;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::shut::{close_logged, closes_it, conn_shut, lemma_shut};

verus! {

/// By the acts until the clock read `h[n]` the client stayed at one address, we sent no CONNECTION_CLOSE, and a packet it then took, its
/// datagram's first and the last thing heard, closed the connection or had to, which nothing had before.
pub open spec fn shut_by_packet(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int) -> bool {
    until_tick(l, n) matches Some(a) && closed_by_us(h.take(n), a) is None && (exists|x: Addr| #[trigger] stayed_till(h, l, a, n, x))
        && exists|s: int| #[trigger] took_far(a, s) && unended_left(h.take(n), cfg, l, a, s) && (closed_by_them(h.take(n), a.take(s + 1))
            || must_close(h.take(n), cfg, l, a.take(s + 1)))
}

/// The same with our CONNECTION_CLOSE sent at any time or not at all: the client stayed at one address, and a packet it then took, its
/// datagram's first and the last thing heard, closed the connection or had to (`shut_at`). For a connection whose close the server had to
/// make (`!choice_spec`, or none): no send restarts its period.
pub open spec fn shut_for_good(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int) -> bool {
    until_tick(l, n) matches Some(a) && (exists|x: Addr| #[trigger] stayed_till(h, l, a, n, x)) && exists|s: int, t: int| #[trigger] shut_at(
        h.take(n), cfg, l, a, s, t)
}

/// Act `t` is the first that shows it: the packet `a[s]` itself, or a `Read` of what it brought before the clock was read again
/// (`uses_took::reads_on`). Nothing had shown it before, and no close of ours had gone before the packet.
pub open spec fn shut_at(g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: int, t: int) -> bool {
    &&& took_far(a, s) && closed_by_us(g, a.take(s)) is None && unended_left(g, cfg, l, a, s)
    &&& reads_on(a, s, t) && ended_first_at(g, cfg, l, a, s, t)
    &&& closed_by_them(g, a.take(t + 1)) || must_close(g, cfg, l, a.take(t + 1))
}

// =====================================================================================================================
// A period with no close sent keeps its end
// =====================================================================================================================

/// `q` is not open, and if it is closing or draining with no close counted, `p` was the same, with the same end; so also if its close is
/// none the server was free not to send, whatever it counts (`lifecycle::shut_went`: only such a close restarts the period).
pub open spec fn still_ends(p: SpecQuicServer, q: SpecQuicServer) -> bool {
    let (a, b) = (p.h3s.conn, q.h3s.conn);
    &&& !(b.v_phase_spec() is Open)
    &&& (b.v_phase_spec() is Closing || b.v_phase_spec() is Draining) && b.v_closes() == 0 ==> {
        &&& a.v_phase_spec() is Closing || a.v_phase_spec() is Draining
        &&& a.v_closes() == 0
        &&& b.lc.lc.deadline_spec() == a.lc.lc.deadline_spec()
    }
    &&& (b.v_phase_spec() is Closing || b.v_phase_spec() is Draining) && !b.lc.lc.choice_spec() ==> {
        &&& a.v_phase_spec() is Closing || a.v_phase_spec() is Draining
        &&& !a.lc.lc.choice_spec()
        &&& b.lc.lc.deadline_spec() == a.lc.lc.deadline_spec()
    }
}

/// We closed for what the client's last packet brought before the clock was read again: the client stayed at one address, nothing was
/// `spent` before that packet, we had sent no close before it, and our first came at the packet's own time. The period may restart then
/// (`shut::conn_shut`), and ends no later.
pub open spec fn answered_at_once(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int) -> bool {
    until_tick(l, n) matches Some(a) && (exists|x: Addr| #[trigger] stayed_till(h, l, a, n, x)) && exists|s: int, e: int| #[trigger] closes_for(
        h.take(n), a, s, e) && took_far(a, s) && unended_left(h.take(n), cfg, l, a, s) && (closed_by_them(h.take(n), a.take(s + 1))
        || must_close(h.take(n), cfg, l, a.take(s + 1)))
}

/// Act `e` of `a` has our first close or one after it, at the time of packet `s`, and none was sent before that packet.
pub open spec fn closes_for(g: Seq<Ev>, a: Seq<Act>, s: int, e: int) -> bool {
    &&& 0 <= s <= a.len() && closed_by_us(g, a.take(s)) is None
    &&& 0 < e <= a.len() && closed_by_us(g, a.take(e)) is Some
    &&& time_of(g, a.take(e)) == time_of(g, a.take(s + 1))
}

#[verifier::spinoff_prover]
proof fn lemma_call_still(p: SpecQuicServer, q: SpecQuicServer, now: u64)
    requires
        called(p, q, now),
        !(p.h3s.conn.v_phase_spec() is Open),
    ensures
        still_ends(p, q),
{
    reveal(called);
    if p.h3s.conn != q.h3s.conn {
        lemma_shut(p, q, now);
        reveal(conn_shut);
    }
}

proof fn lemma_chain_still(chain: Seq<SpecQuicServer>, now: u64, t: int)
    requires
        0 <= t < chain.len(),
        send_chain(chain, now),
        !(chain[0].h3s.conn.v_phase_spec() is Open),
    ensures
        still_ends(chain[0], chain[t]),
    decreases t,
{
    reveal(send_chain);
    if t > 0 {
        lemma_chain_still(chain, now, t - 1);
        let (p, q) = (chain[t - 1], chain[t]);
        assert(chain[t - 1 + 1] == q);
        if q != p {
            let (to, b) = choose|to: Option<quic::datagram::PathId>, b: Seq<u8>| #[trigger] quictls::api_spec::qs_step::transmit_step(p, now, q, to, b);
            assert(called(p, q, now)) by {
                reveal(called);
                assert(quictls::shut::call_at(p, q, now));
            }
            lemma_call_still(p, q, now);
        }
    } else {
        assert(still_ends(chain[0], chain[0]));
    }
}

/// One unit of the run, over the connection of slot `c`.
#[verifier::spinoff_prover]
proof fn lemma_step_still(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].slots.contains_key(c) && run[k + 1].slots.contains_key(c),
        !(run[k].slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        still_ends(run[k].slots[c].q, run[k + 1].slots[c].q),
{
    hide(server_ok_run);
    assert(crate::gone_late::explained(h, cfg, run, units)) by {
        reveal(crate::gone_late::explained);
    }
    lemma_unit_at(h, cfg, run, units, k);
    assert(run.len() == units.len() + 1) by {
        reveal(server_ok_run);
    }
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    if u is Transmit && u->slot == c {
        let chain = lemma_unit_sends(old, u, new, c);
        lemma_chain_still(chain, old.last_now, chain.len() - 1);
    } else {
        lemma_unit_call(old, u, new, c);
        lemma_call_still(old.slots[c].q, new.slots[c].q, old.last_now);
    }
}

/// From view `m` to view `i`.
#[verifier::spinoff_prover]
proof fn lemma_run_still(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m <= i <= units.len(),
        stays(run, c, m, i),
        run[m].slots.contains_key(c),
        !(run[m].slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        still_ends(run[m].slots[c].q, run[i].slots[c].q),
    decreases i,
{
    if m < i {
        let k = i - 1;
        assert(k + 1 == i);
        assert(stays(run, c, m, k)) by {
            assert forall|v: int| m <= v <= k implies (#[trigger] run[v]).slots.contains_key(c) by {}
        }
        lemma_run_still(h, cfg, run, units, m, k, c);
        assert(run[k].slots.contains_key(c) && run[i].slots.contains_key(c));
        lemma_step_still(h, cfg, run, units, k, c);
    }
}

// =====================================================================================================================
// The case
// =====================================================================================================================

/// The end of the period by the longest PTO is that of the first act after which the connection is ending.
proof fn lemma_end_long(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, m: int)
    requires
        0 < m <= a.len(),
        ending(h, cfg, l, a.take(m)),
        forall|i: int| 0 <= i < m ==> !ending(h, cfg, l, #[trigger] a.take(i)),
    ensures
        end_at(h, cfg, l, a, true) == Some(time_of(h, a.take(m)) + ended_for(h, cfg, l, a.take(m), true)),
    decreases a.len(),
{
    let b = a.drop_last();
    if a.len() == m {
        assert(a.take(m) =~= a);
        assert forall|i: int| 0 <= i <= b.len() implies !ending(h, cfg, l, #[trigger] b.take(i)) by {
            assert(b.take(i) =~= a.take(i));
        }
        lemma_none_long(h, cfg, l, b);
    } else {
        assert(b.take(m) =~= a.take(m));
        assert forall|i: int| 0 <= i < m implies !ending(h, cfg, l, #[trigger] b.take(i)) by {
            assert(b.take(i) =~= a.take(i));
        }
        lemma_end_long(h, cfg, l, b, m);
    }
}

proof fn lemma_none_long(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        forall|i: int| 0 <= i <= a.len() ==> !ending(h, cfg, l, #[trigger] a.take(i)),
    ensures
        end_at(h, cfg, l, a, true) is None,
    decreases a.len(),
{
    assert(a.take(a.len() as int) =~= a);
    if a.len() > 0 {
        let b = a.drop_last();
        assert forall|i: int| 0 <= i <= b.len() implies !ending(h, cfg, l, #[trigger] b.take(i)) by {
            assert(b.take(i) =~= a.take(i));
        }
        lemma_none_long(h, cfg, l, b);
    }
}

/// What the unit `m` that took the packet left: a period that ends no later than the longest PTO after it says.
#[verifier::opaque]
pub(crate) open spec fn left_in_time(g: Seq<Ev>, cfg: SpecConfig, z: Life, a: Seq<Act>, s: int, n: SpecQuicServer) -> bool {
    let b = n.h3s.conn;
    &&& !(b.v_phase_spec() is Open)
    &&& 3 * b.v_pto_spec() <= ended_for(g, cfg, z, a.take(s + 1), true)
    &&& b.v_phase_spec() is Closing || b.v_phase_spec() is Draining ==> (b.lc.lc.deadline_spec() matches Some(d) && d <= spec_sat_add(
        time_of(g, a.take(s + 1)), spec_sat3(b.v_pto_spec())))
}

/// The period of view `i`'s connection ends in time.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_left_place(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, m: int, c: ConnId, v: int, j: int,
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
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            let b = led_of(run, units, i).0.ls[j].acts;
            &&& g.is_prefix_of(h) && g == h.take(g.len() as int) && g.len() <= h.len()
            &&& strip(a) == strip(b) && starts(a) && starts(b)
            &&& a.is_prefix_of(ms[j].acts)
            &&& took_far(a, s) && strip(b.take(v)) == strip(a.take(s))
        }),
    ensures
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            let y = led_of(run, units, i).0.ls[j].acts[v];
            let q = whole_of(run, units, m)[j];
            &&& crate::took_run::took_in(g, cfg, run, units, ms[j], m, c, j, y)
            &&& a.take(s + 1) == q.push(moved(q, y))
            &&& time_of(g, a.take(s + 1)) == time_of(g, q)
        }),
{
    hide(server_ok_run);
    let (g, a, b) = (run[i].hist, whole_of(run, units, i)[j], led_of(run, units, i).0.ls[j].acts);
    lemma_cut_at(h, cfg, run, units, ms, i, m, c, j, x);
    let (r2, u2) = cut(run, units, i);
    lemma_run_len(h, cfg, run, units);
    lemma_packet_first(g, cfg, run, units, r2, u2, ms, i, m, c, v, j, x);
    lemma_took_in(g, cfg, run, units, r2, u2, ms, i, m, c, j, x, b[v]);
    let q = whole_of(run, units, m)[j];
    let y = moved(q, b[v]);
    let f = whole_of(run, units, m + 1)[j];
    lemma_took_after(g, cfg, run, units, ms[j], m, c, j, b[v]);
    lemma_ender_acts(h, cfg, run, units, ls, i, m, c, j);
    lemma_first_before(h, cfg, run, units, m, i, c, j, v);
    let a0 = led_of(run, units, m).0.ls[j].acts;
    assert(a0 =~= b.take(v)) by {
        assert(led_of(run, units, m + 1).0.ls[j].acts.is_prefix_of(b));
        assert(a0.is_prefix_of(b));
    }
    assert(a[s] is Opened) by {
        assert(took_far(a, s));
    }
    lemma_place_at(g, q, b[v], f, a, a0, s);
}

proof fn lemma_took_after(g: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, l: Life, m: int, c: ConnId, j: int, y: Act)
    requires
        crate::took_run::took_in(g, cfg, run, units, l, m, c, j, y),
    ensures
        after_first(whole_of(run, units, m + 1)[j], whole_of(run, units, m)[j], moved(whole_of(run, units, m)[j], y)),
        whole_of(run, units, m)[j].len() > 0,
{
    reveal(crate::took_run::took_in);
}

/// The packet that ended it stands right behind the acts until then.
proof fn lemma_place_at(g: Seq<Ev>, q: Seq<Act>, z: Act, f: Seq<Act>, a: Seq<Act>, a0: Seq<Act>, s: int)
    requires
        z is Opened,
        q.len() > 0,
        after_first(f, q, moved(q, z)),
        f.len() <= a.len(),
        a.take(f.len() as int) == f,
        strip(q) == strip(a0),
        0 <= s < a.len() && a[s] is Opened,
        strip(a.take(s)) == strip(a0),
    ensures
        a.take(s + 1) == q.push(moved(q, z)),
        time_of(g, a.take(s + 1)) == time_of(g, q),
{
    lemma_first_place(q, z, f, a, a0, s);
    reveal(after_first);
    let y = moved(q, z);
    assert(a.take(s + 1) =~= f.take(s + 1));
    assert(q.push(y).drop_last() =~= q);
    assert(q.push(y).last() == y && y is Opened);
}

/// The acts up to the packet were at one address, and so the period the packet left is no longer than the longest the acts allow.
#[verifier::spinoff_prover]
proof fn lemma_long_here(g: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, z: Life, m: int, c: ConnId, j: int, y: Act, a: Seq<Act>,
    s: int, x: Addr)
    requires
        crate::took_run::took_in(g, cfg, run, units, z, m, c, j, y),
        a.take(s + 1) == whole_of(run, units, m)[j].push(moved(whole_of(run, units, m)[j], y)),
        0 <= s < a.len(),
        a[0] is Opened || a[0] is Refused,
        crate::home::homebody(g, a, x),
    ensures
        long_pto(g, cfg, z, whole_of(run, units, m)[j], moved(whole_of(run, units, m)[j], y), run[m + 1].slots[c]),
{
    let q = whole_of(run, units, m)[j];
    let w = moved(q, y);
    assert(q.len() > 0) by {
        reveal(crate::took_run::took_in);
    }
    crate::home::lemma_home_take(g, a.take(s + 1), a, x);
    crate::home::lemma_home_push(g, q, w, x);
    assert(q[0] == a[0]) by {
        assert(a.take(s + 1)[0] == a[0]);
        assert(q.push(w)[0] == q[0]);
    }
    reveal(crate::took_run::took_in);
}

/// What `took_in` says of the unit, at a datagram's first packet: the state it left, and its period.
#[verifier::spinoff_prover]
proof fn lemma_left_state(g: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, z: Life, m: int, c: ConnId, j: int, y: Act, a: Seq<Act>, s: int)
    requires
        crate::took_run::took_in(g, cfg, run, units, z, m, c, j, y),
        a.take(s + 1) == whole_of(run, units, m)[j].push(moved(whole_of(run, units, m)[j], y)),
        time_of(g, a.take(s + 1)) == time_of(g, whole_of(run, units, m)[j]),
        forall|q: PathId| #[trigger] run[m + 1].slots[c].addrs.contains_key(q) <==> q == 0,
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        !(run[m].slots[c].q.h3s.conn.v_phase_spec() is Closed) ==> run[m].slots[c].q.h3s.conn.now <= run[m].last_now,
        long_pto(g, cfg, z, whole_of(run, units, m)[j], moved(whole_of(run, units, m)[j], y), run[m + 1].slots[c]),
    ensures
        left_in_time(g, cfg, z, a, s, run[m + 1].slots[c].q),
{
    reveal(crate::took_run::took_in);
    let p1 = run[m + 1].slots[c].q.h3s.conn;
    assert(3 * p1.v_pto_spec() <= ended_for(g, cfg, z, a.take(s + 1), true));
    assert(left_in_time(g, cfg, z, a, s, run[m + 1].slots[c].q)) by {
        reveal(left_in_time);
        reveal(quictls::ends::ended_in);
    }
}

/// The case's unit left the connection no longer than its period.
#[verifier::spinoff_prover]
proof fn lemma_left(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, m: int, c: ConnId, v: int, j: int,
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
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            let b = led_of(run, units, i).0.ls[j].acts;
            &&& g.is_prefix_of(h) && g == h.take(g.len() as int) && g.len() <= h.len()
            &&& strip(a) == strip(b) && starts(a) && starts(b)
            &&& a.is_prefix_of(ms[j].acts)
            &&& took_far(a, s) && strip(b.take(v)) == strip(a.take(s))
        }),
        crate::home::homebody(run[i].hist, whole_of(run, units, i)[j], x),
    ensures
        left_in_time(run[i].hist, cfg, ms[j], whole_of(run, units, i)[j], s, run[m + 1].slots[c].q),
{
    hide(server_ok_run);
    let y = led_of(run, units, i).0.ls[j].acts[v];
    lemma_left_place(h, cfg, run, units, ls, ms, i, m, c, v, j, x, s);
    lemma_one_path(h, cfg, run, units, ms, i, m, c, v, j, x);
    lemma_view_clock(h, cfg, run, units, m, c);
    lemma_head_of(h, cfg, run, units, i, j, whole_of(run, units, i)[j]);
    lemma_long_here(run[i].hist, cfg, run, units, ms[j], m, c, j, y, whole_of(run, units, i)[j], s, x);
    lemma_left_state(run[i].hist, cfg, run, units, ms[j], m, c, j, y, whole_of(run, units, i)[j], s);
}

/// From an open view `m` on the log's count of closes says what the log does: so a view with no close sent counts none.
#[verifier::spinoff_prover]
proof fn lemma_none_counted(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m <= i < units.len(),
        stays(run, c, m + 1, i),
        run[m].slots.contains_key(c) && run[i].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        led_of(run, units, m).0.who.contains_key(c),
        quiet(run[i].slots[c].q),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closing,
    ensures
        run[i].slots[c].q.h3s.conn.v_closes() == 0,
{
    hide(server_ok_run);
    assert(run.len() == units.len() + 1) by {
        reveal(server_ok_run);
    }
    lemma_open_noted(h, cfg, run, units, m, c);
    lemma_noted_on(h, cfg, run, units, m, i, c);
    let q = run[i].slots[c].q;
    let v = q.h3s.conn;
    if v.v_closes() > 0 {
        assert(close_logged(v) && unsent(q)) by {
            reveal(noted);
        }
        let n = choose|n: int| 0 <= n < v.v_out_log().len() && closes_it(#[trigger] v.v_out_log()[n]);
        assert(sent_log(q)[n] == v.v_out_log()[n].packets);
        assert(shut_frame(sent_log(q)[n]));
        reveal(quiet);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_noted_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m <= i < units.len(),
        stays(run, c, m + 1, i),
        run[m].slots.contains_key(c),
        noted(run[m].slots[c].q),
    ensures
        noted(run[i].slots[c].q),
    decreases i,
{
    if m < i {
        let k = i - 1;
        assert(k + 1 == i);
        if k > m {
            assert(stays(run, c, m + 1, k)) by {
                assert forall|v: int| m + 1 <= v <= k implies (#[trigger] run[v]).slots.contains_key(c) by {}
            }
        }
        if k == m {
        } else {
            lemma_noted_on(h, cfg, run, units, m, k, c);
        }
        assert(run[k].slots.contains_key(c) && run[i].slots.contains_key(c));
        lemma_run_noted(h, cfg, run, units, k, c);
    }
}

/// The unit that ended it, and the place of the client's packet among the acts the unit began at.
#[verifier::spinoff_prover]
proof fn lemma_drain_found(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, c: ConnId, j: int, x: Addr, s: int) -> (mv: (int, int))
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        ms == whole(run, units, ls),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closing || run[i].slots[c].q.h3s.conn.v_phase_spec() is Draining,
        armed(run[i], c),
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
            &&& all_within(a, g.len() as int)
            &&& a.is_prefix_of(ms[j].acts)
            &&& 0 <= s <= a.len() && closed_by_us(g, a.take(s)) is None
            &&& took_far(a, s) && unended_left(g, cfg, ms[j], a, s) && (closed_by_them(g, a.take(s + 1)) || must_close(g, cfg, ms[j], a.take(s + 1)))
        }),
    ensures
        ({
            let (m, v) = mv;
            let b = led_of(run, units, i).0.ls[j].acts;
            &&& ends_unit(run, m, i, c)
            &&& run[m].slots.contains_key(c)
            &&& led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j && 0 <= j < led_of(run, units, m).0.ls.len()
            &&& led_of(run, units, m).0.ls[j].acts.len() <= v
            &&& took_far(b, v) && 0 < v < b.len()
            &&& strip(b.take(v)) == strip(whole_of(run, units, i)[j].take(s))
            &&& 0 < s < whole_of(run, units, i)[j].len()
        }),
{
    hide(server_ok_run);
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
    assert(0 < s < a.len() && a[s] is Opened && 0 < v < b.len() && b[v] is Opened && blank(b[v]) == blank(a[s])) by {
        assert(took_far(a, s));
        assert(took_far(b, v));
    }
    lemma_drain_late(h, cfg, run, units, ls, ms, i, m, c, v, j, x, s);
    (m, v)
}

/// The packet was not among the acts of the view the ending unit began at.
#[verifier::spinoff_prover]
proof fn lemma_drain_late(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, m: int, c: ConnId,
    v: int, j: int, x: Addr, s: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        ms == whole(run, units, ls),
        lives_told(h, cfg, ls),
        same_life(ls[j], ms[j]),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[i].slots.contains_key(c),
        run[m].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closing || run[i].slots[c].q.h3s.conn.v_phase_spec() is Draining,
        armed(run[i], c),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len() && j < ls.len() && j < ms.len(),
        0 <= j < led_of(run, units, m).0.ls.len(),
        reads_heard(h, ms[j]),
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            let b = led_of(run, units, i).0.ls[j].acts;
            &&& g.is_prefix_of(h) && g == h.take(g.len() as int) && g.len() <= h.len()
            &&& strip(a) == strip(b) && starts(a) && starts(b)
            &&& all_within(a, g.len() as int)
            &&& a.is_prefix_of(ms[j].acts)
            &&& 0 < s < a.len() && strip(b.take(v)) == strip(a.take(s))
            &&& a[s] is Opened && 0 < v < b.len() && b[v] is Opened && blank(b[v]) == blank(a[s])
            &&& closed_by_them(g, a.take(s + 1)) || must_close(g, cfg, ms[j], a.take(s + 1))
        }),
    ensures
        led_of(run, units, m).0.ls[j].acts.len() <= v,
{
    if v < led_of(run, units, m).0.ls[j].acts.len() {
        lemma_took_not_before(h, cfg, run, units, ls, ms, i, m, c, v, j, x, s);
    }
}

/// The unit that ended it left it not open, and no longer than its period.
#[verifier::spinoff_prover]
proof fn lemma_drain_left(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, c: ConnId, j: int, x: Addr, s: int) -> (m: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        ms == whole(run, units, ls),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closing || run[i].slots[c].q.h3s.conn.v_phase_spec() is Draining,
        armed(run[i], c),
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
            &&& all_within(a, g.len() as int)
            &&& a.is_prefix_of(ms[j].acts)
            &&& 0 <= s <= a.len() && closed_by_us(g, a.take(s)) is None
            &&& took_far(a, s) && unended_left(g, cfg, ms[j], a, s) && (closed_by_them(g, a.take(s + 1)) || must_close(g, cfg, ms[j], a.take(s + 1)))
        }),
        crate::home::homebody(run[i].hist, whole_of(run, units, i)[j], x),
    ensures
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        led_of(run, units, m).0.who.contains_key(c),
        left_in_time(run[i].hist, cfg, ms[j], whole_of(run, units, i)[j], s, run[m + 1].slots[c].q),
        unended_upto(run[i].hist, cfg, ms[j], whole_of(run, units, i)[j], s),
{
    hide(server_ok_run);
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    let (m, v) = lemma_drain_found(h, cfg, run, units, ls, ms, i, c, j, x, s);
    lemma_took_unended(h, cfg, run, units, ls, ms, i, m, c, v, j, x, s);
    lemma_left(h, cfg, run, units, ls, ms, i, m, c, v, j, x, s);
    m
}

/// At view `i` it is closing or draining still, and its timer is due within the period.
#[verifier::spinoff_prover]
proof fn lemma_drain_timer(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ms: Seq<Life>, i: int, m: int, c: ConnId, j: int, x: Addr, s: int) -> (u: u64)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[i].slots.contains_key(c),
        run[m].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closing || run[i].slots[c].q.h3s.conn.v_phase_spec() is Draining,
        run[i].slots[c].q.h3s.conn.lc.lc.choice_spec() ==> run[i].slots[c].q.h3s.conn.v_phase_spec() is Closing
            || run[i].slots[c].q.h3s.conn.v_closes() == 0,
        armed(run[i], c),
        led_of(run, units, m).0.who.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len() && j < ms.len(),
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
        left_in_time(run[i].hist, cfg, ms[j], whole_of(run, units, i)[j], s, run[m + 1].slots[c].q),
        run[i].hist.is_prefix_of(h),
        run[i].slots[c].q.h3s.conn.lc.lc.choice_spec() ==> closed_by_us(run[i].hist, whole_of(run, units, i)[j]) is None,
    ensures
        timer_of(run[i], c) == Some(u),
        run[i].slots[c].q.h3s.conn.lc.lc.deadline_spec() matches Some(d) && u <= d && d <= time_of(run[i].hist, whole_of(run, units, i)[j].take(s + 1))
            + ended_for(run[i].hist, cfg, ms[j], whole_of(run, units, i)[j].take(s + 1), true),
{
    hide(server_ok_run);
    let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
    let z = ms[j];
    let w = run[m + 1].slots[c].q;
    assert(stays(run, c, m + 1, i));
    assert(!(w.h3s.conn.v_phase_spec() is Open)) by {
        reveal(left_in_time);
    }
    lemma_run_still(h, cfg, run, units, m + 1, i, c);
    // a closing connection counts the closes its log has, and it has none
    if run[i].slots[c].q.h3s.conn.lc.lc.choice_spec() && run[i].slots[c].q.h3s.conn.v_phase_spec() is Closing {
        lemma_view_acts(h, cfg, run, units, ms, i, c, j, x, i);
        lemma_none_counted(h, cfg, run, units, m, i, c);
    }
    let d = run[i].slots[c].q.h3s.conn.lc.lc.deadline_spec();
    let end = time_of(g, a.take(s + 1)) + ended_for(g, cfg, z, a.take(s + 1), true);
    assert(d matches Some(y) && y <= end) by {
        reveal(left_in_time);
    }
    lemma_timer_by(run[i], c, d->0)
}

/// Either way the packet or the `Read` shows it.
#[verifier::spinoff_prover]
proof fn lemma_either_run(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, c: ConnId, j: int, x: Addr, s: int, t: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        ms == whole(run, units, ls),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closing || run[i].slots[c].q.h3s.conn.v_phase_spec() is Draining,
        armed(run[i], c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len() && j < ls.len() && j < ms.len(),
        reads_heard(h, ms[j]),
        same_life(ls[j], ms[j]) && ticks_ok(h, ls[j]),
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
        crate::home::homebody(run[i].hist, whole_of(run, units, i)[j], x),
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            let b = led_of(run, units, i).0.ls[j].acts;
            let ch = run[i].slots[c].q.h3s.conn.lc.lc.choice_spec();
            &&& g.is_prefix_of(h) && g == h.take(g.len() as int) && g.len() <= h.len()
            &&& strip(a) == strip(b) && starts(a) && starts(b)
            &&& all_within(a, g.len() as int)
            &&& a.is_prefix_of(ms[j].acts)
            &&& stayed_till(h, ms[j], a, g.len() as int, x)
            &&& s == t ==> {
                &&& ch ==> run[i].slots[c].q.h3s.conn.v_phase_spec() is Closing || run[i].slots[c].q.h3s.conn.v_closes() == 0
                &&& ch ==> closed_by_us(g, a) is None
                &&& 0 <= s <= a.len() && closed_by_us(g, a.take(s)) is None
                &&& took_far(a, s) && unended_left(g, cfg, ms[j], a, s) && (closed_by_them(g, a.take(s + 1)) || must_close(g, cfg, ms[j], a.take(s + 1)))
            }
            &&& s != t ==> !ch && shut_at(g, cfg, ms[j], a, s, t) && s < t
        }),
    ensures
        forall|tt: int| !#[trigger] owes(run[i].hist, cfg, ms[j], whole_of(run, units, i)[j], timer_of(run[i], c), Duty::Wake(tt)),
{
    hide(server_ok_run);
    if s == t {
        lemma_drain_run(h, cfg, run, units, ls, ms, i, c, j, x, s);
    } else {
        lemma_read_run(h, cfg, run, units, ls, ms, i, c, j, x, s, t);
    }
}

/// The case, over the run.
#[verifier::spinoff_prover]
proof fn lemma_drain_run(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, c: ConnId, j: int, x: Addr, s: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        ms == whole(run, units, ls),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closing || run[i].slots[c].q.h3s.conn.v_phase_spec() is Draining,
        run[i].slots[c].q.h3s.conn.lc.lc.choice_spec() ==> run[i].slots[c].q.h3s.conn.v_phase_spec() is Closing
            || run[i].slots[c].q.h3s.conn.v_closes() == 0,
        armed(run[i], c),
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
            &&& all_within(a, g.len() as int)
            &&& a.is_prefix_of(ms[j].acts)
            &&& run[i].slots[c].q.h3s.conn.lc.lc.choice_spec() ==> closed_by_us(g, a) is None
            &&& 0 <= s <= a.len() && closed_by_us(g, a.take(s)) is None
            &&& took_far(a, s) && unended_left(g, cfg, ms[j], a, s) && (closed_by_them(g, a.take(s + 1)) || must_close(g, cfg, ms[j], a.take(s + 1)))
        }),
        crate::home::homebody(run[i].hist, whole_of(run, units, i)[j], x),
    ensures
        forall|tt: int| !#[trigger] owes(run[i].hist, cfg, ms[j], whole_of(run, units, i)[j], timer_of(run[i], c), Duty::Wake(tt)),
{
    hide(server_ok_run);
    let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
    let z = ms[j];
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    lemma_run_len(h, cfg, run, units);
    let m = lemma_drain_left(h, cfg, run, units, ls, ms, i, c, j, x, s);
    lemma_drain_end(h, cfg, run, units, ms, i, m, c, j, x, s);
}

/// The timer of such a connection is no later than any end that its acts ask for, once the unit that ended it left it a period in time.
#[verifier::spinoff_prover]
proof fn lemma_drain_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ms: Seq<Life>, i: int, m: int, c: ConnId, j: int, x: Addr, s: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[i].slots.contains_key(c),
        run[m].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closing || run[i].slots[c].q.h3s.conn.v_phase_spec() is Draining,
        run[i].slots[c].q.h3s.conn.lc.lc.choice_spec() ==> run[i].slots[c].q.h3s.conn.v_phase_spec() is Closing
            || run[i].slots[c].q.h3s.conn.v_closes() == 0,
        armed(run[i], c),
        led_of(run, units, m).0.who.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len() && j < ms.len(),
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
        left_in_time(run[i].hist, cfg, ms[j], whole_of(run, units, i)[j], s, run[m + 1].slots[c].q),
        run[i].hist.is_prefix_of(h),
        run[i].hist == h.take(run[i].hist.len() as int),
        run[i].hist.len() <= h.len(),
        run[i].slots[c].q.h3s.conn.lc.lc.choice_spec() ==> closed_by_us(run[i].hist, whole_of(run, units, i)[j]) is None,
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            &&& all_within(a, g.len() as int)
            &&& a.is_prefix_of(ms[j].acts)
            &&& 0 <= s < a.len()
            &&& closed_by_them(g, a.take(s + 1)) || must_close(g, cfg, ms[j], a.take(s + 1))
            &&& unended_upto(g, cfg, ms[j], a, s)
        }),
        reads_heard(h, ms[j]),
    ensures
        forall|tt: int| !#[trigger] owes(run[i].hist, cfg, ms[j], whole_of(run, units, i)[j], timer_of(run[i], c), Duty::Wake(tt)),
{
    hide(server_ok_run);
    let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
    let u = lemma_drain_timer(h, cfg, run, units, ms, i, m, c, j, x, s);
    let d = run[i].slots[c].q.h3s.conn.lc.lc.deadline_spec();
    lemma_wake_none(h, g, cfg, ms[j], a, s, u, d->0 as int);
}

/// It was ending from act `s` on and not before: no end is earlier than the deadline, and the timer is no later.
#[verifier::spinoff_prover]
proof fn lemma_wake_none(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, z: Life, a: Seq<Act>, s: int, u: u64, d: int)
    requires
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(a, g.len() as int),
        a.is_prefix_of(z.acts),
        reads_heard(h, z),
        0 <= s < a.len(),
        closed_by_them(g, a.take(s + 1)) || must_close(g, cfg, z, a.take(s + 1)),
        unended_upto(g, cfg, z, a, s),
        u <= d <= time_of(g, a.take(s + 1)) + ended_for(g, cfg, z, a.take(s + 1), true),
    ensures
        forall|tt: int| !#[trigger] owes(g, cfg, z, a, Some(u), Duty::Wake(tt)),
{
    assert(ending(g, cfg, z, a)) by {
        if closed_by_them(g, a.take(s + 1)) {
            lemma_them_on(g, a, s + 1);
        } else {
            lemma_must_on(h, g, cfg, z, a, s + 1);
        }
    }
    assert(ending(g, cfg, z, a.take(s + 1)));
    assert forall|e: int| 0 <= e < s + 1 implies !ending(g, cfg, z, #[trigger] a.take(e)) by {}
    lemma_end_long(g, cfg, z, a, s + 1);
    assert forall|tt: int| !#[trigger] owes(g, cfg, z, a, Some(u), Duty::Wake(tt)) by {
        if due_at(g, cfg, z, a, tt) {
            assert(end_at(g, cfg, z, a, true) == Some(tt));
        }
    }
}

/// The client's packet that either case names, and the act that shows the end.
proof fn lemma_drain_place(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int) -> (st: (int, int))
    requires
        shut_by_packet(h, cfg, l, n) || shut_for_good(h, cfg, l, n),
    ensures
        ({
            let (g, a, s, t) = (h.take(n), until_tick(l, n)->0, st.0, st.1);
            &&& 0 <= s <= a.len() && closed_by_us(g, a.take(s)) is None
            &&& took_far(a, s) && unended_left(g, cfg, l, a, s)
            &&& s == t ==> closed_by_them(g, a.take(s + 1)) || must_close(g, cfg, l, a.take(s + 1))
            &&& s != t ==> shut_for_good(h, cfg, l, n) && shut_at(g, cfg, l, a, s, t) && s < t
        }),
{
    let (g, a) = (h.take(n), until_tick(l, n)->0);
    if shut_for_good(h, cfg, l, n) {
        let (s, t) = choose|s: int, t: int| #[trigger] shut_at(g, cfg, l, a, s, t);
        assert(0 <= s <= t < a.len()) by {
            assert(reads_on(a, s, t));
        }
        (s, t)
    } else {
        let s = choose|s: int| #[trigger] took_far(a, s) && unended_left(g, cfg, l, a, s) && (closed_by_them(g, a.take(s + 1)) || must_close(g, cfg, l, a.take(s + 1)));
        assert(0 <= s <= a.len()) by {
            assert(took_far(a, s));
        }
        if closed_by_us(g, a.take(s)) is Some {
            lemma_closed_stays(g, a, s, a.len() as int);
            assert(a.take(a.len() as int) =~= a);
        }
        (s, s)
    }
}

/// The case where only a later `Read` shows the end, over the run.
#[verifier::spinoff_prover]
proof fn lemma_read_run(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, c: ConnId, j: int, x: Addr, s: int, t: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        ms == whole(run, units, ls),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closing || run[i].slots[c].q.h3s.conn.v_phase_spec() is Draining,
        !run[i].slots[c].q.h3s.conn.lc.lc.choice_spec(),
        armed(run[i], c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len() && j < ls.len() && j < ms.len(),
        reads_heard(h, ms[j]),
        same_life(ls[j], ms[j]) && ticks_ok(h, ls[j]),
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
        crate::home::homebody(run[i].hist, whole_of(run, units, i)[j], x),
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            let b = led_of(run, units, i).0.ls[j].acts;
            &&& g.is_prefix_of(h) && g == h.take(g.len() as int) && g.len() <= h.len()
            &&& strip(a) == strip(b) && starts(a) && starts(b)
            &&& all_within(a, g.len() as int)
            &&& a.is_prefix_of(ms[j].acts)
            &&& stayed_till(h, ms[j], a, g.len() as int, x)
            &&& shut_at(g, cfg, ms[j], a, s, t) && s < t
        }),
    ensures
        forall|tt: int| !#[trigger] owes(run[i].hist, cfg, ms[j], whole_of(run, units, i)[j], timer_of(run[i], c), Duty::Wake(tt)),
{
    hide(server_ok_run);
    let (g, a, b) = (run[i].hist, whole_of(run, units, i)[j], led_of(run, units, i).0.ls[j].acts);
    let z = ms[j];
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    lemma_run_len(h, cfg, run, units);
    assert(a[0] is Opened || a[0] is Refused) by {
        lemma_led_heard(h, cfg, run, units, i);
        assert(ticks_ok(run[i].hist, led_of(run, units, i).0.ls[j]));
        assert(took_far(a, s));
        crate::strip::lemma_strip_len(a);
        crate::strip::lemma_strip_len(b);
    }
    assert(0 <= s <= a.len() && t < a.len()) by {
        assert(reads_on(a, s, t));
    }
    let m = crate::drain_read::lemma_read_left(h, cfg, run, units, ls, ms, i, c, j, x, s, t);
    lemma_drain_end(h, cfg, run, units, ms, i, m, c, j, x, t);
}

/// `Duty::Wake` of such a connection.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_wake_drain(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int)
    requires
        one_clock(h),
        told_ok(t, h, cfg, ls, ms),
        ms == whole(t.run, t.units, ls),
        lives_told(h, cfg, ls),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Closing || t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Draining,
        (t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Closing || t.r.views[k].slots[c].q.h3s.conn.v_closes() == 0)
            && shut_by_packet(h, cfg, ms[j], pos(t.r, k)) || !t.r.views[k].slots[c].q.h3s.conn.lc.lc.choice_spec() && shut_for_good(h, cfg, ms[j], pos(t.r, k)),
    ensures
        forall|tt: int| !#[trigger] owing(h, cfg, ms[j], pos(t.r, k), timer_of(t.r.views[k], c), Duty::Wake(tt)),
{
    hide(run_ok);
    let (run, units, i, n) = (t.run, t.units, t.at[k], pos(t.r, k));
    let a = until_tick(ms[j], n)->0;
    let g = h.take(n);
    let x = choose|x: Addr| #[trigger] stayed_till(h, ms[j], a, n, x);
    let (s, e) = lemma_drain_place(h, cfg, ms[j], n);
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
    crate::uses_took::lemma_lives(t, h, cfg, ls, ms, j);
    assert(server_ok_run(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(told_ok);
    }
    crate::uses_ended::lemma_home_clocked(h, cfg, run, units, ls, i, j, ms[j], a, x);
    lemma_either_run(h, cfg, run, units, ls, ms, i, c, j, x, s, e);
    assert forall|tt: int| !#[trigger] owing(h, cfg, ms[j], pos(t.r, k), timer_of(v, c), Duty::Wake(tt)) by {
        reveal(owing);
        assert(!owes(g, cfg, ms[j], a, timer_of(v, c), Duty::Wake(tt)));
    }
}

/// Its timer is due within the period, our close restarting it or not.
#[verifier::spinoff_prover]
proof fn lemma_answer_timer(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ms: Seq<Life>, i: int, m: int, c: ConnId, j: int, x: Addr, s: int, e: int) -> (u: u64)
    requires
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[i].slots.contains_key(c),
        run[m].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closing || run[i].slots[c].q.h3s.conn.v_phase_spec() is Draining,
        armed(run[i], c),
        led_of(run, units, m).0.who.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len() && j < ms.len(),
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
        clocked(h, ms[j]),
        run[i].hist.is_prefix_of(h) && run[i].hist == h.take(run[i].hist.len() as int),
        all_within(whole_of(run, units, i)[j], run[i].hist.len() as int),
        whole_of(run, units, i)[j].is_prefix_of(ms[j].acts),
        closes_for(run[i].hist, whole_of(run, units, i)[j], s, e),
        left_in_time(run[i].hist, cfg, ms[j], whole_of(run, units, i)[j], s, run[m + 1].slots[c].q),
    ensures
        timer_of(run[i], c) == Some(u),
        u <= time_of(run[i].hist, whole_of(run, units, i)[j].take(s + 1)) + ended_for(run[i].hist, cfg, ms[j], whole_of(run, units, i)[j].take(s + 1), true),
{
    hide(server_ok_run);
    let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
    let t1 = time_of(g, a.take(e));
    let q = run[m + 1].slots[c].q;
    let pto = q.h3s.conn.v_pto_spec();
    lemma_run_len(h, cfg, run, units);
    assert(stays(run, c, m, i)) by {
        assert forall|k: int| m <= k <= i implies (#[trigger] run[k]).slots.contains_key(c) by {
            if k > m {
                assert(stays(run, c, m + 1, i));
            }
        }
    }
    lemma_views_in_time(h, cfg, run, units, ms, i, m, c, j, x, e);
    lemma_open_noted(h, cfg, run, units, m, c);
    lemma_run_noted(h, cfg, run, units, m, c);
    assert(held(q, pto, t1)) by {
        reveal(held);
        reveal(noted);
        reveal(left_in_time);
    }
    assert(stays(run, c, m + 1, i));
    lemma_run_held(h, cfg, run, units, m + 1, i, c, pto, t1);
    let d = run[i].slots[c].q.h3s.conn.lc.lc.deadline_spec();
    assert(d matches Some(y) && y <= spec_sat_add(t1, spec_sat3(pto))) by {
        reveal(held);
    }
    assert(3 * pto <= ended_for(g, cfg, ms[j], a.take(s + 1), true)) by {
        reveal(left_in_time);
    }
    lemma_timer_by(run[i], c, d->0)
}

/// The case of our answer, over the run.
#[verifier::spinoff_prover]
proof fn lemma_answer_run(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, c: ConnId, j: int, x: Addr, s: int, e: int)
    requires
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        ms == whole(run, units, ls),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closing || run[i].slots[c].q.h3s.conn.v_phase_spec() is Draining,
        armed(run[i], c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len() && j < ls.len() && j < ms.len(),
        reads_heard(h, ms[j]),
        same_life(ls[j], ms[j]) && ticks_ok(h, ls[j]),
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
        clocked(h, ms[j]),
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            let b = led_of(run, units, i).0.ls[j].acts;
            &&& g.is_prefix_of(h) && g == h.take(g.len() as int) && g.len() <= h.len()
            &&& strip(a) == strip(b) && starts(a) && starts(b)
            &&& all_within(a, g.len() as int)
            &&& a.is_prefix_of(ms[j].acts)
            &&& closes_for(g, a, s, e)
            &&& took_far(a, s) && unended_left(g, cfg, ms[j], a, s) && (closed_by_them(g, a.take(s + 1)) || must_close(g, cfg, ms[j], a.take(s + 1)))
        }),
        crate::home::homebody(run[i].hist, whole_of(run, units, i)[j], x),
    ensures
        forall|tt: int| !#[trigger] owes(run[i].hist, cfg, ms[j], whole_of(run, units, i)[j], timer_of(run[i], c), Duty::Wake(tt)),
{
    hide(server_ok_run);
    let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
    let z = ms[j];
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    let m = lemma_drain_left(h, cfg, run, units, ls, ms, i, c, j, x, s);
    let u = lemma_answer_timer(h, cfg, run, units, ms, i, m, c, j, x, s, e);
    lemma_wake_none(h, g, cfg, z, a, s, u, u as int);
}

/// `Duty::Wake` of such a connection.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_wake_answered(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int)
    requires
        one_clock(h),
        told_ok(t, h, cfg, ls, ms),
        ms == whole(t.run, t.units, ls),
        lives_told(h, cfg, ls),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Closing || t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Draining,
        answered_at_once(h, cfg, ms[j], pos(t.r, k)),
    ensures
        forall|tt: int| !#[trigger] owing(h, cfg, ms[j], pos(t.r, k), timer_of(t.r.views[k], c), Duty::Wake(tt)),
{
    let (run, units, i, n) = (t.run, t.units, t.at[k], pos(t.r, k));
    let a = until_tick(ms[j], n)->0;
    let g = h.take(n);
    let x = choose|x: Addr| #[trigger] stayed_till(h, ms[j], a, n, x);
    let (s, e) = choose|s: int, e: int| #[trigger] closes_for(g, a, s, e) && took_far(a, s) && unended_left(g, cfg, ms[j], a, s)
        && (closed_by_them(g, a.take(s + 1)) || must_close(g, cfg, ms[j], a.take(s + 1)));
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
    crate::uses_took::lemma_lives(t, h, cfg, ls, ms, j);
    assert(server_ok_run(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(told_ok);
    }
    crate::uses_ended::lemma_home_clocked(h, cfg, run, units, ls, i, j, ms[j], a, x);
    lemma_answer_run(h, cfg, run, units, ls, ms, i, c, j, x, s, e);
    assert forall|tt: int| !#[trigger] owing(h, cfg, ms[j], pos(t.r, k), timer_of(v, c), Duty::Wake(tt)) by {
        reveal(owing);
        assert(!owes(g, cfg, ms[j], a, timer_of(v, c), Duty::Wake(tt)));
    }
}

} // verus!
