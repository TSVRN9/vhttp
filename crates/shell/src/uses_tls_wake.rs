//! `Duty::Wake` of a connection that is Closing or Draining and that TLS ended (an ALPN or transport parameter mismatch, a refused
//! ClientHello), with our CONNECTION_CLOSE sent or not: the unit that failed the handshake left the period three PTOs from its clock read,
//! by the one path's PTO as the acts until the failure give it, and no such close is one the server was free not to send, so nothing
//! moves the period's end (RFC 9000 §10.2). So the server's timer is no later than the time `master::end_at` gives. Part of what
//! `uses_rest::lives_asleep_rest` asked (row moves-lift).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::fair::view_sound;
use crate::gone::*;
use crate::gone_idle::clocked;
use crate::gone_kept::*;
use crate::gone_told::*;
use crate::gone_tls::*;
use crate::gone_wake::*;
use crate::home::*;
use crate::home_ack::one_addr;
use crate::home_rtt::*;
use crate::home_unit::acts_as;
use crate::slept::lemma_went_on;
use crate::lives::*;
use crate::master::*;
use crate::moves::*;
use crate::outs::lives_told;
use crate::resting::lemma_run_len;
use crate::still::{all_within, lemma_folds_then, within};
use crate::strip::*;
use crate::theorem::*;
use crate::turn_lives::leads;
use crate::uses_drain::{lemma_run_still, lemma_wake_none, left_in_time, still_ends};
use crate::uses_ended::*;
use crate::uses_tls::*;
use crate::uses_wake::{lemma_one_path, lemma_timer_by, lemma_view_acts};
use crate::wake::{armed, timer_of};
use crate::woven::*;
use quic::api::recovery::rtt_base;
use quic::datagram::PathId;
use quic::lifecycle::{spec_sat3, spec_sat_add};
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

/// The connection that unit `m` ended has its client's one path.
#[verifier::spinoff_prover]
proof fn lemma_broke_one(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ms: Seq<Life>, i: int, m: int, c: ConnId, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[i].slots.contains_key(c),
        run[m + 1].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
    ensures
        forall|q: PathId| #[trigger] run[m + 1].slots[c].addrs.contains_key(q) <==> q == 0,
{
    hide(server_ok_run);
    if run[m].slots.contains_key(c) {
        lemma_stays_from(run, c, m, i);
        lemma_who_back(h, cfg, run, units, m, i, c);
        lemma_one_path(h, cfg, run, units, ms, i, m, c, m, j, x);
    } else {
        lemma_unit_of(h, cfg, run, units, m);
        lemma_born_is(run[m], units[m], run[m + 1], led_of(run, units, m).0, c);
        let from = units[m]->Datagram_from;
        assert(one_addr(run[m + 1].slots[c].addrs, 0, from));
    }
}

/// A connection that its first datagram opened and ended: no clock read is among the acts of its life of that unit.
#[verifier::spinoff_prover]
proof fn lemma_broke_born_led(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        !run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
    ensures
        crate::shut_ticks::tickless(led_of(run, units, m + 1).0.ls[j].acts),
{
    hide(server_ok_run);
    let (old, u, new) = (run[m], units[m], run[m + 1]);
    let (w, w2) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
    lemma_went_on(h, cfg, run, units, m);
    lemma_unit_of(h, cfg, run, units, m);
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(crate::slept::went_on);
    }
    let ss = lemma_born_acts(old, u, new, w, w2, c);
    assert(j == w.ls.len());
    let y = crate::shut_ticks::lemma_unit_ticks(h, cfg, run, units, m, j);
    assert(!y);
    assert(w2.ls[j].acts.skip(0) =~= w2.ls[j].acts);
}

/// ... nor among the whole of its acts.
#[verifier::spinoff_prover]
proof fn lemma_broke_born(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        !run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
    ensures
        forall|v: int| 0 <= v < whole_of(run, units, m + 1)[j].len() ==> !((#[trigger] whole_of(run, units, m + 1)[j][v]) is Tick),
{
    hide(server_ok_run);
    lemma_broke_born_led(h, cfg, run, units, m, c, j);
    let b = led_of(run, units, m + 1).0.ls[j].acts;
    let f = whole_of(run, units, m + 1)[j];
    lemma_wholes_upto(h, cfg, run, units, m, m + 1);
    assert(strip(f) == strip(b) && j < whole_of(run, units, m + 1).len()) by {
        reveal(wholes);
    }
    assert forall|v: int| 0 <= v < f.len() implies !((#[trigger] f[v]) is Tick) by {
        if f[v] is Tick {
            let n = crate::blind_rest::lemma_act_in(f, b, v);
            assert(b[n] is Tick);
            reveal(crate::shut_ticks::tickless);
        }
    }
}

/// The failure showed no earlier than the clock read that the failing unit started from.
#[verifier::spinoff_prover]
proof fn lemma_broke_time(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ms: Seq<Life>, i: int, m: int, c: ConnId, j: int, x: Addr, e: int)
    requires
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[i].slots.contains_key(c),
        run[m + 1].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len() && j < ms.len(),
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
        clocked(h, ms[j]),
        run[i].hist.is_prefix_of(h) && run[i].hist == h.take(run[i].hist.len() as int),
        all_within(whole_of(run, units, i)[j], run[i].hist.len() as int),
        whole_of(run, units, i)[j].is_prefix_of(ms[j].acts),
        whole_of(run, units, m + 1)[j].len() <= whole_of(run, units, i)[j].len(),
        whole_of(run, units, i)[j].take(whole_of(run, units, m + 1)[j].len() as int) == whole_of(run, units, m + 1)[j],
        0 < e <= whole_of(run, units, m + 1)[j].len(),
        run[m].slots.contains_key(c) ==> whole_of(run, units, m)[j].len() <= e,
        time_of(run[i].hist, whole_of(run, units, m + 1)[j]) == run[m].last_now,
    ensures
        run[m].last_now <= time_of(run[i].hist, whole_of(run, units, i)[j].take(e)),
{
    hide(server_ok_run);
    let (g, a, f) = (run[i].hist, whole_of(run, units, i)[j], whole_of(run, units, m + 1)[j]);
    let z = ms[j];
    let b = a.take(e);
    assert(b =~= f.take(e));
    if run[m].slots.contains_key(c) {
        lemma_stays_from(run, c, m, i);
        lemma_view_acts(h, cfg, run, units, ms, i, c, j, x, m);
        let f0 = whole_of(run, units, m)[j];
        let n = f0.len() as int;
        if n > 0 {
            assert(z.acts.take(n) =~= f0) by {
                assert(a.take(n) == f0);
                assert forall|v: int| 0 <= v < n implies z.acts.take(n)[v] == f0[v] by {
                    assert(a.take(n)[v] == a[v]);
                    assert(a[v] == z.acts.take(a.len() as int)[v]);
                }
            }
            assert(z.acts.take(e) =~= b) by {
                assert forall|v: int| 0 <= v < e implies z.acts.take(e)[v] == b[v] by {
                    assert(a[v] == z.acts.take(a.len() as int)[v]);
                }
            }
            crate::gone_idle::lemma_time_on(h, z, n, e);
            assert(all_within(f0, g.len() as int)) by {
                assert forall|v: int| 0 <= v < n implies within(#[trigger] f0[v], g.len() as int) by {
                    assert(a.take(n)[v] == a[v]);
                }
            }
            assert(all_within(b, g.len() as int)) by {
                assert forall|v: int| 0 <= v < b.len() implies within(#[trigger] b[v], g.len() as int) by {
                    assert(b[v] == a[v]);
                }
            }
            lemma_folds_then(h, g, cfg, z, f0);
            lemma_folds_then(h, g, cfg, z, b);
        } else {
            assert(time_of(g, f0) == 0);
        }
    } else {
        lemma_broke_born(h, cfg, run, units, m, c, j);
        assert(b.is_prefix_of(f)) by {
            assert(f.take(b.len() as int) =~= b);
        }
        crate::when_came::lemma_time_still(g, b, f);
    }
}

/// The longest PTO of acts that begin with a packet is no shorter than the PTO of the path that it came from.
proof fn lemma_longest_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: nat, at: int)
    requires
        1 <= n <= a.len(),
        (a[0] matches Act::Opened { at: y, .. } && y == at) || (a[0] matches Act::Refused { at: y, .. } && y == at),
    ensures
        longest_ptos(h, cfg, l, a, n) >= 3 * rtt_base(rtt(h, cfg, l, a, ev_peer(h[at])), their_mad(tls(h, cfg, l, a).1), PacketKind::OneRtt),
    decreases n,
{
    reveal_with_fuel(longest_ptos, 2);
    if n > 1 {
        lemma_longest_first(h, cfg, l, a, (n - 1) as nat, at);
    }
}

/// Three of the PTOs that the unit left are no more than the acts until the failure say that the connection is kept.
#[verifier::spinoff_prover]
proof fn lemma_broke_kept(g: Seq<Ev>, cfg: SpecConfig, z: Life, a: Seq<Act>, e: int, x: Addr, n: SpecSlot, now: u64)
    requires
        a.len() > 0 && (a[0] is Opened || a[0] is Refused),
        homebody(g, a, x),
        tls_failed_at(g, cfg, z, a, e),
        period_of(n, tls(g, cfg, z, a.take(e)).1, rtt(g, cfg, z, a.take(e), x), now),
        crate::slot_paths::slot_on_paths(n),
        forall|q: PathId| #[trigger] n.addrs.contains_key(q) <==> q == 0,
    ensures
        3 * n.q.h3s.conn.v_pto_spec() <= ended_for(g, cfg, z, a.take(e), true),
{
    let b = a.take(e);
    assert(!ending(g, cfg, z, a.take(e - 1)));
    assert(a.take(e - 1) =~= b.drop_last());
    assert(b.last() is Tls) by {
        if !(b.last() is Tls) {
            assert(tls(g, cfg, z, b) == tls(g, cfg, z, b.drop_last()));
            lemma_failed_ends(g, cfg, z, b.drop_last());
        }
    }
    assert(b[0] == a[0]);
    let at = if a[0] is Opened { a[0]->Opened_at } else { a[0]->Refused_at };
    assert(ev_peer(g[at]) == x) by {
        reveal(homebody);
        assert(home_act(g, a[0], x));
    }
    lemma_longest_first(g, cfg, z, b, b.len(), at);
    assert(ended_for(g, cfg, z, b, true) == longest_ptos(g, cfg, z, b, b.len()));
    assert(n.q.h3s.conn.v_pto_spec() == rtt_base(rtt(g, cfg, z, b, x), their_mad(tls(g, cfg, z, b).1), PacketKind::OneRtt)) by {
        reveal(period_of);
        reveal(est_after);
        crate::pto_one::lemma_pto_one(n);
    }
}

/// The period that the failing unit left ends in time.
#[verifier::spinoff_prover]
proof fn lemma_broke_left(g: Seq<Ev>, cfg: SpecConfig, z: Life, a: Seq<Act>, e: int, x: Addr, n: SpecSlot, now: u64)
    requires
        0 < e <= a.len(),
        !(n.q.h3s.conn.v_phase_spec() is Open),
        period_of(n, tls(g, cfg, z, a.take(e)).1, rtt(g, cfg, z, a.take(e), x), now),
        3 * n.q.h3s.conn.v_pto_spec() <= ended_for(g, cfg, z, a.take(e), true),
        now <= time_of(g, a.take(e)),
    ensures
        left_in_time(g, cfg, z, a, e - 1, n.q),
        n.q.h3s.conn.v_phase_spec() is Closing || n.q.h3s.conn.v_phase_spec() is Draining ==> n.q.h3s.conn.lc.lc.deadline_spec() is Some,
{
    assert(a.take(e - 1 + 1) =~= a.take(e));
    reveal(period_of);
    reveal(left_in_time);
}

/// The period that the failing unit left ends in time, over the run.
#[verifier::spinoff_prover]
proof fn lemma_broke_place(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ms: Seq<Life>, i: int, m: int, c: ConnId, j: int, x: Addr, e: int)
    requires
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        ends_unit(run, m, i, c),
        run[i].slots.contains_key(c),
        run[m + 1].slots.contains_key(c),
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len() && j < ms.len(),
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
        tps_as(led_of(run, units, i).0, ms),
        stayed(h, led_of(run, units, i).0, j, x),
        clocked(h, ms[j]),
        run[i].hist.is_prefix_of(h) && run[i].hist == h.take(run[i].hist.len() as int),
        all_within(whole_of(run, units, i)[j], run[i].hist.len() as int),
        whole_of(run, units, i)[j].is_prefix_of(ms[j].acts),
        whole_of(run, units, m + 1)[j].len() <= whole_of(run, units, i)[j].len(),
        whole_of(run, units, i)[j].take(whole_of(run, units, m + 1)[j].len() as int) == whole_of(run, units, m + 1)[j],
        0 < e <= whole_of(run, units, m + 1)[j].len(),
        run[m].slots.contains_key(c) ==> whole_of(run, units, m)[j].len() <= e,
        time_of(run[i].hist, whole_of(run, units, m + 1)[j]) == run[m].last_now,
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            &&& a.len() > 0 && (a[0] is Opened || a[0] is Refused)
            &&& homebody(g, a, x)
            &&& tls_failed_at(g, cfg, ms[j], a, e)
            &&& period_of(run[m + 1].slots[c], tls(g, cfg, ms[j], a.take(e)).1, rtt(g, cfg, ms[j], a.take(e), x), run[m].last_now)
        }),
    ensures
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            let q = run[m + 1].slots[c].q;
            &&& left_in_time(g, cfg, ms[j], a, e - 1, q)
            &&& q.h3s.conn.v_phase_spec() is Closing || q.h3s.conn.v_phase_spec() is Draining ==> q.h3s.conn.lc.lc.deadline_spec() is Some
        }),
{
    hide(server_ok_run);
    let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
    let z = ms[j];
    let n = run[m + 1].slots[c];
    lemma_broke_time(h, cfg, run, units, ms, i, m, c, j, x, e);
    lemma_broke_one(h, cfg, run, units, ms, i, m, c, j, x);
    lemma_slot_at(h, cfg, run, units, m + 1, c);
    lemma_broke_kept(g, cfg, z, a, e, x, n, run[m].last_now);
    lemma_broke_left(g, cfg, z, a, e, x, n, run[m].last_now);
}

/// What the unit that failed the handshake left at view `m + 1`, and the acts of view `i` until the failure.
#[verifier::spinoff_prover]
proof fn lemma_broke_period(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, c: ConnId, j: int, x: Addr, e: int)
    -> (m: int)
    requires
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        ms == whole(run, units, ls),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        !(run[i].slots[c].q.h3s.conn.v_phase_spec() is Open),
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
            &&& stayed_till(h, ms[j], a, g.len() as int, x)
            &&& tls_failed_at(g, cfg, ms[j], a, e) && quiet_end(g, a, e)
        }),
    ensures
        run_ok(h, cfg, run, units),
        0 <= m < i,
        run[m + 1].slots.contains_key(c),
        stays(run, c, m + 1, i),
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        0 < e <= whole_of(run, units, i)[j].len(),
        ({
            let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
            &&& a.len() > 0 && (a[0] is Opened || a[0] is Refused)
            &&& homebody(g, a, x)
            &&& left_in_time(g, cfg, ms[j], a, e - 1, run[m + 1].slots[c].q)
            &&& run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Closing || run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Draining
                ==> run[m + 1].slots[c].q.h3s.conn.lc.lc.deadline_spec() is Some
        }),
{
    hide(server_ok_run);
    let (g, a) = (run[i].hist, whole_of(run, units, i)[j]);
    let z = ms[j];
    let m = lemma_tls_acts(h, cfg, run, units, ls, ms, i, c, j, x, e);
    lemma_left(h, cfg, run, units, ms, i, m, c, j, x, e);
    let f = whole_of(run, units, m + 1)[j];
    let n = run[m + 1].slots[c];
    assert(run[m + 1].slots.contains_key(c) && !(n.q.h3s.conn.v_phase_spec() is Open)) by {
        assert(stays(run, c, m + 1, i));
    }
    lemma_who_back(h, cfg, run, units, m + 1, i, c);
    lemma_has_life(h, cfg, run, units, m + 1, j);
    lemma_broke_place(h, cfg, run, units, ms, i, m, c, j, x, e);
    m
}

/// A period left in time, that nothing has moved since, is over in time: no `Wake` is due after it.
#[verifier::spinoff_prover]
proof fn lemma_broke_over(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, z: Life, i: int, m: int, c: ConnId, a: Seq<Act>, e: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < i < units.len(),
        stays(run, c, m + 1, i),
        run[m + 1].slots.contains_key(c),
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closing || run[i].slots[c].q.h3s.conn.v_phase_spec() is Draining,
        !run[i].slots[c].q.h3s.conn.lc.lc.choice_spec(),
        armed(run[i], c),
        reads_heard(h, z),
        run[i].hist == h.take(run[i].hist.len() as int) && run[i].hist.len() <= h.len(),
        all_within(a, run[i].hist.len() as int),
        a.is_prefix_of(z.acts),
        0 < e <= a.len(),
        tls_failed_at(run[i].hist, cfg, z, a, e),
        left_in_time(run[i].hist, cfg, z, a, e - 1, run[m + 1].slots[c].q),
        run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Closing || run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Draining
            ==> run[m + 1].slots[c].q.h3s.conn.lc.lc.deadline_spec() is Some,
    ensures
        forall|tt: int| !#[trigger] owes(run[i].hist, cfg, z, a, timer_of(run[i], c), Duty::Wake(tt)),
{
    hide(server_ok_run);
    let g = run[i].hist;
    // nothing moves the period's end
    lemma_run_still(h, cfg, run, units, m + 1, i, c);
    let v = run[i].slots[c].q.h3s.conn;
    let d = v.lc.lc.deadline_spec();
    assert(a.take(e - 1 + 1) =~= a.take(e));
    assert(d matches Some(y) && y <= time_of(g, a.take(e)) + ended_for(g, cfg, z, a.take(e), true)) by {
        reveal(left_in_time);
    }
    let u = lemma_timer_by(run[i], c, d->0);
    assert(must_close(g, cfg, z, a.take(e))) by {
        assert(must_end(g, cfg, z, a.take(e)));
    }
    assert(unended_upto(g, cfg, z, a, e - 1));
    lemma_wake_none(h, g, cfg, z, a, e - 1, u, d->0 as int);
}

/// What the run says of a connection that TLS ended, at a view where it is closing or draining for a close it had to make.
#[verifier::spinoff_prover]
proof fn lemma_broke_run(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, c: ConnId, j: int, x: Addr, e: int)
    requires
        one_clock(h),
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
            &&& stayed_till(h, ms[j], a, g.len() as int, x)
            &&& tls_failed_at(g, cfg, ms[j], a, e) && quiet_end(g, a, e)
        }),
    ensures
        forall|tt: int| !#[trigger] owes(run[i].hist, cfg, ms[j], whole_of(run, units, i)[j], timer_of(run[i], c), Duty::Wake(tt)),
{
    hide(server_ok_run);
    let m = lemma_broke_period(h, cfg, run, units, ls, ms, i, c, j, x, e);
    lemma_broke_over(h, cfg, run, units, ms[j], i, m, c, whole_of(run, units, i)[j], e);
}

/// A connection that TLS ended owes no `Wake` at a clock read: its period ends in time.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_wake_broke(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int)
    requires
        one_clock(h),
        told_ok(t, h, cfg, ls, ms),
        ms == whole(t.run, t.units, ls),
        lives_told(h, cfg, ls),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Closing || t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Draining,
        !t.r.views[k].slots[c].q.h3s.conn.lc.lc.choice_spec(),
        tls_broke_shut(h, cfg, ms[j], pos(t.r, k)),
    ensures
        forall|tt: int| !#[trigger] owing(h, cfg, ms[j], pos(t.r, k), timer_of(t.r.views[k], c), Duty::Wake(tt)),
{
    hide(run_ok);
    let (run, units, i, n) = (t.run, t.units, t.at[k], pos(t.r, k));
    let a = until_tick(ms[j], n)->0;
    let g = h.take(n);
    let x = choose|x: Addr| #[trigger] stayed_till(h, ms[j], a, n, x);
    let e = choose|e: int| #[trigger] tls_failed_at(g, cfg, ms[j], a, e) && quiet_end(g, a, e);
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
    lemma_broke_run(h, cfg, run, units, ls, ms, i, c, j, x, e);
    assert forall|tt: int| !#[trigger] owing(h, cfg, ms[j], n, timer_of(v, c), Duty::Wake(tt)) by {
        reveal(owing);
        assert(!owes(g, cfg, ms[j], a, timer_of(v, c), Duty::Wake(tt)));
    }
}

} // verus!
