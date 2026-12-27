//! `master::gone_waited` of the server's own lives, with loss recovery's acts: a connection to one address that timed out had been idle for its
//! idle timeout and for three probe timeouts, backoff and all (RFC 9000 §10.1). gone_told.rs has the unit whose timer closed it; the timer
//! counts by the connection's recovery, which is the acts' (`home_rtt`, `home_tally`; slept.rs's `times_seen` and `tps_seen`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind_gone::{lemma_blind_works, lemma_moved, lemma_rest_else, lemma_rest_last};
use crate::exact::*;
use crate::gone::*;
use crate::gone_told::*;
use crate::heard::*;
use crate::home_ack::*;
use crate::home_fired::viewed;
use crate::home_rtt::*;
use crate::home_run::*;
use crate::idled::{idled_at, lemma_idled};
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::slept::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
use quic::api::recovery::{pto_period_spec, rtt_base};
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::unfold::*;
use quic::api_spec::evict::slots;
use quic::api_spec::ld_run::clamped;
use quic::api_spec::p10a::hs_deadline;
use quic::datagram::PathId;
use quic::payload::PacketKind;
use quic::recovery::sat_shl;
use quic::route::ConnId;
use vstd::arithmetic::power2::{lemma2_to64, lemma_pow2_unfold, pow2};

verus! {

// =====================================================================================================================
// The connection's probe timeout, from below
// =====================================================================================================================

/// A backoff that does not reach the end of the clock is exact.
proof fn lemma_shl_exact(v: u64, n: nat)
    ensures
        sat_shl(v, n) == u64::MAX || sat_shl(v, n) == v * pow2(n),
    decreases n,
{
    if n == 0 {
        assert(pow2(0) == 1) by {
            lemma2_to64();
        }
        assert(v * 1 == v);
    } else {
        let m = (n - 1) as nat;
        lemma_shl_exact(v, m);
        lemma_pow2_unfold(n);
        assert(v * (2 * pow2(m)) == 2 * (v * pow2(m))) by (nonlinear_arith);
        assert(sat_shl(v, n) == quic::recovery::sat_add(sat_shl(v, m), sat_shl(v, m)));
    }
}

/// The probe timeout of a connection to `x`: no less than the acts' for that path, with its backoff.
#[verifier::spinoff_prover]
proof fn lemma_slot_pto_low(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, a: Seq<Act>, now: u64, x: Addr)
    requires
        quic::api::conn::conn_inv(s.q.h3s.conn),
        counts_seen(h, cfg, l, a, s, now, x),
        crate::slot_paths::slot_on_paths(s),
        s.q.h3s.conn.v_phase_spec() is Open,
    ensures
        s.q.h3s.conn.v_pto_spec() == u64::MAX || s.q.h3s.conn.v_pto_spec() >= rtt_base(rtt(h, cfg, l, a, x), s.q.h3s.conn.v_peer_mad_spec(), PacketKind::OneRtt)
            * pow2(pto_count(h, cfg, l, a)),
{
    reveal(counts_seen);
    let k = s.q.h3s.conn;
    let v = k.ld.now_state().v;
    assert(k.rs == Some(v)) by {
        reveal(quic::conn::conn_ld_ok);
    }
    assert(v.rtt[0] == rtt(h, cfg, l, a, x)) by {
        reveal(home_slot);
        reveal(crate::home::sync);
    }
    lemma_unfold_v_pto_spec(k);
    let ps = k.paths.paths;
    let p = ps.active_spec();
    ps.lemma_wf();
    assert(ps.has(p));
    assert(p == 0) by {
        quic::api_spec::conn_paths::lemma_conn_paths(k);
        assert(s.addrs.dom().contains(p));
        reveal(home_slot);
    }
    let i = choose|i: int| 0 <= i < ps.ids().len() && ps.ids()[i] == p;
    let ids = slots(ps.ids());
    assert(ids[i] == 0);
    quic::conn::lemma_pto_max_ge(v, ids, k.v_peer_mad_spec(), i);
    lemma_shl_exact(rtt_base(rtt(h, cfg, l, a, x), k.v_peer_mad_spec(), PacketKind::OneRtt), pto_count(h, cfg, l, a));
}

// =====================================================================================================================
// The timer
// =====================================================================================================================

/// The acts `a` tell how long slot `s` waits: its times, its parameters and its probe timeout.
#[verifier::opaque]
pub open spec fn slot_seen(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: SpecSlot, now: u64, x: Addr) -> bool {
    &&& quic::api::conn::conn_inv(s.q.h3s.conn)
    &&& counts_seen(h, cfg, l, a, s, now, x)
    &&& times_seen(h, a, s)
    &&& tps_seen(h, cfg, l, a, s.q)
    &&& crate::slot_paths::slot_on_paths(s)
    &&& hs_at(s)
    &&& crate::dropped::slot_sound(s.q)
    &&& s.q.h3s.conn.v_phase_spec() is Open
}

/// Three times the probe timeout `p` waited, or the idle timeout `t` advertised: `idle_end`.
#[verifier::spinoff_prover]
proof fn lemma_idle_from(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, p: u64, t: u64, now: u64)
    requires
        current_path(h, cfg, l, a) == x,
        p == u64::MAX || p >= rtt_base(rtt(h, cfg, l, a, x), their_mad(tls(h, cfg, l, a).1), PacketKind::OneRtt) * pow2(pto_count(h, cfg, l, a)),
        t > 0,
        ({
            let (u, y) = (cfg.params@.max_idle_timeout, their_tp(tls(h, cfg, l, a).1).max_idle_timeout);
            t == if u == 0 { y } else if y == 0 || u < y { u } else { y }
        }),
        now == u64::MAX || now >= last_active(h, a) + t * 1000 && now >= last_active(h, a) + 3 * p,
    ensures
        now == u64::MAX || (idle_end(h, cfg, l, a) matches Some(d) && d <= now),
{
    let (base, q) = (rtt_base(rtt(h, cfg, l, a, x), their_mad(tls(h, cfg, l, a).1), PacketKind::OneRtt), pow2(pto_count(h, cfg, l, a)));
    lemma_three(h, cfg, l, a, x);
    lemma_thrice(base as int, q as int);
}

pub proof fn lemma_three(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr)
    requires
        current_path(h, cfg, l, a) == x,
    ensures
        three_ptos(h, cfg, l, a) == 3 * rtt_base(rtt(h, cfg, l, a, x), their_mad(tls(h, cfg, l, a).1), PacketKind::OneRtt),
{
}

proof fn lemma_thrice(b: int, q: int)
    ensures
        (3 * b) * q == 3 * (b * q),
{
    assert((3 * b) * q == 3 * (b * q)) by (nonlinear_arith);
}

/// What the connection's two deadlines are, in numbers.
#[verifier::spinoff_prover]
proof fn lemma_deadline_open(k: SpecConn, now: u64)
    requires
        k.v_phase_spec() is Open,
        k.v_deadline_passed(now),
    ensures
        ({
            let u = k.hs.local_tp@.max_idle_timeout;
            let y = match k.hs.peer_tp { Some(t) => t@.max_idle_timeout, None => 0u64 };
            let t = if u == 0 { y } else if y == 0 || u < y { u } else { y };
            ||| now == u64::MAX
            ||| t > 0 && now >= k.lc.idle.last + t * 1000 && now >= k.lc.idle.last + 3 * k.v_pto_spec()
            ||| !k.live.complete && now >= k.v_hs_dl_spec()
        }),
{
    lemma_unfold_v_deadline_passed(k, now);
    lemma_unfold_v_phase_spec(k);
    lemma_unfold_v_idle_term(k);
    lemma_unfold_v_hs_dl_spec(k);
}

#[verifier::spinoff_prover]
proof fn lemma_waited_here(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64)
    requires
        time_of(h, a) == now,
        now == u64::MAX || (idle_end(h, cfg, l, a) matches Some(d) && d <= now) || !hs_complete(h, cfg, l, a) && hs_deadline(time_of(h, a.take(1))) <= now,
    ensures
        waited_at(h, cfg, l, a, a.len() as int),
{
    hide(idle_end);
    let n = a.len() as int;
    assert(a.take(n) == a) by {
        assert(a.take(n) =~= a);
    }
    assert(!works_on(a, n));
}

proof fn lemma_counts_say(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: SpecSlot, now: u64, x: Addr)
    requires
        counts_seen(h, cfg, l, a, s, now, x),
    ensures
        current_path(h, cfg, l, a) == x,
        time_of(h, a) == now,
        hs_complete(h, cfg, l, a) == (s.q.tls.hs.phase is Complete),
{
    reveal(counts_seen);
    reveal(home_slot);
}

/// A timer that ran out by the idle timeout or the handshake's deadline: the acts say so too.
#[verifier::spinoff_prover]
proof fn lemma_slot_waited(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, a: Seq<Act>, now: u64, x: Addr)
    requires
        slot_seen(h, cfg, l, a, s, now, x),
        s.q.h3s.conn.v_deadline_passed(now),
    ensures
        waited_at(h, cfg, l, a, a.len() as int),
{
    reveal(slot_seen);
    reveal(tps_seen);
    reveal(times_seen);
    let k = s.q.h3s.conn;
    lemma_deadline_open(k, now);
    lemma_unfold_v_hs_dl_spec(k);
    assert(k.live.complete == (s.q.tls.hs.phase is Complete)) by {
        lemma_sound_told(s.q);
        lemma_unfold_v_live(k, PacketKind::OneRtt);
    }
    lemma_slot_pto_low(h, cfg, l, s, a, now, x);
    assert(current_path(h, cfg, l, a) == x && time_of(h, a) == now && hs_complete(h, cfg, l, a) == (s.q.tls.hs.phase is Complete)) by {
        lemma_counts_say(h, cfg, l, a, s, now, x);
    }
    let (u, y) = (cfg.params@.max_idle_timeout, their_tp(tls(h, cfg, l, a).1).max_idle_timeout);
    let t = if u == 0 { y } else if y == 0 || u < y { u } else { y };
    if now != u64::MAX && t > 0 && now >= k.lc.idle.last + t * 1000 && now >= k.lc.idle.last + 3 * k.v_pto_spec() {
        lemma_idle_from(h, cfg, l, a, x, k.v_pto_spec(), t, now);
    }
    lemma_waited_here(h, cfg, l, a, now);
}

/// What the timer unit says of the state it began in.
#[verifier::spinoff_prover]
proof fn lemma_timer_state(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, m: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ts),
        0 <= m < units.len(),
        units[m] is Timer,
        run[m].slots.contains_key(c),
    ensures
        server_ok_run(h, cfg, run, units),
        lives_told(h, cfg, ts),
        quic::api::conn::conn_inv(run[m].slots[c].q.h3s.conn),
        crate::slot_paths::slot_on_paths(run[m].slots[c]),
        hs_at(run[m].slots[c]),
        crate::dropped::slot_sound(run[m].slots[c].q),
{
    hide(server_ok_run);
    let s = run[m];
    reveal(run_told);
    assert(unit_ok(s, units[m], run[m + 1]));
    assert(crate::dropped::slot_sound(s.slots[c].q)) by {
        reveal(crate::dropped::slots_sound);
    }
    assert(quic::api::conn::conn_inv(s.slots[c].q.h3s.conn)) by {
        reveal(crate::dropped::slot_sound);
    }
    lemma_slot_from(h, cfg, run, units, m, c);
    crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, m);
    reveal(crate::slot_paths::slots_on_paths);
}

/// At the unit whose timer closed slot `c`: `ts` are the lives, `ls` the same whole.
#[verifier::spinoff_prover]
proof fn lemma_timer_seen(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, m: int, c: ConnId, x: Addr)
    requires
        run_told(h, cfg, run, units, ts),
        0 <= m < units.len(),
        units[m] is Timer,
        run[m].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        led_of(run, units, m).0.who.contains_key(c),
        tps_as(led_of(run, units, m).0, ts),
        tps_as(led_of(run, units, m).0, ls),
        stayed(h, led_of(run, units, m).0, led_of(run, units, m).0.who[c], x),
    ensures
        0 <= led_of(run, units, m).0.who[c] < ls.len(),
        slot_seen(h, cfg, ls[led_of(run, units, m).0.who[c]], whole_of(run, units, m)[led_of(run, units, m).0.who[c]], run[m].slots[c], run[m].last_now, x),
{
    hide(server_ok_run);
    hide(lives_told);
    hide(hs_at);
    lemma_timer_state(h, cfg, run, units, ts, m, c);
    lemma_read_times(h, cfg, run, units, m, c);
    lemma_read_counts(h, cfg, run, units, ls, m, c, x);
    lemma_read_tps(h, cfg, run, units, ts, ls, m, c, x);
    reveal(slot_seen);
}

/// The acts of the life at unit `m` are the first of its acts, and no later one is an open connection's.
#[verifier::spinoff_prover]
proof fn lemma_after_timer(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, g: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        i <= units.len(),
        timed_slot(run, units, m, i, c),
        ({
            let j = led_of(run, units, i).0.who[c];
            &&& strip(g) == strip(led_of(run, units, i).0.ls[j].acts)
            &&& whole_of(run, units, m)[j].len() <= g.len()
            &&& g.take(whole_of(run, units, m)[j].len() as int) == whole_of(run, units, m)[j]
        }),
    ensures
        led_of(run, units, m).0.who.contains_key(c),
        led_of(run, units, m).0.who[c] == led_of(run, units, i).0.who[c],
        !works_on(g, whole_of(run, units, m)[led_of(run, units, m).0.who[c]].len() as int),
{
    hide(server_ok_run);
    lemma_who_back(h, cfg, run, units, m, i, c);
    lemma_timer_after(h, cfg, run, units, m, i, c);
    lemma_wholes_upto(h, cfg, run, units, m, m);
    lemma_led_heard(h, cfg, run, units, m);
    let j = led_of(run, units, m).0.who[c];
    let (a0, a) = (led_of(run, units, m).0.ls[j].acts, led_of(run, units, i).0.ls[j].acts);
    let f = whole_of(run, units, m)[j];
    assert(strip(f) == strip(a0)) by {
        reveal(wholes);
    }
    assert(a.take(a0.len() as int) == a0);
    if works_on(g, f.len() as int) {
        lemma_blind_works(a, g, a0.len() as int, f.len() as int);
    }
}

// =====================================================================================================================
// The clause
// =====================================================================================================================

/// The acts `f` are the first of the whole acts `g`, and tell less than the acts `b` before the last of the life: they are before `Gone`.
#[verifier::spinoff_prover]
proof fn lemma_before_gone(a0: Seq<Act>, b: Seq<Act>, f: Seq<Act>, g: Seq<Act>)
    requires
        b.len() > 0 && b.last() is Gone,
        a0.is_prefix_of(b.drop_last()),
        strip(f) == strip(a0),
        strip(g) == strip(b),
        f.is_prefix_of(g),
    ensures
        f.len() < g.len(),
        g.drop_last().take(f.len() as int) == f,
{
    lemma_strip_take(b, a0.len() as int, b.len() - 1);
    lemma_strip_take(b, b.len() - 1, b.len() as int);
    assert(b.take(a0.len() as int) =~= a0);
    assert(b.take(b.len() as int) =~= b);
    assert(strip(a0).len() < strip(b).len());
    if f.len() == g.len() {
        assert(f =~= g);
    }
    assert(g.drop_last().take(f.len() as int) =~= f);
}

/// The time of the timer unit `m` is the last clock read's.
#[verifier::spinoff_prover]
proof fn lemma_timer_now(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, m: int, i: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ts),
        i <= units.len(),
        timed_slot(run, units, m, i, c),
    ensures
        0 <= m < units.len(),
        units[m] is Timer,
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[m].slots[c].q.h3s.conn.v_deadline_passed(run[m].last_now),
{
    hide(server_ok_run);
    reveal(run_told);
    lemma_over(h, cfg, run, units, m, c);
    assert(unit_turn(run[m], units[m]));
    reveal(state_told);
}

/// The acts of the life at the timer unit `m`, whole: the first of `g`'s before the last, and no later one is an open connection's.
#[verifier::spinoff_prover]
proof fn lemma_timer_acts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, b: Seq<Act>, g: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        i <= units.len(),
        timed_slot(run, units, m, i, c),
        ({
            let j = led_of(run, units, i).0.who[c];
            &&& b.len() > 0 && b.last() is Gone && b.drop_last() == led_of(run, units, i).0.ls[j].acts
            &&& g == whole_of(run, units, units.len() as int)[j]
            &&& strip(g) == strip(b) && strip(g.drop_last()) == strip(b.drop_last())
        }),
    ensures
        led_of(run, units, m).0.who.contains_key(c),
        run[m].slots.contains_key(c),
        led_of(run, units, m).0.who[c] == led_of(run, units, i).0.who[c],
        0 <= led_of(run, units, m).0.who[c] < led_of(run, units, m).0.ls.len(),
        ({
            let f = whole_of(run, units, m)[led_of(run, units, m).0.who[c]];
            &&& f.len() < g.len()
            &&& g.drop_last().take(f.len() as int) == f
            &&& !works_on(g.drop_last(), f.len() as int)
        }),
{
    hide(server_ok_run);
    let n = units.len() as int;
    lemma_who_back(h, cfg, run, units, m, i, c);
    let j = led_of(run, units, m).0.who[c];
    let (a0, f) = (led_of(run, units, m).0.ls[j].acts, whole_of(run, units, m)[j]);
    lemma_timer_after(h, cfg, run, units, m, i, c);
    lemma_wholes_upto(h, cfg, run, units, m, m);
    lemma_wholes_upto(h, cfg, run, units, m, n);
    lemma_led_heard(h, cfg, run, units, m);
    assert(strip(f) == strip(a0) && f.is_prefix_of(g)) by {
        reveal(wholes);
    }
    lemma_before_gone(a0, b, f, g);
    lemma_after_timer(h, cfg, run, units, m, i, c, g.drop_last());
}

/// A timer had run out at unit `m`: `g` are the acts of the life.
#[verifier::spinoff_prover]
pub proof fn lemma_timed_waited(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, m: int, i: int, c: ConnId, x: Addr,
    b: Seq<Act>, g: Seq<Act>)
    requires
        run_told(h, cfg, run, units, ts),
        i <= units.len(),
        timed_slot(run, units, m, i, c),
        tps_as(led_of(run, units, units.len() as int).0, ts),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        ({
            let j = led_of(run, units, i).0.who[c];
            &&& stayed(h, led_of(run, units, units.len() as int).0, j, x)
            &&& b.len() > 0 && b.last() is Gone && b.drop_last() == led_of(run, units, i).0.ls[j].acts
            &&& g == whole_of(run, units, units.len() as int)[j]
            &&& strip(g) == strip(b) && strip(g.drop_last()) == strip(b.drop_last())
        }),
    ensures
        led_of(run, units, m).0.who.contains_key(c),
        led_of(run, units, m).0.who[c] == led_of(run, units, i).0.who[c],
        waited_at(
            h,
            cfg,
            ls[led_of(run, units, i).0.who[c]],
            g.drop_last(),
            whole_of(run, units, m)[led_of(run, units, i).0.who[c]].len() as int,
        ),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    let n = units.len() as int;
    lemma_timer_now(h, cfg, run, units, ts, m, i, c);
    lemma_timer_acts(h, cfg, run, units, m, i, c, b, g);
    let j = led_of(run, units, m).0.who[c];
    let f = whole_of(run, units, m)[j];
    lemma_stayed_at(h, cfg, run, units, ts, m, n, j, x);
    lemma_stayed_at(h, cfg, run, units, ls, m, n, j, x);
    lemma_timer_seen(h, cfg, run, units, ts, ls, m, c, x);
    lemma_slot_waited(h, cfg, ls[j], run[m].slots[c], f, run[m].last_now, x);
    lemma_waited_on(h, cfg, ls[j], f, g.drop_last());
}

proof fn lemma_waited_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, f: Seq<Act>, g: Seq<Act>)
    requires
        waited_at(h, cfg, l, f, f.len() as int),
        f.len() <= g.len(),
        g.take(f.len() as int) == f,
        !works_on(g, f.len() as int),
    ensures
        waited_at(h, cfg, l, g, f.len() as int),
{
    assert(f.take(f.len() as int) =~= f);
}

/// Of the whole life of a connection to `x`: `ts` are the lives, `ls` the same whole.
#[verifier::spinoff_prover]
pub proof fn lemma_lift_waited(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr)
    requires
        run_told(h, cfg, run, units, ts),
        one_clock(h),
        ts == led_of(run, units, units.len() as int).0.ls,
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        one_address(h, ls[j], x),
    ensures
        gone_waited(h, cfg, ls[j]),
{
    hide(server_ok_run);
    let n = units.len() as int;
    let (l, m) = (ts[j], ls[j]);
    if m.acts.len() > 0 && m.acts.last() is Gone {
        assert(server_ok_run(h, cfg, run, units)) by {
            reveal(run_told);
        }
        lemma_rest_last(l, m);
        let (i, c) = lemma_gone_unit(h, cfg, run, units, n, j);
        let (a, g) = (l.acts.drop_last(), m.acts.drop_last());
        assert(a =~= led_of(run, units, i).0.ls[j].acts);
        let at = run[i].hist.len() as int;
        lemma_gone_how(h, cfg, run, units, ts, i, c);
        if gone_else(h, a, at) {
            lemma_rest_else(h, a, g, at);
        } else if failed_shut(h, cfg, l, a) {
            crate::blind_gone::lemma_rest_failed(h, cfg, l, m, a, g);
        } else if moved_about(h, l) {
            lemma_moved(h, l, m);
            assert(false);
        } else if run[i].last_now == u64::MAX {
            lemma_idled(h, cfg, run, units, i);
            assert(time_of(h, a) == u64::MAX) by {
                reveal(idled_at);
            }
            lemma_blind(h, a);
            lemma_blind(h, g);
            assert(g.take(g.len() as int) =~= g);
            assert(waited_at(h, cfg, m, g, g.len() as int));
        } else {
            let k = choose|k: int| #[trigger] timed_slot(run, units, k, i, c);
            assert(strip(m.acts) == strip(l.acts)) by {
                reveal(same_life);
            }
            assert(tps_as(led_of(run, units, n).0, ts));
            lemma_timed_waited(h, cfg, run, units, ts, ls, k, i, c, x, l.acts, m.acts);
        }
    }
}

} // verus!
