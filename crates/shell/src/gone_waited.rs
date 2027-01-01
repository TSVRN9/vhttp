//! `master::gone_waited` of the server's own lives, with loss recovery's acts: a connection to one address that timed out had been idle for its
//! idle timeout and for three probe timeouts (RFC 9000 §10.1). gone_told.rs has the unit whose timer closed it; the timer
//! counts by the connection's recovery, which is the acts' (`home_rtt`, `home_tally`; slept.rs's `times_seen` and `tps_seen`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind_gone::{lemma_blind_works, lemma_moved, lemma_rest_else, lemma_rest_last};
use crate::exact::*;
use crate::gone::*;
use crate::gone_told::*;
use crate::home::{home_act, homebody};
use crate::heard::*;
use crate::home_ack::*;
use crate::home_fired::viewed;
use crate::home_rtt::*;
use crate::home_run::*;
use crate::idled::{idled_at, lemma_idled};
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::blind_timely::lemma_behind;
use crate::shut_silent::{begun, lemma_acts_in, lemma_still_timer, lemma_time_up, lemma_within_alike, ticks_in};
use crate::turn_lives::{leads, ticks_all};
use crate::slept::*;
use crate::still::{all_within, lemma_folds_then, still, still_act, within};
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
use quic::api::recovery::rtt_base;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::unfold::*;
use quic::api_spec::evict::slots;
use quic::api_spec::ld_run::clamped;
use quic::api_spec::p10a::hs_deadline;
use quic::datagram::PathId;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

// =====================================================================================================================
// The connection's probe timeout, from below
// =====================================================================================================================

/// The probe timeout of a connection to `x`: no less than the acts' for that path.
proof fn lemma_slot_pto_low(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, a: Seq<Act>, now: u64, x: Addr)
    requires
        quic::api::conn::conn_inv(s.q.h3s.conn),
        counts_seen(h, cfg, l, a, s, now, x),
        crate::slot_paths::slot_on_paths(s),
        s.q.h3s.conn.v_phase_spec() is Open,
    ensures
        s.q.h3s.conn.v_pto_spec() >= rtt_base(rtt(h, cfg, l, a, x), s.q.h3s.conn.v_peer_mad_spec(), PacketKind::OneRtt),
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
pub(crate) proof fn lemma_idle_from(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, p: u64, t: u64, now: u64)
    requires
        current_path(h, cfg, l, a) == x,
        p >= rtt_base(rtt(h, cfg, l, a, x), their_mad(tls(h, cfg, l, a).1), PacketKind::OneRtt),
        t > 0,
        ({
            let (u, y) = (cfg.params@.max_idle_timeout, their_tp(tls(h, cfg, l, a).1).max_idle_timeout);
            t == if u == 0 { y } else if y == 0 || u < y { u } else { y }
        }),
        now < u64::MAX,
        now >= last_active(h, a) + t * 1000 && now >= last_active(h, a) + 3 * p,
    ensures
        idle_end(h, cfg, l, a) matches Some(d) && d <= now,
{
    lemma_three(h, cfg, l, a, x);
}

pub proof fn lemma_three(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr)
    requires
        current_path(h, cfg, l, a) == x,
    ensures
        three_ptos(h, cfg, l, a) == 3 * rtt_base(rtt(h, cfg, l, a, x), their_mad(tls(h, cfg, l, a).1), PacketKind::OneRtt),
{
}

/// What the connection's two deadlines are, in numbers.
pub(crate) proof fn lemma_deadline_open(k: SpecConn, now: u64)
    requires
        k.v_phase_spec() is Open,
        k.v_deadline_passed(now),
        now < u64::MAX,
    ensures
        ({
            let u = k.hs.local_tp@.max_idle_timeout;
            let y = match k.hs.peer_tp { Some(t) => t@.max_idle_timeout, None => 0u64 };
            let t = if u == 0 { y } else if y == 0 || u < y { u } else { y };
            ||| t > 0 && now >= k.lc.idle.last + t * 1000 && now >= k.lc.idle.last + 3 * k.v_pto_spec()
            ||| !k.live.complete && now >= k.v_hs_dl_spec()
        }),
{
    lemma_unfold_v_deadline_passed(k, now);
    lemma_unfold_v_phase_spec(k);
    lemma_unfold_v_idle_term(k);
    lemma_unfold_v_hs_dl_spec(k);
}

pub(crate) proof fn lemma_waited_here(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64)
    requires
        time_of(h, a) == now,
        (idle_end(h, cfg, l, a) matches Some(d) && d <= now) || !hs_complete(h, cfg, l, a) && hs_deadline(time_of(h, a.take(1))) <= now,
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
        now < u64::MAX,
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
    if t > 0 && now >= k.lc.idle.last + t * 1000 && now >= k.lc.idle.last + 3 * k.v_pto_spec() {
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
pub proof fn lemma_before_gone(a0: Seq<Act>, b: Seq<Act>, f: Seq<Act>, g: Seq<Act>)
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
pub(crate) proof fn lemma_timer_now(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, m: int, i: int, c: ConnId)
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
pub(crate) proof fn lemma_timer_acts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, b: Seq<Act>, g: Seq<Act>)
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
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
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
    crate::master_proof::lemma_clock_low(h, cfg, run, units, m);
    lemma_slot_waited(h, cfg, ls[j], run[m].slots[c], f, run[m].last_now, x);
    lemma_waited_on(h, cfg, ls[j], f, g.drop_last());
}

pub(crate) proof fn lemma_waited_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, f: Seq<Act>, g: Seq<Act>)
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
        } else if failed_shut(h, cfg, l, a) && crate::moved_over::failed_moved(h, cfg, l, m, a) {
            assert(m == whole(run, units, ts)[j]) by {
                reveal(same_life);
            }
            crate::blind_gone::lemma_rest_failed(h, cfg, l, m, a, g);
        } else if moved_about(h, l) {
            lemma_moved(h, l, m);
            assert(false);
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

/// ... by the history until view `k`, later than the timer: the connection's loss recovery is read off the run cut there, the parameters
/// off the whole run.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_waited_then(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, k: int, m: int, c: ConnId, x: Addr)
    requires
        run_told(h, cfg, run, units, ts),
        0 <= k <= units.len(),
        timed_slot(run, units, m, k, c),
        led_of(run, units, k).0.who.contains_key(c),
        tps_as(led_of(run, units, k).0, ts),
        tps_as(led_of(run, units, k).0, ls),
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        all_within(whole_of(run, units, m)[led_of(run, units, k).0.who[c]], run[k].hist.len() as int),
    ensures
        led_of(run, units, m).0.who.contains_key(c),
        led_of(run, units, m).0.who[c] == led_of(run, units, k).0.who[c],
        0 <= led_of(run, units, k).0.who[c] < ls.len(),
        ({
            let j = led_of(run, units, k).0.who[c];
            let f = whole_of(run, units, m)[j];
            waited_at(run[k].hist, cfg, ls[j], f, f.len() as int)
        }),
{
    hide(waited_at);
    lemma_timer_facts(h, cfg, run, units, ts, k, m, c, x);
    let j = led_of(run, units, m).0.who[c];
    lemma_seen_cut(h, cfg, run, units, ts, ls, k, m, c, x);
    lemma_slot_waited(run[k].hist, cfg, ls[j], run[m].slots[c], whole_of(run, units, m)[j], run[m].last_now, x);
}

/// Of the view `m` where the timer ran out.
#[verifier::spinoff_prover]
proof fn lemma_timer_facts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, k: int, m: int, c: ConnId, x: Addr)
    requires
        run_told(h, cfg, run, units, ts),
        0 <= k <= units.len(),
        timed_slot(run, units, m, k, c),
        led_of(run, units, k).0.who.contains_key(c),
        tps_as(led_of(run, units, k).0, ts),
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
    ensures
        0 <= m < units.len(),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[m].slots[c].q.h3s.conn.v_deadline_passed(run[m].last_now),
        run[m].last_now < u64::MAX,
        led_of(run, units, m).0.who.contains_key(c),
        led_of(run, units, m).0.who[c] == led_of(run, units, k).0.who[c],
        0 <= led_of(run, units, m).0.who[c] < led_of(run, units, m).0.ls.len(),
        tps_as(led_of(run, units, m).0, ts),
        stayed(h, led_of(run, units, m).0, led_of(run, units, k).0.who[c], x),
{
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    lemma_timer_now(h, cfg, run, units, ts, m, k, c);
    lemma_who_back(h, cfg, run, units, m, k, c);
    lemma_stayed_at(h, cfg, run, units, ts, m, k, led_of(run, units, k).0.who[c], x);
    crate::master_proof::lemma_clock_low(h, cfg, run, units, m);
}

/// What `slot_seen` says of that view, by the history of view `k`.
#[verifier::spinoff_prover]
proof fn lemma_seen_cut(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, k: int, m: int, c: ConnId, x: Addr)
    requires
        run_told(h, cfg, run, units, ts),
        0 <= m < k <= units.len(),
        units[m] is Timer,
        run[m].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        led_of(run, units, m).0.who.contains_key(c),
        tps_as(led_of(run, units, k).0, ts),
        tps_as(led_of(run, units, k).0, ls),
        stayed(h, led_of(run, units, k).0, led_of(run, units, m).0.who[c], x),
        all_within(whole_of(run, units, m)[led_of(run, units, m).0.who[c]], run[k].hist.len() as int),
        led_of(run, units, m).0.who.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
        led_of(run, units, k).0.who[c] == led_of(run, units, m).0.who[c],
        0 <= led_of(run, units, m).0.who[c] < led_of(run, units, m).0.ls.len(),
    ensures
        0 <= led_of(run, units, m).0.who[c] < ls.len(),
        slot_seen(run[k].hist, cfg, ls[led_of(run, units, m).0.who[c]], whole_of(run, units, m)[led_of(run, units, m).0.who[c]], run[m].slots[c],
            run[m].last_now, x),
{
    let j = led_of(run, units, m).0.who[c];
    let f = whole_of(run, units, m)[j];
    let s = run[m].slots[c];
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
    }
    let g = run[k].hist;
    lemma_timer_state(h, cfg, run, units, ts, m, c);
    lemma_tps_then(h, cfg, run, units, ts, ls, k, m, c, x);
    lemma_cut_read(h, cfg, run, units, ls, k, m, c, x);
    assert(tps_seen(g, cfg, ls[j], f, s.q)) by {
        reveal(tps_seen);
        crate::still::lemma_folds_then(h, g, cfg, ls[j], f);
    }
    assert(slot_seen(g, cfg, ls[j], f, s, run[m].last_now, x)) by {
        reveal(slot_seen);
    }
}

/// Stayed by view `k`: stayed by any view before it.
#[verifier::spinoff_prover]
proof fn lemma_back(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, l: Seq<Life>, m: int, k: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m <= k <= units.len(),
        0 <= j < led_of(run, units, m).0.ls.len(),
        tps_as(led_of(run, units, k).0, l),
        stayed(h, led_of(run, units, k).0, j, x),
    ensures
        tps_as(led_of(run, units, m).0, l),
        stayed(h, led_of(run, units, m).0, j, x),
{
    lemma_stayed_at(h, cfg, run, units, l, m, k, j, x);
}

/// The parameters, off the whole run; and view `k`'s history is the first of it.
#[verifier::spinoff_prover]
proof fn lemma_tps_then(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, k: int, m: int, c: ConnId, x: Addr)
    requires
        run_told(h, cfg, run, units, ts),
        0 <= m < k <= units.len(),
        units[m] is Timer,
        run[m].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        led_of(run, units, m).0.who.contains_key(c),
        tps_as(led_of(run, units, k).0, ts),
        tps_as(led_of(run, units, k).0, ls),
        stayed(h, led_of(run, units, k).0, led_of(run, units, m).0.who[c], x),
        led_of(run, units, k).0.who.contains_key(c),
        led_of(run, units, k).0.who[c] == led_of(run, units, m).0.who[c],
        0 <= led_of(run, units, m).0.who[c] < led_of(run, units, m).0.ls.len(),
    ensures
        0 <= led_of(run, units, m).0.who[c] < ls.len(),
        tps_seen(h, cfg, ls[led_of(run, units, m).0.who[c]], whole_of(run, units, m)[led_of(run, units, m).0.who[c]], run[m].slots[c].q),
        run[k].hist.len() <= h.len(),
        run[k].hist == h.take(run[k].hist.len() as int),
{
    let j = led_of(run, units, m).0.who[c];
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_told(h, cfg, ts)) by {
        reveal(run_told);
    }
    crate::slept::lemma_led_lens(h, cfg, run, units, m, k);
    assert(tps_as(led_of(run, units, m).0, ts) && stayed(h, led_of(run, units, m).0, j, x)) by {
        lemma_back(h, cfg, run, units, ts, m, k, j, x);
    }
    assert(tps_as(led_of(run, units, m).0, ls) && stayed(h, led_of(run, units, m).0, j, x)) by {
        lemma_back(h, cfg, run, units, ls, m, k, j, x);
    }
    lemma_timer_state(h, cfg, run, units, ts, m, c);
    lemma_read_tps(h, cfg, run, units, ts, ls, m, c, x);
    crate::taken::lemma_prefix(h, cfg, run, units, k);
}

/// The times and the loss recovery, off the run cut at view `k`.
#[verifier::spinoff_prover]
proof fn lemma_cut_read(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, m: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < k <= units.len(),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        led_of(run, units, m).0.who.contains_key(c),
        tps_as(led_of(run, units, k).0, ls),
        stayed(h, led_of(run, units, k).0, led_of(run, units, m).0.who[c], x),
        0 <= led_of(run, units, m).0.who[c] < led_of(run, units, m).0.ls.len(),
    ensures
        0 <= led_of(run, units, m).0.who[c] < ls.len(),
        times_seen(run[k].hist, whole_of(run, units, m)[led_of(run, units, m).0.who[c]], run[m].slots[c]),
        counts_seen(run[k].hist, cfg, ls[led_of(run, units, m).0.who[c]], whole_of(run, units, m)[led_of(run, units, m).0.who[c]], run[m].slots[c],
            run[m].last_now, x),
{
    hide(server_ok_run);
    let j = led_of(run, units, m).0.who[c];
    let g = run[k].hist;
    lemma_stayed_at(h, cfg, run, units, ls, m, k, j, x);
    crate::home_pto::lemma_view_in(h, cfg, run, units, m);
    lemma_stayed_to(h, g, cfg, run, units, k, m, j, x);
    crate::resting::lemma_run_len(h, cfg, run, units);
    crate::cut_run::lemma_cut(h, cfg, run, units, k);
    crate::cut_run::lemma_cut_lives(run, units, k, m);
    let (r2, u2) = crate::cut_run::cut(run, units, k);
    assert(r2[m] == run[m] && u2.len() == k);
    lemma_read_times(g, cfg, r2, u2, m, c);
    lemma_read_counts(g, cfg, r2, u2, ls, m, c, x);
}

/// A client that had stayed by view `m` of a run had by the history of view `k`, a later one.
#[verifier::spinoff_prover]
proof fn lemma_stayed_to(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, m: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < k <= units.len(),
        g == run[k].hist,
        0 <= j < led_of(run, units, m).0.ls.len(),
        stayed(h, led_of(run, units, m).0, j, x),
    ensures
        stayed(g, led_of(run, units, m).0, j, x),
{
    hide(server_ok_run);
    hide(led_of);
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    let w = led_of(run, units, m).0;
    crate::home_pto::lemma_view_in(h, cfg, run, units, m);
    crate::taken::lemma_prefix(h, cfg, run, units, m);
    crate::taken::lemma_prefix(h, cfg, run, units, k);
    crate::over_why::lemma_hist_on(h, cfg, run, units, m, k);
    let e = run[m].hist;
    assert(e.len() <= g.len() <= h.len());
    assert forall|at: int| 0 <= at < e.len() implies #[trigger] e[at] == h[at] && g[at] == h[at] by {}
    lemma_stayed_on(h, g, run[m], w, j, x);
}

#[verifier::spinoff_prover]
proof fn lemma_stayed_on(h: Seq<Ev>, g: Seq<Ev>, s: SpecServer, w: World, j: int, x: Addr)
    requires
        world_ok(s, w),
        0 <= j < w.ls.len(),
        stayed(h, w, j, x),
        forall|at: int| 0 <= at < s.hist.len() ==> #[trigger] s.hist[at] == h[at] && g[at] == h[at],
    ensures
        stayed(g, w, j, x),
{
    reveal(homebody);
    reveal(stayed);
    let a = w.ls[j].acts;
    assert(owns(s.hist, w.owner, w.ls[j], j));
    assert forall|i: int| 0 <= i < a.len() implies home_act(g, #[trigger] a[i], x) by {
        assert(home_act(h, a[i], x));
        match a[i] {
            Act::Opened { at, .. } => {
                assert(takes(a[i], at));
                assert(s.hist[at] == h[at]);
            },
            Act::Refused { at, .. } => {
                assert(takes(a[i], at));
                assert(s.hist[at] == h[at]);
            },
            _ => {},
        }
    }
    assert forall|at: int| #[trigger] w.owner.contains_key(at) && w.owner[at] == j && g[at] is Recv implies ev_peer(g[at]) == x by {
        assert(0 <= at < s.hist.len());
        assert(s.hist[at] == h[at]);
    }
}

/// `f` is `a` but for loss recovery's acts. Opaque, as `begins` is: two of these loose in one proof run it out.
#[verifier::opaque]
spec fn bare(f: Seq<Act>, a: Seq<Act>) -> bool {
    strip(f) == strip(a) && starts(f)
}

/// `a` goes on from `a0` with none but the closed's.
#[verifier::opaque]
spec fn goes_on(a0: Seq<Act>, a: Seq<Act>) -> bool {
    a0.is_prefix_of(a) && still(a, a0.len() as int)
}

/// `f` is the first of `g`.
#[verifier::opaque]
spec fn begins(f: Seq<Act>, g: Seq<Act>) -> bool {
    f.is_prefix_of(g)
}

/// `b` begins with `f`, goes on with none but the closed's, and is no earlier: what a connection closed after `f` shows by `n` events.
#[verifier::opaque]
spec fn quiet(h: Seq<Ev>, f: Seq<Act>, b: Seq<Act>, n: int) -> bool {
    &&& 0 < f.len() <= b.len() && b.take(f.len() as int) == f
    &&& begun(b) && f[0] == b[0]
    &&& all_within(b, n)
    &&& forall|v: int| f.len() <= v < b.len() ==> still_act(#[trigger] b[v])
    &&& time_of(h, f) <= time_of(h, b)
}

/// Acts that are another's but for loss recovery's begin as those do.
proof fn lemma_begun_whole(a: Seq<Act>, f: Seq<Act>)
    requires
        bare(f, a),
        begun(a),
    ensures
        begun(f),
{
    reveal(bare);
    reveal(begun);
    crate::gone_held::lemma_strip_first(a);
    lemma_strip_len(f);
    crate::gone_held::lemma_strip_first(f);
    assert(blank(f[0]) == blank(a[0]));
}

/// The whole acts where the timer unit `m` begins and at a later view `k`: each its life's but for loss recovery's, the first of the other's.
proof fn lemma_timer_wholes(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, k: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        k <= units.len(),
        timed_slot(run, units, m, k, c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
    ensures
        ({
            let (f, g) = (whole_of(run, units, m)[j], whole_of(run, units, k)[j]);
            &&& bare(f, led_of(run, units, m).0.ls[j].acts)
            &&& bare(g, led_of(run, units, k).0.ls[j].acts)
            &&& begins(f, g)
            &&& begun(f) && begun(g)
        }),
{
    hide(server_ok_run);
    lemma_who_back(h, cfg, run, units, m, k, c);
    lemma_wholes_upto(h, cfg, run, units, m, m);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    lemma_wholes_upto(h, cfg, run, units, m, k);
    lemma_led_heard(h, cfg, run, units, m);
    lemma_led_heard(h, cfg, run, units, k);
    let (f, g) = (whole_of(run, units, m)[j], whole_of(run, units, k)[j]);
    assert(bare(f, led_of(run, units, m).0.ls[j].acts)) by {
        reveal(wholes);
        reveal(bare);
    }
    assert(bare(g, led_of(run, units, k).0.ls[j].acts) && begins(f, g)) by {
        reveal(wholes);
        reveal(bare);
        reveal(begins);
    }
    assert(begun(f)) by {
        lemma_acts_in(h, cfg, run, units, m, c);
        lemma_begun_whole(led_of(run, units, m).0.ls[j].acts, f);
    }
    assert(begun(g)) by {
        lemma_acts_in(h, cfg, run, units, k, c);
        lemma_begun_whole(led_of(run, units, k).0.ls[j].acts, g);
    }
}

/// Of the acts whole and not: `f` the first of `b`, whole, and `a0` the first of `a`, which goes on with none but the closed's.
#[verifier::spinoff_prover]
proof fn lemma_quiet_tail(h: Seq<Ev>, a0: Seq<Act>, a: Seq<Act>, f: Seq<Act>, b: Seq<Act>, n: int)
    requires
        one_clock(h),
        ticks_in(h, a),
        all_within(a, n),
        bare(f, a0) && bare(b, a),
        begins(f, b),
        goes_on(a0, a),
        begun(f) && begun(b),
    ensures
        quiet(h, f, b, n),
{
    reveal(bare);
    reveal(begins);
    reveal(goes_on);
    reveal(begun);
    assert(a.take(a0.len() as int) == a0);
    assert(b.take(f.len() as int) == f);
    crate::gone_held::lemma_strip_first(f);
    lemma_strip_len(a0);
    assert(f[0] == b[0]) by {
        assert(b.take(f.len() as int)[0] == b[0]);
    }
    assert forall|v: int| f.len() <= v < b.len() implies still_act(#[trigger] b[v]) by {
        if !is_rec(b[v]) {
            let p = lemma_behind(a, b, a0.len() as int, f.len() as int, v);
            assert(still_act(a[p]));
        }
    }
    lemma_within_alike(a, b, n);
    assert(time_of(h, f) <= time_of(h, b)) by {
        lemma_time_up(h, a, a0.len() as int);
        lemma_blind(h, f);
        lemma_blind(h, a0);
        lemma_blind(h, a);
        lemma_blind(h, b);
    }
    assert(quiet(h, f, b, n)) by {
        reveal(quiet);
    }
}

/// The acts of that connection where the timer unit `m` begins and at view `k`.
#[verifier::spinoff_prover]
proof fn lemma_timer_tail(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, k: int, c: ConnId, j: int, f: Seq<Act>, b: Seq<Act>)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= k <= units.len(),
        timed_slot(run, units, m, k, c),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        f == whole_of(run, units, m)[j],
        b == whole_of(run, units, k)[j],
    ensures
        quiet(h, f, b, run[k].hist.len() as int),
{
    hide(timed_slot);
    hide(whole_of);
    hide(led_of);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    assert(0 <= m <= k && led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j) by {
        reveal(timed_slot);
        lemma_who_back(h, cfg, run, units, m, k, c);
    }
    lemma_timer_wholes(h, cfg, run, units, m, k, c, j);
    assert(goes_on(led_of(run, units, m).0.ls[j].acts, led_of(run, units, k).0.ls[j].acts)) by {
        reveal(timed_slot);
        reveal(goes_on);
        lemma_still_timer(h, cfg, run, units, ls, m, k, c);
    }
    lemma_acts_in(h, cfg, run, units, k, c);
    let (a0, a) = (led_of(run, units, m).0.ls[j].acts, led_of(run, units, k).0.ls[j].acts);
    lemma_quiet_tail(h, a0, a, f, b, run[k].hist.len() as int);
}

/// Waited for at `f`, lapsed at `b`: the acts since are none of an open connection's, and time goes on.
#[verifier::spinoff_prover]
proof fn lemma_lapsed_on(g: Seq<Ev>, cfg: SpecConfig, l: Life, f: Seq<Act>, b: Seq<Act>, x: Addr)
    requires
        0 < f.len() <= b.len() && b.take(f.len() as int) == f,
        waited_at(g, cfg, l, f, f.len() as int),
        forall|v: int| f.len() <= v < b.len() ==> !live_act(#[trigger] b[v]) && !(b[v] is Tls) && b[v] != (Act::Dropped { to: x }),
        current_path(g, cfg, l, f) == x && current_path(g, cfg, l, b) == x,
        time_of(g, f) <= time_of(g, b),
    ensures
        lapsed(g, cfg, l, b),
{
    let n = f.len() as int;
    assert(f.take(n) =~= f);
    crate::gone_moved::lemma_moved_still(g, cfg, l, b, n, b.len() as int, x);
    assert(b.take(b.len() as int) =~= b);
    assert(f.take(1) =~= b.take(1));
    crate::gone_waited::lemma_three(g, cfg, l, b, x);
    crate::gone_waited::lemma_three(g, cfg, l, f, x);
    assert(idle_at(g, cfg, l, b, false) == idle_end(g, cfg, l, f));
    assert(hs_complete(g, cfg, l, b) == hs_complete(g, cfg, l, f));
    reveal(lapsed);
}

/// Waited for at `f`, and quiet from there to `b`, at the address the client stayed at: lapsed.
#[verifier::spinoff_prover]
proof fn lemma_quiet_lapsed(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, l: Life, f: Seq<Act>, b: Seq<Act>, n: int, x: Addr)
    requires
        0 <= n <= h.len(),
        g == h.take(n),
        quiet(h, f, b, n),
        b[0] == l.acts[0],
        waited_at(g, cfg, l, f, f.len() as int),
        stayed_till(h, l, b, n, x),
    ensures
        lapsed(g, cfg, l, b),
{
    reveal(quiet);
    reveal(begun);
    assert forall|v: int| f.len() <= v < b.len() implies !live_act(#[trigger] b[v]) && !(b[v] is Tls) && b[v] != (Act::Dropped { to: x }) by {
        assert(still_act(b[v]));
        reveal(stayed_till);
    }
    assert(b.take(b.len() as int) =~= b);
    crate::uses_held::lemma_at_home(h, cfg, l, b, n, x);
    assert(current_path(g, cfg, l, f) == x) by {
        assert(stayed_till(h, l, f, n, x)) by {
            reveal(stayed_till);
            assert forall|v: int| 0 <= v < f.len() implies #[trigger] f[v] == b[v] by {
                assert(b.take(f.len() as int)[v] == b[v]);
            }
        }
        assert(all_within(f, n)) by {
            assert forall|v: int| 0 <= v < f.len() implies within(#[trigger] f[v], n) by {
                assert(b.take(f.len() as int)[v] == b[v]);
                assert(within(b[v], n));
            }
        }
        assert(f[0] == b[0]);
        crate::uses_held::lemma_at_home(h, cfg, l, f, n, x);
    }
    assert(all_within(f, n)) by {
        assert forall|v: int| 0 <= v < f.len() implies within(#[trigger] f[v], n) by {
            assert(b.take(f.len() as int)[v] == b[v]);
            assert(within(b[v], n));
        }
    }
    lemma_folds_then(h, g, cfg, l, f);
    lemma_folds_then(h, g, cfg, l, b);
    lemma_lapsed_on(g, cfg, l, f, b, x);
}

/// The client had stayed by view `k`, whose acts are `b`, and the lives of that view have the parameters of the whole ones.
#[verifier::spinoff_prover]
proof fn lemma_stayed_read(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, k: int, c: ConnId, j: int, x: Addr, b: Seq<Act>)
    requires
        run_told(h, cfg, run, units, ls),
        same_lives(ls, ms),
        ms == whole(run, units, ls),
        ticks_all(h, ls),
        0 <= j < ms.len(),
        life_timed(h, ls[j]),
        life_timed(h, ms[j]),
        crate::turn_lives::clock_next(run, units, k),
        leads(run, units, k, c, j),
        b == whole_of(run, units, k)[j],
        stayed_till(h, ms[j], b, run[k].hist.len() as int, x),
    ensures
        stayed(h, led_of(run, units, k).0, j, x),
        tps_as(led_of(run, units, k).0, ls),
        tps_as(led_of(run, units, k).0, ms),
{
    hide(stayed_till);
    hide(led_of);
    hide(whole_of);
    hide(whole);
    hide(life_timed);
    lemma_run_gives(h, cfg, run, units, ls);
    lemma_view_bounds(h, cfg, run, units, ls, ms, k, c, j);
    lemma_stayed_view(h, cfg, run, units, ls, ms, k, j, x, b);
    lemma_view_tps(h, cfg, run, units, ls, ms, k);
}

/// The lives of a view have the parameters of the whole ones.
#[verifier::spinoff_prover]
proof fn lemma_view_tps(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, k: int)
    requires
        run_told(h, cfg, run, units, ls),
        ms == whole(run, units, ls),
        0 <= k < units.len(),
    ensures
        tps_as(led_of(run, units, k).0, ls),
        tps_as(led_of(run, units, k).0, ms),
{
    hide(server_ok_run);
    hide(lives_told);
    hide(led_of);
    hide(whole);
    assert(server_ok_run(h, cfg, run, units) && lives_are(run, units, ls) && lives_told(h, cfg, ls)) by {
        reveal(run_told);
    }
    crate::uses_rest::lemma_view_lives(h, cfg, run, units, ls, ms, k);
}

/// The run of `run_told`, and its lives.
#[verifier::spinoff_prover]
proof fn lemma_run_gives(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>)
    requires
        run_told(h, cfg, run, units, ls),
    ensures
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        run_ok(h, cfg, run, units),
{
    hide(server_ok_run);
    hide(lives_told);
    hide(run_ok);
    reveal(run_told);
}

/// What `uses_rest::lemma_stayed_here` asks of a view whose slot `c` life `j` leads.
#[verifier::spinoff_prover]
proof fn lemma_view_bounds(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, k: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        same_lives(ls, ms),
        crate::turn_lives::clock_next(run, units, k),
        leads(run, units, k, c, j),
        0 <= j < ms.len(),
    ensures
        0 <= k < units.len(),
        k <= units.len(),
        0 <= j < ls.len(),
        j < led_of(run, units, k).0.ls.len(),
{
    hide(server_ok_run);
    assert(ls.len() == ms.len()) by {
        reveal(same_lives);
    }
}

/// What `home_end::lemma_stays_till` asks, of the run and of life `j`.
#[verifier::spinoff_prover]
proof fn lemma_stays_needs(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        ticks_all(h, ls),
        same_lives(ls, ms),
        0 <= j < ls.len(),
    ensures
        run_ok(h, cfg, run, units),
        same_life(ls[j], ms[j]),
        forall|i2: int| 0 <= i2 < ls.len() ==> ticks_ok(h, #[trigger] ls[i2]),
{
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    assert(same_life(ls[j], ms[j])) by {
        reveal(same_lives);
    }
    assert forall|i2: int| 0 <= i2 < ls.len() implies ticks_ok(h, #[trigger] ls[i2]) by {
        reveal(ticks_all);
    }
}

/// `uses_rest::lemma_stayed_here` of the acts of the view, named.
#[verifier::spinoff_prover]
proof fn lemma_stayed_view(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, k: int, j: int, x: Addr, b: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        ms == whole(run, units, ls),
        ticks_all(h, ls),
        same_lives(ls, ms),
        life_timed(h, ls[j]),
        life_timed(h, ms[j]),
        0 <= k <= units.len(),
        0 <= j < ls.len(),
        j < led_of(run, units, k).0.ls.len(),
        b == whole_of(run, units, k)[j],
        stayed_till(h, ms[j], b, run[k].hist.len() as int, x),
    ensures
        stayed(h, led_of(run, units, k).0, j, x),
{
    lemma_stays_needs(h, cfg, run, units, ls, ms, j);
    crate::home_end::lemma_stays_till(h, cfg, run, units, ls, j);
    reveal(crate::resting::stays_till_all);
}

/// A timer closed it at unit `m`, and its client had stayed: it had then been idle for three probe timeouts too, and nothing it did since moves
/// that end. So at the clock read of view `k` its connection has lapsed.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_timer_lapsed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, m: int, k: int, c: ConnId, j: int, x: Addr,
    b: Seq<Act>, g: Seq<Ev>)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        same_lives(ls, ms),
        ms == whole(run, units, ls),
        ticks_all(h, ls),
        0 <= j < ms.len(),
        life_timed(h, ls[j]),
        life_timed(h, ms[j]),
        crate::turn_lives::clock_next(run, units, k),
        leads(run, units, k, c, j),
        run[k].hist.len() < h.len(),
        h[run[k].hist.len() as int] is Clock,
        timed_slot(run, units, m, k, c),
        b == whole_of(run, units, k)[j],
        g == h.take(run[k].hist.len() as int),
        g == run[k].hist,
        stayed_till(h, ms[j], until_tick(ms[j], run[k].hist.len() as int)->0, run[k].hist.len() as int, x),
    ensures
        until_tick(ms[j], run[k].hist.len() as int) == Some(b),
        lapsed(g, cfg, ms[j], b),
{
    hide(stayed_till);
    hide(timed_slot);
    hide(led_of);
    let l = ms[j];
    let f = whole_of(run, units, m)[j];
    lemma_read_at(h, cfg, run, units, ls, ms, k, c, j, b);
    lemma_stayed_read(h, cfg, run, units, ls, ms, k, c, j, x, b);
    lemma_timer_tail(h, cfg, run, units, ls, m, k, c, j, f, b);
    assert(all_within(f, run[k].hist.len() as int) && b[0] == l.acts[0]) by {
        reveal(quiet);
        assert forall|v: int| 0 <= v < f.len() implies within(#[trigger] f[v], run[k].hist.len() as int) by {
            assert(b.take(f.len() as int)[v] == b[v]);
            assert(within(b[v], run[k].hist.len() as int));
        }
        reveal(begun);
        assert(until_tick(l, run[k].hist.len() as int) == Some(b));
    }
    lemma_waited_then(h, cfg, run, units, ls, ms, k, m, c, x);
    lemma_quiet_lapsed(h, g, cfg, l, f, b, run[k].hist.len() as int, x);
}

/// A view's history is the first of the whole one.
#[verifier::spinoff_prover]
proof fn lemma_view_first(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= k < units.len(),
    ensures
        run[k].hist == h.take(run[k].hist.len() as int),
{
    lemma_run_gives(h, cfg, run, units, ls);
    assert(k < run.len()) by {
        reveal(run_ok);
    }
    crate::taken::lemma_prefix(h, cfg, run, units, k);
}

/// What the clock read of view `k` judges: the whole acts of that view, by its history.
#[verifier::spinoff_prover]
proof fn lemma_read_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, k: int, c: ConnId, j: int, w: Seq<Act>)
    requires
        run_told(h, cfg, run, units, ls),
        ms == whole(run, units, ls),
        ticks_all(h, ls),
        0 <= j < ms.len(),
        life_timed(h, ms[j]),
        crate::turn_lives::clock_next(run, units, k),
        leads(run, units, k, c, j),
        run[k].hist.len() < h.len(),
        h[run[k].hist.len() as int] is Clock,
        w == whole_of(run, units, k)[j],
    ensures
        until_tick(ms[j], run[k].hist.len() as int) == Some(w),
{
    hide(led_of);
    hide(whole_of);
    hide(run_ok);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    crate::uses_rest::lemma_acts_now(h, cfg, run, units, ls, ms, k, c, j);
}

/// `lemma_timer_lapsed`, of the acts and the history until that read.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_timer_read(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, m: int, k: int, c: ConnId, j: int, x: Addr,
    b: Seq<Act>)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        same_lives(ls, ms),
        ms == whole(run, units, ls),
        ticks_all(h, ls),
        0 <= j < ms.len(),
        life_timed(h, ls[j]),
        life_timed(h, ms[j]),
        crate::turn_lives::clock_next(run, units, k),
        leads(run, units, k, c, j),
        run[k].hist.len() < h.len(),
        h[run[k].hist.len() as int] is Clock,
        timed_slot(run, units, m, k, c),
        b == until_tick(ms[j], run[k].hist.len() as int)->0,
        stayed_till(h, ms[j], b, run[k].hist.len() as int, x),
    ensures
        lapsed(h.take(run[k].hist.len() as int), cfg, ms[j], b),
{
    hide(stayed_till);
    hide(timed_slot);
    hide(led_of);
    let w = whole_of(run, units, k)[j];
    lemma_read_at(h, cfg, run, units, ls, ms, k, c, j, w);
    lemma_view_first(h, cfg, run, units, ls, k);
    lemma_timer_lapsed(h, cfg, run, units, ls, ms, m, k, c, j, x, w, run[k].hist);
}

} // verus!
