//! `master::gone_ok` of a connection whose close was held back (`gone_halt`) where the only reason there ever was is the server's being asked to
//! stop (RFC 9114 §5.2): the unit that ended the connection said H3_NO_ERROR, which no datagram brings, so it was the stopping server's `Part` and
//! took no packet. So the client's last packet was there before it, whether or not a clock read came between.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind_rest::alike;
use crate::closed_h3::{lemma_shut_part, shows_app, app_shut, shut_code};
use crate::exact::*;
use crate::gone::*;
use crate::gone_fed::last_taken;
use crate::gone_halt::{may_end, lemma_halted_end, lemma_halted_unfit, lemma_halted_waited, lemma_halted_why, lemma_ender_said, ender_said};
use crate::gone_held::silent_after;
use crate::gone_kept::{ends_unit, last_word};
use crate::over_why::read_ground;
use quic::codes::INTERNAL_ERROR;
#[cfg(verus_keep_ghost)]
use crate::gone_lift::lift_from;
use crate::gone_told::*;
use crate::gone_woken::slept_since;
use crate::home_rtt::{stayed, tps_as};
use crate::lives::*;
use crate::master::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
use h3::codes::H3_NO_ERROR;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

// =====================================================================================================================
// The statement
// =====================================================================================================================

/// No prefix of the acts gives a CONNECTION_CLOSE of ours any code but H3_NO_ERROR: nothing stands behind a close but that the server was asked
/// to stop.
#[verifier::opaque]
pub open spec fn stop_only(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|m: int, app: bool, c: u64| 0 <= m <= a.len() && #[trigger] close_known(h, cfg, l, a.take(m), PacketKind::OneRtt, app, c) ==> app && c
        == H3_NO_ERROR
}

/// Act `s` of `a` is the last packet taken, the close was never sent, the server was asked to stop by the time of it, and nothing else ever gave
/// a reason.
#[verifier::opaque]
pub open spec fn stopped_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, s: int) -> bool {
    &&& last_taken(a, s)
    &&& may_end(h, cfg, l, a, s + 1)
    &&& stop_only(h, cfg, l, a)
    &&& forall|i: int| s < i < a.len() ==> !((#[trigger] a[i]) is Sent)
    &&& !end_told(h, a, at) && !asked_ever(h, a)
    &&& time_of(h, a) < u64::MAX
}

/// Such a close that the limit of §8.1 held back: the client never proved its address, and sent nothing after the packet's datagram or the
/// server waited after the last it sent.
pub open spec fn closed_stopped(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int) -> bool {
    exists|s: int| #[trigger] stopped_at(h, cfg, l, a, at, s) && forall|x: Addr| #[trigger] one_address(h, l, x) ==> !validated(h, a, x) && (
        silent_after(h, cfg, l, a, s, x) || exists|k: int| #[trigger] slept_since(h, cfg, l, a, k, x))
}

// =====================================================================================================================
// The proof
// =====================================================================================================================

/// The drop of such a life: `ts` are the lives, `ls` the same whole.
#[verifier::spinoff_prover]
pub proof fn lemma_gone_stopped(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr)
    requires
        run_told(h, cfg, run, units, ts),
        ts == led_of(run, units, units.len() as int).0.ls,
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        ticks_ok(h, ts[j]),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        one_address(h, ls[j], x),
        one_clock(h),
        crate::gone_idle::clocked(h, ls[j]),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        closed_stopped(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    crate::gone_held::lemma_run_len(h, cfg, run, units);
    let l = ls[j];
    let (a, at) = (l.acts.drop_last(), l.acts.last()->Gone_at);
    let s = choose|s: int| #[trigger] stopped_at(h, cfg, l, a, at, s) && forall|x: Addr| #[trigger] one_address(h, l, x) ==> !validated(h, a, x)
        && (silent_after(h, cfg, l, a, s, x) || exists|k: int| #[trigger] slept_since(h, cfg, l, a, k, x));
    reveal(stopped_at);
    assert(!validated(h, a, x) && (silent_after(h, cfg, l, a, s, x) || exists|k: int| #[trigger] slept_since(h, cfg, l, a, k, x)));
    let (i, c) = crate::gone_lift::lemma_lift_from(h, cfg, run, units, ts, ls, j, x);
    lemma_stopped_drop(h, cfg, run, units, ts, ls, j, x, i, c, s);
}

/// ... held back, or out of time.
#[verifier::spinoff_prover]
proof fn lemma_stopped_drop(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int,
    c: ConnId, s: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        one_address(h, ls[j], x),
        one_clock(h),
        crate::gone_idle::clocked(h, ls[j]),
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        ticks_ok(h, ts[j]),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        stopped_at(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at, s),
        !validated(h, ls[j].acts.drop_last(), x),
        silent_after(h, cfg, ls[j], ls[j].acts.drop_last(), s, x) || exists|k: int| #[trigger] slept_since(h, cfg, ls[j], ls[j].acts.drop_last(), k, x),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    reveal(stopped_at);
    lemma_halted_why(h, cfg, run, units, ts, ls, j, x, i, c);
    if held_since(run, units, i, c) {
        let p = choose|p: int| 0 <= p < i && stays(run, c, p, i) && #[trigger] holds_back(run[p], units[p], c);
        assert(run[p].slots.contains_key(c));
        lemma_halted_unfit(h, cfg, run, units, ts, ls, j, x, i, c, p, s);
        lemma_stopped_held(h, cfg, run, units, ts, ls, j, x, i, c, p, s);
    } else {
        lemma_halted_waited(h, cfg, run, units, ts, ls, j, x, i, c, s);
    }
}

/// ... held back at view `p`: the unit `m` that ended the connection was the stopping server's `Part`.
#[verifier::spinoff_prover]
proof fn lemma_stopped_held(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr,
    i: int, c: ConnId, p: int, s: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        one_address(h, ls[j], x),
        one_clock(h),
        crate::gone_idle::clocked(h, ls[j]),
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        stopped_at(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at, s),
        0 <= p < i && stays(run, c, p, i) && holds_back(run[p], units[p], c),
        last_tick(ls[j].acts.drop_last()) matches Some(t0) && !close_fits(h, cfg, ls[j], ls[j].acts.drop_last(), t0 as nat, x),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    reveal(stopped_at);
    let m = lemma_ender_said(h, cfg, run, units, ts, ls, j, x, i, c, p);
    let l = ls[j];
    lemma_stop_said(h, cfg, run, units, ts, ls, j, x, i, c, m);
    let v = lemma_stop_place(h, cfg, run, units, ts, ls, j, x, i, c, m, s);
    assert(ls[j].acts.last()->Gone_at == run[i].hist.len() as int) by {
        reveal(crate::gone_lift::lift_from);
    }
    lemma_halted_end(h, cfg, run, units, ts, ls, j, x, i, c, m, v, s, s + 1);
}

/// The unit's close was H3_NO_ERROR's.
#[verifier::spinoff_prover]
proof fn lemma_stop_said(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int,
    c: ConnId, m: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        one_clock(h),
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        ender_said(h, cfg, run, units, ls[j], m, i, c, j),
        stop_only(h, cfg, ls[j], ls[j].acts.drop_last()),
    ensures
        units[m] is Part,
        run[m].slots.contains_key(c),
{
    hide(close_known);
    let q = run[m + 1].slots[c].q;
    let (app, code) = ((q.h3s.conn.v_close_spec()->0).0, (q.h3s.conn.v_close_spec()->0).1);
    let l = ls[j];
    let a = l.acts.drop_last();
    let f = whole_of(run, units, m + 1)[j];
    lemma_stop_code(h, cfg, run, units, ts, ls, j, x, i, c, m);
    assert(f =~= a.take(f.len() as int)) by {
        reveal(ender_said);
    }
    assert(app && code == H3_NO_ERROR) by {
        reveal(stop_only);
        reveal(ender_said);
    }
    lemma_stop_part(h, cfg, run, units, ts, ls, j, x, i, c, m);
}

/// What the ending unit's description says of the view after it.
#[verifier::spinoff_prover]
proof fn lemma_stop_facts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, l: Life, m: int, i: int, c: ConnId, j: int)
    requires
        ender_said(h, cfg, run, units, l, m, i, c, j),
    ensures
        ({
            let (a, f) = (l.acts.drop_last(), whole_of(run, units, m + 1)[j]);
            let a1 = led_of(run, units, m + 1).0.ls[j].acts;
            &&& 0 <= m && m + 1 < units.len()
            &&& run[m + 1].slots.contains_key(c) && run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Closing
            &&& run[m + 1].slots[c].q.h3s.conn.v_closes() == 0
            &&& led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j
            &&& strip(a1) == strip(f) && starts(a1) && starts(f)
            &&& f.len() <= a.len() && a.take(f.len() as int) == f
        }),
{
}

/// ... and of its slot.
#[verifier::spinoff_prover]
proof fn lemma_stop_view(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, l: Life, m: int, i: int, c: ConnId, j: int)
    requires
        ender_said(h, cfg, run, units, l, m, i, c, j),
    ensures
        0 <= m && m + 1 < units.len(),
        run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Closing,
        run[m + 1].slots[c].q.h3s.conn.v_closes() == 0,
        led_of(run, units, m + 1).0.who.contains_key(c),
        led_of(run, units, m + 1).0.who[c] == j,
{
}

/// The slot `c` at view `k` holds a close, one whose code the view's acts, moved on, give.
#[verifier::opaque]
pub closed spec fn slot_shown(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, k: int, c: ConnId, j: int) -> bool {
    let q = run[k].slots[c].q;
    &&& q.h3s.conn.v_close_spec() is Some
    &&& crate::over_why::close_moves(h, cfg, ts[j], led_of(run, units, k).0.ls[j].acts, whole(run, units, ts)[j], whole_of(run, units, k)[j],
        PacketKind::OneRtt, (q.h3s.conn.v_close_spec()->0).0, (q.h3s.conn.v_close_spec()->0).1)
}

/// A closing connection holds its close.
#[verifier::spinoff_prover]
proof fn lemma_stop_spec(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Closing,
    ensures
        run[k].slots[c].q.h3s.conn.v_close_spec() is Some,
{
    hide(server_ok_run);
    hide(run_ok);
    hide(led_of);
    crate::drain_told::lemma_told_upto(h, cfg, run, units, k);
    reveal(crate::drain_told::all_told);
}

/// The slot's close is there, and its code one that the acts of the view, moved on, give.
#[verifier::spinoff_prover]
proof fn lemma_stop_shown(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, k: int, c: ConnId, j: int)
    requires
        run_told(h, cfg, run, units, ts),
        run_ok(h, cfg, run, units),
        server_ok_run(h, cfg, run, units),
        one_clock(h),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        led_of(run, units, k).0.who[c] == j,
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Closing,
        run[k].slots[c].q.h3s.conn.v_closes() == 0,
    ensures
        slot_shown(h, cfg, run, units, ts, k, c, j),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(run_told);
    hide(crate::over_why::close_moves);
    hide(led_of);
    lemma_stop_spec(h, cfg, run, units, k, c);
    crate::over_why::lemma_closing_end(h, cfg, run, units, ts, k, c);
    reveal(slot_shown);
}

/// The code the slot holds after that unit is one the whole acts up to there give.
#[verifier::spinoff_prover]
proof fn lemma_stop_code(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int,
    c: ConnId, m: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        one_clock(h),
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        ender_said(h, cfg, run, units, ls[j], m, i, c, j),
    ensures
        ({
            let q = run[m + 1].slots[c].q;
            close_known(h, cfg, ls[j], whole_of(run, units, m + 1)[j], PacketKind::OneRtt, (q.h3s.conn.v_close_spec()->0).0,
                (q.h3s.conn.v_close_spec()->0).1)
        }),
        run[m + 1].slots[c].q.h3s.conn.v_close_spec() is Some,
{
    hide(server_ok_run);
    hide(ender_said);
    hide(close_known);
    hide(crate::over_why::close_moves);
    assert(run_ok(h, cfg, run, units) && run_told(h, cfg, run, units, ts) && server_ok_run(h, cfg, run, units)) by {
        reveal(crate::gone_lift::lift_from);
        reveal(run_told);
    }
    lemma_stop_view(h, cfg, run, units, ls[j], m, i, c, j);
    lemma_stop_shown(h, cfg, run, units, ts, m + 1, c, j);
    lemma_stop_end(h, cfg, run, units, ts, ls, j, x, i, c, m);
}

/// ... moved on to the whole life's.
#[verifier::spinoff_prover]
proof fn lemma_stop_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int,
    c: ConnId, m: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        one_clock(h),
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        slot_shown(h, cfg, run, units, ts, m + 1, c, j),
        ender_said(h, cfg, run, units, ls[j], m, i, c, j),
    ensures
        ({
            let q = run[m + 1].slots[c].q;
            close_known(h, cfg, ls[j], whole_of(run, units, m + 1)[j], PacketKind::OneRtt, (q.h3s.conn.v_close_spec()->0).0,
                (q.h3s.conn.v_close_spec()->0).1)
        }),
        run[m + 1].slots[c].q.h3s.conn.v_close_spec() is Some,
{
    hide(close_known);
    hide(ender_said);
    hide(alike);
    hide(crate::over_why::close_moves);
    let l = ls[j];
    let f = whole_of(run, units, m + 1)[j];
    let a1 = led_of(run, units, m + 1).0.ls[j].acts;
    let q = run[m + 1].slots[c].q;
    let (app, code) = ((q.h3s.conn.v_close_spec()->0).0, (q.h3s.conn.v_close_spec()->0).1);
    lemma_stop_whole(h, cfg, run, units, ts, ls, j, x, i, c);
    lemma_stop_alike(h, cfg, run, units, ts[j], l, m, i, c, j);
    assert(q.h3s.conn.v_close_spec() is Some && crate::over_why::close_moves(h, cfg, ts[j], a1, l, f, PacketKind::OneRtt, app, code)) by {
        reveal(slot_shown);
    }
    lemma_stop_known(h, cfg, ts[j], l, a1, f, app, code);
}

/// The whole life, as the run has it.
#[verifier::spinoff_prover]
proof fn lemma_stop_whole(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int,
    c: ConnId)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        0 <= j < ts.len(),
    ensures
        ls[j] == whole(run, units, ts)[j],
        same_life(ts[j], ls[j]),
        ts[j].acts.len() > 0,
        ls[j].acts.len() > 0,
{
    hide(run_told);
    hide(whole_of);
    hide(led_of);
    hide(strip);
    hide(starts);
    reveal(crate::gone_lift::lift_from);
    reveal(same_life);
}

/// The view's acts after the unit, and the whole ones up to there, differ in loss recovery's only.
#[verifier::spinoff_prover]
proof fn lemma_stop_alike(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, t: Life, l: Life, m: int, i: int, c: ConnId, j: int)
    requires
        ender_said(h, cfg, run, units, l, m, i, c, j),
        same_life(t, l),
        l.acts.len() > 0,
    ensures
        alike(t, l, led_of(run, units, m + 1).0.ls[j].acts, whole_of(run, units, m + 1)[j]),
        whole_of(run, units, m + 1)[j].is_prefix_of(l.acts),
{
    lemma_stop_facts(h, cfg, run, units, l, m, i, c, j);
    let f = whole_of(run, units, m + 1)[j];
    assert(l.acts.take(f.len() as int) =~= l.acts.drop_last().take(f.len() as int));
    reveal(same_life);
}

#[verifier::spinoff_prover]
proof fn lemma_stop_known(h: Seq<Ev>, cfg: SpecConfig, t: Life, l: Life, a1: Seq<Act>, f: Seq<Act>, app: bool, code: u64)
    requires
        one_clock(h),
        same_life(t, l) && life_timed(h, t) && life_timed(h, l),
        t.acts.len() > 0,
        alike(t, l, a1, f),
        f.is_prefix_of(l.acts),
        crate::over_why::close_moves(h, cfg, t, a1, l, f, PacketKind::OneRtt, app, code),
    ensures
        close_known(h, cfg, l, f, PacketKind::OneRtt, app, code),
{
    if !app && code == INTERNAL_ERROR && !read_ground(h, cfg, t, a1) {
        assert(crate::shut_silent::full_moves(h, cfg, l, f, a1));
    }
    crate::shut_silent::lemma_known_moved(h, cfg, t, l, a1, f, PacketKind::OneRtt, app, code);
}

/// ... so that unit was a stopping server's `Part`.
#[verifier::spinoff_prover]
proof fn lemma_stop_part(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int,
    c: ConnId, m: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        ender_said(h, cfg, run, units, ls[j], m, i, c, j),
        run[m + 1].slots[c].q.h3s.conn.v_close_spec() matches Some((app, code, _)) && app && code == H3_NO_ERROR,
    ensures
        units[m] is Part,
        run[m].slots.contains_key(c),
{
    hide(server_ok_run);
    reveal(ender_said);
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(crate::gone_lift::lift_from);
        reveal(run_told);
    }
    assert(run[m].slots.contains_key(c) ==> conn_open(run[m].slots[c].q));
    assert(shows_app(run, c, m + 1, H3_NO_ERROR)) by {
        reveal(shows_app);
    }
    lemma_shut_part(h, cfg, run, units, m, c);
}

/// A unit takes no act from a life.
proof fn lemma_acts_grew(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < units.len(),
        0 <= j < led_of(run, units, m).0.ls.len(),
    ensures
        j < led_of(run, units, m + 1).0.ls.len(),
        led_of(run, units, m).0.ls[j].acts.len() <= led_of(run, units, m + 1).0.ls[j].acts.len(),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
    crate::judged_run::lemma_unit_at(h, cfg, run, units, m);
    assert(grows(w.ls, w2.ls)) by {
        reveal(crate::judged_run::unit_at);
    }
    assert(life_grows(w.ls[j], w2.ls[j]));
}

/// The packet was there before that unit, which took none.
#[verifier::spinoff_prover]
proof fn lemma_stop_place(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int,
    c: ConnId, m: int, s: int) -> (v: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        ender_said(h, cfg, run, units, ls[j], m, i, c, j),
        units[m] is Part,
        run[m].slots.contains_key(c),
        last_taken(ls[j].acts.drop_last(), s),
    ensures
        last_word(led_of(run, units, i).0.ls[j].acts, v, led_of(run, units, m).0.ls[j].acts.len()),
        s + 1 <= whole_of(run, units, m + 1)[j].len(),
{
    hide(server_ok_run);
    reveal(ender_said);
    reveal(crate::gone_lift::lift_from);
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    let a = ls[j].acts.drop_last();
    let a0 = led_of(run, units, i).0.ls[j].acts;
    let f = whole_of(run, units, m + 1)[j];
    let a1 = led_of(run, units, m + 1).0.ls[j].acts;
    assert(strip(a) == strip(a0));
    assert(f.len() <= a.len() && a.take(f.len() as int) == f && a1.is_prefix_of(a0) && strip(a1) == strip(f));
    let v = crate::gone_stop::lemma_took_blind(a0, a, s);
    crate::gone_stop::lemma_part_hears_nothing(h, cfg, run, units, m, i, c, v);
    crate::gone_stop::lemma_ender_at(h, cfg, run, units, m, i, c, v);
    let len = led_of(run, units, m).0.ls[j].acts.len() as int;
    assert(len <= a1.len()) by {
        lemma_acts_grew(h, cfg, run, units, m, j);
    }
    assert(a[s] is Opened);
    let w = lemma_place(a0, a, s);
    assert(a0[w] is Opened) by {
        assert(blank(a0[w]) == blank(a[s]));
    }
    assert(w <= v) by {
        if v < w {
            assert(!heard_act(a0[w]));
        }
    }
    assert(s < f.len()) by {
        if s >= f.len() {
            lemma_strip_take(a, f.len() as int, s);
            lemma_strip_take(a0, w, a1.len() as int);
            assert(a0.take(a1.len() as int) =~= a1);
            assert(a.take(f.len() as int) =~= f);
        }
    }
    v
}

} // verus!
