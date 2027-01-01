//! `master::gone_ok` of a connection whose close was held back (`gone_held`, `gone_woken`) where no packet gave the reason: the reason came
//! with a later clock read, as a server asked to stop has one (RFC 9114 §5.2). The unit that ended the connection left a reason in its acts
//! (`gone_pn::lemma_closing_said`), so it stands behind the first one the acts show, hence behind that clock read: it took no packet, and the
//! connection was kept three PTOs from no earlier than the reason (RFC 9000 §10.2). The close still did not fit by §8.1 when the state went.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::gone::*;
use crate::gone_fed::last_taken;
use crate::gone_held::silent_after;
use crate::gone_kept::{ends_unit, last_word, lemma_ends_unit};
#[cfg(verus_keep_ghost)]
use crate::gone_lift::lemma_drop_side;
use crate::blind_rest::alike;
use crate::slept::*;
#[cfg(verus_keep_ghost)]
use crate::gone_lift::lift_from;
use crate::gone_told::*;
use crate::gone_kept::end_of;
#[cfg(verus_keep_ghost)]
use quic::api_spec::numbered::spent_count;
use crate::gone_woken::slept_since;
use crate::home::*;
use crate::home_rtt::{stayed, tps_as};
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
use quic::route::ConnId;

verus! {

// =====================================================================================================================
// The statement
// =====================================================================================================================

/// Act `s` of `a` is the last packet taken; the close was never sent; and a reason to close first stands at the first `n` acts, a clock read
/// (act `t`) between the packet and that.
#[verifier::opaque]
pub open spec fn halted_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, s: int, t: int, n: int) -> bool {
    &&& last_taken(a, s)
    &&& s < t < n <= a.len() && a[t] is Tick
    &&& may_end(h, cfg, l, a, n)
    &&& forall|m: int| 0 <= m < n ==> !#[trigger] reason_at(h, cfg, l, a, m)
    &&& forall|i: int| s < i < a.len() ==> !((#[trigger] a[i]) is Sent)
    &&& !end_told_late(h, a, at) && !asked_ever(h, a)
    &&& time_of(h, a) < u64::MAX
}

/// The first `n` of the acts let a CONNECTION_CLOSE of ours be sent.
#[verifier::opaque]
pub open spec fn may_end(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int) -> bool {
    exists|app: bool, c: u64| #[trigger] may_close(h, cfg, l, a.take(n), app, c)
}

/// The first `m` of the acts give a reason that a CONNECTION_CLOSE of ours would carry.
#[verifier::opaque]
pub open spec fn reason_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, m: int) -> bool {
    exists|k: quic::payload::PacketKind, app: bool, c: u64| #[trigger] close_known(h, cfg, l, a.take(m), k, app, c)
}

/// Such a close that the limit of §8.1 held back: the client never proved its address, and sent nothing after the packet's datagram or the
/// server waited after the last it sent.
pub open spec fn closed_halted(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int) -> bool {
    exists|s: int, t: int, n: int| #[trigger] halted_at(h, cfg, l, a, at, s, t, n) && forall|x: Addr| #[trigger] one_address(h, l, x)
        ==> !validated(h, a, x) && (silent_after(h, cfg, l, a, s, x) || exists|k: int| #[trigger] slept_since(h, cfg, l, a, k, x))
}

// =====================================================================================================================
// The unit that ended it
// =====================================================================================================================

/// A connection closing at view `p` and not open since view `k` was closing at view `k`: none goes back (RFC 9000 §10.2).
proof fn lemma_closing_back(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, p: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= p <= units.len(),
        stays(run, c, k, p),
        !(run[k].slots[c].q.h3s.conn.v_phase_spec() is Open),
        run[p].slots[c].q.h3s.conn.v_phase_spec() is Closing,
    ensures
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Closing,
    decreases p - k,
{
    if k < p {
        assert(run[k].slots.contains_key(c) && run[k + 1].slots.contains_key(c) && stays(run, c, k + 1, p));
        crate::wrote::lemma_led_step(h, cfg, run, units, k);
        assert(unit_ok(run[k], units[k], run[k + 1]) && run[k].hist.is_prefix_of(run[k + 1].hist));
        crate::drain_told::lemma_unit_as(run[k], units[k], run[k + 1], c);
        assert(!(run[k + 1].slots[c].q.h3s.conn.v_phase_spec() is Open));
        lemma_closing_back(h, cfg, run, units, k + 1, p, c);
    }
}

/// ... and had counted no close as sent, if it has not at view `p`.
proof fn lemma_closes_back(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, p: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units),
        0 <= k <= p <= units.len(),
        stays(run, c, k, p),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Closing,
        run[p].slots[c].q.h3s.conn.v_phase_spec() is Closing,
        run[p].slots[c].q.h3s.conn.v_closes() == 0,
    ensures
        run[k].slots[c].q.h3s.conn.v_closes() == 0,
{
    assert(crate::gone_late::explained(h, cfg, run, units)) by {
        reveal(crate::gone_late::explained);
    }
    crate::gone_late::lemma_units_went(h, cfg, run, units, k, p, c);
    reveal(crate::gone_late::went_on_closing);
}

/// The clock read that stands in the whole acts `f` after unit `m` stands in the lives' own no later than where `m` began: the unit, which ended
/// the connection, is no clock read's, or gave the life nothing else.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_before_ender(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, j: int, f: Seq<Act>, t: int) -> (t1: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < units.len(),
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
        strip(led_of(run, units, m + 1).0.ls[j].acts) == strip(f),
        0 <= t < f.len(),
        f[t] is Tick,
    ensures
        ({
            let a1 = led_of(run, units, m + 1).0.ls[j].acts;
            &&& 0 <= t1 < a1.len() && a1[t1] is Tick && strip(a1.take(t1)) == strip(f.take(t))
            &&& j < led_of(run, units, m).0.ls.len() && t1 <= led_of(run, units, m).0.ls[j].acts.len()
        }),
{
    let a1 = led_of(run, units, m + 1).0.ls[j].acts;
    let t1 = lemma_place(a1, f, t);
    assert(a1[t1] is Tick) by {
        assert(blank(a1[t1]) == blank(f[t]));
    }
    lemma_tick_before(h, cfg, run, units, m, j, t1);
    t1
}

/// A `Tick` of life `j` after unit `m` was among its acts before the unit, or is the unit's own.
#[verifier::spinoff_prover]
proof fn lemma_tick_before(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, j: int, t: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < units.len(),
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
        0 <= t < led_of(run, units, m + 1).0.ls[j].acts.len(),
        led_of(run, units, m + 1).0.ls[j].acts[t] is Tick,
    ensures
        j < led_of(run, units, m).0.ls.len() && t <= led_of(run, units, m).0.ls[j].acts.len(),
{
    let (w, w2) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
    let from = if j < w.ls.len() { w.ls[j].acts.len() as int } else { 0 };
    let xs = w2.ls[j].acts.skip(from);
    assert(j < w.ls.len() ==> from <= w2.ls[j].acts.len()) by {
        crate::judged_run::lemma_unit_at(h, cfg, run, units, m);
        assert(grows(w.ls, w2.ls)) by {
            reveal(crate::judged_run::unit_at);
        }
        if j < w.ls.len() {
            assert(life_grows(w.ls[j], w2.ls[j]));
        }
    }
    let y = crate::shut_ticks::lemma_unit_ticks(h, cfg, run, units, m, j);
    if y {
        assert(xs == seq![Act::Tick { at: run[m].hist.len() as int }]);
        assert(xs.len() == 1);
    } else {
        if t >= from {
            assert(!(xs[t - from] is Tick)) by {
                reveal(crate::shut_ticks::tickless);
            }
            assert(xs[t - from] == w2.ls[j].acts[t]);
        }
    }
}

/// The drop of such a life: `ts` are the lives, `ls` the same whole.
#[verifier::spinoff_prover]
pub proof fn lemma_gone_halted(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr)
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
        closed_halted(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    crate::gone_held::lemma_run_len(h, cfg, run, units);
    let l = ls[j];
    let (a, at) = (l.acts.drop_last(), l.acts.last()->Gone_at);
    let (s, t, n) = choose|s: int, t: int, n: int| #[trigger] halted_at(h, cfg, l, a, at, s, t, n) && forall|x: Addr| #[trigger] one_address(h, l, x)
        ==> !validated(h, a, x) && (silent_after(h, cfg, l, a, s, x) || exists|k: int| #[trigger] slept_since(h, cfg, l, a, k, x));
    reveal(halted_at);
    assert(!validated(h, a, x) && (silent_after(h, cfg, l, a, s, x) || exists|k: int| #[trigger] slept_since(h, cfg, l, a, k, x)));
    let (i, c) = crate::gone_lift::lemma_lift_from(h, cfg, run, units, ts, ls, j, x);
    lemma_halted_drop(h, cfg, run, units, ts, ls, j, x, i, c, s, t, n);
}

/// The acts of life `j` at view `n`, the same whole.
#[verifier::spinoff_prover]
proof fn lemma_whole_like(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, n: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= n <= units.len(),
        0 <= j < led_of(run, units, n).0.ls.len(),
    ensures
        ({
            let (a, f) = (led_of(run, units, n).0.ls[j].acts, whole_of(run, units, n)[j]);
            &&& strip(a) == strip(f) && starts(a) && starts(f)
        }),
{
    lemma_wholes_upto(h, cfg, run, units, n, n);
    lemma_led_heard(h, cfg, run, units, n);
    reveal(wholes);
}

/// The unit `m` that ended the connection, held back at view `p`: the whole acts after it give a reason, and are the first of those before the
/// drop.
pub open spec fn ender_said(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, l: Life, m: int, i: int, c: ConnId, j: int) -> bool {
    let (a, f) = (l.acts.drop_last(), whole_of(run, units, m + 1)[j]);
    let a1 = led_of(run, units, m + 1).0.ls[j].acts;
    &&& ends_unit(run, m, i, c) && m + 1 < units.len()
    &&& run[m + 1].slots.contains_key(c) && run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Closing && run[m + 1].slots[c].q.h3s.conn.v_closes() == 0
    &&& led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j
    &&& 0 <= j < led_of(run, units, m + 1).0.ls.len()
    &&& strip(a1) == strip(f) && starts(a1) && starts(f)
    &&& a1.is_prefix_of(led_of(run, units, i).0.ls[j].acts)
    &&& f.len() <= a.len() && a.take(f.len() as int) == f
    &&& exists|n2: int| 0 <= n2 <= f.len() && #[trigger] reason_at(h, cfg, l, a, n2)
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_ender_said(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId,
    p: int) -> (m: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        one_clock(h),
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        0 <= p < i && stays(run, c, p, i) && holds_back(run[p], units[p], c),
    ensures
        ender_said(h, cfg, run, units, ls[j], m, i, c, j),
{
    reveal(crate::gone_lift::lift_from);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ts)) by {
        reveal(run_told);
    }
    crate::gone_held::lemma_run_len(h, cfg, run, units);
    assert(run[p].slots.contains_key(c));
    let m = lemma_ends_unit(h, cfg, run, units, p, c);
    assert(stays(run, c, m + 1, i)) by {
        assert forall|q: int| m + 1 <= q <= i implies (#[trigger] run[q]).slots.contains_key(c) by {
            if q <= p {
                assert(stays(run, c, m + 1, p));
            } else {
                assert(stays(run, c, p, i));
            }
        }
    }
    assert(ends_unit(run, m, i, c));
    lemma_closing_back(h, cfg, run, units, m + 1, p, c);
    crate::gone_told::lemma_who_back(h, cfg, run, units, m + 1, i, c);
    assert(run[m + 1].slots.contains_key(c)) by {
        assert(stays(run, c, m + 1, i));
    }
    assert(run[m + 1].slots[c].q.h3s.conn.v_closes() == 0) by {
        lemma_closes_back(h, cfg, run, units, m + 1, p, c);
    }
    lemma_ender_reason(h, cfg, run, units, ts, ls, j, x, i, c, m);
    m
}

/// ... what it says of the acts.
#[verifier::spinoff_prover]
proof fn lemma_ender_reason(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId,
    m: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        one_clock(h),
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        ends_unit(run, m, i, c),
        m + 1 < units.len(),
        run[m + 1].slots.contains_key(c),
        run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Closing,
        run[m + 1].slots[c].q.h3s.conn.v_closes() == 0,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m + 1).0.ls.len(),
    ensures
        ender_said(h, cfg, run, units, ls[j], m, i, c, j),
{
    reveal(crate::gone_lift::lift_from);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ts)) by {
        reveal(run_told);
    }
    crate::gone_held::lemma_run_len(h, cfg, run, units);
    let l = ls[j];
    let a = l.acts.drop_last();
    let f = whole_of(run, units, m + 1)[j];
    let a1 = led_of(run, units, m + 1).0.ls[j].acts;
    assert(!moved_about(h, ts[j]) && strip(l.acts) == strip(ts[j].acts));
    lemma_drop_side(h, cfg, run, units, ts, m, i, c, j, ts[j].acts, l.acts);
    lemma_whole_like(h, cfg, run, units, m + 1, j);
    assert(a1.is_prefix_of(led_of(run, units, i).0.ls[j].acts)) by {
        crate::gone_tied::lemma_shut_on(h, cfg, run, units, ts, m + 1, i, c, j);
    }
    assert(f.len() <= a.len() && a.take(f.len() as int) == f);
    assert(alike(ts[j], l, a1, f) && f.is_prefix_of(l.acts)) by {
        reveal(same_life);
        assert(l.acts.take(f.len() as int) =~= a.take(f.len() as int));
    }
    crate::gone_pn::lemma_closing_said(h, cfg, run, units, ts, m + 1, c);
    crate::gone_pn::lemma_said_carried(h, cfg, ts[j], l, a1, f);
    let n2 = choose|n2: int| #[trigger] shut_from(h, cfg, l, f, n2);
    assert(f.take(n2) =~= a.take(n2));
    assert(reason_at(h, cfg, l, a, n2)) by {
        reveal(reason_at);
    }
}

/// ... the drop: held back, or out of time.
#[verifier::spinoff_prover]
proof fn lemma_halted_drop(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId,
    s: int, t: int, n: int)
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
        halted_at(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at, s, t, n),
        !validated(h, ls[j].acts.drop_last(), x),
        silent_after(h, cfg, ls[j], ls[j].acts.drop_last(), s, x) || exists|k: int| #[trigger] slept_since(h, cfg, ls[j], ls[j].acts.drop_last(), k, x),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    reveal(halted_at);
    let l = ls[j];
    let (a, at) = (l.acts.drop_last(), l.acts.last()->Gone_at);
    lemma_halted_why(h, cfg, run, units, ts, ls, j, x, i, c);
    if held_since(run, units, i, c) {
        let p = choose|p: int| 0 <= p < i && stays(run, c, p, i) && #[trigger] holds_back(run[p], units[p], c);
        assert(run[p].slots.contains_key(c));
        lemma_halted_unfit(h, cfg, run, units, ts, ls, j, x, i, c, p, s);
        lemma_halted_held(h, cfg, run, units, ts, ls, j, x, i, c, p, s, t, n);
    } else {
        lemma_halted_waited(h, cfg, run, units, ts, ls, j, x, i, c, s);
    }
}

/// What took a slot of which the acts tell no end.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_halted_why(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        one_clock(h),
        !end_told_late(h, ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at),
        !asked_ever(h, ls[j].acts.drop_last()),
        time_of(h, ls[j].acts.drop_last()) < u64::MAX,
    ensures
        held_since(run, units, i, c) || exists|m: int| #[trigger] timed_slot(run, units, m, i, c),
        ls[j].acts.last()->Gone_at == run[i].hist.len() as int,
        0 <= j < led_of(run, units, i).0.ls.len(),
{
    let a = ls[j].acts.drop_last();
    assert({
        &&& run_told(h, cfg, run, units, ts)
        &&& 0 <= i < units.len() && run[i].slots.contains_key(c)
        &&& run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed
        &&& led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j
        &&& starts(a) && starts(led_of(run, units, i).0.ls[j].acts)
        &&& strip(a) == strip(led_of(run, units, i).0.ls[j].acts)
        &&& ls[j].acts.last()->Gone_at == run[i].hist.len() as int
    }) by {
        reveal(crate::gone_lift::lift_from);
    }
    assert(0 <= j < led_of(run, units, i).0.ls.len()) by {
        assert(server_ok_run(h, cfg, run, units)) by {
            reveal(run_told);
        }
        lemma_led_heard(h, cfg, run, units, i);
        reveal(world_ok);
    }
    crate::gone_held::lemma_why_closed(h, cfg, run, units, ts, i, c, j, a);
}

/// ... out of time.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_halted_waited(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId,
    s: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        one_address(h, ls[j], x),
        one_clock(h),
        crate::gone_idle::clocked(h, ls[j]),
        last_taken(ls[j].acts.drop_last(), s),
        forall|u: int| s < u < ls[j].acts.drop_last().len() ==> !((#[trigger] ls[j].acts.drop_last()[u]) is Sent),
        exists|m: int| #[trigger] timed_slot(run, units, m, i, c),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    let m = choose|m: int| #[trigger] timed_slot(run, units, m, i, c);
    crate::gone_held::lemma_held_timed(h, cfg, run, units, ts, ls, j, x, i, c, m, s);
}

/// The close of a slot held back at view `p` did not fit: by the datagrams of the client's that came before the read the server waited from.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_halted_unfit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId,
    p: int, s: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        ticks_ok(h, ts[j]),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        0 <= p < i && stays(run, c, p, i) && holds_back(run[p], units[p], c),
        0 <= s < ls[j].acts.drop_last().len() && ls[j].acts.drop_last()[s] is Opened,
        !end_told_late(h, ls[j].acts.drop_last(), run[i].hist.len() as int),
        !validated(h, ls[j].acts.drop_last(), x),
        silent_after(h, cfg, ls[j], ls[j].acts.drop_last(), s, x) || exists|k: int| #[trigger] slept_since(h, cfg, ls[j], ls[j].acts.drop_last(), k, x),
    ensures
        last_tick(ls[j].acts.drop_last()) matches Some(t0) && !close_fits(h, cfg, ls[j], ls[j].acts.drop_last(), t0 as nat, x),
{
    reveal(crate::gone_lift::lift_from);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ts)) by {
        reveal(run_told);
    }
    let l = ls[j];
    let a = l.acts.drop_last();
    assert(j < led_of(run, units, i).0.ls.len()) by {
        lemma_led_heard(h, cfg, run, units, i);
        reveal(world_ok);
    }
    if silent_after(h, cfg, l, a, s, x) {
        assert(run[p].slots.contains_key(c) && led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j
            && j < led_of(run, units, p).0.ls.len()) by {
            crate::gone_told::lemma_who_back(h, cfg, run, units, p, i, c);
            lemma_led_heard(h, cfg, run, units, p);
            reveal(world_ok);
        }
        crate::gone_held::lemma_one_path(h, cfg, run, units, ls, p, c, j, x);
        crate::gone_held::lemma_unfit(h, cfg, run, units, ts, ls, p, i, c, j, x, s);
    } else {
        let k = choose|k: int| #[trigger] slept_since(h, cfg, l, a, k, x);
        crate::gone_woken::lemma_woken_unfit(h, cfg, run, units, ts, ls, p, i, c, j, x, k);
    }
}

/// ... held back at view `p`.
#[verifier::spinoff_prover]
proof fn lemma_halted_held(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId,
    p: int, s: int, t: int, n: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        one_address(h, ls[j], x),
        one_clock(h),
        crate::gone_idle::clocked(h, ls[j]),
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        halted_at(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at, s, t, n),
        0 <= p < i && stays(run, c, p, i) && holds_back(run[p], units[p], c),
        last_tick(ls[j].acts.drop_last()) matches Some(t0) && !close_fits(h, cfg, ls[j], ls[j].acts.drop_last(), t0 as nat, x),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    reveal(halted_at);
    let m = lemma_ender_said(h, cfg, run, units, ts, ls, j, x, i, c, p);
    let l = ls[j];
    let f = whole_of(run, units, m + 1)[j];
    assert(n <= f.len()) by {
        reveal(ender_said);
        let a = l.acts.drop_last();
        let n2 = choose|n2: int| 0 <= n2 <= f.len() && #[trigger] reason_at(h, cfg, l, a, n2);
        if n2 < n {
            assert(!reason_at(h, cfg, l, a, n2));
        }
    }
    let v = lemma_halted_place(h, cfg, run, units, ts, ls, j, x, i, c, m, s, t, n);
    assert(ls[j].acts.last()->Gone_at == run[i].hist.len() as int) by {
        reveal(crate::gone_lift::lift_from);
    }
    lemma_halted_end(h, cfg, run, units, ts, ls, j, x, i, c, m, v, s, n);
}

/// The packet was there before the unit, and the clock read between.
#[verifier::spinoff_prover]
proof fn lemma_halted_place(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId,
    m: int, s: int, t: int, n: int) -> (v: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        ender_said(h, cfg, run, units, ls[j], m, i, c, j),
        halted_at(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at, s, t, n),
        n <= whole_of(run, units, m + 1)[j].len(),
    ensures
        run[m].slots.contains_key(c),
        led_of(run, units, i).0.who[c] == j,
        last_word(led_of(run, units, i).0.ls[j].acts, v, led_of(run, units, m).0.ls[j].acts.len()),
{
    reveal(halted_at);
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
    assert(f.len() <= a.len() && a.take(f.len() as int) == f && a1.is_prefix_of(a0));
    assert(0 <= t < n && n <= f.len());
    lemma_tick_whole(a, f, t);
    let t1 = lemma_before_ender(h, cfg, run, units, m, c, j, f, t);
    let v = lemma_word_before(a, a0, a1, f, s, t, t1);
    crate::gone_woken::lemma_slot_step(h, cfg, run, units, m, c, j);
    v
}

/// A `Tick` among the first acts.
pub(crate) proof fn lemma_tick_whole(a: Seq<Act>, f: Seq<Act>, t: int)
    requires
        f.len() <= a.len() && a.take(f.len() as int) == f,
        0 <= t < f.len(),
        a[t] is Tick,
    ensures
        f[t] is Tick,
{
    assert(a.take(f.len() as int)[t] == a[t]);
}

/// The last packet, act `s` of the whole acts `a`, stands in `a0`, the lives' own, before the clock read `t1`, which is act `t` of `f`, the first
/// of `a`.
#[verifier::spinoff_prover]
proof fn lemma_word_before(a: Seq<Act>, a0: Seq<Act>, a1: Seq<Act>, f: Seq<Act>, s: int, t: int, t1: int) -> (v: int)
    requires
        strip(a) == strip(a0),
        f.len() <= a.len() && a.take(f.len() as int) == f,
        a1.is_prefix_of(a0),
        last_taken(a, s),
        s < t < f.len() && a[t] is Tick,
        0 <= t1 < a1.len() && a1[t1] is Tick,
        strip(a1.take(t1)) == strip(f.take(t)),
    ensures
        0 <= v < t1 && live_act(a0[v]) && a0[v] is Opened && !works_on(a0, v + 1),
        forall|u: int| v < u < a0.len() ==> !heard_act(#[trigger] a0[u]),
{
    let v = crate::gone_stop::lemma_took_blind(a0, a, s);
    let w = lemma_place(a0, a, s);
    assert(f.take(t) =~= a.take(t));
    assert(a0.take(t1) =~= a1.take(t1) && a0[t1] == a1[t1]);
    assert(w < t1) by {
        lemma_place_order(a0, a, s, t, w, t1);
    }
    assert(a0[w] is Opened) by {
        assert(blank(a0[w]) == blank(a[s]));
    }
    assert(w <= v) by {
        if v < w {
            assert(!heard_act(a0[w]));
        }
    }
    assert(v <= w) by {
        if w < v {
            let z = lemma_place(a, a0, v);
            assert(blank(a[z]) == blank(a0[v]));
            lemma_place_order(a, a0, w, v, s, z);
            assert(!heard_act(a[z]));
        }
    }
    w
}

/// Its closing period was over (RFC 9000 §10.2).
#[verifier::spinoff_prover]
proof fn lemma_halted_lasted(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId,
    m: int, v: int, s: int, n: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        one_address(h, ls[j], x),
        one_clock(h),
        crate::gone_idle::clocked(h, ls[j]),
        ender_said(h, cfg, run, units, ls[j], m, i, c, j),
        run[m].slots.contains_key(c),
        last_word(led_of(run, units, i).0.ls[j].acts, v, led_of(run, units, m).0.ls[j].acts.len()),
        last_taken(ls[j].acts.drop_last(), s),
        s < n <= whole_of(run, units, m + 1)[j].len(),
        forall|u: int| s < u < ls[j].acts.drop_last().len() ==> !((#[trigger] ls[j].acts.drop_last()[u]) is Sent),
        may_end(h, cfg, ls[j], ls[j].acts.drop_last(), n),
        last_tick(ls[j].acts.drop_last()) matches Some(t0) && !close_fits(h, cfg, ls[j], ls[j].acts.drop_last(), t0 as nat, x),
        end_of(run, m, c) <= run[i].last_now,
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    reveal(ender_said);
    reveal(crate::gone_lift::lift_from);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)) by {
        reveal(run_told);
    }
    let l = ls[j];
    let f = whole_of(run, units, m + 1)[j];
    assert(tps_as(led_of(run, units, units.len() as int).0, ls));
    crate::gone_lift::lemma_lasts_pto(h, cfg, run, units, ls, m, i, c, v, x, j, f);
    assert(!moved_about(h, ts[j]) && strip(l.acts) == strip(ts[j].acts));
    lemma_drop_side(h, cfg, run, units, ts, m, i, c, j, ts[j].acts, l.acts);
    let a = l.acts.drop_last();
    assert(a.take(f.len() as int) == f && f.len() <= a.len() && l.acts.len() > 1);
    assert(time_of(h, a.take(f.len() as int)) + kept_for(h, cfg, l, a.take(f.len() as int), false) <= time_of(h, a));
    lemma_halted_over(h, cfg, l, x, s, n, f.len() as int);
}

/// Why the unit ended it, or ran out its timer.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_halted_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId,
    m: int, v: int, s: int, n: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        one_address(h, ls[j], x),
        one_clock(h),
        crate::gone_idle::clocked(h, ls[j]),
        ender_said(h, cfg, run, units, ls[j], m, i, c, j),
        run[m].slots.contains_key(c),
        last_word(led_of(run, units, i).0.ls[j].acts, v, led_of(run, units, m).0.ls[j].acts.len()),
        last_taken(ls[j].acts.drop_last(), s),
        s < n <= whole_of(run, units, m + 1)[j].len(),
        forall|u: int| s < u < ls[j].acts.drop_last().len() ==> !((#[trigger] ls[j].acts.drop_last()[u]) is Sent),
        !end_told_late(h, ls[j].acts.drop_last(), run[i].hist.len() as int),
        !asked_ever(h, ls[j].acts.drop_last()),
        may_end(h, cfg, ls[j], ls[j].acts.drop_last(), n),
        last_tick(ls[j].acts.drop_last()) matches Some(t0) && !close_fits(h, cfg, ls[j], ls[j].acts.drop_last(), t0 as nat, x),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    reveal(ender_said);
    reveal(crate::gone_lift::lift_from);
    let l = ls[j];
    let (a, at) = (l.acts.drop_last(), l.acts.last()->Gone_at);
    let a0 = led_of(run, units, i).0.ls[j].acts;
    let f = whole_of(run, units, m + 1)[j];
    assert(at == run[i].hist.len() as int);
    assert(strip(a) == strip(a0) && starts(a) && starts(a0));
    crate::gone_lift::lemma_kept_why(h, cfg, run, units, ts, m, i, c, v, a0);
    crate::gone_lift::lemma_why_blind(h, a0, a, at);
    assert(forall|k: quic::payload::PacketKind| #[trigger] count_of(pkts(h, a), k) < spent_count(k)) by {
        reveal(end_told_late);
    }
    if end_of(run, m, c) <= run[i].last_now {
        lemma_halted_lasted(h, cfg, run, units, ts, ls, j, x, i, c, m, v, s, n);
    } else {
        let q = choose|q: int| #[trigger] timed_slot(run, units, q, i, c);
        crate::gone_held::lemma_held_timed(h, cfg, run, units, ts, ls, j, x, i, c, q, s);
    }
}

/// Three PTOs from the first `k` acts, which hold the reason, were over: so were three from the reason, and the close was not said.
#[verifier::spinoff_prover]
proof fn lemma_halted_over(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Addr, s: int, n: int, k: int)
    requires
        one_clock(h),
        crate::gone_idle::clocked(h, l),
        one_address(h, l, x),
        l.acts.len() > 1,
        last_taken(l.acts.drop_last(), s),
        s < n <= k <= l.acts.len() - 1,
        forall|i: int| s < i < l.acts.drop_last().len() ==> !((#[trigger] l.acts.drop_last()[i]) is Sent),
        may_end(h, cfg, l, l.acts.drop_last(), n),
        time_of(h, l.acts.drop_last().take(k)) + kept_for(h, cfg, l, l.acts.drop_last().take(k), false) <= time_of(h, l.acts.drop_last()),
        last_tick(l.acts.drop_last()) matches Some(t0) && !close_fits(h, cfg, l, l.acts.drop_last(), t0 as nat, x),
    ensures
        gone_ok(h, cfg, l, l.acts.drop_last()),
{
    let a = l.acts.drop_last();
    lemma_halted_period(h, cfg, l, x, s, n, k);
    crate::gone_closed::lemma_before(h, l, x);
    assert(current_path(h, cfg, l, a) == x) by {
        crate::home::lemma_home_path(h, cfg, l, a, x);
    }
    crate::late_room::lemma_clocked_ordered(h, l);
    crate::late_room::lemma_room_at_read(h, cfg, l, a, time_of(h, a.take(n)) + kept_for(h, cfg, l, a.take(n), false), x);
    assert(shut_unsaid(h, cfg, l, a, n)) by {
        reveal(may_end);
        reveal(shut_unsaid);
    }
}

/// Nothing after the packet kept the connection longer: the period from the first `n` acts is no longer than from the first `k`.
#[verifier::spinoff_prover]
proof fn lemma_halted_period(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Addr, s: int, n: int, k: int)
    requires
        one_clock(h),
        crate::gone_idle::clocked(h, l),
        one_address(h, l, x),
        l.acts.len() > 1,
        last_taken(l.acts.drop_last(), s),
        s < n <= k <= l.acts.len() - 1,
        forall|i: int| s < i < l.acts.drop_last().len() ==> !((#[trigger] l.acts.drop_last()[i]) is Sent),
        time_of(h, l.acts.drop_last().take(k)) + kept_for(h, cfg, l, l.acts.drop_last().take(k), false) <= time_of(h, l.acts.drop_last()),
    ensures
        time_of(h, l.acts.drop_last().take(n)) + kept_for(h, cfg, l, l.acts.drop_last().take(n), false) <= time_of(h, l.acts.drop_last()),
        forall|i: int| n <= i < l.acts.drop_last().len() ==> !((#[trigger] l.acts.drop_last()[i]) is Opened) && !(l.acts.drop_last()[i] is Sent),
{
    let a = l.acts.drop_last();
    crate::gone_closed::lemma_before(h, l, x);
    assert forall|v: int| s + 1 <= v < a.len() implies !live_act(#[trigger] a[v]) && !(a[v] is Tls) && !(a[v] is Opened) by {
        assert(!heard_act(a[v]));
        if live_act(a[v]) {
            assert(works_on(a, s + 1));
        }
    }
    crate::gone_closed::lemma_same_kept(h, cfg, l, a, s + 1, n, x);
    crate::gone_closed::lemma_same_kept(h, cfg, l, a, s + 1, k, x);
    crate::gone_idle::lemma_time_on(h, l, n, k);
    assert(a.take(n) =~= l.acts.take(n));
    assert(a.take(k) =~= l.acts.take(k));
}

} // verus!
