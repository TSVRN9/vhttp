//! For `gone_early`: a Closed connection may still have its slot at a clock read, but it was not Closed before the period from the last
//! packet it took, one with a reason to close, was over (`lemma_period_over`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind_gone::lemma_blind_closed;
use crate::exact::*;
use crate::gone::*;
use crate::gone_first::{ended_first, first_ended, took_far};
use crate::gone_held::*;
use crate::gone_kept::*;
#[cfg(verus_keep_ghost)]
use crate::gone_lift::lift_from;
use crate::gone_told::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::home::*;
use crate::home_rtt::*;
use crate::home_run::*;
use crate::slept::*;
use crate::lives::*;
use crate::master::handshake::*;
use crate::master::opened::*;
use crate::master::*;
use crate::strip::*;
use crate::theorem::*;
use crate::early_facts::*;
use crate::early_acts::*;
use crate::woven::*;
use crate::wrote::*;
use crate::idled::lemma_idled;
use quic::api_spec::numbered::spent_count;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

/// At view `p` the period from the packet was over, or the acts of that view show why it went before.
pub(crate) open spec fn over_or_why(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, l: Life, p: int, c: ConnId, s: int) -> bool {
    let e = l.acts.drop_last();
    let a = led_of(run, units, p).0.ls[led_of(run, units, p).0.who[c]].acts;
    ||| time_of(h, e.take(s + 1)) + kept_for(h, cfg, l, e.take(s + 1), false) <= run[p].last_now
    ||| exists|k: PacketKind| #[trigger] count_of(pkts(h, a), k) >= spent_count(k)
    ||| asked_ever(h, a)
    ||| exists|k: int| #[trigger] timed_slot(run, units, k, p, c)
}

/// The period from a packet `z` that the ending unit took first, from that unit's time on: `q` the acts before the unit, `f` those after it,
/// `e` all of them, `a0` those before the packet without loss recovery's.
#[verifier::spinoff_prover]
proof fn lemma_over_sum(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, z: Act, f: Seq<Act>, e: Seq<Act>, a0: Seq<Act>, s: int, t: u64, pto: u64, now: u64)
    requires
        q.len() > 0 && time_of(h, q) == t,
        z is Opened,
        after_first(f, q, moved(q, z)),
        f.len() <= e.len(),
        e.take(f.len() as int) == f,
        strip(q) == strip(a0),
        0 <= s < e.len() && e[s] is Opened,
        strip(e.take(s)) == strip(a0),
        pto == u64::MAX || 3 * pto >= ended_for(h, cfg, l, q.push(moved(q, z)), false),
        t + 3 * pto <= now,
        ended_for(h, cfg, l, e.take(s + 1), false) >= kept_for(h, cfg, l, e.take(s + 1), false),
    ensures
        time_of(h, e.take(s + 1)) + kept_for(h, cfg, l, e.take(s + 1), false) <= now,
{
    crate::gone_first::lemma_first_place(q, z, f, e, a0, s);
    let y = moved(q, z);
    assert(e.take(s + 1) =~= q.push(y)) by {
        reveal(after_first);
        assert(e.take(s + 1) =~= e.take(f.len() as int).take(s + 1));
    }
    assert(q.push(y).drop_last() =~= q && q.push(y).last() == y && y is Opened);
    assert(time_of(h, q.push(y)) == t);
}

/// What the unit that took the packet and ended the connection left, and why the state at view `p` was still there.
#[verifier::spinoff_prover]
proof fn lemma_took_state(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int,
    c: ConnId, p: int, m: int, v: int)
    requires
        one_clock(h),
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        ends_unit(run, m, i, c),
        ends_unit(run, m, p, c),
        m < p <= i,
        run[m].slots.contains_key(c),
        run[p].slots.contains_key(c) && run[p].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j,
        took_far(h, ts[j].acts.drop_last(), v),
        led_of(run, units, m).0.ls[j].acts.len() <= v,
    ensures
        ended_first(h, cfg, run, units, ls[j], m, c, j, ts[j].acts.drop_last()[v]),
        led_of(run, units, m).0.ls[j].acts.len() == v,
        ({
            let a = led_of(run, units, p).0.ls[j].acts;
            ||| end_of(run, m, c) <= run[p].last_now
            ||| exists|k: PacketKind| #[trigger] count_of(pkts(h, a), k) >= spent_count(k)
            ||| asked_ever(h, a)
            ||| exists|k: int| #[trigger] timed_slot(run, units, k, p, c)
        }),
{
    lemma_lifted(h, cfg, run, units, ts, ls, j, x, i, c);
    lemma_run_first_at(h, cfg, run, units, ts, ls, j, x, i, c, m, v);
    crate::gone_first::lemma_ended_by(h, cfg, run, units, ls[j], m, c, j, ts[j].acts.drop_last()[v]);
    crate::gone_first::lemma_unstranded(h, cfg, run, units, ts, ls, j, x, i, c, m);
    let a = led_of(run, units, p).0.ls[j].acts;
    if run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Closed && !crate::gone::times_out(run[m], units[m], run[m + 1], c) {
        crate::gone_lift::lemma_dry_why(h, cfg, run, units, ts, m, p, c, a);
    } else {
        lemma_first_kept_at(h, cfg, run, units, ts, m, p, c);
        crate::gone_lift::lemma_why_state(h, cfg, run, units, m, p, c, a);
        crate::gone_lift::lemma_why_told(h, cfg, run, units, ts, m, p, c, a);
    }
}

/// The unit that ended it took the packet.
#[verifier::spinoff_prover]
proof fn lemma_over_took(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int,
    c: ConnId, p: int, m: int, v: int, s: int)
    requires
        one_clock(h),
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        ends_unit(run, m, i, c),
        ends_unit(run, m, p, c),
        m < p <= i,
        run[m].slots.contains_key(c),
        run[p].slots.contains_key(c) && run[p].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j,
        took_far(h, ts[j].acts.drop_last(), v),
        0 <= s < ls[j].acts.drop_last().len() && ls[j].acts.drop_last()[s] is Opened,
        strip(ts[j].acts.drop_last().take(v)) == strip(ls[j].acts.drop_last().take(s)),
        led_of(run, units, m).0.ls[j].acts.len() <= v,
        ended_for(h, cfg, ls[j], ls[j].acts.drop_last().take(s + 1), false) >= kept_for(h, cfg, ls[j], ls[j].acts.drop_last().take(s + 1), false),
    ensures
        over_or_why(h, cfg, run, units, ls[j], p, c, s),
{
    lemma_took_state(h, cfg, run, units, ts, ls, j, x, i, c, p, m, v);
    if end_of(run, m, c) <= run[p].last_now {
        lemma_took_around(h, cfg, run, units, ts, ls, j, x, i, c, m, v);
        let e = ls[j].acts.drop_last();
        let q = whole_of(run, units, m)[j];
        let a0 = led_of(run, units, m).0.ls[j].acts;
        let y0 = ts[j].acts.drop_last()[v];
        let pto = run[m + 1].slots[c].q.h3s.conn.v_pto_spec();
        lemma_ended_parts(h, cfg, run, units, ls[j], m, c, j, y0);
        assert(y0 is Opened);
        assert(pto != u64::MAX);
        lemma_over_sum(h, cfg, ls[j], q, y0, whole_of(run, units, m + 1)[j], e, a0, s, run[m].last_now, pto, run[p].last_now);
    }
}

/// The connection was open still after the unit that took the packet, and a later one ended it.
#[verifier::spinoff_prover]
proof fn lemma_over_kept(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int,
    c: ConnId, p: int, m: int, v: int, s: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        ends_unit(run, m, p, c),
        ends_unit(run, m, i, c),
        m < p <= i,
        stays(run, c, p, i),
        run[m].slots.contains_key(c),
        run[p].slots.contains_key(c) && run[p].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j,
        took_far(h, ts[j].acts.drop_last(), v),
        took_far(h, ls[j].acts.drop_last(), s),
        forall|t: int| s < t < ls[j].acts.drop_last().len() ==> !((#[trigger] ls[j].acts.drop_last()[t]) is Sent),
        v < led_of(run, units, m).0.ls[j].acts.len(),
        one_clock(h),
        one_address(h, ls[j], x),
        crate::gone_idle::clocked(h, ls[j]),
    ensures
        over_or_why(h, cfg, run, units, ls[j], p, c, s),
{
    lemma_kept_state(h, cfg, run, units, ts, ls, j, x, i, c, p, m, v);
    if end_of(run, m, c) <= run[p].last_now {
        lemma_lifted(h, cfg, run, units, ts, ls, j, x, i, c);
        let (e, f) = (ls[j].acts.drop_last(), whole_of(run, units, m + 1)[j]);
        lemma_lasts_at(h, cfg, run, units, ts, ls, m, p, c, v, x, j, f);
        crate::gone_told::lemma_who_back(h, cfg, run, units, m + 1, i, c);
        crate::gone_lift::lemma_drop_side(h, cfg, run, units, ts, m, i, c, j, ts[j].acts, ls[j].acts);
        lemma_over_from(h, cfg, ls[j], s, f.len() as int, x);
    }
}

/// A period from a later act, over by a time, was over from the packet on.
#[verifier::spinoff_prover]
proof fn lemma_over_from(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: int, n: int, x: Addr)
    requires
        one_clock(h),
        crate::gone_idle::clocked(h, l),
        one_address(h, l, x),
        l.acts.len() > 0,
        took_far(h, l.acts.drop_last(), s),
        forall|t: int| s < t < l.acts.drop_last().len() ==> !((#[trigger] l.acts.drop_last()[t]) is Sent),
        0 <= n <= l.acts.drop_last().len(),
        !works_on(l.acts.drop_last(), n),
    ensures
        time_of(h, l.acts.drop_last().take(s + 1)) + kept_for(h, cfg, l, l.acts.drop_last().take(s + 1), false) <= time_of(h,
            l.acts.drop_last().take(n)) + kept_for(h, cfg, l, l.acts.drop_last().take(n), false),
{
    let e = l.acts.drop_last();
    assert(live_act(e[s]));
    assert(s < n) by {
        if n <= s {
            assert(works_on(e, n));
        }
    }
    assert forall|t: int| s + 1 <= t < e.len() implies !live_act(#[trigger] e[t]) && !(e[t] is Tls) by {
        assert(!heard_act(e[t]));
        if live_act(e[t]) {
            assert(works_on(e, s + 1));
        }
    }
    crate::gone_closed::lemma_before(h, l, x);
    crate::gone_closed::lemma_same_kept(h, cfg, l, e, s + 1, n, x);
    crate::gone_idle::lemma_time_on(h, l, s + 1, n);
    assert(e.take(s + 1) =~= l.acts.take(s + 1));
    assert(e.take(n) =~= l.acts.take(n));
}

/// The period from the packet, of the life whose state went at view `i`, was over at each view `p` that had its connection Closed.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_period_over(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int,
    c: ConnId, p: int, s: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        0 <= p <= i,
        stays(run, c, p, i),
        run[p].slots.contains_key(c) && run[p].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j,
        took_far(h, ls[j].acts.drop_last(), s),
        forall|t: int| s < t < ls[j].acts.drop_last().len() ==> !((#[trigger] ls[j].acts.drop_last()[t]) is Sent),
        ended_for(h, cfg, ls[j], ls[j].acts.drop_last().take(s + 1), false) >= kept_for(h, cfg, ls[j], ls[j].acts.drop_last().take(s + 1), false),
        one_clock(h),
        one_address(h, ls[j], x),
        crate::gone_idle::clocked(h, ls[j]),
    ensures
        over_or_why(h, cfg, run, units, ls[j], p, c, s),
{
    let (a, g) = (ts[j].acts.drop_last(), ls[j].acts.drop_last());
    lemma_lifted(h, cfg, run, units, ts, ls, j, x, i, c);
    let v = crate::gone_first::lemma_took_blind(h, a, g, s);
    let m = lemma_ends_unit(h, cfg, run, units, p, c);
    assert(ends_unit(run, m, i, c)) by {
        assert forall|t: int| m + 1 <= t <= i implies (#[trigger] run[t]).slots.contains_key(c) by {
            if t <= p {
                assert(stays(run, c, m + 1, p));
            } else {
                assert(stays(run, c, p, i));
            }
        }
    }
    assert(a[0] is Opened || a[0] is Refused) by {
        lemma_in_world(h, cfg, run, units, i, c);
        lemma_first_act(h, cfg, run, units, i, j);
    }
    crate::gone_first::lemma_not_born(h, cfg, run, units, m, i, c, v);
    if v < led_of(run, units, m).0.ls[j].acts.len() {
        lemma_over_kept(h, cfg, run, units, ts, ls, j, x, i, c, p, m, v, s);
    } else {
        lemma_over_took(h, cfg, run, units, ts, ls, j, x, i, c, p, m, v, s);
    }
}

} // verus!
