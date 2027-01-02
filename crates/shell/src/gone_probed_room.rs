//! For `gone_probed`: no room for the close at the first clock read at or past the end of the period, whatever the client sent after the
//! last packet and whether or not the server waited. At the view of that read the connection was not Closed, the period not being over, so
//! it was held back there, or at an earlier view and still (`gone_past` has the same of a close with no datagram of ours after the packet).
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::early_facts::*;
use crate::exact::*;
use crate::gone::*;
#[cfg(verus_keep_ghost)]
use crate::gone_halt::{ender_said, may_end};
#[cfg(verus_keep_ghost)]
use crate::gone_kept::{end_of, ends_unit};
#[cfg(verus_keep_ghost)]
use crate::gone_lift::lift_from;
use crate::gone_past::read_of;
#[cfg(verus_keep_ghost)]
use crate::gone_probed::{counted_from, lemma_sent_word, lemma_unsaid_last, probed_at, room_why, unsaid_room};
use crate::gone_told::*;
use crate::home_rtt::{stayed, tps_as};
use crate::late_room::*;
use crate::lives::*;
use crate::master::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
use quic::api_spec::numbered::spent_count;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

/// The period from the first `n` acts, which hold our datagram of act `u`, is no longer over than that from the first `k`.
#[verifier::spinoff_prover]
proof fn lemma_period_le(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Addr, u: int, n: int, k: int)
    requires
        one_clock(h),
        crate::gone_idle::clocked(h, l),
        one_address(h, l, x),
        l.acts.len() > 1,
        0 < u < n <= k <= l.acts.len() - 1,
        forall|i: int| u < i < l.acts.drop_last().len() ==> !((#[trigger] l.acts.drop_last()[i]) is Sent) && !heard_act(l.acts.drop_last()[i]),
    ensures
        time_of(h, l.acts.drop_last().take(n)) + kept_for(h, cfg, l, l.acts.drop_last().take(n), false) <= time_of(h,
            l.acts.drop_last().take(k)) + kept_for(h, cfg, l, l.acts.drop_last().take(k), false),
{
    let a = l.acts.drop_last();
    crate::gone_closed::lemma_before(h, l, x);
    assert forall|v: int| u + 1 <= v < a.len() implies !live_act(#[trigger] a[v]) && !(a[v] is Tls) by {
        assert(!(a[v] is Sent) && !heard_act(a[v]));
    }
    crate::gone_closed::lemma_same_kept(h, cfg, l, a, u + 1, n, x);
    crate::gone_closed::lemma_same_kept(h, cfg, l, a, u + 1, k, x);
    crate::gone_idle::lemma_time_on(h, l, n, k);
    assert(a.take(n) =~= l.acts.take(n));
    assert(a.take(k) =~= l.acts.take(k));
}

/// The first clock read at or past the end of the period from the first `n` acts, which was over when the state went.
#[verifier::spinoff_prover]
proof fn lemma_the_read(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Addr, n: int) -> (r: (int, int))
    requires
        one_clock(h),
        crate::gone_idle::clocked(h, l),
        one_address(h, l, x),
        l.acts.len() > 1,
        0 < n <= l.acts.drop_last().len(),
        time_of(h, l.acts.drop_last().take(n)) + kept_for(h, cfg, l, l.acts.drop_last().take(n), false) <= time_of(h, l.acts.drop_last()),
        counted_from(h, cfg, l, l.acts.drop_last(), x),
    ensures
        read_of(h, cfg, l, n - 1, x, r.0, r.1),
{
    hide(kept_for);
    let e = l.acts.drop_last();
    let d = time_of(h, e.take(n)) + kept_for(h, cfg, l, e.take(n), false);
    let t = last_tick(e)->0;
    lemma_clocked_ordered(h, l);
    lemma_last_read(h, e, t);
    lemma_read_found(h, e, d, t);
    let k = first_read_past(h, e, d)->0;
    let v = lemma_read_first(h, e, d, k);
    lemma_period_some(h, cfg, l, e.take(n));
    assert(e.take(1) =~= l.acts.take(1) && e.take(n) =~= l.acts.take(n));
    crate::gone_idle::lemma_time_on(h, l, 1, n);
    assert(0 < v) by {
        assert(e[0] == l.acts[0]);
    }
    assert(e.take(v).take(1) =~= e.take(1));
    lemma_before_read(h, e.take(v), d);
    let w = choose|w: int| 0 <= w < e.len() && #[trigger] e[w] == (Act::Tick { at: t }) && forall|j: int| w < j < e.len() ==> !((#[trigger] e[j]) is Tick);
    assert(v <= w);
    assert(0 <= k <= t < h.len()) by {
        assert(e[v] is Tick && e[w] is Tick);
    }
    lemma_from_mono(h, cfg, l, k as nat, t as nat, x);
    (v, k)
}

/// A closing period is not nothing.
proof fn lemma_period_some(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    ensures
        kept_for(h, cfg, l, a, false) > 0,
{
}

/// View `p`, after the view `p0` that found the close held back and after the unit `m` that ended the connection, had not Closed it: the period
/// from that unit was not over by then. So it found the close held back too, or the acts would show one that went.
#[verifier::spinoff_prover]
proof fn lemma_still_held(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr,
    i: int, c: ConnId, m: int, p0: int, p: int, v: int, u: int)
    requires
        one_clock(h),
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        m < p0 < p < i,
        stays(run, c, p0, i),
        holds_back(run[p0], units[p0], c),
        units[p] matches Unit::Observe { e } && e is Clock,
        led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j,
        0 <= j < led_of(run, units, p).0.ls.len(),
        0 <= v < ls[j].acts.drop_last().len(),
        whole_of(run, units, p)[j] == ls[j].acts.drop_last().take(v),
        0 < u < whole_of(run, units, m + 1)[j].len() <= ls[j].acts.drop_last().len(),
        ls[j].acts.drop_last()[u] is Sent && live_act(ls[j].acts.drop_last()[u]),
        forall|k: int| u < k < ls[j].acts.drop_last().len() ==> !((#[trigger] ls[j].acts.drop_last()[k]) is Sent) && !heard_act(ls[j].acts.drop_last()[k]),
        time_of(h, ls[j].acts.drop_last().take(v)) < time_of(h, whole_of(run, units, m + 1)[j]) + kept_for(h, cfg, ls[j],
            whole_of(run, units, m + 1)[j], false),
        !end_told(h, ls[j].acts.drop_last(), run[i].hist.len() as int),
        !asked_ever(h, ls[j].acts.drop_last()),
        !exists|q: int| #[trigger] timed_slot(run, units, q, i, c),
    ensures
        run[p].slots.contains_key(c),
        holds_back(run[p], units[p], c),
{
    hide(server_ok_run);
    let e = ls[j].acts.drop_last();
    lemma_lifted(h, cfg, run, units, ts, ls, j, x, i, c);
    assert(run[p].slots.contains_key(c)) by {
        assert(stays(run, c, p0, i));
    }
    assert(stays(run, c, p0, p)) by {
        assert forall|q: int| p0 <= q <= p implies (#[trigger] run[q]).slots.contains_key(c) by {
            assert(stays(run, c, p0, i));
        }
    }
    assert(!(run[p0].slots[c].q.h3s.conn.v_phase_spec() is Open));
    crate::gone_tls::lemma_shut_log(h, cfg, run, units, p0, p, c);
    crate::early_view::lemma_view_time(h, cfg, run, units, p, c, j, e, v);
    let a = led_of(run, units, p).0.ls[j].acts;
    if run[p].slots[c].q.h3s.conn.v_phase_spec() is Closed {
        lemma_closed_over(h, cfg, run, units, ts, ls, j, x, i, c, m, p, v, u);
        crate::early_view::lemma_why_not(h, run, units, a, e, i, c, p, run[i].hist.len() as int);
        assert(false);
    } else if !holds_back(run[p], units[p], c) {
        crate::gone_woken::lemma_shut_at(h, cfg, run, units, ts, p, c, j);
        lemma_hist_on(h, cfg, run, units, p, i);
        crate::gone_woken::lemma_view_on(h, cfg, run, units, p, j, ls[j].acts, run[i].hist.len() as int);
        assert(false);
    }
}

/// A view after the unit `m` that ended the connection which had it Closed: the period from that unit was over, or its acts show why not.
#[verifier::spinoff_prover]
proof fn lemma_closed_over(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr,
    i: int, c: ConnId, m: int, p: int, v: int, u: int)
    requires
        one_clock(h),
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        m < p < i,
        stays(run, c, p, i),
        run[p].slots.contains_key(c) && run[p].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j,
        0 <= j < led_of(run, units, p).0.ls.len(),
        0 <= v < ls[j].acts.drop_last().len(),
        whole_of(run, units, p)[j] == ls[j].acts.drop_last().take(v),
        0 < u < whole_of(run, units, m + 1)[j].len() <= ls[j].acts.drop_last().len(),
        ls[j].acts.drop_last()[u] is Sent && live_act(ls[j].acts.drop_last()[u]),
        forall|k: int| u < k < ls[j].acts.drop_last().len() ==> !((#[trigger] ls[j].acts.drop_last()[k]) is Sent) && !heard_act(ls[j].acts.drop_last()[k]),
        time_of(h, ls[j].acts.drop_last().take(v)) == run[p].last_now,
    ensures
        ({
            let a = led_of(run, units, p).0.ls[j].acts;
            ||| time_of(h, whole_of(run, units, m + 1)[j]) + kept_for(h, cfg, ls[j], whole_of(run, units, m + 1)[j], false) <= run[p].last_now
            ||| exists|k: PacketKind| #[trigger] count_of(pkts(h, a), k) >= spent_count(k)
            ||| asked_ever(h, a)
            ||| exists|k: int| #[trigger] timed_slot(run, units, k, p, c)
        }),
{
    hide(server_ok_run);
    let e = ls[j].acts.drop_last();
    lemma_lifted(h, cfg, run, units, ts, ls, j, x, i, c);
    assert(ends_unit(run, m, p, c)) by {
        assert forall|q: int| m + 1 <= q <= p implies (#[trigger] run[q]).slots.contains_key(c) by {
            assert(stays(run, c, m + 1, i));
        }
    }
    let f = whole_of(run, units, m + 1)[j];
    assert(f.len() <= v) by {
        lemma_wholes_upto(h, cfg, run, units, m + 1, p);
        lemma_wholes_upto(h, cfg, run, units, m + 1, m + 1);
        assert(0 <= j < whole_of(run, units, m + 1).len()) by {
            crate::gone_told::lemma_who_back(h, cfg, run, units, m + 1, i, c);
            crate::wrote::lemma_led_heard(h, cfg, run, units, m + 1);
            reveal(world_ok);
            reveal(wholes);
        }
        assert(f.is_prefix_of(whole_of(run, units, p)[j]));
    }
    let a = led_of(run, units, p).0.ls[j].acts;
    crate::early_facts::lemma_view_acts(h, cfg, run, units, p, j);
    let t = e.take(v);
    assert forall|k: int| u < k < t.len() implies !((#[trigger] t[k]) is Sent) && !heard_act(t[k]) by {
        assert(t[k] == e[k]);
    }
    assert(t[u] == e[u]);
    let w = lemma_sent_word(t, a, u, led_of(run, units, m).0.ls[j].acts.len());
    crate::gone_lift::lemma_kept_why(h, cfg, run, units, ts, m, p, c, w, a);
    if end_of(run, m, c) <= run[p].last_now {
        lemma_lasts_at(h, cfg, run, units, ts, ls, m, p, c, w, x, j, f);
    }
}

/// No room at that read.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_probed_room(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int,
    x: Addr, i: int, c: ConnId, m: int, p0: int, u: int, n: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        one_address(h, ls[j], x),
        one_clock(h),
        crate::gone_idle::clocked(h, ls[j]),
        ender_said(h, cfg, run, units, ls[j], m, i, c, j),
        run[m].slots.contains_key(c),
        probed_at(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at, u, n),
        n <= whole_of(run, units, m + 1)[j].len(),
        ls[j].acts.last()->Gone_at == run[i].hist.len() as int,
        room_why(h, cfg, ls[j], x),
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        ticks_ok(h, ts[j]),
        0 <= p0 < i && stays(run, c, p0, i) && holds_back(run[p0], units[p0], c),
        time_of(h, ls[j].acts.drop_last().take(whole_of(run, units, m + 1)[j].len() as int)) + kept_for(h, cfg, ls[j],
            ls[j].acts.drop_last().take(whole_of(run, units, m + 1)[j].len() as int), false) <= time_of(h, ls[j].acts.drop_last()),
        !exists|q: int| #[trigger] timed_slot(run, units, q, i, c),
    ensures
        unsaid_room(h, cfg, ls[j], x, n),
{
    if (last_tick(ls[j].acts.drop_last()) matches Some(t0) && !close_fits(h, cfg, ls[j], ls[j].acts.drop_last(), t0 as nat, x)) {
        lemma_probed_last(h, cfg, run, units, ts, ls, j, x, i, c, m, p0, u, n);
    } else {
        lemma_probed_earlier(h, cfg, run, units, ts, ls, j, x, i, c, m, p0, u, n);
    }
}

/// `lemma_probed_room` where the last read had no room.
#[verifier::spinoff_prover]
proof fn lemma_probed_last(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int,
    x: Addr, i: int, c: ConnId, m: int, p0: int, u: int, n: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        one_address(h, ls[j], x),
        one_clock(h),
        crate::gone_idle::clocked(h, ls[j]),
        ender_said(h, cfg, run, units, ls[j], m, i, c, j),
        run[m].slots.contains_key(c),
        probed_at(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at, u, n),
        n <= whole_of(run, units, m + 1)[j].len(),
        ls[j].acts.last()->Gone_at == run[i].hist.len() as int,
        room_why(h, cfg, ls[j], x),
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        ticks_ok(h, ts[j]),
        0 <= p0 < i && stays(run, c, p0, i) && holds_back(run[p0], units[p0], c),
        time_of(h, ls[j].acts.drop_last().take(whole_of(run, units, m + 1)[j].len() as int)) + kept_for(h, cfg, ls[j],
            ls[j].acts.drop_last().take(whole_of(run, units, m + 1)[j].len() as int), false) <= time_of(h, ls[j].acts.drop_last()),
        !exists|q: int| #[trigger] timed_slot(run, units, q, i, c),
        (last_tick(ls[j].acts.drop_last()) matches Some(t0) && !close_fits(h, cfg, ls[j], ls[j].acts.drop_last(), t0 as nat, x)),
    ensures
        unsaid_room(h, cfg, ls[j], x, n),
{
    let l = ls[j];
    let a = l.acts.drop_last();
    let f = whole_of(run, units, m + 1)[j];
    reveal(probed_at);
    assert(a.take(f.len() as int) == f && 0 < u < f.len() <= a.len() && l.acts.len() > 1) by {
        lemma_within(h, cfg, run, units, l, m, i, c, j, l.acts.last()->Gone_at, u, n);
    }
    lemma_period_le(h, cfg, l, x, u, n, f.len() as int);
    let d = time_of(h, a.take(n)) + kept_for(h, cfg, l, a.take(n), false);
    assert(d <= time_of(h, a));
    reveal(room_why);
    lemma_unsaid_last(h, cfg, l, x, n);
}

/// `lemma_probed_room` where an earlier read had none.
#[verifier::spinoff_prover]
proof fn lemma_probed_earlier(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int,
    x: Addr, i: int, c: ConnId, m: int, p0: int, u: int, n: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        one_address(h, ls[j], x),
        one_clock(h),
        crate::gone_idle::clocked(h, ls[j]),
        ender_said(h, cfg, run, units, ls[j], m, i, c, j),
        run[m].slots.contains_key(c),
        probed_at(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at, u, n),
        n <= whole_of(run, units, m + 1)[j].len(),
        ls[j].acts.last()->Gone_at == run[i].hist.len() as int,
        room_why(h, cfg, ls[j], x),
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        ticks_ok(h, ts[j]),
        0 <= p0 < i && stays(run, c, p0, i) && holds_back(run[p0], units[p0], c),
        time_of(h, ls[j].acts.drop_last().take(whole_of(run, units, m + 1)[j].len() as int)) + kept_for(h, cfg, ls[j],
            ls[j].acts.drop_last().take(whole_of(run, units, m + 1)[j].len() as int), false) <= time_of(h, ls[j].acts.drop_last()),
        !exists|q: int| #[trigger] timed_slot(run, units, q, i, c),
        !(last_tick(ls[j].acts.drop_last()) matches Some(t0) && !close_fits(h, cfg, ls[j], ls[j].acts.drop_last(), t0 as nat, x)),
    ensures
        unsaid_room(h, cfg, ls[j], x, n),
{
    let l = ls[j];
    lemma_probed_counted(h, cfg, run, units, ts, ls, j, x, i, c, m, p0, u, n);
    let (v, k) = lemma_the_read(h, cfg, l, x, n);
    lemma_read_unfit(h, cfg, run, units, ts, ls, j, x, i, c, m, p0, u, n, v, k);
    reveal(unsaid_room);
}

/// What the read is found by.
#[verifier::spinoff_prover]
proof fn lemma_probed_counted(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int,
    x: Addr, i: int, c: ConnId, m: int, p0: int, u: int, n: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        one_address(h, ls[j], x),
        one_clock(h),
        crate::gone_idle::clocked(h, ls[j]),
        ender_said(h, cfg, run, units, ls[j], m, i, c, j),
        run[m].slots.contains_key(c),
        probed_at(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at, u, n),
        n <= whole_of(run, units, m + 1)[j].len(),
        ls[j].acts.last()->Gone_at == run[i].hist.len() as int,
        room_why(h, cfg, ls[j], x),
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        ticks_ok(h, ts[j]),
        0 <= p0 < i && stays(run, c, p0, i) && holds_back(run[p0], units[p0], c),
        time_of(h, ls[j].acts.drop_last().take(whole_of(run, units, m + 1)[j].len() as int)) + kept_for(h, cfg, ls[j],
            ls[j].acts.drop_last().take(whole_of(run, units, m + 1)[j].len() as int), false) <= time_of(h, ls[j].acts.drop_last()),
        !exists|q: int| #[trigger] timed_slot(run, units, q, i, c),
        !(last_tick(ls[j].acts.drop_last()) matches Some(t0) && !close_fits(h, cfg, ls[j], ls[j].acts.drop_last(), t0 as nat, x)),
    ensures
        ls[j].acts.len() > 1,
        0 < n <= ls[j].acts.drop_last().len(),
        time_of(h, ls[j].acts.drop_last().take(n)) + kept_for(h, cfg, ls[j], ls[j].acts.drop_last().take(n), false) <= time_of(h, ls[j].acts.drop_last()),
        counted_from(h, cfg, ls[j], ls[j].acts.drop_last(), x),
        !validated(h, ls[j].acts.drop_last(), x),
        ends_unit(run, m, i, c),
        0 < u < whole_of(run, units, m + 1)[j].len() <= ls[j].acts.drop_last().len(),
        ls[j].acts.drop_last().take(whole_of(run, units, m + 1)[j].len() as int) == whole_of(run, units, m + 1)[j],
        time_of(h, ls[j].acts.drop_last().take(n)) + kept_for(h, cfg, ls[j], ls[j].acts.drop_last().take(n), false) <= time_of(h,
            whole_of(run, units, m + 1)[j]) + kept_for(h, cfg, ls[j], whole_of(run, units, m + 1)[j], false),
{
    let l = ls[j];
    let a = l.acts.drop_last();
    let f = whole_of(run, units, m + 1)[j];
    reveal(probed_at);
    assert(a.take(f.len() as int) == f && 0 < u < f.len() <= a.len() && l.acts.len() > 1) by {
        lemma_within(h, cfg, run, units, l, m, i, c, j, l.acts.last()->Gone_at, u, n);
    }
    lemma_period_le(h, cfg, l, x, u, n, f.len() as int);
    let d = time_of(h, a.take(n)) + kept_for(h, cfg, l, a.take(n), false);
    assert(d <= time_of(h, a));
    reveal(room_why);
    reveal(ender_said);
}

/// What `probed_at` and `ender_said` say of the places.
#[verifier::spinoff_prover]
proof fn lemma_within(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, l: Life, m: int, i: int, c: ConnId, j: int, at: int, u: int,
    n: int)
    requires
        ender_said(h, cfg, run, units, l, m, i, c, j),
        probed_at(h, cfg, l, l.acts.drop_last(), at, u, n),
        n <= whole_of(run, units, m + 1)[j].len(),
        l.acts.len() > 0,
    ensures
        0 < u < whole_of(run, units, m + 1)[j].len() <= l.acts.drop_last().len(),
        l.acts.drop_last().take(whole_of(run, units, m + 1)[j].len() as int) == whole_of(run, units, m + 1)[j],
        l.acts.len() > 1,
{
    reveal(probed_at);
    reveal(ender_said);
}

/// ... of the read `a[v]`, seen at a view.
#[verifier::spinoff_prover]
proof fn lemma_read_unfit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr,
    i: int, c: ConnId, m: int, p0: int, u: int, n: int, v: int, k: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        one_clock(h),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        probed_at(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at, u, n),
        n <= whole_of(run, units, m + 1)[j].len(),
        0 < u < whole_of(run, units, m + 1)[j].len() <= ls[j].acts.drop_last().len(),
        ls[j].acts.drop_last().take(whole_of(run, units, m + 1)[j].len() as int) == whole_of(run, units, m + 1)[j],
        ls[j].acts.last()->Gone_at == run[i].hist.len() as int,
        !validated(h, ls[j].acts.drop_last(), x),
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        ticks_ok(h, ts[j]),
        0 <= p0 < i && stays(run, c, p0, i) && holds_back(run[p0], units[p0], c),
        read_of(h, cfg, ls[j], n - 1, x, v, k),
        time_of(h, ls[j].acts.drop_last().take(n)) + kept_for(h, cfg, ls[j], ls[j].acts.drop_last().take(n), false) <= time_of(h,
            whole_of(run, units, m + 1)[j]) + kept_for(h, cfg, ls[j], whole_of(run, units, m + 1)[j], false),
        !exists|q: int| #[trigger] timed_slot(run, units, q, i, c),
    ensures
        !close_fits(h, cfg, ls[j], ls[j].acts.drop_last(), k as nat, x),
{
    hide(server_ok_run);
    lemma_lifted(h, cfg, run, units, ts, ls, j, x, i, c);
    let p = crate::gone_past::lemma_past_view(h, cfg, run, units, ts, ls, j, x, i, c, v, k);
    assert(m < p0) by {
        lemma_held_after(h, cfg, run, units, m, i, c, p0);
    }
    assert(!end_told(h, ls[j].acts.drop_last(), run[i].hist.len() as int) && !asked_ever(h, ls[j].acts.drop_last())) by {
        reveal(probed_at);
    }
    let q = if p <= p0 {
        lemma_hist_on(h, cfg, run, units, p, p0);
        crate::gone_told::lemma_who_back(h, cfg, run, units, p0, i, c);
        assert(run[p0].slots.contains_key(c)) by {
            assert(stays(run, c, p0, i));
        }
        p0
    } else {
        assert(p < i) by {
            if p >= i {
                lemma_hist_on(h, cfg, run, units, i, p);
            }
        }
        crate::gone_woken::lemma_slot_before(h, cfg, run, units, p, i, c, j);
        assert(units[p] matches Unit::Observe { e } && e is Clock);
        reveal(probed_at);
        lemma_still_held(h, cfg, run, units, ts, ls, j, x, i, c, m, p0, p, v, u);
        p
    };
    crate::gone_past::lemma_past_told(h, cfg, run, units, ts, ls, q, i, c, j, x, k);
}

/// A view that found the close held back was after the unit that ended the connection.
#[verifier::spinoff_prover]
proof fn lemma_held_after(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, p0: int)
    requires
        server_ok_run(h, cfg, run, units),
        i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        0 <= p0 < i,
        stays(run, c, p0, i),
        holds_back(run[p0], units[p0], c),
    ensures
        m < p0,
{
    if p0 <= m {
        assert(stays(run, c, p0, m)) by {
            assert forall|q: int| p0 <= q <= m implies (#[trigger] run[q]).slots.contains_key(c) by {
                assert(stays(run, c, p0, i));
            }
        }
        crate::gone_tls::lemma_shut_log(h, cfg, run, units, p0, m, c);
    }
}

} // verus!
