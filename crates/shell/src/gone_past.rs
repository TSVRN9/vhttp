//! `master::gone_ok` of a connection whose close was held back (`gone_held`), whatever the client sent after the packet and whether or not the
//! server waited: `shut_unsaid` reads the room at the first clock read at or past the end of the period. At the view of that read the server had
//! not yet closed the connection for good (`early_view`: it was not Closed before the period from the packet was over), so it found the close held
//! back there, or earlier and still.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::early_facts::*;
use crate::early_view::lemma_early_view;
use crate::exact::*;
use crate::gone_closed::{lemma_before, lemma_home_stays};
use crate::gone::*;
use crate::gone_first::took_far;
use crate::gone_held::*;
#[cfg(verus_keep_ghost)]
use crate::gone_lift::lift_from;
use crate::gone_told::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::home_rtt::*;
use crate::late_room::*;
use crate::lives::*;
use crate::master::handshake::*;
use crate::master::opened::*;
use crate::master::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

// =====================================================================================================================
// The statement
// =====================================================================================================================

/// A close of ours that the limit of §8.1 held back from a client that never proved its address. Nothing of what the client did after the packet
/// is asked, but that the bytes from it are not more than a counter holds.
pub open spec fn past_close_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, s: int) -> bool {
    &&& unsent_at(h, cfg, l, a, at, s)
    &&& forall|x: Addr| #[trigger] one_address(h, l, x) ==> !validated(h, a, x) && (last_tick(a) matches Some(t) && bytes_from(h, cfg, l, t as nat,
        x) <= u64::MAX / 4)
}

pub open spec fn closed_past(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int) -> bool {
    exists|s: int| #[trigger] past_close_at(h, cfg, l, a, at, s)
}

// =====================================================================================================================
// The read
// =====================================================================================================================

/// The clock read `a[v]`, of `h[..k]`, is the first at or past the end of the period from the packet of act `s`.
pub open spec fn read_of(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: int, x: Addr, v: int, k: int) -> bool {
    let e = l.acts.drop_last();
    let d = time_of(h, e.take(s + 1)) + kept_for(h, cfg, l, e.take(s + 1), false);
    &&& 0 <= v < e.len() && e[v] == (Act::Tick { at: k })
    &&& time_of(h, e.take(v)) < d <= time_of(h, e)
    &&& first_read_past(h, e, d) == Some(k)
    &&& bytes_from(h, cfg, l, k as nat, x) <= u64::MAX / 4
}

/// The first read at or past the end of the period came after the datagram that brought the packet, and the read before it was not past it.
#[verifier::spinoff_prover]
proof fn lemma_past_read(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: int, x: Addr) -> (r: (int, int))
    requires
        one_clock(h),
        crate::gone_idle::clocked(h, l),
        one_address(h, l, x),
        l.acts.len() > 0 && l.acts.last() is Gone,
        crate::gone_first::took_whole(h, cfg, l),
        unsent_at(h, cfg, l, l.acts.drop_last(), l.acts.last()->Gone_at, s),
        !exists|n: int| #[trigger] waited_at(h, cfg, l, l.acts.drop_last(), n),
        last_tick(l.acts.drop_last()) matches Some(t) && bytes_from(h, cfg, l, t as nat, x) <= u64::MAX / 4,
    ensures
        read_of(h, cfg, l, s, x, r.0, r.1),
{
    hide(kept_for);
    let e = l.acts.drop_last();
    lemma_past_stays(h, cfg, l, l.acts.last()->Gone_at, s, x);
    lemma_held_over(h, cfg, l, s);
    let d = time_of(h, e.take(s + 1)) + kept_for(h, cfg, l, e.take(s + 1), false);
    let t = last_tick(e)->0;
    lemma_clocked_ordered(h, l);
    lemma_last_read(h, e, t);
    lemma_read_found(h, e, d, t);
    let k = first_read_past(h, e, d)->0;
    let v = lemma_read_first(h, e, d, k);
    lemma_period_some(h, cfg, l, e.take(s + 1));
    assert(e.take(1) =~= l.acts.take(1) && e.take(s + 1) =~= l.acts.take(s + 1));
    crate::gone_idle::lemma_time_on(h, l, 1, s + 1);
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

// =====================================================================================================================
// The clause
// =====================================================================================================================

/// Of the whole life of a connection to `x` whose close was held back: `ts` are the lives, `ls` the same whole.
#[verifier::spinoff_prover]
pub proof fn lemma_gone_past(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr)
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
        crate::gone_first::took_whole(h, cfg, ls[j]),
        closed_past(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    let l = ls[j];
    let (a, at) = (l.acts.drop_last(), l.acts.last()->Gone_at);
    let s = choose|s: int| #[trigger] past_close_at(h, cfg, l, a, at, s);
    lemma_past_said(h, cfg, l, a, at, s, x);
    if exists|n: int| #[trigger] waited_at(h, cfg, l, a, n) {
        let n = choose|n: int| #[trigger] waited_at(h, cfg, l, a, n);
        lemma_past_waited(h, cfg, l, s, n, x);
    } else {
        let (v, k) = lemma_past_read(h, cfg, l, s, x);
        lemma_past_shut(h, cfg, run, units, ts, ls, j, x, s, v, k);
    }
}

proof fn lemma_past_said(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, s: int, x: Addr)
    requires
        past_close_at(h, cfg, l, a, at, s),
        one_address(h, l, x),
    ensures
        unsent_at(h, cfg, l, a, at, s),
        !validated(h, a, x),
        last_tick(a) matches Some(t) && bytes_from(h, cfg, l, t as nat, x) <= u64::MAX / 4,
{
}

#[verifier::spinoff_prover]
proof fn lemma_past_waited(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: int, n: int, x: Addr)
    requires
        one_clock(h),
        crate::gone_idle::clocked(h, l),
        one_address(h, l, x),
        l.acts.len() > 0 && l.acts.last() is Gone,
        unsent_at(h, cfg, l, l.acts.drop_last(), l.acts.last()->Gone_at, s),
        waited_at(h, cfg, l, l.acts.drop_last(), n),
    ensures
        gone_ok(h, cfg, l, l.acts.drop_last()),
{
    lemma_unsent_parts(h, cfg, l, l.acts.drop_last(), l.acts.last()->Gone_at, s);
    lemma_past_stays(h, cfg, l, l.acts.last()->Gone_at, s, x);
    lemma_held_waited(h, cfg, l, s, n);
}

/// At one address, the connection stayed where it was from the packet on.
proof fn lemma_past_stays(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, s: int, x: Addr)
    requires
        crate::gone_idle::clocked(h, l),
        one_address(h, l, x),
        unsent_at(h, cfg, l, l.acts.drop_last(), at, s),
    ensures
        l.acts.len() > 1,
        crate::gone_closed::stays(h, cfg, l, l.acts.drop_last(), s + 1),
{
    let a = l.acts.drop_last();
    assert(took_far(h, a, s));
    lemma_before(h, l, x);
    lemma_home_stays(h, cfg, l, a, s + 1, x);
}

proof fn lemma_unsent_parts(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, s: int)
    requires
        unsent_at(h, cfg, l, a, at, s),
    ensures
        took_far(h, a, s),
        0 <= s < a.len() && a[s] is Opened,
        forall|i: int| s < i < a.len() ==> !((#[trigger] a[i]) is Sent),
{
}

/// ... where the client was not waited out.
#[verifier::spinoff_prover]
proof fn lemma_past_shut(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, s: int,
    v: int, k: int)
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
        crate::gone_first::took_whole(h, cfg, ls[j]),
        unsent_at(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at, s),
        !validated(h, ls[j].acts.drop_last(), x),
        !exists|n: int| #[trigger] waited_at(h, cfg, ls[j], ls[j].acts.drop_last(), n),
        read_of(h, cfg, ls[j], s, x, v, k),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    lemma_served(h, cfg, run, units, ts);
    lemma_run_len(h, cfg, run, units);
    let l = ls[j];
    let (a, at) = (l.acts.drop_last(), l.acts.last()->Gone_at);
    let (i, c) = crate::gone_lift::lemma_lift_from(h, cfg, run, units, ts, ls, j, x);
    lemma_past_end(h, cfg, run, units, ts, ls, j, x, i, c, s, v, k);
}

/// ... of the unit `i` that dropped the state.
#[verifier::spinoff_prover]
proof fn lemma_past_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int,
    c: ConnId, s: int, v: int, k: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        same_life(ts[j], ls[j]),
        ticks_ok(h, ts[j]),
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        one_address(h, ls[j], x),
        one_clock(h),
        crate::gone_idle::clocked(h, ls[j]),
        crate::gone_first::took_whole(h, cfg, ls[j]),
        unsent_at(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at, s),
        !validated(h, ls[j].acts.drop_last(), x),
        !exists|n: int| #[trigger] waited_at(h, cfg, ls[j], ls[j].acts.drop_last(), n),
        read_of(h, cfg, ls[j], s, x, v, k),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    let l = ls[j];
    let (a, at) = (l.acts.drop_last(), l.acts.last()->Gone_at);
    lemma_lifted(h, cfg, run, units, ts, ls, j, x, i, c);
    lemma_in_world(h, cfg, run, units, i, c);
    lemma_unsent_parts(h, cfg, l, a, at, s);
    lemma_why_closed(h, cfg, run, units, ts, i, c, j, a);
    if exists|m: int| #[trigger] timed_slot(run, units, m, i, c) {
        let m = choose|m: int| #[trigger] timed_slot(run, units, m, i, c);
        lemma_past_timed(h, cfg, run, units, ts, ls, j, x, i, c, m, s);
    } else {
        let p0 = choose|p: int| 0 <= p < i && stays(run, c, p, i) && #[trigger] holds_back(run[p], units[p], c);
        lemma_past_unfit(h, cfg, run, units, ts, ls, p0, i, c, j, x, s, v, k);
        lemma_past_unsaid(h, cfg, l, s, k, x);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_past_timed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int,
    c: ConnId, m: int, s: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        timed_slot(run, units, m, i, c),
        one_address(h, ls[j], x),
        one_clock(h),
        crate::gone_idle::clocked(h, ls[j]),
        took_far(h, ls[j].acts.drop_last(), s),
        forall|v: int| s < v < ls[j].acts.drop_last().len() ==> !((#[trigger] ls[j].acts.drop_last()[v]) is Sent),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    lemma_held_timed(h, cfg, run, units, ts, ls, j, x, i, c, m, s);
}

/// The view that saw the clock read: its unit, and the whole acts before it.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_past_view(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int,
    c: ConnId, v: int, k: int) -> (p: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        0 <= v < ls[j].acts.drop_last().len(),
        ls[j].acts.drop_last()[v] == (Act::Tick { at: k }),
    ensures
        0 <= j < ts.len(),
        0 <= p < units.len(),
        units[p] == (Unit::Observe { e: h[k] }),
        h[k] is Clock,
        run[p].hist.len() == k < run[i].hist.len(),
        0 <= j < led_of(run, units, p).0.ls.len(),
        whole_of(run, units, p)[j] == ls[j].acts.drop_last().take(v),
{
    hide(server_ok_run);
    let (z, e) = (ls[j], ls[j].acts.drop_last());
    let n = units.len() as int;
    lemma_lifted(h, cfg, run, units, ts, ls, j, x, i, c);
    lemma_in_world(h, cfg, run, units, i, c);
    assert(0 <= j < ts.len()) by {
        crate::waited_lives::lemma_life_kept(h, cfg, run, units, i, n, j);
    }
    lemma_run_len(h, cfg, run, units);
    assert(z.acts[v] == e[v]);
    let p = crate::slept::lemma_read_unit(h, cfg, run, units, n, j, v, k);
    assert(z.acts.take(v) =~= e.take(v));
    assert(e.contains(Act::Tick { at: k }));
    crate::gone_woken::lemma_read_before(h, cfg, run, units, ts, i, j, e, k);
    p
}

/// No room at that read: of the slot `c` that was dropped at view `i`, held back at view `p0`.
#[verifier::spinoff_prover]
proof fn lemma_past_unfit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, p0: int, i: int,
    c: ConnId, j: int, x: Addr, s: int, v: int, k: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        same_life(ts[j], ls[j]),
        ticks_ok(h, ts[j]),
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        0 <= p0 < i,
        stays(run, c, p0, i),
        holds_back(run[p0], units[p0], c),
        unsent_at(h, cfg, ls[j], ls[j].acts.drop_last(), run[i].hist.len() as int, s),
        !validated(h, ls[j].acts.drop_last(), x),
        read_of(h, cfg, ls[j], s, x, v, k),
        !exists|m: int| #[trigger] timed_slot(run, units, m, i, c),
        one_clock(h),
        one_address(h, ls[j], x),
        crate::gone_idle::clocked(h, ls[j]),
    ensures
        !close_fits(h, cfg, ls[j], ls[j].acts.drop_last(), k as nat, x),
{
    hide(server_ok_run);
    let p = lemma_past_view(h, cfg, run, units, ts, ls, j, x, i, c, v, k);
    let q = lemma_early_view(h, cfg, run, units, ts, ls, j, x, i, c, p0, p, k, s, v);
    lemma_lifted(h, cfg, run, units, ts, ls, j, x, i, c);
    lemma_past_told(h, cfg, run, units, ts, ls, q, i, c, j, x, k);
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_past_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, q: int, i: int, c: ConnId,
    j: int, x: Addr, n: int)
    requires
        run_told(h, cfg, run, units, ts),
        ts == led_of(run, units, units.len() as int).0.ls,
        tps_as(led_of(run, units, units.len() as int).0, ls),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        0 <= j < ts.len(),
        ticks_ok(h, ts[j]),
        same_life(ts[j], ls[j]),
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        0 <= q < units.len(),
        0 <= i <= units.len(),
        run[q].slots.contains_key(c),
        led_of(run, units, q).0.who.contains_key(c) && led_of(run, units, q).0.who[c] == j,
        holds_back(run[q], units[q], c),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        !validated(h, ls[j].acts.drop_last(), x),
        0 <= n <= run[q].hist.len(),
        bytes_from(h, cfg, ls[j], n as nat, x) <= u64::MAX / 4,
    ensures
        !close_fits(h, cfg, ls[j], ls[j].acts.drop_last(), n as nat, x),
{
    reveal(run_told);
    crate::gone_woken::lemma_unfit_read(h, cfg, run, units, ts, ls, q, i, c, j, x, n);
}

/// ... so it could not be said.
proof fn lemma_past_unsaid(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: int, k: int, x: Addr)
    requires
        one_clock(h),
        crate::gone_idle::clocked(h, l),
        one_address(h, l, x),
        l.acts.len() > 0 && l.acts.last() is Gone,
        crate::gone_first::took_whole(h, cfg, l),
        unsent_at(h, cfg, l, l.acts.drop_last(), l.acts.last()->Gone_at, s),
        !exists|n: int| #[trigger] waited_at(h, cfg, l, l.acts.drop_last(), n),
        first_read_past(h, l.acts.drop_last(), time_of(h, l.acts.drop_last().take(s + 1)) + kept_for(h, cfg, l, l.acts.drop_last().take(s + 1),
            false)) == Some(k),
        !close_fits(h, cfg, l, l.acts.drop_last(), k as nat, x),
    ensures
        gone_ok(h, cfg, l, l.acts.drop_last()),
{
    hide(kept_for);
    let a = l.acts.drop_last();
    lemma_past_stays(h, cfg, l, l.acts.last()->Gone_at, s, x);
    lemma_held_over(h, cfg, l, s);
    lemma_past_path(h, cfg, l, x);
    crate::gone_held::lemma_unsaid_read(h, cfg, l, s, k, x);
}

#[verifier::spinoff_prover]
proof fn lemma_past_path(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Addr)
    requires
        crate::gone_idle::clocked(h, l),
        one_address(h, l, x),
        l.acts.len() > 1,
    ensures
        current_path(h, cfg, l, l.acts.drop_last()) == x,
{
    lemma_before(h, l, x);
    crate::home::lemma_home_path(h, cfg, l, l.acts.drop_last(), x);
}

} // verus!
