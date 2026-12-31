//! `master::gone_ok` of a connection that sent a datagram of its own after the last thing it took, and whose close, for a reason that the acts
//! show after that datagram (or showed before it, the server sending on), never went. The datagram is one of an open connection, so it is where the period counts from as the packet is
//! in `gone_halt`: the unit that ended the connection left a reason in its acts, so the connection was kept three PTOs from no earlier than the
//! first one (RFC 9000 §10.2). Either the reason had to end the connection (`end_at`), or the close still did not fit by §8.1 when the state
//! went (`shut_unsaid`). No clock read need come between the datagram and the reason.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::exact::*;
#[cfg(verus_keep_ghost)]
use crate::gone::*;
use crate::gone_said::end_said;
#[cfg(verus_keep_ghost)]
use crate::gone_halt::{ender_said, may_end, reason_at};
#[cfg(verus_keep_ghost)]
use crate::gone_held::silent_after;
#[cfg(verus_keep_ghost)]
use crate::gone_kept::{ends_unit, last_word};
#[cfg(verus_keep_ghost)]
use crate::gone_lift::lemma_drop_side;
#[cfg(verus_keep_ghost)]
use crate::gone_lift::lift_from;
#[cfg(verus_keep_ghost)]
use crate::gone_told::*;
#[cfg(verus_keep_ghost)]
use crate::gone_kept::end_of;
#[cfg(verus_keep_ghost)]
use quic::api_spec::numbered::spent_count;
#[cfg(verus_keep_ghost)]
use crate::gone_woken::slept_since;
#[cfg(verus_keep_ghost)]
use crate::home::*;
#[cfg(verus_keep_ghost)]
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

/// The first `n` acts had to end the connection (`ending`), and no fewer did.
#[verifier::opaque]
pub open spec fn ends_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int) -> bool {
    &&& ending(h, cfg, l, a.take(n))
    &&& forall|m: int| 0 <= m < n ==> !#[trigger] ending(h, cfg, l, a.take(m))
}

/// Act `u` of `a` is a datagram of ours, the last thing an open connection did: none went after it, and nothing was heard. The close was
/// never sent, and the first `n` acts, which hold that datagram, give a reason to close: the first that do, or the ones up to the datagram
/// itself, where the reason stood before the server sent it.
#[verifier::opaque]
pub open spec fn probed_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, u: int, n: int) -> bool {
    &&& 0 < u < a.len() && a[u] is Sent && live_act(a[u])
    &&& forall|i: int| u < i < a.len() ==> !((#[trigger] a[i]) is Sent) && !heard_act(a[i])
    &&& u < n <= a.len()
    &&& n == u + 1 || forall|m: int| 0 <= m < n ==> !#[trigger] reason_at(h, cfg, l, a, m)
    &&& !end_told(h, a, at) && !asked_ever(h, a)
    &&& time_of(h, a) < u64::MAX
}

/// The bytes from `x` as of the last clock read are not more than a counter holds.
pub open spec fn counted_from(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr) -> bool {
    last_tick(a) matches Some(t) && bytes_from(h, cfg, l, t as nat, x) <= u64::MAX / 4
}

/// Such a close, of a reason that had to end the connection, or of one that may: then held back from a client of unvalidated address,
/// whatever it sent after the packet and whether or not the server waited (`gone_probed_room`). Nothing is asked of that client but that
/// its bytes can be counted, or what was asked before this was so: that it sent nothing after the datagram of act `s`, or the server waited
/// after the last it sent.
pub open spec fn probed_close(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, s: int, u: int, n: int) -> bool {
    &&& probed_at(h, cfg, l, a, at, u, n)
    &&& ends_at(h, cfg, l, a, n) || may_end(h, cfg, l, a, n) && forall|x: Addr| #[trigger] one_address(h, l, x) ==> !validated(h, a, x) && (0
        <= s < a.len() && silent_after(h, cfg, l, a, s, x) || (exists|k: int| #[trigger] slept_since(h, cfg, l, a, k, x)) || counted_from(h,
        cfg, l, a, x))
}

pub open spec fn closed_probed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int) -> bool {
    exists|s: int, u: int, n: int| #[trigger] probed_close(h, cfg, l, a, at, s, u, n)
}

// =====================================================================================================================
// The datagram of ours
// =====================================================================================================================

/// Act `u` of the whole acts `a`, the last thing an open connection did, stands in `a0`, the lives' own, as the last.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_sent_word(a: Seq<Act>, a0: Seq<Act>, u: int, len: nat) -> (v: int)
    requires
        strip(a) == strip(a0),
        0 <= u < a.len() && a[u] is Sent && live_act(a[u]),
        forall|i: int| u < i < a.len() ==> !((#[trigger] a[i]) is Sent) && !heard_act(a[i]),
    ensures
        last_word(a0, v, len),
        a0[v] is Sent,
{
    let v = lemma_place(a0, a, u);
    assert(blank(a0[v]) == blank(a[u]));
    assert(a0[v] is Sent && live_act(a0[v]));
    assert forall|w: int| v < w < a0.len() implies !live_act(#[trigger] a0[w]) && !heard_act(a0[w]) by {
        if !is_rec(a0[w]) {
            let z = lemma_place(a, a0, w);
            assert(blank(a[z]) == blank(a0[w]));
            lemma_place_order(a, a0, v, w, u, z);
            assert(!(a[z] is Sent) && !heard_act(a[z]));
        }
    }
    assert(!works_on(a0, v + 1));
    v
}

// =====================================================================================================================
// The period
// =====================================================================================================================

/// Nothing after the datagram kept the connection longer: the period from the first `n` acts is over if that from the first `k` is.
#[verifier::spinoff_prover]
proof fn lemma_probed_period(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Addr, u: int, n: int, k: int)
    requires
        one_clock(h),
        crate::gone_idle::clocked(h, l),
        one_address(h, l, x),
        l.acts.len() > 1,
        0 < u < n <= k <= l.acts.len() - 1,
        forall|i: int| u < i < l.acts.drop_last().len() ==> !((#[trigger] l.acts.drop_last()[i]) is Sent) && !heard_act(l.acts.drop_last()[i]),
        time_of(h, l.acts.drop_last().take(k)) + kept_for(h, cfg, l, l.acts.drop_last().take(k), false) <= time_of(h, l.acts.drop_last()),
    ensures
        time_of(h, l.acts.drop_last().take(n)) + kept_for(h, cfg, l, l.acts.drop_last().take(n), false) <= time_of(h, l.acts.drop_last()),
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

/// The end that began with the first act after which the connection was ending.
pub(crate) proof fn lemma_first_end(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int)
    requires
        0 < n <= a.len(),
        ending(h, cfg, l, a.take(n)),
        forall|m: int| 0 <= m < n ==> !#[trigger] ending(h, cfg, l, a.take(m)),
    ensures
        end_at(h, cfg, l, a, false) == Some(time_of(h, a.take(n)) + ended_for(h, cfg, l, a.take(n), false)),
    decreases a.len(),
{
    if n == a.len() {
        assert(a.take(n) =~= a);
        lemma_none_yet(h, cfg, l, a.drop_last(), a, n);
    } else {
        let q = a.drop_last();
        assert(q.take(n) =~= a.take(n));
        assert forall|m: int| 0 <= m < n implies !#[trigger] ending(h, cfg, l, q.take(m)) by {
            assert(q.take(m) =~= a.take(m));
        }
        lemma_first_end(h, cfg, l, q, n);
    }
}

/// None has begun in acts that are all among the first `n - 1`.
proof fn lemma_none_yet(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, a: Seq<Act>, n: int)
    requires
        0 <= q.len() < n <= a.len(),
        q.is_prefix_of(a),
        forall|m: int| 0 <= m < n ==> !#[trigger] ending(h, cfg, l, a.take(m)),
    ensures
        end_at(h, cfg, l, q, false) is None,
    decreases q.len(),
{
    if q.len() > 0 {
        assert(q =~= a.take(q.len() as int));
        assert(!ending(h, cfg, l, a.take(q.len() as int)));
        lemma_none_yet(h, cfg, l, q.drop_last(), a, n);
    }
}

/// From the reason on nothing was opened or sent.
proof fn lemma_probed_quiet(a: Seq<Act>, u: int, n: int)
    requires
        0 < u < n <= a.len(),
        a[u] is Sent,
        forall|i: int| u < i < a.len() ==> !((#[trigger] a[i]) is Sent) && !heard_act(a[i]),
    ensures
        forall|i: int| n <= i < a.len() ==> !((#[trigger] a[i]) is Opened) && !(a[i] is Sent),
        !(a[n - 1] is Opened),
{
    assert forall|i: int| n <= i < a.len() implies !((#[trigger] a[i]) is Opened) && !(a[i] is Sent) by {
        assert(!(a[i] is Sent) && !heard_act(a[i]));
    }
    if n - 1 > u {
        assert(!(a[n - 1] is Sent) && !heard_act(a[n - 1]));
    }
}

/// By the first clock read at or past the end of the period from the first `n` acts there was no room for the close (`shut_unsaid`).
#[verifier::opaque]
pub open spec fn unsaid_room(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Addr, n: int) -> bool {
    let a = l.acts.drop_last();
    first_read_past(h, a, time_of(h, a.take(n)) + kept_for(h, cfg, l, a.take(n), false)) matches Some(t) && !close_fits(h, cfg, l, a,
        t as nat, x)
}

/// No room at the last read is no room at that one.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_unsaid_last(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Addr, n: int)
    requires
        crate::gone_idle::clocked(h, l),
        l.acts.len() > 1,
        time_of(h, l.acts.drop_last().take(n)) + kept_for(h, cfg, l, l.acts.drop_last().take(n), false) <= time_of(h, l.acts.drop_last()),
        last_tick(l.acts.drop_last()) matches Some(t0) && !close_fits(h, cfg, l, l.acts.drop_last(), t0 as nat, x),
    ensures
        unsaid_room(h, cfg, l, x, n),
{
    let a = l.acts.drop_last();
    crate::late_room::lemma_clocked_ordered(h, l);
    crate::late_room::lemma_room_at_read(h, cfg, l, a, time_of(h, a.take(n)) + kept_for(h, cfg, l, a.take(n), false), x);
    reveal(unsaid_room);
}

/// Three PTOs from the first `k` acts, which hold the reason, were over: so were three from the reason.
#[verifier::spinoff_prover]
proof fn lemma_probed_over(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Addr, at: int, u: int, n: int, k: int)
    requires
        one_clock(h),
        crate::gone_idle::clocked(h, l),
        one_address(h, l, x),
        l.acts.len() > 1,
        probed_at(h, cfg, l, l.acts.drop_last(), at, u, n),
        n <= k <= l.acts.len() - 1,
        time_of(h, l.acts.drop_last().take(k)) + kept_for(h, cfg, l, l.acts.drop_last().take(k), false) <= time_of(h, l.acts.drop_last()),
        ends_at(h, cfg, l, l.acts.drop_last(), n) || may_end(h, cfg, l, l.acts.drop_last(), n) && unsaid_room(h, cfg, l, x, n),
    ensures
        gone_ok(h, cfg, l, l.acts.drop_last()),
{
    let a = l.acts.drop_last();
    reveal(probed_at);
    lemma_probed_period(h, cfg, l, x, u, n, k);
    lemma_probed_quiet(a, u, n);
    if ends_at(h, cfg, l, a, n) {
        lemma_probed_ended(h, cfg, l, a, n);
        lemma_by_end(h, cfg, l, a);
    } else {
        lemma_probed_unsaid(h, cfg, l, x, n);
    }
}

/// An end that is over is a ground of `gone_ok`.
#[verifier::spinoff_prover]
proof fn lemma_by_end(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        end_at(h, cfg, l, a, false) matches Some(t) && t <= time_of(h, a),
    ensures
        gone_ok(h, cfg, l, a),
{
}

/// ... had it to end the connection, its time was over (`end_at`).
#[verifier::spinoff_prover]
proof fn lemma_probed_ended(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int)
    requires
        0 < n <= a.len(),
        ends_at(h, cfg, l, a, n),
        !(a[n - 1] is Opened),
        time_of(h, a.take(n)) + kept_for(h, cfg, l, a.take(n), false) <= time_of(h, a),
    ensures
        end_at(h, cfg, l, a, false) matches Some(t) && t <= time_of(h, a),
{
    reveal(ends_at);
    lemma_first_end(h, cfg, l, a, n);
    assert(a.take(n).last() == a[n - 1]);
    crate::closing_period::lemma_closed_bound(h, cfg, l, a.take(n), false);
}

/// ... or it could not be said (`shut_unsaid`).
#[verifier::spinoff_prover]
proof fn lemma_probed_unsaid(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Addr, n: int)
    requires
        one_clock(h),
        crate::gone_idle::clocked(h, l),
        one_address(h, l, x),
        l.acts.len() > 1,
        0 < n <= l.acts.drop_last().len(),
        may_end(h, cfg, l, l.acts.drop_last(), n),
        forall|i: int| n <= i < l.acts.drop_last().len() ==> !((#[trigger] l.acts.drop_last()[i]) is Opened) && !(l.acts.drop_last()[i] is Sent),
        time_of(h, l.acts.drop_last().take(n)) + kept_for(h, cfg, l, l.acts.drop_last().take(n), false) <= time_of(h, l.acts.drop_last()),
        unsaid_room(h, cfg, l, x, n),
    ensures
        gone_ok(h, cfg, l, l.acts.drop_last()),
{
    let a = l.acts.drop_last();
    crate::gone_closed::lemma_before(h, l, x);
    assert(current_path(h, cfg, l, a) == x) by {
        crate::home::lemma_home_path(h, cfg, l, a, x);
    }
    assert(shut_unsaid(h, cfg, l, a, n)) by {
        reveal(may_end);
        reveal(shut_unsaid);
        reveal(unsaid_room);
    }
}

// =====================================================================================================================
// The clause
// =====================================================================================================================

/// The drop of such a life: `ts` are the lives, `ls` the same whole.
#[verifier::spinoff_prover]
pub proof fn lemma_gone_probed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr)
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
        closed_probed(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    crate::gone_held::lemma_run_len(h, cfg, run, units);
    let l = ls[j];
    let (a, at) = (l.acts.drop_last(), l.acts.last()->Gone_at);
    let (s, u, n) = choose|s: int, u: int, n: int| #[trigger] probed_close(h, cfg, l, a, at, s, u, n);
    assert(ends_at(h, cfg, l, a, n) || may_end(h, cfg, l, a, n) && !validated(h, a, x) && (0 <= s < a.len() && silent_after(h, cfg, l, a, s, x)
        || (exists|k: int| #[trigger] slept_since(h, cfg, l, a, k, x)) || counted_from(h, cfg, l, a, x))) by {
        assert(one_address(h, l, x));
    }
    let (i, c) = crate::gone_lift::lemma_lift_from(h, cfg, run, units, ts, ls, j, x);
    assert(!end_told(h, a, at) && !asked_ever(h, a) && time_of(h, a) < u64::MAX) by {
        reveal(probed_at);
    }
    assert(!end_said(h, a)) by {
        if end_said(h, a) {
            crate::gone_said::lemma_said_told(h, a, at);
        }
    }
    crate::gone_halt::lemma_halted_why(h, cfg, run, units, ts, ls, j, x, i, c);
    if held_since(run, units, i, c) {
        let p = choose|p: int| 0 <= p < i && stays(run, c, p, i) && #[trigger] holds_back(run[p], units[p], c);
        assert(run[p].slots.contains_key(c));
        if !ends_at(h, cfg, l, a, n) && (0 <= s < a.len() && silent_after(h, cfg, l, a, s, x) || exists|k: int|
            #[trigger] slept_since(h, cfg, l, a, k, x)) {
            lemma_probed_unfit(h, cfg, run, units, ts, ls, j, x, i, c, p, s);
        }
        assert(!ends_at(h, cfg, l, a, n) ==> room_why(h, cfg, l, x)) by {
            reveal(room_why);
        }
        lemma_probed_held(h, cfg, run, units, ts, ls, j, x, i, c, p, u, n);
    } else {
        lemma_probed_waited(h, cfg, run, units, ts, ls, j, x, i, c, u, n);
    }
}

/// Out of time: the wait for the client had run out.
#[verifier::spinoff_prover]
proof fn lemma_probed_waited(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId,
    u: int, n: int)
    requires
        run_told(h, cfg, run, units, ts),
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        one_address(h, ls[j], x),
        one_clock(h),
        crate::gone_idle::clocked(h, ls[j]),
        probed_at(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at, u, n),
        exists|m: int| #[trigger] timed_slot(run, units, m, i, c),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    reveal(probed_at);
    reveal(crate::gone_lift::lift_from);
    let m = choose|m: int| #[trigger] timed_slot(run, units, m, i, c);
    let l = ls[j];
    let a = l.acts.drop_last();
    assert(tps_as(led_of(run, units, units.len() as int).0, ts)) by {
        reveal(run_told);
    }
    crate::gone_waited::lemma_timed_waited(h, cfg, run, units, ts, ls, m, i, c, x, ts[j].acts, l.acts);
    let w = whole_of(run, units, m)[j].len() as int;
    assert(waited_at(h, cfg, l, a, w));
    assert(0 <= w <= a.len() && !works_on(a, w));
    assert(u < w) by {
        if w <= u {
            assert(works_on(a, w));
        }
    }
    assert(a[u] is Sent && live_act(a[u]));
    crate::gone_closed::lemma_before(h, l, x);
    assert forall|v: int| u + 1 <= v < a.len() implies !live_act(#[trigger] a[v]) && !(a[v] is Tls) by {
        assert(!(a[v] is Sent) && !heard_act(a[v]));
    }
    crate::gone_closed::lemma_by_waited(h, cfg, l, u, w, x);
}

/// The close of a slot held back at view `p` did not fit.
#[verifier::spinoff_prover]
proof fn lemma_probed_unfit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId,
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
        !end_told(h, ls[j].acts.drop_last(), run[i].hist.len() as int),
        !validated(h, ls[j].acts.drop_last(), x),
        0 <= s < ls[j].acts.drop_last().len() && silent_after(h, cfg, ls[j], ls[j].acts.drop_last(), s, x) || exists|k: int|
            #[trigger] slept_since(h, cfg, ls[j], ls[j].acts.drop_last(), k, x),
    ensures
        last_tick(ls[j].acts.drop_last()) matches Some(t0) && !close_fits(h, cfg, ls[j], ls[j].acts.drop_last(), t0 as nat, x),
{
    let a = ls[j].acts.drop_last();
    if 0 <= s < a.len() && silent_after(h, cfg, ls[j], a, s, x) {
        assert(!end_said(h, a)) by {
            if end_said(h, a) {
                crate::gone_said::lemma_said_told(h, a, run[i].hist.len() as int);
            }
        }
        crate::gone_halt::lemma_halted_unfit(h, cfg, run, units, ts, ls, j, x, i, c, p, s);
    } else {
        reveal(crate::gone_lift::lift_from);
        assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ts)) by {
            reveal(run_told);
        }
        assert(j < led_of(run, units, i).0.ls.len()) by {
            lemma_led_heard(h, cfg, run, units, i);
            reveal(world_ok);
        }
        let k = choose|k: int| #[trigger] slept_since(h, cfg, ls[j], a, k, x);
        crate::gone_woken::lemma_woken_unfit(h, cfg, run, units, ts, ls, p, i, c, j, x, k);
    }
}

/// Held back at view `p`.
#[verifier::spinoff_prover]
proof fn lemma_probed_held(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId,
    p: int, u: int, n: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        one_address(h, ls[j], x),
        one_clock(h),
        crate::gone_idle::clocked(h, ls[j]),
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        probed_at(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at, u, n),
        0 <= p < i && stays(run, c, p, i) && holds_back(run[p], units[p], c),
        ends_at(h, cfg, ls[j], ls[j].acts.drop_last(), n) || may_end(h, cfg, ls[j], ls[j].acts.drop_last(), n) && room_why(h, cfg, ls[j], x),
        ticks_ok(h, ts[j]),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    let m = crate::gone_halt::lemma_ender_said(h, cfg, run, units, ts, ls, j, x, i, c, p);
    let l = ls[j];
    let f = whole_of(run, units, m + 1)[j];
    lemma_ender_quiet(h, cfg, run, units, ts, ls, j, x, i, c, m);
    lemma_probed_within(h, cfg, run, units, l, m, i, c, j, l.acts.last()->Gone_at, u, n);
    let a0 = led_of(run, units, i).0.ls[j].acts;
    assert(strip(l.acts.drop_last()) == strip(a0) && led_of(run, units, i).0.who[c] == j) by {
        reveal(crate::gone_lift::lift_from);
    }
    let v = lemma_sent_word(l.acts.drop_last(), a0, u, led_of(run, units, m).0.ls[j].acts.len());
    lemma_ender_slot(h, cfg, run, units, ts, ls, j, x, i, c, m, v);
    assert(ls[j].acts.last()->Gone_at == run[i].hist.len() as int) by {
        reveal(crate::gone_lift::lift_from);
    }
    lemma_probed_end(h, cfg, run, units, ts, ls, j, x, i, c, m, v, p, u, n);
}

/// No room for the close at the last clock read, or what `gone_probed_room` needs to find none at the read that the statement asks of.
#[verifier::opaque]
pub open spec fn room_why(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Addr) -> bool {
    let a = l.acts.drop_last();
    ||| last_tick(a) matches Some(t0) && !close_fits(h, cfg, l, a, t0 as nat, x)
    ||| !validated(h, a, x) && counted_from(h, cfg, l, a, x)
}

/// What `probed_at` says, and that the reason stands within the acts of the unit that ended the connection.
#[verifier::spinoff_prover]
proof fn lemma_probed_within(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, l: Life, m: int, i: int, c: ConnId, j: int, at: int, u: int,
    n: int)
    requires
        ender_said(h, cfg, run, units, l, m, i, c, j),
        probed_at(h, cfg, l, l.acts.drop_last(), at, u, n),
        !works_on(l.acts.drop_last(), whole_of(run, units, m + 1)[j].len() as int),
    ensures
        0 < u < n <= whole_of(run, units, m + 1)[j].len() <= l.acts.drop_last().len(),
        l.acts.drop_last()[u] is Sent && live_act(l.acts.drop_last()[u]),
        forall|k: int| u < k < l.acts.drop_last().len() ==> !((#[trigger] l.acts.drop_last()[k]) is Sent) && !heard_act(l.acts.drop_last()[k]),
{
    reveal(probed_at);
    let a = l.acts.drop_last();
    let f = whole_of(run, units, m + 1)[j];
    assert(f.len() <= a.len() && exists|n2: int| 0 <= n2 <= f.len() && #[trigger] reason_at(h, cfg, l, a, n2)) by {
        reveal(ender_said);
    }
    // the datagram is one of an open connection, so it went before the connection ended
    assert(u < f.len()) by {
        if f.len() <= u {
            assert(live_act(a[u]));
            assert(works_on(a, f.len() as int));
        }
    }
    if n != u + 1 {
        let n2 = choose|n2: int| 0 <= n2 <= f.len() && #[trigger] reason_at(h, cfg, l, a, n2);
        if n2 < n {
            assert(!reason_at(h, cfg, l, a, n2));
        }
    }
}

/// Nothing that an open connection does stands after the unit that ended it.
#[verifier::spinoff_prover]
proof fn lemma_ender_quiet(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId,
    m: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        0 <= j < ts.len(),
        ender_said(h, cfg, run, units, ls[j], m, i, c, j),
    ensures
        !works_on(ls[j].acts.drop_last(), whole_of(run, units, m + 1)[j].len() as int),
{
    reveal(ender_said);
    reveal(crate::gone_lift::lift_from);
    let l = ls[j];
    assert(!moved_about(h, ts[j]) && strip(l.acts) == strip(ts[j].acts));
    lemma_drop_side(h, cfg, run, units, ts, m, i, c, j, ts[j].acts, l.acts);
}

/// The slot was there before the unit: a life born with its connection closed sends no datagram of an open one (`gone_kept::lemma_born_mute`).
#[verifier::spinoff_prover]
proof fn lemma_ender_slot(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId,
    m: int, v: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        ender_said(h, cfg, run, units, ls[j], m, i, c, j),
        last_word(led_of(run, units, i).0.ls[j].acts, v, led_of(run, units, m).0.ls[j].acts.len()),
        led_of(run, units, i).0.ls[j].acts[v] is Sent,
    ensures
        run[m].slots.contains_key(c),
{
    assert({
        &&& server_ok_run(h, cfg, run, units)
        &&& i < units.len() && ends_unit(run, m, i, c)
        &&& led_of(run, units, i).0.who[c] == j
    }) by {
        reveal(ender_said);
        reveal(crate::gone_lift::lift_from);
        reveal(run_told);
    }
    if !run[m].slots.contains_key(c) {
        crate::gone_kept::lemma_born_mute(h, cfg, run, units, m, i, c, v);
    }
}

/// Why the unit ended it, or ran out its timer.
#[verifier::spinoff_prover]
proof fn lemma_probed_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId,
    m: int, v: int, p0: int, u: int, n: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        one_address(h, ls[j], x),
        one_clock(h),
        crate::gone_idle::clocked(h, ls[j]),
        ender_said(h, cfg, run, units, ls[j], m, i, c, j),
        run[m].slots.contains_key(c),
        last_word(led_of(run, units, i).0.ls[j].acts, v, led_of(run, units, m).0.ls[j].acts.len()),
        probed_at(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at, u, n),
        n <= whole_of(run, units, m + 1)[j].len(),
        ls[j].acts.last()->Gone_at == run[i].hist.len() as int,
        ends_at(h, cfg, ls[j], ls[j].acts.drop_last(), n) || may_end(h, cfg, ls[j], ls[j].acts.drop_last(), n) && room_why(h, cfg, ls[j], x),
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        ticks_ok(h, ts[j]),
        0 <= p0 < i && stays(run, c, p0, i) && holds_back(run[p0], units[p0], c),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    reveal(ender_said);
    reveal(crate::gone_lift::lift_from);
    let l = ls[j];
    let (a, at) = (l.acts.drop_last(), l.acts.last()->Gone_at);
    let a0 = led_of(run, units, i).0.ls[j].acts;
    assert(!end_told(h, a, at) && !asked_ever(h, a)) by {
        reveal(probed_at);
    }
    assert(strip(a) == strip(a0) && starts(a) && starts(a0));
    crate::gone_lift::lemma_kept_why(h, cfg, run, units, ts, m, i, c, v, a0);
    crate::gone_lift::lemma_why_blind(h, a0, a, at);
    assert(forall|k: quic::payload::PacketKind| #[trigger] count_of(pkts(h, a), k) < spent_count(k)) by {
        reveal(end_told);
    }
    if end_of(run, m, c) <= run[i].last_now {
        lemma_probed_lasted(h, cfg, run, units, ts, ls, j, x, i, c, m, v, p0, u, n);
    } else {
        let q = choose|q: int| #[trigger] timed_slot(run, units, q, i, c);
        assert(timed_slot(run, units, q, i, c));
        lemma_probed_waited(h, cfg, run, units, ts, ls, j, x, i, c, u, n);
    }
}

/// That unit's period was over when the state went.
#[verifier::spinoff_prover]
proof fn lemma_ended_over(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId,
    m: int, v: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        ender_said(h, cfg, run, units, ls[j], m, i, c, j),
        run[m].slots.contains_key(c),
        last_word(led_of(run, units, i).0.ls[j].acts, v, led_of(run, units, m).0.ls[j].acts.len()),
        end_of(run, m, c) <= run[i].last_now,
    ensures
        ({
            let (l, f) = (ls[j], whole_of(run, units, m + 1)[j]);
            let a = l.acts.drop_last();
            &&& f.len() <= a.len() && l.acts.len() > 1 && a.take(f.len() as int) == f
            &&& time_of(h, a.take(f.len() as int)) + kept_for(h, cfg, l, a.take(f.len() as int), false) <= time_of(h, a)
        }),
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
}

/// The period from the unit that ended it was over when the state went: the clause.
#[verifier::spinoff_prover]
proof fn lemma_probed_finish(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId,
    m: int, p0: int, u: int, n: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        one_address(h, ls[j], x),
        one_clock(h),
        crate::gone_idle::clocked(h, ls[j]),
        ender_said(h, cfg, run, units, ls[j], m, i, c, j),
        run[m].slots.contains_key(c),
        probed_at(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at, u, n),
        n <= whole_of(run, units, m + 1)[j].len() <= ls[j].acts.drop_last().len(),
        ls[j].acts.last()->Gone_at == run[i].hist.len() as int,
        ends_at(h, cfg, ls[j], ls[j].acts.drop_last(), n) || may_end(h, cfg, ls[j], ls[j].acts.drop_last(), n) && room_why(h, cfg, ls[j], x),
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        ticks_ok(h, ts[j]),
        0 <= p0 < i && stays(run, c, p0, i) && holds_back(run[p0], units[p0], c),
        ls[j].acts.len() > 1,
        run_told(h, cfg, run, units, ts),
        time_of(h, ls[j].acts.drop_last().take(whole_of(run, units, m + 1)[j].len() as int)) + kept_for(h, cfg, ls[j],
            ls[j].acts.drop_last().take(whole_of(run, units, m + 1)[j].len() as int), false) <= time_of(h, ls[j].acts.drop_last()),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    let l = ls[j];
    let a = l.acts.drop_last();
    if !ends_at(h, cfg, l, a, n) {
        if exists|q: int| #[trigger] timed_slot(run, units, q, i, c) {
            lemma_probed_waited(h, cfg, run, units, ts, ls, j, x, i, c, u, n);
            return;
        }
        crate::gone_probed_room::lemma_probed_room(h, cfg, run, units, ts, ls, j, x, i, c, m, p0, u, n);
    }
    lemma_probed_over(h, cfg, l, x, l.acts.last()->Gone_at, u, n, whole_of(run, units, m + 1)[j].len() as int);
}

/// Its closing period was over (RFC 9000 §10.2).
#[verifier::spinoff_prover]
proof fn lemma_probed_lasted(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId,
    m: int, v: int, p0: int, u: int, n: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        one_address(h, ls[j], x),
        one_clock(h),
        crate::gone_idle::clocked(h, ls[j]),
        ender_said(h, cfg, run, units, ls[j], m, i, c, j),
        run[m].slots.contains_key(c),
        last_word(led_of(run, units, i).0.ls[j].acts, v, led_of(run, units, m).0.ls[j].acts.len()),
        probed_at(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at, u, n),
        n <= whole_of(run, units, m + 1)[j].len(),
        ends_at(h, cfg, ls[j], ls[j].acts.drop_last(), n) || may_end(h, cfg, ls[j], ls[j].acts.drop_last(), n) && room_why(h, cfg, ls[j], x),
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        ticks_ok(h, ts[j]),
        0 <= p0 < i && stays(run, c, p0, i) && holds_back(run[p0], units[p0], c),
        end_of(run, m, c) <= run[i].last_now,
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    lemma_ended_over(h, cfg, run, units, ts, ls, j, x, i, c, m, v);
    assert(run_told(h, cfg, run, units, ts)) by {
        reveal(crate::gone_lift::lift_from);
    }
    assert(ls[j].acts.last()->Gone_at == run[i].hist.len() as int) by {
        reveal(crate::gone_lift::lift_from);
    }
    lemma_probed_finish(h, cfg, run, units, ts, ls, j, x, i, c, m, p0, u, n);
}

} // verus!
