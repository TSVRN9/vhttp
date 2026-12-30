//! What a transmit puts after a life's acts does not move the wait the statement gives a challenge (row mm-rec-paths, a path's
//! failure): datagrams sent at the server's clock and recovery's acts leave the client's address, its round trips, TLS and the
//! clock where they were.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::counted::{lemma_answered_more, lemma_answered_push, lemma_taken_same};
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::road_upto::{failed_by, lemma_failed_is, lemma_failed_to};
use crate::theorem::*;
use crate::woven::*;
use quic::api_spec::ld_run::{LdAct, LdRun, LdState};
use quic::api_spec::conn_api::{SpecPathRtt, SpecRecBatch, SpecRecovery};
use quic::datagram::PathId;
use quic::payload::PacketKind;

verus! {

/// A datagram sent at `now`, or one of recovery's acts.
pub open spec fn sendish(h: Seq<Ev>, e: Act, now: u64) -> bool {
    match e {
        Act::Sent { at, .. } => ev_now(h[at]) == now,
        Act::Acked { .. } | Act::Lost { .. } | Act::Counted { .. } | Act::Pto { .. } | Act::Persist { .. } => true,
        _ => false,
    }
}

/// `a` is `b` and such acts after it.
pub open spec fn went(h: Seq<Ev>, b: Seq<Act>, a: Seq<Act>, now: u64) -> bool {
    &&& b.len() <= a.len()
    &&& a.take(b.len() as int) == b
    &&& forall|i: int| b.len() <= i < a.len() ==> sendish(h, #[trigger] a[i], now)
}

pub proof fn lemma_went_same(h: Seq<Ev>, b: Seq<Act>, now: u64)
    ensures
        went(h, b, b, now),
{
    assert(b.take(b.len() as int) =~= b);
}

pub proof fn lemma_went_push(h: Seq<Ev>, b: Seq<Act>, a: Seq<Act>, e: Act, now: u64)
    requires
        went(h, b, a, now),
        sendish(h, e, now),
    ensures
        went(h, b, a.push(e), now),
{
    let c = a.push(e);
    assert(c.take(b.len() as int) =~= a.take(b.len() as int));
    assert forall|i: int| b.len() <= i < c.len() implies sendish(h, #[trigger] c[i], now) by {
        if i < a.len() {
            assert(c[i] == a[i]);
        }
    }
}

pub proof fn lemma_went_add(h: Seq<Ev>, b: Seq<Act>, a: Seq<Act>, ys: Seq<Act>, now: u64)
    requires
        went(h, b, a, now),
        forall|i: int| 0 <= i < ys.len() ==> sendish(h, #[trigger] ys[i], now),
    ensures
        went(h, b, a + ys, now),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert forall|i: int| 0 <= i < zs.len() implies sendish(h, #[trigger] zs[i], now) by {
            assert(zs[i] == ys[i]);
        }
        lemma_went_add(h, b, a, zs, now);
        assert(sendish(h, ys[ys.len() - 1], now));
        lemma_went_push(h, b, a + zs, ys.last(), now);
        assert((a + zs).push(ys.last()) =~= a + ys);
    }
}

/// `b`'s client is at `x`, on a path not failed, at the clock `now`.
pub open spec fn settled_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, now: u64, x: Addr) -> bool {
    &&& b.len() > 0
    &&& time_of(h, b) == now
    &&& current_path(h, cfg, l, b) == x
    &&& !path_failed(h, cfg, l, b, x)
}

/// What the wait of a challenge is made of is the same in `a` as in `b`.
pub open spec fn waits_alike(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, a: Seq<Act>) -> bool {
    &&& tls(h, cfg, l, a) == tls(h, cfg, l, b)
    &&& forall|y: Addr| {
        let (r, s) = (#[trigger] rtt(h, cfg, l, a, y), rtt(h, cfg, l, b, y));
        r.smoothed == s.smoothed && r.var == s.var
    }
}

/// The wait itself.
pub proof fn lemma_alike_waits(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, a: Seq<Act>, now: u64, x: Addr, t: u64, y: Addr)
    requires
        settled_on(h, cfg, l, b, now, x),
        settled_on(h, cfg, l, a, now, x),
        waits_alike(h, cfg, l, b, a),
    ensures
        waits_until(h, cfg, l, a, t, y) == waits_until(h, cfg, l, b, t, y),
{
    assert(rtt(h, cfg, l, a, x).smoothed == rtt(h, cfg, l, b, x).smoothed);
    assert(rtt(h, cfg, l, a, y).smoothed == rtt(h, cfg, l, b, y).smoothed);
}

/// Such an act leaves what was validated, or carried 1200 bytes.
proof fn lemma_one_valid(h: Seq<Ev>, a: Seq<Act>, e: Act, x: Addr, now: u64)
    requires
        sendish(h, e, now),
    ensures
        validated(h, a, x) ==> validated(h, a.push(e), x),
        carried_full(h, a, x) ==> carried_full(h, a.push(e), x),
{
    let b = a.push(e);
    assert(b.drop_last() =~= a);
    assert(since_drop(h, b, x) == since_drop(h, a, x).push(e));
    assert(a.is_prefix_of(b));
    lemma_answered_push(h, since_drop(h, a, x), e, x, false);
    lemma_answered_push(h, since_drop(h, a, x), e, x, true);
    assert forall|i: int| 0 <= i < a.len() implies b[i] == #[trigger] a[i] by {}
    if exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == x) {
        let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == x);
        assert(b[i] == a[i]);
    }
}

/// The new act's own challenge has not timed out as it goes.
proof fn lemma_fresh_wait(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, x: Addr)
    ensures
        now < waits_until(h, cfg, l, a, now, x),
{
    let r = rtt(h, cfg, l, a, x);
    let mad = their_mad(tls(h, cfg, l, a).1);
    assert(quic::api::recovery::rtt_base(r, mad, PacketKind::OneRtt) >= quic::api::recovery::K_GRANULARITY_US);
}

/// It is not the new act's: a challenge just sent has not timed out.
#[verifier::spinoff_prover]
proof fn lemma_failed_before(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, e: Act, now: u64, x: Addr, n: int)
    requires
        sendish(h, e, now),
        time_of(h, a) == now,
        time_of(h, a.push(e)) == now,
        failed_by(h, cfg, l, a.push(e), n, x),
    ensures
        0 <= n < a.len(),
{
    hide(came_from);
    hide(validated);
    hide(carried_full);
    hide(waits_until);
    reveal(failed_by);
    let b = a.push(e);
    if n == a.len() {
        assert(b[n] == e);
        assert(ask_met(h, b, n, x, false));
        assert(e is Sent);
        assert(ev_now(h[e->Sent_at]) == now);
        assert(b.take(n) =~= a);
        lemma_fresh_wait(h, cfg, l, a, now, x);
        assert(false);
    }
}

/// ... and an earlier one had timed out before the act.
#[verifier::spinoff_prover]
proof fn lemma_failed_earlier(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, e: Act, now: u64, x: Addr, n: int)
    requires
        sendish(h, e, now),
        time_of(h, a) == time_of(h, a.push(e)),
        failed_by(h, cfg, l, a.push(e), n, x),
        0 <= n < a.len(),
    ensures
        failed_by(h, cfg, l, a, n, x),
{
    hide(waits_until);
    hide(validated);
    hide(carried_full);
    let b = a.push(e);
    lemma_taken_same(h, a, e, x);
    lemma_one_valid(h, a, e, x, now);
    reveal(failed_by);
    assert(b[n] == a[n] && b.take(n) =~= a.take(n));
    let t = waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x);
    assert(ask_met(h, a, n, x, false));
    assert forall|i: int| n < i < a.len() implies !#[trigger] ask_met(h, a, i, x, true) && !came_from(h, a, i, x, t) by {
        assert(b[i] == a[i] && b.take(i + 1) =~= a.take(i + 1));
        assert(!ask_met(h, b, i, x, true));
        assert(!came_from(h, b, i, x, t));
    }
}

/// A failed path after such an act had failed before it.
#[verifier::spinoff_prover]
proof fn lemma_one_unfailed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, e: Act, now: u64, x: Addr)
    requires
        sendish(h, e, now),
        time_of(h, a) == now,
        time_of(h, a.push(e)) == now,
        path_failed(h, cfg, l, a.push(e), x),
    ensures
        path_failed(h, cfg, l, a, x),
{
    let b = a.push(e);
    if !path_failed(h, cfg, l, a, x) {
        assert forall|n: int| 0 <= n < b.len() && #[trigger] ask_met(h, b, n, x, false) && {
            let t = waits_until(h, cfg, l, b.take(n), ev_now(h[b[n]->Sent_at]), x);
            &&& t <= time_of(h, b)
            &&& forall|i: int| n < i < b.len() ==> !#[trigger] ask_met(h, b, i, x, true) && !came_from(h, b, i, x, t)
            &&& !validated(h, b, x) || !carried_full(h, b, x) && ev_data(h[b[n]->Sent_at]).len() >= quic::codes::MIN_INITIAL_DATAGRAM
        } implies false by {
            lemma_failed_is(h, cfg, l, b, n, x);
            lemma_failed_before(h, cfg, l, a, e, now, x, n);
            lemma_failed_earlier(h, cfg, l, a, e, now, x, n);
            lemma_failed_to(h, cfg, l, a, n, x);
        }
    }
}

/// One such act: the client stays where it was, and the wait is made of what it was.
#[verifier::spinoff_prover]
proof fn lemma_one_settled(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, e: Act, now: u64, x: Addr)
    requires
        settled_on(h, cfg, l, a, now, x),
        sendish(h, e, now),
    ensures
        settled_on(h, cfg, l, a.push(e), now, x),
        waits_alike(h, cfg, l, a, a.push(e)),
{
    let b = a.push(e);
    assert(b.drop_last() =~= a && b.last() == e);
    assert(time_of(h, b) == now);
    if path_failed(h, cfg, l, b, x) {
        lemma_one_unfailed(h, cfg, l, a, e, now, x);
    }
    assert(current_path(h, cfg, l, b) == x);
    assert forall|y: Addr| {
        let (r, s) = (#[trigger] rtt(h, cfg, l, b, y), rtt(h, cfg, l, a, y));
        r.smoothed == s.smoothed && r.var == s.var
    } by {}
}

/// ... and any number of them.
pub proof fn lemma_went_settled(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, a: Seq<Act>, now: u64, x: Addr)
    requires
        settled_on(h, cfg, l, b, now, x),
        went(h, b, a, now),
    ensures
        settled_on(h, cfg, l, a, now, x),
        waits_alike(h, cfg, l, b, a),
    decreases a.len(),
{
    if a.len() == b.len() {
        assert(a =~= b) by {
            assert(a.take(b.len() as int) =~= a);
        }
    } else {
        let c = a.drop_last();
        assert(c.take(b.len() as int) =~= a.take(b.len() as int));
        assert forall|i: int| b.len() <= i < c.len() implies sendish(h, #[trigger] c[i], now) by {
            assert(c[i] == a[i]);
        }
        lemma_went_settled(h, cfg, l, b, c, now, x);
        assert(sendish(h, a[a.len() - 1], now));
        assert(c.push(a.last()) =~= a);
        lemma_one_settled(h, cfg, l, c, a.last(), now, x);
        assert forall|y: Addr| {
            let (r, s) = (#[trigger] rtt(h, cfg, l, a, y), rtt(h, cfg, l, b, y));
            r.smoothed == s.smoothed && r.var == s.var
        } by {
            let z = rtt(h, cfg, l, c, y);
        }
    }
}

// =====================================================================================================================
// The weave
// =====================================================================================================================

/// Recovery's acts are such.
pub proof fn lemma_run_sendish(h: Seq<Ev>, r: LdRun, addrs: Map<PathId, Addr>, i: int, j: int, now: u64)
    ensures
        forall|m: int| 0 <= m < run_acts(r, addrs, i, j).len() ==> sendish(h, #[trigger] run_acts(r, addrs, i, j)[m], now),
    decreases j - i,
{
    if !(j <= i || j <= 0 || j > r.steps.len()) {
        lemma_run_sendish(h, r, addrs, i, j - 1, now);
        let p = run_acts(r, addrs, i, j - 1);
        let s = step_acts(r.at(j - 1), r.steps[j - 1].act, r.steps[j - 1].to, addrs);
        lemma_step_sendish(h, r.at(j - 1), r.steps[j - 1].act, r.steps[j - 1].to, addrs, now);
        assert forall|m: int| 0 <= m < (p + s).len() implies sendish(h, #[trigger] (p + s)[m], now) by {
            if m < p.len() {
                assert((p + s)[m] == p[m]);
            } else {
                assert((p + s)[m] == s[m - p.len()]);
            }
        }
    }
}

proof fn lemma_step_sendish(h: Seq<Ev>, a: LdState, act: LdAct, b: LdState, addrs: Map<PathId, Addr>, now: u64)
    ensures
        forall|m: int| 0 <= m < step_acts(a, act, b, addrs).len() ==> sendish(h, #[trigger] step_acts(a, act, b, addrs)[m], now),
{
    if let LdAct::Pump { mad, .. } = act {
        lemma_pumped_sendish(h, a.v, b.v, mad, addrs, now);
    }
}

proof fn lemma_pumped_sendish(h: Seq<Ev>, v: SpecRecovery, w: SpecRecovery, mad: u64, addrs: Map<PathId, Addr>, now: u64)
    ensures
        forall|m: int| 0 <= m < pump_acts(v, w, mad, addrs).len() ==> sendish(h, #[trigger] pump_acts(v, w, mad, addrs)[m], now),
{
    if !(v.teardown > 0 || v.backlog.len() == 0 || v.backlog[0].gen != v.space_gen[v.backlog[0].space as int]) {
        let b = v.backlog[0];
        lemma_persist_sendish(h, w, b, mad, addrs, b.records.len() as int, now);
        let ys = persist_acts(w, b, mad, addrs, b.records.len() as int);
        let a = pump_acts(v, w, mad, addrs);
        assert forall|m: int| 0 <= m < a.len() implies sendish(h, #[trigger] a[m], now) by {
            if m > 0 {
                assert(a[m] == ys[m - 1]);
            }
        }
    }
}

proof fn lemma_persist_sendish(h: Seq<Ev>, v: SpecRecovery, b: SpecRecBatch, mad: u64, addrs: Map<PathId, Addr>, n: int, now: u64)
    ensures
        forall|m: int| 0 <= m < persist_acts(v, b, mad, addrs, n).len() ==> sendish(h, #[trigger] persist_acts(v, b, mad, addrs, n)[m], now),
    decreases n,
{
    if n > 0 {
        lemma_persist_sendish(h, v, b, mad, addrs, n - 1, now);
        let xs = persist_acts(v, b, mad, addrs, n - 1);
        let ys = persist_acts(v, b, mad, addrs, n);
        assert(ys == xs || ys == xs.push(Act::Persist { to: slot_addr(addrs, b.records[n - 1].path) }));
        assert forall|m: int| 0 <= m < ys.len() implies sendish(h, #[trigger] ys[m], now) by {
            if m < xs.len() {
                assert(ys[m] == xs[m]);
            }
        }
    }
}

} // verus!
