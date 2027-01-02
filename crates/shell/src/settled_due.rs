//! The part of `settled_run`'s step that says the path is failed only if its time is over (`due_at`), at the next view.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::chal_dgram::acts_of;
use crate::chal_live_run::lives_at;
use crate::chal_still::{live_told, send_live};
use crate::exact::*;
use crate::gone_paths::open_one;
use crate::lives::*;
use crate::master::*;
use crate::met_paths::{answers_told, asked_pairs, met_told, one_an_act};
use crate::met_waits::waits_placed;
use crate::chal_still::clock;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_run::run_may;
use quic::frame::SpecFrame;
use crate::pathed::road;
use crate::settled_run::{due_at, waits_at};
use crate::chal_run::{chals_at, sends_settled_at};
use crate::gone_paths::rtts_at;
use crate::home_rtt::tps_as;
use crate::home_unit::hears;
use crate::road_upto::road_view;
use crate::chal_went::sendish;
use crate::roads::open_slot;
use crate::theorem::*;
use crate::woven::*;
use crate::ConnId;
use quic::datagram::PathId;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::trs_lawful;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::tr;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_run::{val_of, val_run};
#[cfg(verus_keep_ghost)]
use quic::codes::MIN_INITIAL_DATAGRAM;
#[cfg(verus_keep_ghost)]
use quic::amp::AmpEv;
#[cfg(verus_keep_ghost)]
use quic::path::{expired, timed, SpecPath};

verus! {

// The statement's wait is recursive over all of the acts: each part of `path_failed` is a name of its own here, so that
// no lemma below unfolds it.

/// When the answer to the send of act `n` to `x` is waited for.
#[verifier::opaque]
pub closed spec fn wait_of(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, n: int) -> int {
    waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x)
}

/// No challenge sent to `x` after act `n` was answered, and the client did not go on using `x` from time `t`.
#[verifier::opaque]
pub closed spec fn quiet_after(h: Seq<Ev>, a: Seq<Act>, x: Addr, n: int, t: int) -> bool {
    forall|i: int| n < i < a.len() ==> !#[trigger] ask_met(h, a, i, x, true) && !came_from(h, a, i, x, t)
}

/// `x` was never validated, or act `n`'s was the challenge that shows the path carries 1200 bytes.
#[verifier::opaque]
pub closed spec fn unproven(h: Seq<Ev>, a: Seq<Act>, x: Addr, n: int) -> bool {
    !validated(h, a, x) || !carried_full(h, a, x) && ev_data(h[a[n]->Sent_at]).len() >= MIN_INITIAL_DATAGRAM
}

/// The send of act `n` is why the acts hold `x` failed, but for the time.
pub open spec fn failing(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, n: int) -> bool {
    &&& 0 <= n < a.len()
    &&& ask_met(h, a, n, x, false)
    &&& quiet_after(h, a, x, n, wait_of(h, cfg, l, a, x, n))
    &&& unproven(h, a, x, n)
}

#[verifier::spinoff_prover]
proof fn lemma_failed_gives(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr) -> (n: int)
    requires
        path_failed(h, cfg, l, a, x),
    ensures
        failing(h, cfg, l, a, x, n),
        wait_of(h, cfg, l, a, x, n) <= time_of(h, a),
{
    let n = choose|n: int| 0 <= n < a.len() && #[trigger] ask_met(h, a, n, x, false) && {
        let t = waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x);
        &&& t <= time_of(h, a)
        &&& forall|i: int| n < i < a.len() ==> !#[trigger] ask_met(h, a, i, x, true) && !came_from(h, a, i, x, t)
        &&& !validated(h, a, x) || !carried_full(h, a, x) && ev_data(h[a[n]->Sent_at]).len() >= MIN_INITIAL_DATAGRAM
    };
    assert(wait_of(h, cfg, l, a, x, n) == waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x)) by {
        reveal(wait_of);
    }
    lemma_quiet_of(h, a, x, n, wait_of(h, cfg, l, a, x, n));
    assert(unproven(h, a, x, n)) by {
        reveal(unproven);
    }
    // the ensures, one by one (rlimit: together they ran out on two seeds)
    assert(0 <= n < a.len() && ask_met(h, a, n, x, false));
    assert(failing(h, cfg, l, a, x, n));
    assert(wait_of(h, cfg, l, a, x, n) <= time_of(h, a));
    n
}

proof fn lemma_quiet_of(h: Seq<Ev>, a: Seq<Act>, x: Addr, n: int, t: int)
    requires
        forall|i: int| n < i < a.len() ==> !#[trigger] ask_met(h, a, i, x, true) && !came_from(h, a, i, x, t),
    ensures
        quiet_after(h, a, x, n, t),
{
    reveal(quiet_after);
}

proof fn lemma_failed_of(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, n: int)
    requires
        failing(h, cfg, l, a, x, n),
        wait_of(h, cfg, l, a, x, n) <= time_of(h, a),
    ensures
        path_failed(h, cfg, l, a, x),
{
    reveal(wait_of);
    reveal(quiet_after);
    reveal(unproven);
    assert(ask_met(h, a, n, x, false));
}

/// The wait reads the acts before the send alone.
proof fn lemma_wait_front(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, x: Addr, n: int)
    requires
        a.is_prefix_of(b),
        0 <= n < a.len(),
    ensures
        wait_of(h, cfg, l, a, x, n) == wait_of(h, cfg, l, b, x, n),
{
    assert(b[n] == a[n]);
    assert(b.take(n) =~= a.take(n));
    reveal(wait_of);
}

proof fn lemma_quiet_front(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, x: Addr, n: int, t: int)
    requires
        a.is_prefix_of(b),
        0 <= n < a.len(),
        quiet_after(h, b, x, n, t),
    ensures
        quiet_after(h, a, x, n, t),
{
    reveal(quiet_after);
    assert forall|i: int| n < i < a.len() implies !#[trigger] ask_met(h, a, i, x, true) && !came_from(h, a, i, x, t) by {
        assert(b[i] == a[i]);
        assert(b.take(i + 1) =~= a.take(i + 1));
        assert(b.take(i) =~= a.take(i));
        assert(i < b.len());
        assert(!ask_met(h, b, i, x, true));
        assert(!came_from(h, b, i, x, t));
        if ask_met(h, a, i, x, true) {
            let ps = a[i]->Sent_ps;
            let k = choose|k: int| 0 <= k < frames_of(0, x, ps).len() && ((#[trigger] frames_of(0, x, ps)[k]).f matches SpecFrame::PathChallenge(d)
                && taken_for(h, a, i, x, d) == true);
            let d = frames_of(0, x, ps)[k].f->PathChallenge_0;
            crate::counted::lemma_taken_grows(h, a, b, i, x, d);
            assert(ask_met(h, b, i, x, true));
        }
    }
}

proof fn lemma_unproven_front(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, x: Addr, n: int)
    requires
        a.is_prefix_of(b),
        crate::amps::no_drop(b),
        0 <= n < a.len(),
        unproven(h, b, x, n),
    ensures
        unproven(h, a, x, n),
{
    reveal(unproven);
    assert(b[n] == a[n]);
    if validated(h, a, x) {
        crate::paths_valid::lemma_validated_more(h, a, b, x);
    }
    if carried_full(h, a, x) {
        crate::met_road::lemma_carried_more(h, a, b, x);
    }
}

/// A send of the shorter list, unmet in the longer, was unmet in it: its data too.
proof fn lemma_ask_front(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, x: Addr, n: int) -> (d: Seq<u8>)
    requires
        a.is_prefix_of(b),
        0 <= n < a.len(),
        ask_met(h, b, n, x, false),
    ensures
        ask_met(h, a, n, x, false),
        asks_at(h, a, n, d, x),
        !taken_for(h, a, n, x, d),
{
    assert(b[n] == a[n]);
    let ps = a[n]->Sent_ps;
    let i = choose|i: int| 0 <= i < frames_of(0, x, ps).len() && ((#[trigger] frames_of(0, x, ps)[i]).f matches SpecFrame::PathChallenge(d)
        && taken_for(h, b, n, x, d) == false);
    let d = frames_of(0, x, ps)[i].f->PathChallenge_0;
    if taken_for(h, a, n, x, d) {
        crate::counted::lemma_taken_grows(h, a, b, n, x, d);
    }
    let j = crate::asked_from::lemma_frame_in(0, x, ps, i);
    assert(asks_at(h, a, n, d, x));
    d
}

/// A send of the shorter list does not fail the validation in the longer: the challenge out then is over by `now2`.
#[verifier::spinoff_prover]
proof fn lemma_due_old(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, x: Addr, v: SpecPath, now: u64, now2: u64, n: int)
    requires
        met_told(h, a, v, x),
        quic::path::path_ok(v),
        v.state is Validated ==> validated(h, a, x),
        waits_placed(h, cfg, l, a, v.amp_trace, x),
        forall|e: int| 0 <= e < v.amp_trace.len() ==> (#[trigger] v.amp_trace[e] matches AmpEv::Expired { now: w, .. } ==> w <= now),
        forall|e: int| 0 <= e < v.amp_trace.len() ==> (#[trigger] v.amp_trace[e] matches AmpEv::Started { now: w, .. } ==> w <= now),
        a.is_prefix_of(b),
        crate::amps::no_drop(b),
        time_of(h, a) == now,
        now <= now2,
        now2 < u64::MAX,
        !path_failed(h, cfg, l, a, x),
        !expired(v, now2),
        0 <= n < a.len(),
        failing(h, cfg, l, b, x, n),
        wait_of(h, cfg, l, b, x, n) <= now2,
    ensures
        false,
{
    let d = lemma_ask_front(h, a, b, x, n);
    lemma_wait_front(h, cfg, l, a, b, x, n);
    let t = wait_of(h, cfg, l, a, x, n);
    lemma_quiet_front(h, a, b, x, n, t);
    lemma_unproven_front(h, a, b, x, n);
    if t <= now {
        lemma_failed_of(h, cfg, l, a, x, n);
    }
    assert(t > now);
    lemma_waited_out(h, cfg, l, a, x, v, now, now2, n, d);
    assert(v.state is Validated && ev_data(h[a[n]->Sent_at]).len() < 1200);
    assert(a[n] == b[n]);
    assert(validated(h, b, x) && ev_data(h[b[n]->Sent_at]).len() < 1200) by {
        crate::paths_valid::lemma_validated_more(h, a, b, x);
    }
    assert(!unproven(h, b, x, n)) by {
        reveal(unproven);
    }
}

/// An unmet send whose wait goes on at `now`, the challenge out not over by `now2`, the wait over by it: it was too
/// short to show anything, of a path that is validated.
proof fn lemma_waited_out(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, v: SpecPath, now: u64, now2: u64, n: int, d: Seq<u8>)
    requires
        met_told(h, a, v, x),
        quic::path::path_ok(v),
        waits_placed(h, cfg, l, a, v.amp_trace, x),
        forall|e: int| 0 <= e < v.amp_trace.len() ==> (#[trigger] v.amp_trace[e] matches AmpEv::Expired { now: w, .. } ==> w <= now),
        forall|e: int| 0 <= e < v.amp_trace.len() ==> (#[trigger] v.amp_trace[e] matches AmpEv::Started { now: w, .. } ==> w <= now),
        now <= now2,
        now2 < u64::MAX,
        !expired(v, now2),
        asks_at(h, a, n, d, x),
        !taken_for(h, a, n, x, d),
        quiet_after(h, a, x, n, wait_of(h, cfg, l, a, x, n)),
        now < wait_of(h, cfg, l, a, x, n) <= now2,
    ensures
        v.state is Validated && ev_data(h[a[n]->Sent_at]).len() < 1200,
{
    assert forall|i: int| n < i < a.len() implies !#[trigger] ask_met(h, a, i, x, true) by {
        reveal(quiet_after);
    }
    assert(run_may(v.amp_trace) && asks_sent_to(h, a, x) == asked_pairs(v.amp_trace) && one_an_act(h, a, x)
        && answers_told(h, a, v.amp_trace, x)) by {
        reveal(met_told);
    }
    crate::met_waits::lemma_unmet_waits(h, cfg, l, a, v.amp_trace, x, n, d, now);
    assert(val_run(v.amp_trace) == val_of(v)) by {
        reveal(quic::api_spec::path_run::path_ran);
    }
    reveal(wait_of);
}

/// The acts went on from `a` to `b`, and the clock from `now` to `now2`, over which the challenge the path `v` to `x` waits
/// on was not over: what had not failed, has not. Every send of the new acts waits beyond `now2`.
#[verifier::spinoff_prover]
pub proof fn lemma_due_waited(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, x: Addr, v: SpecPath, now: u64, now2: u64)
    requires
        met_told(h, a, v, x),
        quic::path::path_ok(v),
        v.state is Validated ==> validated(h, a, x),
        waits_placed(h, cfg, l, a, v.amp_trace, x),
        forall|e: int| 0 <= e < v.amp_trace.len() ==> (#[trigger] v.amp_trace[e] matches AmpEv::Expired { now: w, .. } ==> w <= now),
        forall|e: int| 0 <= e < v.amp_trace.len() ==> (#[trigger] v.amp_trace[e] matches AmpEv::Started { now: w, .. } ==> w <= now),
        a.is_prefix_of(b),
        crate::amps::no_drop(b),
        time_of(h, a) == now,
        time_of(h, b) == now2,
        now <= now2,
        now2 < u64::MAX,
        !path_failed(h, cfg, l, a, x),
        !expired(v, now2),
        forall|n: int| a.len() <= n < b.len() && #[trigger] ask_met(h, b, n, x, false) ==> wait_of(h, cfg, l, b, x, n) > now2,
    ensures
        !path_failed(h, cfg, l, b, x),
{
    if path_failed(h, cfg, l, b, x) {
        let n = lemma_failed_gives(h, cfg, l, b, x);
        assert(n < a.len());
        lemma_due_old(h, cfg, l, a, b, x, v, now, now2, n);
    }
}

// =====================================================================================================================
// At a view
// =====================================================================================================================

/// What a view has of the path `ps` that an open connection is on, at `x`, for the lemmas above.
#[verifier::opaque]
pub open spec fn path_seen(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, v: SpecPath, x: Addr, now: u64) -> bool {
    &&& met_told(h, a, v, x)
    &&& quic::path::path_ok(v)
    &&& v.state is Validated ==> validated(h, a, x)
    &&& waits_placed(h, cfg, l, a, v.amp_trace, x)
    &&& forall|e: int| 0 <= e < v.amp_trace.len() ==> (#[trigger] v.amp_trace[e] matches AmpEv::Expired { now: w, .. } ==> w <= now)
    &&& forall|e: int| 0 <= e < v.amp_trace.len() ==> (#[trigger] v.amp_trace[e] matches AmpEv::Started { now: w, .. } ==> w <= now)
    &&& time_of(h, a) == now
    &&& now < u64::MAX
}

/// The path a connection is on, at a view.
pub open spec fn on_path(run: Seq<SpecServer>, k: int, c: ConnId) -> SpecPath {
    let ps = run[k].slots[c].q.h3s.conn.paths.paths;
    ps.path(ps.active_spec())
}

/// An open connection at a view has its slot, and the path it is on, with what the acts have of it.
#[verifier::spinoff_prover]
proof fn lemma_slot_path(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m <= units.len(),
        open_one(run, units, m, c),
    ensures
        led_of(run, units, m).0.who.contains_key(c),
        run[m].slots.contains_key(c),
        ({
            let ps = run[m].slots[c].q.h3s.conn.paths.paths;
            let v = on_path(run, m, c);
            &&& ps.wf() && ps.has(ps.active_spec())
            &&& run[m].slots[c].addrs.contains_key(ps.active_spec())
            &&& met_told(h, acts_of(run, units, m, c, m), v, road(run[m], c))
            &&& quic::path::path_ok(v)
            &&& tr(ps, ps.active_spec()) == v.amp_trace
        }),
{
    assert(led_of(run, units, m).0.who.contains_key(c)) by {
        reveal(open_one);
    }
    assert(run[m].slots.contains_key(c)) by {
        crate::wrote::lemma_led_heard(h, cfg, run, units, m);
        reveal(world_ok);
        assert(led_of(run, units, m).0.who.dom().contains(c));
    }
    crate::met_views::lemma_table_upto(h, cfg, run, units, m);
    assert(crate::met_views::told_view(h, run, units, m, c));
    lemma_told_path(h, acts_of(run, units, m, c, m), run[m].slots[c].q.h3s.conn.paths.paths, run[m].slots[c].addrs);
}

/// A table told by the acts has the active path as they have it.
proof fn lemma_told_path(h: Seq<Ev>, a: Seq<Act>, ps: quic::path::Paths, addrs: Map<PathId, Addr>)
    requires
        crate::met_table::table_told(h, a, ps, addrs),
    ensures
        ({
            let v = ps.path(ps.active_spec());
            &&& ps.wf() && ps.has(ps.active_spec())
            &&& addrs.contains_key(ps.active_spec())
            &&& met_told(h, a, v, addrs[ps.active_spec()])
            &&& quic::path::path_ok(v)
            &&& tr(ps, ps.active_spec()) == v.amp_trace
        }),
{
    reveal(crate::met_table::table_told);
    let p = ps.active_spec();
    ps.lemma_wf();
    assert(ps.has(p) && ps.ever(p));
    ps.lemma_val(p);
}

/// Every view of an open connection has all of that.
#[verifier::spinoff_prover]
proof fn lemma_path_seen(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m <= units.len(),
        open_one(run, units, m, c),
        waits_at(h, cfg, ls, run, units, m, c),
    ensures
        path_seen(h, cfg, ls[led_of(run, units, m).0.who[c]], acts_of(run, units, m, c, m), on_path(run, m, c), road(run[m], c),
            run[m].last_now),
{
    hide(server_ok_run);
    let w = led_of(run, units, m).0;
    let j = w.who[c];
    let a = acts_of(run, units, m, c, m);
    let ps = run[m].slots[c].q.h3s.conn.paths.paths;
    let p = ps.active_spec();
    let v = on_path(run, m, c);
    let x = road(run[m], c);
    lemma_slot_path(h, cfg, run, units, m, c);
    crate::road_upto::lemma_seen_time(h, cfg, run, units, m, c);
    assert(time_of(h, a) == run[m].last_now) by {
        reveal(acts_of);
    }
    crate::master_proof::lemma_clock_low(h, cfg, run, units, m);
    assert(waits_placed(h, cfg, ls[j], a, v.amp_trace, x)) by {
        reveal(waits_at);
        reveal(crate::met_waits_table::waits_table);
    }
    assert(v.state is Validated ==> validated(h, a, x)) by {
        if v.state is Validated {
            lemma_path_valid_at(h, cfg, run, units, m, c);
        }
    }
    lemma_path_clocks(h, cfg, run, units, m, c, p);
    reveal(path_seen);
}

proof fn lemma_state_in(v: SpecPath)
    requires
        quic::path::path_ok(v),
        v.state is Validated,
    ensures
        quic::amp::validated_in(v.amp_trace),
{
}

/// A validated path has its address validated by the acts.
proof fn lemma_path_valid_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m <= units.len(),
        open_one(run, units, m, c),
        on_path(run, m, c).state is Validated,
    ensures
        validated(h, acts_of(run, units, m, c, m), road(run[m], c)),
{
    lemma_slot_path(h, cfg, run, units, m, c);
    let ps = run[m].slots[c].q.h3s.conn.paths.paths;
    let p = ps.active_spec();
    lemma_state_in(on_path(run, m, c));
    assert(crate::paths_valid::path_told(run[m], c, road(run[m], c))) by {
        assert(run[m].slots[c].addrs.contains_key(p));
    }
    crate::paths_valid::lemma_told_valid(h, cfg, run, units, m, c, road(run[m], c));
    assert(acts_of(run, units, m, c, m) == whole_of(run, units, m)[led_of(run, units, m).0.who[c]]) by {
        reveal(acts_of);
    }
}

/// No validation of its history was abandoned or started after the view's clock.
#[verifier::spinoff_prover]
proof fn lemma_path_clocks(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, p: PathId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m <= units.len(),
        open_one(run, units, m, c),
    ensures
        ({
            let t = tr(run[m].slots[c].q.h3s.conn.paths.paths, p);
            &&& forall|e: int| 0 <= e < t.len() ==> (#[trigger] t[e] matches AmpEv::Expired { now: w, .. } ==> w <= run[m].last_now)
            &&& forall|e: int| 0 <= e < t.len() ==> (#[trigger] t[e] matches AmpEv::Started { now: w, .. } ==> w <= run[m].last_now)
        }),
{
    hide(server_ok_run);
    let w = led_of(run, units, m).0;
    let q = run[m].slots[c].q.h3s.conn;
    crate::home_pto::lemma_view_in(h, cfg, run, units, m);
    assert(w.who.contains_key(c) && q.v_phase_spec() is Open) by {
        reveal(open_one);
    }
    assert(q.now <= run[m].last_now) by {
        assert(crate::recs::conn_rec(run[m].hist, w.ls[w.who[c]].acts, q, run[m].slots[c].addrs, run[m].last_now));
        reveal(crate::recs::conn_rec);
    }
    crate::amps::lemma_amps_upto(h, cfg, run, units, m);
    assert(crate::amps::slot_amp(h, run[m], w, c)) by {
        reveal(crate::amps::amps_told);
    }
    assert(crate::amps::expired_by(q)) by {
        reveal(crate::amps::amp_told);
    }
    let t = tr(q.paths.paths, p);
    assert forall|e: int| 0 <= e < t.len() implies (#[trigger] t[e] matches AmpEv::Expired { now: n, .. } ==> n <= run[m].last_now) by {
        assert(t[e] is Expired ==> t[e]->Expired_now <= q.now);
    }
    assert forall|e: int| 0 <= e < t.len() implies (#[trigger] t[e] matches AmpEv::Started { now: n, .. } ==> n <= run[m].last_now) by {
        assert(t[e] is Started ==> t[e]->Started_now <= q.now);
    }
}

proof fn lemma_usable_seen(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, v: SpecPath, x: Addr, now: u64)
    requires
        path_seen(h, cfg, l, a, v, x, now),
        quic::path::usable(v),
        !expired(v, now),
        live_of(h, cfg, l, a, v, x),
    ensures
        !path_failed(h, cfg, l, a, x),
{
    reveal(path_seen);
    reveal(live_of);
    lemma_state_in(v);
    assert(v.amp_trace.len() > 0);
    crate::met_paths::lemma_usable_unfailed(h, cfg, l, a, v, x, now);
}

proof fn lemma_lives_live(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        lives_at(h, cfg, ls, run, units, m, c),
    ensures
        live_told(h, cfg, ls[led_of(run, units, m).0.who[c]], acts_of(run, units, m, c, m), run[m].slots[c].q.h3s.conn.paths.paths,
            run[m].slots[c].addrs),
{
    reveal(lives_at);
    reveal(crate::chal_still::told_at);
}

/// `due_at`, from the acts' word for the path or the time's.
pub(crate) proof fn lemma_due_intro(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        !path_failed(h, cfg, ls[led_of(run, units, m).0.who[c]], whole_of(run, units, m)[led_of(run, units, m).0.who[c]], road(run[m], c))
            || expired(on_path(run, m, c), run[m].last_now),
    ensures
        due_at(h, cfg, ls, run, units, m, c),
{
    reveal(due_at);
}

/// On a usable path the statement holds with nothing more: its send that is live, if it times a challenge, waits on.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_due_usable(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m <= units.len(),
        open_one(run, units, m, c),
        waits_at(h, cfg, ls, run, units, m, c),
        lives_at(h, cfg, ls, run, units, m, c),
        quic::path::usable(on_path(run, m, c)),
    ensures
        due_at(h, cfg, ls, run, units, m, c),
{
    if !expired(on_path(run, m, c), run[m].last_now) {
        let j = led_of(run, units, m).0.who[c];
        let a = acts_of(run, units, m, c, m);
        lemma_path_seen(h, cfg, ls, run, units, m, c);
        lemma_slot_path(h, cfg, run, units, m, c);
        let ps = run[m].slots[c].q.h3s.conn.paths.paths;
        let addrs = run[m].slots[c].addrs;
        lemma_lives_live(h, cfg, ls, run, units, m, c);
        lemma_told_live(h, cfg, ls[j], a, ps, addrs);
        lemma_usable_seen(h, cfg, ls[j], a, on_path(run, m, c), road(run[m], c), run[m].last_now);
        assert(a == whole_of(run, units, m)[j]) by {
            reveal(acts_of);
        }
    }
    lemma_due_intro(h, cfg, ls, run, units, m, c);
}

/// The challenge that the path `v` to `x` times, if it times one, has its live send.
#[verifier::opaque]
pub open spec fn live_of(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, v: SpecPath, x: Addr) -> bool {
    timed(v) ==> exists|n: int, t: int| #[trigger] crate::chal_live::live_at(h, cfg, l, a, n, x, (v.challenge->0).0@, t)
        && quic::path::expiry(v) == crate::chal_still::clock(t)
}

/// The active path's, as `live_told` says.
proof fn lemma_told_live(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ps: quic::path::Paths, addrs: Map<PathId, Addr>)
    requires
        live_told(h, cfg, l, a, ps, addrs),
        ps.has(ps.active_spec()),
        addrs.contains_key(ps.active_spec()),
    ensures
        live_of(h, cfg, l, a, ps.path(ps.active_spec()), addrs[ps.active_spec()]),
{
    let p = ps.active_spec();
    if timed(ps.path(p)) {
        assert(send_live(h, cfg, l, a, ps, p, addrs[p])) by {
            reveal(live_told);
        }
        reveal(send_live);
    }
    reveal(live_of);
}

// =====================================================================================================================
// At the next view, by the kind of unit
// =====================================================================================================================

/// A history that asked nothing sent no challenge.
proof fn lemma_none_asked(t: Seq<AmpEv>)
    requires
        forall|i: int| 0 <= i < t.len() ==> !((#[trigger] t[i]) is Asked),
    ensures
        asked_pairs(t) == Seq::<(Seq<u8>, bool)>::empty(),
    decreases t.len(),
{
    if t.len() > 0 {
        let u = t.drop_last();
        assert forall|i: int| 0 <= i < u.len() implies !((#[trigger] u[i]) is Asked) by {
            assert(u[i] == t[i]);
        }
        lemma_none_asked(u);
        assert(t.last() == t[t.len() - 1]);
        assert(asked_pairs(t) =~= asked_pairs(u));
    }
}

/// So of the path it is the history of, the acts hold none failed.
proof fn lemma_unasked_unfailed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, v: SpecPath, x: Addr)
    requires
        met_told(h, a, v, x),
        forall|i: int| 0 <= i < v.amp_trace.len() ==> !((#[trigger] v.amp_trace[i]) is Asked),
    ensures
        !path_failed(h, cfg, l, a, x),
{
    if path_failed(h, cfg, l, a, x) {
        let n = lemma_failed_gives(h, cfg, l, a, x);
        let d = lemma_ask_front(h, a, a, x, n);
        assert(one_an_act(h, a, x) && asks_sent_to(h, a, x) == asked_pairs(v.amp_trace)) by {
            reveal(met_told);
        }
        lemma_none_asked(v.amp_trace);
        let k = crate::met_paths::lemma_place(h, a, x, n, d);
        crate::met_paths::lemma_sends_order(h, a, x, n + 1, a.len() as int);
        assert(a.take(a.len() as int) =~= a);
    }
}

/// A connection born in the unit has sent no challenge.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_due_born(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        !led_of(run, units, m).0.who.contains_key(c),
        open_one(run, units, m + 1, c),
    ensures
        due_at(h, cfg, ls, run, units, m + 1, c),
{
    assert(led_of(run, units, m + 1).0.who.contains_key(c)) by {
        reveal(open_one);
    }
    crate::chal_run::lemma_chal_born(h, cfg, run, units, m, c);
    lemma_slot_path(h, cfg, run, units, m + 1, c);
    let ps = run[m + 1].slots[c].q.h3s.conn.paths.paths;
    let p = ps.active_spec();
    let v = on_path(run, m + 1, c);
    assert forall|i: int| 0 <= i < v.amp_trace.len() implies !((#[trigger] v.amp_trace[i]) is Asked) by {
        ps.lemma_wf();
        assert(ps.ever(p));
        assert(tr(ps, p)[i] == v.amp_trace[i]);
    }
    let j = led_of(run, units, m + 1).0.who[c];
    let a = acts_of(run, units, m + 1, c, m + 1);
    lemma_unasked_unfailed(h, cfg, ls[j], a, v, road(run[m + 1], c));
    assert(a == whole_of(run, units, m + 1)[j]) by {
        reveal(acts_of);
    }
    lemma_due_intro(h, cfg, ls, run, units, m + 1, c);
}

/// Acts that add no send to settled ones keep them settled, while the path's time is not over.
#[verifier::spinoff_prover]
proof fn lemma_kept_acts(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, x: Addr, v: SpecPath, now: u64, now2: u64)
    requires
        path_seen(h, cfg, l, a, v, x, now),
        !path_failed(h, cfg, l, a, x),
        a.is_prefix_of(b),
        crate::amps::no_drop(b),
        forall|k: int| a.len() <= k < b.len() ==> !((#[trigger] b[k]) is Sent),
        time_of(h, b) == now2,
        now <= now2,
        now2 < u64::MAX,
        !expired(v, now2),
    ensures
        !path_failed(h, cfg, l, b, x),
{
    assert forall|n: int| a.len() <= n < b.len() && #[trigger] ask_met(h, b, n, x, false) implies wait_of(h, cfg, l, b, x, n) > now2 by {
        assert(!(b[n] is Sent));
    }
    reveal(path_seen);
    lemma_due_waited(h, cfg, l, a, b, x, v, now, now2);
}

/// The clock of a view's acts, and what a unit that is no transmit adds to them.
#[verifier::spinoff_prover]
proof fn lemma_unit_added(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        !(units[m] is Transmit),
        open_one(run, units, m, c),
        open_one(run, units, m + 1, c),
        waits_at(h, cfg, ls, run, units, m + 1, c),
    ensures
        ({
            let j = led_of(run, units, m).0.who[c];
            let (a, b) = (whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j]);
            &&& led_of(run, units, m + 1).0.who[c] == j
            &&& a == acts_of(run, units, m, c, m)
            &&& a.is_prefix_of(b)
            &&& crate::amps::no_drop(b)
            &&& forall|k: int| a.len() <= k < b.len() ==> !((#[trigger] b[k]) is Sent)
            &&& time_of(h, b) == run[m + 1].last_now
            &&& run[m].last_now <= run[m + 1].last_now < u64::MAX
        }),
{
    hide(server_ok_run);
    crate::chal_live_run::lemma_both(h, cfg, run, units, m, c);
    lemma_path_seen(h, cfg, ls, run, units, m + 1, c);
    crate::met_units::lemma_unit_sends(h, cfg, run, units, m, c);
    let j = led_of(run, units, m).0.who[c];
    assert(acts_of(run, units, m + 1, c, m + 1) == acts_of(run, units, m, c, m + 1)) by {
        reveal(acts_of);
    }
    assert(acts_of(run, units, m, c, m) == whole_of(run, units, m)[j] && acts_of(run, units, m + 1, c, m + 1) == whole_of(run, units, m + 1)[j]) by {
        reveal(acts_of);
    }
    crate::chal_live_run::lemma_unit_is(h, cfg, run, units, m);
    crate::recs::lemma_now_on(run[m], units[m], run[m + 1]);
    reveal(path_seen);
}

/// No transmit, the path kept and its time not over: what was settled stays so.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_due_kept(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        !(units[m] is Transmit),
        open_one(run, units, m, c),
        open_one(run, units, m + 1, c),
        waits_at(h, cfg, ls, run, units, m, c),
        waits_at(h, cfg, ls, run, units, m + 1, c),
        due_at(h, cfg, ls, run, units, m, c),
        road(run[m + 1], c) == road(run[m], c),
        !expired(on_path(run, m, c), run[m + 1].last_now),
    ensures
        due_at(h, cfg, ls, run, units, m + 1, c),
{
    hide(server_ok_run);
    lemma_unit_added(h, cfg, ls, run, units, m, c);
    lemma_path_seen(h, cfg, ls, run, units, m, c);
    let j = led_of(run, units, m).0.who[c];
    let (a, b) = (whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j]);
    let x = road(run[m], c);
    let v = on_path(run, m, c);
    assert(!path_failed(h, cfg, ls[j], a, x)) by {
        reveal(due_at);
    }
    lemma_kept_acts(h, cfg, ls[j], a, b, x, v, run[m].last_now, run[m + 1].last_now);
    lemma_due_intro(h, cfg, ls, run, units, m + 1, c);
}

/// No transmit and the active path's id kept: so is its address, and what was settled stays so unless the time of the path as it
/// was is over while that of the path as it is is not.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_due_active(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        !(units[m] is Transmit),
        open_one(run, units, m, c),
        open_one(run, units, m + 1, c),
        waits_at(h, cfg, ls, run, units, m, c),
        waits_at(h, cfg, ls, run, units, m + 1, c),
        due_at(h, cfg, ls, run, units, m, c),
        run[m + 1].slots[c].q.h3s.conn.paths.paths.active_spec() == run[m].slots[c].q.h3s.conn.paths.paths.active_spec(),
        expired(on_path(run, m + 1, c), run[m + 1].last_now) || !expired(on_path(run, m, c), run[m + 1].last_now),
    ensures
        due_at(h, cfg, ls, run, units, m + 1, c),
{
    hide(server_ok_run);
    if expired(on_path(run, m + 1, c), run[m + 1].last_now) {
        lemma_due_intro(h, cfg, ls, run, units, m + 1, c);
    } else {
        lemma_road_same(h, cfg, run, units, m, c);
        lemma_due_kept(h, cfg, ls, run, units, m, c);
    }
}

/// Of an open connection at a view: its active path has an address.
#[verifier::spinoff_prover]
proof fn lemma_view_open(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m <= units.len(),
        open_one(run, units, m, c),
    ensures
        run[m].slots.contains_key(c),
        open_slot(run[m], c),
        run[m].slots[c].addrs.contains_key(run[m].slots[c].q.h3s.conn.paths.paths.active_spec()),
{
    hide(server_ok_run);
    lemma_slot_path(h, cfg, run, units, m, c);
    assert(open_slot(run[m], c)) by {
        reveal(open_slot);
        reveal(open_one);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_road_same(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        !(units[m] is Transmit),
        open_one(run, units, m, c),
        open_one(run, units, m + 1, c),
        run[m + 1].slots[c].q.h3s.conn.paths.paths.active_spec() == run[m].slots[c].q.h3s.conn.paths.paths.active_spec(),
    ensures
        road(run[m + 1], c) == road(run[m], c),
{
    lemma_view_open(h, cfg, run, units, m, c);
    lemma_view_open(h, cfg, run, units, m + 1, c);
    crate::met_views::lemma_addrs_grew(h, cfg, run, units, m, c);
}

/// Such a unit that is for another slot, or for none, leaves this one.
#[verifier::spinoff_prover]
proof fn lemma_other_slot(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_step(old, u, new),
        old.slots.contains_key(c),
        u is Observe || u is Deferred || u is Dropped || (u matches Unit::Slot { c: d } && d != c) || (u matches Unit::Part { c: d, .. } && d != c)
            || (u matches Unit::Told { c: d, .. } && d != c),
    ensures
        new.slots[c] == old.slots[c],
{
}

#[verifier::spinoff_prover]
proof fn lemma_part_paths(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_step(old, u, new),
        crate::road_held::holds_active(old.slots[c].q),
        u matches Unit::Part { c: d, .. } && d == c,
    ensures
        new.slots[c].q.h3s.conn.paths.paths == old.slots[c].q.h3s.conn.paths.paths,
{
    let (end, now) = (u->Part_end, u->Part_now);
    crate::road_held::lemma_part_active(old.slots[c].q, end, now, new.slots[c].q);
}

#[verifier::spinoff_prover]
proof fn lemma_told_paths(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_step(old, u, new),
        crate::road_held::holds_active(old.slots[c].q),
        u matches Unit::Told { c: d, .. } && d == c,
    ensures
        new.slots[c].q.h3s.conn.paths.paths == old.slots[c].q.h3s.conn.paths.paths,
{
    let (dg, now) = (u->Told_d, u->Told_now);
    crate::road_units::lemma_told_active(old.slots[c].q, dg, now, new.slots[c].q);
}

/// The units that are the shell's own, or an observation, leave the connection's paths.
#[verifier::spinoff_prover]
proof fn lemma_quiet_paths(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        units[m] is Observe || units[m] is Slot || units[m] is Part || units[m] is Deferred || units[m] is Dropped || units[m] is Told,
        open_one(run, units, m, c),
        open_one(run, units, m + 1, c),
    ensures
        run[m + 1].slots[c].q.h3s.conn.paths.paths == run[m].slots[c].q.h3s.conn.paths.paths,
{
    crate::chal_live_run::lemma_both(h, cfg, run, units, m, c);
    lemma_view_holds(h, cfg, run, units, m, c);
    match units[m] {
        Unit::Slot { c: d } => {
            if d == c {
                lemma_slot_paths(h, cfg, run, units, m, c);
            } else {
                lemma_other_slot(run[m], units[m], run[m + 1], c);
            }
        },
        Unit::Part { c: d, end, now } => {
            if d == c {
                lemma_part_paths(run[m], units[m], run[m + 1], c);
            } else {
                lemma_other_slot(run[m], units[m], run[m + 1], c);
            }
        },
        Unit::Told { c: d, d: dg, from, now } => {
            if d == c {
                lemma_told_paths(run[m], units[m], run[m + 1], c);
            } else {
                lemma_other_slot(run[m], units[m], run[m + 1], c);
            }
        },
        _ => {
            lemma_other_slot(run[m], units[m], run[m + 1], c);
        },
    }
}

#[verifier::spinoff_prover]
proof fn lemma_view_holds(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        run[m].slots.contains_key(c),
    ensures
        crate::road_held::holds_active(run[m].slots[c].q),
        unit_step(run[m], units[m], run[m + 1]),
{
    crate::road_held::lemma_hold_upto(h, cfg, run, units, m);
    assert(crate::road_held::holds_active(run[m].slots[c].q)) by {
        reveal(crate::road_held::all_hold);
    }
    crate::gone::lemma_unit_of(h, cfg, run, units, m);
}

#[verifier::spinoff_prover]
proof fn lemma_slot_paths(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        units[m] == (Unit::Slot { c }),
        open_one(run, units, m + 1, c),
        run[m].slots.contains_key(c),
        crate::road_held::holds_active(run[m].slots[c].q),
    ensures
        run[m + 1].slots[c].q.h3s.conn.paths.paths == run[m].slots[c].q.h3s.conn.paths.paths,
{
    hide(server_ok_run);
    crate::road_units::lemma_slot_stays(h, cfg, run, units, m, c);
    crate::road_held::lemma_moved_active(run[m].slots[c].q, run[m + 1].slots[c].q);
}

/// ... so what was settled stays so.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_due_quiet(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        units[m] is Observe || units[m] is Slot || units[m] is Part || units[m] is Deferred || units[m] is Dropped || units[m] is Told,
        open_one(run, units, m, c),
        open_one(run, units, m + 1, c),
        waits_at(h, cfg, ls, run, units, m, c),
        waits_at(h, cfg, ls, run, units, m + 1, c),
        due_at(h, cfg, ls, run, units, m, c),
    ensures
        due_at(h, cfg, ls, run, units, m + 1, c),
{
    hide(server_ok_run);
    lemma_quiet_paths(h, cfg, run, units, m, c);
    let p = run[m].slots[c].q.h3s.conn.paths.paths.active_spec();
    assert(on_path(run, m + 1, c) == on_path(run, m, c));
    lemma_due_active(h, cfg, ls, run, units, m, c);
}

/// What a timeout does to the active path of a connection it leaves open (`v_timed_out`): one whose time was over gives way
/// to one that can be used, and it gives way only then.
#[verifier::spinoff_prover]
proof fn lemma_timer_conn(q: quictls::api_spec::qs_view::SpecQuicServer, now: u64, rand: Seq<u8>, q2: quictls::api_spec::qs_view::SpecQuicServer,
    ev: Seq<quic::h3s_event::AppEvent>)
    requires
        quictls::api_spec::qs_step::timeout_step(q, now, rand, q2, ev),
        q2.h3s.conn.v_phase_spec() is Open,
        q.h3s.conn.v_now_spec() <= now,
    ensures
        ({
            let (a, b) = (q.h3s.conn.paths.paths, q2.h3s.conn.paths.paths);
            &&& expired(a.path(a.active_spec()), now) ==> quic::path::usable(b.path(b.active_spec()))
            &&& b.active_spec() != a.active_spec() ==> expired(a.path(a.active_spec()), now)
        }),
{
    reveal(quictls::api_spec::qs_step::timeout_step);
    reveal(quic::api_spec::h3s_compose::h3s_step_on_timeout);
    let m = choose|m: quic::api_spec::h3s_view::SpecH3Server| #[trigger] quic::api_spec::conn_step::conn_step_on_timeout(q.h3s.conn, m.conn, now, rand)
        && quic::api_spec::h3s_compose::h3s_conn_only(q.h3s, m) && quic::api_spec::h3s_compose::h3s_step_pump(m, q2.h3s, Seq::empty(), ev);
    let (a, b, c) = (q.h3s.conn, m.conn, q2.h3s.conn);
    assert(c.paths.paths == b.paths.paths && c.v_phase_spec() == b.v_phase_spec()) by {
        reveal(quic::api_spec::h3s_compose::h3s_step_pump);
    }
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_timed_out(b, a, now);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_now_spec(a);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_now_spec(b);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(b);
}

/// The connection's clock is not ahead of the view's.
#[verifier::spinoff_prover]
proof fn lemma_view_now(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m <= units.len(),
        open_one(run, units, m, c),
    ensures
        run[m].slots[c].q.h3s.conn.v_now_spec() <= run[m].last_now,
{
    hide(server_ok_run);
    let w = led_of(run, units, m).0;
    let q = run[m].slots[c].q.h3s.conn;
    crate::home_pto::lemma_view_in(h, cfg, run, units, m);
    assert(w.who.contains_key(c) && q.v_phase_spec() is Open) by {
        reveal(open_one);
    }
    assert(q.now <= run[m].last_now) by {
        assert(crate::recs::conn_rec(run[m].hist, w.ls[w.who[c]].acts, q, run[m].slots[c].addrs, run[m].last_now));
        reveal(crate::recs::conn_rec);
    }
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_now_spec(q);
}

/// A timer's unit of the connection, on the two views.
#[verifier::spinoff_prover]
proof fn lemma_timed_views(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_step(old, u, new),
        u is Timer,
        old.slots.contains_key(c) && new.slots.contains_key(c),
        new.slots[c] != old.slots[c],
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        old.slots[c].q.h3s.conn.v_now_spec() <= u->Timer_now,
    ensures
        ({
            let (a, b) = (old.slots[c].q.h3s.conn.paths.paths, new.slots[c].q.h3s.conn.paths.paths);
            &&& expired(a.path(a.active_spec()), u->Timer_now) ==> quic::path::usable(b.path(b.active_spec()))
            &&& b.active_spec() != a.active_spec() ==> expired(a.path(a.active_spec()), u->Timer_now)
        }),
{
    let (now, rnd) = (u->Timer_now, u->Timer_rnd);
    let (d, ev) = choose|d: ConnId, ev: Seq<quic::h3s_event::AppEvent>| old.timers.contains_key(d) && old.timers[d] <= now && old.slots.contains_key(d)
        && new.slots.contains_key(d) && #[trigger] quictls::api_spec::qs_step::timeout_step(old.slots[d].q, now, rnd.conn, new.slots[d].q, ev)
        && units_frame(old, new, Some(d)) && new.hist == old.hist && new.route == old.route
        && new.slots[d].started == old.slots[d].started && new.slots[d].addrs == old.slots[d].addrs;
    assert(d == c);
    lemma_timer_conn(old.slots[c].q, now, rnd.conn, new.slots[c].q, ev);
}

/// A timer's unit: a path whose time was over gives way to one that can be used.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_due_timer(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        units[m] is Timer,
        open_one(run, units, m, c),
        open_one(run, units, m + 1, c),
        waits_at(h, cfg, ls, run, units, m, c),
        waits_at(h, cfg, ls, run, units, m + 1, c),
        lives_at(h, cfg, ls, run, units, m + 1, c),
        due_at(h, cfg, ls, run, units, m, c),
    ensures
        due_at(h, cfg, ls, run, units, m + 1, c),
{
    crate::chal_live_run::lemma_both(h, cfg, run, units, m, c);
    lemma_view_holds(h, cfg, run, units, m, c);
    lemma_view_now(h, cfg, run, units, m, c);
    lemma_view_open(h, cfg, run, units, m + 1, c);
    lemma_timer_clock(h, cfg, run, units, m);
    let (old, new) = (run[m], run[m + 1]);
    if new.slots[c] == old.slots[c] {
        assert(on_path(run, m + 1, c) == on_path(run, m, c));
        lemma_due_active(h, cfg, ls, run, units, m, c);
    } else {
        assert(new.slots[c].q.h3s.conn.v_phase_spec() is Open) by {
            reveal(open_slot);
        }
        lemma_timed_views(old, units[m], new, c);
        if quic::path::usable(on_path(run, m + 1, c)) {
            lemma_due_usable(h, cfg, ls, run, units, m + 1, c);
        } else {
            assert(!expired(on_path(run, m, c), new.last_now));
            lemma_due_active(h, cfg, ls, run, units, m, c);
        }
    }
}

proof fn lemma_timer_clock(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        units[m] is Timer,
    ensures
        units[m]->Timer_now == run[m].last_now,
        run[m + 1].last_now == run[m].last_now,
{
    crate::gone::lemma_unit_of(h, cfg, run, units, m);
}

/// A datagram's unit, delivered or from the backlog, that is the connection's and changes its slot has its timers served: no
/// validation on its paths is over.
#[verifier::spinoff_prover]
proof fn lemma_heard_served(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        units[m] is Datagram || units[m] is Pump,
        hears(run[m], units[m], run[m + 1], c),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        run[m + 1].slots[c] != run[m].slots[c],
        trs_lawful(run[m].slots[c].q.h3s.conn),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        !expired(on_path(run, m, c), run[m].last_now),
{
    let now = run[m].last_now;
    if units[m] is Datagram {
        let (d, from, t, rnd) = (units[m]->Datagram_d, units[m]->Datagram_from, units[m]->Datagram_now, units[m]->Datagram_rnd);
        assert(quic::api_spec::conn_api::route_spec(run[m].route, d) == quic::route::SpecRoute::Existing(c)) by {
            reveal(crate::home_unit::hears);
        }
        crate::chal_still::lemma_served_datagram(h, cfg, run, units, m, c, d, from, t, rnd);
    } else {
        crate::chal_still::lemma_served_pump(h, cfg, run, units, m, c);
    }
    crate::master_proof::lemma_clock_low(h, cfg, run, units, m);
    let q = run[m].slots[c].q;
    crate::settled_run::lemma_later_unexpired(q, now);
    assert(q.h3s.conn.paths.paths.wf()) by {
        reveal(trs_lawful);
    }
    q.h3s.conn.paths.paths.lemma_wf();
}

/// A datagram's unit, delivered or from the backlog, that leaves the connection on its path, or on one that can be used.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_due_dgram(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        units[m] is Datagram || units[m] is Pump,
        open_one(run, units, m, c),
        open_one(run, units, m + 1, c),
        waits_at(h, cfg, ls, run, units, m, c),
        waits_at(h, cfg, ls, run, units, m + 1, c),
        lives_at(h, cfg, ls, run, units, m, c),
        lives_at(h, cfg, ls, run, units, m + 1, c),
        due_at(h, cfg, ls, run, units, m, c),
        run[m + 1].slots[c].q.h3s.conn.paths.paths.active_spec() == run[m].slots[c].q.h3s.conn.paths.paths.active_spec()
            || quic::path::usable(on_path(run, m + 1, c)),
    ensures
        due_at(h, cfg, ls, run, units, m + 1, c),
{
    crate::chal_live_run::lemma_both(h, cfg, run, units, m, c);
    if quic::path::usable(on_path(run, m + 1, c)) {
        lemma_due_usable(h, cfg, ls, run, units, m + 1, c);
        return;
    }
    lemma_view_holds(h, cfg, run, units, m, c);
    lemma_view_open(h, cfg, run, units, m, c);
    lemma_view_open(h, cfg, run, units, m + 1, c);
    lemma_dgram_clock(h, cfg, run, units, m);
    let (old, u, new) = (run[m], units[m], run[m + 1]);
    if !hears(old, u, new, c) {
        crate::chal_live_run::lemma_unit_is(h, cfg, run, units, m);
        crate::road_joined::lemma_unheard_paths(old, u, new, c);
        assert(on_path(run, m + 1, c) == on_path(run, m, c));
    } else if new.slots[c] == old.slots[c] {
        assert(on_path(run, m + 1, c) == on_path(run, m, c));
    } else {
        assert(trs_lawful(old.slots[c].q.h3s.conn)) by {
            reveal(lives_at);
        }
        assert(old.slots[c].q.h3s.conn.v_phase_spec() is Open) by {
            reveal(open_slot);
        }
        lemma_heard_served(h, cfg, run, units, m, c);
    }
    lemma_due_active(h, cfg, ls, run, units, m, c);
}

proof fn lemma_dgram_clock(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        units[m] is Datagram || units[m] is Pump,
    ensures
        run[m + 1].last_now == run[m].last_now,
{
    crate::gone::lemma_unit_of(h, cfg, run, units, m);
}

/// A transmit of the connection's own puts its sends and recovery's steps after acts that were settled on its path.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_due_own(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, now: u64)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= m < units.len(),
        units[m] == (Unit::Transmit { slot: c, now }),
        open_one(run, units, m, c),
        open_one(run, units, m + 1, c),
        sends_settled_at(h, cfg, ls, run, units, m),
        rtts_at(h, cfg, ls, run, units, m, c),
        road_view(h, cfg, ls, run, units, m, c),
        chals_at(h, cfg, ls, run, units, m, c),
        lives_at(h, cfg, ls, run, units, m, c),
    ensures
        due_at(h, cfg, ls, run, units, m + 1, c),
{
    hide(server_ok_run);
    crate::chal_live_run::lemma_both(h, cfg, run, units, m, c);
    let j = led_of(run, units, m).0.who[c];
    let (old, new) = (run[m], run[m + 1]);
    let (chain, paths, xs) = crate::settled_waits::lemma_own_sent(h, cfg, ls, run, units, m, c, now);
    let b = whole_of(run, units, m)[j];
    let z = acts_of(run, units, m + 1, c, m + 1);
    lemma_own_went(h, cfg, ls[j], b, old, c, now, new, chain, paths, xs);
    lemma_own_road(h, cfg, ls, run, units, m, c, now);
    assert(sent_ok(old, c, now, new)) by {
        lemma_own_unit(h, cfg, run, units, m, c, now);
    }
    crate::road_units::lemma_transmit_path(old, c, now, new);
    assert(road(new, c) == road(old, c));
    assert(z == woven(new.slots[c].q.h3s.conn.ld, old.slots[c].addrs, true, old.slots[c].q.h3s.conn.ld.steps.len() as int, b, xs));
    assert(z == whole_of(run, units, m + 1)[led_of(run, units, m + 1).0.who[c]]) by {
        reveal(acts_of);
    }
    lemma_due_intro(h, cfg, ls, run, units, m + 1, c);
}

proof fn lemma_own_road(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, now: u64)
    requires
        units[m] == (Unit::Transmit { slot: c, now }),
        open_one(run, units, m, c),
        sends_settled_at(h, cfg, ls, run, units, m),
    ensures
        road(run[m], c) == current_path(h, cfg, ls[led_of(run, units, m).0.who[c]], whole_of(run, units, m)[led_of(run, units, m).0.who[c]]),
{
    reveal(sends_settled_at);
}

#[verifier::spinoff_prover]
proof fn lemma_own_unit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, now: u64)
    requires
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        units[m] == (Unit::Transmit { slot: c, now }),
    ensures
        sent_ok(run[m], c, now, run[m + 1]),
{
    crate::gone::lemma_unit_of(h, cfg, run, units, m);
}

/// The sends are at `now`, on a path settled then: it stays so.
#[verifier::spinoff_prover]
proof fn lemma_own_went(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, old: SpecServer, c: ConnId, now: u64, new: SpecServer,
    chain: Seq<quictls::api_spec::qs_view::SpecQuicServer>, paths: Seq<PathId>, xs: Seq<Act>)
    requires
        crate::settled_waits::own_sends(h, cfg, l, b, old, c, now, new, chain, paths, xs),
    ensures
        !path_failed(h, cfg, l, woven(new.slots[c].q.h3s.conn.ld, old.slots[c].addrs, true, old.slots[c].q.h3s.conn.ld.steps.len() as int, b, xs),
            current_path(h, cfg, l, b)),
{
    reveal(crate::settled_waits::own_sends);
    let (r, o) = (new.slots[c].q.h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int);
    crate::chal_unit::lemma_unit_sent(h, old, c, now, new, chain, paths, xs);
    assert forall|v: int| 0 <= v < xs.len() implies (#[trigger] xs[v]) is Sent && sendish(h, xs[v], now) by {
        assert(sent_at(h, old.hist.len() as int, old.slots[c], now, paths, chain, v));
    }
    crate::met_views::lemma_woven_sendish(h, r, old.slots[c].addrs, o, b, xs, now);
    crate::chal_went::lemma_went_settled(h, cfg, l, b, woven(r, old.slots[c].addrs, true, o, b, xs), now, current_path(h, cfg, l, b));
}

} // verus!
