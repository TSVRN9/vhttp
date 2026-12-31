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
    reveal(wait_of);
    reveal(quiet_after);
    reveal(unproven);
    n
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

} // verus!
