//! The wait of each challenge a path's history sent is the wait of the send at its place among the acts' sends to the address
//! (`master::waits_until`), so an unanswered send whose wait is not over by the connection's clock is the challenge out, with
//! the deadline that wait ends at (RFC 9000 §8.2.4). `chal_wait::chal_told` finds a send by its data, which may go twice.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::met_paths::{answers_told, asked_pairs, one_an_act};
use crate::chal_still::clock;
use crate::master::*;
use crate::theorem::{Addr, Ev, SpecConfig};
use quic::amp::AmpEv;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_met::answered_from;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_run::{lemma_still_waits, run_may, val_run};
use quic::frame::SpecFrame;

verus! {

/// Act `n` sent `x` its challenge number `k`.
pub open spec fn placed(h: Seq<Ev>, a: Seq<Act>, x: Addr, n: int, k: int) -> bool {
    &&& 0 <= n < a.len()
    &&& asks_sent_to(h, a.take(n), x).len() == k
    &&& asks_sent_to(h, a.take(n + 1), x).len() == k + 1
}

/// Each challenge `t` has as sent went in the act at its place, whose wait ends at the deadline `t` gives it.
#[verifier::opaque]
pub open spec fn waits_placed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: Seq<AmpEv>, x: Addr) -> bool {
    forall|s: int| 0 <= s < t.len() && (#[trigger] t[s]) is Asked ==> exists|n: int| #[trigger] placed(h, a, x, n, asked_pairs(t.take(s)).len() as int)
        && waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x) == t[s]->Asked_now + 3 * t[s]->Asked_pto_us
}

/// It holds on while the history gains no challenge and the acts only grow.
pub proof fn lemma_waits_grown(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, t: Seq<AmpEv>, u: Seq<AmpEv>, x: Addr)
    requires
        waits_placed(h, cfg, l, a, t, x),
        a.is_prefix_of(b),
        t.is_prefix_of(u),
        forall|i: int| t.len() <= i < u.len() ==> !((#[trigger] u[i]) is Asked),
    ensures
        waits_placed(h, cfg, l, b, u, x),
{
    hide(waits_until);
    reveal(waits_placed);
    assert forall|s: int| 0 <= s < u.len() && (#[trigger] u[s]) is Asked implies exists|n: int| #[trigger] placed(h, b, x, n, asked_pairs(u.take(s)).len() as int)
        && waits_until(h, cfg, l, b.take(n), ev_now(h[b[n]->Sent_at]), x) == u[s]->Asked_now + 3 * u[s]->Asked_pto_us by {
        assert(s < t.len());
        assert(u[s] == t[s] && u.take(s) =~= t.take(s));
        let k = asked_pairs(t.take(s)).len() as int;
        let n = choose|n: int| #[trigger] placed(h, a, x, n, k) && waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x) == t[s]->Asked_now + 3 * t[s]->Asked_pto_us;
        assert(b[n] == a[n] && b.take(n) =~= a.take(n) && b.take(n + 1) =~= a.take(n + 1));
        assert(placed(h, b, x, n, k));
    }
}

/// One act that sends `x` one challenge, and the entry it puts in the history.
pub proof fn lemma_waits_sent(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, e: Act, t: Seq<AmpEv>, q: AmpEv, x: Addr)
    requires
        waits_placed(h, cfg, l, a, t, x),
        asks_sent_to(h, a, x) == asked_pairs(t),
        asks_sent_to(h, a.push(e), x).len() == asks_sent_to(h, a, x).len() + 1,
        q is Asked,
        waits_until(h, cfg, l, a, ev_now(h[e->Sent_at]), x) == q->Asked_now + 3 * q->Asked_pto_us,
    ensures
        waits_placed(h, cfg, l, a.push(e), t.push(q), x),
{
    hide(waits_until);
    reveal(waits_placed);
    let (b, u) = (a.push(e), t.push(q));
    assert forall|s: int| 0 <= s < u.len() && (#[trigger] u[s]) is Asked implies exists|n: int| #[trigger] placed(h, b, x, n, asked_pairs(u.take(s)).len() as int)
        && waits_until(h, cfg, l, b.take(n), ev_now(h[b[n]->Sent_at]), x) == u[s]->Asked_now + 3 * u[s]->Asked_pto_us by {
        if s < t.len() {
            assert(u[s] == t[s] && u.take(s) =~= t.take(s));
            let k = asked_pairs(t.take(s)).len() as int;
            let n = choose|n: int| #[trigger] placed(h, a, x, n, k) && waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x) == t[s]->Asked_now + 3 * t[s]->Asked_pto_us;
            assert(b[n] == a[n] && b.take(n) =~= a.take(n) && b.take(n + 1) =~= a.take(n + 1));
            assert(placed(h, b, x, n, k));
        } else {
            let n = a.len() as int;
            assert(u.take(s) =~= t);
            assert(b.take(n) =~= a && b.take(n + 1) =~= b);
            assert(b[n] == e);
            assert(placed(h, b, x, n, asked_pairs(t).len() as int));
        }
    }
}

/// ... and one that sends `x` at most one, with what else the history gained.
pub proof fn lemma_waits_added(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, e: Act, t: Seq<AmpEv>, u: Seq<AmpEv>, x: Addr)
    requires
        waits_placed(h, cfg, l, a, t, x),
        asks_sent_to(h, a, x) == asked_pairs(t),
        asks_sent_to(h, a.push(e), x) == asked_pairs(u),
        one_an_act(h, a.push(e), x),
        t.is_prefix_of(u),
        forall|s: int| t.len() <= s < u.len() && (#[trigger] u[s]) is Asked ==> waits_until(h, cfg, l, a, ev_now(h[e->Sent_at]), x)
            == u[s]->Asked_now + 3 * u[s]->Asked_pto_us,
    ensures
        waits_placed(h, cfg, l, a.push(e), u, x),
{
    hide(waits_until);
    reveal(waits_placed);
    let b = a.push(e);
    let len = a.len() as int;
    assert(b.take(len) =~= a && b.take(len + 1) =~= b);
    assert(b[len] == e);
    assert(asks_sent_to(h, b.take(len + 1), x).len() <= asks_sent_to(h, b.take(len), x).len() + 1);
    assert forall|s: int| 0 <= s < u.len() && (#[trigger] u[s]) is Asked implies exists|n: int| #[trigger] placed(h, b, x, n, asked_pairs(u.take(s)).len() as int)
        && waits_until(h, cfg, l, b.take(n), ev_now(h[b[n]->Sent_at]), x) == u[s]->Asked_now + 3 * u[s]->Asked_pto_us by {
        if s < t.len() {
            assert(u.take(t.len() as int) =~= t);
            assert(u[s] == t[s] && u.take(s) =~= t.take(s));
            let k = asked_pairs(t.take(s)).len() as int;
            let n = choose|n: int| #[trigger] placed(h, a, x, n, k) && waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x) == t[s]->Asked_now + 3 * t[s]->Asked_pto_us;
            assert(b[n] == a[n] && b.take(n) =~= a.take(n) && b.take(n + 1) =~= a.take(n + 1));
            assert(placed(h, b, x, n, k));
        } else {
            // the one the act added: after all that `t` had sent
            let n0 = t.len() as int;
            assert(u.take(n0) =~= t);
            let k = asked_pairs(u.take(s)).len() as int;
            assert(k >= asked_pairs(t).len()) by {
                lemma_pairs_front(u, n0, s);
            }
            assert(k < asked_pairs(u).len()) by {
                assert(u.take(s + 1).drop_last() =~= u.take(s));
                assert(u.take(s + 1).last() == u[s]);
                lemma_pairs_front(u, s + 1, u.len() as int);
                assert(u.take(u.len() as int) =~= u);
            }
            assert(placed(h, b, x, len, k));
        }
    }
}

/// The challenges of a front of a history are no more than those of a longer one.
proof fn lemma_pairs_front(t: Seq<AmpEv>, i: int, j: int)
    requires
        0 <= i <= j <= t.len(),
    ensures
        asked_pairs(t.take(i)).len() <= asked_pairs(t.take(j)).len(),
    decreases j - i,
{
    if i < j {
        lemma_pairs_front(t, i, j - 1);
        assert(t.take(j).drop_last() =~= t.take(j - 1));
    }
}

/// An unanswered send, none after it met, in a history whose validations started and given up were so by the clock `now`:
/// its wait is over by `now`; or it is the challenge out, with the deadline the wait ends at; or it was short of 1200 bytes and
/// the history has the path validated (§8.2.1).
pub proof fn lemma_unmet_waits(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: Seq<AmpEv>, x: Addr, n: int, d: Seq<u8>, now: u64)
    requires
        run_may(t),
        asks_sent_to(h, a, x) == asked_pairs(t),
        one_an_act(h, a, x),
        answers_told(h, a, t, x),
        waits_placed(h, cfg, l, a, t, x),
        forall|e: int| 0 <= e < t.len() ==> (#[trigger] t[e] matches AmpEv::Expired { now: w, .. } ==> w <= now),
        forall|e: int| 0 <= e < t.len() ==> (#[trigger] t[e] matches AmpEv::Started { now: w, .. } ==> w <= now),
        now < u64::MAX,
        asks_at(h, a, n, d, x),
        !taken_for(h, a, n, x, d),
        forall|i: int| n < i < a.len() ==> !#[trigger] ask_met(h, a, i, x, true),
    ensures
        ({
            let w = waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x);
            let v = val_run(t);
            ||| w <= now
            ||| !v.owed && v.challenge is Some && (v.challenge->0).0@ == d && (v.challenge->0).1 == clock(w as int)
            ||| ev_data(h[a[n]->Sent_at]).len() < 1200 && v.state is Validated
        }),
{
    let k = crate::met_paths::lemma_place(h, a, x, n, d);
    let s = crate::met_paths::lemma_asked_at(t, k);
    reveal(waits_placed);
    let n2 = choose|n2: int| #[trigger] placed(h, a, x, n2, k) && waits_until(h, cfg, l, a.take(n2), ev_now(h[a[n2]->Sent_at]), x) == t[s]->Asked_now + 3 * t[s]->Asked_pto_us;
    assert(n2 == n) by {
        if n2 < n {
            crate::met_paths::lemma_sends_order(h, a, x, n2 + 1, n);
        }
        if n < n2 {
            crate::met_paths::lemma_sends_order(h, a, x, n + 1, n2);
        }
    }
    let w = waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x);
    let dl = quic::lifecycle::spec_sat_add(t[s]->Asked_now, quic::lifecycle::spec_sat3(t[s]->Asked_pto_us));
    assert(dl == clock(w as int));
    if exists|e: int| s < e < t.len() && (#[trigger] t[e] matches AmpEv::Answered(y) && y == t[s]->Asked_data) {
        assert(answered_from(t, s)) by {
            let e = choose|e: int| s < e < t.len() && (#[trigger] t[e] matches AmpEv::Answered(y) && y == t[s]->Asked_data);
            assert(t.take(e)[s] == t[s]);
            assert(quic::api_spec::path_met::asked_from(t.take(e), s, t[e]->Answered_0));
        }
        crate::met_paths::lemma_answer_meets(h, a, t, x, n, d, s);
    } else if exists|e: int| s < e < t.len() && ((#[trigger] t[e] matches AmpEv::Expired { now: m, .. } && m >= dl)
        || (t[e] matches AmpEv::Started { now: m, .. } && m >= dl)) {
        assert(dl <= now);
    } else {
        lemma_still_waits(t, s);
    }
}

} // verus!
