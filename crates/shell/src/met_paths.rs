//! What a run has to carry of each path of a connection's table, so that the path the server is on has not failed by the acts
//! (row mm-rec-paths; `chal_run::sends_settled`, `road_late::left_behind`). quic says what became of each challenge sent in
//! 1200 bytes (`path_met::disposed`); here are the facts that tie its history to the acts, and that they are enough
//! (`lemma_usable_unfailed`). The challenges sent are matched to the history's by place, not by their data, which a draw can
//! repeat.

#[allow(unused_imports)]
use vstd::prelude::*;

use crate::chal_live::{asks_any, live_at};
use crate::chal_still::clock;
use crate::master::*;
use crate::theorem::{Addr, Ev, SpecConfig};
#[cfg(verus_keep_ghost)]
use quic::amp::AmpEv;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_met::{answered_from, asked_from, disposed, lemma_disposed, none_replaced, out_still};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_run::{run_may, val_run};
use quic::codes::MIN_INITIAL_DATAGRAM;
use quic::frame::SpecFrame;
use quic::path::{expired, expiry, timed, SpecPath};

verus! {

/// The challenges a history sent, oldest first: the data of each, and whether its datagram had 1200 bytes.
pub open spec fn asked_pairs(t: Seq<AmpEv>) -> Seq<(Seq<u8>, bool)>
    decreases t.len(),
{
    if t.len() == 0 {
        Seq::empty()
    } else {
        asked_pairs(t.drop_last()) + match t.last() {
            AmpEv::Asked { data, padded, .. } => seq![(data@, padded)],
            _ => Seq::empty(),
        }
    }
}

/// Each answer the history `t` of the path to `x` took is one the acts count, after as many sends to `x` as the history had
/// sent by then.
pub open spec fn answers_told(h: Seq<Ev>, a: Seq<Act>, t: Seq<AmpEv>, x: Addr) -> bool {
    forall|e: int| 0 <= e < t.len() && (#[trigger] t[e]) is Answered ==> exists|z: int| #[trigger] counted_here(h, a, z, x, t[e]->Answered_0@)
        && asks_sent_to(h, a.take(z), x).len() >= asked_pairs(t.take(e)).len()
}

/// No act sent `x` two challenges.
pub open spec fn one_an_act(h: Seq<Ev>, a: Seq<Act>, x: Addr) -> bool {
    forall|n: int| 0 <= n < a.len() ==> #[trigger] asks_sent_to(h, a.take(n + 1), x).len() <= asks_sent_to(h, a.take(n), x).len() + 1
}

/// What the acts `a` have of the path `y` to `x`.
#[verifier::opaque]
pub open spec fn met_told(h: Seq<Ev>, a: Seq<Act>, y: SpecPath, x: Addr) -> bool {
    let t = y.amp_trace;
    &&& run_may(t)
    &&& none_replaced(t)
    &&& asks_sent_to(h, a, x) == asked_pairs(t)
    &&& one_an_act(h, a, x)
    &&& answers_told(h, a, t, x)
    &&& val_run(t).mtu_ok ==> carried_full(h, a, x)
}

/// The sends of the acts before place `n`, and of those up to it, are the first of all the sends.
proof fn lemma_sends_front(h: Seq<Ev>, a: Seq<Act>, x: Addr, n: int)
    requires
        0 <= n <= a.len(),
    ensures
        asks_sent_to(h, a.take(n), x).is_prefix_of(asks_sent_to(h, a, x)),
    decreases a.len() - n,
{
    if n == a.len() {
        assert(a.take(n) =~= a);
    } else {
        lemma_sends_front(h, a, x, n + 1);
        assert(a.take(n + 1).drop_last() =~= a.take(n));
    }
}

pub(crate) proof fn lemma_sends_order(h: Seq<Ev>, a: Seq<Act>, x: Addr, m: int, n: int)
    requires
        0 <= m <= n <= a.len(),
    ensures
        asks_sent_to(h, a.take(m), x).len() <= asks_sent_to(h, a.take(n), x).len(),
{
    lemma_sends_front(h, a.take(n), x, m);
    assert(a.take(n).take(m) =~= a.take(m));
}

/// The data of a send of one act stand at its place among all the sends: at `k`, which the sends before the act do not reach.
pub(crate) proof fn lemma_place(h: Seq<Ev>, a: Seq<Act>, x: Addr, n: int, d: Seq<u8>) -> (k: int)
    requires
        asks_at(h, a, n, d, x),
        one_an_act(h, a, x),
    ensures
        k == asks_sent_to(h, a.take(n), x).len(),
        asks_sent_to(h, a.take(n + 1), x).len() == k + 1,
        k < asks_sent_to(h, a, x).len(),
        asks_sent_to(h, a, x)[k] == (d, ev_data(h[a[n]->Sent_at]).len() >= 1200),
{
    let (at, ps) = (a[n]->Sent_at, a[n]->Sent_ps);
    let j = choose|j: int| 0 <= j < ps.len() && (#[trigger] ps[j]).frames.contains(SpecFrame::PathChallenge(d));
    let full = ev_data(h[at]).len() >= 1200;
    let own = asks_in(frames_of(ev_now(h[at]), x, ps), full);
    crate::chal_due::lemma_asks_of(ev_now(h[at]), x, ps, j, d, full);
    let i = choose|i: int| 0 <= i < own.len() && own[i] == (d, full);
    let k = asks_sent_to(h, a.take(n), x).len() as int;
    let upto = asks_sent_to(h, a.take(n + 1), x);
    assert(a.take(n + 1).drop_last() =~= a.take(n));
    assert(a.take(n + 1).last() == a[n]);
    assert(upto =~= asks_sent_to(h, a.take(n), x) + own);
    assert(upto.len() <= k + 1);
    assert(upto[k + i] == own[i]);
    lemma_sends_front(h, a, x, n + 1);
    assert(asks_sent_to(h, a, x).take(upto.len() as int)[k] == upto[k]);
    k
}

/// A sent challenge's place in a history.
pub(crate) proof fn lemma_asked_at(t: Seq<AmpEv>, k: int) -> (s: int)
    requires
        0 <= k < asked_pairs(t).len(),
    ensures
        0 <= s < t.len(),
        t[s] is Asked,
        asked_pairs(t)[k] == (t[s]->Asked_data@, t[s]->Asked_padded),
        asked_pairs(t.take(s)).len() == k,
    decreases t.len(),
{
    let d = t.drop_last();
    if k < asked_pairs(d).len() {
        let s = lemma_asked_at(d, k);
        assert(d[s] == t[s] && d.take(s) =~= t.take(s));
        s
    } else {
        assert(t.take(t.len() - 1) =~= d);
        t.len() - 1
    }
}

/// The sends of a history's front are the first of its sends; with a send at `i` in it, more.
proof fn lemma_asked_front(t: Seq<AmpEv>, i: int)
    requires
        0 <= i <= t.len(),
    ensures
        asked_pairs(t.take(i)).is_prefix_of(asked_pairs(t)),
    decreases t.len() - i,
{
    if i == t.len() {
        assert(t.take(i) =~= t);
    } else {
        lemma_asked_front(t, i + 1);
        assert(t.take(i + 1).drop_last() =~= t.take(i));
    }
}

pub(crate) proof fn lemma_asked_more(t: Seq<AmpEv>, i: int, j: int)
    requires
        0 <= i < j <= t.len(),
        t[i] is Asked,
    ensures
        asked_pairs(t.take(i)).len() < asked_pairs(t.take(j)).len(),
        asked_pairs(t.take(i)).len() < asked_pairs(t).len(),
        asked_pairs(t)[asked_pairs(t.take(i)).len() as int] == (t[i]->Asked_data@, t[i]->Asked_padded),
{
    let u = t.take(i + 1);
    assert(u.drop_last() =~= t.take(i));
    assert(u.last() == t[i]);
    let k = asked_pairs(t.take(i)).len() as int;
    assert(asked_pairs(u)[k] == (t[i]->Asked_data@, t[i]->Asked_padded));
    lemma_asked_front(t.take(j), i + 1);
    assert(t.take(j).take(i + 1) =~= u);
    lemma_asked_front(t, i + 1);
    assert(asked_pairs(t).take(asked_pairs(u).len() as int)[k] == asked_pairs(u)[k]);
}

/// An answer in the history to a challenge sent at `s` or later meets the send at `s`'s place, or a later one.
pub(crate) proof fn lemma_answer_meets(h: Seq<Ev>, a: Seq<Act>, t: Seq<AmpEv>, x: Addr, n: int, d: Seq<u8>, s: int)
    requires
        asks_sent_to(h, a, x) == asked_pairs(t),
        one_an_act(h, a, x),
        answers_told(h, a, t, x),
        asks_at(h, a, n, d, x),
        0 <= s < t.len(),
        t[s] is Asked,
        t[s]->Asked_data@ == d,
        asked_pairs(t.take(s)).len() == asks_sent_to(h, a.take(n), x).len(),
        answered_from(t, s),
    ensures
        taken_for(h, a, n, x, d) || exists|i: int| n < i < a.len() && #[trigger] ask_met(h, a, i, x, true),
{
    let e = choose|e: int| s < e < t.len() && (#[trigger] t[e] matches AmpEv::Answered(y) && asked_from(t.take(e), s, y));
    let y = t[e]->Answered_0;
    let u = t.take(e);
    let s2 = choose|i: int| s <= i < u.len() && (#[trigger] u[i] matches AmpEv::Asked { data, .. } && data == y);
    assert(t[s2] == u[s2]);
    lemma_asked_more(t, s2, e);
    let k2 = asked_pairs(t.take(s2)).len() as int;
    assert(k2 >= asked_pairs(t.take(s)).len()) by {
        if s < s2 {
            lemma_asked_more(t, s, s2);
        }
    }
    let z = choose|z: int| #[trigger] counted_here(h, a, z, x, y@) && asks_sent_to(h, a.take(z), x).len() >= asked_pairs(t.take(e)).len();
    // the act of the send at place `k2`
    let n2 = lemma_act_of(h, a.take(z), x, k2);
    lemma_sends_front(h, a, x, z);
    assert(asks_sent_to(h, a, x).take(asks_sent_to(h, a.take(z), x).len() as int)[k2] == asks_sent_to(h, a.take(z), x)[k2]);
    assert(a.take(z)[n2] == a[n2]);
    assert(asks_at(h, a, n2, y@, x));
    let k3 = lemma_place(h, a, x, n2, y@);
    assert(a.take(z).take(n2) =~= a.take(n2));
    assert(k3 == k2) by {
        assert(a.take(z).take(n2 + 1) =~= a.take(n2 + 1));
    }
    assert(n2 >= n) by {
        if n2 < n {
            lemma_sends_order(h, a, x, n2 + 1, n);
        }
    }
    assert(taken_for(h, a, n2, x, y@)) by {
        reveal(taken_for);
        assert(counted_here(h, a, z, x, y@));
    }
    if n2 == n {
        let k = lemma_place(h, a, x, n, d);
        assert(y@ == d);
    } else {
        lemma_met(h, a, n2, x, y@);
    }
}

/// A send whose data were taken is a met one.
proof fn lemma_met(h: Seq<Ev>, a: Seq<Act>, n: int, x: Addr, d: Seq<u8>)
    requires
        asks_at(h, a, n, d, x),
        taken_for(h, a, n, x, d),
    ensures
        ask_met(h, a, n, x, true),
{
    let (at, ps) = (a[n]->Sent_at, a[n]->Sent_ps);
    let j = choose|j: int| 0 <= j < ps.len() && (#[trigger] ps[j]).frames.contains(SpecFrame::PathChallenge(d));
    let f = crate::asked_from::lemma_frame_there(0, x, ps, j, SpecFrame::PathChallenge(d));
    assert(frames_of(0, x, ps)[f].f == SpecFrame::PathChallenge(d));
}

/// The act among `a` that sent the data at place `k`.
proof fn lemma_act_of(h: Seq<Ev>, a: Seq<Act>, x: Addr, k: int) -> (n: int)
    requires
        0 <= k < asks_sent_to(h, a, x).len(),
    ensures
        0 <= n < a.len(),
        asks_at(h, a, n, asks_sent_to(h, a, x)[k].0, x),
        asks_sent_to(h, a.take(n), x).len() <= k < asks_sent_to(h, a.take(n + 1), x).len(),
    decreases a.len(),
{
    let front = asks_sent_to(h, a.drop_last(), x);
    if k < front.len() {
        let n = lemma_act_of(h, a.drop_last(), x, k);
        assert(a.drop_last()[n] == a[n] && a.drop_last().take(n) =~= a.take(n));
        assert(a.drop_last().take(n + 1) =~= a.take(n + 1));
        assert(asks_sent_to(h, a, x)[k] == front[k]);
        assert(asks_at(h, a, n, asks_sent_to(h, a, x)[k].0, x));
        n
    } else {
        let n = a.len() - 1;
        assert(a.take(n) =~= a.drop_last());
        assert(a.take(n + 1) =~= a);
        let (at, ps) = (a[n]->Sent_at, a[n]->Sent_ps);
        let full = ev_data(h[at]).len() >= 1200;
        let own = asks_in(frames_of(ev_now(h[at]), x, ps), full);
        assert(asks_sent_to(h, a, x) =~= front + own);
        let e = own[k - front.len()];
        let j = lemma_asked_packet(ev_now(h[at]), x, ps, full, k - front.len());
        assert(ps[j].frames.contains(SpecFrame::PathChallenge(e.0)));
        n
    }
}

/// The packet of a datagram that a challenge's data came from.
pub(crate) proof fn lemma_asked_packet(now: u64, to: Addr, ps: Seq<quic::datagram::SpecOutPacket>, full: bool, k: int) -> (j: int)
    requires
        0 <= k < asks_in(frames_of(now, to, ps), full).len(),
    ensures
        0 <= j < ps.len(),
        ps[j].frames.contains(SpecFrame::PathChallenge(asks_in(frames_of(now, to, ps), full)[k].0)),
{
    let fs = frames_of(now, to, ps);
    let i = lemma_asked_frame(fs, full, k);
    let w = crate::asked_from::lemma_frame_in(now, to, ps, i);
    w
}

/// The frame that a challenge's data came from.
proof fn lemma_asked_frame(fs: Seq<Fr>, full: bool, k: int) -> (i: int)
    requires
        0 <= k < asks_in(fs, full).len(),
    ensures
        0 <= i < fs.len(),
        fs[i].f == SpecFrame::PathChallenge(asks_in(fs, full)[k].0),
    decreases fs.len(),
{
    let front = asks_in(fs.drop_last(), full);
    if k < front.len() {
        let i = lemma_asked_frame(fs.drop_last(), full, k);
        assert(fs.drop_last()[i] == fs[i]);
        assert(asks_in(fs, full)[k] == front[k]);
        i
    } else {
        assert(asks_in(fs, full)[k] == front.push((fs.last().f->PathChallenge_0, full))[k]);
        fs.len() - 1
    }
}

/// A usable path that the server serves in time has not failed by the acts.
pub proof fn lemma_usable_unfailed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: SpecPath, x: Addr, now: u64)
    requires
        met_told(h, a, y, x),
        y.amp_trace.len() > 0,
        quic::path::path_ok(y),
        y.state is Validated && !y.mtu_failed,
        validated(h, a, x),
        time_of(h, a) == now,
        now < u64::MAX,
        !expired(y, now),
        timed(y) ==> exists|n: int, t: int| #[trigger] live_at(h, cfg, l, a, n, x, (y.challenge->0).0@, t) && expiry(y) == clock(t),
    ensures
        !path_failed(h, cfg, l, a, x),
{
    if path_failed(h, cfg, l, a, x) {
        let n = choose|n: int| 0 <= n < a.len() && #[trigger] ask_met(h, a, n, x, false) && {
            let t = waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x);
            &&& t <= time_of(h, a)
            &&& forall|i: int| n < i < a.len() ==> !#[trigger] ask_met(h, a, i, x, true) && !came_from(h, a, i, x, t)
            &&& !validated(h, a, x) || !carried_full(h, a, x) && ev_data(h[a[n]->Sent_at]).len() >= MIN_INITIAL_DATAGRAM
        };
        lemma_witness(h, cfg, l, a, y, x, now, n);
    }
}

/// ... of one send.
proof fn lemma_witness(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: SpecPath, x: Addr, now: u64, n: int)
    requires
        met_told(h, a, y, x),
        quic::path::path_ok(y),
        y.state is Validated && !y.mtu_failed,
        time_of(h, a) == now,
        now < u64::MAX,
        !expired(y, now),
        timed(y) ==> exists|n: int, t: int| #[trigger] live_at(h, cfg, l, a, n, x, (y.challenge->0).0@, t) && expiry(y) == clock(t),
        0 <= n < a.len(),
        ask_met(h, a, n, x, false),
        waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x) <= time_of(h, a),
        forall|i: int| n < i < a.len() ==> !#[trigger] ask_met(h, a, i, x, true),
        !carried_full(h, a, x),
        ev_data(h[a[n]->Sent_at]).len() >= MIN_INITIAL_DATAGRAM,
    ensures
        false,
{
    hide(waits_until);
    hide(carried_full);
    reveal(met_told);
    let t = y.amp_trace;
    let (at, ps) = (a[n]->Sent_at, a[n]->Sent_ps);
    let f = choose|i: int| 0 <= i < frames_of(0, x, ps).len() && ((#[trigger] frames_of(0, x, ps)[i]).f matches SpecFrame::PathChallenge(d)
        && taken_for(h, a, n, x, d) == false);
    let d = frames_of(0, x, ps)[f].f->PathChallenge_0;
    let j = crate::asked_from::lemma_frame_in(0, x, ps, f);
    assert(asks_at(h, a, n, d, x));
    let k = lemma_place(h, a, x, n, d);
    let s = lemma_asked_at(t, k);
    assert(t[s]->Asked_padded);
    lemma_disposed(t, s);
    assert(!val_run(t).mtu_ok);
    assert(val_run(t) == quic::api_spec::path_run::val_of(y)) by {
        reveal(quic::api_spec::path_run::path_ran);
    }
    if answered_from(t, s) {
        lemma_answer_meets(h, a, t, x, n, d, s);
    } else {
        assert(out_still(t, s));
        // the last send to `x`, so the live one
        assert(timed(y) && (y.challenge->0).0@ == d);
        let (n2, w) = choose|n2: int, w: int| #[trigger] live_at(h, cfg, l, a, n2, x, d, w) && expiry(y) == clock(w);
        lemma_last(h, a, t, x, n, d, s);
        let k2 = lemma_place(h, a, x, n2, d);
        assert(n2 <= n) by {
            if n < n2 {
                lemma_sends_order(h, a, x, n + 1, n2);
                lemma_sends_order(h, a, x, n2 + 1, a.len() as int);
                assert(a.take(a.len() as int) =~= a);
            }
        }
        assert(n2 == n) by {
            if n2 < n {
                assert(asks_any(h, a, n, x));
            }
        }
        assert(w == waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x));
    }
}

/// The send at the place of the history's last is the acts' last to `x`.
proof fn lemma_last(h: Seq<Ev>, a: Seq<Act>, t: Seq<AmpEv>, x: Addr, n: int, d: Seq<u8>, s: int)
    requires
        asks_sent_to(h, a, x) == asked_pairs(t),
        0 <= s < t.len(),
        t[s] is Asked,
        asked_pairs(t.take(s)).len() == asks_sent_to(h, a.take(n), x).len(),
        forall|i: int| s < i < t.len() ==> !((#[trigger] t[i]) is Asked),
    ensures
        asks_sent_to(h, a, x).len() == asks_sent_to(h, a.take(n), x).len() + 1,
{
    lemma_quiet_tail(t, s + 1);
    let u = t.take(s + 1);
    assert(u.drop_last() =~= t.take(s));
    assert(u.last() == t[s]);
}

/// A history that sends nothing after `i` has the sends of its front.
proof fn lemma_quiet_tail(t: Seq<AmpEv>, i: int)
    requires
        0 <= i <= t.len(),
        forall|j: int| i <= j < t.len() ==> !((#[trigger] t[j]) is Asked),
    ensures
        asked_pairs(t) == asked_pairs(t.take(i)),
    decreases t.len() - i,
{
    if i == t.len() {
        assert(t.take(i) =~= t);
    } else {
        lemma_quiet_tail(t, i + 1);
        assert(t.take(i + 1).drop_last() =~= t.take(i));
        assert(t.take(i + 1).last() == t[i]);
        assert(asked_pairs(t.take(i + 1)) =~= asked_pairs(t.take(i)));
    }
}

} // verus!
