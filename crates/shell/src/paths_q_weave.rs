//! Each path's window and the controller's queue over a unit that hears no datagram (row mm-rec-paths): `paths_q`'s steps along the weave of
//! the unit's own acts with recovery's steps (`woven::woven`). `home_cc::lemma_window_weave` is the same of a client that stayed.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::addrs_apart;
use crate::decided::{agrees, all_judged, sent_by};
#[cfg(verus_keep_ghost)]
use crate::home_ack::apart_all;
#[cfg(verus_keep_ghost)]
use crate::home_cc::{clocked, even, lemma_clocked, lemma_clocked_end, lemma_last_flight, lemma_starts_flights, on_time, queue_told, told_as};
#[cfg(verus_keep_ghost)]
use crate::judged_run::{lemma_flights_marks, lemma_flights_put, lemma_judged_range, lemma_judged_weave, lemma_judged_put, lemma_pkts_cat, lemma_far, starts_at};
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::paths_q::*;
#[cfg(verus_keep_ghost)]
use crate::paths_win::{lemma_cc_flat, win_all};
use crate::recs::{flights, recorded, tied, Flown};
use crate::strip::is_rec;
use crate::theorem::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_aloft::{n_sent};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_batches::lemma_unsent_rtt;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::live;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fired::{cut, lemma_cut};
use quic::api_spec::ld_fold::{detects, takes, waiting};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_rtt::lemma_sents_eliciting;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::elic;
use quic::api_spec::ld_run::{ld_ok, sents, LdAct, LdRun, LdState};
use quic::datagram::PathId;

verus! {

/// Recovery's state `s` and the acts `a` agree on every path's window and on the controller's queue.
pub open spec fn ok_at(h: Seq<Ev>, a: Seq<Act>, s: LdState, m: Map<PathId, Addr>) -> bool {
    win_all(h, a, s, m) && queue_ok(h, a, s, m)
}

/// From step `o` on: no estimator starts or starts again, no ACK frame is read, and only the timer's losses are detected.
pub open spec fn calm_run(r: LdRun, o: int) -> bool {
    forall|k: int| o <= k < r.steps.len() ==> {
        let act = (#[trigger] r.steps[k]).act;
        &&& !(act is Reset) && !(act is Acked)
        &&& detects(r.at(k), act).len() > 0 ==> act is Lost || act is Evicted
    }
}

/// What a step from `o` on detects was in flight as the acts `c` so far have it (`paths_fated::of_tab`): `c` a beginning of the unit's `f`
/// that holds its earlier acts `e` and every packet sent by the step.
pub open spec fn tabbed(h: Seq<Ev>, r: LdRun, m: Map<PathId, Addr>, o: int, e: Seq<Act>, f: Seq<Act>) -> bool {
    forall|k: int, c: Seq<Act>, n: int|
        o <= k < r.steps.len() && e.is_prefix_of(c) && c.is_prefix_of(f) && sents(r.steps.take(k)).len() <= flights(h, c).len() && 0 <= n
            < detects(r.at(k), r.steps[k].act).len() ==> #[trigger] of_queue(h, c, r.at(k), m, detects(r.at(k), r.steps[k].act)[n])
}

/// What the steps below ask of the whole unit: the run, the table, and what its acts `f` sent.
pub open spec fn frame(h: Seq<Ev>, r: LdRun, m: Map<PathId, Addr>, o: int, e: Seq<Act>, f: Seq<Act>, fs: Seq<Flown>) -> bool {
    &&& ld_ok(r)
    &&& 0 <= o <= r.steps.len()
    &&& addrs_apart(m)
    &&& own_slots(m)
    &&& calm_run(r, o)
    &&& tabbed(h, r, m, o, e, f)
    &&& tied(sents(r.steps), fs, m)
    &&& apart_all(pkts(h, f))
}

pub proof fn lemma_apart_prefix(h: Seq<Ev>, c: Seq<Act>, f: Seq<Act>)
    requires
        c.is_prefix_of(f),
        apart_all(pkts(h, f)),
    ensures
        apart_all(pkts(h, c)),
{
    let d = f.skip(c.len() as int);
    assert(c + d =~= f);
    lemma_pkts_cat(h, c, d);
    let (xs, ys) = (pkts(h, c), pkts(h, f));
    assert forall|i: int, j: int| 0 <= i < j < xs.len() implies !((#[trigger] xs[i]).k == (#[trigger] xs[j]).k && xs[i].pn == xs[j].pn) by {
        assert(xs[i] == ys[i] && xs[j] == ys[j]);
    }
}

/// While a record waits for the controller, something was sent.
proof fn lemma_queue_sent(r: LdRun, k: int)
    requires
        ld_ok(r),
        0 <= k <= r.steps.len(),
        r.at(k).v.backlog.len() > 0,
    ensures
        n_sent(r, k) > 0,
{
    let e = LdRun { first: r.first, steps: Seq::empty() };
    assert(r.grew(e)) by {
        reveal(LdRun::grew);
        assert(e.steps =~= r.steps.subrange(0, 0));
    }
    lemma_cut(e, r, k);
    let p = cut(r, k);
    if n_sent(r, k) == 0 {
        lemma_unsent_rtt(p, k);
        assert(p.at(k) == r.at(k));
    }
}

/// When the controller takes a lost record, the acts' last packet in flight left at recovery's clock.
proof fn lemma_clock_last(h: Seq<Ev>, a: Seq<Act>, r: LdRun, k: int, fs: Seq<Flown>, m: Map<PathId, Addr>)
    requires
        ld_ok(r),
        0 <= k < r.steps.len(),
        r.at(k).v.backlog.len() > 0,
        tied(sents(r.steps), fs, m),
        flights(h, a).is_prefix_of(fs),
        n_sent(r, k) <= flights(h, a).len(),
        n_sent(r, k) > 0 ==> on_time(flights(h, a), r.at(k).clock),
    ensures
        last_flight(pkts(h, a)) == r.at(k).clock,
{
    lemma_queue_sent(r, k);
    let n = r.steps.len() as int;
    lemma_sents_eliciting(r, n);
    assert(r.steps.take(n) =~= r.steps);
    assert forall|j: int| 0 <= j < flights(h, a).len() implies elic((#[trigger] flights(h, a)[j]).p) by {
        reveal(tied);
        assert(flights(h, a)[j] == fs[j]);
        assert(recorded(sents(r.steps)[j], fs[j], m));
        assert(sents(r.steps)[j].1.ack_eliciting);
    }
    lemma_last_flight(h, a);
}

/// One step, whatever its kind.
#[verifier::spinoff_prover]
proof fn lemma_any_step(h: Seq<Ev>, a: Seq<Act>, r: LdRun, k: int, m: Map<PathId, Addr>, o: int, e: Seq<Act>, f: Seq<Act>, fs: Seq<Flown>)
    requires
        frame(h, r, m, o, e, f, fs),
        e.is_prefix_of(a),
        o <= k < r.steps.len(),
        a.is_prefix_of(f),
        agrees(a, r, k),
        ok_at(h, a, r.at(k), m),
        flights(h, a).is_prefix_of(fs),
        n_sent(r, k) <= flights(h, a).len(),
        n_sent(r, k) > 0 && r.steps[k].act is Pump ==> on_time(flights(h, a), r.at(k).clock),
    ensures
        ({
            let b = a + step_acts(r.at(k), r.steps[k].act, r.steps[k].to, m);
            ok_at(h, b, r.at(k + 1), m) && pkts(h, b) == pkts(h, a)
        }),
{
    hide(win_all);
    hide(queue_ok);
    let (s, act) = (r.at(k), r.steps[k].act);
    let t = takes(s, act);
    assert(!(act is Reset) && !(act is Acked));
    if detects(s, act).len() > 0 {
        assert(sents(r.steps.take(k)).len() <= flights(h, a).len());
        assert forall|n: int| 0 <= n < detects(s, act).len() implies of_queue(h, a, s, m, #[trigger] detects(s, act)[n]) by {}
        lemma_loss_step(h, a, r, k, m);
    } else if t.len() > 0 && (live(s.v, t[0]) || t[0].lost) {
        assert(act is Pump);
        lemma_apart_prefix(h, a, f);
        lemma_clock_last(h, a, r, k, fs, m);
        assert(crate::paths_q::batches_in(r.at(k), m)) by {
            reveal(queue_ok);
        }
        lemma_pump_step(h, a, r, k, m);
    } else {
        lemma_still_step(h, a, r, k, m);
    }
}

/// Steps `i` to `j`.
#[verifier::spinoff_prover]
proof fn lemma_range(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, j: int, m: Map<PathId, Addr>, o: int, e: Seq<Act>, f: Seq<Act>, fs: Seq<Flown>)
    requires
        frame(h, r, m, o, e, f, fs),
        e.is_prefix_of(a),
        o <= i <= j <= r.steps.len(),
        (a + run_acts(r, m, i, j)).is_prefix_of(f),
        all_judged(h, a),
        agrees(a, r, i),
        ok_at(h, a, r.at(i), m),
        flights(h, a).is_prefix_of(fs),
        n_sent(r, j) <= flights(h, a).len(),
        clocked(flights(h, a), r, i, j),
    ensures
        ok_at(h, a + run_acts(r, m, i, j), r.at(j), m),
    decreases j - i,
{
    hide(ok_at);
    hide(step_acts);
    hide(tabbed);
    if i == j {
        assert(a + run_acts(r, m, i, j) =~= a);
    } else {
        let n = j - 1;
        quic::api_spec::ld_fate::lemma_sents_grow(r.steps, n, j);
        let zs = run_acts(r, m, i, n);
        let ys = step_acts(r.at(n), r.steps[n].act, r.steps[n].to, m);
        let b = a + zs;
        assert(a + run_acts(r, m, i, j) =~= b + ys);
        assert(b.is_prefix_of(f)) by {
            assert((b + ys).take(b.len() as int) =~= b);
            assert(f.take(b.len() as int) =~= (b + ys).take(b.len() as int)) by {
                assert(f.take((b + ys).len() as int) =~= b + ys);
            }
        }
        assert(clocked(flights(h, a), r, i, n) && (r.steps[n].act is Pump && n_sent(r, n) > 0 ==> on_time(flights(h, a), r.at(n).clock))) by {
            reveal(clocked);
        }
        lemma_range(h, a, r, i, n, m, o, e, f, fs);
        assert(sent_by(h, a, r, n, fs, m));
        lemma_judged_range(h, a, r, m, i, n, fs, m);
        assert(e.is_prefix_of(b)) by {
            assert(b.take(e.len() as int) =~= a.take(e.len() as int));
        }
        lemma_any_step(h, b, r, n, m, o, e, f, fs);
    }
}

/// An act that is not recovery's, opens no packet and forgets no path, joins the acts.
proof fn lemma_put_ok(h: Seq<Ev>, a: Seq<Act>, y: Act, s: LdState, m: Map<PathId, Addr>)
    requires
        !(y is Opened || y is Dropped),
        ok_at(h, a, s, m),
    ensures
        ok_at(h, put(a, y), s, m),
{
    if !is_rec(y) {
        let z = moved(a, y);
        let b = a.push(z);
        assert(!(z is Opened || z is Dropped || z is Counted || z is Persist || z is Acked));
        lemma_cc_flat(h, a, z, s, m);
        assert(b.drop_last() =~= a);
        assert forall|k: quic::payload::PacketKind, pn: u64| #[trigger] is_acked(b, k, pn) == is_acked(a, k, pn) by {
            if is_acked(b, k, pn) {
                let i = choose|i: int| 0 <= i < b.len() && ((#[trigger] b[i]) matches Act::Acked { k: k2, pn: n, .. } && k2 == k && n == pn);
                assert(i < a.len() && b[i] == a[i]);
            }
            if is_acked(a, k, pn) {
                let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Acked { k: k2, pn: n, .. } && k2 == k && n == pn);
                assert(b[i] == a[i]);
            }
        }
        let w = waiting(s.v.backlog);
        assert forall|n: int| 0 <= n < w.len() && (live(s.v, w[n]) || w[n].lost) implies told_as(b, #[trigger] w[n]) by {
            assert(told_as(a, w[n]));
        }
        assert forall|bi: int, y: int|
            0 <= bi < s.v.backlog.len() && 0 <= y < s.v.backlog[bi].records.len() && (live(s.v, rec_fate(s.v.backlog, bi, y)) || rec_fate(s.v.backlog, bi, y).lost) implies of_queue(h, b, s, m,
                #[trigger] rec_fate(s.v.backlog, bi, y)) by {
            assert(of_queue(h, a, s, m, rec_fate(s.v.backlog, bi, y)));
            lemma_of_push(h, a, z, s, m, rec_fate(s.v.backlog, bi, y));
        }
    }
}

proof fn lemma_of_push(h: Seq<Ev>, a: Seq<Act>, z: Act, s: LdState, m: Map<PathId, Addr>, g: quic::api_spec::ld_fold::Fate)
    requires
        !(z is Opened || z is Dropped),
        of_queue(h, a, s, m, g),
    ensures
        of_queue(h, a.push(z), s, m, g),
{
    let b = a.push(z);
    assert(b.drop_last() =~= a);
    lemma_pkts_cat(h, a, seq![z]);
    assert(a + seq![z] =~= b);
    let xs = pkts(h, a);
    let j = choose|j: int| 0 <= j < pkts(h, a).len() && (#[trigger] pkts(h, a)[j]).k == space_kind(g.space) && pkts(h, a)[j].counts && crate::paths_fated::rec_at(g.r, pkts(h, a)[j], m) && pkts(h, a)[j].size as u64 == g.r.size && pkts(h, a)[j].probe == g.r.path_datagram && (g.r.epoch == s.v.cc[g.r.path].epoch) == !too_old(h, a, pkts(h, a)[j]);
    assert(pkts(h, b)[j] == xs[j]);
    lemma_too_old_push(h, a, z, j);
}

/// An act that opens nothing and forgets nothing leaves `too_old` of the packets sent.
proof fn lemma_too_old_push(h: Seq<Ev>, a: Seq<Act>, z: Act, j: int)
    requires
        !(z is Opened || z is Dropped),
        0 <= j < pkts(h, a).len(),
    ensures
        too_old(h, a.push(z), pkts(h, a)[j]) == too_old(h, a, pkts(h, a)[j]),
{
    let b = a.push(z);
    let x = pkts(h, a)[j];
    assert(b.drop_last() =~= a);
    assert forall|n: int| 0 <= n <= a.len() implies #[trigger] b.take(n) == a.take(n) by {
        assert(b.take(n) =~= a.take(n));
    }
    assert(b.take(b.len() as int) =~= b);
    assert(!confirms(h, b, x.to));
    if before_drop(h, b, x) {
        let n = choose|n: int| 0 <= n < b.len() && #[trigger] b[n] == (Act::Dropped { to: x.to }) && find_pkt(pkts(h, b.take(n)), x.k, x.pn) is Some;
        assert(n < a.len() && a[n] == b[n] && b.take(n) == a.take(n));
    }
    if before_drop(h, a, x) {
        let n = choose|n: int| 0 <= n < a.len() && #[trigger] a[n] == (Act::Dropped { to: x.to }) && find_pkt(pkts(h, a.take(n)), x.k, x.pn) is Some;
        assert(b[n] == a[n] && b.take(n) == a.take(n));
    }
    if exists|n: int| 0 <= n <= b.len() && #[trigger] confirms(h, b.take(n), x.to) && find_pkt(pkts(h, b.take(n)), x.k, x.pn) is Some {
        let n = choose|n: int| 0 <= n <= b.len() && #[trigger] confirms(h, b.take(n), x.to) && find_pkt(pkts(h, b.take(n)), x.k, x.pn) is Some;
        assert(n <= a.len() && b.take(n) == a.take(n));
        assert(confirms(h, a.take(n), x.to));
    }
    if exists|n: int| 0 <= n <= a.len() && #[trigger] confirms(h, a.take(n), x.to) && find_pkt(pkts(h, a.take(n)), x.k, x.pn) is Some {
        let n = choose|n: int| 0 <= n <= a.len() && #[trigger] confirms(h, a.take(n), x.to) && find_pkt(pkts(h, a.take(n)), x.k, x.pn) is Some;
        assert(b.take(n) == a.take(n));
        assert(confirms(h, b.take(n), x.to));
    }
}

/// Every act that the weave holds after `n` of the unit's stays, in its place.
proof fn lemma_weave_grows(r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        0 <= n <= xs.len(),
    ensures
        weave(r, m, tx, o, b, xs, n).is_prefix_of(woven(r, m, tx, o, b, xs)),
        b.is_prefix_of(weave(r, m, tx, o, b, xs, n)),
    decreases xs.len() - n,
{
    lemma_weave_holds(r, m, tx, o, b, xs, n);
    if n == xs.len() {
        let a = weave(r, m, tx, o, b, xs, n);
        let k = r.steps.len() as int;
        let ys = run_acts(r, m, stop(r, tx, o, xs, n), k);
        assert((a + ys).take(a.len() as int) =~= a);
        assert(a.take(a.len() as int) =~= a);
    } else {
        lemma_weave_grows(r, m, tx, o, b, xs, n + 1);
        let a = weave(r, m, tx, o, b, xs, n);
        let d = put(a, xs[n]);
        let c = weave(r, m, tx, o, b, xs, n + 1);
        assert(a.is_prefix_of(d)) by {
            assert(d.take(a.len() as int) =~= a);
        }
        assert(d.is_prefix_of(c)) by {
            assert(c.take(d.len() as int) =~= d);
        }
        let f = woven(r, m, tx, o, b, xs);
        assert(a =~= f.take(a.len() as int));
    }
}

/// ... and `b` is at the head of each.
proof fn lemma_weave_holds(r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        0 <= n <= xs.len(),
    ensures
        b.is_prefix_of(weave(r, m, tx, o, b, xs, n)),
    decreases n,
{
    if n == 0 {
        let ys = run_acts(r, m, o, stop(r, tx, o, xs, 0));
        assert((b + ys).take(b.len() as int) =~= b);
        assert(b.take(b.len() as int) =~= b);
    } else {
        lemma_weave_holds(r, m, tx, o, b, xs, n - 1);
        let a = weave(r, m, tx, o, b, xs, n - 1);
        let d = put(a, xs[n - 1]);
        let c = weave(r, m, tx, o, b, xs, n);
        assert(a.is_prefix_of(d)) by {
            assert(d.take(a.len() as int) =~= a);
        }
        assert(c.take(d.len() as int) =~= d);
        assert(c.take(b.len() as int) =~= b) by {
            assert(a.take(b.len() as int) =~= b);
            assert(d.take(b.len() as int) =~= b);
        }
    }
}

/// What the unit starts with.
pub open spec fn unit_at_o(h: Seq<Ev>, r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>) -> bool {
    &&& starts_at(h, r, tx, o, b, xs, m)
    &&& even(h, r, o, b)
    &&& b.len() > 0
    &&& frame(h, r, m, o, b, woven(r, m, tx, o, b, xs), flights(h, b) + flights(h, xs))
    &&& ok_at(h, b, r.at(o), m)
    &&& forall|v: int| 0 <= v < xs.len() ==> !((#[trigger] xs[v]) is Opened || xs[v] is Dropped)
}

/// `lemma_weave_ok`'s step: the act `n` over the acts before it.
#[verifier::spinoff_prover]
proof fn lemma_weave_ok_step(h: Seq<Ev>, r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        unit_at_o(h, r, m, tx, o, b, xs),
        0 < n <= xs.len(),
        0 <= o <= stop(r, tx, o, xs, n - 1) <= r.steps.len(),
        ok_at(h, weave(r, m, tx, o, b, xs, n - 1), r.at(stop(r, tx, o, xs, n - 1)), m),
    ensures
        0 <= o <= stop(r, tx, o, xs, n) <= r.steps.len(),
        ok_at(h, weave(r, m, tx, o, b, xs, n), r.at(stop(r, tx, o, xs, n)), m),
{
    hide(ok_at);
    hide(frame);
    hide(run_acts);
    let f = woven(r, m, tx, o, b, xs);
    let fs = flights(h, b) + flights(h, xs);
    let j = stop(r, tx, o, xs, n);
    lemma_starts_flights(h, r, tx, o, b, xs, m, n);
    lemma_far(h, r, tx, o, b, xs, m, n);
    lemma_clocked(h, r, tx, o, b, xs, m, n);
    lemma_judged_weave(h, r, m, tx, o, b, xs, m, n);
    lemma_weave_grows(r, m, tx, o, b, xs, n);
    let a = weave(r, m, tx, o, b, xs, n - 1);
    let y = xs[n - 1];
    let i = stop(r, tx, o, xs, n - 1);
    let d = put(a, y);
    lemma_judged_weave(h, r, m, tx, o, b, xs, m, n - 1);
    lemma_far(h, r, tx, o, b, xs, m, n - 1);
    lemma_flights_marks(h, xs, n - 1);
    lemma_judged_put(h, a, y);
    lemma_flights_put(h, a, y);
    lemma_weave_holds(r, m, tx, o, b, xs, n - 1);
    assert(flights(h, d) =~= flights(h, b) + flights(h, xs.take(n))) by {
        lemma_flights_marks(h, xs, n);
        assert(xs.take(n) =~= xs.take(n - 1) + seq![y]);
        crate::judged_run::lemma_flights_cat(h, xs.take(n - 1), seq![y]);
    }
    assert(agrees(d, r, i));
    assert(d.len() > 0);
    assert(weave(r, m, tx, o, b, xs, n) =~= d + run_acts(r, m, i, j));
    lemma_put_ok(h, a, y, r.at(i), m);
    assert(b.is_prefix_of(d)) by {
        assert(d.take(b.len() as int) =~= a.take(b.len() as int));
    }
    lemma_range(h, d, r, i, j, m, o, b, f, fs);
}

/// The first `n` acts of the unit, each with recovery's steps.
#[verifier::spinoff_prover]
pub proof fn lemma_weave_ok(h: Seq<Ev>, r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        unit_at_o(h, r, m, tx, o, b, xs),
        0 <= n <= xs.len(),
    ensures
        0 <= o <= stop(r, tx, o, xs, n) <= r.steps.len(),
        ok_at(h, weave(r, m, tx, o, b, xs, n), r.at(stop(r, tx, o, xs, n)), m),
    decreases n,
{
    hide(ok_at);
    hide(frame);
    hide(run_acts);
    if n == 0 {
        let f = woven(r, m, tx, o, b, xs);
        let fs = flights(h, b) + flights(h, xs);
        let j = stop(r, tx, o, xs, n);
        lemma_starts_flights(h, r, tx, o, b, xs, m, n);
        lemma_far(h, r, tx, o, b, xs, m, n);
        lemma_clocked(h, r, tx, o, b, xs, m, n);
        lemma_judged_weave(h, r, m, tx, o, b, xs, m, n);
        lemma_weave_grows(r, m, tx, o, b, xs, n);
        assert(xs.take(0) =~= Seq::<Act>::empty());
        assert(flights(h, b) + flights(h, xs.take(0)) =~= flights(h, b));
        assert(all_judged(h, b) && agrees(b, r, o)) by {
            reveal(starts_at);
        }
        assert(weave(r, m, tx, o, b, xs, 0) =~= b + run_acts(r, m, o, j));
        assert(flights(h, b).is_prefix_of(fs));
        assert(b.take(b.len() as int) =~= b);
        lemma_range(h, b, r, o, j, m, o, b, f, fs);
    } else {
        lemma_weave_ok(h, r, m, tx, o, b, xs, n - 1);
        lemma_weave_ok_step(h, r, m, tx, o, b, xs, n);
    }
}

/// After a unit that reads no ACK frame and starts no estimator, the acts have every path's window and the controller's queue.
#[verifier::spinoff_prover]
pub proof fn lemma_woven_ok(h: Seq<Ev>, r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>)
    requires
        unit_at_o(h, r, m, tx, o, b, xs),
    ensures
        ok_at(h, woven(r, m, tx, o, b, xs), r.now_state(), m),
{
    hide(ok_at);
    hide(frame);
    hide(run_acts);
    hide(weave);
    let n = xs.len() as int;
    let k = r.steps.len() as int;
    let f = woven(r, m, tx, o, b, xs);
    let fs = flights(h, b) + flights(h, xs);
    let i = stop(r, tx, o, xs, n);
    let a = weave(r, m, tx, o, b, xs, n);
    lemma_starts_flights(h, r, tx, o, b, xs, m, n);
    lemma_far(h, r, tx, o, b, xs, m, n);
    lemma_judged_weave(h, r, m, tx, o, b, xs, m, n);
    lemma_clocked_end(h, r, tx, o, b, xs, m);
    lemma_weave_ok(h, r, m, tx, o, b, xs, n);
    lemma_weave_holds(r, m, tx, o, b, xs, n);
    assert(xs.take(n) =~= xs);
    assert(a.len() > 0);
    assert(f =~= a + run_acts(r, m, i, k));
    assert(f.take(f.len() as int) =~= f);
    assert(r.at(k) == r.now_state());
    lemma_weave_holds(r, m, tx, o, b, xs, n);
    lemma_range(h, a, r, i, k, m, o, b, f, fs);
}

} // verus!
