//! What waits for the controller, of a client with several addresses (row mm-rec-paths): each record there is of a packet the acts sent to
//! its path's address, of the path's current epoch iff the address has not been confirmed or the path forgotten since it left. With it a
//! controller step keeps every path's window as the acts have it (`paths_cc::lemma_pump_window_on`), and the queue as the acts judged it.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::addrs_apart;
use crate::decided::agrees;
#[cfg(verus_keep_ghost)]
use crate::decided::verdict;
use crate::woven::act_mad;
#[cfg(verus_keep_ghost)]
use crate::home_ack::apart_all;
#[cfg(verus_keep_ghost)]
use crate::home_cc::{lemma_told_detect, lemma_told_on, on_time, queue_told, told_as};
use crate::master::*;
use crate::paths_cc::*;
#[cfg(verus_keep_ghost)]
use crate::paths_fated::rec_at;
#[cfg(verus_keep_ghost)]
use crate::paths_home::same_cwnd;
#[cfg(verus_keep_ghost)]
use crate::paths_win::win_all;
use crate::theorem::*;
use crate::woven::*;
use quic::api::recovery::*;
use quic::api_spec::conn_api::{SpecPathCc, SpecRecBatch, SpecRecord, SpecRecovery};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_cwnd::window_reset;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fits_on::lemma_cwnd_step_on;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::{lemma_fate_step, lemma_fit, live};
use quic::api_spec::ld_fold::{detects, takes, waiting, Fate};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_after::{batches_on, lemma_batches_on};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_rtt::declares;
use quic::api_spec::ld_run::{ld_ok, ld_step, LdAct, LdRun, LdState};
use quic::datagram::PathId;

verus! {

/// Path `p` of the table is in slot `p`.
pub open spec fn own_slots(m: Map<PathId, Addr>) -> bool {
    forall|p: PathId| #[trigger] m.contains_key(p) ==> slot_addr(m, p) == m[p]
}

/// The record that waits is a packet the acts `a` sent, of its path's current epoch iff it is not `too_old`.
pub open spec fn of_queue(h: Seq<Ev>, a: Seq<Act>, s: LdState, m: Map<PathId, Addr>, f: Fate) -> bool {
    let (xs, r) = (pkts(h, a), f.r);
    &&& s.v.cc.contains_key(r.path) && r.epoch <= s.v.cc[r.path].epoch
    &&& exists|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).k == space_kind(f.space) && xs[i].counts && rec_at(r, xs[i], m) && xs[i].size as u64
        == r.size && xs[i].probe == r.path_datagram && (r.epoch == s.v.cc[r.path].epoch) == !too_old(h, a, xs[i])
}

/// Record `z` of batch `i`, as the controller takes it.
pub open spec fn rec_fate(b: Seq<SpecRecBatch>, i: int, z: int) -> Fate {
    Fate { lost: b[i].lost, space: b[i].space, gen: b[i].gen, r: b[i].records[z] }
}

/// Every record of every batch of the queue whose keys are kept is `of_queue`, one the controller has taken too: what persistent
/// congestion reads of a batch is read of all of it (RFC 9002 §7.6).
pub open spec fn all_queued(h: Seq<Ev>, a: Seq<Act>, s: LdState, m: Map<PathId, Addr>) -> bool {
    forall|i: int, z: int|
        0 <= i < s.v.backlog.len() && 0 <= z < s.v.backlog[i].records.len() && (live(s.v, rec_fate(s.v.backlog, i, z)) || rec_fate(s.v.backlog, i, z).lost) ==> of_queue(h, a, s, m,
            #[trigger] rec_fate(s.v.backlog, i, z))
}

/// A step's queue holds what was held and what it detects.
#[verifier::spinoff_prover]
pub proof fn lemma_queue_from(a: LdState, act: LdAct, b: LdState, bi: int, z: int)
    requires
        ld_step(a, act, b),
        0 <= bi < b.v.backlog.len(),
        0 <= z < b.v.backlog[bi].records.len(),
    ensures
        (exists|i: int, j: int|
            0 <= i < a.v.backlog.len() && 0 <= j < a.v.backlog[i].records.len() && #[trigger] rec_fate(a.v.backlog, i, j) == rec_fate(b.v.backlog, bi, z))
            || exists|n: int| 0 <= n < detects(a, act).len() && #[trigger] detects(a, act)[n] == rec_fate(b.v.backlog, bi, z),
{
    let (x, y) = (a.v.backlog, b.v.backlog);
    if y.len() > x.len() {
        if bi < x.len() {
            assert(y[bi] == x[bi]);
            assert(rec_fate(x, bi, z) == rec_fate(y, bi, z));
        } else {
            assert(detects(a, act)[z] == rec_fate(y, bi, z));
        }
    } else if act is Pump && a.v.teardown == 0 && x.len() > 0 {
        if y.len() < x.len() {
            assert(y[bi] == x[bi + 1]);
            assert(rec_fate(x, bi + 1, z) == rec_fate(y, bi, z));
        } else {
            assert(y[bi].records == x[bi].records);
            assert(rec_fate(x, bi, z) == rec_fate(y, bi, z));
        }
    } else {
        assert(y =~= x);
        assert(rec_fate(x, bi, z) == rec_fate(y, bi, z));
    }
}

/// The controller's queue of state `s` is the acts'.
pub open spec fn queue_ok(h: Seq<Ev>, a: Seq<Act>, s: LdState, m: Map<PathId, Addr>) -> bool {
    &&& queue_told(a, s)
    &&& batches_in(s, m)
    &&& all_queued(h, a, s, m)
}

/// Every record of every batch that waits for the controller is of a path of the table.
pub open spec fn batches_in(s: LdState, m: Map<PathId, Addr>) -> bool {
    forall|i: int, j: int| 0 <= i < s.v.backlog.len() && 0 <= j < s.v.backlog[i].records.len() ==> m.contains_key(#[trigger] s.v.backlog[i].records[j].path)
}

/// ... and still is after a step whose detected records are.
pub proof fn lemma_batches_still(r: LdRun, i: int, m: Map<PathId, Addr>)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        batches_in(r.at(i), m),
        forall|n: int| 0 <= n < detects(r.at(i), r.steps[i].act).len() ==> m.contains_key(#[trigger] detects(r.at(i), r.steps[i].act)[n].r.path),
    ensures
        batches_in(r.at(i + 1), m),
{
    let on = |p: PathId| m.contains_key(p);
    quic::api_spec::ld_after::lemma_step_at(r, i);
    assert(r.steps[i].to == r.at(i + 1));
    assert(batches_on(r.at(i).v.backlog, on));
    lemma_batches_on(r.at(i), r.steps[i].act, r.at(i + 1), on);
    assert forall|x: int, j: int| 0 <= x < r.at(i + 1).v.backlog.len() && 0 <= j < r.at(i + 1).v.backlog[x].records.len() implies m.contains_key(
        #[trigger] r.at(i + 1).v.backlog[x].records[j].path) by {
        assert(on(r.at(i + 1).v.backlog[x].records[j].path));
    }
}

/// Acts that open nothing, forget nothing and send nothing leave `too_old`.
pub open spec fn quiet_act(y: Act) -> bool {
    y is Counted || y is Persist || y is Pto || y is Lost
}

/// ... as do any that open and forget nothing: a path is confirmed by a packet's own act (`confirms`).
pub open spec fn silent_act(y: Act) -> bool {
    !(y is Opened || y is Dropped || y is Sent)
}

pub proof fn lemma_quiet_push(h: Seq<Ev>, a: Seq<Act>, y: Act, x: Pkt)
    requires
        silent_act(y),
        pkts(h, a.push(y)) == pkts(h, a),
    ensures
        too_old(h, a.push(y), x) == too_old(h, a, x),
{
    let b = a.push(y);
    assert forall|n: int| 0 <= n <= a.len() implies #[trigger] b.take(n) == a.take(n) by {
        assert(b.take(n) =~= a.take(n));
    }
    assert(!confirms(h, b.take(b.len() as int), x.to)) by {
        assert(b.take(b.len() as int) =~= b);
    }
    assert(before_drop(h, b, x) == before_drop(h, a, x)) by {
        if before_drop(h, b, x) {
            let n = choose|n: int| 0 <= n < b.len() && #[trigger] b[n] == (Act::Dropped { to: x.to }) && find_pkt(pkts(h, b.take(n)), x.k, x.pn) is Some;
            assert(n < a.len() && a[n] == b[n] && b.take(n) == a.take(n));
        }
        if before_drop(h, a, x) {
            let n = choose|n: int| 0 <= n < a.len() && #[trigger] a[n] == (Act::Dropped { to: x.to }) && find_pkt(pkts(h, a.take(n)), x.k, x.pn) is Some;
            assert(b[n] == a[n] && b.take(n) == a.take(n));
        }
    }
    if too_old(h, b, x) && !before_drop(h, b, x) {
        let n = choose|n: int| 0 <= n <= b.len() && #[trigger] confirms(h, b.take(n), x.to) && find_pkt(pkts(h, b.take(n)), x.k, x.pn) is Some;
        assert(n <= a.len());
        assert(b.take(n) == a.take(n));
        assert(confirms(h, a.take(n), x.to));
    }
    if too_old(h, a, x) && !before_drop(h, a, x) {
        let n = choose|n: int| 0 <= n <= a.len() && #[trigger] confirms(h, a.take(n), x.to) && find_pkt(pkts(h, a.take(n)), x.k, x.pn) is Some;
        assert(b.take(n) == a.take(n));
        assert(confirms(h, b.take(n), x.to));
    }
}

/// `Counted` and `Persist` send nothing and leave `too_old`.
pub proof fn lemma_quiet_add(h: Seq<Ev>, a: Seq<Act>, ys: Seq<Act>)
    requires
        forall|j: int| 0 <= j < ys.len() ==> silent_act(#[trigger] ys[j]),
    ensures
        pkts(h, a + ys) == pkts(h, a),
        forall|x: Pkt| #[trigger] too_old(h, a + ys, x) == too_old(h, a, x),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        let y = ys.last();
        assert forall|j: int| 0 <= j < zs.len() implies silent_act(#[trigger] zs[j]) by {
            assert(zs[j] == ys[j]);
        }
        lemma_quiet_add(h, a, zs);
        assert(silent_act(ys[ys.len() - 1]));
        assert(a + ys =~= (a + zs).push(y));
        assert(pkts(h, (a + zs).push(y)) == pkts(h, a + zs)) by {
            assert((a + zs).push(y).drop_last() =~= a + zs);
        }
        assert forall|x: Pkt| #[trigger] too_old(h, a + ys, x) == too_old(h, a, x) by {
            lemma_quiet_push(h, a + zs, y, x);
        }
    }
}

/// The controller's step adds only `Counted` and `Persist`.
proof fn lemma_pump_quiet(v: SpecRecovery, w: SpecRecovery, mad: u64, m: Map<PathId, Addr>)
    ensures
        forall|j: int| 0 <= j < pump_acts(v, w, mad, m).len() ==> quiet_act(#[trigger] pump_acts(v, w, mad, m)[j]),
{
    if v.backlog.len() > 0 {
        let b = v.backlog[0];
        crate::home::lemma_persists_only(w, b, m, b.next + 1int);
    }
}

/// The window of one path after the controller takes the record that waits first.
#[verifier::spinoff_prover]
proof fn lemma_pump_one(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>, q: PathId, y: Pkt)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        r.steps[i].act is Pump,
        takes(r.at(i), r.steps[i].act).len() > 0,
        live(r.at(i).v, takes(r.at(i), r.steps[i].act)[0]) || takes(r.at(i), r.steps[i].act)[0].lost,
        addrs_apart(m),
        own_slots(m),
        batches_in(r.at(i), m),
        m.contains_key(q),
        r.at(i).v.cc.contains_key(q),
        same_cwnd(cc(h, a, m[q]), r.at(i).v.cc[q]),
        r.at(i).v.cc.contains_key(takes(r.at(i), r.steps[i].act)[0].r.path),
        find_pkt(pkts(h, a), space_kind(takes(r.at(i), r.steps[i].act)[0].space), takes(r.at(i), r.steps[i].act)[0].r.pn) == Some(y),
        y.counts,
        ({
            let (s, f) = (r.at(i), takes(r.at(i), r.steps[i].act)[0]);
            &&& m.contains_key(f.r.path) && y.to == m[f.r.path]
            &&& y.size as u64 == f.r.size && y.time == f.r.time && y.probe == f.r.path_datagram
            &&& (f.r.epoch == s.v.cc[f.r.path].epoch) == !too_old(h, a, y)
            &&& is_acked(a, y.k, y.pn) == !f.lost
            &&& f.lost ==> last_flight(pkts(h, a)) == s.clock
        }),
    ensures
        ({
            let (s, act, t) = (r.at(i), r.steps[i].act, r.at(i + 1));
            t.v.cc.contains_key(q) && same_cwnd(cc(h, a + step_acts(s, act, r.steps[i].to, m), m[q]), t.v.cc[q])
        }),
{
    hide(cc);
    hide(too_old);
    hide(pkts);
    hide(find_pkt);
    hide(is_acked);
    hide(last_flight);
    let (s, act, t) = (r.at(i), r.steps[i].act, r.at(i + 1));
    let mad = act->Pump_mad;
    let b = s.v.backlog[0];
    lemma_fit(r, i);
    quic::api_spec::ld_after::lemma_step_at(r, i);
    assert(r.steps[i].to == t);
    assert(apart_from(b, m, q)) by {
        assert forall|j: int| 0 <= j < b.records.len() implies (slot_addr(m, (#[trigger] b.records[j]).path) == slot_addr(m, q)) == (b.records[j].path
            == q) by {
            let p = b.records[j].path;
            assert(m.contains_key(s.v.backlog[0].records[j].path));
            assert(slot_addr(m, p) == m[p] && slot_addr(m, q) == m[q]);
            reveal(addrs_apart);
        }
    }
    assert(slot_addr(m, q) == m[q] && slot_addr(m, b.records[b.next as int].path) == m[b.records[b.next as int].path]);
    lemma_pump_window_on(h, a, s.v, t.v, mad, m, q, y, s.clock);
    lemma_cwnd_step_on(r, i, q);
    let declared = b.lost && pc_due(s.v, b) && batch_of(b, b.next + 1int, q) && persists_on(t.v, b, q);
    assert(declares(s, act, t.v, q) == declared) by {
        lemma_declared_batch(b, q, t.v.cc[q], pc_rtt(t.v.rtt[q], b.floor), est_dur(b.est, q, b.mad));
    }
}

/// Persistent congestion of the records a batch has had taken is shown by one of them on the path.
proof fn lemma_declared_batch(b: SpecRecBatch, q: PathId, c: SpecPathCc, rt: quic::api_spec::conn_api::SpecPathRtt, dur: u64)
    requires
        b.next < b.records.len(),
    ensures
        pc_declared(pc_upto(b), q, c, rt, dur) ==> batch_of(b, b.next + 1int, q),
{
    if pc_declared(pc_upto(b), q, c, rt, dur) {
        let u = pc_upto(b);
        let (j, k) = choose|j: int, k: int|
            0 <= j < k < u.len() && pc_eligible(#[trigger] u[j], q, c, rt) && pc_eligible(#[trigger] u[k], q, c, rt) && u[k].time - u[j].time > dur
                && forall|l: int| j < l <= k ==> !(#[trigger] u[l]).acked_before;
        assert(b.records[j].path == q);
    }
}

/// The controller takes the record that waits first, its keys there: every path's window and the queue stay the acts'.
#[verifier::spinoff_prover]
pub proof fn lemma_pump_step(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        r.steps[i].act is Pump,
        takes(r.at(i), r.steps[i].act).len() > 0,
        live(r.at(i).v, takes(r.at(i), r.steps[i].act)[0]) || takes(r.at(i), r.steps[i].act)[0].lost,
        addrs_apart(m),
        own_slots(m),
        batches_in(r.at(i), m),
        apart_all(pkts(h, a)),
        win_all(h, a, r.at(i), m),
        queue_ok(h, a, r.at(i), m),
        takes(r.at(i), r.steps[i].act)[0].lost ==> last_flight(pkts(h, a)) == r.at(i).clock,
    ensures
        ({
            let b = a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m);
            win_all(h, b, r.at(i + 1), m) && queue_ok(h, b, r.at(i + 1), m) && pkts(h, b) == pkts(h, a)
        }),
{
    hide(cc);
    hide(too_old);
    hide(pkts);
    hide(find_pkt);
    hide(is_acked);
    hide(last_flight);
    let (s, act, t) = (r.at(i), r.steps[i].act, r.at(i + 1));
    let ys = step_acts(s, act, r.steps[i].to, m);
    let w = waiting(s.v.backlog);
    let w2 = waiting(t.v.backlog);
    let f = takes(s, act)[0];
    lemma_fate_step(r, i);
    quic::api_spec::ld_after::lemma_step_at(r, i);
    assert(r.steps[i].to == t);
    assert(detects(s, act).len() == 0);
    lemma_batches_still(r, i, m);
    assert(w =~= takes(s, act) + w2) by {
        assert(w + detects(s, act) =~= w);
    }
    assert(w.len() > 0 && w[0] == f);
    assert(told_as(a, w[0]));
    assert(s.v.backlog[0].next < s.v.backlog[0].records.len()) by {
        lemma_fit(r, i);
        reveal(quic::api::recovery::rec_inv);
    }
    assert(f == rec_fate(s.v.backlog, 0, s.v.backlog[0].next as int));
    assert(of_queue(h, a, s, m, rec_fate(s.v.backlog, 0, s.v.backlog[0].next as int)));
    let k = choose|k: int| 0 <= k < pkts(h, a).len() && (#[trigger] pkts(h, a)[k]).k == space_kind(f.space) && pkts(h, a)[k].counts && rec_at(f.r, pkts(h, a)[k], m) && pkts(h, a)[k].size as u64 == f.r.size && pkts(h, a)[k].probe == f.r.path_datagram && (f.r.epoch == s.v.cc[f.r.path].epoch) == !too_old(h, a, pkts(h, a)[k]);
    let y = pkts(h, a)[k];
    crate::settling::lemma_found(pkts(h, a), k);
    assert(ys == pump_acts(s.v, t.v, act->Pump_mad, m));
    lemma_pump_quiet(s.v, t.v, act->Pump_mad, m);
    lemma_quiet_add(h, a, ys);
    assert forall|q: PathId| #[trigger] m.contains_key(q) implies t.v.cc.contains_key(q) && same_cwnd(cc(h, a + ys, m[q]), t.v.cc[q]) by {
        assert(s.v.cc.contains_key(q));
        lemma_pump_one(h, a, r, i, m, q, y);
    }
    assert forall|j: int| 0 <= j < ys.len() implies !((#[trigger] ys[j]) is Acked) by {
        assert(quiet_act(ys[j]));
    }
    lemma_told_on(a, r, i, ys);
    assert forall|bi: int, z: int|
        0 <= bi < t.v.backlog.len() && 0 <= z < t.v.backlog[bi].records.len() && (live(t.v, rec_fate(t.v.backlog, bi, z)) || rec_fate(t.v.backlog, bi, z).lost) implies of_queue(h, a + ys, t, m,
            #[trigger] rec_fate(t.v.backlog, bi, z)) by {
        let g = rec_fate(t.v.backlog, bi, z);
        lemma_queue_from(s, act, t, bi, z);
        assert(of_queue(h, a, s, m, g));
        lemma_cwnd_step_on(r, i, g.r.path);
        let j = choose|j: int| 0 <= j < pkts(h, a).len() && (#[trigger] pkts(h, a)[j]).k == space_kind(g.space) && pkts(h, a)[j].counts && rec_at(g.r, pkts(h, a)[j], m) && pkts(h, a)[j].size as u64 == g.r.size && pkts(h, a)[j].probe == g.r.path_datagram && (g.r.epoch == s.v.cc[g.r.path].epoch) == !too_old(h, a, pkts(h, a)[j]);
        assert(too_old(h, a + ys, pkts(h, a)[j]) == too_old(h, a, pkts(h, a)[j]));
    }
}

/// `Pto` and `Lost` acts move no window: a loss moves one when the controller takes it.
proof fn lemma_pto_win(h: Seq<Ev>, a: Seq<Act>, ys: Seq<Act>, to: Addr)
    requires
        forall|j: int| 0 <= j < ys.len() ==> (#[trigger] ys[j]) is Pto || ys[j] is Lost,
    ensures
        cc(h, a + ys, to) == cc(h, a, to),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert forall|j: int| 0 <= j < zs.len() implies (#[trigger] zs[j]) is Pto || zs[j] is Lost by {
            assert(zs[j] == ys[j]);
        }
        lemma_pto_win(h, a, zs, to);
        assert(ys[ys.len() - 1] is Pto || ys[ys.len() - 1] is Lost);
        assert((a + ys).drop_last() =~= a + zs);
        assert((a + ys).last() == ys.last());
    }
}

/// A step that detects nothing, hands the controller nothing under live keys and starts no estimator: every path's window and the queue
/// stay the acts'.
#[verifier::spinoff_prover]
pub proof fn lemma_still_step(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        !(r.steps[i].act is Reset),
        detects(r.at(i), r.steps[i].act).len() == 0,
        takes(r.at(i), r.steps[i].act).len() > 0 ==> !live(r.at(i).v, takes(r.at(i), r.steps[i].act)[0]) && !takes(r.at(i), r.steps[i].act)[0].lost,
        win_all(h, a, r.at(i), m),
        queue_ok(h, a, r.at(i), m),
    ensures
        ({
            let b = a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m);
            win_all(h, b, r.at(i + 1), m) && queue_ok(h, b, r.at(i + 1), m) && pkts(h, b) == pkts(h, a)
        }),
{
    hide(cc);
    hide(too_old);
    hide(pkts);
    hide(is_acked);
    let (s, act, t) = (r.at(i), r.steps[i].act, r.at(i + 1));
    let ys = step_acts(s, act, r.steps[i].to, m);
    let w = waiting(s.v.backlog);
    let w2 = waiting(t.v.backlog);
    let p = takes(s, act);
    lemma_fate_step(r, i);
    lemma_fit(r, i);
    quic::api_spec::ld_after::lemma_step_at(r, i);
    lemma_batches_still(r, i, m);
    assert(r.steps[i].to == t);
    assert(w =~= p + w2) by {
        assert(w + detects(s, act) =~= w);
    }
    assert(forall|j: int| 0 <= j < ys.len() ==> (#[trigger] ys[j]) is Pto) by {
        lemma_still_acts(r, i, m);
    }
    assert forall|j: int| 0 <= j < ys.len() implies quiet_act(#[trigger] ys[j]) && !(ys[j] is Acked) by {
        assert(ys[j] is Pto);
    }
    lemma_quiet_add(h, a, ys);
    assert forall|q: PathId| #[trigger] m.contains_key(q) implies t.v.cc.contains_key(q) && same_cwnd(cc(h, a + ys, m[q]), t.v.cc[q]) by {
        assert(s.v.cc.contains_key(q));
        lemma_cwnd_step_on(r, i, q);
        lemma_pto_win(h, a, ys, m[q]);
    }
    lemma_told_on(a, r, i, ys);
    assert forall|bi: int, z: int|
        0 <= bi < t.v.backlog.len() && 0 <= z < t.v.backlog[bi].records.len() && (live(t.v, rec_fate(t.v.backlog, bi, z)) || rec_fate(t.v.backlog, bi, z).lost) implies of_queue(h, a + ys, t, m,
            #[trigger] rec_fate(t.v.backlog, bi, z)) by {
        let g = rec_fate(t.v.backlog, bi, z);
        lemma_queue_from(s, act, t, bi, z);
        assert(of_queue(h, a, s, m, g));
        lemma_cwnd_step_on(r, i, g.r.path);
        let j = choose|j: int| 0 <= j < pkts(h, a).len() && (#[trigger] pkts(h, a)[j]).k == space_kind(g.space) && pkts(h, a)[j].counts && rec_at(g.r, pkts(h, a)[j], m) && pkts(h, a)[j].size as u64 == g.r.size && pkts(h, a)[j].probe == g.r.path_datagram && (g.r.epoch == s.v.cc[g.r.path].epoch) == !too_old(h, a, pkts(h, a)[j]);
        assert(too_old(h, a + ys, pkts(h, a)[j]) == too_old(h, a, pkts(h, a)[j]));
    }
}

/// Such a step's acts are at most a `Pto`.
proof fn lemma_still_acts(r: LdRun, i: int, m: Map<PathId, Addr>)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        detects(r.at(i), r.steps[i].act).len() == 0,
        takes(r.at(i), r.steps[i].act).len() > 0 ==> !live(r.at(i).v, takes(r.at(i), r.steps[i].act)[0]) && !takes(r.at(i), r.steps[i].act)[0].lost,
    ensures
        forall|j: int| 0 <= j < step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m).len() ==> (#[trigger] step_acts(
            r.at(i), r.steps[i].act, r.steps[i].to, m)[j]) is Pto,
{
    lemma_fit(r, i);
    quic::api_spec::ld_after::lemma_step_at(r, i);
    let (s, act) = (r.at(i), r.steps[i].act);
}

/// A loss pass: what it detects waits for the controller as the acts, `Lost`, say; no window moves until the controller takes it. Each
/// detected record was in flight, so `of_queue` holds of it (`paths_fated::of_tab`).
#[verifier::spinoff_prover]
pub proof fn lemma_loss_step(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        r.steps[i].act is Lost || r.steps[i].act is Evicted,
        detects(r.at(i), r.steps[i].act).len() > 0,
        agrees(a, r, i),
        win_all(h, a, r.at(i), m),
        queue_ok(h, a, r.at(i), m),
        forall|n: int| 0 <= n < detects(r.at(i), r.steps[i].act).len() ==> of_queue(h, a, r.at(i), m, #[trigger] detects(r.at(i), r.steps[i].act)[n]),
    ensures
        ({
            let b = a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m);
            win_all(h, b, r.at(i + 1), m) && queue_ok(h, b, r.at(i + 1), m) && pkts(h, b) == pkts(h, a)
        }),
{
    hide(cc);
    hide(too_old);
    hide(pkts);
    hide(is_acked);
    let (s, act, t) = (r.at(i), r.steps[i].act, r.at(i + 1));
    let ys = step_acts(s, act, r.steps[i].to, m);
    let w = waiting(s.v.backlog);
    let w2 = waiting(t.v.backlog);
    let d = detects(s, act);
    lemma_fate_step(r, i);
    lemma_fit(r, i);
    quic::api_spec::ld_after::lemma_step_at(r, i);
    assert forall|n: int| 0 <= n < d.len() implies m.contains_key(#[trigger] d[n].r.path) by {
        assert(of_queue(h, a, s, m, d[n]));
    }
    lemma_batches_still(r, i, m);
    assert(takes(s, act).len() == 0);
    assert(w2 =~= w + d) by {
        assert(takes(s, act) + w2 =~= w2);
    }
    assert(ys =~= Seq::new(d.len(), |n: int| verdict(d[n], s.v.rtt, act_mad(act))));
    assert(forall|n: int| 0 <= n < d.len() ==> (#[trigger] d[n]).lost);
    assert forall|j: int| 0 <= j < ys.len() implies (#[trigger] ys[j]) is Lost by {
        assert(ys[j] == verdict(d[j], s.v.rtt, act_mad(act)));
        assert(d[j].lost);
    }
    assert forall|j: int| 0 <= j < ys.len() implies quiet_act(#[trigger] ys[j]) by {
        assert(ys[j] is Lost);
    }
    assert forall|j: int| 0 <= j < ys.len() implies (#[trigger] ys[j]) is Pto || ys[j] is Lost by {
        assert(ys[j] is Lost);
    }
    lemma_quiet_add(h, a, ys);
    assert forall|q: PathId| #[trigger] m.contains_key(q) implies t.v.cc.contains_key(q) && same_cwnd(cc(h, a + ys, m[q]), t.v.cc[q]) by {
        assert(s.v.cc.contains_key(q));
        lemma_cwnd_step_on(r, i, q);
        lemma_pto_win(h, a, ys, m[q]);
    }
    lemma_told_detect(a, r, i, ys);
    assert forall|bi: int, z: int|
        0 <= bi < t.v.backlog.len() && 0 <= z < t.v.backlog[bi].records.len() && (live(t.v, rec_fate(t.v.backlog, bi, z)) || rec_fate(t.v.backlog, bi, z).lost) implies of_queue(h, a + ys, t, m,
            #[trigger] rec_fate(t.v.backlog, bi, z)) by {
        let g = rec_fate(t.v.backlog, bi, z);
        lemma_queue_from(s, act, t, bi, z);
        assert(of_queue(h, a, s, m, g)) by {
            if exists|n: int| 0 <= n < d.len() && #[trigger] d[n] == g {
                let n = choose|n: int| 0 <= n < d.len() && #[trigger] d[n] == g;
                assert(of_queue(h, a, s, m, d[n]));
            }
        }
        lemma_cwnd_step_on(r, i, g.r.path);
        let j = choose|j: int| 0 <= j < pkts(h, a).len() && (#[trigger] pkts(h, a)[j]).k == space_kind(g.space) && pkts(h, a)[j].counts && rec_at(g.r, pkts(h, a)[j], m) && pkts(h, a)[j].size as u64 == g.r.size && pkts(h, a)[j].probe == g.r.path_datagram && (g.r.epoch == s.v.cc[g.r.path].epoch) == !too_old(h, a, pkts(h, a)[j]);
        assert(too_old(h, a + ys, pkts(h, a)[j]) == too_old(h, a, pkts(h, a)[j]));
    }
}

/// The acts of a step that detects: a verdict for each packet, none of which opens, forgets or sends.
#[verifier::spinoff_prover]
proof fn lemma_detect_acts(s: LdState, act: LdAct, t: LdState, ys: Seq<Act>, m: Map<PathId, Addr>)
    requires
        ld_step(s, act, t),
        detects(s, act).len() > 0,
        ys == step_acts(s, act, t, m),
    ensures
        ys == Seq::new(detects(s, act).len(), |n: int| verdict(detects(s, act)[n], s.v.rtt, act_mad(act))),
        forall|j: int| 0 <= j < ys.len() ==> silent_act(#[trigger] ys[j]),
{
    let d = detects(s, act);
    assert(ys =~= Seq::new(d.len(), |n: int| verdict(d[n], s.v.rtt, act_mad(act)))) by {
        assert forall|k: quic::payload::PacketKind| #[trigger] space_kind(sp(k) as nat) == k by {}
    }
    assert forall|j: int| 0 <= j < ys.len() implies silent_act(#[trigger] ys[j]) by {
        assert(ys[j] == verdict(d[j], s.v.rtt, act_mad(act)));
    }
}

/// A record that waits, of the acts before a step that detects, is of the acts after it.
#[verifier::spinoff_prover]
proof fn lemma_queue_moved(h: Seq<Ev>, a: Seq<Act>, ys: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>, g: Fate)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        r.steps[i].act is Acked || r.steps[i].act is Lost || r.steps[i].act is Evicted,
        of_queue(h, a, r.at(i), m, g),
        pkts(h, a + ys) == pkts(h, a),
        forall|j: int| 0 <= j < pkts(h, a).len() ==> too_old(h, a + ys, #[trigger] pkts(h, a)[j]) == too_old(h, a, pkts(h, a)[j]),
    ensures
        of_queue(h, a + ys, r.at(i + 1), m, g),
{
    hide(too_old);
    hide(pkts);
    let (s, t) = (r.at(i), r.at(i + 1));
    assert(s.v.cc.contains_key(g.r.path));
    lemma_cwnd_step_on(r, i, g.r.path);
    let j = choose|j: int| 0 <= j < pkts(h, a).len() && (#[trigger] pkts(h, a)[j]).k == space_kind(g.space) && pkts(h, a)[j].counts && rec_at(g.r, pkts(h, a)[j], m) && pkts(h, a)[j].size as u64 == g.r.size && pkts(h, a)[j].probe == g.r.path_datagram && (g.r.epoch == s.v.cc[g.r.path].epoch) == !too_old(h, a, pkts(h, a)[j]);
    assert(too_old(h, a + ys, pkts(h, a)[j]) == too_old(h, a, pkts(h, a)[j]));
}

/// What waits after a step that detects is what waited, then what it detected.
proof fn lemma_waiting_detects(r: LdRun, i: int, m: Map<PathId, Addr>)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        r.steps[i].act is Acked || r.steps[i].act is Lost || r.steps[i].act is Evicted,
        batches_in(r.at(i), m),
        forall|n: int| 0 <= n < detects(r.at(i), r.steps[i].act).len() ==> m.contains_key(#[trigger] detects(r.at(i), r.steps[i].act)[n].r.path),
    ensures
        waiting(r.at(i + 1).v.backlog) =~= waiting(r.at(i).v.backlog) + detects(r.at(i), r.steps[i].act),
        batches_in(r.at(i + 1), m),
{
    let (s, act, t) = (r.at(i), r.steps[i].act, r.at(i + 1));
    assert(takes(s, act).len() == 0);
    lemma_fate_step(r, i);
    lemma_fit(r, i);
    lemma_batches_still(r, i, m);
    assert(takes(s, act) + waiting(t.v.backlog) =~= waiting(t.v.backlog));
}

/// ... and through any step that detects, an acknowledgement's too: what it detects waits as the acts' record of it. Its acts
/// confirm no path, so no record changes its age, and it renews no epoch.
pub proof fn lemma_detect_queue(h: Seq<Ev>, a: Seq<Act>, ys: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        detects(r.at(i), r.steps[i].act).len() > 0,
        agrees(a, r, i),
        queue_ok(h, a, r.at(i), m),
        ys == step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m),
        forall|n: int| 0 <= n < detects(r.at(i), r.steps[i].act).len() ==> of_queue(h, a, r.at(i), m, #[trigger] detects(r.at(i), r.steps[i].act)[n]),
    ensures
        queue_ok(h, a + ys, r.at(i + 1), m),
{
    hide(too_old);
    hide(pkts);
    hide(is_acked);
    let (s, act, t) = (r.at(i), r.steps[i].act, r.at(i + 1));
    let w = waiting(s.v.backlog);
    let w2 = waiting(t.v.backlog);
    let d = detects(s, act);
    assert(act is Acked || act is Lost || act is Evicted);
    assert(takes(s, act).len() == 0);
    lemma_fate_step(r, i);
    lemma_fit(r, i);
    quic::api_spec::ld_after::lemma_step_at(r, i);
    assert(r.steps[i].to == t);
    lemma_detect_acts(s, act, t, ys, m);
    lemma_quiet_add(h, a, ys);
    assert forall|n: int| 0 <= n < d.len() implies m.contains_key(#[trigger] d[n].r.path) by {
        assert(of_queue(h, a, s, m, d[n]));
    }
    lemma_waiting_detects(r, i, m);
    lemma_told_detect(a, r, i, ys);
    assert forall|bi: int, z: int|
        0 <= bi < t.v.backlog.len() && 0 <= z < t.v.backlog[bi].records.len() && (live(t.v, rec_fate(t.v.backlog, bi, z)) || rec_fate(t.v.backlog, bi, z).lost) implies of_queue(h, a + ys, t, m,
            #[trigger] rec_fate(t.v.backlog, bi, z)) by {
        let g = rec_fate(t.v.backlog, bi, z);
        lemma_queue_from(s, act, t, bi, z);
        assert(of_queue(h, a, s, m, g)) by {
            if exists|n: int| 0 <= n < d.len() && #[trigger] d[n] == g {
                let n = choose|n: int| 0 <= n < d.len() && #[trigger] d[n] == g;
                assert(of_queue(h, a, s, m, d[n]));
            }
        }
        lemma_queue_moved(h, a, ys, r, i, m, g);
    }
}

/// A detection's acts send, open and forget nothing.
pub proof fn lemma_detect_still(h: Seq<Ev>, a: Seq<Act>, ys: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>)
    requires
        0 <= i < r.steps.len(),
        r.steps[i].act is Acked || r.steps[i].act is Lost || r.steps[i].act is Evicted,
        ys == step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m),
    ensures
        pkts(h, a + ys) == pkts(h, a),
        forall|x: Pkt| #[trigger] too_old(h, a + ys, x) == too_old(h, a, x),
{
    assert forall|j: int| 0 <= j < ys.len() implies silent_act(#[trigger] ys[j]) by {}
    lemma_quiet_add(h, a, ys);
}

} // verus!
