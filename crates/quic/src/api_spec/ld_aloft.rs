//! A path's bytes in flight are those of the packets sent and not yet taken by its congestion controller (`lemma_load`; RFC 9002 B.2):
//! each packet that waits for the controller is one that the steps sent, no two of those are one, and none is still in flight
//! (`queued_ok`). Of a connection with one path, for the layers above, which know the packets and not the counters.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::conn_api::*;
use super::ld_fate::*;
use super::ld_fold::{detects, takes, waiting, Fate};
use super::ld_gone::given_up;
use super::ld_late::lemma_sent_apart;
use super::ld_path::{homed, lemma_homed, lemma_unreset, unreset};
use super::ld_run::*;
use super::ld_thm::*;
use crate::api::recovery::*;
use crate::datagram::PathId;
use crate::payload::PacketKind;

verus! {

pub open spec fn n_sent(r: LdRun, i: int) -> int {
    sents(r.steps.take(i)).len() as int
}

/// `f` waits for the controller under live keys.
pub open spec fn queued(s: LdState, f: Fate) -> bool {
    exists|n: int| 0 <= n < waiting(s.v.backlog).len() && #[trigger] waiting(s.v.backlog)[n] == f && live(s.v, f)
}

/// Packet `pn` of `k` counts in flight in `s`: it is in flight, or it waits for the controller.
pub open spec fn aboard(s: LdState, k: PacketKind, pn: u64) -> bool {
    holds(s.fl[sp(k)], pn) || exists|n: int| 0 <= n < waiting(s.v.backlog).len() && (#[trigger] waiting(s.v.backlog)[n]).space == sp(k)
        && waiting(s.v.backlog)[n].r.pn == pn && live(s.v, waiting(s.v.backlog)[n])
}

/// The packet `f` is the `x`th sent.
pub open spec fn is_sent(r: LdRun, x: int, f: Fate) -> bool {
    0 <= x < sents(r.steps).len() && sp(sents(r.steps)[x].0) == f.space && same_packet(sents(r.steps)[x].1, f.r)
}

/// What waits after `i` steps was sent by then, in a space whose keys were there.
pub open spec fn queued_sent(r: LdRun, i: int, w: Seq<Fate>) -> bool {
    forall|n: int| 0 <= n < w.len() ==> (#[trigger] w[n]).space < 3 && w[n].gen == 0 && exists|x: int| 0 <= x < n_sent(r, i) && #[trigger] is_sent(r, x, w[n])
}

/// No packet waits twice under live keys.
pub open spec fn queued_once(s: LdState, w: Seq<Fate>) -> bool {
    forall|m: int, n: int| 0 <= m < n < w.len() && live(s.v, w[m]) && live(s.v, w[n]) && (#[trigger] w[m]).space == (#[trigger] w[n]).space
        ==> w[m].r.pn != w[n].r.pn
}

/// Nor is it in flight.
pub open spec fn queued_only(s: LdState, w: Seq<Fate>) -> bool {
    forall|n: int| 0 <= n < w.len() && live(s.v, w[n]) ==> !holds(s.fl[(#[trigger] w[n]).space as int], w[n].r.pn)
}

#[verifier::opaque]
pub open spec fn queued_ok(r: LdRun, i: int) -> bool {
    let w = waiting(r.at(i).v.backlog);
    queued_sent(r, i, w) && queued_once(r.at(i), w) && queued_only(r.at(i), w)
}

pub proof fn lemma_sents_in(r: LdRun, i: int, x: int)
    requires
        0 <= i <= r.steps.len(),
        0 <= x < n_sent(r, i),
    ensures
        n_sent(r, i) <= sents(r.steps).len(),
        sents(r.steps.take(i))[x] == sents(r.steps)[x],
{
    let n = r.steps.len() as int;
    lemma_sents_grow(r.steps, i, n);
    assert(r.steps.take(n) =~= r.steps);
    assert(sents(r.steps).take(n_sent(r, i))[x] == sents(r.steps)[x]);
}

/// The packet in flight `y` at step `i` is one sent by then.
pub proof fn lemma_in_sents(r: LdRun, i: int, k: PacketKind, y: int) -> (x: int)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
        0 <= y < r.at(i).fl[sp(k)].len(),
    ensures
        0 <= x < n_sent(r, i) <= sents(r.steps).len(),
        sents(r.steps)[x].0 == k,
        same_packet(sents(r.steps)[x].1, r.at(i).fl[sp(k)][y]),
{
    lemma_flight(r, i, k);
    let f = r.at(i).fl[sp(k)][y];
    assert(sent_before(r, i, k, f));
    let (j, q) = choose|j: int, q: SpecRecord| 0 <= j < i && #[trigger] sent_at(r, j, k, q) && same_packet(q, f);
    let x = n_sent(r, j);
    lemma_sents_take(r.steps, j);
    lemma_sents_grow(r.steps, j + 1, i);
    assert(sents(r.steps.take(j + 1))[x] == (k, q));
    lemma_sents_in(r, j + 1, x);
    lemma_sents_in(r, i, x);
    x
}

/// A packet sent by step `i` has a number spent then.
proof fn lemma_sents_spent(r: LdRun, i: int, x: int)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
        0 <= x < n_sent(r, i),
    ensures
        spent(r, i, sents(r.steps)[x].0, sents(r.steps)[x].1.pn),
    decreases i,
{
    if i == 0 {
        assert(r.steps.take(0).len() == 0);
        reveal_with_fuel(sents, 1);
    } else {
        lemma_sents_take(r.steps, i - 1);
        lemma_sents_in(r, i, x);
        let (k, p) = sents(r.steps)[x];
        if x < n_sent(r, i - 1) {
            lemma_sents_spent(r, i - 1, x);
            lemma_spent(r, i - 1, i, k, p.pn);
        } else {
            assert(act_sent(r.steps[i - 1].act)[x - n_sent(r, i - 1)] == (k, p));
            lemma_sent_spent(r, i - 1, k, p);
        }
    }
}

proof fn lemma_as_k(r: LdRun, x: int, f: Fate, k: PacketKind)
    requires
        is_sent(r, x, f),
        f.space == sp(k),
    ensures
        sents(r.steps)[x].0 == k,
        sents(r.steps)[x].1.pn == f.r.pn,
        sents(r.steps)[x].1.size == f.r.size,
        sents(r.steps)[x].1.time == f.r.time,
        sents(r.steps)[x].1.path == f.r.path,
{
    let q = sents(r.steps)[x].1;
    assert(q.pn == after_acked(q).pn && f.r.pn == after_acked(f.r).pn);
    assert(q.size == after_acked(q).size && f.r.size == after_acked(f.r).size);
    assert(q.time == after_acked(q).time && f.r.time == after_acked(f.r).time);
    assert(q.path == after_acked(q).path && f.r.path == after_acked(f.r).path);
}

pub open spec fn kind_of(i: nat) -> PacketKind {
    if i == 0 {
        PacketKind::Initial
    } else if i == 1 {
        PacketKind::Handshake
    } else {
        PacketKind::OneRtt
    }
}

/// What a step detects was sent.
proof fn lemma_detects_sent(r: LdRun, i: int, m: int) -> (x: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        0 <= m < detects(r.at(i), r.steps[i].act).len(),
    ensures
        0 <= x < n_sent(r, i),
        is_sent(r, x, detects(r.at(i), r.steps[i].act)[m]),
{
    let (a, act, b) = (r.at(i), r.steps[i].act, r.at(i + 1));
    lemma_at(r, i);
    lemma_shaped(r, i);
    lemma_picks(a, act, b);
    let (k, x, y) = picks(a, act)->0;
    let lost = choose|lost: bool| detects(a, act) == #[trigger] super::ld_fold::fates(
        lost,
        sp(k) as nat,
        a.v.space_gen[sp(k)],
        a.fl[sp(k)].subrange(x, y),
    );
    assert(detects(a, act)[m].r == a.fl[sp(k)][x + m]);
    lemma_in_sents(r, i, k, x + m)
}

/// What waits after step `i` waited before it, or the step detected it.
proof fn lemma_queue_from(r: LdRun, i: int, n: int) -> (m: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        0 <= n < waiting(r.at(i + 1).v.backlog).len(),
    ensures
        ({
            let (w, d) = (waiting(r.at(i).v.backlog), detects(r.at(i), r.steps[i].act));
            m == takes(r.at(i), r.steps[i].act).len() + n && 0 <= m < w.len() + d.len() && waiting(r.at(i + 1).v.backlog)[n] == if m < w.len() {
                w[m]
            } else {
                d[m - w.len()]
            }
        }),
{
    lemma_fate_step(r, i);
    let (w, d, t, v) = (
        waiting(r.at(i).v.backlog),
        detects(r.at(i), r.steps[i].act),
        takes(r.at(i), r.steps[i].act),
        waiting(r.at(i + 1).v.backlog),
    );
    assert(v[n] == (t + v)[t.len() + n]);
    assert((w + d)[t.len() + n] == v[n]);
    t.len() + n
}

proof fn lemma_queued_sent(r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        queued_sent(r, i, waiting(r.at(i).v.backlog)),
    ensures
        queued_sent(r, i + 1, waiting(r.at(i + 1).v.backlog)),
{
    let (a, act, b) = (r.at(i), r.steps[i].act, r.at(i + 1));
    let (w, d, v) = (waiting(a.v.backlog), detects(a, act), waiting(b.v.backlog));
    lemma_sents_grow(r.steps, i, i + 1);
    assert forall|n: int| 0 <= n < v.len() implies (#[trigger] v[n]).space < 3 && v[n].gen == 0 && exists|x: int| 0 <= x < n_sent(r, i + 1) && #[trigger] is_sent(r, x, v[n]) by {
        let m = lemma_queue_from(r, i, n);
        if m < w.len() {
            let x = choose|x: int| 0 <= x < n_sent(r, i) && #[trigger] is_sent(r, x, w[m]);
            assert(is_sent(r, x, v[n]));
        } else {
            let e = m - w.len();
            let x = lemma_detects_sent(r, i, e);
            assert(is_sent(r, x, v[n]));
            lemma_fate_step(r, i);
            assert(live(a.v, d[e]) && holds(a.fl[d[e].space as int], d[e].r.pn));
            super::ld_late::lemma_flight_live(r, i, kind_of(d[e].space));
        }
    }
}

proof fn lemma_queued_only(r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        queued_sent(r, i, waiting(r.at(i).v.backlog)),
        queued_only(r.at(i), waiting(r.at(i).v.backlog)),
    ensures
        queued_only(r.at(i + 1), waiting(r.at(i + 1).v.backlog)),
{
    let (a, act, b) = (r.at(i), r.steps[i].act, r.at(i + 1));
    let (w, d, v) = (waiting(a.v.backlog), detects(a, act), waiting(b.v.backlog));
    lemma_fate_step(r, i);
    assert forall|n: int| 0 <= n < v.len() && live(b.v, v[n]) implies !holds(b.fl[(#[trigger] v[n]).space as int], v[n].r.pn) by {
        let m = lemma_queue_from(r, i, n);
        if m < w.len() {
            let k = kind_of(v[n].space);
            assert(sp(k) == v[n].space && live(a.v, w[m]));
            if holds(b.fl[sp(k)], v[n].r.pn) {
                lemma_flight_step(r, i, k, v[n].r.pn);
                let x = choose|x: int| 0 <= x < n_sent(r, i) && #[trigger] is_sent(r, x, w[m]);
                lemma_as_k(r, x, w[m], k);
                lemma_sents_spent(r, i, x);
            }
        }
    }
}

proof fn lemma_queued_once(r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        queued_once(r.at(i), waiting(r.at(i).v.backlog)),
        queued_only(r.at(i), waiting(r.at(i).v.backlog)),
    ensures
        queued_once(r.at(i + 1), waiting(r.at(i + 1).v.backlog)),
{
    let (a, act, b) = (r.at(i), r.steps[i].act, r.at(i + 1));
    let (w, d, v) = (waiting(a.v.backlog), detects(a, act), waiting(b.v.backlog));
    lemma_fate_step(r, i);
    assert forall|m: int, n: int| 0 <= m < n < v.len() && live(b.v, v[m]) && live(b.v, v[n]) && (#[trigger] v[m]).space == (#[trigger] v[n]).space
        implies v[m].r.pn != v[n].r.pn by {
        assert(live(a.v, v[m]) && live(a.v, v[n]));
        let (x, y) = (lemma_queue_from(r, i, m), lemma_queue_from(r, i, n));
        if y < w.len() {
            assert(w[x].r.pn != w[y].r.pn);
        } else if x < w.len() {
            assert(holds(a.fl[d[y - w.len()].space as int], v[n].r.pn));
            assert(!holds(a.fl[w[x].space as int], w[x].r.pn));
        } else {
            assert(d[x - w.len()].r.pn != d[y - w.len()].r.pn);
        }
    }
}

/// Everything that waits was sent by then, each packet once, and is no more in flight.
pub proof fn lemma_queued_ok(r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
    ensures
        queued_ok(r, i),
    decreases i,
{
    if i == 0 {
        reveal(queued_ok);
        assert(waiting(r.at(0).v.backlog).len() == 0);
    } else {
        lemma_queued_ok(r, i - 1);
        reveal(queued_ok);
        lemma_queued_sent(r, i - 1);
        lemma_queued_only(r, i - 1);
        lemma_queued_once(r, i - 1);
    }
}

// =====================================================================================================================
// The sum
// =====================================================================================================================

pub open spec fn weight(r: LdRun, s: LdState, k: PacketKind, x: int) -> nat {
    let p = sents(r.steps)[x];
    if p.0 == k && aboard(s, k, p.1.pn) {
        p.1.size as nat
    } else {
        0
    }
}

/// The bytes of space `k` that count in flight in `s`, of the first `n` packets sent.
pub open spec fn load(r: LdRun, s: LdState, k: PacketKind, n: int) -> nat
    decreases n,
{
    if n <= 0 {
        0
    } else {
        load(r, s, k, n - 1) + weight(r, s, k, n - 1)
    }
}

proof fn lemma_load_same(r: LdRun, s: LdState, t: LdState, k: PacketKind, n: int)
    requires
        forall|x: int| 0 <= x < n ==> #[trigger] weight(r, t, k, x) == weight(r, s, k, x),
    ensures
        load(r, t, k, n) == load(r, s, k, n),
    decreases n,
{
    if n > 0 {
        lemma_load_same(r, s, t, k, n - 1);
    }
}

/// All but packet `y` weigh the same.
proof fn lemma_load_but(r: LdRun, s: LdState, t: LdState, k: PacketKind, n: int, y: int)
    requires
        0 <= y < n,
        forall|x: int| 0 <= x < n && x != y ==> #[trigger] weight(r, t, k, x) == weight(r, s, k, x),
        weight(r, t, k, y) == 0,
    ensures
        load(r, t, k, n) + weight(r, s, k, y) == load(r, s, k, n),
    decreases n,
{
    if y == n - 1 {
        lemma_load_same(r, s, t, k, n - 1);
    } else {
        lemma_load_but(r, s, t, k, n - 1, y);
    }
}

proof fn lemma_load_none(r: LdRun, s: LdState, k: PacketKind, n: int)
    requires
        forall|pn: u64| !#[trigger] aboard(s, k, pn),
    ensures
        load(r, s, k, n) == 0,
    decreases n,
{
    if n > 0 {
        lemma_load_none(r, s, k, n - 1);
    }
}

/// Packet `x`, sent before step `i` from space `k`, whose keys stay, is not the one that the controller takes.
pub open spec fn untaken(r: LdRun, i: int, k: PacketKind, x: int) -> bool {
    &&& 0 <= i < r.steps.len()
    &&& 0 <= x < n_sent(r, i)
    &&& sents(r.steps)[x].0 == k
    &&& r.at(i + 1).v.space_gen[sp(k)] == r.at(i).v.space_gen[sp(k)]
    &&& r.at(i).v.space_gen[sp(k)] == 0
    &&& takes(r.at(i), r.steps[i].act).len() == 0 || takes(r.at(i), r.steps[i].act)[0].space != sp(k) || takes(r.at(i), r.steps[i].act)[0].r.pn
        != sents(r.steps)[x].1.pn || !live(r.at(i).v, takes(r.at(i), r.steps[i].act)[0])
}

proof fn lemma_aboard_back(r: LdRun, i: int, k: PacketKind, x: int)
    requires
        ld_ok(r),
        untaken(r, i, k, x),
        aboard(r.at(i + 1), k, sents(r.steps)[x].1.pn),
    ensures
        aboard(r.at(i), k, sents(r.steps)[x].1.pn),
{
    let (a, act, b) = (r.at(i), r.steps[i].act, r.at(i + 1));
    let (w, d, t, v) = (waiting(a.v.backlog), detects(a, act), takes(a, act), waiting(b.v.backlog));
    let pn = sents(r.steps)[x].1.pn;
    lemma_fate_step(r, i);
    let c = t.len() as int;
    if holds(b.fl[sp(k)], pn) {
        lemma_flight_step(r, i, k, pn);
        lemma_sents_spent(r, i, x);
    } else {
        let n = choose|n: int| 0 <= n < v.len() && (#[trigger] v[n]).space == sp(k) && v[n].r.pn == pn && live(b.v, v[n]);
        assert(v[n] == (t + v)[c + n]);
        assert((w + d)[c + n] == v[n]);
        if c + n < w.len() {
            assert(w[c + n] == v[n]);
        } else {
            assert(d[c + n - w.len()] == v[n]);
        }
    }
}

proof fn lemma_aboard_on(r: LdRun, i: int, k: PacketKind, x: int)
    requires
        ld_ok(r),
        untaken(r, i, k, x),
        aboard(r.at(i), k, sents(r.steps)[x].1.pn),
    ensures
        aboard(r.at(i + 1), k, sents(r.steps)[x].1.pn),
{
    let (a, act, b) = (r.at(i), r.steps[i].act, r.at(i + 1));
    let (w, d, t, v) = (waiting(a.v.backlog), detects(a, act), takes(a, act), waiting(b.v.backlog));
    let pn = sents(r.steps)[x].1.pn;
    let c = t.len() as int;
    if !holds(b.fl[sp(k)], pn) {
        lemma_fate_step(r, i);
        assert(c <= 1);
        if holds(a.fl[sp(k)], pn) {
            lemma_sents_grow(r.steps, i, i + 1);
            lemma_sents_in(r, i + 1, x);
            assert(sent_in(r, i + 1, k, pn));
            lemma_left_step(r, i, k, pn);
            let m = choose|m: int| 0 <= m < d.len() && (#[trigger] d[m]).space == sp(k) && d[m].r.pn == pn;
            assert((w + d)[w.len() + m] == d[m]);
            assert(c == 0 || w.len() > 0);
            assert((t + v)[w.len() + m] == v[w.len() + m - c]);
        } else {
            let n = choose|n: int| 0 <= n < w.len() && (#[trigger] w[n]).space == sp(k) && w[n].r.pn == pn && live(a.v, w[n]);
            assert((w + d)[n] == w[n]);
            if c > n {
                assert(t[0] == (t + v)[0] && n == 0);
            } else {
                assert((t + v)[n] == v[n - c]);
            }
        }
    }
}

/// Neither a step of the packets sent before it, nor what it detects, changes what counts, but for the packet the controller takes and the
/// space given up.
proof fn lemma_aboard_step(r: LdRun, i: int, k: PacketKind, x: int)
    requires
        ld_ok(r),
        untaken(r, i, k, x),
    ensures
        aboard(r.at(i + 1), k, sents(r.steps)[x].1.pn) == aboard(r.at(i), k, sents(r.steps)[x].1.pn),
{
    if aboard(r.at(i), k, sents(r.steps)[x].1.pn) {
        lemma_aboard_on(r, i, k, x);
    } else if aboard(r.at(i + 1), k, sents(r.steps)[x].1.pn) {
        lemma_aboard_back(r, i, k, x);
    }
}

/// What a step does to a space's bytes.
#[verifier::spinoff_prover]
proof fn lemma_bytes_step(a: LdState, act: LdAct, b: LdState, z: PathId, k: PacketKind)
    requires
        ld_step(a, act, b),
        rec_inv(a.v),
        a.v.cc.dom() == set![z],
        !(act is Reset) && !(act is Path),
    ensures
        match act {
            LdAct::Sent { k: k2, r, .. } => r.path == z && sb(b.v, sp(k), z) == if k2 == k {
                (sb(a.v, sp(k), z) + r.size) as u64
            } else {
                sb(a.v, sp(k), z)
            },
            LdAct::Discard { k: k2 } => sb(b.v, sp(k), z) == if k2 == k {
                0
            } else {
                sb(a.v, sp(k), z)
            },
            _ => takes(a, act).len() == 0 && sb(b.v, sp(k), z) == sb(a.v, sp(k), z) || takes(a, act).len() == 1 && ({
                let f = takes(a, act)[0];
                sb(b.v, sp(k), z) == if live(a.v, f) && f.space == sp(k) && f.r.path == z {
                    sub0(sb(a.v, sp(k), z), f.r.size)
                } else {
                    sb(a.v, sp(k), z)
                }
            }),
        },
        !(act matches LdAct::Discard { k: k2 } && k2 == k) ==> b.v.space_gen[sp(k)] == a.v.space_gen[sp(k)],
        act is Discard && act->Discard_k == k ==> b.v.space_gen[sp(k)] == 1,
{
    assert(set![z].contains(z));
    assert(forall|q: PathId| a.v.cc.contains_key(q) ==> q == z);
}

/// Nothing counts of a space given up.
pub proof fn lemma_not_aboard(r: LdRun, i: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
        queued_ok(r, i),
        given_up(r.at(i), k),
    ensures
        forall|pn: u64| !#[trigger] aboard(r.at(i), k, pn),
{
    reveal(queued_ok);
    if r.at(i).fl[sp(k)].len() > 0 {
        super::ld_late::lemma_flight_live(r, i, k);
    }
}

/// Of a connection with one path, whose estimator never started again, every packet is on it and of its first epoch.
pub proof fn lemma_sents_home(r: LdRun, i: int, z: PathId, x: int)
    requires
        ld_ok(r),
        homed(r, z),
        unreset(r),
        0 <= i <= r.steps.len(),
        0 <= x < n_sent(r, i),
    ensures
        sents(r.steps)[x].1.path == z,
        sents(r.steps)[x].1.epoch == 0,
    decreases i,
{
    if i == 0 {
        assert(r.steps.take(0).len() == 0);
        reveal_with_fuel(sents, 1);
    } else {
        lemma_sents_take(r.steps, i - 1);
        lemma_sents_in(r, i, x);
        if x < n_sent(r, i - 1) {
            lemma_sents_home(r, i - 1, z, x);
        } else {
            assert(act_sent(r.steps[i - 1].act)[x - n_sent(r, i - 1)] == sents(r.steps)[x]);
            lemma_at(r, i - 1);
            lemma_unreset(r, z, i - 1);
            lemma_homed(r, z, i - 1);
        }
    }
}

/// Path `z`'s bytes of space `k` are the packets'.
pub open spec fn loaded(r: LdRun, i: int, z: PathId, k: PacketKind) -> bool {
    load(r, r.at(i), k, n_sent(r, i)) == sb(r.at(i).v, sp(k), z)
}

/// The controller takes the packet `f`.
proof fn lemma_loaded_pump(r: LdRun, i: int, z: PathId, k: PacketKind)
    requires
        ld_ok(r),
        homed(r, z),
        unreset(r),
        0 <= i < r.steps.len(),
        queued_ok(r, i),
        queued_ok(r, i + 1),
        !given_up(r.at(i), k),
        !given_up(r.at(i + 1), k),
        loaded(r, i, z, k),
        takes(r.at(i), r.steps[i].act).len() == 1,
        live(r.at(i).v, takes(r.at(i), r.steps[i].act)[0]),
        takes(r.at(i), r.steps[i].act)[0].space == sp(k),
        n_sent(r, i + 1) == n_sent(r, i),
        ({
            let f = takes(r.at(i), r.steps[i].act)[0];
            sb(r.at(i + 1).v, sp(k), z) == if f.r.path == z {
                sub0(sb(r.at(i).v, sp(k), z), f.r.size)
            } else {
                sb(r.at(i).v, sp(k), z)
            }
        }),
    ensures
        loaded(r, i + 1, z, k),
{
    let (a, act, b, n) = (r.at(i), r.steps[i].act, r.at(i + 1), n_sent(r, i));
    let (w, d, t, v) = (waiting(a.v.backlog), detects(a, act), takes(a, act), waiting(b.v.backlog));
    let f = t[0];
    lemma_fate_step(r, i);
    assert(act is Pump && d.len() == 0);
    assert(w =~= t + v) by {
        assert(w + d =~= w);
    }
    assert(w[0] == f);
    assert(forall|m: int| 0 <= m < v.len() ==> #[trigger] v[m] == w[m + 1]);
    assert(exists|y: int| 0 <= y < n && #[trigger] is_sent(r, y, w[0])) by {
        reveal(queued_ok);
    }
    let y = choose|y: int| 0 <= y < n && #[trigger] is_sent(r, y, w[0]);
    lemma_as_k(r, y, f, k);
    lemma_sents_home(r, i, z, y);
    if n > 0 {
        lemma_sents_in(r, i, y);
    }
    assert(aboard(a, k, f.r.pn));
    assert(!aboard(b, k, f.r.pn)) by {
        reveal(queued_ok);
        assert(!holds(a.fl[sp(k)], f.r.pn));
        if holds(b.fl[sp(k)], f.r.pn) {
            lemma_flight_step(r, i, k, f.r.pn);
            lemma_sents_spent(r, i, y);
        }
        assert forall|m: int| 0 <= m < v.len() && (#[trigger] v[m]).space == sp(k) && live(b.v, v[m]) implies v[m].r.pn != f.r.pn by {
            assert(live(a.v, w[m + 1]));
            assert(w[0].r.pn != w[m + 1].r.pn);
        }
    }
    assert forall|x: int| 0 <= x < n && x != y implies #[trigger] weight(r, b, k, x) == weight(r, a, k, x) by {
        if sents(r.steps)[x].0 == k {
            if sents(r.steps)[x].1.pn == f.r.pn {
                lemma_sents_in(r, i, x);
                lemma_sent_apart(r, x, y);
            }
            lemma_aboard_step(r, i, k, x);
        }
    }
    lemma_load_but(r, a, b, k, n, y);
}

/// Another step.
proof fn lemma_loaded_other(r: LdRun, i: int, z: PathId, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        queued_ok(r, i),
        !given_up(r.at(i), k),
        !given_up(r.at(i + 1), k),
        loaded(r, i, z, k),
        !(r.steps[i].act is Sent),
        takes(r.at(i), r.steps[i].act).len() == 0 || !live(r.at(i).v, takes(r.at(i), r.steps[i].act)[0]) || takes(r.at(i), r.steps[i].act)[0].space != sp(k),
        n_sent(r, i + 1) == n_sent(r, i),
        sb(r.at(i + 1).v, sp(k), z) == sb(r.at(i).v, sp(k), z),
    ensures
        loaded(r, i + 1, z, k),
{
    let (a, b, n) = (r.at(i), r.at(i + 1), n_sent(r, i));
    assert forall|x: int| 0 <= x < n implies #[trigger] weight(r, b, k, x) == weight(r, a, k, x) by {
        if sents(r.steps)[x].0 == k {
            lemma_aboard_step(r, i, k, x);
        }
    }
    lemma_load_same(r, a, b, k, n);
}

/// A packet is sent.
proof fn lemma_loaded_sent(r: LdRun, i: int, z: PathId, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        queued_ok(r, i),
        !given_up(r.at(i), k),
        !given_up(r.at(i + 1), k),
        loaded(r, i, z, k),
        r.steps[i].act is Sent,
        sb(r.at(i + 1).v, sp(k), z) == if r.steps[i].act->Sent_k == k {
            sb(r.at(i).v, sp(k), z) + r.steps[i].act->Sent_r.size
        } else {
            sb(r.at(i).v, sp(k), z) as int
        },
    ensures
        loaded(r, i + 1, z, k),
{
    let (a, act, b, n) = (r.at(i), r.steps[i].act, r.at(i + 1), n_sent(r, i));
    let (k2, p) = (act->Sent_k, act->Sent_r);
    lemma_sents_take(r.steps, i);
    lemma_sents_in(r, i + 1, n);
    assert(sents(r.steps)[n] == (k2, p));
    assert forall|x: int| 0 <= x < n implies #[trigger] weight(r, b, k, x) == weight(r, a, k, x) by {
        if sents(r.steps)[x].0 == k {
            lemma_aboard_step(r, i, k, x);
        }
    }
    lemma_load_same(r, a, b, k, n);
    if k2 == k {
        lemma_at(r, i);
        let fl = b.fl[sp(k)];
        lemma_shaped(r, i);
        assert(fl[fl.len() - 1] == p);
        assert(aboard(b, k, p.pn));
    }
}

proof fn lemma_room(r: LdRun, i: int, z: PathId, k: PacketKind)
    requires
        ld_ok(r),
        homed(r, z),
        0 <= i < r.steps.len(),
        r.steps[i].act is Sent,
        r.steps[i].act->Sent_k == k,
    ensures
        sb(r.at(i).v, sp(k), z) + r.steps[i].act->Sent_r.size <= u64::MAX,
{
    let (a, b, p) = (r.at(i), r.at(i + 1), r.steps[i].act->Sent_r);
    lemma_at(r, i);
    lemma_shaped(r, i);
    lemma_homed(r, z, i);
    lemma_fit(r, i);
    assert(ld_fit(b)) by {
        reveal(ld_ok);
        assert(ld_fit(r.steps[i].to));
    }
    let fl = b.fl[sp(k)];
    assert(fl[fl.len() - 1] == p);
    assert(p.size <= crate::datagram::MAX_DATAGRAM) by {
        reveal(ld_fit);
        assert(crate::rec_link::store_link(b.v, k, fl));
    }
    assert(a.v.cc.contains_key(z)) by {
        assert(set![z].contains(z));
    }
    assert(a.v.cc[z].bytes_in_flight == sb(a.v, 0, z) + sb(a.v, 1, z) + sb(a.v, 2, z));
}

proof fn lemma_loaded_step(r: LdRun, i: int, z: PathId, k: PacketKind)
    requires
        ld_ok(r),
        homed(r, z),
        unreset(r),
        0 <= i < r.steps.len(),
        loaded(r, i, z, k),
    ensures
        loaded(r, i + 1, z, k),
{
    let (a, act, b, n) = (r.at(i), r.steps[i].act, r.at(i + 1), n_sent(r, i));
    lemma_queued_ok(r, i);
    lemma_queued_ok(r, i + 1);
    lemma_at(r, i);
    lemma_homed(r, z, i);
    lemma_fit(r, i);
    assert(!(act is Reset)) by {
        reveal(unreset);
    }
    lemma_bytes_step(a, act, b, z, k);
    lemma_sents_take(r.steps, i);
    super::ld_gone::lemma_gone_step(r, i, k);
    if act is Sent && act->Sent_k == k {
        lemma_room(r, i, z, k);
    }
    if given_up(b, k) {
        lemma_not_aboard(r, i + 1, k);
        lemma_load_none(r, b, k, n_sent(r, i + 1));
        if given_up(a, k) {
            lemma_not_aboard(r, i, k);
            lemma_load_none(r, a, k, n);
            if act is Sent && act->Sent_k == k {
                lemma_sent_live(r, i);
            }
        }
    } else if act is Sent {
        lemma_loaded_sent(r, i, z, k);
    } else {
        assert(sents(r.steps.take(i)) + act_sent(act) =~= sents(r.steps.take(i)));
        let t = takes(a, act);
        if t.len() == 1 && live(a.v, t[0]) && t[0].space == sp(k) {
            lemma_loaded_pump(r, i, z, k);
        } else {
            lemma_loaded_other(r, i, z, k);
        }
    }
}

proof fn lemma_sent_live(r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        r.steps[i].act is Sent,
    ensures
        !given_up(r.at(i), r.steps[i].act->Sent_k),
{
    lemma_at(r, i);
}

proof fn lemma_loaded(r: LdRun, i: int, z: PathId, k: PacketKind)
    requires
        ld_ok(r),
        homed(r, z),
        unreset(r),
        0 <= i <= r.steps.len(),
    ensures
        loaded(r, i, z, k),
    decreases i,
{
    if i == 0 {
        assert(r.steps.take(0).len() == 0);
        reveal_with_fuel(sents, 1);
    } else {
        lemma_loaded(r, i - 1, z, k);
        lemma_loaded_step(r, i - 1, z, k);
    }
}

/// Path `z`'s bytes in flight after `i` steps are those of the packets sent by then that count.
pub proof fn lemma_load(r: LdRun, i: int, z: PathId)
    requires
        ld_ok(r),
        homed(r, z),
        unreset(r),
        0 <= i <= r.steps.len(),
    ensures
        r.at(i).v.cc[z].bytes_in_flight == load(r, r.at(i), PacketKind::Initial, n_sent(r, i)) + load(r, r.at(i), PacketKind::Handshake, n_sent(r, i))
            + load(r, r.at(i), PacketKind::OneRtt, n_sent(r, i)),
{
    lemma_loaded(r, i, z, PacketKind::Initial);
    lemma_loaded(r, i, z, PacketKind::Handshake);
    lemma_loaded(r, i, z, PacketKind::OneRtt);
    lemma_homed(r, z, i);
    if i < r.steps.len() {
        lemma_fit(r, i);
    } else if i > 0 {
        lemma_fit(r, i - 1);
    } else {
        lemma_ld_init_fit(r.first);
        reveal(ld_fit);
    }
    assert(r.at(i).v.cc.contains_key(z)) by {
        assert(set![z].contains(z));
    }
}

/// A packet that waits, told by what the layers above have of it: `x`th sent, on path `z`, its record the one sent.
pub proof fn lemma_waiting_sent(r: LdRun, i: int, z: PathId, n: int) -> (x: int)
    requires
        ld_ok(r),
        homed(r, z),
        unreset(r),
        0 <= i <= r.steps.len(),
        0 <= n < waiting(r.at(i).v.backlog).len(),
    ensures
        0 <= x < n_sent(r, i) <= sents(r.steps).len(),
        is_sent(r, x, waiting(r.at(i).v.backlog)[n]),
        waiting(r.at(i).v.backlog)[n].space < 3,
        sents(r.steps)[x].1.path == z,
        sents(r.steps)[x].1.epoch == 0,
{
    lemma_queued_ok(r, i);
    reveal(queued_ok);
    let f = waiting(r.at(i).v.backlog)[n];
    assert(f.space < 3);
    let x = choose|x: int| 0 <= x < n_sent(r, i) && #[trigger] is_sent(r, x, f);
    lemma_sents_home(r, i, z, x);
    lemma_sents_in(r, i, x);
    x
}

// =====================================================================================================================
// Of several paths
// =====================================================================================================================

pub open spec fn weight_on(r: LdRun, s: LdState, k: PacketKind, q: PathId, x: int) -> nat {
    if sents(r.steps)[x].1.path == q {
        weight(r, s, k, x)
    } else {
        0
    }
}

/// The bytes of space `k` on path `q` that count in flight in `s`, of the first `n` packets sent.
pub open spec fn load_on(r: LdRun, s: LdState, k: PacketKind, q: PathId, n: int) -> nat
    decreases n,
{
    if n <= 0 {
        0
    } else {
        load_on(r, s, k, q, n - 1) + weight_on(r, s, k, q, n - 1)
    }
}

proof fn lemma_on_same(r: LdRun, s: LdState, t: LdState, k: PacketKind, q: PathId, n: int)
    requires
        forall|x: int| 0 <= x < n && sents(r.steps)[x].1.path == q ==> #[trigger] weight(r, t, k, x) == weight(r, s, k, x),
    ensures
        load_on(r, t, k, q, n) == load_on(r, s, k, q, n),
    decreases n,
{
    if n > 0 {
        lemma_on_same(r, s, t, k, q, n - 1);
    }
}

/// All but packet `y`, on path `q`, weigh the same.
proof fn lemma_on_but(r: LdRun, s: LdState, t: LdState, k: PacketKind, q: PathId, n: int, y: int)
    requires
        0 <= y < n,
        sents(r.steps)[y].1.path == q,
        forall|x: int| 0 <= x < n && x != y ==> #[trigger] weight(r, t, k, x) == weight(r, s, k, x),
        weight(r, t, k, y) == 0,
    ensures
        load_on(r, t, k, q, n) + weight(r, s, k, y) == load_on(r, s, k, q, n),
    decreases n,
{
    if y == n - 1 {
        lemma_on_same(r, s, t, k, q, n - 1);
    } else {
        lemma_on_but(r, s, t, k, q, n - 1, y);
    }
}

proof fn lemma_on_none(r: LdRun, s: LdState, k: PacketKind, q: PathId, n: int)
    requires
        forall|pn: u64| !#[trigger] aboard(s, k, pn),
    ensures
        load_on(r, s, k, q, n) == 0,
    decreases n,
{
    if n > 0 {
        lemma_on_none(r, s, k, q, n - 1);
    }
}

/// Path `q`'s bytes of space `k` are the packets'.
pub open spec fn loaded_on(r: LdRun, i: int, q: PathId, k: PacketKind) -> bool {
    load_on(r, r.at(i), k, q, n_sent(r, i)) == sb(r.at(i).v, sp(k), q)
}

/// What a step does to a space's bytes on path `q`.
#[verifier::spinoff_prover]
proof fn lemma_on_bytes_step(a: LdState, act: LdAct, b: LdState, q: PathId, k: PacketKind)
    requires
        ld_step(a, act, b),
        rec_inv(a.v),
    ensures
        match act {
            LdAct::Sent { k: k2, r, .. } => sb(b.v, sp(k), q) == if k2 == k && r.path == q {
                (sb(a.v, sp(k), q) + r.size) as u64
            } else {
                sb(a.v, sp(k), q)
            },
            LdAct::Discard { k: k2 } => sb(b.v, sp(k), q) == if k2 == k {
                0
            } else {
                sb(a.v, sp(k), q)
            },
            _ => takes(a, act).len() == 0 && sb(b.v, sp(k), q) == sb(a.v, sp(k), q) || takes(a, act).len() == 1 && ({
                let f = takes(a, act)[0];
                sb(b.v, sp(k), q) == if live(a.v, f) && f.space == sp(k) && f.r.path == q {
                    sub0(sb(a.v, sp(k), q), f.r.size)
                } else {
                    sb(a.v, sp(k), q)
                }
            }),
        },
        !(act matches LdAct::Discard { k: k2 } && k2 == k) ==> b.v.space_gen[sp(k)] == a.v.space_gen[sp(k)],
        act is Discard && act->Discard_k == k ==> b.v.space_gen[sp(k)] == 1,
{
}

/// The controller takes the packet `f`.
proof fn lemma_on_pump(r: LdRun, i: int, q: PathId, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        queued_ok(r, i),
        queued_ok(r, i + 1),
        !given_up(r.at(i), k),
        !given_up(r.at(i + 1), k),
        loaded_on(r, i, q, k),
        takes(r.at(i), r.steps[i].act).len() == 1,
        live(r.at(i).v, takes(r.at(i), r.steps[i].act)[0]),
        takes(r.at(i), r.steps[i].act)[0].space == sp(k),
        n_sent(r, i + 1) == n_sent(r, i),
        ({
            let f = takes(r.at(i), r.steps[i].act)[0];
            sb(r.at(i + 1).v, sp(k), q) == if f.r.path == q {
                sub0(sb(r.at(i).v, sp(k), q), f.r.size)
            } else {
                sb(r.at(i).v, sp(k), q)
            }
        }),
    ensures
        loaded_on(r, i + 1, q, k),
{
    let (a, act, b, n) = (r.at(i), r.steps[i].act, r.at(i + 1), n_sent(r, i));
    let (w, d, t, v) = (waiting(a.v.backlog), detects(a, act), takes(a, act), waiting(b.v.backlog));
    let f = t[0];
    lemma_fate_step(r, i);
    assert(act is Pump && d.len() == 0);
    assert(w =~= t + v) by {
        assert(w + d =~= w);
    }
    assert(w[0] == f);
    assert(forall|m: int| 0 <= m < v.len() ==> #[trigger] v[m] == w[m + 1]);
    assert(exists|y: int| 0 <= y < n && #[trigger] is_sent(r, y, w[0])) by {
        reveal(queued_ok);
    }
    let y = choose|y: int| 0 <= y < n && #[trigger] is_sent(r, y, w[0]);
    lemma_as_k(r, y, f, k);
    if n > 0 {
        lemma_sents_in(r, i, y);
    }
    assert(aboard(a, k, f.r.pn));
    assert(!aboard(b, k, f.r.pn)) by {
        reveal(queued_ok);
        assert(!holds(a.fl[sp(k)], f.r.pn));
        if holds(b.fl[sp(k)], f.r.pn) {
            lemma_flight_step(r, i, k, f.r.pn);
            lemma_sents_spent(r, i, y);
        }
        assert forall|m: int| 0 <= m < v.len() && (#[trigger] v[m]).space == sp(k) && live(b.v, v[m]) implies v[m].r.pn != f.r.pn by {
            assert(live(a.v, w[m + 1]));
            assert(w[0].r.pn != w[m + 1].r.pn);
        }
    }
    assert forall|x: int| 0 <= x < n && x != y implies #[trigger] weight(r, b, k, x) == weight(r, a, k, x) by {
        if sents(r.steps)[x].0 == k {
            if sents(r.steps)[x].1.pn == f.r.pn {
                lemma_sents_in(r, i, x);
                lemma_sent_apart(r, x, y);
            }
            lemma_aboard_step(r, i, k, x);
        }
    }
    if f.r.path == q {
        lemma_on_but(r, a, b, k, q, n, y);
    } else {
        lemma_on_same(r, a, b, k, q, n);
    }
}

/// Another step.
proof fn lemma_on_other(r: LdRun, i: int, q: PathId, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        queued_ok(r, i),
        !given_up(r.at(i), k),
        !given_up(r.at(i + 1), k),
        loaded_on(r, i, q, k),
        !(r.steps[i].act is Sent),
        takes(r.at(i), r.steps[i].act).len() == 0 || !live(r.at(i).v, takes(r.at(i), r.steps[i].act)[0]) || takes(r.at(i), r.steps[i].act)[0].space != sp(k),
        n_sent(r, i + 1) == n_sent(r, i),
        sb(r.at(i + 1).v, sp(k), q) == sb(r.at(i).v, sp(k), q),
    ensures
        loaded_on(r, i + 1, q, k),
{
    let (a, b, n) = (r.at(i), r.at(i + 1), n_sent(r, i));
    assert forall|x: int| 0 <= x < n implies #[trigger] weight(r, b, k, x) == weight(r, a, k, x) by {
        if sents(r.steps)[x].0 == k {
            lemma_aboard_step(r, i, k, x);
        }
    }
    lemma_on_same(r, a, b, k, q, n);
}

/// A packet is sent.
proof fn lemma_on_sent(r: LdRun, i: int, q: PathId, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        queued_ok(r, i),
        !given_up(r.at(i), k),
        !given_up(r.at(i + 1), k),
        loaded_on(r, i, q, k),
        r.steps[i].act is Sent,
        sb(r.at(i + 1).v, sp(k), q) == if r.steps[i].act->Sent_k == k && r.steps[i].act->Sent_r.path == q {
            sb(r.at(i).v, sp(k), q) + r.steps[i].act->Sent_r.size
        } else {
            sb(r.at(i).v, sp(k), q) as int
        },
    ensures
        loaded_on(r, i + 1, q, k),
{
    let (a, act, b, n) = (r.at(i), r.steps[i].act, r.at(i + 1), n_sent(r, i));
    let (k2, p) = (act->Sent_k, act->Sent_r);
    lemma_sents_take(r.steps, i);
    lemma_sents_in(r, i + 1, n);
    assert(sents(r.steps)[n] == (k2, p));
    assert forall|x: int| 0 <= x < n implies #[trigger] weight(r, b, k, x) == weight(r, a, k, x) by {
        if sents(r.steps)[x].0 == k {
            lemma_aboard_step(r, i, k, x);
        }
    }
    lemma_on_same(r, a, b, k, q, n);
    if k2 == k {
        lemma_at(r, i);
        let fl = b.fl[sp(k)];
        lemma_shaped(r, i);
        assert(fl[fl.len() - 1] == p);
        assert(aboard(b, k, p.pn));
    }
}

/// The bytes of a space on the path of a packet being sent have room for it.
proof fn lemma_on_room(r: LdRun, i: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        r.steps[i].act is Sent,
        r.steps[i].act->Sent_k == k,
    ensures
        sb(r.at(i).v, sp(k), r.steps[i].act->Sent_r.path) + r.steps[i].act->Sent_r.size <= u64::MAX,
{
    let (a, b, p) = (r.at(i), r.at(i + 1), r.steps[i].act->Sent_r);
    lemma_at(r, i);
    lemma_shaped(r, i);
    lemma_fit(r, i);
    assert(ld_fit(b)) by {
        reveal(ld_ok);
        assert(ld_fit(r.steps[i].to));
    }
    let fl = b.fl[sp(k)];
    assert(fl[fl.len() - 1] == p);
    assert(p.size <= crate::datagram::MAX_DATAGRAM) by {
        reveal(ld_fit);
        assert(crate::rec_link::store_link(b.v, k, fl));
    }
    let q = p.path;
    assert(a.v.cc.contains_key(q));
    assert(a.v.cc[q].bytes_in_flight == sb(a.v, 0, q) + sb(a.v, 1, q) + sb(a.v, 2, q));
}

proof fn lemma_on_step(r: LdRun, i: int, q: PathId, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        loaded_on(r, i, q, k),
    ensures
        loaded_on(r, i + 1, q, k),
{
    let (a, act, b, n) = (r.at(i), r.steps[i].act, r.at(i + 1), n_sent(r, i));
    lemma_queued_ok(r, i);
    lemma_queued_ok(r, i + 1);
    lemma_at(r, i);
    lemma_fit(r, i);
    lemma_on_bytes_step(a, act, b, q, k);
    lemma_sents_take(r.steps, i);
    super::ld_gone::lemma_gone_step(r, i, k);
    if act is Sent && act->Sent_k == k {
        lemma_on_room(r, i, k);
    }
    if given_up(b, k) {
        lemma_not_aboard(r, i + 1, k);
        lemma_on_none(r, b, k, q, n_sent(r, i + 1));
        if given_up(a, k) {
            lemma_not_aboard(r, i, k);
            lemma_on_none(r, a, k, q, n);
            if act is Sent && act->Sent_k == k {
                lemma_sent_live(r, i);
            }
        }
    } else if act is Sent {
        lemma_on_sent(r, i, q, k);
    } else {
        assert(sents(r.steps.take(i)) + act_sent(act) =~= sents(r.steps.take(i)));
        let t = takes(a, act);
        if t.len() == 1 && live(a.v, t[0]) && t[0].space == sp(k) {
            lemma_on_pump(r, i, q, k);
        } else {
            lemma_on_other(r, i, q, k);
        }
    }
}

proof fn lemma_loaded_on(r: LdRun, i: int, q: PathId, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
    ensures
        loaded_on(r, i, q, k),
    decreases i,
{
    if i == 0 {
        assert(r.steps.take(0).len() == 0);
        reveal_with_fuel(sents, 1);
    } else {
        lemma_loaded_on(r, i - 1, q, k);
        lemma_on_step(r, i - 1, q, k);
    }
}

/// Of however many paths: path `q`'s bytes in flight after `i` steps are those of the packets sent on it by then that count.
pub proof fn lemma_load_on(r: LdRun, i: int, q: PathId)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
        r.at(i).v.cc.contains_key(q),
    ensures
        r.at(i).v.cc[q].bytes_in_flight == load_on(r, r.at(i), PacketKind::Initial, q, n_sent(r, i)) + load_on(r, r.at(i), PacketKind::Handshake, q, n_sent(r, i))
            + load_on(r, r.at(i), PacketKind::OneRtt, q, n_sent(r, i)),
{
    lemma_loaded_on(r, i, q, PacketKind::Initial);
    lemma_loaded_on(r, i, q, PacketKind::Handshake);
    lemma_loaded_on(r, i, q, PacketKind::OneRtt);
    if i < r.steps.len() {
        lemma_fit(r, i);
    } else if i > 0 {
        lemma_fit(r, i - 1);
    } else {
        lemma_ld_init_fit(r.first);
        reveal(ld_fit);
    }
}

} // verus!
