//! The controller's queue through an ACK frame's run of steps, of a client with several addresses (row mm-rec-paths): each record it
//! detects was in flight where the frame began, so it waits as a packet the acts sent (`paths_q::queue_ok`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::decided::agrees;
#[cfg(verus_keep_ghost)]
use crate::home_cc::{lemma_told_on, queue_told};
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::paths_fated::rec_at;
use crate::paths_q::*;
use crate::theorem::*;
use crate::woven::*;
use quic::api::recovery::*;
use quic::api_spec::conn_api::{SpecRecord, SpecRecovery};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_after::{lemma_step_at, lemma_three};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fits_on::lemma_cwnd_step_on;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::{lemma_fate_step, lemma_fit, live};
use quic::api_spec::ld_fold::{detects, takes, waiting, Fate};
use quic::api_spec::ld_run::{after_acked, ld_ok, ld_step, LdAct, LdRun, LdState};
use quic::datagram::PathId;
use quic::payload::PacketKind;

verus! {

/// A step an ACK frame takes.
pub open spec fn ack_act(act: LdAct) -> bool {
    act is Named || act is Acked || act is Sample || act is Newly || act is Lost || act is LossTime
}

/// The record `x`, as it would wait.
pub open spec fn as_fate(k: PacketKind, x: SpecRecord) -> Fate {
    Fate { lost: false, space: sp(k) as nat, gen: 0, r: x }
}

/// Every record in flight is a packet the acts sent, as `paths_q::of_queue` says.
pub open spec fn flying_ok(h: Seq<Ev>, a: Seq<Act>, s: LdState, m: Map<PathId, Addr>) -> bool {
    forall|k: PacketKind, y: int| 0 <= y < s.fl[sp(k)].len() ==> of_queue(h, a, s, m, as_fate(k, #[trigger] s.fl[sp(k)][y]))
}

/// A step of an ACK frame puts no record in flight: each there after it was there, but for what it says of being acknowledged.
proof fn lemma_ack_flight(r: LdRun, i: int, k: PacketKind, z: int) -> (y: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        ack_act(r.steps[i].act),
        0 <= z < r.at(i + 1).fl[sp(k)].len(),
    ensures
        0 <= y < r.at(i).fl[sp(k)].len(),
        r.at(i + 1).fl[sp(k)][z] == r.at(i).fl[sp(k)][y] || r.at(i + 1).fl[sp(k)][z] == after_acked(r.at(i).fl[sp(k)][y]),
{
    let (s, act, t) = (r.at(i), r.steps[i].act, r.at(i + 1));
    lemma_step_at(r, i);
    lemma_three(r, i);
    lemma_fit(r, i);
    match act {
        LdAct::Acked { k: k2, i: x, j, .. } => {
            let f = s.fl[sp(k2)];
            if sp(k2) == sp(k) {
                let tail = f.subrange(j, f.len() as int);
                assert(t.fl[sp(k)] == f.subrange(0, x) + quic::api_spec::ld_run::first_after_acked(tail));
                if z < x {
                    z
                } else {
                    j + (z - x)
                }
            } else {
                assert(t.fl[sp(k)] == s.fl[sp(k)]);
                z
            }
        },
        LdAct::Lost { k: k2, n, .. } => {
            if sp(k2) == sp(k) {
                assert(t.fl[sp(k)] == s.fl[sp(k)].skip(n));
                assert(0 <= n <= s.fl[sp(k)].len()) by {
                    reveal(quic::api_spec::ld_run::first_lost);
                }
                n + z
            } else {
                assert(t.fl[sp(k)] == s.fl[sp(k)]);
                z
            }
        },
        _ => {
            assert(t.fl == s.fl);
            z
        },
    }
}

/// One step of an ACK frame: the queue and what flies stay the acts'.
#[verifier::spinoff_prover]
proof fn lemma_ack_queue_step(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        ack_act(r.steps[i].act),
        detects(r.at(i), r.steps[i].act).len() > 0 ==> agrees(a, r, i),
        queue_ok(h, a, r.at(i), m),
        flying_ok(h, a, r.at(i), m),
    ensures
        ({
            let b = a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m);
            queue_ok(h, b, r.at(i + 1), m) && flying_ok(h, b, r.at(i + 1), m) && pkts(h, b) == pkts(h, a)
                && forall|x: Pkt| #[trigger] too_old(h, b, x) == too_old(h, a, x)
        }),
{
    hide(too_old);
    hide(pkts);
    hide(is_acked);
    let (s, act, t) = (r.at(i), r.steps[i].act, r.at(i + 1));
    let ys = step_acts(s, act, r.steps[i].to, m);
    let b = a + ys;
    let d = detects(s, act);
    lemma_fate_step(r, i);
    lemma_fit(r, i);
    lemma_step_at(r, i);
    assert(takes(s, act).len() == 0);
    assert forall|q: PathId| #[trigger] s.v.cc.contains_key(q) implies t.v.cc.contains_key(q) && t.v.cc[q].epoch == s.v.cc[q].epoch by {
        lemma_cwnd_step_on(r, i, q);
    }
    if d.len() > 0 {
        assert forall|n: int| 0 <= n < d.len() implies of_queue(h, a, s, m, #[trigger] d[n]) by {
            lemma_three(r, i);
            assert(ld_step(s, act, t));
            let (k, y) = match act {
                LdAct::Acked { k, i: x, .. } => (k, x + n),
                LdAct::Lost { k, .. } => (k, n),
                _ => (PacketKind::Initial, 0),
            };
            assert(act is Acked || act is Lost);
            match act {
                LdAct::Lost { n: c, .. } => {
                    assert(0 <= c <= s.fl[sp(k)].len()) by {
                        reveal(quic::api_spec::ld_run::first_lost);
                    }
                },
                _ => {},
            }
            assert(0 <= y < s.fl[sp(k)].len() && d[n].space == sp(k) && d[n].r == s.fl[sp(k)][y]);
            assert(of_queue(h, a, s, m, as_fate(k, s.fl[sp(k)][y])));
        }
        lemma_detect_queue(h, a, ys, r, i, m);
    } else {
        assert(ys =~= Seq::<Act>::empty()) by {
            match act {
                LdAct::Acked { i: x, j, .. } => {},
                LdAct::Lost { n, .. } => {},
                _ => {},
            }
        }
        assert(b =~= a);
        assert(waiting(t.v.backlog) =~= waiting(s.v.backlog)) by {
            assert(takes(s, act) + waiting(t.v.backlog) =~= waiting(t.v.backlog));
            assert(waiting(s.v.backlog) + d =~= waiting(s.v.backlog));
        }
        lemma_told_on(a, r, i, ys);
        lemma_batches_still(r, i, m);
        let w = waiting(t.v.backlog);
        assert forall|n: int| 0 <= n < w.len() && live(t.v, w[n]) implies of_queue(h, b, t, m, #[trigger] w[n]) by {
            assert(waiting(s.v.backlog)[n] == w[n]);
            assert(of_queue(h, a, s, m, w[n]));
        }
    }
    assert forall|k: PacketKind, z: int| 0 <= z < t.fl[sp(k)].len() implies of_queue(h, b, t, m, as_fate(k, #[trigger] t.fl[sp(k)][z])) by {
        let y = lemma_ack_flight(r, i, k, z);
        assert(of_queue(h, a, s, m, as_fate(k, s.fl[sp(k)][y])));
        if d.len() == 0 {
            assert(b =~= a);
        }
        assert(pkts(h, b) == pkts(h, a) && forall|x: Pkt| #[trigger] too_old(h, b, x) == too_old(h, a, x)) by {
            if d.len() > 0 {
                lemma_detect_still(h, a, ys, r, i, m);
            }
        }
    }
    if d.len() > 0 {
        lemma_detect_still(h, a, ys, r, i, m);
    }
}

/// The controller's queue through the steps `i` to `j` of `r`, all of an ACK frame: `c` is the acts before them.
pub proof fn lemma_ack_queue(h: Seq<Ev>, c: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, i: int, j: int)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        forall|v: int| i <= v < j ==> ack_act((#[trigger] r.steps[v]).act),
        forall|v: int| i <= v < j && detects(r.at(v), (#[trigger] r.steps[v]).act).len() > 0 ==> agrees(c + run_acts(r, m, i, v), r, v),
        queue_ok(h, c, r.at(i), m),
        flying_ok(h, c, r.at(i), m),
    ensures
        ({
            let b = c + run_acts(r, m, i, j);
            queue_ok(h, b, r.at(j), m) && flying_ok(h, b, r.at(j), m) && pkts(h, b) == pkts(h, c)
                && forall|x: Pkt| #[trigger] too_old(h, b, x) == too_old(h, c, x)
        }),
    decreases j - i,
{
    if j == i {
        assert(c + run_acts(r, m, i, j) =~= c);
    } else {
        lemma_ack_queue(h, c, r, m, i, j - 1);
        let a = c + run_acts(r, m, i, j - 1);
        let ys = step_acts(r.at(j - 1), r.steps[j - 1].act, r.steps[j - 1].to, m);
        assert(ack_act(r.steps[j - 1].act));
        lemma_ack_queue_step(h, a, r, j - 1, m);
        assert(c + run_acts(r, m, i, j) =~= a + ys);
    }
}

} // verus!
