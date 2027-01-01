//! The controller's queue through an ACK frame's run of steps, of a client with several addresses (row mm-rec-paths): each record it
//! detects was in flight where the frame began, so it waits as a packet the acts sent (`paths_q::queue_ok`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::decided::{agrees, decided};
#[cfg(verus_keep_ghost)]
use crate::decided::lemma_agrees_as;
#[cfg(verus_keep_ghost)]
use crate::fated::lemma_find;
#[cfg(verus_keep_ghost)]
use crate::home_ack::lemma_run_split;
use crate::amps::addrs_apart;
#[cfg(verus_keep_ghost)]
use crate::paths_fated::{lemma_confirms_still, lemma_cut_old, lemma_cut_pkts, same_confirms};
#[cfg(verus_keep_ghost)]
use crate::paths_view::lemma_confirms_start;
use crate::paths_walk::{frames_told, no_path, reset_told, resets_at};
#[cfg(verus_keep_ghost)]
use crate::paths_walk::lemma_told_grew;
use quic::api::recovery::AckTp;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::rec_step_validated;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_after::{lemma_before, lemma_frame_grew, lemma_idle_grew};
use quic::api_spec::ld_frames::{ld_frame, ld_idle};
use quic::api_spec::ld_heard::{did_one, ld_ack, ld_acked};
use quic::api_spec::ld_run::{clamped, ld_by, LdCause};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{lemma_grew_refl, lemma_grew_trans};
use quic::ack::SpecAck;
use quic::frame::SpecFrame;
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

/// A step an ACK frame takes, or one between a packet's frames.
pub open spec fn ack_act(act: LdAct) -> bool {
    act is Named || act is Acked || act is Sample || act is Newly || act is Lost || act is LossTime || act is Burst || act is Discard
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
        LdAct::Discard { k: k2 } => {
            if sp(k2) == sp(k) {
                assert(t.fl[sp(k)].len() == 0);
                z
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

/// ... what flies after it, and the packets and their ages, are as before (split from `lemma_ack_queue_step` for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_ack_flying(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        ack_act(r.steps[i].act),
        detects(r.at(i), r.steps[i].act).len() > 0 ==> agrees(a, r, i),
        flying_ok(h, a, r.at(i), m),
    ensures
        ({
            let b = a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m);
            flying_ok(h, b, r.at(i + 1), m) && pkts(h, b) == pkts(h, a) && forall|x: Pkt| #[trigger] too_old(h, b, x) == too_old(h, a, x)
        }),
{
    hide(too_old);
    hide(pkts);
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
    if d.len() == 0 {
        assert(ys =~= Seq::<Act>::empty()) by {
            match act {
                LdAct::Acked { i: x, j, .. } => {},
                LdAct::Lost { n, .. } => {},
                _ => {},
            }
        }
        assert(b =~= a);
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

/// ... of a step that detects a loss.
#[verifier::spinoff_prover]
proof fn lemma_ack_queue_lost(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        ack_act(r.steps[i].act),
        detects(r.at(i), r.steps[i].act).len() > 0,
        agrees(a, r, i),
        queue_ok(h, a, r.at(i), m),
        flying_ok(h, a, r.at(i), m),
    ensures
        queue_ok(h, a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m), r.at(i + 1), m),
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
}

/// ... of one that detects none.
#[verifier::spinoff_prover]
proof fn lemma_ack_queue_kept(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        ack_act(r.steps[i].act),
        detects(r.at(i), r.steps[i].act).len() == 0,
        queue_ok(h, a, r.at(i), m),
        flying_ok(h, a, r.at(i), m),
    ensures
        queue_ok(h, a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m), r.at(i + 1), m),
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
        assert forall|bi: int, z: int|
            0 <= bi < t.v.backlog.len() && 0 <= z < t.v.backlog[bi].records.len() && (live(t.v, rec_fate(t.v.backlog, bi, z)) || rec_fate(t.v.backlog, bi, z).lost) implies of_queue(h, b, t, m,
                #[trigger] rec_fate(t.v.backlog, bi, z)) by {
            lemma_queue_from(s, act, t, bi, z);
            assert(of_queue(h, a, s, m, rec_fate(t.v.backlog, bi, z)));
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
        lemma_ack_queue_lost(h, a, r, i, m);
    } else {
        assert(ys =~= Seq::<Act>::empty()) by {
            match act {
                LdAct::Acked { i: x, j, .. } => {},
                LdAct::Lost { n, .. } => {},
                _ => {},
            }
        }
        assert(b =~= a);
        lemma_ack_queue_kept(h, a, r, i, m);
    }
    lemma_ack_flying(h, a, r, i, m);
}

/// The controller's queue through the steps `i` to `j` of `r`, all of an ACK frame: `c` is the acts before them.
#[verifier::spinoff_prover]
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
    hide(queue_ok);
    hide(flying_ok);
    hide(pkts);
    hide(too_old);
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


/// The acts before a packet, its `Opened` cut to `n` frames, and the verdicts since.
pub open spec fn with_cut(q: Seq<Act>, o: Act, n: int, v: Seq<Act>) -> Seq<Act> {
    q.push(cut_to(o, n)) + v
}

/// An `Opened` act decides and counts nothing: the acts agree with recovery with it or without.
proof fn lemma_agrees_opened(q: Seq<Act>, o: Act, n: int, v: Seq<Act>, r: LdRun, i: int)
    requires
        o is Opened,
        agrees(q + v, r, i),
    ensures
        agrees(with_cut(q, o, n, v), r, i),
{
    let (a, b) = (q + v, with_cut(q, o, n, v));
    let c = q.len() as int;
    assert(b.len() == a.len() + 1 && b[c] == cut_to(o, n));
    assert forall|x: int| 0 <= x < a.len() implies #[trigger] a[x] == b[if x < c { x } else { x + 1 }] by {}
    assert forall|x: int| 0 <= x < b.len() && x != c implies #[trigger] b[x] == a[if x < c { x } else { x - 1 }] by {}
    assert forall|k: PacketKind, pn: u64| #[trigger] is_acked(b, k, pn) == is_acked(a, k, pn) by {
        if is_acked(a, k, pn) {
            let x = choose|x: int| 0 <= x < a.len() && ((#[trigger] a[x]) matches Act::Acked { k: k2, pn: p, .. } && k2 == k && p == pn);
            assert(a[x] == b[if x < c { x } else { x + 1 }]);
        }
        if is_acked(b, k, pn) {
            let x = choose|x: int| 0 <= x < b.len() && ((#[trigger] b[x]) matches Act::Acked { k: k2, pn: p, .. } && k2 == k && p == pn);
            assert(b[x] == a[if x < c { x } else { x - 1 }]);
        }
    }
    assert forall|k: PacketKind, pn: u64| #[trigger] decided(b, k, pn) == decided(a, k, pn) by {
        if is_lost(a, k, pn) {
            let x = choose|x: int| 0 <= x < a.len() && ((#[trigger] a[x]) matches Act::Lost { k: k2, pn: p, .. } && k2 == k && p == pn);
            assert(a[x] == b[if x < c { x } else { x + 1 }]);
        }
        if is_lost(b, k, pn) {
            let x = choose|x: int| 0 <= x < b.len() && ((#[trigger] b[x]) matches Act::Lost { k: k2, pn: p, .. } && k2 == k && p == pn);
            assert(b[x] == a[if x < c { x } else { x - 1 }]);
        }
    }
    assert forall|k: PacketKind, pn: u64| #[trigger] is_counted(b, k, pn) == is_counted(a, k, pn) by {
        if is_counted(a, k, pn) {
            let x = choose|x: int| 0 <= x < a.len() && ((#[trigger] a[x]) matches Act::Counted { k: k2, pn: p, .. } && k2 == k && p == pn);
            assert(a[x] == b[if x < c { x } else { x + 1 }]);
        }
        if is_counted(b, k, pn) {
            let x = choose|x: int| 0 <= x < b.len() && ((#[trigger] b[x]) matches Act::Counted { k: k2, pn: p, .. } && k2 == k && p == pn);
            assert(b[x] == a[if x < c { x } else { x - 1 }]);
        }
    }
    lemma_agrees_as(a, b, r, i);
}

/// What verdicts leave of a packet's `Opened`: the packets sent, and what is too old.
proof fn lemma_cut_still(h: Seq<Ev>, q: Seq<Act>, o: Act, n: int, v: Seq<Act>)
    requires
        o is Opened,
        forall|x: int| 0 <= x < v.len() ==> (#[trigger] v[x]) is Acked || v[x] is Lost,
    ensures
        pkts(h, with_cut(q, o, n, v)) == pkts(h, q),
        forall|x: Pkt| find_pkt(pkts(h, q), x.k, x.pn) is Some ==> #[trigger] too_old(h, with_cut(q, o, n, v), x) == (too_old(h, q, x) || confirms(
            h, q.push(cut_to(o, n)), x.to)),
{
    let c = q.push(cut_to(o, n));
    assert forall|x: int| 0 <= x < v.len() implies silent_act(#[trigger] v[x]) by {}
    lemma_quiet_add(h, c, v);
    lemma_cut_pkts(h, q, o, n);
    assert forall|x: Pkt| find_pkt(pkts(h, q), x.k, x.pn) is Some implies #[trigger] too_old(h, with_cut(q, o, n, v), x) == (too_old(h, q, x) || confirms(
        h, c, x.to)) by {
        lemma_cut_old(h, q, o, n, x);
        assert(too_old(h, c + v, x) == too_old(h, c, x));
    }
}

/// A record of epoch `e`, of packet `x` to path `p`: of the path's current epoch iff `x` is not `too_old`.
pub open spec fn age_ok(h: Seq<Ev>, a: Seq<Act>, s: LdState, p: PathId, e: u32, x: Pkt) -> bool {
    e <= s.v.cc[p].epoch && (e == s.v.cc[p].epoch) == !too_old(h, a, x)
}

/// The queue and what flies, from acts `a` and state `s` to acts `b` and state `t` that keep every packet sent, what was
/// acknowledged, what waits and flies, and every record's age.
pub proof fn lemma_queue_as(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, s: LdState, t: LdState, m: Map<PathId, Addr>)
    requires
        queue_ok(h, a, s, m),
        flying_ok(h, a, s, m),
        pkts(h, b) == pkts(h, a),
        forall|k: PacketKind, pn: u64| #[trigger] is_acked(b, k, pn) == is_acked(a, k, pn),
        t.v.backlog == s.v.backlog,
        t.v.space_gen == s.v.space_gen,
        t.fl == s.fl,
        forall|p: PathId| #[trigger] s.v.cc.contains_key(p) ==> t.v.cc.contains_key(p),
        forall|p: PathId, e: u32, x: Pkt| m.contains_key(p) && s.v.cc.contains_key(p) && m[p] == x.to && find_pkt(pkts(h, a), x.k, x.pn) is Some
            && #[trigger] age_ok(h, a, s, p, e, x) ==> age_ok(h, b, t, p, e, x),
    ensures
        queue_ok(h, b, t, m),
        flying_ok(h, b, t, m),
{
    assert forall|g: Fate| #[trigger] of_queue(h, a, s, m, g) implies of_queue(h, b, t, m, g) by {
        let r = g.r;
        let xs = pkts(h, a);
        let x = choose|x: int| 0 <= x < xs.len() && (#[trigger] xs[x]).k == space_kind(g.space) && xs[x].counts && rec_at(r, xs[x], m) && xs[x].size as u64
            == r.size && xs[x].probe == r.path_datagram && (r.epoch == s.v.cc[r.path].epoch) == !too_old(h, a, xs[x]);
        lemma_find(xs, xs[x].k, xs[x].pn);
        assert(age_ok(h, a, s, r.path, r.epoch, xs[x]));
    }
    assert(queue_told(b, t));
    assert forall|bi: int, z: int|
        0 <= bi < t.v.backlog.len() && 0 <= z < t.v.backlog[bi].records.len() && (live(t.v, rec_fate(t.v.backlog, bi, z)) || rec_fate(t.v.backlog, bi, z).lost) implies of_queue(h, b, t, m,
            #[trigger] rec_fate(t.v.backlog, bi, z)) by {
        assert(of_queue(h, a, s, m, rec_fate(s.v.backlog, bi, z)));
    }
    assert forall|k: PacketKind, y: int| 0 <= y < t.fl[sp(k)].len() implies of_queue(h, b, t, m, as_fate(k, #[trigger] t.fl[sp(k)][y])) by {
        assert(of_queue(h, a, s, m, as_fate(k, s.fl[sp(k)][y])));
    }
}

/// `lemma_queue_as` of the queue alone, the recovery state the same.
pub proof fn lemma_queue_ok_as(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, s: LdState, m: Map<PathId, Addr>)
    requires
        queue_ok(h, a, s, m),
        pkts(h, b) == pkts(h, a),
        forall|k: PacketKind, pn: u64| #[trigger] is_acked(b, k, pn) == is_acked(a, k, pn),
        forall|p: PathId, e: u32, x: Pkt| m.contains_key(p) && s.v.cc.contains_key(p) && m[p] == x.to && find_pkt(pkts(h, a), x.k, x.pn) is Some
            && #[trigger] age_ok(h, a, s, p, e, x) ==> age_ok(h, b, s, p, e, x),
    ensures
        queue_ok(h, b, s, m),
{
    assert forall|g: Fate| #[trigger] of_queue(h, a, s, m, g) implies of_queue(h, b, s, m, g) by {
        let r = g.r;
        let xs = pkts(h, a);
        let x = choose|x: int| 0 <= x < xs.len() && (#[trigger] xs[x]).k == space_kind(g.space) && xs[x].counts && rec_at(r, xs[x], m) && xs[x].size as u64
            == r.size && xs[x].probe == r.path_datagram && (r.epoch == s.v.cc[r.path].epoch) == !too_old(h, a, xs[x]);
        lemma_find(xs, xs[x].k, xs[x].pn);
        assert(age_ok(h, a, s, r.path, r.epoch, xs[x]));
    }
    assert(queue_told(b, s));
    assert forall|bi: int, z: int|
        0 <= bi < s.v.backlog.len() && 0 <= z < s.v.backlog[bi].records.len() && (live(s.v, rec_fate(s.v.backlog, bi, z)) || rec_fate(s.v.backlog, bi, z).lost) implies of_queue(h, b, s, m,
            #[trigger] rec_fate(s.v.backlog, bi, z)) by {
        assert(of_queue(h, a, s, m, rec_fate(s.v.backlog, bi, z)));
    }
}

/// The steps an ACK frame takes are frame steps.
proof fn lemma_ack_steps(a: LdRun, b: LdRun, k: PacketKind, x: SpecAck, at: u64, tp: AckTp)
    requires
        ld_acked(a, b, k, x, at, tp),
    ensures
        forall|v: int| a.steps.len() <= v < b.steps.len() ==> ack_act((#[trigger] b.steps[v]).act),
{
    let now = clamped(at, a.now_state().clock);
    reveal(ld_ack);
    reveal(ld_by);
    let (e, p) = choose|e: LdRun, p: u64| #[trigger] ld_by(e, b, LdCause::Ack { k, a: x, now, q: p, mad: tp.mad }) && did_one(a, e, LdAct::Named { k, largest: x.largest });
    reveal(LdRun::grew);
    assert forall|v: int| a.steps.len() <= v < b.steps.len() implies ack_act((#[trigger] b.steps[v]).act) by {
        if v < e.steps.len() {
            assert(b.steps.subrange(0, e.steps.len() as int)[v] == e.steps[v]);
        }
    }
}

/// What the frames induction concludes of the state after `j` of `w`'s steps, with `n` frames told.
pub open spec fn queue_cut(h: Seq<Ev>, q: Seq<Act>, o: Act, n: int, w: LdRun, m: Map<PathId, Addr>, i: int, j: int) -> bool {
    let a = with_cut(q, o, n, run_acts(w, m, i, j));
    queue_ok(h, a, w.at(j), m) && flying_ok(h, a, w.at(j), m)
}

/// A run of frame steps, from `j` to `l`, keeps `queue_cut`.
proof fn lemma_cut_run(h: Seq<Ev>, q: Seq<Act>, o: Act, n: int, w: LdRun, m: Map<PathId, Addr>, i: int, j: int, l: int)
    requires
        o is Opened,
        ld_ok(w),
        0 <= i <= j <= l <= w.steps.len(),
        forall|v: int| i <= v < l ==> ack_act((#[trigger] w.steps[v]).act) || w.steps[v].act is Reset,
        forall|v: int| j <= v < l ==> ack_act((#[trigger] w.steps[v]).act),
        forall|v: int| j <= v < l && detects(w.at(v), (#[trigger] w.steps[v]).act).len() > 0 ==> agrees(q + run_acts(w, m, i, v), w, v),
        queue_cut(h, q, o, n, w, m, i, j),
    ensures
        queue_cut(h, q, o, n, w, m, i, l),
{
    let c = with_cut(q, o, n, run_acts(w, m, i, j));
    assert forall|v: int| j <= v < l && detects(w.at(v), (#[trigger] w.steps[v]).act).len() > 0 implies agrees(c + run_acts(w, m, j, v), w, v) by {
        lemma_run_split(w, m, i, j, v);
        lemma_agrees_opened(q, o, n, run_acts(w, m, i, v), w, v);
        assert(c + run_acts(w, m, j, v) =~= with_cut(q, o, n, run_acts(w, m, i, v)));
    }
    lemma_ack_queue(h, c, w, m, j, l);
    lemma_run_split(w, m, i, j, l);
    assert(c + run_acts(w, m, j, l) =~= with_cut(q, o, n, run_acts(w, m, i, l)));
}

/// The verdicts of a packet's steps: a reset gives none.
proof fn lemma_frames_verdicts(w: LdRun, m: Map<PathId, Addr>, i: int, j: int)
    requires
        0 <= i <= j <= w.steps.len(),
        forall|v: int| i <= v < j ==> ack_act((#[trigger] w.steps[v]).act) || w.steps[v].act is Reset,
    ensures
        forall|v: int| 0 <= v < run_acts(w, m, i, j).len() ==> (#[trigger] run_acts(w, m, i, j)[v]) is Acked || run_acts(w, m, i, j)[v] is Lost,
    decreases j - i,
{
    if i < j {
        lemma_frames_verdicts(w, m, i, j - 1);
        let (xs, ys) = (run_acts(w, m, i, j - 1), step_acts(w.at(j - 1), w.steps[j - 1].act, w.steps[j - 1].to, m));
        assert(ack_act(w.steps[j - 1].act) || w.steps[j - 1].act is Reset);
        assert forall|v: int| 0 <= v < run_acts(w, m, i, j).len() implies (#[trigger] run_acts(w, m, i, j)[v]) is Acked || run_acts(w, m, i, j)[v] is Lost by {
            if v < xs.len() {
                assert(run_acts(w, m, i, j)[v] == xs[v]);
            } else {
                assert(run_acts(w, m, i, j)[v] == ys[v - xs.len()]);
            }
        }
    }
}

/// A frame that confirms no address of the table leaves every record's age.
proof fn lemma_cut_same(h: Seq<Ev>, q: Seq<Act>, o: Act, n: int, v: Seq<Act>, s: LdState, m: Map<PathId, Addr>)
    requires
        o is Opened,
        same_confirms(h, q, o, n, m),
        forall|x: int| 0 <= x < v.len() ==> (#[trigger] v[x]) is Acked || v[x] is Lost,
        queue_ok(h, with_cut(q, o, n, v), s, m),
        flying_ok(h, with_cut(q, o, n, v), s, m),
    ensures
        queue_ok(h, with_cut(q, o, n + 1, v), s, m),
        flying_ok(h, with_cut(q, o, n + 1, v), s, m),
{
    let (a, b) = (with_cut(q, o, n, v), with_cut(q, o, n + 1, v));
    lemma_cut_still(h, q, o, n, v);
    lemma_cut_still(h, q, o, n + 1, v);
    lemma_cut_acked(q, o, n, v);
    lemma_cut_acked(q, o, n + 1, v);
    assert forall|p: PathId, e: u32, x: Pkt| m.contains_key(p) && s.v.cc.contains_key(p) && m[p] == x.to && find_pkt(pkts(h, a), x.k, x.pn) is Some
        && #[trigger] age_ok(h, a, s, p, e, x) implies age_ok(h, b, s, p, e, x) by {
        assert(too_old(h, a, x) == too_old(h, b, x));
    }
    lemma_queue_as(h, a, b, s, s, m);
}

/// What was acknowledged is the same with the `Opened` or without.
proof fn lemma_cut_acked(q: Seq<Act>, o: Act, n: int, v: Seq<Act>)
    requires
        o is Opened,
    ensures
        forall|k: PacketKind, pn: u64| #[trigger] is_acked(with_cut(q, o, n, v), k, pn) == is_acked(q + v, k, pn),
{
    let (a, b) = (q + v, with_cut(q, o, n, v));
    let c = q.len() as int;
    assert(b.len() == a.len() + 1 && b[c] == cut_to(o, n));
    assert forall|k: PacketKind, pn: u64| #[trigger] is_acked(b, k, pn) == is_acked(a, k, pn) by {
        if is_acked(a, k, pn) {
            let x = choose|x: int| 0 <= x < a.len() && ((#[trigger] a[x]) matches Act::Acked { k: k2, pn: p, .. } && k2 == k && p == pn);
            assert(a[x] == b[if x < c { x } else { x + 1 }]);
        }
        if is_acked(b, k, pn) {
            let x = choose|x: int| 0 <= x < b.len() && ((#[trigger] b[x]) matches Act::Acked { k: k2, pn: p, .. } && k2 == k && p == pn);
            assert(b[x] == a[if x < c { x } else { x - 1 }]);
        }
    }
}

/// A PATH_RESPONSE that confirms `p`'s address, and recovery's reset of `p`: every record of `p` is of an older epoch now, as its
/// packet is `too_old` now; the others are as before (RFC 9000 §9.4).
#[verifier::spinoff_prover]
proof fn lemma_cut_reset(h: Seq<Ev>, q: Seq<Act>, o: Act, n: int, m: Map<PathId, Addr>, a: LdRun, b: LdRun, p: PathId, w: LdRun, i: int)
    requires
        o is Opened,
        addrs_apart(m),
        ld_ok(w),
        0 <= i <= a.steps.len() < w.steps.len(),
        w.at(a.steps.len() as int) == a.now_state(),
        w.at(a.steps.len() as int + 1) == b.now_state(),
        w.steps[a.steps.len() as int].act == (LdAct::Reset { q: p }),
        m.contains_key(p),
        resets_at(h, q, o, n, m, a, b, p),
        forall|v: int| i <= v < a.steps.len() ==> ack_act((#[trigger] w.steps[v]).act) || w.steps[v].act is Reset,
        queue_cut(h, q, o, n, w, m, i, a.steps.len() as int),
    ensures
        queue_cut(h, q, o, n + 1, w, m, i, a.steps.len() as int + 1),
{
    let j = a.steps.len() as int;
    let (s, t) = (w.at(j), w.at(j + 1));
    let v = run_acts(w, m, i, j);
    let (c, d) = (with_cut(q, o, n, v), with_cut(q, o, n + 1, v));
    lemma_step_at(w, j);
    assert(ld_step(s, LdAct::Reset { q: p }, t));
    assert(rec_step_validated(s.v, t.v, p));
    assert(t.fl == s.fl);
    assert(run_acts(w, m, i, j + 1) =~= v) by {
        assert(step_acts(s, w.steps[j].act, w.steps[j].to, m) =~= Seq::<Act>::empty());
    }
    lemma_frames_verdicts(w, m, i, j);
    lemma_cut_still(h, q, o, n, v);
    lemma_cut_still(h, q, o, n + 1, v);
    lemma_cut_acked(q, o, n, v);
    lemma_cut_acked(q, o, n + 1, v);
    assert forall|z: PathId, e: u32, x: Pkt| m.contains_key(z) && s.v.cc.contains_key(z) && m[z] == x.to && find_pkt(pkts(h, c), x.k, x.pn) is Some
        && #[trigger] age_ok(h, c, s, z, e, x) implies age_ok(h, d, t, z, e, x) by {
        assert(too_old(h, c, x) == (too_old(h, q, x) || confirms(h, q.push(cut_to(o, n)), m[z])));
        assert(too_old(h, d, x) == (too_old(h, q, x) || confirms(h, q.push(cut_to(o, n + 1)), m[z])));
        if z == p {
            assert(t.v.cc[z].epoch == s.v.cc[z].epoch + 1);
        } else {
            assert(t.v.cc[z] == s.v.cc[z]);
        }
    }
    lemma_queue_as(h, c, d, s, t, m);
}

/// The first `n` frames of the packet that `o` opened, and the steps of no frame around them, of any run `w` that goes on from them:
/// the controller's queue and what flies are the acts', with the `Opened` cut to those frames.
#[verifier::spinoff_prover]
pub proof fn lemma_queue_upto(h: Seq<Ev>, q: Seq<Act>, o: Act, n: int, r: LdRun, e: LdRun, w: LdRun, m: Map<PathId, Addr>, at: u64, tp: AckTp)
    requires
        o is Opened,
        addrs_apart(m),
        0 <= n <= o->Opened_p.frames.len(),
        ld_ok(r) && ld_ok(e) && ld_ok(w),
        e.grew(r),
        w.grew(e),
        no_path(r, w),
        frames_told(h, q, o, m, r, e, n, at, tp),
        forall|v: int| r.steps.len() <= v < e.steps.len() && detects(w.at(v), (#[trigger] w.steps[v]).act).len() > 0 ==> agrees(
            q + run_acts(w, m, r.steps.len() as int, v), w, v),
        queue_ok(h, q, r.now_state(), m),
        flying_ok(h, q, r.now_state(), m),
    ensures
        queue_cut(h, q, o, n, w, m, r.steps.len() as int, e.steps.len() as int),
        forall|v: int| r.steps.len() <= v < e.steps.len() ==> ack_act((#[trigger] w.steps[v]).act) || w.steps[v].act is Reset,
    decreases n,
{
    hide(ld_frame);
    hide(reset_told);
    hide(queue_cut);
    let (k0, fs) = (o->Opened_p.kind, o->Opened_p.frames);
    let i = r.steps.len() as int;
    reveal_with_fuel(frames_told, 1);
    if n == 0 {
        lemma_idle_grew(r, e);
        lemma_grew_trans(r, e, w);
        lemma_grew_refl(r);
        lemma_before(r, r, w);
        lemma_before(r, e, w);
        lemma_idle_steps(r, e, w);
        assert(queue_cut(h, q, o, 0, w, m, i, i)) by {
            let v = run_acts(w, m, i, i);
            assert(v =~= Seq::<Act>::empty());
            let c = with_cut(q, o, 0, v);
            lemma_cut_still(h, q, o, 0, v);
            lemma_cut_acked(q, o, 0, v);
            assert(q + v =~= q);
            assert forall|p: PathId, ep: u32, x: Pkt| m.contains_key(p) && r.now_state().v.cc.contains_key(p) && m[p] == x.to && find_pkt(pkts(h, q), x.k,
                x.pn) is Some && #[trigger] age_ok(h, q, r.now_state(), p, ep, x) implies age_ok(h, c, r.now_state(), p, ep, x) by {
                lemma_confirms_start(h, q, o, x.to);
                assert(too_old(h, c, x) == too_old(h, q, x));
            }
            lemma_queue_as(h, q, c, r.now_state(), r.now_state(), m);
            reveal(queue_cut);
        }
        lemma_cut_run(h, q, o, 0, w, m, i, i, e.steps.len() as int);
    } else {
        let (a, b) = choose|a: LdRun, b: LdRun| frames_told(h, q, o, m, r, a, n - 1, at, tp) && #[trigger] ld_frame(a, b, (k0, fs[n - 1]), at, tp)
            && reset_told(h, q, o, n - 1, m, a, b) && ld_idle(b, e);
        lemma_told_grew(h, q, o, m, r, a, n - 1, at, tp);
        lemma_frame_grew(a, b, (k0, fs[n - 1]), at, tp);
        lemma_idle_grew(b, e);
        lemma_grew_trans(a, b, e);
        lemma_grew_trans(a, e, w);
        lemma_grew_trans(b, e, w);
        lemma_grew_trans(r, a, b);
        lemma_before(r, a, w);
        lemma_before(a, b, w);
        lemma_before(b, e, w);
        lemma_before(r, b, e);
        assert(ld_ok(a) && ld_ok(b)) by {
            lemma_before(r, a, w);
            lemma_before(a, b, w);
        }
        lemma_queue_upto(h, q, o, n - 1, r, a, w, m, at, tp);
        let (ja, jb, je) = (a.steps.len() as int, b.steps.len() as int, e.steps.len() as int);
        lemma_idle_steps(b, e, w);
        lemma_frame_cut(h, q, o, n - 1, m, a, b, w, i, at, tp);
        lemma_cut_run(h, q, o, n, w, m, i, jb, je);
    }
}

/// Steps of no frame, without a new path, are frame steps of `w`.
pub proof fn lemma_idle_steps(a: LdRun, b: LdRun, w: LdRun)
    requires
        ld_idle(a, b),
        w.grew(b),
        no_path(a, w),
    ensures
        forall|v: int| a.steps.len() <= v < b.steps.len() ==> ack_act((#[trigger] w.steps[v]).act),
{
    reveal(ld_idle);
    reveal(LdRun::grew);
    assert forall|v: int| a.steps.len() <= v < b.steps.len() implies ack_act((#[trigger] w.steps[v]).act) by {
        assert(w.steps.subrange(0, b.steps.len() as int)[v] == b.steps[v]);
        assert(quic::api_spec::ld_frames::no_frames(b.steps[v].act));
    }
}

/// Frame `n`, from `a` to `b`.
#[verifier::spinoff_prover]
proof fn lemma_frame_cut(h: Seq<Ev>, q: Seq<Act>, o: Act, n: int, m: Map<PathId, Addr>, a: LdRun, b: LdRun, w: LdRun, i: int, at: u64, tp: AckTp)
    requires
        o is Opened,
        addrs_apart(m),
        0 <= n < o->Opened_p.frames.len(),
        ld_ok(w) && ld_ok(a) && ld_ok(b),
        b.grew(a),
        w.grew(b),
        0 <= i <= a.steps.len(),
        ld_frame(a, b, (o->Opened_p.kind, o->Opened_p.frames[n]), at, tp),
        reset_told(h, q, o, n, m, a, b),
        forall|v: int| i <= v < a.steps.len() ==> ack_act((#[trigger] w.steps[v]).act) || w.steps[v].act is Reset,
        forall|v: int| a.steps.len() <= v < b.steps.len() && detects(w.at(v), (#[trigger] w.steps[v]).act).len() > 0 ==> agrees(
            q + run_acts(w, m, i, v), w, v),
        queue_cut(h, q, o, n, w, m, i, a.steps.len() as int),
    ensures
        queue_cut(h, q, o, n + 1, w, m, i, b.steps.len() as int),
        forall|v: int| a.steps.len() <= v < b.steps.len() ==> ack_act((#[trigger] w.steps[v]).act) || w.steps[v].act is Reset,
{
    let f = o->Opened_p.frames[n];
    let (ja, jb) = (a.steps.len() as int, b.steps.len() as int);
    reveal(queue_cut);
    lemma_grew_refl(a);
    lemma_grew_trans(a, b, w);
    lemma_before(a, a, w);
    lemma_before(a, b, w);
    assert(forall|v: int| 0 <= v < jb ==> #[trigger] w.steps[v] == b.steps[v]) by {
        reveal(LdRun::grew);
        assert forall|v: int| 0 <= v < jb implies #[trigger] w.steps[v] == b.steps[v] by {
            assert(w.steps.subrange(0, jb)[v] == b.steps[v]);
        }
    }
    if f is PathResponse && !(b == a && same_confirms(h, q, o, n, m)) {
        reveal(reset_told);
        let p = choose|p: PathId| #[trigger] m.contains_key(p) && resets_at(h, q, o, n, m, a, b, p);
        assert(did_one(a, b, LdAct::Reset { q: p }));
        assert(jb == ja + 1 && b.steps[ja].act == (LdAct::Reset { q: p })) by {
            assert(b == a.then(LdAct::Reset { q: p }, b.steps.last().to));
        }
        assert(w.steps[ja] == b.steps[ja]);
        lemma_cut_reset(h, q, o, n, m, a, b, p, w, i);
    } else {
        if f is Ack {
            assert(ld_acked(a, b, o->Opened_p.kind, f->Ack_0, at, tp)) by {
                reveal(ld_frame);
            }
            lemma_ack_steps(a, b, o->Opened_p.kind, f->Ack_0, at, tp);
        } else {
            assert(b == a) by {
                reveal(ld_frame);
                reveal(reset_told);
            }
        }
        assert forall|v: int| ja <= v < jb implies ack_act((#[trigger] w.steps[v]).act) by {
            assert(w.steps[v] == b.steps[v]);
        }
        if !(f is PathResponse) {
            lemma_confirms_still(h, q, o, n, m);
        }
        lemma_cut_run(h, q, o, n, w, m, i, ja, jb);
        lemma_frames_verdicts(w, m, i, jb);
        lemma_cut_same(h, q, o, n, run_acts(w, m, i, jb), w.at(jb), m);
    }
}

/// The controller's queue and what flies are the acts'.
pub open spec fn queued(h: Seq<Ev>, a: Seq<Act>, s: LdState, m: Map<PathId, Addr>) -> bool {
    queue_ok(h, a, s, m) && flying_ok(h, a, s, m)
}

/// An act that sends, opens, forgets and acknowledges nothing leaves `queued`.
#[verifier::spinoff_prover]
pub proof fn lemma_queued_push(h: Seq<Ev>, a: Seq<Act>, y: Act, s: LdState, m: Map<PathId, Addr>)
    requires
        !(y is Opened || y is Dropped || y is Acked || y is Sent),
        pkts(h, a.push(y)) == pkts(h, a),
    ensures
        queued(h, a, s, m) ==> queued(h, a.push(y), s, m),
{
    hide(too_old);
    hide(pkts);
    hide(find_pkt);
    hide(queue_ok);
    hide(flying_ok);
    if queued(h, a, s, m) {
        let b = a.push(y);
        assert forall|k: PacketKind, pn: u64| #[trigger] is_acked(b, k, pn) == is_acked(a, k, pn) by {
            if is_acked(b, k, pn) {
                let x = choose|x: int| 0 <= x < b.len() && ((#[trigger] b[x]) matches Act::Acked { k: k2, pn: p, .. } && k2 == k && p == pn);
                assert(x < a.len() && a[x] == b[x]);
            }
            if is_acked(a, k, pn) {
                let x = choose|x: int| 0 <= x < a.len() && ((#[trigger] a[x]) matches Act::Acked { k: k2, pn: p, .. } && k2 == k && p == pn);
                assert(a[x] == b[x]);
            }
        }
        assert forall|p: PathId, e: u32, x: Pkt| m.contains_key(p) && s.v.cc.contains_key(p) && m[p] == x.to && find_pkt(pkts(h, a), x.k, x.pn) is Some
            && #[trigger] age_ok(h, a, s, p, e, x) implies age_ok(h, b, s, p, e, x) by {
            lemma_quiet_push(h, a, y, x);
        }
        lemma_queue_as(h, a, b, s, s, m);
    }
}

} // verus!