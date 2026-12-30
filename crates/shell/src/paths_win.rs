//! Each path's window through a datagram (RFC 9002 §7; row mm-rec-paths, docs/areas/cl-recpaths.md): between two packets every path has
//! the window that the acts have to its address (`win_all`, `paths_home::same_cwnd`). A packet moves one only where a PATH_RESPONSE
//! confirms the address, by recovery's `Reset` and by `master::confirms` alike (RFC 9000 §9.4, `paths_walk::frames_told`); the
//! controller takes no packet while a datagram is received.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::paths_fated::same_confirms;
use crate::paths_fated::lemma_confirms_still;
use crate::paths_view::lemma_confirms_start;
#[cfg(verus_keep_ghost)]
use crate::paths_home::same_cwnd;
#[cfg(verus_keep_ghost)]
use crate::paths_walk::no_path;
use crate::paths_walk::*;
use crate::theorem::*;
use crate::woven::*;
use quic::api::recovery::{cc_init, AckTp};
#[cfg(verus_keep_ghost)]
use quic::api::recovery::rec_step_validated;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_after::{ack_told, lemma_before, lemma_frame_grew, lemma_idle_grew, lemma_step_at, lemma_told_on};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::{ld_frame, ld_idle};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_heard::{did_one, ld_ack, ld_acked, ld_on, ld_ran, lemma_heard_one_grew};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{clamped, ld_ok, ld_step, lemma_grew_refl, lemma_grew_trans};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState};
use quic::datagram::PathId;
use quic::ack::SpecAck;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;

verus! {

/// Every path of the table has the window that the acts `a` have to its address.
pub open spec fn win_all(h: Seq<Ev>, a: Seq<Act>, s: LdState, m: Map<PathId, Addr>) -> bool {
    forall|p: PathId| #[trigger] m.contains_key(p) ==> s.v.cc.contains_key(p) && same_cwnd(cc(h, a, m[p]), s.v.cc[p])
}

/// From `s` to `t` every path stays, its window as it was.
pub open spec fn win_kept(s: LdState, t: LdState) -> bool {
    forall|p: PathId| #[trigger] s.v.cc.contains_key(p) ==> t.v.cc.contains_key(p) && same_cwnd(s.v.cc[p], t.v.cc[p])
}

/// A burst allowance, and a space given up, leave every window.
proof fn lemma_step_win(s: LdState, act: LdAct, t: LdState)
    requires
        ld_step(s, act, t),
        act is Burst || act is Discard,
    ensures
        win_kept(s, t),
{
}

/// ... and so do the steps of no frame that start no path, from the `i`th on.
proof fn lemma_idle_win_to(o: LdRun, n: LdRun, j: int)
    requires
        ld_ok(n),
        0 <= o.steps.len() <= j <= n.steps.len(),
        forall|v: int| o.steps.len() <= v < n.steps.len() ==> (#[trigger] n.steps[v]).act is Burst || n.steps[v].act is Discard,
    ensures
        win_kept(n.at(o.steps.len() as int), n.at(j)),
    decreases j - o.steps.len(),
{
    let i = o.steps.len() as int;
    if j > i {
        lemma_idle_win_to(o, n, j - 1);
        lemma_step_at(n, j - 1);
        lemma_step_win(n.at(j - 1), n.steps[j - 1].act, n.at(j));
    }
}

pub proof fn lemma_idle_win(o: LdRun, n: LdRun)
    requires
        ld_ok(n),
        ld_idle(o, n),
        no_path(o, n),
    ensures
        win_kept(o.now_state(), n.now_state()),
{
    let (i, j) = (o.steps.len() as int, n.steps.len() as int);
    assert forall|v: int| i <= v < j implies (#[trigger] n.steps[v]).act is Burst || n.steps[v].act is Discard by {
        reveal(ld_idle);
    }
    assert(i <= j && n.at(i) == o.now_state() && n.at(j) == n.now_state()) by {
        reveal(ld_idle);
        if i > 0 {
            assert(n.steps.take(i)[i - 1] == n.steps[i - 1]);
        }
    }
    lemma_idle_win_to(o, n, j);
}

/// The window of the path to `m[p]` after the first `n` frames of the packet that `o` opened: `s0`'s, or a new one where they
/// confirmed the address.
pub open spec fn won(h: Seq<Ev>, q: Seq<Act>, o: Act, n: int, s0: LdState, s: LdState, m: Map<PathId, Addr>) -> bool {
    forall|p: PathId| #[trigger] m.contains_key(p) ==> s.v.cc.contains_key(p) && same_cwnd(
        if confirms(h, q.push(cut_to(o, n)), m[p]) {
            cc_init(0)
        } else {
            s0.v.cc[p]
        },
        s.v.cc[p],
    )
}

proof fn lemma_won_kept(h: Seq<Ev>, q: Seq<Act>, o: Act, n: int, s0: LdState, s: LdState, t: LdState, m: Map<PathId, Addr>)
    requires
        won(h, q, o, n, s0, s, m),
        win_kept(s, t),
    ensures
        won(h, q, o, n, s0, t, m),
{
    assert forall|p: PathId| #[trigger] m.contains_key(p) implies t.v.cc.contains_key(p) && same_cwnd(
        if confirms(h, q.push(cut_to(o, n)), m[p]) {
            cc_init(0)
        } else {
            s0.v.cc[p]
        },
        t.v.cc[p],
    ) by {
        assert(s.v.cc.contains_key(p));
    }
}

/// An ACK frame leaves every window: what it newly acknowledges waits for the controller.
proof fn lemma_ack_win(a: LdRun, b: LdRun, k: PacketKind, x: SpecAck, w: PathId, at: u64, tp: AckTp)
    requires
        ld_ok(a),
        ld_on(a, b, w),
        ld_acked(a, b, k, x, at, tp),
    ensures
        b.now_state().v.cc == a.now_state().v.cc,
{
    let now = clamped(at, a.now_state().clock);
    assert(ld_ack(a, b, k, x, now, tp.mad) && ld_ran(a, b, k, x, now, tp)) by {
        reveal(ld_acked);
    }
    lemma_told_on(a, b, k, x, now, tp, w);
    reveal(ack_told);
}

/// A `Reset` of `p` starts `p`'s window anew, and leaves the others.
proof fn lemma_reset_step(a: LdRun, b: LdRun, p: PathId)
    requires
        ld_ok(a) && ld_ok(b),
        did_one(a, b, LdAct::Reset { q: p }),
    ensures
        forall|z: PathId| #[trigger] a.now_state().v.cc.contains_key(z) ==> b.now_state().v.cc.contains_key(z) && (z != p ==> b.now_state().v.cc[z]
            == a.now_state().v.cc[z]),
        same_cwnd(cc_init(0), b.now_state().v.cc[p]),
{
    let (s, t) = (a.now_state(), b.now_state());
    lemma_heard_one_grew(a, b, LdAct::Reset { q: p });
    let z = a.steps.len() as int;
    lemma_grew_refl(a);
    lemma_before(a, a, b);
    lemma_step_at(b, z);
    assert(b.steps[z].act == LdAct::Reset { q: p } && b.at(z + 1) == t && b.at(z) == s);
    assert(ld_step(s, LdAct::Reset { q: p }, t));
    assert(rec_step_validated(s.v, t.v, p));
}

/// One frame.
#[verifier::spinoff_prover]
proof fn lemma_won_frame(h: Seq<Ev>, q: Seq<Act>, o: Act, n: int, s0: LdState, a: LdRun, b: LdRun, m: Map<PathId, Addr>, w: PathId, at: u64, tp: AckTp)
    requires
        o is Opened,
        0 <= n < o->Opened_p.frames.len(),
        won(h, q, o, n, s0, a.now_state(), m),
        ld_ok(a) && ld_ok(b),
        ld_on(a, b, w),
        ld_frame(a, b, (o->Opened_p.kind, o->Opened_p.frames[n]), at, tp),
        reset_told(h, q, o, n, m, a, b),
    ensures
        won(h, q, o, n + 1, s0, b.now_state(), m),
{
    let (s, t) = (a.now_state(), b.now_state());
    let (c, c2) = (q.push(cut_to(o, n)), q.push(cut_to(o, n + 1)));
    let f = o->Opened_p.frames[n];
    if f is PathResponse && !(b == a && same_confirms(h, q, o, n, m)) {
        let p = choose|p: PathId| #[trigger] m.contains_key(p) && resets_at(h, q, o, n, m, a, b, p);
        lemma_reset_step(a, b, p);
        assert forall|p2: PathId| #[trigger] m.contains_key(p2) implies t.v.cc.contains_key(p2) && same_cwnd(
            if confirms(h, c2, m[p2]) {
                cc_init(0)
            } else {
                s0.v.cc[p2]
            },
            t.v.cc[p2],
        ) by {
            assert(s.v.cc.contains_key(p2));
        }
    } else {
        if f is Ack {
            lemma_ack_win(a, b, o->Opened_p.kind, f->Ack_0, w, at, tp);
        }
        if !(f is PathResponse) {
            lemma_confirms_still(h, q, o, n, m);
        }
        assert forall|p: PathId| #[trigger] m.contains_key(p) implies t.v.cc.contains_key(p) && same_cwnd(
            if confirms(h, c2, m[p]) {
                cc_init(0)
            } else {
                s0.v.cc[p]
            },
            t.v.cc[p],
        ) by {
            assert(s.v.cc.contains_key(p));
            assert(confirms(h, c2, m[p]) == confirms(h, c, m[p]));
        }
    }
}

/// The first `n` frames of a packet, and the steps of no frame around them.
#[verifier::spinoff_prover]
proof fn lemma_won_upto(h: Seq<Ev>, q: Seq<Act>, o: Act, n: int, r: LdRun, e: LdRun, m: Map<PathId, Addr>, w: PathId, at: u64, tp: AckTp)
    requires
        o is Opened,
        0 <= n <= o->Opened_p.frames.len(),
        forall|p: PathId| #[trigger] m.contains_key(p) ==> r.now_state().v.cc.contains_key(p),
        ld_ok(r) && ld_ok(e),
        e.grew(r),
        no_path(r, e),
        ld_on(r, e, w),
        frames_told(h, q, o, m, r, e, n, at, tp),
    ensures
        won(h, q, o, n, r.now_state(), e.now_state(), m),
    decreases n,
{
    hide(ld_frame);
    hide(reset_told);
    hide(won);
    let (k0, fs) = (o->Opened_p.kind, o->Opened_p.frames);
    reveal_with_fuel(frames_told, 1);
    if n == 0 {
        assert(won(h, q, o, 0, r.now_state(), r.now_state(), m)) by {
            assert forall|p: PathId| #[trigger] m.contains_key(p) implies !confirms(h, q.push(cut_to(o, 0)), m[p]) by {
                lemma_confirms_start(h, q, o, m[p]);
            }
            reveal(won);
        }
        lemma_idle_win(r, e);
        lemma_won_kept(h, q, o, 0, r.now_state(), r.now_state(), e.now_state(), m);
    } else {
        let (a, b) = choose|a: LdRun, b: LdRun| frames_told(h, q, o, m, r, a, n - 1, at, tp) && #[trigger] ld_frame(a, b, (k0, fs[n - 1]), at, tp)
            && reset_told(h, q, o, n - 1, m, a, b) && ld_idle(b, e);
        lemma_told_grew(h, q, o, m, r, a, n - 1, at, tp);
        lemma_frame_grew(a, b, (k0, fs[n - 1]), at, tp);
        lemma_idle_grew(b, e);
        lemma_grew_trans(a, b, e);
        lemma_grew_trans(r, a, b);
        lemma_grew_refl(a);
        lemma_grew_refl(b);
        lemma_before(r, a, e);
        lemma_before(a, b, e);
        lemma_part(r, a, b, e, w);
        assert(no_path(b, e)) by {
            assert(r.steps.len() <= b.steps.len()) by {
                reveal(LdRun::grew);
            }
        }
        lemma_won_upto(h, q, o, n - 1, r, a, m, w, at, tp);
        lemma_won_frame(h, q, o, n - 1, r.now_state(), a, b, m, w, at, tp);
        lemma_idle_win(b, e);
        lemma_won_kept(h, q, o, n, r.now_state(), b.now_state(), e.now_state(), m);
    }
}

/// Plain steps only acknowledge and lose.
proof fn lemma_plain_verdicts(r: LdRun, m: Map<PathId, Addr>, i: int, j: int)
    requires
        0 <= i <= j <= r.steps.len(),
        forall|v: int| i <= v < j ==> !((#[trigger] r.steps[v]).act is Pump || r.steps[v].act is Pto || r.steps[v].act is Evicted),
    ensures
        forall|v: int| 0 <= v < run_acts(r, m, i, j).len() ==> (#[trigger] run_acts(r, m, i, j)[v]) is Acked || run_acts(r, m, i, j)[v] is Lost,
    decreases j - i,
{
    if i < j {
        lemma_plain_verdicts(r, m, i, j - 1);
        let (xs, ys) = (run_acts(r, m, i, j - 1), step_acts(r.at(j - 1), r.steps[j - 1].act, r.steps[j - 1].to, m));
        assert(!(r.steps[j - 1].act is Pump || r.steps[j - 1].act is Pto || r.steps[j - 1].act is Evicted));
        assert forall|v: int| 0 <= v < run_acts(r, m, i, j).len() implies (#[trigger] run_acts(r, m, i, j)[v]) is Acked || run_acts(r, m, i, j)[v] is Lost by {
            if v < xs.len() {
                assert(run_acts(r, m, i, j)[v] == xs[v]);
            } else {
                assert(run_acts(r, m, i, j)[v] == ys[v - xs.len()]);
            }
        }
    }
}

/// Verdicts move no window of the acts.
proof fn lemma_cc_verdicts(h: Seq<Ev>, a: Seq<Act>, ys: Seq<Act>, to: Addr)
    requires
        forall|v: int| 0 <= v < ys.len() ==> (#[trigger] ys[v]) is Acked || ys[v] is Lost,
    ensures
        cc(h, a + ys, to) == cc(h, a, to),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert forall|v: int| 0 <= v < zs.len() implies (#[trigger] zs[v]) is Acked || zs[v] is Lost by {
            assert(zs[v] == ys[v]);
        }
        lemma_cc_verdicts(h, a, zs, to);
        assert(ys[ys.len() - 1] is Acked || ys[ys.len() - 1] is Lost);
        assert((a + ys).drop_last() =~= a + zs);
        assert((a + ys).last() == ys.last());
    }
}

/// An act of no packet, that sends nothing and forgets no path, moves none either.
pub proof fn lemma_cc_flat(h: Seq<Ev>, a: Seq<Act>, y: Act, s: LdState, m: Map<PathId, Addr>)
    requires
        !(y is Opened || y is Counted || y is Persist || y is Dropped),
        win_all(h, a, s, m),
    ensures
        win_all(h, a.push(y), s, m),
{
    assert forall|p: PathId| #[trigger] m.contains_key(p) implies s.v.cc.contains_key(p) && same_cwnd(cc(h, a.push(y), m[p]), s.v.cc[p]) by {
        assert(a.push(y).drop_last() =~= a);
        assert(a.push(y).last() == y);
    }
}

/// One packet keeps it: from `e0` to `e1` by its frames, and from the acts `a` to them, the packet, and recovery's verdicts.
#[verifier::spinoff_prover]
pub proof fn lemma_packet_win(h: Seq<Ev>, a: Seq<Act>, o: Act, r: LdRun, e0: LdRun, e1: LdRun, m: Map<PathId, Addr>, w: PathId, at: u64, tp: AckTp)
    requires
        o is Opened,
        win_all(h, a, e0.now_state(), m),
        ld_ok(e0) && ld_ok(e1),
        e1.grew(e0),
        r.grew(e1),
        no_path(e0, e1),
        ld_on(e0, e1, w),
        frames_told(h, a, o, m, e0, e1, o->Opened_p.frames.len() as int, at, tp),
        forall|v: int| e0.steps.len() <= v < e1.steps.len() ==> !((#[trigger] r.steps[v]).act is Pump || r.steps[v].act is Pto || r.steps[v].act is Evicted),
        0 <= e0.steps.len() <= e1.steps.len() <= r.steps.len(),
    ensures
        win_all(h, a.push(o) + run_acts(r, m, e0.steps.len() as int, e1.steps.len() as int), e1.now_state(), m),
{
    let n = o->Opened_p.frames.len() as int;
    let (s0, t) = (e0.now_state(), e1.now_state());
    let ys = run_acts(r, m, e0.steps.len() as int, e1.steps.len() as int);
    lemma_won_upto(h, a, o, n, e0, e1, m, w, at, tp);
    assert(cut_to(o, n) == o) by {
        assert(o->Opened_p.frames.take(n) =~= o->Opened_p.frames);
    }
    lemma_plain_verdicts(r, m, e0.steps.len() as int, e1.steps.len() as int);
    assert forall|p: PathId| #[trigger] m.contains_key(p) implies t.v.cc.contains_key(p) && same_cwnd(cc(h, a.push(o) + ys, m[p]), t.v.cc[p]) by {
        lemma_cc_verdicts(h, a.push(o), ys, m[p]);
        assert(a.push(o).drop_last() =~= a);
        assert(a.push(o).last() == o);
        assert(s0.v.cc.contains_key(p) && same_cwnd(cc(h, a, m[p]), s0.v.cc[p]));
    }
}

} // verus!
