//! What becomes of a packet in flight, step by step within one ACK frame (RFC 9002 A.7): a packet that the frame's steps detect was in flight
//! before the frame, and it is acknowledged if the frame names it and lost if not. `ld_after` says which packets are left; this says which way the
//! others went.
use super::ld_fate::{holds, lemma_fate_step};
use super::ld_fold::{detects, Fate};
use super::ld_heard::*;
use super::ld_run::*;
use super::ld_after::lemma_step_at;
use crate::ack::{ack_contains, SpecAck};
use crate::api::recovery::*;
use crate::payload::PacketKind;
use vstd::prelude::*;

verus! {

/// What step `w` of `n` detects was in flight in `s` and is not at the end, and the frame `a` of space `k` says what it became.
pub open spec fn ruled(s: LdState, n: LdRun, w: int, k: PacketKind, a: SpecAck) -> bool {
    let d = detects(n.at(w), n.steps[w].act);
    forall|m: int| 0 <= m < d.len() ==> (#[trigger] d[m]).space == sp(k) && holds(s.fl[sp(k)], d[m].r.pn) && d[m].lost == !ack_contains(a, d[m].r.pn)
        && !holds(n.now_state().fl[sp(k)], d[m].r.pn)
}

/// What is in flight in `t` was in `s`.
spec fn thinner(s: LdState, t: LdState, k: PacketKind) -> bool {
    forall|y: int| 0 <= y < t.fl[sp(k)].len() ==> holds(s.fl[sp(k)], (#[trigger] t.fl[sp(k)][y]).pn)
}

proof fn lemma_thinner_one(s: LdState, act: LdAct, t: LdState, k: PacketKind)
    requires
        ld_step(s, act, t),
        s.fl.len() == 3,
        !(act is Sent),
    ensures
        thinner(s, t, k),
        t.fl.len() == 3,
{
    let (f, g) = (s.fl[sp(k)], t.fl[sp(k)]);
    assert forall|y: int| 0 <= y < g.len() implies holds(f, (#[trigger] g[y]).pn) by {
        match act {
            LdAct::Acked { k: k2, i, j, .. } if sp(k2) == sp(k) => {
                assert(f[if y < i { y } else { y - i + j }].pn == g[y].pn);
            },
            LdAct::Lost { k: k2, n, .. } if sp(k2) == sp(k) => {
                assert(f[y + n].pn == g[y].pn);
            },
            LdAct::Evicted { k: k2 } if sp(k2) == sp(k) => {
                assert(f[y + 1].pn == g[y].pn);
            },
            _ => {
                assert(f[y] == g[y]);
            },
        }
    }
}

proof fn lemma_thinner(r: LdRun, i: int, j: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        forall|x: int| i <= x < j ==> !((#[trigger] r.steps[x]).act is Sent),
    ensures
        thinner(r.at(i), r.at(j), k),
    decreases j - i,
{
    if i < j {
        lemma_thinner(r, i, j - 1, k);
        lemma_step_at(r, j - 1);
        super::ld_after::lemma_three(r, j - 1);
        lemma_thinner_one(r.at(j - 1), r.steps[j - 1].act, r.at(j), k);
        let (f, g, e) = (r.at(i).fl[sp(k)], r.at(j).fl[sp(k)], r.at(j - 1).fl[sp(k)]);
        assert forall|y: int| 0 <= y < g.len() implies holds(f, (#[trigger] g[y]).pn) by {
            let z = choose|z: int| 0 <= z < e.len() && (#[trigger] e[z]).pn == g[y].pn;
            assert(holds(f, e[z].pn));
        }
    }
}

/// One step that the frame causes: a range it takes, or, once none it names is in flight, the loss pass.
proof fn lemma_ruled_one(s: LdState, n: LdRun, w: int, k: PacketKind, a: SpecAck, now: u64, q: u64, mad: u64)
    requires
        ld_ok(n),
        0 <= w < n.steps.len(),
        caused(LdCause::Ack { k, a, now, q, mad }, n.steps[w].act),
        thinner(s, n.at(w), k),
        thinner(n.at(w + 1), n.now_state(), k),
        n.steps[w].act is Lost ==> none_left(n.at(w), k, a),
    ensures
        ruled(s, n, w, k, a),
{
    lemma_step_at(n, w);
    lemma_fate_step(n, w);
    let (f, act) = (n.at(w).fl[sp(k)], n.steps[w].act);
    let d = detects(n.at(w), act);
    assert forall|m: int| 0 <= m < d.len() implies (#[trigger] d[m]).space == sp(k) && holds(s.fl[sp(k)], d[m].r.pn) && d[m].lost == !ack_contains(
        a,
        d[m].r.pn,
    ) && !holds(n.now_state().fl[sp(k)], d[m].r.pn) by {
        match act {
            LdAct::Acked { i, .. } => {
                assert(d[m].r == f[i + m]);
            },
            LdAct::Lost { .. } => {
                assert(d[m].r == f[m]);
            },
            _ => {},
        }
        if holds(n.now_state().fl[sp(k)], d[m].r.pn) {
            let e = n.now_state().fl[sp(k)];
            let y = choose|y: int| 0 <= y < e.len() && (#[trigger] e[y]).pn == d[m].r.pn;
            assert(holds(n.at(w + 1).fl[sp(k)], e[y].pn));
        }
    }
}

/// Of the ACK frame `a`, every step.
#[verifier::spinoff_prover]
pub proof fn lemma_ruled(o: LdRun, n: LdRun, k: PacketKind, a: SpecAck, t: u64, tp: AckTp)
    requires
        ld_ok(o),
        ld_ack(o, n, k, a, t, tp.mad),
        ld_ran(o, n, k, a, t, tp),
    ensures
        forall|w: int| o.steps.len() <= w < n.steps.len() ==> #[trigger] ruled(o.now_state(), n, w, k, a),
{
    reveal(ld_ack);
    reveal(ld_ran);
    reveal(ld_by);
    let (m, p) = choose|m: LdRun, q: u64| #[trigger] ld_by(m, n, LdCause::Ack { k, a, now: t, q, mad: tp.mad })
        && did_one(o, m, LdAct::Named { k, largest: a.largest });
    lemma_heard_one_grew(o, m, LdAct::Named { k, largest: a.largest });
    lemma_grew_trans(o, m, n);
    let s = o.now_state();
    let (l, z) = (o.steps.len() as int, n.steps.len() as int);
    let cut = z - tail_len(s, k, a);
    assert(n.at(l) == s && n.steps[l].act == LdAct::Named { k, largest: a.largest }) by {
        reveal(LdRun::grew);
        assert(n.steps.subrange(0, m.steps.len() as int)[l] == m.steps[l]);
        if l > 0 {
            assert(n.steps.subrange(0, l)[l - 1] == o.steps[l - 1]);
        }
    }
    assert forall|x: int| l <= x < z implies !((#[trigger] n.steps[x]).act is Sent) by {
        if x > l {
            assert(caused(LdCause::Ack { k, a, now: t, q: p, mad: tp.mad }, n.steps[x].act));
        }
    }
    assert forall|w: int| l <= w < z implies #[trigger] ruled(s, n, w, k, a) by {
        if w > l {
            lemma_thinner(n, l, w, k);
            if n.steps[w].act is Lost {
                assert(w >= cut);
                lemma_thinner(n, cut, w, k);
            }
            lemma_thinner(n, w + 1, z, k);
            lemma_ruled_one(s, n, w, k, a, t, p, tp.mad);
        }
    }
}

/// Of the ACK frame `a`, a loss pass is the last step but the loss time's: it judges by the estimate the frame leaves, its own sample in
/// it, and by the frame's `max_ack_delay` (RFC 9002 A.7).
pub proof fn lemma_lost_sampled(o: LdRun, n: LdRun, k: PacketKind, a: SpecAck, t: u64, tp: AckTp)
    requires
        ld_ok(o),
        ld_ack(o, n, k, a, t, tp.mad),
        ld_ran(o, n, k, a, t, tp),
    ensures
        forall|w: int| o.steps.len() <= w < n.steps.len() && (#[trigger] n.steps[w]).act is Lost ==> n.at(w).v.rtt == n.now_state().v.rtt
            && n.steps[w].act->Lost_mad == tp.mad,
{
    reveal(ld_ack);
    reveal(ld_ran);
    reveal(ld_by);
    let (m, p) = choose|m: LdRun, q: u64| #[trigger] ld_by(m, n, LdCause::Ack { k, a, now: t, q, mad: tp.mad })
        && did_one(o, m, LdAct::Named { k, largest: a.largest });
    lemma_heard_one_grew(o, m, LdAct::Named { k, largest: a.largest });
    lemma_grew_trans(o, m, n);
    let s = o.now_state();
    let (l, z) = (o.steps.len() as int, n.steps.len() as int);
    let cut = z - tail_len(s, k, a);
    assert(n.steps[l].act == LdAct::Named { k, largest: a.largest }) by {
        reveal(LdRun::grew);
        assert(n.steps.subrange(0, m.steps.len() as int)[l] == m.steps[l]);
    }
    assert forall|w: int| l <= w < z && (#[trigger] n.steps[w]).act is Lost implies n.at(w).v.rtt == n.now_state().v.rtt && n.steps[w].act->Lost_mad
        == tp.mad by {
        assert(w > l);
        assert(caused(LdCause::Ack { k, a, now: t, q: p, mad: tp.mad }, n.steps[w].act));
        if w < cut {
            assert(n.steps[w].act is Acked);
        }
        assert(acks_new(s, k, a));
        let q = choose|q: u64| #[trigger] ended(n.steps, k, t, q);
        if sample_due(s, k, a) && w == z - 4 {
            let x = choose|x: int| 0 <= x < s.fl[sp(k)].len() && (#[trigger] s.fl[sp(k)][x]).pn == a.largest && s.fl[sp(k)][x].epoch
                == s.v.cc[s.fl[sp(k)][x].path].epoch;
            assert(sampled(n.steps, z - 4, k, a, t, tp, sent_as(s.fl[sp(k)][x])));
        }
        assert(w == z - 2);
        lemma_step_at(n, w);
        lemma_step_at(n, w + 1);
    }
}

} // verus!
