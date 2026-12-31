//! `ld_fits` on any path (row mm-rec-paths): where no record made room, the packets of a datagram sent on path `q`, none a probe of a PTO,
//! fit together in that path's window as the datagram's first found it, and no lost packet waited for the controller then.
use vstd::prelude::*;

use super::conn_api::SpecRecovery;
use super::ld_after::lemma_step_at;
use super::ld_fate::{lemma_fit, live};
use super::ld_fits::{full, poll_act, polls_on, records_act, unprobing};
use super::ld_fold::takes;
use super::ld_cwnd::{same_window, window_reset};
use super::ld_marks::*;
use super::ld_rtt::declares;
use super::ld_run::*;
use crate::api::recovery::*;
use crate::datagram::PathId;

verus! {

/// One step of a poll that makes no room, on path `q`.
#[verifier::spinoff_prover]
proof fn lemma_poll_step_on(a: LdState, act: LdAct, b: LdState, q: PathId)
    requires
        ld_step(a, act, b),
        rec_inv(a.v),
        poll_act(act),
        !makes_room(act),
        a.v.cc.contains_key(q),
    ensures
        b.v.cc.contains_key(q),
        b.v.cc[q].cwnd == a.v.cc[q].cwnd,
        (act matches LdAct::Sent { probe, .. } ==> !probe) ==> b.v.cc[q].bytes_in_flight == a.v.cc[q].bytes_in_flight + match act {
            LdAct::Sent { r, .. } => if r.path == q { r.size as int } else { 0 },
            _ => 0,
        },
        (act matches LdAct::Sent { r, probe, .. } && !probe && r.path == q && r.size > 0) ==> !lost_pending(a.v)
            && a.v.cc[q].bytes_in_flight + act->Sent_r.size <= a.v.cc[q].cwnd,
{
}

/// The records that leave no room for data go on leaving none.
#[verifier::spinoff_prover]
proof fn lemma_poll_full(a: LdState, act: LdAct, b: LdState)
    requires
        ld_step(a, act, b),
        rec_inv(a.v),
        poll_act(act),
        makes_room(act) ==> scarce(act, a),
    ensures
        makes_room(act) || full(a.v) ==> full(b.v),
        (act matches LdAct::Sent { r, probe, .. } && !probe && r.size > 0 && !cc_gated(r.path_datagram, r.frames)) ==> !full(a.v),
{
}

/// A packet of data that is no probe: no record made room from step `i` of polls up to it.
#[verifier::spinoff_prover]
pub proof fn lemma_no_room_on(r: LdRun, i: int, u: int)
    requires
        ld_ok(r),
        polls_on(r, i),
        unprobing(r, u, u + 1),
        0 <= i <= u < r.steps.len(),
        records_act(r.steps[u].act),
        r.steps[u].act matches LdAct::Sent { r, .. } && r.size > 0,
    ensures
        forall|v: int| i <= v <= u ==> !makes_room((#[trigger] r.steps[v]).act),
{
    assert forall|v: int| i <= v <= u implies !makes_room((#[trigger] r.steps[v]).act) by {
        if makes_room(r.steps[v].act) {
            lemma_full_from(r, i, v, u);
            lemma_at_poll(r, i, u);
            lemma_poll_full(r.at(u), r.steps[u].act, r.at(u + 1));
            assert(!(r.steps[u].act->Sent_probe)) by {
                reveal(unprobing);
            }
        }
    }
}

proof fn lemma_at_poll(r: LdRun, i: int, v: int)
    requires
        ld_ok(r),
        polls_on(r, i),
        0 <= i <= v < r.steps.len(),
    ensures
        ld_step(r.at(v), r.steps[v].act, r.at(v + 1)),
        rec_inv(r.at(v).v),
        poll_act(r.steps[v].act),
        makes_room(r.steps[v].act) ==> scarce(r.steps[v].act, r.at(v)),
{
    reveal(polls_on);
    lemma_step_at(r, v);
    lemma_fit(r, v);
}

proof fn lemma_full_from(r: LdRun, i: int, v: int, j: int)
    requires
        ld_ok(r),
        polls_on(r, i),
        0 <= i <= v < j <= r.steps.len(),
        makes_room(r.steps[v].act),
    ensures
        full(r.at(j).v),
    decreases j - v,
{
    lemma_at_poll(r, i, j - 1);
    lemma_poll_full(r.at(j - 1), r.steps[j - 1].act, r.at(j));
    if v < j - 1 {
        lemma_full_from(r, i, v, j - 1);
    }
}

/// Steps that make no room: path `q`'s window stands, and it has in flight besides what they sent, all of it on `q`.
pub proof fn lemma_even_on(r: LdRun, i: int, p: int, j: int, q: PathId)
    requires
        ld_ok(r),
        polls_on(r, i),
        0 <= i <= p <= j <= r.steps.len(),
        r.at(p).v.cc.contains_key(q),
        forall|v: int| p <= v < j ==> !makes_room((#[trigger] r.steps[v]).act),
    ensures
        r.at(j).v.cc.contains_key(q),
        r.at(j).v.cc[q].cwnd == r.at(p).v.cc[q].cwnd,
        unprobing(r, p, j) && (forall|v: int| p <= v < j ==> ((#[trigger] r.steps[v]).act matches LdAct::Sent { r, .. } ==> r.path == q))
            ==> r.at(j).v.cc[q].bytes_in_flight == r.at(p).v.cc[q].bytes_in_flight + sent_bytes(r, p, j),
    decreases j - p,
{
    if p < j {
        lemma_even_on(r, i, p, j - 1, q);
        lemma_at_poll(r, i, j - 1);
        lemma_poll_step_on(r.at(j - 1), r.steps[j - 1].act, r.at(j), q);
        reveal(unprobing);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7
//# An endpoint MUST NOT send a packet if it would cause bytes_in_flight
//# (see Appendix B.2) to be larger than the congestion window, unless
//# the packet is sent on a PTO timer expiration (see Section 6.2) or
//# when entering recovery (see Section 7.3.2).
/// The packets that the steps `p` to `u` sent, all on path `q` and none a probe, fit together in its window as step `p` found it.
#[verifier::spinoff_prover]
pub proof fn lemma_fits_on(r: LdRun, i: int, p: int, u: int, q: PathId)
    requires
        ld_ok(r),
        polls_on(r, i),
        unprobing(r, p, u + 1),
        0 <= i <= p <= u < r.steps.len(),
        r.steps[u].act matches LdAct::Sent { r, .. } && r.size > 0 && r.path == q,
        r.at(p).v.cc.contains_key(q),
        forall|v: int| p <= v <= u ==> !makes_room((#[trigger] r.steps[v]).act),
        forall|v: int| p <= v <= u ==> ((#[trigger] r.steps[v]).act matches LdAct::Sent { r, .. } ==> r.path == q),
    ensures
        !lost_pending(r.at(p).v),
        r.at(p).v.cc[q].bytes_in_flight + sent_bytes(r, p, u + 1) <= r.at(p).v.cc[q].cwnd,
{
    assert(unprobing(r, p, u)) by {
        reveal(unprobing);
    }
    lemma_even_on(r, i, p, u, q);
    lemma_at_poll(r, i, u);
    lemma_poll_step_on(r.at(u), r.steps[u].act, r.at(u + 1), q);
    assert(!(r.steps[u].act->Sent_probe)) by {
        reveal(unprobing);
    }
    lemma_stands(r, i, p, u, q);
}

/// ... and the controller had the same losses waiting at step `p` as at step `u`.
proof fn lemma_stands(r: LdRun, i: int, p: int, u: int, q: PathId)
    requires
        ld_ok(r),
        polls_on(r, i),
        0 <= i <= p <= u < r.steps.len(),
        forall|v: int| p <= v <= u ==> !makes_room((#[trigger] r.steps[v]).act),
    ensures
        lost_pending(r.at(p).v) == lost_pending(r.at(u).v),
    decreases u - p,
{
    if p < u {
        lemma_stands(r, i, p, u - 1, q);
        lemma_at_poll(r, i, u - 1);
        lemma_backlog_on(r.at(u - 1), r.steps[u - 1].act, r.at(u));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_backlog_on(a: LdState, act: LdAct, b: LdState)
    requires
        ld_step(a, act, b),
        rec_inv(a.v),
        poll_act(act),
        !makes_room(act),
    ensures
        lost_pending(b.v) == lost_pending(a.v),
{
}

/// The window of path `q` after any step but its replacement or validation (`Reset`): the controller takes the packet that waits first if
/// it went on `q`, and persistent congestion after a lost batch puts it to the least; else it stands.
pub proof fn lemma_cwnd_step_on(r: LdRun, i: int, q: PathId)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        r.at(i).v.cc.contains_key(q),
        r.steps[i].act matches LdAct::Reset { q: p } ==> p != q,
        r.steps[i].act matches LdAct::Path { q: p } ==> p != q,
    ensures
        ({
            let (s, act, t) = (r.at(i), r.steps[i].act, r.at(i + 1));
            let (p, c, d) = (takes(s, act), s.v.cc[q], t.v.cc[q]);
            let e = if p.len() > 0 && (p[0].lost || live(s.v, p[0])) && p[0].r.path == q {
                if p[0].lost { cc_on_lost(c, p[0].r, s.clock) } else { cc_on_acked(c, p[0].r) }
            } else {
                c
            };
            &&& t.v.cc.contains_key(q)
            &&& same_window(d, if declares(s, act, t.v, q) { window_reset(e) } else { e })
        }),
{
    let (s, act, t) = (r.at(i), r.steps[i].act, r.at(i + 1));
    lemma_step_at(r, i);
    lemma_fit(r, i);
    if act is Pump {
        lemma_cwnd_pump_on(s, act->Pump_mad, t, q);
    } else {
        lemma_cwnd_other_on(s, act, t, q);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_cwnd_other_on(s: LdState, act: LdAct, t: LdState, q: PathId)
    requires
        ld_step(s, act, t),
        rec_inv(s.v),
        !(act is Pump),
        s.v.cc.contains_key(q),
        act matches LdAct::Reset { q: p } ==> p != q,
        act matches LdAct::Path { q: p } ==> p != q,
    ensures
        t.v.cc.contains_key(q),
        same_window(t.v.cc[q], s.v.cc[q]),
{
}

#[verifier::spinoff_prover]
proof fn lemma_cwnd_pump_on(s: LdState, mad: u64, t: LdState, q: PathId)
    requires
        rec_step_pump(s.v, t.v, mad, s.clock),
        rec_inv(s.v),
        s.v.cc.contains_key(q),
    ensures
        ({
            let act = LdAct::Pump { mad, now: s.clock };
            let (p, c, d) = (takes(s, act), s.v.cc[q], t.v.cc[q]);
            let e = if p.len() > 0 && (p[0].lost || live(s.v, p[0])) && p[0].r.path == q {
                if p[0].lost { cc_on_lost(c, p[0].r, s.clock) } else { cc_on_acked(c, p[0].r) }
            } else {
                c
            };
            &&& t.v.cc.contains_key(q)
            &&& same_window(d, if declares(s, act, t.v, q) { window_reset(e) } else { e })
        }),
{
    hide(pc_declared);
    let v = s.v;
    assert(v.cc.dom().contains(q) && v.rtt.dom().contains(q));
    if v.teardown == 0 && v.backlog.len() > 0 {
        let x = v.backlog[0];
        let r = x.records[x.next as int];
        if x.lost && pc_takes(x) && pc_due(v, x) {
            let done = SpecRecovery { backlog: t.v.backlog, ..pump_mid(v, x, r, s.clock) };
            assert(t.v == pc_apply(done, pc_before(x), pc_upto(x), x.floor, x.est, x.mad));
            assert(done.cc.contains_key(q) && done.rtt == v.rtt);
            super::ld_rtt::lemma_declared_same(pc_upto(x), q, done.cc[q], t.v.cc[q], pc_rtt(done.rtt[q], x.floor), pc_rtt(t.v.rtt[q], x.floor), est_dur(x.est, q, x.mad));
            super::ld_rtt::lemma_declared_same(pc_before(x), q, done.cc[q], t.v.cc[q], pc_rtt(done.rtt[q], x.floor), pc_rtt(t.v.rtt[q], x.floor), est_dur(x.est, q, x.mad));
        }
    }
}

} // verus!
