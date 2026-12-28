//! `ld_fits` on any path (row mm-rec-paths): where no record made room, the packets of a datagram sent on path `q`, none a probe of a PTO,
//! fit together in that path's window as the datagram's first found it, and no lost packet waited for the controller then.
use vstd::prelude::*;

use super::conn_api::SpecRecovery;
use super::ld_after::lemma_step_at;
use super::ld_fate::lemma_fit;
use super::ld_fits::{full, poll_act, polls_on, records_act, unprobing};
use super::ld_marks::*;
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
        makes_room(act) ==> crowded(a),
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
        makes_room(r.steps[v].act) ==> crowded(r.at(v)),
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

} // verus!
