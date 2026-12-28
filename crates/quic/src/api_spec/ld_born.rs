//! A history in which nothing was sent in flight has no round trip sample (RFC 9002 §5.1: a sample is of a packet we
//! sent): the estimate is still the initial one (§6.2.2), so is the probe timeout made of it. The connection that a
//! client's first datagram closes has such a history.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::ld_aloft::*;
use super::ld_fold::waiting;
use super::ld_path::unreset;
use super::ld_rtt::{lemma_rtt_like, rtt_like};
use super::ld_run::*;
use crate::api::recovery::{rec_init, rec_inv};
use crate::datagram::PathId;

verus! {

/// A step that takes a sample reads a detected packet that waits for the controller still.
proof fn lemma_sample_waits(a: LdState, act: LdAct, b: LdState)
    requires
        ld_step(a, act, b),
        rec_inv(a.v),
        act is Sample,
    ensures
        waiting(a.v.backlog).len() > 0,
{
    let w = a.v;
    assert(acked_in(w, act->Sample_k, act->Sample_r));
    assert(w.backlog.len() > 0);
    assert(w.backlog.last().next < w.backlog.last().records.len()) by {
        reveal(rec_inv);
    }
}

/// The step `v` of a history, and the state it starts from.
proof fn lemma_step_at(r: LdRun, v: int)
    requires
        ld_ok(r),
        0 <= v < r.steps.len(),
    ensures
        ld_step(r.at(v), r.steps[v].act, r.steps[v].to),
        v > 0 ==> ld_fit(r.at(v)),
        v == 0 ==> r.at(v).v.backlog.len() == 0,
{
    reveal(ld_ok);
    if v > 0 {
        assert(ld_fit(r.steps[v - 1].to));
    }
}

/// No step takes a sample: a sample is of a packet detected and not declared yet, and there is none.
proof fn lemma_unsent_step(r: LdRun, v: int)
    requires
        ld_ok(r),
        0 <= v < r.steps.len(),
        sents(r.steps).len() == 0,
    ensures
        !(r.steps[v].act is Sample),
{
    hide(ld_step);
    hide(ld_fit);
    hide(ld_ok);
    if r.steps[v].act is Sample {
        lemma_step_at(r, v);
        let a = r.at(v);
        assert(v > 0) by {
            reveal(ld_step);
        }
        assert(rec_inv(a.v)) by {
            reveal(ld_fit);
        }
        lemma_sample_waits(a, r.steps[v].act, r.steps[v].to);
        lemma_queued_ok(r, v);
        reveal(queued_ok);
        let w = waiting(a.v.backlog);
        let f = w[0];
        assert(exists|x: int| 0 <= x < n_sent(r, v) && #[trigger] is_sent(r, x, f));
        let x = choose|x: int| 0 <= x < n_sent(r, v) && #[trigger] is_sent(r, x, f);
        lemma_sents_in(r, v, x);
    }
}

/// With nothing sent and no path started again, the smoothed round trip and its variation are the initial ones.
pub proof fn lemma_unsent_rtt(r: LdRun, z: PathId)
    requires
        ld_ok(r),
        r.first == z,
        unreset(r),
        sents(r.steps).len() == 0,
    ensures
        rtt_like(rec_init(z), r.now_state().v, z),
{
    reveal(unreset);
    assert forall|v: int| 0 <= v < r.steps.len() implies !((#[trigger] r.steps[v]).act is Sample) && !(r.steps[v].act is Reset) by {
        lemma_unsent_step(r, v);
    }
    assert(r.at(0).v == rec_init(z));
    lemma_rtt_like(r, 0, r.steps.len() as int, z);
}

} // verus!
