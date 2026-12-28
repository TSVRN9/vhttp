//! A history in which nothing was sent in flight has no round trip sample (RFC 9002 §5.1: a sample is of a packet we
//! sent): the estimate is still the initial one (§6.2.2), so is the probe timeout made of it. The connection that a
//! client's first datagram closes has such a history.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::ld_aloft::*;
use super::ld_fold::waiting;
use super::ld_rtt::{lemma_rtt_like_step, rtt_like};
use super::ld_run::*;
use crate::api::recovery::{rec_init, rec_inv, rec_step_validated};
use crate::datagram::PathId;

verus! {

proof fn lemma_init_inv(z: PathId)
    ensures
        rec_inv(rec_init(z)),
{
    reveal(rec_inv);
}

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

/// ... and of the first `i` steps: the smoothed round trip and its variation are the initial ones. A path started again
/// has them too.
proof fn lemma_unsent_at(r: LdRun, z: PathId, i: int)
    requires
        ld_ok(r),
        r.first == z,
        sents(r.steps).len() == 0,
        0 <= i <= r.steps.len(),
    ensures
        rtt_like(rec_init(z), r.at(i).v, z),
    decreases i,
{
    if i == 0 {
        assert(r.at(0).v == rec_init(z));
    } else {
        let v = i - 1;
        lemma_unsent_at(r, z, v);
        lemma_unsent_step(r, v);
        lemma_step_at(r, v);
        super::ld_thm::lemma_at(r, v);
        let (a, act, b) = (r.at(v), r.steps[v].act, r.at(i));
        assert(rec_inv(a.v)) by {
            if v > 0 {
                reveal(ld_fit);
            } else {
                lemma_init_inv(z);
            }
        }
        if act is Reset {
            assert(rec_step_validated(a.v, b.v, act->Reset_q));
        } else {
            lemma_rtt_like_step(a, act, b, z);
        }
    }
}

/// With nothing sent, the smoothed round trip and its variation are the initial ones.
pub proof fn lemma_unsent_rtt(r: LdRun, z: PathId)
    requires
        ld_ok(r),
        r.first == z,
        sents(r.steps).len() == 0,
    ensures
        rtt_like(rec_init(z), r.now_state().v, z),
{
    lemma_unsent_at(r, z, r.steps.len() as int);
}

} // verus!
