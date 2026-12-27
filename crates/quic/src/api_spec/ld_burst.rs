//! The burst limit of a transmit (RFC 9002 §7.7), whatever paths the connection has: `ld_fits` has it, with the window, of a connection on path 0.
use vstd::prelude::*;

use super::ld_after::lemma_step_at;
use super::ld_fate::lemma_fit;
use super::ld_fits::*;
use super::ld_marks::*;
use super::ld_run::*;
use crate::api::recovery::*;

verus! {

/// One step of a poll.
#[verifier::spinoff_prover]
proof fn lemma_poll_burst(a: LdState, act: LdAct, b: LdState)
    requires
        ld_step(a, act, b),
        rec_inv(a.v),
        poll_act(act),
    ensures
        b.v.burst_sent >= a.v.burst_sent,
        !(act is Sent) ==> b.v.burst_sent == a.v.burst_sent,
        (act matches LdAct::Sent { r, probe, .. } && !probe) ==> {
            let r = act->Sent_r;
            &&& r.size > 0 ==> a.v.burst_sent + r.size <= BURST
            &&& b.v.burst_sent == a.v.burst_sent + r.size
        },
{
}

proof fn lemma_poll_in(r: LdRun, i: int, v: int)
    requires
        ld_ok(r),
        polls_on(r, i),
        0 <= i <= v < r.steps.len(),
    ensures
        ld_step(r.at(v), r.steps[v].act, r.at(v + 1)),
        rec_inv(r.at(v).v),
        poll_act(r.steps[v].act),
{
    reveal(polls_on);
    lemma_step_at(r, v);
    lemma_fit(r, v);
}

/// The steps of polls lower no count of a burst, and count just the packets that are no probe.
pub proof fn lemma_polls_burst(r: LdRun, i: int, p: int, j: int)
    requires
        ld_ok(r),
        polls_on(r, i),
        0 <= i <= p <= j <= r.steps.len(),
    ensures
        r.at(p).v.burst_sent <= r.at(j).v.burst_sent,
        unprobing(r, p, j) ==> r.at(p).v.burst_sent + sent_bytes(r, p, j) == r.at(j).v.burst_sent,
    decreases j - p,
{
    if p < j {
        reveal(unprobing);
        lemma_polls_burst(r, i, p, j - 1);
        lemma_poll_in(r, i, j - 1);
        lemma_poll_burst(r.at(j - 1), r.steps[j - 1].act, r.at(j));
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.7
//# Sending multiple packets into the network without any delay between them creates a
//# packet burst that might cause short-term congestion and losses.
/// The packets that the steps `p` to `u` sent, none a probe, fit together in the burst limit as step `p` found it.
pub proof fn lemma_fits_burst(r: LdRun, i: int, p: int, u: int)
    requires
        ld_ok(r),
        polls_on(r, i),
        unprobing(r, p, u + 1),
        0 <= i <= p <= u < r.steps.len(),
        r.steps[u].act matches LdAct::Sent { r, .. } && r.size > 0,
    ensures
        r.at(p).v.burst_sent + sent_bytes(r, p, u + 1) <= BURST,
{
    lemma_poll_in(r, i, u);
    lemma_poll_burst(r.at(u), r.steps[u].act, r.at(u + 1));
    assert(!(r.steps[u].act->Sent_probe) && unprobing(r, p, u)) by {
        reveal(unprobing);
    }
    lemma_polls_burst(r, i, p, u);
}

} // verus!
