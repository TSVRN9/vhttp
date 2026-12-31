//! Recovery's round trip over a history that goes on by no frame.
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

use crate::gone_lead::lemma_prefix_run;
use crate::gone_took::lemma_idle_rtt;
use quic::api_spec::ld_frames::*;
use quic::api_spec::ld_path::homed;
use quic::api_spec::ld_run::{ld_ok, LdRun};

verus! {

/// A history that another goes on from by no frame: the same round trip.
pub(crate) proof fn lemma_idle_same(o: LdRun, n: LdRun)
    requires
        ld_idle(o, n),
        ld_ok(n),
        homed(n, 0),
    ensures
        o.now_state().v.rtt[0] == n.now_state().v.rtt[0],
{
    let (i, j) = (o.steps.len() as int, n.steps.len() as int);
    assert(o.now_state() == n.at(i) && 0 <= i <= j && forall|v: int| i <= v < j ==> no_frames((#[trigger] n.steps[v]).act)) by {
        reveal(ld_idle);
        lemma_prefix_run(o, n);
    }
    lemma_idle_rtt(n, i, j);
    assert(n.at(j) == n.now_state());
}

} // verus!
