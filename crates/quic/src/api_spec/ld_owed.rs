//! When a space owes a probe, of the steps of a history alone: only a PTO that expired with the space due or with a packet of it in flight makes
//! it owe one, and what it owes the next ack-eliciting packet of the space pays (RFC 9002 §6.2.4). And where a packet is given up for one: at
//! the beginning of a poll, before the packets of its datagram (`apart_from`).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::ld_fate::*;
use super::ld_gone::given_up;
use super::ld_run::*;
use super::ld_thm::*;
use crate::api::ld_timer::*;
use crate::api::recovery::*;
use crate::payload::PacketKind;
use crate::rec_link::store_link;

verus! {

/// Step `i` sends a packet of `k` that does more than validate a path.
pub open spec fn pays_for(r: LdRun, i: int, k: PacketKind) -> bool {
    r.steps[i].act matches LdAct::Sent { k: k2, r: p, .. } && k2 == k && !p.path_datagram
}

pub open spec fn probe_due(s: LdState, k: PacketKind) -> bool {
    s.v.probes_owed[sp(k)] > 0
}

pub proof fn lemma_owes_none(first: crate::datagram::PathId, k: PacketKind)
    ensures
        !probe_due(ld_init(first), k),
{
}

/// No step but a PTO's makes a space owe, and none that owes after a step was paid by it.
#[verifier::spinoff_prover]
pub proof fn lemma_owes_step(r: LdRun, i: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        !(r.steps[i].act is Pto),
        probe_due(r.at(i + 1), k),
    ensures
        probe_due(r.at(i), k),
        !pays_for(r, i, k),
{
    lemma_at(r, i);
    lemma_fit(r, i);
    assert(r.at(i).v.probes_owed.len() == 3);
}

/// A PTO's makes the space it is of owe, and those with a packet in flight.
#[verifier::spinoff_prover]
pub proof fn lemma_owes_pto(r: LdRun, i: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        r.steps[i].act is Pto,
        probe_due(r.at(i + 1), k),
    ensures
        rfc_pto_time_and_space(r.at(i).v, r.steps[i].act->Pto_e) is Some,
        probe_due(r.at(i), k) || (rfc_pto_time_and_space(r.at(i).v, r.steps[i].act->Pto_e)->0).1 == k || r.at(i).fl[sp(k)].len() > 0,
{
    lemma_at(r, i);
    lemma_fit(r, i);
    let s = r.at(i);
    let e = r.steps[i].act->Pto_e;
    if !probe_due(s, k) && (rfc_pto_time_and_space(s.v, e)->0).1 != k {
        assert(rfc_probe_spaces(s.v, e)[sp(k)]);
        assert(rec_flight(s.v, k));
        assert(store_link(s.v, k, s.fl[sp(k)])) by {
            assert(ld_fit(s)) by {
                reveal(ld_ok);
                lemma_ld_init_fit(r.first);
                if i > 0 {
                    assert(ld_fit(r.steps[i - 1].to));
                }
            }
            reveal(ld_fit);
        }
    }
}

/// Each packet that the run gave up or freed the record of since `o`, it did before it sent any.
#[verifier::opaque]
pub open spec fn apart_from(o: LdRun, n: LdRun) -> bool {
    forall|v: int| o.steps.len() <= v < n.steps.len() && makes_room((#[trigger] n.steps[v]).act) ==> sents(n.steps.take(v)) == sents(o.steps)
}

/// None of the steps before the `v`th sent.
pub(super) proof fn lemma_sents_still(o: LdRun, n: LdRun, v: int)
    requires
        n.grew(o),
        o.steps.len() <= v <= n.steps.len(),
        forall|u: int| o.steps.len() <= u < v ==> !((#[trigger] n.steps[u]).act is Sent),
    ensures
        sents(n.steps.take(v)) == sents(o.steps),
    decreases v,
{
    let m = o.steps.len() as int;
    if v == m {
        reveal(LdRun::grew);
        assert(n.steps.take(v) =~= o.steps);
    } else {
        lemma_sents_still(o, n, v - 1);
        lemma_sents_take(n.steps, v - 1);
        assert(sents(n.steps.take(v)) =~= sents(n.steps.take(v - 1)));
    }
}

/// A poll's steps, after those of calls that send nothing.
#[verifier::spinoff_prover]
pub proof fn lemma_polled_apart(o: LdRun, n: LdRun, mad: u64, none: bool)
    requires
        ld_polled(o, n, mad, none),
    ensures
        apart_from(o, n),
{
    reveal(ld_polled);
    reveal(apart_from);
    let i = o.steps.len() as int;
    assert(i <= n.steps.len()) by {
        reveal(LdRun::grew);
    }
    assert forall|v: int| i <= v < n.steps.len() && makes_room((#[trigger] n.steps[v]).act) implies sents(n.steps.take(v)) == sents(o.steps) by {
        assert forall|u: int| i <= u < v implies !((#[trigger] n.steps[u]).act is Sent) by {
            assert(room_first(n, i));
        }
        lemma_sents_still(o, n, v);
    }
}

} // verus!
