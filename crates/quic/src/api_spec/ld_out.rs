//! When the loss detection timer opens a new burst allowance (RFC 9002 §7.7), and how many spaces owe a probe at once (§6.2.4).
use vstd::prelude::*;

use super::conn_api::SpecRecovery;
use super::ld_run::*;
use crate::api::ld_timer::*;
use crate::api::recovery::*;
use crate::payload::PacketKind;

verus! {

/// `act` declares packets lost, or a PTO fires.
pub open spec fn runs_out(act: LdAct) -> bool {
    act is Pto || (act matches LdAct::Lost { n, .. } && n > 0)
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.7
//# Sending multiple packets into the network without any delay between them creates a
//# packet burst that might cause short-term congestion and losses.
/// Since step `i` a packet was declared lost or a PTO fired.
#[verifier::opaque]
pub open spec fn ran_out(n: LdRun, i: int) -> bool {
    exists|v: int| i <= v < n.steps.len() && runs_out((#[trigger] n.steps[v]).act)
}

pub proof fn lemma_out_none(n: LdRun, i: int)
    requires
        i >= n.steps.len(),
    ensures
        !ran_out(n, i),
{
    reveal(ran_out);
}

/// One more step.
pub proof fn lemma_out_then(o: LdRun, act: LdAct, to: LdState, i: int)
    requires
        0 <= i <= o.steps.len(),
    ensures
        ran_out(o.then(act, to), i) == (ran_out(o, i) || runs_out(act)),
{
    reveal(ran_out);
    let n = o.then(act, to);
    if ran_out(o, i) {
        let v = choose|v: int| i <= v < o.steps.len() && runs_out((#[trigger] o.steps[v]).act);
        assert(n.steps[v] == o.steps[v]);
    }
    if runs_out(act) {
        assert(n.steps[o.steps.len() as int].act == act);
    }
    if ran_out(n, i) {
        let v = choose|v: int| i <= v < n.steps.len() && runs_out((#[trigger] n.steps[v]).act);
        if v < o.steps.len() {
            assert(n.steps[v] == o.steps[v]);
        }
    }
}

/// Two parts of a history.
pub proof fn lemma_out_grew(a: LdRun, b: LdRun, c: LdRun)
    requires
        b.grew(a),
        c.grew(b),
    ensures
        ran_out(c, a.steps.len() as int) == (ran_out(b, a.steps.len() as int) || ran_out(c, b.steps.len() as int)),
{
    reveal(ran_out);
    reveal(LdRun::grew);
    let (i, m) = (a.steps.len() as int, b.steps.len() as int);
    assert forall|v: int| 0 <= v < m implies #[trigger] c.steps[v] == b.steps[v] by {}
    if ran_out(b, i) {
        let v = choose|v: int| i <= v < m && runs_out((#[trigger] b.steps[v]).act);
        assert(runs_out(c.steps[v].act));
    }
    if ran_out(c, m) {
        let v = choose|v: int| m <= v < c.steps.len() && runs_out((#[trigger] c.steps[v]).act);
        assert(i <= v);
    }
    if ran_out(c, i) {
        let v = choose|v: int| i <= v < c.steps.len() && runs_out((#[trigger] c.steps[v]).act);
        if v < m {
            assert(runs_out(b.steps[v].act));
        }
    }
}

/// The spaces that owe a probe.
pub open spec fn owing(v: SpecRecovery) -> nat {
    one_if(v.probes_owed[0] > 0) + one_if(v.probes_owed[1] > 0) + one_if(v.probes_owed[2] > 0)
}

pub open spec fn one_if(b: bool) -> nat {
    if b { 1 } else { 0 }
}

/// The 1-RTT space owes a probe only once the others are discarded, and a discarded one owes none.
#[verifier::opaque]
pub open spec fn owes_apart(v: SpecRecovery) -> bool {
    &&& v.probes_owed.len() == 3 && v.space_gen.len() == 3
    &&& v.probes_owed[2] > 0 ==> v.space_gen[0] > 0 && v.space_gen[1] > 0
    &&& forall|j: int| 0 <= j < 3 && v.space_gen[j] > 0 ==> #[trigger] v.probes_owed[j] == 0
}

/// Step `act` makes `v` owe what it did, but a PTO.
#[verifier::spinoff_prover]
pub proof fn lemma_owing_step(a: LdState, act: LdAct, b: LdState)
    requires
        ld_step(a, act, b),
        owes_apart(a.v),
    ensures
        owes_apart(b.v),
        !(act is Pto) ==> owing(b.v) <= owing(a.v),
        // While any probe is owed a packet of data is one of them.
        act matches LdAct::Sent { r, .. } && !r.path_datagram && owing(a.v) > 0 ==> owing(b.v) < owing(a.v),
{
    reveal(owes_apart);
    match act {
        LdAct::Discard { k } => {
            assert(forall|j: int| 0 <= j < 3 ==> #[trigger] b.v.probes_owed[j] == if j == sp(k) { 0 } else { a.v.probes_owed[j] });
            assert(forall|j: int| 0 <= j < 3 ==> #[trigger] b.v.space_gen[j] == if j == sp(k) { (a.v.space_gen[j] + 1) as u32 } else { a.v.space_gen[j] });
        },
        LdAct::Sent { k, r, probe } => {
            assert(forall|j: int| 0 <= j < 3 ==> #[trigger] b.v.probes_owed[j] == if probe && j == sp(k) { 0 } else { a.v.probes_owed[j] });
        },
        LdAct::Pto { e, t } => {
            let x = rfc_pto_time_and_space(a.v, e)->0;
            assert(rfc_pto_time(a.v, e, x.1) is Some);
        },
        _ => {},
    }
}

/// So a PTO owes two probes at most (RFC 9002 §6.2.4 lets two datagrams go for it).
pub proof fn lemma_owing_two(v: SpecRecovery)
    requires
        owes_apart(v),
    ensures
        owing(v) <= 2,
{
    reveal(owes_apart);
    assert(v.space_gen[0] > 0 ==> v.probes_owed[0] == 0);
}

#[verifier::spinoff_prover]
pub proof fn lemma_owes_apart(r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
    ensures
        owes_apart(r.at(i).v),
    decreases i,
{
    if i == 0 {
        reveal(owes_apart);
    } else {
        lemma_owes_apart(r, i - 1);
        let x = r.steps[i - 1];
        assert(ld_step(r.at(i - 1), x.act, x.to)) by { reveal(ld_ok); }
        lemma_owing_step(r.at(i - 1), r.steps[i - 1].act, r.at(i));
    }
}

} // verus!
