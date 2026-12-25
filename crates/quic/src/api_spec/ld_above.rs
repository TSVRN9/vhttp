//! A packet leaves under a number above every one that the ACK frames read before it name (`lemma_sent_above`): RFC 9000 §13.1 refuses an
//! ACK frame for a packet not sent, and each packet takes its number after the last frame read (`ld_run::numbered`).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::ld_fate::*;
use super::ld_last::*;
use super::ld_run::*;
use super::ld_thm::*;
use crate::api::recovery::*;
use crate::payload::PacketKind;

verus! {

/// Below the next number, and below the last one given if its packet is still to leave.
spec fn below(r: LdRun, i: int, k: PacketKind) -> bool {
    r.at(i).la[sp(k)] matches Some(m) ==> m + (if numbered(r.steps.take(i), k) { 2int } else { 1 }) <= r.at(i).next[sp(k)]
}

/// The largest number named only grows.
spec fn tops(a: LdState, b: LdState, k: PacketKind) -> bool {
    a.la[sp(k)] matches Some(m) ==> (b.la[sp(k)] matches Some(n) && m <= n)
}

proof fn lemma_below_one(a: LdState, act: LdAct, b: LdState, k: PacketKind, was: bool)
    requires
        ld_step(a, act, b),
        shaped(a),
        a.la[sp(k)] matches Some(m) ==> m + (if was { 2int } else { 1 }) <= a.next[sp(k)],
    ensures
        b.la[sp(k)] matches Some(m) ==> m + (if numbered_by(act, k, was) { 2int } else { 1 }) <= b.next[sp(k)],
        tops(a, b, k),
{
}

proof fn lemma_below(r: LdRun, i: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
    ensures
        below(r, i, k),
    decreases i,
{
    if i > 0 {
        lemma_below(r, i - 1, k);
        lemma_shaped(r, i - 1);
        lemma_at(r, i - 1);
        lemma_below_one(r.at(i - 1), r.steps[i - 1].act, r.at(i), k, numbered(r.steps.take(i - 1), k));
    }
}

proof fn lemma_tops(r: LdRun, i: int, j: int, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
    ensures
        tops(r.at(i), r.at(j), k),
    decreases j - i,
{
    if i < j {
        lemma_tops(r, i, j - 1, k);
        lemma_below(r, j - 1, k);
        lemma_shaped(r, j - 1);
        lemma_at(r, j - 1);
        lemma_below_one(r.at(j - 1), r.steps[j - 1].act, r.at(j), k, numbered(r.steps.take(j - 1), k));
    }
}

/// `p` of `k` is above every number that an ACK frame of `k` named before the state `s`.
pub open spec fn above(s: LdState, k: PacketKind, pn: u64) -> bool {
    s.la[sp(k)] matches Some(m) ==> m < pn
}

/// The `x`th packet in flight, which left between steps `i` and `j`, is above every number named before step `i`.
pub proof fn lemma_sent_above(r: LdRun, i: int, j: int, x: int)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        sents(r.steps.take(i)).len() <= x < sents(r.steps.take(j)).len(),
    ensures
        above(r.at(i), sents(r.steps.take(j))[x].0, sents(r.steps.take(j))[x].1.pn),
    decreases j - i,
{
    if i < j {
        lemma_sents_take(r.steps, j - 1);
        let ys = sents(r.steps.take(j - 1));
        if x < ys.len() {
            lemma_sent_above(r, i, j - 1, x);
        } else {
            let act = r.steps[j - 1].act;
            assert(act is Sent);
            let k = act->Sent_k;
            lemma_at(r, j - 1);
            lemma_shaped(r, j - 1);
            lemma_below(r, j - 1, k);
            lemma_tops(r, i, j - 1, k);
        }
    }
}

} // verus!
