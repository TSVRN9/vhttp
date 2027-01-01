//! Every record of a batch that waits for the controller is of a packet that was sent, on the path it was sent on, whatever paths the
//! connection has: a batch is what a step detected of the packets in flight, and it keeps its records while it waits (RFC 9002 B.8).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::conn_api::*;
use super::ld_aloft::{lemma_in_sents, n_sent};
use super::ld_fate::*;
use super::ld_fold::detects;
use super::ld_run::*;
use super::ld_thm::*;
use crate::api::recovery::*;
use crate::datagram::PathId;
use crate::payload::PacketKind;

verus! {

/// A batch after a step is one that waited before it, its records unchanged, or has the records the step detected.
proof fn lemma_batch_step(a: LdState, act: LdAct, b: LdState, n: int)
    requires
        ld_step(a, act, b),
        shaped(a),
        0 <= n < b.v.backlog.len(),
    ensures
        (exists|i: int| 0 <= i < a.v.backlog.len() && #[trigger] a.v.backlog[i].records == b.v.backlog[n].records) || (picks(a, act) matches Some((k, x, y))
            && b.v.backlog[n].records == a.fl[sp(k)].subrange(x, y) && 0 <= x <= y <= a.fl[sp(k)].len()),
{
    let (u, v) = (a.v.backlog, b.v.backlog);
    let same = |i: int| 0 <= i < u.len() && u[i].records == v[n].records;
    match act {
        LdAct::Acked { k, i, j, .. } => {
            let s = a.fl[sp(k)];
            assert(detected(a.v, b.v, k, false, s.subrange(i, j), 0));
            if n < u.len() {
                assert(same(n));
            }
        },
        LdAct::Lost { k, n: c, mad, .. } => {
            let s = a.fl[sp(k)];
            assert(detected(a.v, b.v, k, true, s.take(c), mad));
            assert(s.subrange(0, c) =~= s.take(c));
            if n < u.len() {
                assert(same(n));
            }
        },
        LdAct::Evicted { k, mad } => {
            let s = a.fl[sp(k)];
            assert(detected(a.v, b.v, k, true, s.subrange(1, 1 + evict_n(a, k)), mad));
            if n < u.len() {
                assert(same(n));
            }
        },
        LdAct::Pump { .. } => {
            assert(v == u || v == u.skip(1) || u.len() > 0 && v == u.update(0, SpecRecBatch { next: u[0].next + 1, ..u[0] }));
            if v == u.skip(1) {
                assert(same(n + 1));
            } else {
                assert(same(n));
            }
        },
        _ => {
            assert(v == u);
            assert(same(n));
        },
    }
}

/// The `j`th record of the `n`th batch that waits after `i` steps is of the `x`th packet sent, and on its path.
pub proof fn lemma_batch_sent(r: LdRun, i: int, n: int, j: int) -> (x: int)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
        0 <= n < r.at(i).v.backlog.len(),
        0 <= j < r.at(i).v.backlog[n].records.len(),
    ensures
        0 <= x < sents(r.steps).len(),
        sents(r.steps)[x].1.path == r.at(i).v.backlog[n].records[j].path,
    decreases i,
{
    assert(i > 0);
    let (a, act, b) = (r.at(i - 1), r.steps[i - 1].act, r.at(i));
    lemma_at(r, i - 1);
    lemma_shaped(r, i - 1);
    lemma_batch_step(a, act, b, n);
    if exists|v: int| 0 <= v < a.v.backlog.len() && #[trigger] a.v.backlog[v].records == b.v.backlog[n].records {
        let v = choose|v: int| 0 <= v < a.v.backlog.len() && #[trigger] a.v.backlog[v].records == b.v.backlog[n].records;
        lemma_batch_sent(r, i - 1, v, j)
    } else {
        let (k, x, y) = picks(a, act)->0;
        let z = lemma_in_sents(r, i - 1, k, x + j);
        let (q, f) = (sents(r.steps)[z].1, a.fl[sp(k)][x + j]);
        assert(after_acked(q).path == after_acked(f).path);
        z
    }
}

/// A run that sent nothing in flight detects nothing and takes no sample: every estimator is at its initial value (RFC 9002 §5.2).
#[verifier::spinoff_prover]
pub proof fn lemma_unsent_rtt(r: LdRun, i: int)
    requires
        ld_ok(r),
        sents(r.steps).len() == 0,
        0 <= i <= r.steps.len(),
    ensures
        r.at(i).v.backlog.len() == 0,
        forall|p: PathId| #[trigger] r.at(i).v.rtt.contains_key(p) ==> r.at(i).v.rtt[p] == rtt_init(),
    decreases i,
{
    if i > 0 {
        lemma_unsent_rtt(r, i - 1);
        lemma_at(r, i - 1);
        lemma_fit(r, i - 1);
        if r.at(i).v.backlog.len() > 0 {
            assert(0 < r.at(i).v.backlog[0].records.len());
            let x = lemma_batch_sent(r, i, 0, 0);
        }
    }
}

} // verus!
