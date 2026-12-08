//! Rulings H34F-R18, H34F-R19: `flush` serves the pending queue round robin, so every queued entry is written in turn. An entry
//! never moves back in the queue between flushes while it stays queued (`pq_path`: a push goes to the back, a removal
//! moves the back entry into the hole), and each flush writes the first `F_CALLS` entries and moves the rest `F_CALLS` places forward
//! (`pq_rr_flush`). So an entry `r` places from the front is written within `r / F_CALLS + 1` flushes: within
//! `ceil(H3S_PENDING_CAP / F_CALLS) = 7` (`lemma_rr_live`, `lemma_rr_bound`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api_spec::h3s_view::SpecPending;
use crate::h3_server_api::*;
use crate::h3s_pump::F_CALLS;
use crate::h3s_queue::*;

verus! {

/// Entry `k` of `p` is stream `id`'s.
pub open spec fn pq_at(p: Seq<SpecPending>, k: int, id: u64) -> bool {
    0 <= k < p.len() && p[k].id == id
}

/// One flush: `att` are the streams it wrote, in order; the first `F_CALLS` entries (or all) were written, and the
/// entries after them moved `F_CALLS` places forward.
pub open spec fn pq_rr_flush(v0: Seq<SpecPending>, v1: Seq<SpecPending>, att: Seq<u64>) -> bool {
    &&& forall|j: int| 0 <= j < v0.len() && j < F_CALLS ==> j < att.len() && #[trigger] att[j] == v0[j].id
    &&& forall|k: int| F_CALLS <= k < v0.len() ==> k - F_CALLS < v1.len() && #[trigger] v1[k - F_CALLS] == v0[k]
}

/// Any other change of the queue: an entry still queued is no further from the front.
pub open spec fn pq_kept_order(v0: Seq<SpecPending>, v1: Seq<SpecPending>) -> bool {
    forall|k: int, j: int, id: u64| #[trigger] pq_at(v0, k, id) && #[trigger] pq_at(v1, j, id) ==> j <= k
}

/// `path` runs from `v0` to `v1` by single queue operations, each keeping the order (a glue call may remove an entry
/// and push one of the same stream later, so two states alone do not say the entry stayed).
pub open spec fn pq_path(v0: Seq<SpecPending>, v1: Seq<SpecPending>, path: Seq<Seq<SpecPending>>) -> bool {
    &&& path.len() >= 1
    &&& path[0] == v0
    &&& path.last() == v1
    &&& forall|i: int| 0 <= i < path.len() - 1 ==> pq_kept_order(#[trigger] path[i], path[i + 1])
}

/// A change of the queue between two states of a trace: a flush with the streams it wrote, or other operations.
pub enum RrStep {
    Flush(Seq<u64>),
    Other(Seq<Seq<SpecPending>>),
}

pub open spec fn rr_ok(v0: Seq<SpecPending>, v1: Seq<SpecPending>, s: RrStep) -> bool {
    match s {
        RrStep::Flush(att) => pq_rr_flush(v0, v1, att),
        RrStep::Other(path) => pq_path(v0, v1, path),
    }
}

/// Stream `id` is queued in every state the steps pass through.
pub open spec fn rr_stays(st: Seq<RrStep>, id: u64) -> bool {
    forall|i: int, m: int|
        0 <= i < st.len() && #[trigger] st[i] is Other && 0 <= m < st[i]->Other_0.len() ==> pq_has(
            #[trigger] st[i]->Other_0[m],
            id,
        )
}

/// The flushes among the steps.
pub open spec fn rr_flushes(st: Seq<RrStep>) -> nat
    decreases st.len(),
{
    if st.len() == 0 {
        0
    } else {
        rr_flushes(st.drop_last()) + if st.last() is Flush {
            1nat
        } else {
            0nat
        }
    }
}

/// Stream `id` was written by none of the flushes.
pub open spec fn rr_unwritten(st: Seq<RrStep>, id: u64) -> bool {
    forall|i: int, j: int|
        0 <= i < st.len() && #[trigger] st[i] is Flush && 0 <= j < st[i]->Flush_0.len() ==> #[trigger] st[i]->Flush_0[j]
            != id
}

/// The trace: `qs[i + 1]` follows `qs[i]` by `st[i]`, the ids stay distinct, and stream `id` stays queued.
pub open spec fn rr_trace(qs: Seq<Seq<SpecPending>>, st: Seq<RrStep>, id: u64) -> bool {
    &&& qs.len() == st.len() + 1
    &&& forall|i: int| 0 <= i < st.len() ==> rr_ok(#[trigger] qs[i], qs[i + 1], st[i])
    &&& forall|i: int| 0 <= i < qs.len() ==> pq_has(#[trigger] qs[i], id)
    &&& rr_stays(st, id)
}

/// Along a path where stream `id` stays queued, its entry moves no further from the front.
pub proof fn lemma_path_order(path: Seq<Seq<SpecPending>>, id: u64, k: int)
    requires
        path.len() >= 1,
        forall|i: int| 0 <= i < path.len() - 1 ==> pq_kept_order(#[trigger] path[i], path[i + 1]),
        forall|m: int| 0 <= m < path.len() ==> pq_has(#[trigger] path[m], id),
        pq_at(path[0], k, id),
    ensures
        exists|j: int| j <= k && pq_at(path.last(), j, id),
    decreases path.len(),
{
    if path.len() == 1 {
        assert(pq_at(path.last(), k, id));
    } else {
        let p0 = path.drop_last();
        assert forall|i: int| 0 <= i < p0.len() - 1 implies pq_kept_order(#[trigger] p0[i], p0[i + 1]) by {
            assert(pq_kept_order(path[i], path[i + 1]));
        }
        assert forall|m: int| 0 <= m < p0.len() implies pq_has(#[trigger] p0[m], id) by {
            assert(pq_has(path[m], id));
        }
        lemma_path_order(p0, id, k);
        let j = choose|j: int| j <= k && pq_at(p0.last(), j, id);
        let n = path.len() - 1;
        assert(p0.last() == path[n - 1]);
        assert(pq_kept_order(path[n - 1], path[n]));
        assert(pq_has(path[n], id));
        let q = choose|q: int| 0 <= q < path[n].len() && (#[trigger] path[n][q]).id == id;
        assert(pq_at(path[n - 1], j, id) && pq_at(path[n], q, id));
        assert(pq_at(path.last(), q, id));
    }
}

/// One order-keeping operation is a path.
pub proof fn lemma_path_one(v0: Seq<SpecPending>, v1: Seq<SpecPending>)
    requires
        pq_kept_order(v0, v1),
    ensures
        pq_path(v0, v1, seq![v0, v1]),
{
    let p = seq![v0, v1];
    assert forall|i: int| 0 <= i < p.len() - 1 implies pq_kept_order(#[trigger] p[i], p[i + 1]) by {
        assert(i == 0);
    }
}

/// No operation is a path.
pub proof fn lemma_path_refl(v: Seq<SpecPending>)
    ensures
        pq_path(v, v, seq![v]),
{
}

/// Paths compose.
pub proof fn lemma_path_cat(
    a: Seq<SpecPending>,
    b: Seq<SpecPending>,
    c: Seq<SpecPending>,
    p1: Seq<Seq<SpecPending>>,
    p2: Seq<Seq<SpecPending>>,
)
    requires
        pq_path(a, b, p1),
        pq_path(b, c, p2),
    ensures
        pq_path(a, c, p1 + p2.skip(1)),
{
    let p = p1 + p2.skip(1);
    let n1 = p1.len();
    assert forall|i: int| 0 <= i < p.len() - 1 implies pq_kept_order(#[trigger] p[i], p[i + 1]) by {
        if i < n1 - 1 {
            assert(p[i] == p1[i] && p[i + 1] == p1[i + 1]);
        } else {
            let m = i - n1 + 1;
            assert(p[i] == p2[m]) by {
                if i == n1 - 1 {
                    assert(p[i] == p1.last());
                } else {
                    assert(p[i] == p2.skip(1)[i - n1]);
                }
            }
            assert(p[i + 1] == p2.skip(1)[i + 1 - n1]);
            assert(pq_kept_order(p2[m], p2[m + 1]));
        }
    }
    if p2.len() == 1 {
        assert(p =~= p1);
    } else {
        assert(p.last() == p2.skip(1).last());
    }
}

/// The round-robin lemma: an entry `r` places from the front that stays queued and is never written has seen at most
/// `r / F_CALLS` flushes; it ends at most `r - F_CALLS * flushes` places from the front.
pub proof fn lemma_rr_live(qs: Seq<Seq<SpecPending>>, st: Seq<RrStep>, id: u64, r: int)
    requires
        rr_trace(qs, st, id),
        rr_unwritten(st, id),
        pq_at(qs[0], r, id),
    ensures
        exists|p: int| pq_at(qs.last(), p, id) && p + F_CALLS * rr_flushes(st) <= r,
    decreases st.len(),
{
    if st.len() == 0 {
        assert(pq_at(qs.last(), r, id));
    } else {
        let n = st.len() - 1;
        let qs0 = qs.drop_last();
        let st0 = st.drop_last();
        assert forall|i: int| 0 <= i < st0.len() implies rr_ok(#[trigger] qs0[i], qs0[i + 1], st0[i]) by {
            assert(rr_ok(qs[i], qs[i + 1], st[i]));
        }
        assert forall|i: int| 0 <= i < qs0.len() implies pq_has(#[trigger] qs0[i], id) by {
            assert(pq_has(qs[i], id));
        }
        assert forall|i: int, m: int|
            0 <= i < st0.len() && #[trigger] st0[i] is Other && 0 <= m < st0[i]->Other_0.len() implies pq_has(
            #[trigger] st0[i]->Other_0[m],
            id,
        ) by {
            assert(st[i] == st0[i]);
        }
        assert forall|i: int, j: int|
            0 <= i < st0.len() && #[trigger] st0[i] is Flush && 0 <= j < st0[i]->Flush_0.len() implies #[trigger] st0[i]->Flush_0[j]
            != id by {
            assert(st[i] == st0[i]);
        }
        lemma_rr_live(qs0, st0, id, r);
        let p = choose|p: int| pq_at(qs0.last(), p, id) && p + F_CALLS * rr_flushes(st0) <= r;
        let v0 = qs[n];
        let v1 = qs[n + 1];
        assert(qs0.last() == v0);
        assert(qs.last() == v1);
        assert(rr_ok(v0, v1, st[n]));
        match st[n] {
            RrStep::Flush(att) => {
                if p < F_CALLS {
                    assert(att[p] == v0[p].id);
                    assert(st[n] is Flush && st[n]->Flush_0[p] == id);
                    assert(false);
                }
                assert(v1[p - F_CALLS] == v0[p]);
                assert(pq_at(v1, p - F_CALLS, id));
                assert(rr_flushes(st) == rr_flushes(st0) + 1);
                assert(F_CALLS * rr_flushes(st) == F_CALLS * rr_flushes(st0) + F_CALLS) by (nonlinear_arith)
                    requires rr_flushes(st) == rr_flushes(st0) + 1;
            },
            RrStep::Other(path) => {
                assert forall|m: int| 0 <= m < path.len() implies pq_has(#[trigger] path[m], id) by {
                    assert(st[n] is Other && st[n]->Other_0[m] == path[m]);
                }
                lemma_path_order(path, id, p);
                let j = choose|j: int| j <= p && pq_at(path.last(), j, id);
                assert(rr_flushes(st) == rr_flushes(st0));
                assert(pq_at(qs.last(), j, id));
            },
        }
    }
}

/// So within 7 flushes every entry of a queue the glue can hold (fewer than `H3S_PENDING_CAP` entries,
/// `lemma_pend_count`) is written or no longer queued: 7 flushes move an entry `7 * F_CALLS = 112` places.
pub proof fn lemma_rr_bound(qs: Seq<Seq<SpecPending>>, st: Seq<RrStep>, id: u64, r: int)
    requires
        rr_trace(qs, st, id),
        pq_at(qs[0], r, id),
        qs[0].len() <= H3S_PENDING_CAP,
        rr_flushes(st) >= 7,
    ensures
        !rr_unwritten(st, id),
{
    if rr_unwritten(st, id) {
        lemma_rr_live(qs, st, id, r);
        assert(F_CALLS * rr_flushes(st) >= 112) by (nonlinear_arith)
            requires
                rr_flushes(st) >= 7,
                F_CALLS == 16,
        ;
    }
}

/// A push keeps the order.
pub proof fn lemma_order_push(v: Seq<SpecPending>, e: SpecPending)
    requires
        pq_ids_distinct(v.push(e)),
    ensures
        pq_kept_order(v, v.push(e)),
{
    let w = v.push(e);
    assert forall|k: int, j: int, id: u64| #[trigger] pq_at(v, k, id) && #[trigger] pq_at(w, j, id) implies j <= k by {
        assert(w[k] == v[k]);
        assert(pq_same(w, j, k));
    }
}

/// A change of one entry's offset keeps the order.
pub proof fn lemma_order_update(v: Seq<SpecPending>, i: int, off: nat)
    requires
        0 <= i < v.len(),
        pq_ids_distinct(v),
    ensures
        pq_kept_order(v, v.update(i, SpecPending { off, ..v[i] })),
{
    let w = v.update(i, SpecPending { off, ..v[i] });
    assert forall|k: int, j: int, id: u64| #[trigger] pq_at(v, k, id) && #[trigger] pq_at(w, j, id) implies j <= k by {
        assert(w[j].id == v[j].id);
        assert(pq_same(v, j, k));
    }
}

/// A removal (the back entry into the hole) keeps the order.
pub proof fn lemma_order_swapped(v0: Seq<SpecPending>, v1: Seq<SpecPending>, i: int)
    requires
        0 <= i < v0.len(),
        pq_swapped(v0, v1, i),
        pq_ids_distinct(v0),
    ensures
        pq_kept_order(v0, v1),
{
    assert forall|k: int, j: int, id: u64| #[trigger] pq_at(v0, k, id) && #[trigger] pq_at(v1, j, id) implies j <= k by {
        let m = pq_src(j, i, v0.len() - 1);
        assert(v1[j] == v0[m]);
        assert(pq_same(v0, m, k));
    }
}

/// No change keeps the order.
pub proof fn lemma_order_refl(v: Seq<SpecPending>)
    requires
        pq_ids_distinct(v),
    ensures
        pq_kept_order(v, v),
{
    assert forall|k: int, j: int, id: u64| #[trigger] pq_at(v, k, id) && #[trigger] pq_at(v, j, id) implies j <= k by {
        assert(pq_same(v, j, k));
    }
}

} // verus!
