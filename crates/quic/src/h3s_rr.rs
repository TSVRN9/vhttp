//! Rulings H34F-R18, H34F-R19: the queue operations keep the round-robin order (`pq_kept_order`). The vocabulary and the
//! bound are the interface's (`crate::api_spec::h3s_rr`, ruling H34F6-R1), re-exported here.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api_spec::h3s_view::SpecPending;
use crate::h3_server_api::*;
use crate::h3s_queue::*;
pub use crate::api_spec::h3s_rr::*;

verus! {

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
