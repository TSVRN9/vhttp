//! The glue's byte ledger: per stream, what h3 emitted is what the glue handed to `stream_write` plus what its queue
//! still holds, unless a write was dropped (the connection refused it, or the stream was reset: H34-R2).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::api_spec::h3s_rr::pq_has;
#[cfg(verus_keep_ghost)]
use crate::api_spec::h3s_view::SpecPending;
#[cfg(verus_keep_ghost)]
use crate::h3s_queue::{pq_ids_distinct, pq_rotated, pq_same, pq_src, pq_swapped};
#[cfg(verus_keep_ghost)]
use h3::conn::{writes_on, SpecOutput};

verus! {

/// Entry `e` holds the end of what was emitted on its stream, from the byte after the last one written.
pub open spec fn ledger_entry(em: spec_fn(u64) -> Seq<u8>, wr: spec_fn(u64) -> Seq<u8>, e: SpecPending) -> bool {
    e.off <= e.data.len() && em(e.id) == wr(e.id) + e.data.skip(e.off as int)
}

/// On every stream with no dropped write: emitted = written + queued.
#[verifier::opaque]
pub open spec fn h3s_ledger(
    em: spec_fn(u64) -> Seq<u8>,
    wr: spec_fn(u64) -> Seq<u8>,
    dr: Set<u64>,
    p: Seq<SpecPending>,
) -> bool {
    &&& forall|k: int| 0 <= k < p.len() && !dr.contains((#[trigger] p[k]).id) ==> ledger_entry(em, wr, p[k])
    &&& forall|j: u64| !dr.contains(j) && !(#[trigger] pq_has(p, j)) ==> em(j) == wr(j)
}

/// `f` with `d` added on stream `id`.
pub open spec fn grown(f: spec_fn(u64) -> Seq<u8>, id: u64, d: Seq<u8>) -> spec_fn(u64) -> Seq<u8> {
    |j: u64| if j == id { f(j) + d } else { f(j) }
}

/// Nothing emitted, nothing written, nothing queued.
pub proof fn lemma_ledger_new(em: spec_fn(u64) -> Seq<u8>, wr: spec_fn(u64) -> Seq<u8>, dr: Set<u64>, p: Seq<SpecPending>)
    requires
        forall|j: u64| #[trigger] em(j) == wr(j),
        p.len() == 0,
    ensures
        h3s_ledger(em, wr, dr, p),
{
    reveal(h3s_ledger);
}

/// The same bytes emitted, as another function.
pub proof fn lemma_ledger_same(
    em: spec_fn(u64) -> Seq<u8>,
    em2: spec_fn(u64) -> Seq<u8>,
    wr: spec_fn(u64) -> Seq<u8>,
    dr: Set<u64>,
    p: Seq<SpecPending>,
)
    requires
        h3s_ledger(em, wr, dr, p),
        forall|j: u64| #[trigger] em2(j) == em(j),
    ensures
        h3s_ledger(em2, wr, dr, p),
{
    reveal(h3s_ledger);
}

/// One output's bytes on each stream.
pub proof fn lemma_writes_one(a: Seq<SpecOutput>, j: u64)
    requires
        a.len() == 1,
    ensures
        writes_on(a, j) == if a[0] is StreamWrite && a[0]->StreamWrite_stream_id == j {
            a[0]->StreamWrite_data
        } else {
            Seq::<u8>::empty()
        },
{
    reveal_with_fuel(writes_on, 2);
    assert(a.last() == a[0]);
    assert(Seq::<u8>::empty() + writes_on(a, j) =~= writes_on(a, j));
    match a[0] {
        SpecOutput::StreamWrite { data, .. } => {
            assert(Seq::<u8>::empty() + data =~= data);
        },
        _ => {},
    }
}

/// `e`'s bytes emitted and queued whole, on a stream with no entry.
pub proof fn lemma_ledger_push(
    em: spec_fn(u64) -> Seq<u8>,
    em2: spec_fn(u64) -> Seq<u8>,
    wr: spec_fn(u64) -> Seq<u8>,
    dr: Set<u64>,
    p: Seq<SpecPending>,
    e: SpecPending,
)
    requires
        h3s_ledger(em, wr, dr, p),
        !pq_has(p, e.id),
        e.off == 0,
        forall|j: u64| #[trigger] em2(j) == grown(em, e.id, e.data)(j),
    ensures
        h3s_ledger(em2, wr, dr, p.push(e)),
{
    reveal(h3s_ledger);
    let q = p.push(e);
    assert(e.data.skip(0) =~= e.data);
    assert forall|k: int| 0 <= k < q.len() && !dr.contains((#[trigger] q[k]).id) implies ledger_entry(em2, wr, q[k]) by {
        if k < p.len() {
            assert(q[k] == p[k]);
            assert(p[k].id != e.id);
        }
    }
    assert forall|j: u64| !dr.contains(j) && !(#[trigger] pq_has(q, j)) implies em2(j) == wr(j) by {
        assert(q[p.len() as int].id == e.id);
        assert(j != e.id);
        if pq_has(p, j) {
            let k = choose|k: int| 0 <= k < p.len() && (#[trigger] p[k]).id == j;
            assert(q[k].id == j);
        }
    }
}

/// `d` emitted on the stream of entry `i` and appended to its bytes.
pub proof fn lemma_ledger_append(
    em: spec_fn(u64) -> Seq<u8>,
    em2: spec_fn(u64) -> Seq<u8>,
    wr: spec_fn(u64) -> Seq<u8>,
    dr: Set<u64>,
    p: Seq<SpecPending>,
    i: int,
    d: Seq<u8>,
)
    requires
        h3s_ledger(em, wr, dr, p),
        pq_ids_distinct(p),
        0 <= i < p.len(),
        p[i].off <= p[i].data.len(),
        forall|j: u64| #[trigger] em2(j) == grown(em, p[i].id, d)(j),
    ensures
        h3s_ledger(em2, wr, dr, p.update(i, SpecPending { data: p[i].data + d, ..p[i] })),
{
    reveal(h3s_ledger);
    let e = p[i];
    let q = p.update(i, SpecPending { data: e.data + d, ..e });
    assert((e.data + d).skip(e.off as int) =~= e.data.skip(e.off as int) + d);
    assert forall|k: int| 0 <= k < q.len() && !dr.contains((#[trigger] q[k]).id) implies ledger_entry(em2, wr, q[k]) by {
        assert(ledger_entry(em, wr, p[k]));
        if k != i {
            assert(q[k] == p[k]);
            assert(!pq_same(p, k, i));
        } else {
            assert(wr(e.id) + e.data.skip(e.off as int) + d =~= wr(e.id) + (e.data.skip(e.off as int) + d));
        }
    }
    assert forall|j: u64| !dr.contains(j) && !(#[trigger] pq_has(q, j)) implies em2(j) == wr(j) by {
        assert(q[i].id == e.id);
        if pq_has(p, j) {
            let k = choose|k: int| 0 <= k < p.len() && (#[trigger] p[k]).id == j;
            assert(q[k].id == j);
        }
    }
}

/// The front entry written up to `off` and moved to the back.
pub proof fn lemma_ledger_rotate(
    em: spec_fn(u64) -> Seq<u8>,
    wr: spec_fn(u64) -> Seq<u8>,
    dr: Set<u64>,
    p: Seq<SpecPending>,
    off: nat,
)
    requires
        h3s_ledger(em, wr, dr, p),
        pq_ids_distinct(p),
        p.len() > 0,
        p[0].off <= off <= p[0].data.len(),
    ensures
        h3s_ledger(em, grown(wr, p[0].id, p[0].data.subrange(p[0].off as int, off as int)), dr, pq_rotated(p, off)),
{
    reveal(h3s_ledger);
    let e = p[0];
    let d = e.data.subrange(e.off as int, off as int);
    let w2 = grown(wr, e.id, d);
    let q = pq_rotated(p, off);
    assert(e.data.skip(e.off as int) =~= d + e.data.skip(off as int));
    assert forall|k: int| 0 <= k < q.len() && !dr.contains((#[trigger] q[k]).id) implies ledger_entry(em, w2, q[k]) by {
        if k < p.len() - 1 {
            assert(q[k] == p[k + 1]);
            assert(!pq_same(p, k + 1, 0));
        } else {
            assert(ledger_entry(em, wr, p[0]));
            assert(wr(e.id) + (d + e.data.skip(off as int)) =~= wr(e.id) + d + e.data.skip(off as int));
        }
    }
    assert forall|j: u64| !dr.contains(j) && !(#[trigger] pq_has(q, j)) implies em(j) == w2(j) by {
        assert(q[p.len() - 1].id == e.id);
        if pq_has(p, j) {
            let k = choose|k: int| 0 <= k < p.len() && (#[trigger] p[k]).id == j;
            if k > 0 {
                assert(q[k - 1].id == j);
            }
        }
    }
}

/// The front entry written to its end and popped.
pub proof fn lemma_ledger_pop(em: spec_fn(u64) -> Seq<u8>, wr: spec_fn(u64) -> Seq<u8>, dr: Set<u64>, p: Seq<SpecPending>)
    requires
        h3s_ledger(em, wr, dr, p),
        pq_ids_distinct(p),
        p.len() > 0,
        p[0].off <= p[0].data.len(),
    ensures
        h3s_ledger(em, grown(wr, p[0].id, p[0].data.skip(p[0].off as int)), dr, p.skip(1)),
{
    reveal(h3s_ledger);
    let e = p[0];
    let w2 = grown(wr, e.id, e.data.skip(e.off as int));
    let q = p.skip(1);
    assert forall|k: int| 0 <= k < q.len() && !dr.contains((#[trigger] q[k]).id) implies ledger_entry(em, w2, q[k]) by {
        assert(q[k] == p[k + 1]);
        assert(!pq_same(p, k + 1, 0));
    }
    assert forall|j: u64| !dr.contains(j) && !(#[trigger] pq_has(q, j)) implies em(j) == w2(j) by {
        if j == e.id {
            assert(ledger_entry(em, wr, p[0]));
        } else if pq_has(p, j) {
            let k = choose|k: int| 0 <= k < p.len() && (#[trigger] p[k]).id == j;
            assert(q[k - 1].id == j);
        }
    }
}

/// The front entry dropped.
pub proof fn lemma_ledger_drop(em: spec_fn(u64) -> Seq<u8>, wr: spec_fn(u64) -> Seq<u8>, dr: Set<u64>, p: Seq<SpecPending>)
    requires
        h3s_ledger(em, wr, dr, p),
        p.len() > 0,
    ensures
        h3s_ledger(em, wr, dr.insert(p[0].id), p.skip(1)),
{
    reveal(h3s_ledger);
    let q = p.skip(1);
    let d2 = dr.insert(p[0].id);
    assert forall|k: int| 0 <= k < q.len() && !d2.contains((#[trigger] q[k]).id) implies ledger_entry(em, wr, q[k]) by {
        assert(q[k] == p[k + 1]);
    }
    assert forall|j: u64| !d2.contains(j) && !(#[trigger] pq_has(q, j)) implies em(j) == wr(j) by {
        if pq_has(p, j) {
            let k = choose|k: int| 0 <= k < p.len() && (#[trigger] p[k]).id == j;
            assert(q[k - 1].id == j);
        }
    }
}

/// Entry `i` dropped, the back entry in its place.
pub proof fn lemma_ledger_swapped(
    em: spec_fn(u64) -> Seq<u8>,
    wr: spec_fn(u64) -> Seq<u8>,
    dr: Set<u64>,
    p: Seq<SpecPending>,
    q: Seq<SpecPending>,
    i: int,
)
    requires
        h3s_ledger(em, wr, dr, p),
        0 <= i < p.len(),
        pq_swapped(p, q, i),
    ensures
        h3s_ledger(em, wr, dr.insert(p[i].id), q),
{
    reveal(h3s_ledger);
    let d2 = dr.insert(p[i].id);
    let n = p.len() - 1;
    assert forall|k: int| 0 <= k < q.len() && !d2.contains((#[trigger] q[k]).id) implies ledger_entry(em, wr, q[k]) by {
        assert(q[k] == p[pq_src(k, i, n)]);
    }
    assert forall|j: u64| !d2.contains(j) && !(#[trigger] pq_has(q, j)) implies em(j) == wr(j) by {
        if pq_has(p, j) {
            let k = choose|k: int| 0 <= k < p.len() && (#[trigger] p[k]).id == j;
            assert(k != i);
            if k < n {
                assert(q[k] == p[pq_src(k, i, n)]);
            } else {
                assert(q[i] == p[pq_src(i, i, n)]);
            }
        }
    }
}

} // verus!
