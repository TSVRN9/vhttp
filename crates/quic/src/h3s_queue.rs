//! `PendQ`'s operations (rulings H34-R2, H34-R3, H34F2-R1): a fixed-capacity buffer with one entry per stream, found by
//! a scan (O(1): the capacity `H3S_PENDING_CAP` is a constant), removed by stream id (swap with the last, no shift).
//! No operation grows a buffer: an entry is created once with its data whole.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api_spec::h3s_view::SpecPending;
#[cfg(verus_keep_ghost)]
use crate::api_spec::h3s_view::h3s_pending_bytes;
use crate::h3_server_api::*;
use crate::h3s_glue::*;
use byteq::capvec::CapVec;

verus! {

/// At most one entry per stream.
pub open spec fn pq_ids_distinct(p: Seq<SpecPending>) -> bool {
    forall|i: int, j: int| 0 <= i < p.len() && 0 <= j < p.len() && #[trigger] pq_same(p, i, j) ==> i == j
}

/// Entries `i` and `j` are of the same stream.
pub open spec fn pq_same(p: Seq<SpecPending>, i: int, j: int) -> bool {
    p[i].id == p[j].id
}

/// Some entry is stream `id`'s.
pub open spec fn pq_has(p: Seq<SpecPending>, id: u64) -> bool {
    exists|i: int| 0 <= i < p.len() && (#[trigger] p[i]).id == id
}

pub proof fn lemma_bytes_push(s: Seq<SpecPending>, e: SpecPending)
    ensures
        h3s_pending_bytes(s.push(e)) == h3s_pending_bytes(s) + e.data.len(),
{
    assert(s.push(e).drop_last() =~= s);
}

/// Replacing entry `i` by `e` changes the bytes by the difference of the two data lengths.
pub proof fn lemma_bytes_update(s: Seq<SpecPending>, i: int, e: SpecPending)
    requires
        0 <= i < s.len(),
    ensures
        h3s_pending_bytes(s.update(i, e)) + s[i].data.len() == h3s_pending_bytes(s) + e.data.len(),
    decreases s.len(),
{
    let u = s.update(i, e);
    if i == s.len() - 1 {
        assert(u.drop_last() =~= s.drop_last());
    } else {
        lemma_bytes_update(s.drop_last(), i, e);
        assert(u.drop_last() =~= s.drop_last().update(i, e));
        assert(u.last() == s.last());
    }
}

/// A prefix holds at most the whole's bytes.
pub proof fn lemma_bytes_prefix_le(v: Seq<SpecPending>, k: int)
    requires
        0 <= k <= v.len(),
    ensures
        h3s_pending_bytes(v.take(k)) <= h3s_pending_bytes(v),
    decreases v.len(),
{
    if k < v.len() {
        lemma_bytes_prefix_le(v.drop_last(), k);
        assert(v.drop_last().take(k) =~= v.take(k));
    } else {
        assert(v.take(k) =~= v);
    }
}

/// Where entry `j` of the swapped queue came from.
pub open spec fn pq_src(j: int, i: int, n: int) -> int {
    if j == i { n } else { j }
}

/// The result of the swap, entry by entry.
pub open spec fn pq_swapped(v0: Seq<SpecPending>, v2: Seq<SpecPending>, i: int) -> bool {
    &&& v2.len() == v0.len() - 1
    &&& forall|j: int| 0 <= j < v2.len() ==> #[trigger] v2[j] == v0[pq_src(j, i, v0.len() - 1)]
}

/// The swap keeps ids distinct and drops stream `id`'s.
#[verifier::spinoff_prover]
proof fn lemma_swap_remove(v0: Seq<SpecPending>, v2: Seq<SpecPending>, i: int, id: u64)
    requires
        pq_ids_distinct(v0),
        0 <= i < v0.len(),
        v0[i].id == id,
        pq_swapped(v0, v2, i),
    ensures
        pq_ids_distinct(v2),
        !pq_has(v2, id),
{
    let n = v0.len() - 1;
    assert forall|j: int| 0 <= j < v2.len() implies (#[trigger] v2[j]).id != id by {
        let m = pq_src(j, i, n);
        if v0[m].id == id {
            assert(pq_same(v0, m, i));
            assert(m == i);
            assert(j == i);
            assert(false);
        }
    }
    assert forall|a: int, b: int|
        0 <= a < v2.len() && 0 <= b < v2.len() && #[trigger] pq_same(v2, a, b) implies a == b by {
        let ma = pq_src(a, i, n);
        let mb = pq_src(b, i, n);
        assert(v2[a] == v0[ma] && v2[b] == v0[mb]);
        assert(pq_same(v0, ma, mb));
        assert(ma == mb);
    }
}

/// The bytes after the swap.
proof fn lemma_swap_bytes(v0: Seq<SpecPending>, v2: Seq<SpecPending>, i: int)
    requires
        0 <= i < v0.len(),
        pq_swapped(v0, v2, i),
    ensures
        h3s_pending_bytes(v2) <= h3s_pending_bytes(v0),
{
    let n = v0.len() - 1;
    let v1 = v0.drop_last();
    let lv = v0.last();
    assert(v0 =~= v1.push(lv));
    lemma_bytes_push(v1, lv);
    if i < n {
        lemma_bytes_update(v1, i, lv);
        assert(v2 =~= v1.update(i, lv));
    } else {
        assert(v2 =~= v1);
    }
}

impl PendQ {
    pub fn find(&self, id: u64) -> (r: Option<usize>)
        requires
            self.wf(),
        ensures
            match r {
                Some(i) => i < self.view().len() && self.view()[i as int].id == id,
                None => forall|i: int| 0 <= i < self.view().len() ==> (#[trigger] self.view()[i]).id != id,
            },
    {
        let n = self.entries.len();
        let mut i: usize = 0;
        while i < n
            invariant
                self.wf(),
                n == self.entries@.len(),
                i <= n,
                forall|k: int| 0 <= k < i ==> (#[trigger] self.entries@[k]).id != id,
            decreases n - i,
        {
            if self.entries.index(i).id == id {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    /// A new stream's entry (data whole, nothing written yet).
    pub fn push_new(&mut self, e: PEntry)
        requires
            old(self).wf(),
            old(self).entries@.len() < H3S_PENDING_CAP,
            h3s_pending_bytes(old(self).view()) + e.data@.len() <= H3S_PENDING_BYTES,
            e.off == 0,
        ensures
            final(self).wf(),
            final(self).view() == old(self).view().push(
                SpecPending { id: e.id, data: e.data@, off: 0, fin: e.fin },
            ),
    {
        proof {
            self.entries.lemma_wf();
            lemma_bytes_push(
                self.view(),
                SpecPending { id: e.id, data: e.data@, off: 0, fin: e.fin },
            );
            assert(self.entries@.push(e).map_values(
                |x: PEntry| SpecPending { id: x.id, data: x.data@, off: x.off as nat, fin: x.fin },
            ) =~= self.view().push(SpecPending { id: e.id, data: e.data@, off: 0, fin: e.fin }));
        }
        self.entries.push(e);
    }

    /// The bytes the queue holds (a scan of the constant capacity).
    pub fn bytes(&self) -> (r: usize)
        requires
            self.wf(),
        ensures
            r == h3s_pending_bytes(self.view()),
    {
        let n = self.entries.len();
        let mut k: usize = 0;
        let mut s: usize = 0;
        proof {
            self.entries.lemma_wf();
            assert(self.view().take(0) =~= Seq::<SpecPending>::empty());
        }
        while k < n
            invariant
                self.wf(),
                n == self.entries@.len(),
                k <= n,
                n <= H3S_PENDING_CAP,
                s == h3s_pending_bytes(self.view().take(k as int)),
                s <= H3S_PENDING_BYTES,
            decreases n - k,
        {
            let l = self.entries.index(k).data.len();
            proof {
                let v = self.view();
                assert(v.take(k as int + 1).drop_last() =~= v.take(k as int));
                assert(v.take(k as int + 1).last() == v[k as int]);
                assert(v[k as int].data.len() == l);
                // each prefix is within the whole: the sum only grows
                let w = v.take(k as int + 1);
                assert(h3s_pending_bytes(w) == s + l);
                lemma_bytes_prefix_le(v, k as int + 1);
            }
            s = s + l;
            k += 1;
        }
        proof {
            assert(self.view().take(n as int) =~= self.view());
        }
        s
    }

    /// Entry `i` written up to `off`: the data stays whole.
    pub fn set_off(&mut self, i: usize, off: usize)
        requires
            old(self).wf(),
            i < old(self).view().len(),
            off <= old(self).view()[i as int].data.len(),
        ensures
            final(self).wf(),
            final(self).cur == old(self).cur,
            final(self).view() == old(self).view().update(
                i as int,
                SpecPending { off: off as nat, ..old(self).view()[i as int] },
            ),
    {
        proof {
            self.entries.lemma_wf();
        }
        let e = self.entries.replace(i, PEntry { id: 0, data: Vec::new(), off: 0, fin: false });
        let e2 = PEntry { id: e.id, data: e.data, off, fin: e.fin };
        self.entries.set(i, e2);
        proof {
            let v0 = old(self).view();
            let w = SpecPending { off: off as nat, ..v0[i as int] };
            assert(self.view() =~= v0.update(i as int, w));
            lemma_bytes_update(v0, i as int, w);
        }
    }

    /// Stream `id`'s entry removed (its writes are dropped: H34-R2). The others stay.
    pub fn remove_id(&mut self, id: u64)
        requires
            old(self).wf(),
            pq_ids_distinct(old(self).view()),
        ensures
            final(self).wf(),
            pq_ids_distinct(final(self).view()),
            !pq_has(final(self).view(), id),
            pq_has(old(self).view(), id) ==> exists|i: int|
                0 <= i < old(self).view().len() && old(self).view()[i].id == id && pq_swapped(
                    old(self).view(),
                    final(self).view(),
                    i,
                ),
            !pq_has(old(self).view(), id) ==> final(self).view() == old(self).view(),
            h3s_pending_bytes(final(self).view()) <= h3s_pending_bytes(old(self).view()),
    {
        let found = self.find(id);
        let i = match found {
            Some(i) => i,
            None => {
                return;
            },
        };
        let ghost v0 = self.view();
        let last = self.entries.pop();
        let n = self.entries.len();
        let l = match last {
            Some(l) => l,
            None => {
                return;
            },
        };
        if i < n {
            let _old_i = self.entries.replace(i, l);
        }
        proof {
            let v2 = self.view();
            assert(self.entries@.len() == n);
            let v1 = v0.drop_last();
            if i < n {
                assert(v2 =~= v1.update(i as int, v0.last()));
            } else {
                assert(v2 =~= v1);
            }
            assert(pq_swapped(v0, v2, i as int));
            assert(v0[i as int].id == id);
            lemma_swap_remove(v0, v2, i as int, id);
            lemma_swap_bytes(v0, v2, i as int);
        }
    }
}

} // verus!