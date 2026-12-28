//! `PendQ`'s operations (rulings H34-R2, H34-R3, H34F2-R1, H34F-R18): a FIFO ring over a fixed-capacity buffer with
//! one entry per stream, found by a scan (O(1): the capacity `H3S_PENDING_CAP` is a constant), removed by stream id
//! (the back entry takes its place, no shift), and from the front by `flush` (popped when written whole, else moved to
//! the back). No operation grows a buffer: an entry is created once with its data whole.
#![allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::*;
use vstd::prelude::*;

use crate::api_spec::h3s_view::SpecPending;
#[cfg(verus_keep_ghost)]
use crate::api_spec::h3s_view::h3s_pending_bytes;
use crate::h3_server_api::*;
use crate::h3s_glue::*;
#[cfg(verus_keep_ghost)]
pub use crate::api_spec::h3s_rr::pq_has;
use byteq::capvec::CapVec;
use byteq::budget::{tick, Budget};

verus! {

/// At most one entry per stream.
pub open spec fn pq_ids_distinct(p: Seq<SpecPending>) -> bool {
    forall|i: int, j: int| 0 <= i < p.len() && 0 <= j < p.len() && #[trigger] pq_same(p, i, j) ==> i == j
}

/// Entries `i` and `j` are of the same stream.
pub open spec fn pq_same(p: Seq<SpecPending>, i: int, j: int) -> bool {
    p[i].id == p[j].id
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

/// The bytes of a queue are its front's and the rest's.
pub proof fn lemma_bytes_skip1(v: Seq<SpecPending>)
    requires
        v.len() > 0,
    ensures
        h3s_pending_bytes(v) == v[0].data.len() + h3s_pending_bytes(v.skip(1)),
    decreases v.len(),
{
    if v.len() == 1 {
        assert(v.drop_last() =~= Seq::<SpecPending>::empty());
        assert(v.skip(1) =~= Seq::<SpecPending>::empty());
    } else {
        lemma_bytes_skip1(v.drop_last());
        assert(v.skip(1).drop_last() =~= v.drop_last().skip(1));
        assert(v.skip(1).last() == v.last());
    }
}

/// The ring's slots: two steps compose, and distinct positions are distinct slots.
pub proof fn lemma_ix(h: int, j: int, k: int)
    requires
        0 <= h < H3S_PENDING_CAP,
        0 <= j <= H3S_PENDING_CAP,
        0 <= k <= H3S_PENDING_CAP,
    ensures
        0 <= pq_ix(h, j) < H3S_PENDING_CAP,
        j < H3S_PENDING_CAP ==> pq_ix(pq_ix(h, 1), j) == pq_ix(h, j + 1),
        j != k && j < H3S_PENDING_CAP && k < H3S_PENDING_CAP ==> pq_ix(h, j) != pq_ix(h, k),
        pq_ix(h, H3S_PENDING_CAP as int) == h,
{
}

/// The queue's front moved to its back, written up to `off`.
pub open spec fn pq_rotated(v: Seq<SpecPending>, off: nat) -> Seq<SpecPending> {
    v.skip(1).push(SpecPending { off, ..v[0] })
}

/// Rotating keeps the ids distinct and the entries' streams and data.
pub proof fn lemma_rotate_distinct(v: Seq<SpecPending>, off: nat)
    requires
        v.len() > 0,
        pq_ids_distinct(v),
    ensures
        pq_ids_distinct(pq_rotated(v, off)),
        pq_ids_distinct(v.skip(1)),
        h3s_pending_bytes(pq_rotated(v, off)) == h3s_pending_bytes(v),
        h3s_pending_bytes(v.skip(1)) + v[0].data.len() == h3s_pending_bytes(v),
{
    let w = pq_rotated(v, off);
    let n = v.len();
    assert forall|a: int, b: int| 0 <= a < w.len() && 0 <= b < w.len() && #[trigger] pq_same(w, a, b) implies a == b by {
        let ma = if a == n - 1 { 0 } else { a + 1 };
        let mb = if b == n - 1 { 0 } else { b + 1 };
        assert(w[a].id == v[ma].id && w[b].id == v[mb].id);
        assert(pq_same(v, ma, mb));
    }
    assert forall|a: int, b: int| 0 <= a < v.skip(1).len() && 0 <= b < v.skip(1).len() && #[trigger] pq_same(v.skip(1), a, b) implies a == b by {
        assert(pq_same(v, a + 1, b + 1));
    }
    lemma_bytes_skip1(v);
    lemma_bytes_push(v.skip(1), SpecPending { off, ..v[0] });
}

impl PendQ {
    /// An empty queue: every slot holds a blank entry.
    pub fn new(Tracked(b): Tracked<&mut Budget>) -> (r: PendQ)
        requires
            old(b).n() >= 2 * H3S_PENDING_CAP,
        ensures
            sized() ==> final(b).asked() <= old(b).asked() + 0x1400,
            r.wf(),
            r.view() == Seq::<SpecPending>::empty(),
            old(b).n() - final(b).n() <= 2 * H3S_PENDING_CAP,
    {
        tick(Tracked(b), 2 * H3S_PENDING_CAP);
        let mut entries: CapVec<PEntry> = CapVec::new(H3S_PENDING_CAP as usize);
        proof {
            let s = byteq::capvec::slot_bytes::<PEntry>();
            Budget::ask(b, H3S_PENDING_CAP as nat * s);
            lemma_asks();
            if sized() {
                lemma_sized();
                assert(H3S_PENDING_CAP as nat * s <= H3S_PENDING_CAP as nat * 48) by (nonlinear_arith)
                    requires
                        s <= 48,
                ;
            }
        }
        let mut i: usize = 0;
        while i < H3S_PENDING_CAP as usize
            invariant
                entries.wf(),
                entries.cap() == H3S_PENDING_CAP,
                entries@.len() == i,
                i <= H3S_PENDING_CAP,
            decreases H3S_PENDING_CAP - i,
        {
            entries.push(PEntry { id: 0, data: Vec::new(), off: 0, fin: false });
            i += 1;
        }
        let r = PendQ { entries, head: 0, len: 0 };
        proof {
            assert(r.view() =~= Seq::<SpecPending>::empty());
        }
        r
    }

    /// The slot of the `k`th entry.
    pub fn ix(&self, k: usize) -> (r: usize)
        requires
            self.head < H3S_PENDING_CAP,
            k <= H3S_PENDING_CAP,
        ensures
            r == pq_ix(self.head as int, k as int),
            r < H3S_PENDING_CAP,
    {
        if self.head + k < H3S_PENDING_CAP as usize {
            self.head + k
        } else {
            self.head + k - H3S_PENDING_CAP as usize
        }
    }

    /// The `k`th entry.
    pub fn at(&self, k: usize) -> (r: &PEntry)
        requires
            self.wf(),
            k < self.view().len(),
        ensures
            pq_pv(*r) == self.view()[k as int],
    {
        let t = self.ix(k);
        self.entries.index(t)
    }

    pub fn find(&self, id: u64) -> (r: Option<usize>)
        requires
            self.wf(),
        ensures
            match r {
                Some(i) => i < self.view().len() && self.view()[i as int].id == id,
                None => forall|i: int| 0 <= i < self.view().len() ==> (#[trigger] self.view()[i]).id != id,
            },
    {
        let n = self.len;
        let mut i: usize = 0;
        while i < n
            invariant
                self.wf(),
                n == self.view().len(),
                i <= n,
                forall|k: int| 0 <= k < i ==> (#[trigger] self.view()[k]).id != id,
            decreases n - i,
        {
            if self.at(i).id == id {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    /// A new stream's entry (data whole, nothing written yet), at the back.
    pub fn push_new(&mut self, e: PEntry)
        requires
            old(self).wf(),
            old(self).view().len() < H3S_PENDING_CAP,
            h3s_pending_bytes(old(self).view()) + e.data@.len() <= H3S_PENDING_BYTES,
            e.off == 0,
        ensures
            final(self).wf(),
            final(self).view() == old(self).view().push(pq_pv(e)),
    {
        let ghost v0 = self.view();
        let t = self.ix(self.len);
        proof {
            lemma_bytes_push(v0, pq_pv(e));
        }
        let _ = self.entries.replace(t, e);
        self.len = self.len + 1;
        proof {
            assert forall|k: int| 0 <= k < v0.len() implies pq_ix(self.head as int, k) != t by {
                lemma_ix(self.head as int, k, self.len - 1);
            }
            assert(self.view() =~= v0.push(pq_pv(e)));
        }
    }

    /// The bytes the queue holds (a scan of the constant capacity).
    pub fn bytes(&self) -> (r: usize)
        requires
            self.wf(),
        ensures
            r == h3s_pending_bytes(self.view()),
    {
        let n = self.len;
        let mut k: usize = 0;
        let mut s: usize = 0;
        proof {
            assert(self.view().take(0) =~= Seq::<SpecPending>::empty());
        }
        while k < n
            invariant
                self.wf(),
                n == self.view().len(),
                k <= n,
                n <= H3S_PENDING_CAP,
                s == h3s_pending_bytes(self.view().take(k as int)),
                s <= H3S_PENDING_BYTES,
            decreases n - k,
        {
            let l = self.at(k).data.len();
            proof {
                let v = self.view();
                assert(v.take(k as int + 1).drop_last() =~= v.take(k as int));
                assert(v.take(k as int + 1).last() == v[k as int]);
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
            final(self).view() == old(self).view().update(
                i as int,
                SpecPending { off: off as nat, ..old(self).view()[i as int] },
            ),
    {
        let ghost v0 = self.view();
        let t = self.ix(i);
        let e = self.entries.replace(t, PEntry { id: 0, data: Vec::new(), off: 0, fin: false });
        self.entries.set(t, PEntry { id: e.id, data: e.data, off, fin: e.fin });
        proof {
            let w = SpecPending { off: off as nat, ..v0[i as int] };
            assert forall|k: int| 0 <= k < v0.len() && k != i implies pq_ix(self.head as int, k) != t by {
                lemma_ix(self.head as int, k, i as int);
            }
            assert(self.view() =~= v0.update(i as int, w));
            lemma_bytes_update(v0, i as int, w);
        }
    }

    /// Entry `i`'s data replaced (ruling H34F5-R4: our control stream's GOAWAY appended to its queued bytes, so it keeps
    /// its place and its order on the stream); the offset stays within it.
    pub fn set_data(&mut self, i: usize, data: Vec<u8>)
        requires
            old(self).wf(),
            i < old(self).view().len(),
            old(self).view()[i as int].off <= data@.len(),
            h3s_pending_bytes(old(self).view()) + data@.len() <= H3S_PENDING_BYTES + old(self).view()[i as int].data.len(),
        ensures
            final(self).wf(),
            final(self).view() == old(self).view().update(
                i as int,
                SpecPending { data: data@, ..old(self).view()[i as int] },
            ),
    {
        let ghost v0 = self.view();
        let t = self.ix(i);
        let e = self.entries.replace(t, PEntry { id: 0, data: Vec::new(), off: 0, fin: false });
        self.entries.set(t, PEntry { id: e.id, data, off: e.off, fin: e.fin });
        proof {
            let w = SpecPending { data: data@, ..v0[i as int] };
            assert forall|k: int| 0 <= k < v0.len() && k != i implies pq_ix(self.head as int, k) != t by {
                lemma_ix(self.head as int, k, i as int);
            }
            assert(self.view() =~= v0.update(i as int, w));
            lemma_bytes_update(v0, i as int, w);
        }
    }

    /// Stream `id`'s entry removed (its writes are dropped: H34-R2): the back entry takes its place. The others stay.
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
        let n = self.len - 1;
        let tl = self.ix(n);
        let ti = self.ix(i);
        let last = self.entries.replace(tl, PEntry { id: 0, data: Vec::new(), off: 0, fin: false });
        if i < n {
            let _old_i = self.entries.replace(ti, last);
        }
        self.len = n;
        proof {
            let v2 = self.view();
            assert forall|k: int| 0 <= k < n implies pq_ix(self.head as int, k) != tl by {
                lemma_ix(self.head as int, k, n as int);
            }
            assert forall|k: int| 0 <= k < n && k != i implies pq_ix(self.head as int, k) != ti by {
                lemma_ix(self.head as int, k, i as int);
            }
            assert forall|j: int| 0 <= j < v2.len() implies #[trigger] v2[j] == v0[pq_src(j, i as int, v0.len() - 1)] by {
                if j == i {
                    assert(v0[n as int] == pq_pv(last));
                }
            }
            assert(pq_swapped(v0, v2, i as int));
            assert(v0[i as int].id == id);
            lemma_swap_remove(v0, v2, i as int, id);
            lemma_swap_bytes(v0, v2, i as int);
        }
    }

    /// The front entry removed (it was written whole).
    pub fn pop_front(&mut self)
        requires
            old(self).wf(),
            old(self).view().len() > 0,
            pq_ids_distinct(old(self).view()),
        ensures
            final(self).wf(),
            final(self).view() == old(self).view().skip(1),
            pq_ids_distinct(final(self).view()),
    {
        let ghost v0 = self.view();
        let ghost h = self.head as int;
        let _front = self.entries.replace(self.head, PEntry { id: 0, data: Vec::new(), off: 0, fin: false });
        self.head = self.ix(1);
        self.len = self.len - 1;
        proof {
            lemma_rotate_distinct(v0, 0);
            assert forall|k: int| 0 <= k < self.len implies pq_ix(self.head as int, k) == pq_ix(h, k + 1) && pq_ix(h, k + 1) != h by {
                lemma_ix(h, k, 0);
                lemma_ix(h, k + 1, 0);
            }
            assert(self.view() =~= v0.skip(1));
        }
    }

    /// The last entry removed (it was queued on a connection that has left Open).
    pub fn pop_back(&mut self)
        requires
            old(self).wf(),
            old(self).view().len() > 0,
            pq_ids_distinct(old(self).view()),
        ensures
            final(self).wf(),
            final(self).view() == old(self).view().drop_last(),
            pq_ids_distinct(final(self).view()),
    {
        let ghost v0 = self.view();
        let ghost h = self.head as int;
        let t = self.ix(self.len - 1);
        let _back = self.entries.replace(t, PEntry { id: 0, data: Vec::new(), off: 0, fin: false });
        self.len = self.len - 1;
        proof {
            assert forall|k: int| 0 <= k < self.len implies pq_ix(h, k) != t by {
                lemma_ix(h, k, self.len as int);
            }
            assert(self.view() =~= v0.drop_last());
            assert(pq_ids_distinct(self.view())) by {
                assert forall|i: int, j: int| 0 <= i < self.view().len() && 0 <= j < self.view().len() && i != j implies
                    !#[trigger] pq_same(self.view(), i, j) by {
                    assert(!pq_same(v0, i, j));
                }
            }
            lemma_bytes_prefix_le(v0, self.len as int);
            assert(v0.take(self.len as int) =~= v0.drop_last());
        }
    }

    /// The front entry, written up to `off`, moved to the back (round robin).
    pub fn rotate(&mut self, off: usize)
        requires
            old(self).wf(),
            old(self).view().len() > 0,
            off <= old(self).view()[0].data.len(),
            pq_ids_distinct(old(self).view()),
        ensures
            final(self).wf(),
            final(self).view() == pq_rotated(old(self).view(), off as nat),
            pq_ids_distinct(final(self).view()),
    {
        let ghost v0 = self.view();
        let ghost h = self.head as int;
        let e = self.entries.replace(self.head, PEntry { id: 0, data: Vec::new(), off: 0, fin: false });
        let t = self.ix(self.len);
        self.entries.set(t, PEntry { id: e.id, data: e.data, off, fin: e.fin });
        self.head = self.ix(1);
        proof {
            let n = self.len as int;
            lemma_rotate_distinct(v0, off as nat);
            lemma_ix(h, n, 0);
            assert forall|k: int| 0 <= k < n implies pq_ix(self.head as int, k) == pq_ix(h, k + 1) by {
                lemma_ix(h, k, 0);
            }
            assert forall|k: int| 0 <= k < n - 1 implies #[trigger] pq_ix(h, k + 1) != t && pq_ix(h, k + 1) != h by {
                lemma_ix(h, k + 1, n);
                lemma_ix(h, k + 1, 0);
            }
            assert(self.view() =~= pq_rotated(v0, off as nat));
        }
    }
}

} // verus!
