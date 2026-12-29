//! The backlog ring (design §9.2): the slots that have backlog, FIFO, each at most once, in a buffer made at
//! its final length by `new` (boot, §6.6) and never grown. `push` and `pop` tick exactly one unit (their ensures) and `is_empty` is one comparison, so `pump` and
//! `has_backlog` never walk the connections. `unique_lt` (below) is the pigeonhole `TimerIndex` reuses.
//!
//! A slot freed while it is queued stays queued: the caller (`pump`, SH-4) drops a popped slot that no longer
//! has backlog. That is the one place a stale entry is read, and it is an O(1) check per pop.
use vstd::prelude::*;

use byteq::budget::{tick, Budget};
#[cfg(verus_keep_ghost)]
use byteq::live::within;
use byteq::live::{marks, words, Live};
#[cfg(verus_keep_ghost)]
use vstd::set_lib::{lemma_int_range, lemma_len_subset, set_int_range};

verus! {

/// `q` holds distinct values below `cap`, none of them `x`, and `x < cap`: so `q` is shorter than `cap`.
pub proof fn unique_lt(q: Seq<u32>, cap: nat, x: u32)
    requires
        forall|i: int| 0 <= i < q.len() ==> (#[trigger] q[i]) < cap,
        forall|i: int, j: int| 0 <= i < j < q.len() ==> q[i] != q[j],
        !q.contains(x),
        x < cap,
    ensures
        q.len() < cap,
{
    let a = Seq::new(q.len(), |i: int| q[i] as int);
    assert(a.no_duplicates());
    a.unique_seq_to_set();
    let full = set_int_range(0, cap as int).remove(x as int);
    lemma_int_range(0, cap as int);
    assert(a.to_set().subset_of(full)) by {
        a.to_set_ensures();
        assert forall|v: int| a.to_set().contains(v) implies full.contains(v) by {
            let i = choose|i: int| 0 <= i < a.len() && a[i] == v;
            assert(q[i] as int == v);
            assert(q[i] != x) by {
                if q[i] == x {
                    assert(q.contains(x));
                }
            }
        }
    }
    lemma_len_subset(a.to_set(), full);
}

/// The ring: `buf` and `inq` have length `cap`; `n` slots are queued from `head`; `inq[s]` says `s` is queued.
pub struct IdRing {
    buf: Vec<u32>,
    inq: Vec<bool>,
    head: usize,
    n: usize,
}

impl IdRing {
    pub closed spec fn cap(&self) -> nat {
        self.buf@.len()
    }

    /// The position of the `k`-th queued slot.
    spec fn ix(&self, k: int) -> int {
        if self.head + k < self.buf@.len() {
            self.head + k
        } else {
            self.head + k - self.buf@.len()
        }
    }

    /// The queued slots, oldest first.
    pub closed spec fn items(&self) -> Seq<u32> {
        Seq::new(self.n as nat, |k: int| self.buf@[self.ix(k)])
    }

    pub closed spec fn wf(&self) -> bool {
        &&& self.buf@.len() == self.inq@.len()
        &&& 0 < self.buf@.len() < 0x1_0000_0000
        &&& self.head < self.buf@.len()
        &&& self.n <= self.buf@.len()
        &&& forall|k: int| 0 <= k < self.n ==> (#[trigger] self.items()[k]) < self.buf@.len()
        &&& forall|i: int, j: int| 0 <= i < j < self.n ==> self.items()[i] != self.items()[j]
        &&& forall|s: int| 0 <= s < self.buf@.len() ==> (#[trigger] self.inq@[s]) == self.items().contains(s as u32)
    }

    /// T7: the buffers' lengths, fixed for life.
    pub closed spec fn mem_len(&self) -> nat {
        let IdRing { buf, inq, head: _, n: _ } = *self;
        buf@.len() * 4 + inq@.len()
    }

    /// Reserved at boot (§6.6): O(cap) once, never again.
    pub fn new(cap: usize, Tracked(lv): Tracked<&mut Live>) -> (r: IdRing)
        requires
            0 < cap < 0x1_0000_0000,
        ensures
            r.wf(),
            r.cap() == cap,
            r.items() == Seq::<u32>::empty(),
            r.mem_len() == cap * 5,
            within(*old(lv), *final(lv), 5 * cap, 5 * cap),
    {
        let r = IdRing { buf: words(0, cap, Tracked(lv)), inq: marks(cap, Tracked(lv)), head: 0, n: 0 };
        proof {
            assert(r.items() =~= Seq::<u32>::empty());
        }
        r
    }

    /// Each slot is on the ring at most once.
    pub proof fn lemma_unique(&self)
        requires
            self.wf(),
        ensures
            forall|i: int, j: int| 0 <= i < j < self.items().len() ==> self.items()[i] != self.items()[j],
            forall|i: int| 0 <= i < self.items().len() ==> (#[trigger] self.items()[i]) < self.cap(),
            self.items().len() <= self.cap(),
    {
    }

    /// Nothing queued: `has_backlog`'s answer.
    pub fn is_empty(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == (self.items().len() == 0),
    {
        self.n == 0
    }

    pub fn count(&self) -> (r: usize)
        requires
            self.wf(),
        ensures
            r == self.items().len(),
    {
        self.n
    }

    /// Queues `slot` unless it already is: O(1).
    pub fn push(&mut self, slot: u32, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= 1,
            slot < old(self).cap(),
        ensures
            final(self).wf(),
            final(self).cap() == old(self).cap(),
            final(self).mem_len() == old(self).mem_len(),
            final(self).items() == if old(self).items().contains(slot) {
                old(self).items()
            } else {
                old(self).items().push(slot)
            },
            old(b).n() - final(b).n() == 1,
            final(b).asked() <= old(b).asked(),
    {
        tick(Tracked(b), 1);
        if self.inq[slot as usize] {
            return ;
        }
        let ghost v0 = self.items();
        proof {
            assert(!v0.contains(slot));
            unique_lt(v0, self.buf@.len(), slot);
        }
        let c = self.buf.len();
        let t = if self.head + self.n < c {
            self.head + self.n
        } else {
            self.head + self.n - c
        };
        assert(t == self.ix(self.n as int));
        self.buf.set(t, slot);
        self.inq.set(slot as usize, true);
        self.n = self.n + 1;
        proof {
            let v1 = self.items();
            assert(v1 =~= v0.push(slot)) by {
                assert forall|k: int| 0 <= k < v0.len() implies v1[k] == v0[k] by {
                    assert(self.ix(k) != t);
                }
            }
            assert forall|s: int| 0 <= s < self.buf@.len() implies (#[trigger] self.inq@[s]) == self.items().contains(
                s as u32,
            ) by {
                if s == slot as int {
                    assert(v1[v0.len() as int] == slot);
                } else {
                    assert(v1.contains(s as u32) == v0.contains(s as u32)) by {
                        if v1.contains(s as u32) {
                            let k = choose|k: int| 0 <= k < v1.len() && v1[k] == s as u32;
                            assert(k < v0.len());
                        }
                        if v0.contains(s as u32) {
                            let k = choose|k: int| 0 <= k < v0.len() && v0[k] == s as u32;
                            assert(v1[k] == s as u32);
                        }
                    }
                }
            }
        }
    }

    /// The oldest queued slot, left queued: O(1).
    pub fn front(&self, Tracked(b): Tracked<&mut Budget>) -> (r: Option<u32>)
        requires
            self.wf(),
            old(b).n() >= 1,
        ensures
            r is None <==> self.items().len() == 0,
            r matches Some(s) ==> s == self.items()[0],
            old(b).n() - final(b).n() == 1,
            final(b).asked() <= old(b).asked(),
    {
        tick(Tracked(b), 1);
        if self.n == 0 {
            return None;
        }
        assert(self.items()[0] == self.buf@[self.head as int]) by {
            assert(self.ix(0) == self.head);
        }
        Some(self.buf[self.head])
    }

    /// Takes the oldest queued slot: O(1).
    pub fn pop(&mut self, Tracked(b): Tracked<&mut Budget>) -> (r: Option<u32>)
        requires
            old(self).wf(),
            old(b).n() >= 1,
        ensures
            final(self).wf(),
            final(self).cap() == old(self).cap(),
            final(self).mem_len() == old(self).mem_len(),
            r is None ==> old(self).items().len() == 0 && final(self).items() == old(self).items(),
            r matches Some(s) ==> old(self).items().len() > 0 && s == old(self).items()[0] && final(self).items() == old(self).items().drop_first(),
            old(b).n() - final(b).n() == 1,
            final(b).asked() <= old(b).asked(),
    {
        tick(Tracked(b), 1);
        if self.n == 0 {
            return None;
        }
        let ghost v0 = self.items();
        let s = self.buf[self.head];
        assert(s == v0[0]) by {
            assert(self.ix(0) == self.head);
        }
        self.inq.set(s as usize, false);
        self.head = if self.head + 1 == self.buf.len() {
            0
        } else {
            self.head + 1
        };
        self.n = self.n - 1;
        proof {
            let v1 = self.items();
            assert(v1 =~= v0.drop_first()) by {
                assert forall|k: int| 0 <= k < v1.len() implies v1[k] == v0[k + 1] by {
                    assert(self.ix(k) == (old(self).ix(k + 1)));
                }
            }
            assert forall|t: int| 0 <= t < self.buf@.len() implies (#[trigger] self.inq@[t]) == self.items().contains(
                t as u32,
            ) by {
                if t == s as int {
                    assert(!v1.contains(s)) by {
                        if v1.contains(s) {
                            let k = choose|k: int| 0 <= k < v1.len() && v1[k] == s;
                            assert(v0[k + 1] == v0[0]);
                        }
                    }
                } else {
                    assert(v1.contains(t as u32) == v0.contains(t as u32)) by {
                        if v0.contains(t as u32) {
                            let k = choose|k: int| 0 <= k < v0.len() && v0[k] == t as u32;
                            assert(k > 0);
                            assert(v1[k - 1] == t as u32);
                        }
                        if v1.contains(t as u32) {
                            let k = choose|k: int| 0 <= k < v1.len() && v1[k] == t as u32;
                            assert(v0[k + 1] == t as u32);
                        }
                    }
                }
            }
        }
        Some(s)
    }
}

} // verus!
