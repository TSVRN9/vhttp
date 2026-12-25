//! A fixed-capacity FIFO ring over `cap` preallocated slots: every pop of the front is
//! O(1) (the head index moves, no element does), a push is O(1), nothing is allocated after `new`. The queues that
//! held a `Vec` with `remove(0)`, `split_off` or `insert(0, ..)` on the front (a `Paths` response list, the CID
//! lists) use it. `insert` and `remove` at an inner position rotate the ring by pops and pushes, O(len) in the
//! queue's proved capacity, as the `Vec` versions were, and tick one unit an element moved.
use vstd::prelude::*;
use vstd::pervasive::unreached;
use byteq::budget::{tick, Budget};
use byteq::capvec::Slot;

verus! {

pub struct SmallQ<T> {
    buf: Vec<Slot<T>>,
    head: usize,
    len: usize,
}

impl<T> View for SmallQ<T> {
    type V = Seq<T>;

    /// The elements, oldest first.
    closed spec fn view(&self) -> Seq<T> {
        Seq::new(
            self.len as nat,
            |k: int|
                self.buf@[if self.head + k >= self.buf@.len() {
                    self.head + k - self.buf@.len()
                } else {
                    self.head + k
                }].0->Some_0,
        )
    }
}

impl<T> SmallQ<T> {
    /// What dropping it visits and frees, a term per buffer (no `..`: a new field fails to compile until it has one):
    /// the slots and their buffer. What the elements own is the owner's to add.
    pub closed spec fn drop_work(&self) -> nat {
        let SmallQ { buf, head: _, len: _ } = *self;
        buf@.len() + 1
    }

    pub proof fn lemma_drop_work(&self)
        ensures
            self.drop_work() == self.cap_spec() + 1,
    {
    }

    spec fn slot(&self, k: int) -> int {
        if self.head + k >= self.buf@.len() {
            self.head + k - self.buf@.len()
        } else {
            self.head + k
        }
    }

    pub closed spec fn wf(&self) -> bool {
        &&& self.buf@.len() > 0
        &&& self.buf@.len() <= 0x1_0000
        &&& self.head < self.buf@.len()
        &&& self.len <= self.buf@.len()
        &&& forall|k: int| 0 <= k < self.len ==> (#[trigger] self.buf@[self.slot(k)].0) is Some
    }

    /// The slots of the ring are in range and pairwise distinct.
    proof fn lemma_slots(&self)
        requires
            self.head < self.buf@.len(),
        ensures
            forall|k: int| 0 <= k < self.buf@.len() ==> 0 <= #[trigger] self.slot(k) < self.buf@.len(),
            forall|j: int, k: int|
                0 <= j < k < self.buf@.len() ==> #[trigger] self.slot(j) != #[trigger] self.slot(k),
    {
    }

    /// The slots.
    pub closed spec fn cap_spec(&self) -> nat {
        self.buf@.len()
    }

    /// The slots, allocated once.
    pub fn cap(&self) -> (r: usize)
        ensures
            r == self.cap_spec(),
    {
        self.buf.len()
    }

    pub fn len(&self) -> (r: usize)
        ensures
            r == self@.len(),
    {
        self.len
    }

    /// An empty queue of `cap` slots, all allocated now.
    pub fn new(cap: usize) -> (r: SmallQ<T>)
        requires
            0 < cap <= 0x1_0000,
        ensures
            r.wf(),
            r@ == Seq::<T>::empty(),
            r.cap_spec() == cap,
    {
        // Not `with_capacity`, which promises at least `cap` slots: a buffer made at its length has that many.
        let buf = vec![Slot(None); cap];
        let r = SmallQ { buf, head: 0, len: 0 };
        proof {
            assert(r@ =~= Seq::<T>::empty());
        }
        r
    }

    /// The element at `i`. O(1).
    pub fn get(&self, i: usize) -> (r: &T)
        requires
            self.wf(),
            i < self@.len(),
        ensures
            *r == self@[i as int],
    {
        proof {
            self.lemma_slots();
        }
        let n = self.buf.len();
        let t = if self.head + i >= n {
            self.head + i - n
        } else {
            self.head + i
        };
        match &self.buf[t].0 {
            Some(x) => x,
            None => {
                proof {
                    assert(self.buf@[self.slot(i as int)].0 is Some);
                }
                unreached()
            },
        }
    }

    /// Replaces the element at `i`. O(1).
    pub fn set(&mut self, i: usize, x: T)
        requires
            old(self).wf(),
            i < old(self)@.len(),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.update(i as int, x),
            final(self).cap_spec() == old(self).cap_spec(),
    {
        proof {
            self.lemma_slots();
        }
        let n = self.buf.len();
        let t = if self.head + i >= n {
            self.head + i - n
        } else {
            self.head + i
        };
        self.buf.set(t, Slot(Some(x)));
        proof {
            self.lemma_slots();
            assert(t as int == self.slot(i as int));
            assert forall|k: int| 0 <= k < self.len implies (#[trigger] self.buf@[self.slot(k)].0) is Some by {
                if k != i as int {
                    assert(self.slot(k) != t as int);
                    assert(old(self).buf@[old(self).slot(k)].0 is Some);
                }
            }
            assert(self@ =~= old(self)@.update(i as int, x)) by {
                assert forall|k: int| 0 <= k < self.len implies self@[k] == old(self)@.update(i as int, x)[k] by {
                    if k != i as int {
                        assert(self.slot(k) != t as int);
                    }
                }
            }
        }
    }

    /// Puts `x` at `i` and returns the element that was there. O(1).
    pub fn replace(&mut self, i: usize, x: T) -> (r: T)
        requires
            old(self).wf(),
            i < old(self)@.len(),
        ensures
            final(self).wf(),
            r == old(self)@[i as int],
            final(self)@ == old(self)@.update(i as int, x),
            final(self).cap_spec() == old(self).cap_spec(),
    {
        proof {
            self.lemma_slots();
        }
        let n = self.buf.len();
        let t = if self.head + i >= n {
            self.head + i - n
        } else {
            self.head + i
        };
        let mut tmp: Option<T> = Some(x);
        core::mem::swap(&mut self.buf[t].0, &mut tmp);
        proof {
            self.lemma_slots();
            assert(t as int == self.slot(i as int));
            assert forall|k: int| 0 <= k < self.len implies (#[trigger] self.buf@[self.slot(k)].0) is Some by {
                if k != i as int {
                    assert(self.slot(k) != t as int);
                    assert(old(self).buf@[old(self).slot(k)].0 is Some);
                }
            }
            assert(self@ =~= old(self)@.update(i as int, x)) by {
                assert forall|k: int| 0 <= k < self.len implies self@[k] == old(self)@.update(i as int, x)[k] by {
                    if k != i as int {
                        assert(self.slot(k) != t as int);
                    }
                }
            }
        }
        match tmp {
            Some(y) => y,
            None => {
                proof {
                    assert(old(self).buf@[old(self).slot(i as int)].0 is Some);
                }
                unreached()
            },
        }
    }

    /// Appends `x`. O(1).
    pub fn push(&mut self, x: T)
        requires
            old(self).wf(),
            old(self)@.len() < old(self).cap_spec(),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.push(x),
            final(self).cap_spec() == old(self).cap_spec(),
    {
        proof {
            self.lemma_slots();
        }
        let n = self.buf.len();
        let t = if self.head + self.len >= n {
            self.head + self.len - n
        } else {
            self.head + self.len
        };
        self.buf.set(t, Slot(Some(x)));
        self.len = self.len + 1;
        proof {
            self.lemma_slots();
            assert(t as int == self.slot(old(self).len as int));
            assert forall|k: int| 0 <= k < self.len implies (#[trigger] self.buf@[self.slot(k)].0) is Some by {
                if k < old(self).len {
                    assert(self.slot(k) != t as int);
                    assert(old(self).buf@[old(self).slot(k)].0 is Some);
                }
            }
            assert(self@ =~= old(self)@.push(x));
        }
    }

    /// Removes and returns the oldest element. O(1): the head moves, nothing shifts.
    pub fn pop_front(&mut self) -> (r: T)
        requires
            old(self).wf(),
            old(self)@.len() > 0,
        ensures
            final(self).wf(),
            r == old(self)@[0],
            final(self)@ == old(self)@.drop_first(),
            final(self).cap_spec() == old(self).cap_spec(),
    {
        proof {
            self.lemma_slots();
        }
        let n = self.buf.len();
        let h = self.head;
        let mut tmp: Option<T> = None;
        core::mem::swap(&mut self.buf[h].0, &mut tmp);
        self.head = if h + 1 >= n {
            0
        } else {
            h + 1
        };
        self.len = self.len - 1;
        proof {
            assert forall|k: int| 0 <= k < self.len implies (#[trigger] self.buf@[self.slot(k)].0) is Some by {
                assert(old(self).slot(k + 1) == self.slot(k));
                assert(self.slot(k) != h as int);
            }
            assert(self@ =~= old(self)@.drop_first());
        }
        match tmp {
            Some(x) => x,
            None => {
                proof {
                    assert(old(self).buf@[old(self).slot(0)].0 is Some);
                }
                unreached()
            },
        }
    }

    /// Removes the first `k` elements, one unit each.
    pub fn drop_front(&mut self, k: usize, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            k <= old(self)@.len(),
            old(bud).n() >= k,
        ensures
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() == k,
            final(self).wf(),
            final(self)@ == old(self)@.skip(k as int),
            final(self).cap_spec() == old(self).cap_spec(),
    {
        let mut j: usize = 0;
        while j < k
            invariant
                bud.asked() <= old(bud).asked(),
                j <= k,
                k <= old(self)@.len(),
                self.wf(),
                self@ == old(self)@.skip(j as int),
                self.cap_spec() == old(self).cap_spec(),
                old(bud).n() >= k,
                old(bud).n() - bud.n() == j,
            decreases k - j,
        {
            tick(Tracked(bud), 1);
            let _ = self.pop_front();
            j += 1;
            proof {
                assert(self@ =~= old(self)@.skip(j as int));
            }
        }
    }

    /// Moves the first element to the back. O(1).
    fn rotate1(&mut self)
        requires
            old(self).wf(),
            old(self)@.len() > 0,
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.drop_first().push(old(self)@[0]),
            final(self).cap_spec() == old(self).cap_spec(),
    {
        let x = self.pop_front();
        proof {
            assert(self@.len() < self.cap_spec());
        }
        self.push(x);
    }

    /// Rotates left by `j`: the first `j` elements move to the back, in order, one unit each.
    fn rotate(&mut self, j: usize, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            j <= old(self)@.len(),
            old(bud).n() >= j,
        ensures
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() == j,
            final(self).wf(),
            final(self)@ == old(self)@.skip(j as int) + old(self)@.take(j as int),
            final(self).cap_spec() == old(self).cap_spec(),
    {
        let mut i: usize = 0;
        while i < j
            invariant
                bud.asked() <= old(bud).asked(),
                i <= j,
                j <= old(self)@.len(),
                self.wf(),
                self@ == old(self)@.skip(i as int) + old(self)@.take(i as int),
                self.cap_spec() == old(self).cap_spec(),
                old(bud).n() >= j,
                old(bud).n() - bud.n() == i,
            decreases j - i,
        {
            tick(Tracked(bud), 1);
            self.rotate1();
            i += 1;
            proof {
                assert(self@ =~= old(self)@.skip(i as int) + old(self)@.take(i as int));
            }
        }
    }

    /// Inserts `x` at position `pos`: one unit an element, the new one among them.
    pub fn insert(&mut self, pos: usize, x: T, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(bud).n() >= old(self)@.len() + 1,
            pos <= old(self)@.len(),
            old(self)@.len() < old(self).cap_spec(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            final(self).wf(),
            final(self)@ == old(self)@.insert(pos as int, x),
            old(bud).n() - final(bud).n() == old(self)@.len() + 1,
            final(self).cap_spec() == old(self).cap_spec(),
    {
        let n = self.len;
        self.rotate(pos, Tracked(bud));
        tick(Tracked(bud), 1);
        self.push(x);
        let ghost s1 = self@;
        self.rotate(n - pos, Tracked(bud));
        proof {
            assert(s1.len() == n + 1);
            assert(self@ =~= old(self)@.insert(pos as int, x));
        }
    }

    /// Removes and returns the element at `i`: one unit an element, the removed one among them.
    pub fn remove(&mut self, i: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: T)
        requires
            old(self).wf(),
            old(bud).n() >= old(self)@.len(),
            i < old(self)@.len(),
        ensures
            final(bud).asked() <= old(bud).asked(),
            final(self).wf(),
            r == old(self)@[i as int],
            final(self)@ == old(self)@.remove(i as int),
            old(bud).n() - final(bud).n() == old(self)@.len(),
            final(self).cap_spec() == old(self).cap_spec(),
    {
        let n = self.len;
        self.rotate(i, Tracked(bud));
        tick(Tracked(bud), 1);
        let r = self.pop_front();
        let ghost s1 = self@;
        self.rotate(n - 1 - i, Tracked(bud));
        proof {
            assert(self@ =~= old(self)@.remove(i as int));
        }
        r
    }
}

} // verus!

#[cfg(feature = "test-support")]
impl<T> SmallQ<T> {
    fn to_refs(&self) -> Vec<Option<&T>> {
        (0..self.len).map(|k| self.buf[(self.head + k) % self.buf.len()].0.as_ref()).collect()
    }
}

#[cfg(feature = "test-support")]
impl<T: PartialEq> PartialEq for SmallQ<T> {
    fn eq(&self, o: &Self) -> bool {
        self.to_refs() == o.to_refs()
    }
}

#[cfg(feature = "test-support")]
impl<T: Eq> Eq for SmallQ<T> {}

#[cfg(feature = "test-support")]
impl<T: core::fmt::Debug> core::fmt::Debug for SmallQ<T> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_list().entries(self.to_refs()).finish()
    }
}
