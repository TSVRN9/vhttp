//! `Chunks<T>` (9b5 O4): a list of at most `MAX_LINES` elements held in chunks of `CHUNK`, each an exact `CapVec`, so
//! a push never moves an element: O(1) per push, no migration, `get` O(1), the view the concatenation. The outer
//! `CapVec` of `MAX_CHUNKS` slots is allocated at the first push. A `CapVec` of slots writes each slot when made and
//! visits each when dropped, so the outer list costs `1 + MAX_CHUNKS` either way and a chunk at most `1 + CHUNK`
//! (Task 15). Dropping a `Chunks` runs every element's drop glue; `free_some_w` frees it a bounded piece per call
//! (9b5 F14).
use crate::budget::{tick, Budget};
use crate::capvec::{CapVec, Elem};
use vstd::prelude::*;

verus! {

pub const CHUNK: usize = 32;

pub const MAX_CHUNKS: usize = 64;

/// `CHUNK · MAX_CHUNKS`.
pub const MAX_LINES: usize = 2048;

pub struct Chunks<T: Elem> {
    outer: CapVec<CapVec<T>>,
    len: usize,
}

impl<T: Elem> View for Chunks<T> {
    type V = Seq<T>;

    closed spec fn view(&self) -> Seq<T> {
        Seq::new(self.len as nat, |i: int| self.outer@[i / (CHUNK as int)]@[i % (CHUNK as int)])
    }
}

impl<T: Elem> Chunks<T> {
    /// Chunk `j` is an exact `CapVec` of `CHUNK` holding `min(CHUNK, len − CHUNK·j)` elements.
    closed spec fn chunk_ok(&self, j: int) -> bool {
        let c = self.outer@[j];
        &&& c.wf()
        &&& c.cap() == CHUNK
        &&& c@.len() == vstd::math::min(CHUNK as int, self.len - CHUNK * j)
    }

    /// `⌈len / CHUNK⌉` chunks, every one full but the last; nothing allocated while empty.
    pub closed spec fn wf(&self) -> bool {
        &&& self.outer.wf()
        &&& self.len <= MAX_LINES
        &&& self.outer.cap() == if self.len == 0 {
            0
        } else {
            MAX_CHUNKS
        }
        &&& self.len == 0 ==> self.outer@.len() == 0
        &&& self.len > 0 ==> CHUNK * (self.outer@.len() - 1) < self.len <= CHUNK * self.outer@.len()
        &&& forall|j: int| 0 <= j < self.outer@.len() ==> #[trigger] self.chunk_ok(j)
    }

    /// The element at `i` is in chunk `i / CHUNK` at `i % CHUNK`.
    proof fn lemma_at(&self, i: int)
        requires
            self.wf(),
            0 <= i < self.len,
        ensures
            0 <= i / (CHUNK as int) < self.outer@.len(),
            0 <= i % (CHUNK as int) < self.outer@[i / (CHUNK as int)]@.len(),
            self.chunk_ok(i / (CHUNK as int)),
            self@[i] == self.outer@[i / (CHUNK as int)]@[i % (CHUNK as int)],
    {
        let j = i / (CHUNK as int);
        assert(self.chunk_ok(j));
    }

    /// No allocation.
    pub fn new() -> (r: Chunks<T>)
        ensures
            r.wf(),
            r@ == Seq::<T>::empty(),
    {
        let r = Chunks { outer: CapVec::new(0), len: 0 };
        assert(r@ =~= Seq::<T>::empty());
        r
    }

    pub fn len(&self) -> (r: usize)
        ensures
            r == self@.len(),
    {
        self.len
    }

    pub fn get(&self, i: usize) -> (r: &T)
        requires
            self.wf(),
            i < self@.len(),
        ensures
            *r == self@[i as int],
    {
        proof {
            self.lemma_at(i as int);
        }
        self.outer.index(i / CHUNK).index(i % CHUNK)
    }

    /// Appends `x` (cost at most `4 + CHUNK + MAX_CHUNKS`: the push and the chunk's push back onto `outer`, or, at a
    /// chunk boundary, the new chunk's allocation and its `CHUNK` slot writes and, at the first push, `outer`'s
    /// allocation and its `MAX_CHUNKS` slot writes).
    pub fn push_w(&mut self, x: T) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(self)@.len() < MAX_LINES,
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.push(x),
            r@ <= 4 + CHUNK + MAX_CHUNKS,
    {
        let ghost mut work: nat = 0;
        let ghost o = self.outer@;
        let ghost l = self.len as int;
        if self.len % CHUNK == 0 {
            if self.len == 0 {
                self.outer = CapVec::new(MAX_CHUNKS);
                proof {
                    work = work + (1 + MAX_CHUNKS) as nat;
                }
            }
            let mut c = CapVec::new(CHUNK);
            c.push(x);
            self.outer.push(c);
            self.len = self.len + 1;
            proof {
                work = work + (3 + CHUNK) as nat;
                assert(self.outer@.len() == o.len() + 1);
                assert forall|j: int| 0 <= j < self.outer@.len() implies #[trigger] self.chunk_ok(j) by {
                    if j < o.len() {
                        assert(old(self).chunk_ok(j));
                        assert(self.outer@[j] == o[j]);
                    }
                }
                assert forall|i: int| 0 <= i < l + 1 implies #[trigger] self@[i] == old(self)@.push(x)[i] by {
                    if i < l {
                        old(self).lemma_at(i);
                    }
                }
                assert(self@ =~= old(self)@.push(x));
            }
        } else {
            let mut c = self.outer.pop().unwrap();
            let ghost c0 = c@;
            proof {
                assert(old(self).chunk_ok(o.len() - 1));
            }
            c.push(x);
            let ghost c1 = c;
            self.outer.push(c);
            self.len = self.len + 1;
            proof {
                work = work + 3;
                assert(self.outer@ =~= o.update(o.len() - 1, c1));
                assert forall|j: int| 0 <= j < self.outer@.len() implies #[trigger] self.chunk_ok(j) by {
                    if j < o.len() - 1 {
                        assert(old(self).chunk_ok(j));
                    }
                }
                assert forall|i: int| 0 <= i < l + 1 implies #[trigger] self@[i] == old(self)@.push(x)[i] by {
                    if i < l {
                        old(self).lemma_at(i);
                    }
                }
                assert(self@ =~= old(self)@.push(x));
            }
        }
        Ghost(work)
    }

    /// Puts `x` at `i` in place and hands back what was there (cost 3: the chunk out of `outer` and back, swapped
    /// with an allocation-free `CapVec::new(0)`, and the swap inside it).
    pub fn replace_w(&mut self, i: usize, x: T) -> (r: (T, Ghost<nat>))
        requires
            old(self).wf(),
            i < old(self)@.len(),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.update(i as int, x),
            r.0 == old(self)@[i as int],
            r.1@ <= 3,
    {
        let ghost o = self.outer@;
        proof {
            self.lemma_at(i as int);
        }
        let j = i / CHUNK;
        let mut c = self.outer.replace(j, CapVec::new(0));
        let y = c.replace(i % CHUNK, x);
        let ghost c1 = c;
        let _ = self.outer.replace(j, c);
        proof {
            assert(self.outer@ =~= o.update(j as int, c1));
            assert forall|k: int| 0 <= k < self.outer@.len() implies #[trigger] self.chunk_ok(k) by {
                if k != j {
                    assert(old(self).chunk_ok(k));
                }
            }
            assert forall|m: int| 0 <= m < self.len implies #[trigger] self@[m] == old(self)@.update(
                i as int,
                x,
            )[m] by {
                old(self).lemma_at(m);
            }
            assert(self@ =~= old(self)@.update(i as int, x));
        }
        (y, Ghost(3))
    }

    /// Drops at most `k` elements from the end, within the last chunk, then that chunk if it emptied, then `outer` if
    /// the list emptied (cost at most `k + 3 + CHUNK + MAX_CHUNKS`: the chunk out of `outer`, one per element, and the
    /// chunk back or its free and its `CHUNK` slots, and `outer`'s free and its `MAX_CHUNKS` slots). True when the list
    /// is empty and holds no allocation.
    ///
    /// The unit is one per element drop (`let _ = c.pop()`), whatever the element owns. A caller whose `T` frees more
    /// than one buffer per drop (a `FieldLine` frees its name and its value) charges the other `(buffers per T) − 1`
    /// per dropped element itself, `(old.len − final.len)·((buffers per T) − 1)` more. Owners: 9b5 Task 18 (teardown)
    /// and 9b5 Task 10 for any in-call use.
    pub fn free_some_w(&mut self, k: usize) -> (r: (bool, Ghost<nat>))
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            r.0 == (final(self)@.len() == 0),
            final(self)@ == old(self)@.take(final(self)@.len() as int),
            final(self)@.len() + k >= old(self)@.len(),
            k > 0 && old(self)@.len() > 0 ==> final(self)@.len() < old(self)@.len(),
            // one unit per element drop: a `T` freeing p buffers costs `(old.len − final.len)·(p − 1)` more, the caller's
            r.1@ <= k + 3 + CHUNK + MAX_CHUNKS,
    {
        let ghost bound: nat = (k + 3 + CHUNK + MAX_CHUNKS) as nat;
        let ghost mut work: nat = 0;
        if self.len == 0 {
            assert(self@ =~= old(self)@.take(0));
            return (true, Ghost(work));
        }
        let ghost o = self.outer@;
        let ghost l = self.len as int;
        proof {
            assert(old(self).chunk_ok(o.len() - 1));
        }
        let mut c = self.outer.pop().unwrap();
        let ghost c0 = c@;
        proof {
            work = work + 1;
        }
        let mut n: usize = 0;
        while n < k && c.len() > 0
            invariant
                c.wf(),
                c.cap() == CHUNK,
                n <= k,
                n <= c0.len(),
                c@ == c0.take(c0.len() - n),
                work == n + 1,
                work <= bound,
                bound == k + 3 + CHUNK + MAX_CHUNKS,
            decreases bound - work,
        {
            let _ = c.pop();
            n = n + 1;
            proof {
                work = work + 1;
                assert(c@ =~= c0.take(c0.len() - n));
            }
        }
        self.len = self.len - n;
        if c.len() == 0 {
            proof {
                // `c`'s free when this returns, and its slots
                work = work + (1 + CHUNK) as nat;
            }
            if self.len == 0 {
                assert(self.outer@.len() == 0);
                self.outer = CapVec::new(0);
                proof {
                    // the old `outer`'s free and its slots
                    work = work + (1 + MAX_CHUNKS) as nat;
                }
            }
        } else {
            self.outer.push(c);
            proof {
                work = work + 1;
            }
        }
        proof {
            assert forall|j: int| 0 <= j < self.outer@.len() implies #[trigger] self.chunk_ok(j) by {
                if j < o.len() - 1 {
                    assert(old(self).chunk_ok(j));
                }
            }
            assert forall|i: int| 0 <= i < self.len implies #[trigger] self@[i] == old(self)@[i] by {
                old(self).lemma_at(i);
            }
            assert(self@ =~= old(self)@.take(self.len as int));
        }
        (self.len == 0, Ghost(work))
    }
}

// ---- The budget forms (FD-7 T17, L-QB): twins of `push_w`, `replace_w` and `free_some_w`, ticking a `Budget` in place of
// the `Ghost<nat>`. The old fns stay for the callers that have not converted.

impl<T: Elem> Chunks<T> {
    /// `push_w` on the budget.
    pub fn push_w_b(&mut self, x: T, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self)@.len() < MAX_LINES,
            old(bud).n() >= 4 + CHUNK + MAX_CHUNKS,
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.push(x),
            old(bud).n() - final(bud).n() <= 4 + CHUNK + MAX_CHUNKS,
    {
        let ghost o = self.outer@;
        let ghost l = self.len as int;
        if self.len % CHUNK == 0 {
            if self.len == 0 {
                tick(Tracked(bud), (1 + MAX_CHUNKS) as u64);
                self.outer = CapVec::new(MAX_CHUNKS);
            }
            tick(Tracked(bud), (3 + CHUNK) as u64);
            let mut c = CapVec::new(CHUNK);
            c.push(x);
            self.outer.push(c);
            self.len = self.len + 1;
            proof {
                assert(self.outer@.len() == o.len() + 1);
                assert forall|j: int| 0 <= j < self.outer@.len() implies #[trigger] self.chunk_ok(j) by {
                    if j < o.len() {
                        assert(old(self).chunk_ok(j));
                        assert(self.outer@[j] == o[j]);
                    }
                }
                assert forall|i: int| 0 <= i < l + 1 implies #[trigger] self@[i] == old(self)@.push(x)[i] by {
                    if i < l {
                        old(self).lemma_at(i);
                    }
                }
                assert(self@ =~= old(self)@.push(x));
            }
        } else {
            tick(Tracked(bud), 3);
            let mut c = self.outer.pop().unwrap();
            let ghost c0 = c@;
            proof {
                assert(old(self).chunk_ok(o.len() - 1));
            }
            c.push(x);
            let ghost c1 = c;
            self.outer.push(c);
            self.len = self.len + 1;
            proof {
                assert(self.outer@ =~= o.update(o.len() - 1, c1));
                assert forall|j: int| 0 <= j < self.outer@.len() implies #[trigger] self.chunk_ok(j) by {
                    if j < o.len() - 1 {
                        assert(old(self).chunk_ok(j));
                    }
                }
                assert forall|i: int| 0 <= i < l + 1 implies #[trigger] self@[i] == old(self)@.push(x)[i] by {
                    if i < l {
                        old(self).lemma_at(i);
                    }
                }
                assert(self@ =~= old(self)@.push(x));
            }
        }
    }

    /// `replace_w` on the budget.
    pub fn replace_w_b(&mut self, i: usize, x: T, Tracked(bud): Tracked<&mut Budget>) -> (r: T)
        requires
            old(self).wf(),
            i < old(self)@.len(),
            old(bud).n() >= 3,
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.update(i as int, x),
            r == old(self)@[i as int],
            old(bud).n() - final(bud).n() <= 3,
    {
        let ghost o = self.outer@;
        proof {
            self.lemma_at(i as int);
        }
        tick(Tracked(bud), 3);
        let j = i / CHUNK;
        let mut c = self.outer.replace(j, CapVec::new(0));
        let y = c.replace(i % CHUNK, x);
        let ghost c1 = c;
        let _ = self.outer.replace(j, c);
        proof {
            assert(self.outer@ =~= o.update(j as int, c1));
            assert forall|k: int| 0 <= k < self.outer@.len() implies #[trigger] self.chunk_ok(k) by {
                if k != j {
                    assert(old(self).chunk_ok(k));
                }
            }
            assert forall|m: int| 0 <= m < self.len implies #[trigger] self@[m] == old(self)@.update(
                i as int,
                x,
            )[m] by {
                old(self).lemma_at(m);
            }
            assert(self@ =~= old(self)@.update(i as int, x));
        }
        y
    }

    /// `free_some_w` on the budget.
    pub fn free_some_w_b(&mut self, k: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
        requires
            old(self).wf(),
            old(bud).n() >= k + 3 + CHUNK + MAX_CHUNKS,
        ensures
            final(self).wf(),
            r == (final(self)@.len() == 0),
            final(self)@ == old(self)@.take(final(self)@.len() as int),
            final(self)@.len() + k >= old(self)@.len(),
            k > 0 && old(self)@.len() > 0 ==> final(self)@.len() < old(self)@.len(),
            old(bud).n() - final(bud).n() <= k + 3 + CHUNK + MAX_CHUNKS,
    {
        let ghost b0 = bud.n();
        if self.len == 0 {
            assert(self@ =~= old(self)@.take(0));
            return true;
        }
        let ghost o = self.outer@;
        let ghost l = self.len as int;
        proof {
            assert(old(self).chunk_ok(o.len() - 1));
        }
        tick(Tracked(bud), 1);
        let mut c = self.outer.pop().unwrap();
        let ghost c0 = c@;
        let mut n: usize = 0;
        while n < k && c.len() > 0
            invariant
                c.wf(),
                c.cap() == CHUNK,
                n <= k,
                n <= c0.len(),
                c@ == c0.take(c0.len() - n),
                b0 >= k + 3 + CHUNK + MAX_CHUNKS,
                b0 - bud.n() == n + 1,
            decreases k - n,
        {
            tick(Tracked(bud), 1);
            let _ = c.pop();
            n = n + 1;
            proof {
                assert(c@ =~= c0.take(c0.len() - n));
            }
        }
        self.len = self.len - n;
        if c.len() == 0 {
            // `c`'s free when this returns, and its slots
            tick(Tracked(bud), (1 + CHUNK) as u64);
            if self.len == 0 {
                assert(self.outer@.len() == 0);
                // the old `outer`'s free and its slots
                tick(Tracked(bud), (1 + MAX_CHUNKS) as u64);
                self.outer = CapVec::new(0);
            }
        } else {
            tick(Tracked(bud), 1);
            self.outer.push(c);
        }
        proof {
            assert forall|j: int| 0 <= j < self.outer@.len() implies #[trigger] self.chunk_ok(j) by {
                if j < o.len() - 1 {
                    assert(old(self).chunk_ok(j));
                }
            }
            assert forall|i: int| 0 <= i < self.len implies #[trigger] self@[i] == old(self)@[i] by {
                old(self).lemma_at(i);
            }
            assert(self@ =~= old(self)@.take(self.len as int));
        }
        self.len == 0
    }
}


} // verus!
