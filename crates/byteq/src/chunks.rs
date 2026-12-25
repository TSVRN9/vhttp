//! `Chunks<T>` (9b5 O4): a list of at most `MAX_LINES` elements held in chunks of `CHUNK`, each an exact `CapVec`, so
//! a push never moves an element: O(1) per push, no migration, `get` O(1), the view the concatenation. The outer
//! `CapVec` of `MAX_CHUNKS` slots is allocated at the first push. A `CapVec` of slots writes each slot when made and
//! visits each when dropped, so the outer list costs `1 + MAX_CHUNKS` either way and a chunk at most `1 + CHUNK`
//! (Task 15). Dropping a `Chunks` runs every element's drop glue; `free_some_w` frees it a bounded piece per call
//! (9b5 F14).
#[cfg(verus_keep_ghost)]
use crate::budget::owed;
#[cfg(verus_keep_ghost)]
use crate::capvec::slot_bytes;
use crate::budget::{tick, Budget};
use crate::capvec::{CapVec, Elem};
use vstd::prelude::*;

verus! {

pub const CHUNK: usize = 32;

pub const MAX_CHUNKS: usize = 32;

/// `CHUNK · MAX_CHUNKS`.
pub const MAX_LINES: usize = 1024;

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

    /// What callers may use of `wf`.
    pub proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            self@.len() <= MAX_LINES,
    {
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
        where
            T::S: Clone,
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
        where
            T::S: Clone,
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

/// The chunks a run of pushes from length `l0` to `l1` opens: the multiples of `CHUNK` in `[l0, l1)`.
pub open spec fn chunks_opens(l0: nat, l1: nat) -> nat {
    ((l1 + CHUNK - 1) / (CHUNK as int) - (l0 + CHUNK - 1) / (CHUNK as int)) as nat
}

/// What `push_w_b` charges from length `l0` to `l1` (F-H3 H3-1): 3 a push, `CHUNK` more a chunk opened, and the outer
/// list's allocation with its slots when the run starts empty.
pub open spec fn chunks_cost(l0: nat, l1: nat) -> nat {
    (3 * (l1 - l0) + CHUNK * chunks_opens(l0, l1) + if l0 == 0 && l1 > 0 {
        1 + MAX_CHUNKS
    } else {
        0
    }) as nat
}

/// One push opens a chunk exactly at a multiple of `CHUNK`.
pub proof fn lemma_chunks_cost_one(l: nat)
    ensures
        chunks_cost(l, l + 1) == 3 + if l % (CHUNK as nat) == 0 {
            CHUNK + if l == 0 {
                1 + MAX_CHUNKS
            } else {
                0
            }
        } else {
            0
        },
{
    let c = CHUNK as int;
    let li = l as int;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(li, c);
    if li % c == 0 {
        vstd::arithmetic::div_mod::lemma_div_multiples_vanish_fancy(li / c + 1, 0, c);
        vstd::arithmetic::div_mod::lemma_div_multiples_vanish_fancy(li / c, c - 1, c);
    } else {
        vstd::arithmetic::div_mod::lemma_div_multiples_vanish_fancy(li / c + 1, li % c, c);
        vstd::arithmetic::div_mod::lemma_div_multiples_vanish_fancy(li / c + 1, li % c - 1, c);
    }
}

/// What a list of `n` elements has asked for: the outer list's slots of `so` bytes once anything is stored, and its chunks' of `st`.
pub open spec fn chunks_ask(n: nat, so: nat, st: nat) -> nat {
    if n == 0 {
        0
    } else {
        (MAX_CHUNKS * so + ((n + CHUNK - 1) / (CHUNK as int)) * CHUNK * st) as nat
    }
}

/// One push asks for a chunk at a multiple of `CHUNK`, and for the outer list at 0.
pub proof fn lemma_chunks_ask_one(l: nat, so: nat, st: nat)
    ensures
        chunks_ask(l + 1, so, st) == chunks_ask(l, so, st) + (if l % (CHUNK as nat) == 0 {
            CHUNK * st
        } else {
            0
        }) + if l == 0 {
            MAX_CHUNKS * so
        } else {
            0
        },
{
    let c = CHUNK as int;
    let li = l as int;
    let k = (li + c - 1) / c;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(li, c);
    if li % c == 0 {
        vstd::arithmetic::div_mod::lemma_div_multiples_vanish_fancy(li / c + 1, 0, c);
        vstd::arithmetic::div_mod::lemma_div_multiples_vanish_fancy(li / c, c - 1, c);
        assert((k + 1) * c * st == k * c * st + c * st) by (nonlinear_arith);
        if l == 0 {
            assert(0 * c * st == 0) by (nonlinear_arith);
        }
    } else {
        vstd::arithmetic::div_mod::lemma_div_multiples_vanish_fancy(li / c + 1, li % c, c);
        vstd::arithmetic::div_mod::lemma_div_multiples_vanish_fancy(li / c + 1, li % c - 1, c);
    }
    assert(k * c * st >= 0) by (nonlinear_arith)
        requires
            k >= 0,
            c == 32,
    ;
    assert(MAX_CHUNKS * so >= 0);
}

/// Runs add: the cost from `l0` to `l2` is the cost to `l1` and on.
pub proof fn lemma_chunks_cost_add(l0: nat, l1: nat, l2: nat)
    requires
        l0 <= l1 <= l2,
    ensures
        chunks_cost(l0, l2) == chunks_cost(l0, l1) + chunks_cost(l1, l2),
{
    let c = CHUNK as int;
    vstd::arithmetic::div_mod::lemma_div_is_ordered(l0 + c - 1, l1 + c - 1, c);
    vstd::arithmetic::div_mod::lemma_div_is_ordered(l1 + c - 1, l2 + c - 1, c);
    assert(CHUNK * chunks_opens(l0, l2) == CHUNK * chunks_opens(l0, l1) + CHUNK * chunks_opens(l1, l2))
        by (nonlinear_arith)
        requires
            chunks_opens(l0, l2) == chunks_opens(l0, l1) + chunks_opens(l1, l2),
    ;
}

/// A run of `k` pushes costs at most `5·k + CHUNK + 1 + MAX_CHUNKS`: at most `k / CHUNK + 1` chunks open in it.
pub proof fn lemma_chunks_cost(l0: nat, l1: nat)
    requires
        l0 <= l1,
    ensures
        chunks_cost(l0, l1) <= 5 * (l1 - l0) + CHUNK + 1 + MAX_CHUNKS,
{
    let c = CHUNK as int;
    let k = l1 - l0;
    let a = (l0 + c - 1) / c;
    let b = (l1 + c - 1) / c;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(l0 + c - 1, c);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(l1 + c - 1, c);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(k, c);
    assert(c * b <= c * (a + k / c + 1) + c - 1) by (nonlinear_arith)
        requires
            l1 + c - 1 == c * b + (l1 + c - 1) % c,
            l0 + c - 1 == c * a + (l0 + c - 1) % c,
            k == c * (k / c) + k % c,
            0 <= (l1 + c - 1) % c < c,
            0 <= (l0 + c - 1) % c < c,
            0 <= k % c < c,
            l1 == l0 + k,
    ;
    assert(b <= a + k / c + 1) by (nonlinear_arith)
        requires
            c * b <= c * (a + k / c + 1) + c - 1,
            c == 32,
    ;
    vstd::arithmetic::div_mod::lemma_div_is_ordered(l0 + c - 1, l1 + c - 1, c);
    assert(c * (b - a) <= 2 * k + c) by (nonlinear_arith)
        requires
            0 <= b - a <= k / c + 1,
            c == 32,
            k >= 0,
            c * (k / c) <= k,
    ;
}

// ---- The budget forms (FD-7 T17, L-QB): twins of `push_w`, `replace_w` and `free_some_w`, ticking a `Budget` in place of
// the `Ghost<nat>`. The old fns stay for the callers that have not converted.

impl<T: Elem> Chunks<T> {
    /// `push_w_b`'s step from `o` to `c` (split from it for the rlimit): the last chunk gained `x`, or is new and holds
    /// only `x`, and the chunks before it are `o`'s.
    #[verifier::spinoff_prover]
    proof fn lemma_pushed(o: Self, c: Self, x: T)
        requires
            o.wf(),
            o.len < MAX_LINES,
            c.len == o.len + 1,
            c.outer.wf(),
            c.outer.cap() == MAX_CHUNKS,
            c.outer@.len() > 0,
            ({
                let k = c.outer@.len() - 1;
                let b = c.outer@[k];
                &&& CHUNK * k <= o.len < CHUNK * (k + 1)
                &&& forall|j: int| 0 <= j < k ==> #[trigger] c.outer@[j] == o.outer@[j]
                &&& b.wf()
                &&& b.cap() == CHUNK
                &&& b@ == if o.len == CHUNK * k {
                    Seq::<T>::empty()
                } else {
                    o.outer@[k]@
                }.push(x)
            }),
        ensures
            c.wf(),
            c@ == o@.push(x),
    {
        let l = o.len as int;
        let k = c.outer@.len() - 1;
        assert forall|j: int| 0 <= j < c.outer@.len() implies #[trigger] c.chunk_ok(j) by {
            if j < o.outer@.len() {
                assert(o.chunk_ok(j));
            }
        }
        assert forall|i: int| 0 <= i < l + 1 implies #[trigger] c@[i] == o@.push(x)[i] by {
            let j = i / (CHUNK as int);
            if i < l {
                o.lemma_at(i);
                assert(j < k ==> c.outer@[j] == o.outer@[j]);
            } else {
                assert(j == k);
                assert(l != CHUNK * k ==> o.chunk_ok(k));
            }
        }
        assert(c@ =~= o@.push(x));
    }

    /// `push_w` on the budget.
    pub fn push_w_b(&mut self, x: T, Tracked(bud): Tracked<&mut Budget>)
        where
            T::S: Clone,
        requires
            old(self).wf(),
            old(self)@.len() < MAX_LINES,
            old(bud).n() >= 4 + CHUNK + MAX_CHUNKS,
        ensures
            forall|z: nat|
                z >= slot_bytes::<T>() && z >= slot_bytes::<CapVec<T>>() ==> #[trigger] owed(*final(bud), z) <= owed(*old(bud), z),
            forall|so: nat, st: nat|
                so >= slot_bytes::<CapVec<T>>() && st >= slot_bytes::<T>() ==> final(bud).asked() + #[trigger] chunks_ask(
                    old(self)@.len(),
                    so,
                    st,
                ) <= old(bud).asked() + chunks_ask(old(self)@.len() + 1, so, st),
            final(self).wf(),
            final(self)@ == old(self)@.push(x),
            old(bud).n() - final(bud).n() <= 4 + CHUNK + MAX_CHUNKS,
            old(bud).n() - final(bud).n() == chunks_cost(old(self)@.len(), old(self)@.len() + 1),
    {
        let ghost o = self.outer@;
        proof {
            lemma_chunks_cost_one(self.len as nat);
            let (s1, t1) = (slot_bytes::<CapVec<T>>(), slot_bytes::<T>());
            assert forall|so: nat, st: nat| so >= s1 && st >= t1 implies #[trigger] chunks_ask(self@.len(), so, st) + (if self.len
                % CHUNK == 0 {
                CHUNK * t1
            } else {
                0
            }) + (if self.len == 0 {
                MAX_CHUNKS * s1
            } else {
                0
            }) <= chunks_ask(self@.len() + 1, so, st) by {
                lemma_chunks_ask_one(self@.len(), so, st);
            }
        }
        if self.len % CHUNK == 0 {
            if self.len == 0 {
                let ghost b0 = *bud;
                tick(Tracked(bud), (1 + MAX_CHUNKS) as u64);
                self.outer = CapVec::new(MAX_CHUNKS);
                proof {
                    Budget::ask_slots(bud, b0, MAX_CHUNKS as nat, slot_bytes::<CapVec<T>>());
                }
            }
            let ghost b1 = *bud;
            tick(Tracked(bud), (3 + CHUNK) as u64);
            let mut c = CapVec::new(CHUNK);
            proof {
                Budget::ask_slots(bud, b1, CHUNK as nat, slot_bytes::<T>());
            }
            c.push(x);
            self.outer.push(c);
            self.len = self.len + 1;
            proof {
                Self::lemma_pushed(*old(self), *self, x);
            }
        } else {
            tick(Tracked(bud), 3);
            let mut c = self.outer.pop().unwrap();
            proof {
                assert(old(self).chunk_ok(o.len() - 1));
            }
            c.push(x);
            self.outer.push(c);
            self.len = self.len + 1;
            proof {
                Self::lemma_pushed(*old(self), *self, x);
            }
        }
    }

    /// `replace_w` on the budget.
    pub fn replace_w_b(&mut self, i: usize, x: T, Tracked(bud): Tracked<&mut Budget>) -> (r: T)
        where
            T::S: Clone,
        requires
            old(self).wf(),
            i < old(self)@.len(),
            old(bud).n() >= 3,
        ensures
            final(bud).asked() == old(bud).asked(),
            forall|z: nat| #[trigger] owed(*final(bud), z) <= owed(*old(bud), z),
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
            final(bud).asked() == old(bud).asked(),
            forall|z: nat| #[trigger] owed(*final(bud), z) <= owed(*old(bud), z),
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
        let mut c: CapVec<T> = self.outer.pop().unwrap();
        let ghost c0 = c@;
        let mut n: usize = 0;
        while n < k && c.len() > 0
            invariant
                forall|z: nat| #[trigger] owed(*bud, z) <= owed(*old(bud), z),
                bud.asked() == old(bud).asked(),
                c.wf(),
                c.cap() == CHUNK,
                n <= k,
                n <= c0.len(),
                c@ == c0.take(c0.len() - n),
                b0 >= k + 3 + CHUNK + MAX_CHUNKS,
                b0 - bud.n() == n + 1,
            decreases bud.n(),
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
