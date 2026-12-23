//! `ByteQueue` (9b2 D5; fixed capacity since the scaffold byteq fill, scaffold spec §6.6): a byte queue of capacity `c`
//! fixed at creation whose readers always see one contiguous region, with a proved cost per call. The bytes live in a
//! mirrored buffer of fixed length `2c`, made once by `vec![0; 2c]` (cost `2c + 1`: the allocation and its zero-fill,
//! ruling R8, charged at the creating caller) and never grown, shrunk or replaced: every byte is written at its slot
//! `t < c` and again at `t + c`, so the `len <= c` bytes from `pos` on are always the contiguous `buf[pos..pos + len)`.
//! `push_slice` (exactly `2d`, or a refusal costing nothing when the bytes do not fit: `len + d > c`) is the one writer;
//! the read side (D5) is `len`, `peek`, `as_slice`, `drop_front` (all free), and `take_front` (`2n + 1`, the copy and
//! its exact `CapVec`); `into_bytes` (9b5 D4, free) moves the bytes out of a queue with nothing consumed from the front.
//! `allocated` and `newest`, outside `verus!`, are unverified test-only accessors.
//!
//! D5 fixes the shape 9b5's incremental parsers take over a queue they own:
//! `step(&mut self, src: &mut ByteQueue, budget: usize) -> (Progress, Ghost<nat>)`, ensuring
//! `final(src)@ == old(src)@.skip(k)` for the `k <= budget` bytes consumed, cost at most `c · (budget + 1)`, and the
//! parser state equal to the spec's fold over the consumed prefix.
#[cfg(verus_keep_ghost)]
use crate::budget::{lemma_owed_up, owed};
use crate::budget::{tick, Budget};
use crate::capvec::CapVec;
use vstd::prelude::*;

verus! {

/// The largest capacity: the buffer's `2c` <= 2^29 fits a 32-bit `usize`.
pub const MAX_QUEUE: usize = 0x1000_0000;

pub struct ByteQueue {
    /// The mirrored buffer: `buf[t] == buf[t + c]` for every `t < c`; length `2c`, never changed.
    buf: Vec<u8>,
    c: usize,
    /// The first byte's slot, below `c` (0 when `c` is 0).
    pos: usize,
    n: usize,
}

impl View for ByteQueue {
    type V = Seq<u8>;

    closed spec fn view(&self) -> Seq<u8> {
        Seq::new(self.n as nat, |j: int| self.buf@[self.pos + j])
    }
}

/// Every slot below `c` equals its mirror at `+ c`.
spec fn mirrored(b: Seq<u8>, c: int) -> bool {
    forall|t: int| 0 <= t < c ==> #[trigger] b[t] == b[t + c]
}

impl ByteQueue {
    pub closed spec fn wf(&self) -> bool {
        &&& self.buf@.len() == 2 * self.c
        &&& self.c <= MAX_QUEUE
        &&& self.n <= self.c
        &&& self.pos < self.c || self.pos == 0
        &&& self.n == 0 ==> self.pos == 0
        &&& mirrored(self.buf@, self.c as int)
    }

    /// The capacity `new` was given: the most bytes the queue holds.
    pub closed spec fn cap(&self) -> nat {
        self.c as nat
    }

    /// Nothing consumed from the front since the queue was made or last drained: the bytes start at slot 0.
    pub closed spec fn front_clean(&self) -> bool {
        self.pos == 0
    }

    /// The bytes the buffer asked the allocator for: `2·cap`, fixed for the queue's life.
    pub closed spec fn requested(&self) -> nat {
        self.buf@.len()
    }

    pub proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            self@.len() <= self.cap() <= MAX_QUEUE,
            self.requested() == 2 * self.cap(),
    {
    }

    /// A queue of no capacity: no allocation and nothing to pay.
    pub fn empty() -> (r: ByteQueue)
        ensures
            r.wf(),
            r@ == Seq::<u8>::empty(),
            r.cap() == 0,
            r.requested() == 0,
            r.front_clean(),
    {
        let r = ByteQueue { buf: Vec::new(), c: 0, pos: 0, n: 0 };
        assert(r@ =~= Seq::<u8>::empty());
        r
    }

    /// An empty queue of capacity `c`: `vec![0; 2c]`, one allocation and `2c` zero-filled bytes (cost `2c + 1`, ruling
    /// R8, charged at the caller, which makes it once at the size a proved bound gives).
    pub fn new(c: usize) -> (r: ByteQueue)
        requires
            c <= MAX_QUEUE,
        ensures
            r.wf(),
            r@ == Seq::<u8>::empty(),
            r.cap() == c,
            r.requested() == 2 * c,
            r.front_clean(),
    {
        let buf: Vec<u8> = vec![0u8; 2 * c];
        proof {
            assert forall|t: int| 0 <= t < 2 * c implies #[trigger] buf@[t] == 0u8 by {
                assert(cloned(0u8, buf@[t]));
            }
        }
        let r = ByteQueue { buf, c, pos: 0, n: 0 };
        assert(r@ =~= Seq::<u8>::empty());
        r
    }

    /// `new` on the budget: the allocation and its `2c` zero-filled bytes, ticked where they are written (as
    /// `CapVec::with_slots_b`: a tick beside a call of `new` leaves the fill unpaid in ctmir's `cost_rel_mir`).
    pub fn with_slots_b(c: usize, Tracked(b): Tracked<&mut Budget>) -> (r: ByteQueue)
        requires
            c <= MAX_QUEUE,
            old(b).n() >= 2 * c + 1,
        ensures
            r.wf(),
            r@ == Seq::<u8>::empty(),
            r.cap() == c,
            r.requested() == 2 * c,
            r.front_clean(),
            old(b).n() - final(b).n() == 2 * c + 1,
            final(b).asked() == old(b).asked() + 2 * c,
            forall|z: nat| z >= 1 ==> #[trigger] owed(*final(b), z) <= owed(*old(b), z),
    {
        let ghost b0 = *b;
        let m = 2 * c;
        tick(Tracked(b), 1);
        if m == 0 {
            let r = ByteQueue { buf: Vec::new(), c, pos: 0, n: 0 };
            assert(r@ =~= Seq::<u8>::empty());
            return r;
        }
        tick(Tracked(b), m as u64);
        proof {
            Budget::ask(b, m as nat);
            lemma_owed_up(b0, *b, m as nat, 1);
        }
        let buf: Vec<u8> = vec![0u8; m];
        proof {
            assert forall|t: int| 0 <= t < 2 * c implies #[trigger] buf@[t] == 0u8 by {
                assert(cloned(0u8, buf@[t]));
            }
        }
        let r = ByteQueue { buf, c, pos: 0, n: 0 };
        assert(r@ =~= Seq::<u8>::empty());
        r
    }

    pub fn len(&self) -> (r: usize)
        requires
            self.wf(),
        ensures
            r == self@.len(),
    {
        self.n
    }

    /// The capacity.
    pub fn capacity(&self) -> (r: usize)
        ensures
            r == self.cap(),
    {
        self.c
    }

    pub fn peek(&self, i: usize) -> (r: u8)
        requires
            self.wf(),
            i < self@.len(),
        ensures
            r == self@[i as int],
    {
        self.buf[self.pos + i]
    }

    pub fn as_slice(&self) -> (r: &[u8])
        requires
            self.wf(),
        ensures
            r@ == self@,
    {
        let s = vstd::slice::slice_subrange(self.buf.as_slice(), self.pos, self.pos + self.n);
        assert(s@ =~= self@);
        s
    }

    /// Writes `x` at the slot after the last byte and its mirror (two slot writes).
    fn put(&mut self, x: u8)
        requires
            old(self).wf(),
            old(self).n < old(self).c,
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.push(x),
            final(self).c == old(self).c,
            final(self).pos == old(self).pos,
            final(self).n == old(self).n + 1,
    {
        let ghost v0 = self@;
        let ghost b0 = self.buf@;
        let c = self.c;
        let t = if self.pos + self.n >= c {
            self.pos + self.n - c
        } else {
            self.pos + self.n
        };
        self.buf.set(t, x);
        self.buf.set(t + c, x);
        self.n = self.n + 1;
        proof {
            let b1 = self.buf@;
            assert(b1 == b0.update(t as int, x).update(t + c, x));
            assert forall|q: int| 0 <= q < c implies #[trigger] b1[q] == b1[q + c] by {
                assert(b0[q] == b0[q + c]);
            }
            assert forall|j: int| 0 <= j < v0.len() implies #[trigger] b1[self.pos + j] == v0[j] by {
                assert(self.pos + j != t && self.pos + j != t + c);
            }
            assert(self@ =~= v0.push(x));
        }
    }

    /// Whether `d` more bytes fit: `len + d <= cap`.
    pub fn fits(&self, d: usize) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == (self@.len() + d <= self.cap()),
    {
        d <= self.c - self.n
    }

    /// `push_slice` on the budget (9b4 spec §12 B1).
    pub fn push_slice_b(&mut self, s: &[u8], Tracked(b): Tracked<&mut Budget>) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(b).n() >= 2 * s@.len(),
        ensures
            final(b).asked() == old(b).asked(),
            forall|z: nat| #[trigger] owed(*final(b), z) <= owed(*old(b), z),
            final(self).wf(),
            final(self).cap() == old(self).cap(),
            old(self)@.len() + s@.len() <= old(self).cap() ==> final(self)@ == old(self)@ + s@ && r@ == 2 * s@.len(),
            old(self)@.len() + s@.len() > old(self).cap() ==> *final(self) == *old(self) && r@ == 0,
            r@ == old(b).n() - final(b).n(),
            old(self).front_clean() ==> final(self).front_clean(),
    {
        let ghost n0 = b.n();
        if s.len() > self.c - self.n {
            return Ghost((n0 - b.n()) as nat);
        }
        let mut i: usize = 0;
        while i < s.len()
            invariant
                forall|z: nat| #[trigger] owed(*b, z) <= owed(*old(b), z),
                b.asked() == old(b).asked(),
                self.wf(),
                self.c == old(self).c,
                self.pos == old(self).pos,
                self.n == old(self).n + i,
                old(self)@.len() + s@.len() <= self.c,
                i <= s@.len(),
                self@ == old(self)@ + s@.subrange(0, i as int),
                n0 >= 2 * s@.len(),
                b.n() + 2 * i == n0,
            decreases b.n(),
        {
            tick(Tracked(b), 2);
            self.put(s[i]);
            proof {
                assert(s@.subrange(0, i + 1) == s@.subrange(0, i as int).push(s@[i as int]));
                assert(old(self)@ + s@.subrange(0, i + 1) =~= (old(self)@ + s@.subrange(0, i as int)).push(
                    s@[i as int],
                ));
            }
            i = i + 1;
        }
        assert(s@.subrange(0, s@.len() as int) =~= s@);
        Ghost((n0 - b.n()) as nat)
    }

    /// Consumes the first `n` bytes; copies and frees nothing (cost 0). A queue left empty restarts at slot 0.
    pub fn drop_front(&mut self, n: usize) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            n <= old(self)@.len(),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.skip(n as int),
            final(self).cap() == old(self).cap(),
            r@ == 0,
            final(self)@.len() == 0 ==> final(self).front_clean(),
            n == 0 ==> *final(self) == *old(self),
    {
        let ghost v0 = self@;
        if n == 0 {
            assert(self@ =~= v0.skip(0));
            return Ghost(0);
        }
        if n == self.n {
            self.pos = 0;
            self.n = 0;
            assert(self@ =~= v0.skip(n as int));
            return Ghost(0);
        }
        let c = self.c;
        let p = if self.pos + n >= c {
            self.pos + n - c
        } else {
            self.pos + n
        };
        let ghost p0 = self.pos;
        self.pos = p;
        self.n = self.n - n;
        proof {
            assert forall|j: int| 0 <= j < self.n implies #[trigger] self.buf@[p + j] == v0[n + j] by {
                if p0 + n >= c {
                    assert(self.buf@[p + j] == self.buf@[p + j + c]);
                }
            }
            assert(self@ =~= v0.skip(n as int));
        }
        Ghost(0)
    }

    /// `drop_front` on the budget (9b4 spec §12 B1): it charges nothing.
    pub fn drop_front_b(&mut self, n: usize, Tracked(b): Tracked<&mut Budget>) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            n <= old(self)@.len(),
        ensures
            final(b).asked() == old(b).asked(),
            forall|z: nat| #[trigger] owed(*final(b), z) <= owed(*old(b), z),
            final(self).wf(),
            final(self)@ == old(self)@.skip(n as int),
            final(self).cap() == old(self).cap(),
            r@ == 0,
            r@ == old(b).n() - final(b).n(),
            final(self)@.len() == 0 ==> final(self).front_clean(),
            n == 0 ==> *final(self) == *old(self),
    {
        self.drop_front(n)
    }

    /// `take_front` on the budget (9b4 spec §12 B1): the allocation and the `n` zero-filled bytes of `out` (ruling R8)
    /// and the `n` copied.
    pub fn take_front_b(&mut self, n: usize, Tracked(b): Tracked<&mut Budget>) -> (r: (CapVec<u8>, Ghost<nat>))
        requires
            old(self).wf(),
            n <= old(self)@.len(),
            old(b).n() >= 2 * n + 1,
        ensures
            final(b).asked() == old(b).asked() + n,
            final(self).wf(),
            final(self)@ == old(self)@.skip(n as int),
            final(self).cap() == old(self).cap(),
            r.0.wf(),
            r.0@ == old(self)@.take(n as int),
            r.0.cap() == n,
            r.1@ == 2 * n + 1,
            r.1@ == old(b).n() - final(b).n(),
            final(self)@.len() == 0 ==> final(self).front_clean(),
            n == 0 ==> *final(self) == *old(self),
    {
        let ghost n0 = b.n();
        proof {
            crate::capvec::lemma_slot_bytes();
        }
        let mut out = CapVec::with_slots_b(n, Tracked(b));
        let s = vstd::slice::slice_subrange(self.as_slice(), 0, n);
        out.push_slice_b(s, Tracked(b));
        assert(out@ =~= self@.take(n as int));
        self.drop_front(n);
        (out, Ghost((n0 - b.n()) as nat))
    }

    /// The bytes by move (9b5 D4; free): nothing consumed from the front, so they are the buffer's first `len` slots,
    /// and `truncate` cuts the rest (no reallocation, no copy). The `Vec` keeps its capacity, `2·cap`.
    pub fn into_bytes(self) -> (r: (Vec<u8>, Ghost<nat>))
        requires
            self.wf(),
            self.front_clean(),
        ensures
            r.0@ == self@,
            r.1@ == 0,
    {
        let ghost v = self@;
        let ByteQueue { buf: mut out, n: len, .. } = self;
        out.truncate(len);
        assert(out@ =~= v);
        (out, Ghost(0))
    }
}

} // verus!

#[cfg(feature = "test-support")]
impl ByteQueue {
    /// Test support: the buffer's allocated capacity (`2·cap` requested).
    #[doc(hidden)]
    pub fn allocated(&self) -> usize {
        self.buf.capacity()
    }

    /// Test support: the buffer's address, which changes exactly when the queue's buffer is replaced (never, for a
    /// fixed-capacity queue).
    #[doc(hidden)]
    pub fn newest(&self) -> *const u8 {
        self.buf.as_ptr()
    }
}
