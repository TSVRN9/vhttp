//! `ByteQueue` (9b2 D4, D5): a byte queue whose readers always see one contiguous region, with a proved worst-case
//! cost per call. Bytes live in an active `CapVec` `a` from `head` on; a migration copies them, a few per push, into a
//! larger `b` (D4's copy rate 3), so no call copies the whole queue. `push_slice` (at most `7d + 4 + max(mc, 3·S)`, `S` the
//! length after the push: a new buffer's zero-fill, ruling R8; carryover sc-fill-fixed-cap) is the one writer;
//! the read side (D5) is `len`, `peek`, `as_slice` (free), `drop_front` (at most 2) and `take_front` (at most `2n + 3`);
//! `into_bytes` (9b5 D4, at most 1) moves the bytes out of a queue with nothing consumed from the front.
//! `caps` and `newest`, outside `verus!`, are unverified test-only accessors (TRUSTED.md lists them).
//!
//! D5 fixes the shape 9b5's incremental parsers take over a queue they own:
//! `step(&mut self, src: &mut ByteQueue, budget: usize) -> (Progress, Ghost<nat>)`, ensuring
//! `final(src)@ == old(src)@.skip(k)` for the `k <= budget` bytes consumed, cost at most `c · (budget + 1)`, and the
//! parser state equal to the spec's fold over the consumed prefix.
use crate::budget::{tick, Budget};
use crate::capvec::CapVec;
use vstd::prelude::*;

verus! {

/// The longest queue (D1): every capacity, `max(floor, 3·S)` <= `3·MAX_QUEUE` < 2^30, fits a 32-bit `usize`.
pub const MAX_QUEUE: usize = 0x1000_0000;

/// The smallest buffer a push allocates (D4) on a queue from `new`; `new_floor` takes its own (9b5 D4).
pub const MIN_CAP: usize = 64;

/// A migration in progress: `b` (capacity `cb`) holds a copy of `a[bs..c)`.
struct Mig {
    b: CapVec<u8>,
    cb: usize,
    bs: usize,
    c: usize,
}

pub struct ByteQueue {
    a: CapVec<u8>,
    ca: usize,
    head: usize,
    mig: Option<Mig>,
    /// The floor (9b5 D4): the smallest buffer a push allocates, `new_floor`'s argument.
    mc: usize,
    /// Only spec fns read it, which a plain `cargo build` erases.
    #[allow(dead_code)]
    pk: Ghost<nat>,
}

impl View for ByteQueue {
    type V = Seq<u8>;

    closed spec fn view(&self) -> Seq<u8> {
        self.a@.subrange(self.head as int, self.a@.len() as int)
    }
}

impl ByteQueue {
    /// D4's migrating clauses, with `C = ca`, `L_a = a.len`, `R = L_a − c`, `room = C − L_a`.
    closed spec fn mig_wf(&self, m: Mig) -> bool {
        let la = self.a@.len() as int;
        let r = la - m.c;
        let room = self.ca - la;
        &&& m.b.wf()
        &&& m.cb == m.b.cap()
        &&& m.bs <= self.head <= la
        &&& m.bs <= m.c <= la
        &&& m.b@ == self.a@.subrange(m.bs as int, m.c as int)
        &&& r <= 2 * room
        &&& 2 * (la - m.bs) + r <= m.cb
        &&& m.cb <= vstd::math::max(self.mc as int, (3 * self.pk@) as int)
    }

    pub closed spec fn wf(&self) -> bool {
        &&& self.a.wf()
        &&& self.ca == self.a.cap()
        &&& self.head <= self.a@.len()
        &&& self.a@.len() <= self.ca
        &&& self@.len() <= self.pk@ <= MAX_QUEUE
        &&& 1 <= self.mc <= MAX_QUEUE
        &&& self.ca <= vstd::math::max(self.mc as int, (3 * self.pk@) as int)
        &&& self@.len() == 0 ==> self.ca == 0 && self.mig is None && self.pk@ == 0
        &&& match self.mig {
            None => 2 * self.a@.len() <= self.ca,
            Some(m) => self.mig_wf(m),
        }
    }

    /// The floor: every buffer is at most `max(floor, 3·peak)` bytes.
    pub closed spec fn floor(&self) -> nat {
        self.mc as nat
    }

    /// Nothing consumed from the front since the queue was made or last drained (`head == 0`): the active buffer is
    /// the whole view, mid-migration too (`b` is a copy).
    pub closed spec fn front_clean(&self) -> bool {
        self.head == 0
    }

    /// The largest length plus push since the queue was last empty.
    pub closed spec fn peak(&self) -> nat {
        self.pk@
    }

    /// The bytes both buffers asked the allocator for.
    pub closed spec fn requested(&self) -> nat {
        match self.mig {
            None => self.ca as nat,
            Some(m) => (self.ca + m.cb) as nat,
        }
    }

    pub proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            self@.len() <= MAX_QUEUE,
            self@.len() <= self.peak() <= MAX_QUEUE,
            self.requested() <= 2 * vstd::math::max(self.floor() as int, (3 * self.peak()) as int),
            !self.migrating() ==> self.requested() <= vstd::math::max(self.floor() as int, (3 * self.peak()) as int),
            self@.len() == 0 ==> self.peak() == 0 && self.requested() == 0,
    {
    }

    /// A migration is in progress: two buffers.
    pub closed spec fn migrating(&self) -> bool {
        self.mig is Some
    }

    /// D4 cases 2, 3 and 4 exactly, for `L_a = la`, length `len`, `C = ca`, floor `mc`: 2 = `d`; 3 = `d + 1 + min(S,
    /// 3d)`, plus 1 for the swap when `S = len + d <= 3d`; 4 = `len + d + 2`; 3 and 4 also the new buffer's
    /// `max(mc, 3·S)` zero-filled bytes (ruling R8).
    closed spec fn idle_cost(la: nat, len: nat, ca: nat, d: nat, mc: nat) -> nat {
        let f = vstd::math::max(mc as int, (3 * (len + d)) as int) as nat;
        if la + d <= ca / 2 {
            d
        } else if d <= ca / 2 {
            if len + d <= 3 * d {
                len + 2 * d + 2 + f
            } else {
                4 * d + 1 + f
            }
        } else {
            len + d + 2 + f
        }
    }

    /// `push_slice`'s exact cost, the sum of its workers' costs on D4's path: `R + 1` for a step-1 copy that ends in a
    /// swap, then cases 2-4 with `L_a := L_a − bs`, `C := cb`; `3d + d` for one that does not.
    pub closed spec fn push_cost(&self, d: nat) -> nat {
        let la = self.a@.len();
        let m = self.mig->0;
        if d == 0 {
            0
        } else if self.mig is None {
            Self::idle_cost(la, self@.len(), self.ca as nat, d, self.mc as nat)
        } else if la - m.c <= 3 * d {
            (la - m.c) as nat + 1 + Self::idle_cost((la - m.bs) as nat, self@.len(), m.cb as nat, d, self.mc as nat)
        } else {
            4 * d
        }
    }

    /// No allocation: `CapVec::new(0)`; the floor `MIN_CAP`.
    pub fn new() -> (r: ByteQueue)
        ensures
            r.wf(),
            r@ == Seq::<u8>::empty(),
            r.peak() == 0,
            r.floor() == MIN_CAP,
            r.front_clean(),
    {
        ByteQueue::new_floor(MIN_CAP)
    }

    /// No allocation; buffers at least `mc` bytes (9b5 D4: the parsers pass 1).
    pub fn new_floor(mc: usize) -> (r: ByteQueue)
        requires
            1 <= mc <= MAX_QUEUE,
        ensures
            r.wf(),
            r@ == Seq::<u8>::empty(),
            r.peak() == 0,
            r.floor() == mc,
            r.front_clean(),
    {
        let r = ByteQueue { a: CapVec::new(0), ca: 0, head: 0, mig: None, mc, pk: Ghost(0) };
        assert(r@ =~= Seq::<u8>::empty());
        r
    }

    pub fn len(&self) -> (r: usize)
        requires
            self.wf(),
        ensures
            r == self@.len(),
    {
        self.a.len() - self.head
    }

    pub fn peek(&self, i: usize) -> (r: u8)
        requires
            self.wf(),
            i < self@.len(),
        ensures
            r == self@[i as int],
    {
        *self.a.index(self.head + i)
    }

    pub fn as_slice(&self) -> (r: &[u8])
        requires
            self.wf(),
        ensures
            r@ == self@,
    {
        vstd::slice::slice_subrange(self.a.as_slice(), self.head, self.a.len())
    }

    /// Advances `head` by `n` (`n > 0`); a queue left empty drops both buffers (two frees, cost 2).
    fn q_advance(&mut self, n: usize, Tracked(b): Tracked<&mut Budget>) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            0 < n <= old(self)@.len(),
            old(b).n() >= 2,
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.skip(n as int),
            final(self)@.len() > 0 ==> final(self).peak() == old(self).peak(),
            final(self).floor() == old(self).floor(),
            r@ <= 2,
            r@ == old(b).n() - final(b).n(),
            r@ == if final(self)@.len() == 0 { 2nat } else { 0nat },
    {
        let ghost n0 = b.n();
        let ghost v0 = self@;
        self.head = self.head + n;
        if self.head == self.a.len() {
            tick(Tracked(b), 2);
            self.a = CapVec::new(0);
            self.ca = 0;
            self.head = 0;
            self.mig = None;
            self.pk = Ghost(0);
            assert(self@.len() == 0);
            assert(self@ =~= v0.skip(n as int));
            Ghost((n0 - b.n()) as nat)
        } else {
            assert(self@ =~= v0.skip(n as int));
            assert(self@.len() > 0);
            Ghost((n0 - b.n()) as nat)
        }
    }

    /// Copies the first `n` bytes into an exact `CapVec` (one allocation, `n` pushes) and consumes them.
    pub fn take_front(&mut self, n: usize) -> (r: (CapVec<u8>, Ghost<nat>))
        requires
            old(self).wf(),
            n <= old(self)@.len(),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.skip(n as int),
            r.0.wf(),
            r.0@ == old(self)@.take(n as int),
            r.0.cap() == n,
            r.1@ <= 2 * n + 3,
            final(self)@.len() > 0 ==> final(self).peak() == old(self).peak(),
            final(self).floor() == old(self).floor(),
            n == 0 ==> *final(self) == *old(self),
    {
        let tracked mut b = crate::budget::mint_transit((2 * n + 3) as nat);
        self.take_front_b(n, Tracked(&mut b))
    }

    /// `take_front` on the budget (9b4 spec §12 B1): the allocation and the `n` zero-filled bytes of `out` (ruling R8),
    /// the `n` copied, and the frees if the queue empties.
    pub fn take_front_b(&mut self, n: usize, Tracked(b): Tracked<&mut Budget>) -> (r: (CapVec<u8>, Ghost<nat>))
        requires
            old(self).wf(),
            n <= old(self)@.len(),
            old(b).n() >= 2 * n + 3,
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.skip(n as int),
            r.0.wf(),
            r.0@ == old(self)@.take(n as int),
            r.0.cap() == n,
            r.1@ <= 2 * n + 3,
            r.1@ == old(b).n() - final(b).n(),
            old(b).n() - final(b).n() <= 2 * n + 3,
            r.1@ == 2 * n + 1 + (if n > 0 && final(self)@.len() == 0 { 2nat } else { 0nat }),
            final(self)@.len() > 0 ==> final(self).peak() == old(self).peak(),
            final(self).floor() == old(self).floor(),
            n == 0 ==> *final(self) == *old(self),
    {
        let ghost n0 = b.n();
        tick(Tracked(b), n as u64 + 1);
        let mut out = CapVec::new(n);
        if n == 0 {
            assert(out@ =~= self@.take(0));
            assert(self@ =~= self@.skip(0));
            return (out, Ghost((n0 - b.n()) as nat));
        }
        let s = vstd::slice::slice_subrange(self.a.as_slice(), self.head, self.head + n);
        out.push_slice_b(s, Tracked(b));
        assert(out@ =~= self@.take(n as int));
        self.q_advance(n, Tracked(b));
        (out, Ghost((n0 - b.n()) as nat))
    }

    /// The structure `mig_step` copies under: `b == a[bs..c)` and room in `b` for the rest of `a`.
    closed spec fn copy_ok(&self) -> bool {
        let m = self.mig->0;
        &&& self.mig is Some
        &&& self.a.wf()
        &&& m.b.wf()
        &&& m.cb == m.b.cap()
        &&& m.bs <= m.c <= self.a@.len()
        &&& m.b@ == self.a@.subrange(m.bs as int, m.c as int)
        &&& self.a@.len() - m.bs <= m.cb
    }

    /// Appends `s` to `a` below `ca` and raises the peak to the new length (cost `d`).
    fn q_append(&mut self, s: &[u8], Tracked(b): Tracked<&mut Budget>) -> (r: Ghost<nat>)
        requires
            old(b).n() >= s@.len(),
            old(self).a.wf(),
            old(self).ca == old(self).a.cap(),
            old(self).head <= old(self).a@.len(),
            old(self).a@.len() + s@.len() <= old(self).ca,
        ensures
            final(self).a.wf(),
            final(self).a.cap() == old(self).a.cap(),
            final(self).a@ == old(self).a@ + s@,
            final(self)@ == old(self)@ + s@,
            final(self).ca == old(self).ca,
            final(self).head == old(self).head,
            final(self).mig == old(self).mig,
            final(self).mc == old(self).mc,
            final(self).pk@ == vstd::math::max(old(self).pk@ as int, (old(self)@.len() + s@.len()) as int),
            r@ == s@.len(),
            r@ == old(b).n() - final(b).n(),
    {
        let ghost p = vstd::math::max(self.pk@ as int, (self@.len() + s@.len()) as int) as nat;
        self.pk = Ghost(p);
        let r = self.a.push_slice_b(s, Tracked(b));
        assert(self@ =~= old(self)@ + s@);
        r
    }

    /// Starts a migration from `head` into `CapVec::new(max(mc, 3·sz))` (cost `1 + max(mc, 3·sz)`: the allocation and
    /// its zero-fill, ruling R8; state-sized, carryover sc-fill-fixed-cap).
    fn mig_start(&mut self, sz: usize, Tracked(b): Tracked<&mut Budget>) -> (r: Ghost<nat>)
        requires
            old(b).n() >= 1 + vstd::math::max(old(self).mc as int, 3 * sz),
            old(self).mig is None,
            sz <= MAX_QUEUE,
            old(self).mc <= MAX_QUEUE,
        ensures
            final(self).a == old(self).a,
            final(self).ca == old(self).ca,
            final(self).head == old(self).head,
            final(self).pk == old(self).pk,
            final(self).mc == old(self).mc,
            final(self).mig is Some,
            final(self).mig->0.b.wf(),
            final(self).mig->0.b@ == Seq::<u8>::empty(),
            final(self).mig->0.cb == final(self).mig->0.b.cap(),
            final(self).mig->0.cb == vstd::math::max(old(self).mc as int, 3 * sz),
            final(self).mig->0.bs == old(self).head,
            final(self).mig->0.c == old(self).head,
            r@ == 1 + vstd::math::max(old(self).mc as int, 3 * sz),
            r@ == old(b).n() - final(b).n(),
    {
        let ghost n0 = b.n();
        let cb = if 3 * sz < self.mc {
            self.mc
        } else {
            3 * sz
        };
        tick(Tracked(b), cb as u64 + 1);
        self.mig = Some(Mig { b: CapVec::new(cb), cb, bs: self.head, c: self.head });
        Ghost((n0 - b.n()) as nat)
    }

    /// Copies `min(R, k)` bytes of `a[c..]` into `b` (cost: that many).
    fn mig_step(&mut self, k: usize, Tracked(b): Tracked<&mut Budget>) -> (r: Ghost<nat>)
        requires
            old(b).n() >= k,
            old(self).copy_ok(),
        ensures
            final(self).copy_ok(),
            final(self).a == old(self).a,
            final(self).ca == old(self).ca,
            final(self).head == old(self).head,
            final(self).pk == old(self).pk,
            final(self).mc == old(self).mc,
            final(self).mig->0.cb == old(self).mig->0.cb,
            final(self).mig->0.bs == old(self).mig->0.bs,
            final(self).mig->0.c == old(self).mig->0.c + r@,
            r@ == vstd::math::min(old(self).a@.len() - old(self).mig->0.c, k as int),
            r@ == old(b).n() - final(b).n(),
    {
        let ghost n0 = b.n();
        let mut m = match self.mig.take() {
            Some(m) => m,
            None => return Ghost((n0 - b.n()) as nat),
        };
        let rest = self.a.len() - m.c;
        let j = if rest < k {
            rest
        } else {
            k
        };
        m.b.push_slice_b(vstd::slice::slice_subrange(self.a.as_slice(), m.c, m.c + j), Tracked(b));
        m.c = m.c + j;
        assert(m.b@ =~= self.a@.subrange(m.bs as int, m.c as int));
        self.mig = Some(m);
        Ghost((n0 - b.n()) as nat)
    }

    /// Whether the migration has copied all of `a`.
    fn copied(&self) -> (r: bool)
        ensures
            r == (self.mig is Some && self.mig->0.c == self.a@.len()),
    {
        match &self.mig {
            Some(m) => m.c == self.a.len(),
            None => false,
        }
    }

    /// `a := b` (the old `a` freed), `ca := cb`, `head −= bs`: `b` holds `a[bs..L_a)` (cost 1: the free).
    fn mig_swap(&mut self, Tracked(b): Tracked<&mut Budget>) -> (r: Ghost<nat>)
        requires
            old(b).n() >= 1,
            old(self).wf(),
            old(self).mig is Some,
            old(self).mig->0.c == old(self).a@.len(),
        ensures
            final(self).wf(),
            final(self).mig is None,
            final(self)@ == old(self)@,
            final(self).ca == old(self).mig->0.cb,
            final(self).a@.len() == old(self).a@.len() - old(self).mig->0.bs,
            final(self).pk == old(self).pk,
            final(self).mc == old(self).mc,
            final(self).head == old(self).head - old(self).mig->0.bs,
            r@ == 1,
            r@ == old(b).n() - final(b).n(),
    {
        let ghost n0 = b.n();
        let ghost v0 = self@;
        tick(Tracked(b), 1);
        let m = match self.mig.take() {
            Some(m) => m,
            None => return Ghost((n0 - b.n()) as nat),
        };
        self.a = m.b;
        self.ca = m.cb;
        self.head = self.head - m.bs;
        assert(self@ =~= v0);
        Ghost((n0 - b.n()) as nat)
    }

    /// D4 case 4: a fresh `CapVec` of `max(mc, 3·S)` gets the live bytes, then `s`; the old `a` is freed (cost:
    /// the bytes copied, the allocation, its `max(mc, 3·S)` zero-filled bytes (ruling R8; state-sized, carryover
    /// sc-fill-fixed-cap) and the free).
    fn q_rebuild(&mut self, s: &[u8], Tracked(b): Tracked<&mut Budget>) -> (r: Ghost<nat>)
        requires
            old(b).n() >= old(self)@.len() + s@.len() + 2 + vstd::math::max(
                old(self).mc as int,
                (3 * (old(self)@.len() + s@.len())) as int,
            ),
            old(self).wf(),
            old(self).mig is None,
            0 < s@.len(),
            old(self)@.len() + s@.len() <= MAX_QUEUE,
        ensures
            final(self).wf(),
            final(self).mig is None,
            final(self)@ == old(self)@ + s@,
            final(self).pk@ == vstd::math::max(old(self).pk@ as int, (old(self)@.len() + s@.len()) as int),
            final(self).mc == old(self).mc,
            final(self).head == 0,
            r@ == old(self)@.len() + s@.len() + 2 + vstd::math::max(
                old(self).mc as int,
                (3 * (old(self)@.len() + s@.len())) as int,
            ),
            r@ == old(b).n() - final(b).n(),
    {
        let ghost n0 = b.n();
        let sz = self.a.len() - self.head + s.len();
        let c = if 3 * sz < self.mc {
            self.mc
        } else {
            3 * sz
        };
        assert(c == vstd::math::max(self.mc as int, (3 * (self@.len() + s@.len())) as int));
        tick(Tracked(b), c as u64 + 2);
        let mut nb = CapVec::new(c);
        nb.push_slice_b(vstd::slice::slice_subrange(self.a.as_slice(), self.head, self.a.len()), Tracked(b));
        nb.push_slice_b(s, Tracked(b));
        let ghost p = vstd::math::max(self.pk@ as int, sz as int) as nat;
        self.a = nb;
        self.ca = c;
        self.head = 0;
        self.pk = Ghost(p);
        assert(self@ =~= old(self)@ + s@);
        Ghost((n0 - b.n()) as nat)
    }

    /// D4 case 2 (`L_a + d <= C/2`): append in place (cost `d`).
    fn push_c2(&mut self, s: &[u8], Tracked(b): Tracked<&mut Budget>) -> (r: Ghost<nat>)
        requires
            old(b).n() >= s@.len(),
            old(self).wf(),
            old(self).mig is None,
            0 < s@.len(),
            old(self)@.len() + s@.len() <= MAX_QUEUE,
            old(self).a@.len() + s@.len() <= old(self).ca / 2,
        ensures
            final(self).wf(),
            final(self)@ == old(self)@ + s@,
            final(self).pk@ == vstd::math::max(old(self).pk@ as int, (old(self)@.len() + s@.len()) as int),
            r@ == s@.len(),
            r@ == old(b).n() - final(b).n(),
            final(self).mc == old(self).mc,
            final(self).head == old(self).head,
    {
        self.q_append(s, Tracked(b))
    }

    /// D4 case 3 (`d <= C/2 < L_a + d`): append, start a migration of the `S` live bytes, copy `3d` of them; swap if
    /// that copied them all (cost at most `4d + 2 + max(mc, 3·S)`).
    fn push_c3(&mut self, s: &[u8], Tracked(b): Tracked<&mut Budget>) -> (r: Ghost<nat>)
        requires
            old(b).n() >= 4 * s@.len() + 2 + vstd::math::max(old(self).mc as int, (3 * (old(self)@.len() + s@.len())) as int),
            old(self).wf(),
            old(self).mig is None,
            0 < s@.len() <= old(self).ca / 2 < old(self).a@.len() + s@.len(),
            old(self)@.len() + s@.len() <= MAX_QUEUE,
        ensures
            final(self).wf(),
            final(self)@ == old(self)@ + s@,
            final(self).pk@ == vstd::math::max(old(self).pk@ as int, (old(self)@.len() + s@.len()) as int),
            r@ == Self::idle_cost(old(self).a@.len(), old(self)@.len(), old(self).ca as nat, s@.len(), old(self).mc as nat),
            r@ <= 4 * s@.len() + 2 + vstd::math::max(old(self).mc as int, (3 * (old(self)@.len() + s@.len())) as int),
            r@ == old(b).n() - final(b).n(),
            final(self).mc == old(self).mc,
            old(self).head == 0 ==> final(self).head == 0,
    {
        let ghost n0 = b.n();
        self.c3_begin(s, Tracked(b));
        if self.copied() {
            self.mig_swap(Tracked(b));
            return Ghost((n0 - b.n()) as nat);
        }
        Ghost((n0 - b.n()) as nat)
    }

    /// `push_c3` up to the swap: append, start a migration of the `S` live bytes, copy `3d` of them (cost
    /// `d + 1 + max(mc, 3·S) + min(S, 3d)`).
    fn c3_begin(&mut self, s: &[u8], Tracked(b): Tracked<&mut Budget>) -> (r: Ghost<nat>)
        requires
            old(b).n() >= 4 * s@.len() + 1 + vstd::math::max(old(self).mc as int, (3 * (old(self)@.len() + s@.len())) as int),
            old(self).wf(),
            old(self).mig is None,
            0 < s@.len() <= old(self).ca / 2 < old(self).a@.len() + s@.len(),
            old(self)@.len() + s@.len() <= MAX_QUEUE,
        ensures
            final(self).wf(),
            final(self)@ == old(self)@ + s@,
            final(self).pk@ == vstd::math::max(old(self).pk@ as int, (old(self)@.len() + s@.len()) as int),
            final(self).mig is Some,
            final(self).a@.len() == old(self).a@.len() + s@.len(),
            final(self).head == old(self).head,
            final(self).mig->0.bs == old(self).head,
            final(self).mig->0.c == old(self).head + vstd::math::min(
                (old(self)@.len() + s@.len()) as int,
                (3 * s@.len()) as int,
            ),
            final(self).mc == old(self).mc,
            r@ == s@.len() + 1 + vstd::math::max(old(self).mc as int, (3 * (old(self)@.len() + s@.len())) as int) + vstd::math::min(
                (old(self)@.len() + s@.len()) as int,
                (3 * s@.len()) as int,
            ),
            r@ == old(b).n() - final(b).n(),
    {
        let ghost n0 = b.n();
        let d = s.len();
        self.q_append(s, Tracked(b));
        let sz = self.a.len() - self.head;
        self.mig_start(sz, Tracked(b));
        assert(self.mig->0.b@ =~= self.a@.subrange(self.head as int, self.head as int));
        self.mig_step(3 * d, Tracked(b));
        Ghost((n0 - b.n()) as nat)
    }

    /// D4 cases 2, 3 and 4 (not migrating; cost at most `4d + 2 + max(mc, 3·S)`).
    #[verifier::spinoff_prover]
    fn push_idle(&mut self, s: &[u8], Tracked(b): Tracked<&mut Budget>) -> (r: Ghost<nat>)
        requires
            old(b).n() >= 4 * s@.len() + 2 + vstd::math::max(old(self).mc as int, (3 * (old(self)@.len() + s@.len())) as int),
            old(self).wf(),
            old(self).mig is None,
            0 < s@.len(),
            old(self)@.len() + s@.len() <= MAX_QUEUE,
        ensures
            final(self).wf(),
            final(self)@ == old(self)@ + s@,
            final(self).pk@ == vstd::math::max(old(self).pk@ as int, (old(self)@.len() + s@.len()) as int),
            r@ == Self::idle_cost(old(self).a@.len(), old(self)@.len(), old(self).ca as nat, s@.len(), old(self).mc as nat),
            r@ <= 4 * s@.len() + 2 + vstd::math::max(old(self).mc as int, (3 * (old(self)@.len() + s@.len())) as int),
            r@ == old(b).n() - final(b).n(),
            final(self).mc == old(self).mc,
            old(self).head == 0 ==> final(self).head == 0,
    {
        if self.a.len() + s.len() <= self.ca / 2 {
            self.push_c2(s, Tracked(b))
        } else if s.len() <= self.ca / 2 {
            self.push_c3(s, Tracked(b))
        } else {
            self.q_rebuild(s, Tracked(b))
        }
    }

    /// D4 case 1 (migrating): copy `3d` more; if that finishes the copy, swap and leave `s` to the caller (cost at
    /// most `3d + 1`), else append `s` to `a` (cost at most `4d`).
    #[verifier::spinoff_prover]
    fn push_mig(&mut self, s: &[u8], Tracked(b): Tracked<&mut Budget>) -> (r: Ghost<nat>)
        requires
            old(b).n() >= 4 * s@.len(),
            old(self).wf(),
            old(self).mig is Some,
            0 < s@.len(),
            old(self)@.len() + s@.len() <= MAX_QUEUE,
        ensures
            final(self).wf(),
            final(self).mig is None ==> final(self)@ == old(self)@ && final(self).pk == old(self).pk && r@ <= 3
                * s@.len() + 1,
            final(self).mig is Some ==> final(self)@ == old(self)@ + s@ && final(self).pk@ == vstd::math::max(
                old(self).pk@ as int,
                (old(self)@.len() + s@.len()) as int,
            ) && r@ == 4 * s@.len(),
            final(self).mig is None <==> old(self).a@.len() - old(self).mig->0.c <= 3 * s@.len(),
            final(self).mig is None ==> r@ == old(self).a@.len() - old(self).mig->0.c + 1,
            final(self).mig is None ==> final(self).a@.len() == old(self).a@.len() - old(self).mig->0.bs
                && final(self).ca == old(self).mig->0.cb,
            r@ == old(b).n() - final(b).n(),
            final(self).mc == old(self).mc,
            old(self).head == 0 ==> final(self).head == 0,
    {
        let ghost n0 = b.n();
        self.mig_step(3 * s.len(), Tracked(b));
        if self.copied() {
            self.mig_swap(Tracked(b));
            return Ghost((n0 - b.n()) as nat);
        }
        self.mig_append(s, Tracked(b));
        Ghost((n0 - b.n()) as nat)
    }

    /// `push_mig`'s append while the copy goes on: `s` onto `a`, within the room the step left (cost `d`).
    fn mig_append(&mut self, s: &[u8], Tracked(b): Tracked<&mut Budget>) -> (r: Ghost<nat>)
        requires
            old(b).n() >= s@.len(),
            old(self).wf(),
            old(self).mig is Some,
            old(self)@.len() + s@.len() <= MAX_QUEUE,
            old(self).a@.len() + s@.len() - old(self).mig->0.c <= 2 * (old(self).ca - old(self).a@.len() - s@.len()),
            2 * (old(self).a@.len() + s@.len() - old(self).mig->0.bs) + (old(self).a@.len() + s@.len()
                - old(self).mig->0.c) <= old(self).mig->0.cb,
        ensures
            final(self).wf(),
            final(self)@ == old(self)@ + s@,
            final(self).pk@ == vstd::math::max(old(self).pk@ as int, (old(self)@.len() + s@.len()) as int),
            final(self).mig == old(self).mig,
            final(self).head == old(self).head,
            final(self).mc == old(self).mc,
            r@ == s@.len(),
            r@ == old(b).n() - final(b).n(),
    {
        let ghost a1 = self.a@;
        let r = self.q_append(s, Tracked(b));
        assert(self.a@.subrange(self.mig->0.bs as int, self.mig->0.c as int) =~= a1.subrange(
            self.mig->0.bs as int,
            self.mig->0.c as int,
        ));
        r
    }

    /// Appends `s` (D4): a no-op for empty `s`; else case 1 while migrating, then, if it swapped, cases 2-4 with
    /// `C := cb`. At most `7d + 4 + max(mc, 3·S)` (case 1 then 3; the one new buffer's zero-fill, ruling R8, is
    /// state-sized: carryover sc-fill-fixed-cap); at most two buffers of `max(mc, 3·S)` each.
    pub fn push_slice(&mut self, s: &[u8]) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(self)@.len() + s@.len() <= MAX_QUEUE,
        ensures
            final(self).wf(),
            final(self)@ == old(self)@ + s@,
            r@ == old(self).push_cost(s@.len()),
            r@ <= 7 * s@.len() + 4 + vstd::math::max(old(self).floor() as int, (3 * (old(self)@.len() + s@.len())) as int),
            final(self).peak() == vstd::math::max(old(self).peak() as int, (old(self)@.len() + s@.len()) as int),
            final(self).requested() <= 2 * vstd::math::max(final(self).floor() as int, (3 * final(self).peak()) as int),
            final(self).floor() == old(self).floor(),
            old(self).front_clean() ==> final(self).front_clean(),
            s@.len() == 0 ==> *final(self) == *old(self) && r@ == 0,
    {
        let tracked mut b = crate::budget::mint_transit((7 * s@.len() + 4 + vstd::math::max(
            self.floor() as int,
            (3 * (self@.len() + s@.len())) as int,
        )) as nat);
        self.push_slice_b(s, Tracked(&mut b))
    }

    /// `push_slice` on the budget (9b4 spec §12 B1).
    pub fn push_slice_b(&mut self, s: &[u8], Tracked(b): Tracked<&mut Budget>) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(self)@.len() + s@.len() <= MAX_QUEUE,
            old(b).n() >= 7 * s@.len() + 4 + vstd::math::max(old(self).floor() as int, (3 * (old(self)@.len() + s@.len())) as int),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@ + s@,
            r@ == old(self).push_cost(s@.len()),
            r@ <= 7 * s@.len() + 4 + vstd::math::max(old(self).floor() as int, (3 * (old(self)@.len() + s@.len())) as int),
            r@ == old(b).n() - final(b).n(),
            old(b).n() - final(b).n() <= 7 * s@.len() + 4 + vstd::math::max(old(self).floor() as int, (3 * (old(self)@.len() + s@.len())) as int),
            final(self).peak() == vstd::math::max(old(self).peak() as int, (old(self)@.len() + s@.len()) as int),
            final(self).requested() <= 2 * vstd::math::max(final(self).floor() as int, (3 * final(self).peak()) as int),
            final(self).floor() == old(self).floor(),
            old(self).front_clean() ==> final(self).front_clean(),
            s@.len() == 0 ==> *final(self) == *old(self) && r@ == 0,
    {
        self.push_slice_core(s, Tracked(b))
    }

    /// `push_slice_b`'s body without its cost-contract clause, which costs the solver more here than in a wrapper.
    #[verifier::spinoff_prover]
    fn push_slice_core(&mut self, s: &[u8], Tracked(b): Tracked<&mut Budget>) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(self)@.len() + s@.len() <= MAX_QUEUE,
            old(b).n() >= 7 * s@.len() + 4 + vstd::math::max(old(self).mc as int, (3 * (old(self)@.len() + s@.len())) as int),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@ + s@,
            r@ == old(self).push_cost(s@.len()),
            r@ <= 7 * s@.len() + 4 + vstd::math::max(old(self).mc as int, (3 * (old(self)@.len() + s@.len())) as int),
            r@ == old(b).n() - final(b).n(),
            final(self).peak() == vstd::math::max(old(self).peak() as int, (old(self)@.len() + s@.len()) as int),
            final(self).requested() <= 2 * vstd::math::max(final(self).floor() as int, (3 * final(self).peak()) as int),
            final(self).floor() == old(self).floor(),
            old(self).front_clean() ==> final(self).front_clean(),
            s@.len() == 0 ==> *final(self) == *old(self) && r@ == 0,
    {
        let ghost n0 = b.n();
        if s.len() == 0 {
            assert(self@ + s@ =~= self@);
            return Ghost((n0 - b.n()) as nat);
        }
        if self.mig.is_some() {
            self.push_mig(s, Tracked(b));
            if self.mig.is_some() {
                proof {
                    self.lemma_wf();
                }
                return Ghost((n0 - b.n()) as nat);
            }
            self.push_idle(s, Tracked(b));
            proof {
                self.lemma_wf();
            }
            return Ghost((n0 - b.n()) as nat);
        }
        self.push_idle(s, Tracked(b));
        proof {
            self.lemma_wf();
        }
        Ghost((n0 - b.n()) as nat)
    }

    /// Consumes the first `n` bytes; copies nothing.
    pub fn drop_front(&mut self, n: usize) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            n <= old(self)@.len(),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.skip(n as int),
            r@ <= 2,
            final(self)@.len() > 0 ==> final(self).peak() == old(self).peak(),
            final(self).floor() == old(self).floor(),
            n == 0 ==> *final(self) == *old(self),
    {
        let tracked mut b = crate::budget::mint_transit(2);
        self.drop_front_b(n, Tracked(&mut b))
    }

    /// `drop_front` on the budget (9b4 spec §12 B1).
    pub fn drop_front_b(&mut self, n: usize, Tracked(b): Tracked<&mut Budget>) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            n <= old(self)@.len(),
            old(b).n() >= 2,
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.skip(n as int),
            r@ <= 2,
            r@ == old(b).n() - final(b).n(),
            r@ == if n > 0 && final(self)@.len() == 0 { 2nat } else { 0nat },
            old(b).n() - final(b).n() <= 2,
            final(self)@.len() > 0 ==> final(self).peak() == old(self).peak(),
            final(self).floor() == old(self).floor(),
            n == 0 ==> *final(self) == *old(self),
    {
        let ghost n0 = b.n();
        if n == 0 {
            assert(self@ =~= self@.skip(0));
            return Ghost((n0 - b.n()) as nat);
        }
        self.q_advance(n, Tracked(b));
        Ghost((n0 - b.n()) as nat)
    }

    /// The bytes by move (9b5 D4: O(1)): the active buffer is the whole view when nothing was consumed from the front,
    /// a migration's copy `b` is freed (cost 1, its free). The `Vec` keeps its capacity, at most `max(floor, 3·peak)`.
    /// Not `into_vec`: tools/cost_charge.py matches cost fns by name, and `CapVec::into_vec` returns no cost.
    pub fn into_bytes(self) -> (r: (Vec<u8>, Ghost<nat>))
        requires
            self.wf(),
            self.front_clean(),
        ensures
            r.0@ == self@,
            r.1@ <= 1,
    {
        let ghost mut work: nat = 0;
        let ByteQueue { a: act, mig: m, .. } = self;
        if m.is_some() {
            proof {
                work = work + 1;
            }
        }
        assert(act@.subrange(0, act@.len() as int) =~= act@);
        (act.into_vec(), Ghost(work))
    }
}

} // verus!

#[cfg(feature = "test-support")]
impl ByteQueue {
    /// Test support: `(ca, cb)`, `cb` 0 when not migrating.
    #[doc(hidden)]
    pub fn caps(&self) -> (usize, usize) {
        (self.ca, self.mig.as_ref().map_or(0, |m| m.cb))
    }

    /// Test support: the address of the newest buffer (`b` while migrating, else `a`), which changes exactly when a
    /// push allocates a buffer (a swap moves `b`, still the newest, into `a`).
    #[doc(hidden)]
    pub fn newest(&self) -> *const u8 {
        self.mig.as_ref().map_or(self.a.as_slice(), |m| m.b.as_slice()).as_ptr()
    }
}
