//! `CapVec<T>`: a fixed-length buffer (`buf.len() == cap`, made once by `vec![blank; cap]`, never pushed, never grown)
//! and the count `len` of its filled prefix. A push is a slot write plus the counter, so no `Vec::push` is reachable
//! and nothing relies on std's "a push below capacity never reallocates". `Elem` picks the slot type: a `Plain` type
//! (u8, bool, u64; h3's `FieldLine`, quic's `Frame` and `PlainPacket`) is its own slot, so `CapVec<u8>`'s bytes are a `Vec<u8>` and `as_slice`/`into_vec` copy nothing;
//! any other type opts in with `SlotType` and sits in a `Slot<T>`. Making any `CapVec` writes every slot (a `Plain` one
//! zero-fills: cost `cap`, ruling R8, charged at the callers) and dropping a slot-type one visits every slot: O(cap).
#[cfg(verus_keep_ghost)]
use crate::budget::{lemma_owed_up, owed};
use crate::budget::{flat, tick, unpaid, Budget};
use core::mem::ManuallyDrop;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::manually_drop::*;

verus! {

/// The bytes of one slot of a `CapVec<T>`, as rustc lays it out.
pub open spec fn slot_bytes<T: Elem>() -> nat {
    vstd::layout::size_of::<T::S>()
}

/// How a `CapVec` holds a `T`: `get(s)` is the value slot `s` holds, `vacant(s)` says it owns no `T`.
pub trait Elem: Sized {
    type S: Clone;

    /// What dropping a buffer of these does: nothing when `Self` owns nothing, else `budget::unpaid`.
    fn dropped()
        opens_invariants none
        no_unwind
    ;

    spec fn get(s: Self::S) -> Option<Self>;

    spec fn vacant(s: Self::S) -> bool;

    /// The slot `vec![blank(); c]` fills the buffer with.
    fn blank() -> (s: Self::S)
        ensures
            Self::vacant(s),
    ;

    /// A clone of a vacant slot is vacant (what `vec![blank(); c]` makes).
    proof fn lemma_cloned(a: Self::S, b: Self::S)
        requires
            Self::vacant(a),
            cloned(a, b),
        ensures
            Self::vacant(b),
    ;

    fn put(x: Self) -> (s: Self::S)
        ensures
            Self::get(s) == Some(x),
    ;

    fn peek(s: &Self::S) -> (r: &Self)
        requires
            Self::get(*s) is Some,
        ensures
            Some(*r) == Self::get(*s),
    ;

    /// Moves the value out of `s`, leaving a vacant slot.
    fn take(s: &mut Self::S) -> (r: Self)
        requires
            Self::get(*old(s)) is Some,
        ensures
            Some(r) == Self::get(*old(s)),
            Self::vacant(*final(s)),
    ;
}

/// A type that is its own slot: its buffer is a `Vec<Self>`, so a slice and a `Vec` come out of it without copying.
pub trait Plain: Elem<S = Self> {
    proof fn lemma_get(s: Self)
        ensures
            Self::get(s) == Some(s),
    ;
}

impl Elem for u8 {
    type S = u8;

    fn dropped() {
        flat::<u8>()
    }

    open spec fn get(s: u8) -> Option<u8> {
        Some(s)
    }

    open spec fn vacant(s: u8) -> bool {
        true
    }

    fn blank() -> (s: u8) {
        0
    }

    proof fn lemma_cloned(a: u8, b: u8) {
    }

    fn put(x: u8) -> (s: u8) {
        x
    }

    fn peek(s: &u8) -> (r: &u8) {
        s
    }

    fn take(s: &mut u8) -> (r: u8) {
        *s
    }
}

impl Plain for u8 {
    proof fn lemma_get(s: u8) {
    }
}

impl Elem for bool {
    type S = bool;

    fn dropped() {
        flat::<bool>()
    }

    open spec fn get(s: bool) -> Option<bool> {
        Some(s)
    }

    open spec fn vacant(s: bool) -> bool {
        true
    }

    fn blank() -> (s: bool) {
        false
    }

    proof fn lemma_cloned(a: bool, b: bool) {
    }

    fn put(x: bool) -> (s: bool) {
        x
    }

    fn peek(s: &bool) -> (r: &bool) {
        s
    }

    fn take(s: &mut bool) -> (r: bool) {
        *s
    }
}

impl Plain for bool {
    proof fn lemma_get(s: bool) {
    }
}

impl Elem for u64 {
    type S = u64;

    fn dropped() {
        flat::<u64>()
    }

    open spec fn get(s: u64) -> Option<u64> {
        Some(s)
    }

    open spec fn vacant(s: u64) -> bool {
        true
    }

    fn blank() -> (s: u64) {
        0
    }

    proof fn lemma_cloned(a: u64, b: u64) {
    }

    fn put(x: u64) -> (s: u64) {
        x
    }

    fn peek(s: &u64) -> (r: &u64) {
        s
    }

    fn take(s: &mut u64) -> (r: u64) {
        *s
    }
}

impl Plain for u64 {
    proof fn lemma_get(s: u64) {
    }
}

/// A slot for a type that is not its own slot. Its `clone` is the vacant slot: `vec![Slot(None); c]` needs a `Clone`,
/// and it is only ever called on the vacant slot. The value is in a `ManuallyDrop`, so a slot has no drop glue and a
/// buffer of slots is dropped by one free, whatever its length; the only way to a held value's own drop is out of the slot
/// (`Elem::take`), which `CapVec::free` does one by one, a tick for each. A buffer of owned
/// values that is dropped instead runs `budget::unpaid`, which `cost_ctl` refuses.
pub struct Slot<T>(pub ManuallyDrop<Option<T>>);

impl<T> Slot<T> {
    /// The value it holds.
    pub open spec fn val(self) -> Option<T> {
        self.0@
    }

    pub fn of(x: Option<T>) -> (r: Self)
        ensures
            r.val() == x,
    {
        Slot(ManuallyDrop::new(x))
    }

    pub fn get(&self) -> (r: &Option<T>)
        ensures
            *r == self.val(),
    {
        &*self.0
    }

    /// The value out, a vacant slot in its place.
    pub fn out(&mut self) -> (r: Option<T>)
        ensures
            r == old(self).val(),
            final(self).val() is None,
    {
        let mut v = ManuallyDrop::new(None);
        core::mem::swap(&mut self.0, &mut v);
        ManuallyDrop::into_inner(v)
    }
}

impl<T> Clone for Slot<T> {
    fn clone(&self) -> (r: Self)
        ensures
            r.val() is None,
    {
        Slot::of(None)
    }
}

/// A type held in a `Slot` (any type that is not `Plain`); each opts in with an empty impl.
pub trait SlotType: Sized {
    /// `Elem::dropped`: `flat::<Self>()` for a `Copy` type, else `unpaid()`.
    fn dropped()
        opens_invariants none
        no_unwind
    ;
}

impl<T: SlotType> Elem for T {
    type S = Slot<T>;

    fn dropped() {
        <T as SlotType>::dropped()
    }

    open spec fn get(s: Slot<T>) -> Option<T> {
        s.val()
    }

    open spec fn vacant(s: Slot<T>) -> bool {
        s.val() is None
    }

    fn blank() -> (s: Slot<T>) {
        Slot::of(None)
    }

    proof fn lemma_cloned(a: Slot<T>, b: Slot<T>) {
        if a != b {
            assert(call_ensures(<Slot<T> as Clone>::clone, (&a,), b));
        }
    }

    fn put(x: T) -> (s: Slot<T>) {
        Slot::of(Some(x))
    }

    fn peek(s: &Slot<T>) -> (r: &T) {
        match s.get() {
            Some(x) => x,
            None => vstd::pervasive::unreached(),
        }
    }

    fn take(s: &mut Slot<T>) -> (r: T) {
        match s.out() {
            Some(x) => x,
            None => vstd::pervasive::unreached(),
        }
    }
}

/// The slot of an optional box: the box's own `Option` (8 bytes, where a `Slot` of it would take 16), vacant when
/// `None`. Like `Slot`'s, its `clone` is the vacant slot, only ever called on it, and it has no drop glue.
pub struct OptSlot<U>(pub Slot<Box<U>>);

impl<U> Clone for OptSlot<U> {
    fn clone(&self) -> (r: Self)
        ensures
            r.0.val() is None,
    {
        OptSlot(Slot::of(None))
    }
}

impl<U> Elem for Option<Box<U>> {
    type S = OptSlot<U>;

    fn dropped() {
        unpaid()
    }

    open spec fn get(s: OptSlot<U>) -> Option<Option<Box<U>>> {
        Some(s.0.val())
    }

    open spec fn vacant(s: OptSlot<U>) -> bool {
        s.0.val() is None
    }

    fn blank() -> (s: OptSlot<U>) {
        OptSlot(Slot::of(None))
    }

    proof fn lemma_cloned(a: OptSlot<U>, b: OptSlot<U>) {
        if a != b {
            assert(call_ensures(<OptSlot<U> as Clone>::clone, (&a,), b));
        }
    }

    fn put(x: Option<Box<U>>) -> (s: OptSlot<U>) {
        OptSlot(Slot::of(x))
    }

    fn peek(s: &OptSlot<U>) -> (r: &Option<Box<U>>) {
        s.0.get()
    }

    fn take(s: &mut OptSlot<U>) -> (r: Option<Box<U>>) {
        s.0.out()
    }
}

/// `n` copies of `x`, paid: one tick for the allocation and one per element, in one amount, and their bytes asked for. The only place where the shipped
/// server fills a buffer whose length is not a constant, and so the `bulk` row of ctmir's `cost_ctl` (tools/ct-driver/cost-rows.txt):
/// the ticks of this fn, and nothing a caller does, pay the fill. `T`'s clone is of constant cost (a number, a vacant slot).
pub fn filled<T: Clone>(x: T, n: usize, Tracked(b): Tracked<&mut Budget>) -> (r: Vec<T>)
    requires
        old(b).n() >= n + 1,
    ensures
        r@.len() == n,
        forall|i: int| 0 <= i < n ==> cloned(x, #[trigger] r@[i]),
        old(b).n() - final(b).n() == n + 1,
        final(b).asked() == old(b).asked() + n * vstd::layout::size_of::<T>(),
        forall|z: nat| z >= vstd::layout::size_of::<T>() ==> #[trigger] owed(*final(b), z) <= owed(*old(b), z),
{
    let ghost b0 = *b;
    tick(Tracked(b), 1);
    if n == 0 {
        return Vec::new();
    }
    tick(Tracked(b), n as u64);
    proof {
        Budget::ask(b, n as nat * vstd::layout::size_of::<T>());
        lemma_owed_up(b0, *b, n as nat, vstd::layout::size_of::<T>());
    }
    vec![x; n]
}

/// The mark in every `CapVec` that its buffer holds values: dropping it is `Elem::dropped`, so a buffer of owned values that is
/// dropped, not freed, runs `budget::unpaid`. It is a field and not `CapVec`'s own `Drop`, so that a `CapVec` can be taken apart.
pub struct Owner<T: Elem>(Ghost<Option<T>>);

impl<T: Elem> Drop for Owner<T> {
    fn drop(&mut self)
        opens_invariants none
        no_unwind
    {
        T::dropped()
    }
}


/// quic's ranges: packet numbers received, and an ACK frame's (Gap, ACK Range Length).
impl SlotType for (u64, u64) {
    fn dropped() {
        flat::<(u64, u64)>()
    }

}

/// The bytes of the primitive slots, as vstd gives them.
pub proof fn lemma_slot_bytes()
    ensures
        slot_bytes::<u8>() == 1,
        slot_bytes::<u64>() == 8,
{
    broadcast use vstd::layout::layout_of_primitives;
}

/// A connection ID we issued, with its sequence number and its reset token.
impl SlotType for (u64, [u8; 8], [u8; 16]) {
    fn dropped() {
        flat::<(u64, [u8; 8], [u8; 16])>()
    }

}

/// A connection ID we issued and its reset token.
impl SlotType for ([u8; 8], [u8; 16]) {
    fn dropped() {
        flat::<([u8; 8], [u8; 16])>()
    }

}

/// A reset token.
impl SlotType for [u8; 16] {
    fn dropped() {
        flat::<[u8; 16]>()
    }

}

impl<T: Elem> SlotType for (u64, CapVec<T>) {
    fn dropped() {
        unpaid()
    }

}

impl<T: Elem> SlotType for CapVec<T> {
    fn dropped() {
        unpaid()
    }

}

pub struct CapVec<T: Elem> {
    buf: Vec<T::S>,
    len: usize,
    own: Owner<T>,
}

impl<T: Elem> View for CapVec<T> {
    type V = Seq<T>;

    closed spec fn view(&self) -> Seq<T> {
        Seq::new(self.len as nat, |i: int| T::get(self.buf@[i])->Some_0)
    }
}

/// A `CapVec` being taken apart from its front.
pub struct Items<T: Elem> {
    s: Rest<T>,
}

/// The elements `i .. n` are left.
struct Rest<T: Elem> {
    v: Vec<T::S>,
    i: usize,
    n: usize,
}

impl<T: Elem> View for Items<T> {
    type V = Seq<T>;

    closed spec fn view(&self) -> Seq<T> {
        Seq::new((self.s.n - self.s.i) as nat, |k: int| T::get(self.s.v@[self.s.i + k])->Some_0)
    }
}

impl<T: Elem> Items<T> {
    #[verifier::type_invariant]
    closed spec fn inv(self) -> bool {
        &&& self.s.i <= self.s.n <= self.s.v@.len()
        &&& forall|k: int| self.s.i <= k < self.s.n ==> #[trigger] T::get(self.s.v@[k]) is Some
    }

    /// How many are left.
    pub fn left(&self) -> (r: usize)
        ensures
            r == self@.len(),
    {
        proof {
            use_type_invariant(self);
        }
        self.s.n - self.s.i
    }

    /// The next one.
    pub fn next(&mut self) -> (r: T)
        requires
            old(self)@.len() > 0,
        ensures
            r == old(self)@[0],
            final(self)@ == old(self)@.skip(1),
    {
        proof {
            use_type_invariant(&*self);
        }
        let mut y = T::blank();
        let mut s = Rest { v: Vec::new(), i: 0, n: 0 };
        core::mem::swap(&mut self.s, &mut s);
        s.v.set_and_swap(s.i, &mut y);
        s.i = s.i + 1;
        core::mem::swap(&mut self.s, &mut s);
        assert(self@ =~= old(self)@.skip(1));
        T::take(&mut y)
    }

    /// Drops an exhausted one: one free.
    pub fn gone(self)
        requires
            self@.len() == 0,
    {
        let mut f = self;
        let mut s = Rest { v: Vec::new(), i: 0, n: 0 };
        core::mem::swap(&mut f.s, &mut s);
        let _ = ManuallyDrop::new(f);
    }
}

impl<T: Elem> Drop for Items<T> {
    fn drop(&mut self)
        opens_invariants none
        no_unwind
    {
        T::dropped()
    }
}

impl<T: Elem> CapVec<T> {
    /// The length `new` was given: the buffer's length.
    pub closed spec fn cap(&self) -> nat {
        self.buf@.len()
    }

    /// The first `len` slots are filled, the rest vacant.
    pub closed spec fn wf(&self) -> bool {
        &&& self.len <= self.buf@.len() <= usize::MAX
        &&& forall|i: int| 0 <= i < self.len ==> #[trigger] T::get(self.buf@[i]) is Some
        &&& forall|i: int| self.len <= i < self.buf@.len() ==> #[trigger] T::vacant(self.buf@[i])
    }

    pub proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            self@.len() <= self.cap(),
    {
    }

    /// A buffer of `c` vacant slots: `vec![blank; c]` (one allocation and `c` slot writes: cost `c + 1`, ruling R8).
    pub fn new(c: usize) -> (r: CapVec<T>)
        ensures
            r.wf(),
            r@ == Seq::<T>::empty(),
            r.cap() == c,
    {
        let b = T::blank();
        let buf = vec![b; c];
        proof {
            assert forall|i: int| 0 <= i < c implies #[trigger] T::vacant(buf@[i]) by {
                T::lemma_cloned(b, buf@[i]);
            }
        }
        let r = CapVec { buf, len: 0, own: Owner(Ghost(None)) };
        assert(r@ =~= Seq::<T>::empty());
        r
    }

    /// A buffer of no slot: no allocation, no fill.
    pub fn empty() -> (r: CapVec<T>)
        ensures
            r.wf(),
            r@ == Seq::<T>::empty(),
            r.cap() == 0,
    {
        let r = CapVec { buf: Vec::new(), len: 0, own: Owner(Ghost(None)) };
        assert(r@ =~= Seq::<T>::empty());
        r
    }

    /// `new` on the budget: the allocation and its `c` slot writes are ticked where they are done (`filled`). A budgeted fn
    /// calls this one: a tick beside a call of `new` leaves the fill unpaid.
    pub fn with_slots_b(c: usize, Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<T>)
        requires
            old(b).n() >= c + 1,
        ensures
            r.wf(),
            r@ == Seq::<T>::empty(),
            r.cap() == c,
            old(b).n() - final(b).n() == c + 1,
            final(b).asked() == old(b).asked() + c * slot_bytes::<T>(),
            forall|z: nat| z >= slot_bytes::<T>() ==> #[trigger] owed(*final(b), z) <= owed(*old(b), z),
    {
        let e = T::blank();
        let buf = filled(e, c, Tracked(b));
        proof {
            assert forall|i: int| 0 <= i < c implies #[trigger] T::vacant(buf@[i]) by {
                T::lemma_cloned(e, buf@[i]);
            }
        }
        let r = CapVec { buf, len: 0, own: Owner(Ghost(None)) };
        assert(r@ =~= Seq::<T>::empty());
        r
    }

    /// A slot write and the counter.
    pub fn push(&mut self, x: T)
        requires
            old(self).wf(),
            old(self)@.len() < old(self).cap(),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.push(x),
            final(self).cap() == old(self).cap(),
    {
        // a slot has no drop glue (`Slot`), so writing over the vacant one frees nothing
        self.buf.set(self.len, T::put(x));
        self.len = self.len + 1;
        proof {
            assert(self@ =~= old(self)@.push(x));
        }
    }

    /// An in-place write.
    pub fn set(&mut self, i: usize, x: T)
        requires
            old(self).wf(),
            i < old(self)@.len(),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.update(i as int, x),
            final(self).cap() == old(self).cap(),
    {
        // out of its slot, so that the old value is dropped
        let _old = self.replace(i, x);
    }

    /// An in-place exchange of entry `i` and `x`: moves an owned entry out and back.
    pub fn set_and_swap(&mut self, i: usize, x: &mut T)
        requires
            old(self).wf(),
            i < old(self)@.len(),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.update(i as int, *old(x)),
            *final(x) == old(self)@[i as int],
            final(self).cap() == old(self).cap(),
    {
        let mut s = T::blank();
        self.buf.set_and_swap(i, &mut s);
        let mut y = T::take(&mut s);
        core::mem::swap(x, &mut y);
        let mut s2 = T::put(y);
        self.buf.set_and_swap(i, &mut s2);
        proof {
            assert(self@ =~= old(self)@.update(i as int, *old(x)));
        }
    }

    /// An in-place swap: `x` goes in at `i`, the element it displaces comes out (9b5 F15).
    pub fn replace(&mut self, i: usize, x: T) -> (r: T)
        requires
            old(self).wf(),
            i < old(self)@.len(),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.update(i as int, x),
            final(self).cap() == old(self).cap(),
            r == old(self)@[i as int],
    {
        let mut s = T::put(x);
        self.buf.set_and_swap(i, &mut s);
        let r = T::take(&mut s);
        proof {
            assert(self@ =~= old(self)@.update(i as int, x));
        }
        r
    }

    /// Removes the last element, leaving its slot vacant; the buffer keeps its length.
    pub fn pop(&mut self) -> (r: Option<T>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).cap() == old(self).cap(),
            old(self)@.len() > 0 ==> r == Some(old(self)@.last()) && final(self)@ == old(self)@.drop_last(),
            old(self)@.len() == 0 ==> r is None && final(self)@ == old(self)@,
    {
        if self.len == 0 {
            return None;
        }
        self.len = self.len - 1;
        let mut s = T::blank();
        self.buf.set_and_swap(self.len, &mut s);
        let r = T::take(&mut s);
        proof {
            assert(self@ =~= old(self)@.drop_last());
        }
        Some(r)
    }

    /// `x` in at `i`, what was from `i` on one place up: a tick per slot written.
    pub fn insert_b(&mut self, i: usize, x: T, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            i <= old(self)@.len() < old(self).cap(),
            old(b).n() >= old(self)@.len() - i + 1,
        ensures
            final(b).asked() == old(b).asked(),
            forall|z: nat| #[trigger] owed(*final(b), z) <= owed(*old(b), z),
            final(self).wf(),
            final(self).cap() == old(self).cap(),
            final(self)@ == old(self)@.insert(i as int, x),
            old(b).n() - final(b).n() == old(self)@.len() - i + 1,
    {
        let mut s = T::put(x);
        let ghost o = self.buf@;
        let n = self.len;
        let mut j = i;
        let ghost b0 = b.n();
        while j <= n
            invariant
                forall|z: nat| #[trigger] owed(*b, z) <= owed(*old(b), z),
                b.asked() == old(b).asked(),
                i <= j <= n + 1,
                n < self.buf@.len() <= usize::MAX,
                self.buf@.len() == o.len(),
                n == self.len,
                b0 == old(b).n(),
                b0 >= n - i + 1,
                b0 - b.n() == j - i,
                T::get(if j == i { s } else { self.buf@[i as int] }) == Some(x),
                j > i ==> s == o[j - 1],
                forall|k: int| 0 <= k < i || j <= k < o.len() ==> #[trigger] self.buf@[k] == o[k],
                forall|k: int| i < k < j ==> #[trigger] self.buf@[k] == o[k - 1],
            decreases n + 1 - j,
        {
            tick(Tracked(b), 1);
            self.buf.set_and_swap(j, &mut s);
            j = j + 1;
        }
        self.len = n + 1;
        proof {
            assert forall|k: int| 0 <= k < self.len implies #[trigger] T::get(self.buf@[k]) is Some by {
                if k < i {
                    assert(self.buf@[k] == o[k]);
                } else if k > i {
                    assert(self.buf@[k] == o[k - 1]);
                }
            }
            assert(self@ =~= old(self)@.insert(i as int, x));
        }
    }

    /// Element `i` out, what was above it one place down: a tick per slot written.
    pub fn remove_b(&mut self, i: usize, Tracked(b): Tracked<&mut Budget>) -> (r: T)
        requires
            old(self).wf(),
            i < old(self)@.len(),
            old(b).n() >= old(self)@.len() - i,
        ensures
            final(b).asked() == old(b).asked(),
            forall|z: nat| #[trigger] owed(*final(b), z) <= owed(*old(b), z),
            final(self).wf(),
            final(self).cap() == old(self).cap(),
            r == old(self)@[i as int],
            final(self)@ == old(self)@.remove(i as int),
            old(b).n() - final(b).n() == old(self)@.len() - i,
    {
        let mut s = T::blank();
        let ghost o = self.buf@;
        let n = self.len;
        let mut j = n;
        let ghost b0 = b.n();
        while j > i
            invariant
                forall|z: nat| #[trigger] owed(*b, z) <= owed(*old(b), z),
                b.asked() == old(b).asked(),
                i <= j <= n,
                i < n,
                n <= self.buf@.len(),
                self.buf@.len() == o.len(),
                n == self.len,
                b0 == old(b).n(),
                b0 >= n - i,
                b0 - b.n() == n - j,
                T::vacant(if j == n { s } else { self.buf@[n - 1] }),
                j < n ==> s == o[j as int],
                forall|k: int| 0 <= k < j || n <= k < o.len() ==> #[trigger] self.buf@[k] == o[k],
                forall|k: int| j <= k < n - 1 ==> #[trigger] self.buf@[k] == o[k + 1],
            decreases j - i,
        {
            tick(Tracked(b), 1);
            j = j - 1;
            self.buf.set_and_swap(j, &mut s);
        }
        self.len = n - 1;
        proof {
            assert forall|k: int| 0 <= k < self.len implies #[trigger] T::get(self.buf@[k]) is Some by {
                if k < i {
                    assert(self.buf@[k] == o[k]);
                } else {
                    assert(self.buf@[k] == o[k + 1]);
                }
            }
            assert(self@ =~= old(self)@.remove(i as int));
        }
        T::take(&mut s)
    }

    /// The buffer and the count, out of the `CapVec`.
    fn parts(self) -> (r: (Vec<T::S>, usize))
        ensures
            r.0 == self.buf,
            r.1 == self.len,
    {
        let CapVec { buf, len, own } = self;
        let _ = ManuallyDrop::new(own);
        (buf, len)
    }

    /// Drops an empty one: one free.
    pub fn gone(self)
        requires
            self.wf(),
            self@.len() == 0,
    {
        let _ = self.parts();
    }

    /// The only element; the buffer is freed.
    pub fn only(self) -> (r: T)
        requires
            self.wf(),
            self@.len() == 1,
        ensures
            r == self@[0],
    {
        let mut v = self;
        let x = v.pop();
        v.gone();
        match x {
            Some(x) => x,
            None => vstd::pervasive::unreached(),
        }
    }

    /// The elements one by one, from the first.
    pub fn items(self) -> (r: Items<T>)
        requires
            self.wf(),
        ensures
            r@ == self@,
    {
        let ghost s0 = self@;
        let (v, n) = self.parts();
        let r = Items { s: Rest { v, i: 0, n } };
        assert(r@ =~= s0);
        r
    }

    /// Drops the elements, one tick each; the buffer stays.
    pub fn clear(&mut self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= old(self)@.len(),
        ensures
            final(self).wf(),
            final(self).cap() == old(self).cap(),
            final(self)@ == Seq::<T>::empty(),
            old(b).n() - final(b).n() == old(self)@.len(),
            final(b).asked() == old(b).asked(),
            forall|z: nat| #[trigger] owed(*final(b), z) <= owed(*old(b), z),
    {
        let ghost n0 = b.n();
        while self.len > 0
            invariant
                self.wf(),
                self.cap() == old(self).cap(),
                b.n() >= self@.len(),
                n0 - b.n() == old(self)@.len() - self@.len(),
                b.asked() == old(b).asked(),
            decreases self.len,
        {
            tick(Tracked(b), 1);
            let _x = self.pop();
        }
        proof {
            assert(self@ =~= Seq::<T>::empty());
            lemma_owed_up(*old(b), *b, 0, 0);
        }
    }

    /// Drops the elements, one tick each, then the buffer.
    pub fn free(self, Tracked(b): Tracked<&mut Budget>)
        requires
            self.wf(),
            old(b).n() >= self@.len() + 1,
        ensures
            old(b).n() - final(b).n() == self@.len() + 1,
            final(b).asked() == old(b).asked(),
            forall|z: nat| #[trigger] owed(*final(b), z) <= owed(*old(b), z),
    {
        let ghost n0 = b.n();
        let mut v = self;
        tick(Tracked(b), 1);
        while v.len > 0
            invariant
                v.wf(),
                b.n() >= v@.len(),
                n0 - b.n() == self@.len() - v@.len() + 1,
                b.asked() == old(b).asked(),
            decreases v.len,
        {
            tick(Tracked(b), 1);
            let _x = v.pop();
        }
        v.gone();
        proof {
            lemma_owed_up(*old(b), *b, 0, 0);
        }
    }

    pub fn index(&self, i: usize) -> (r: &T)
        requires
            self.wf(),
            i < self@.len(),
        ensures
            *r == self@[i as int],
    {
        T::peek(&self.buf[i])
    }

    pub fn len(&self) -> (r: usize)
        ensures
            r == self@.len(),
    {
        self.len
    }
}

impl<T: Plain> CapVec<T> {
    /// Element `i`, to change in place.
    pub fn at_mut(&mut self, i: usize) -> (r: &mut T)
        requires
            old(self).wf(),
            i < old(self)@.len(),
        ensures
            *r == old(self)@[i as int],
            final(self).wf(),
            final(self).cap() == old(self).cap(),
            final(self)@ == old(self)@.update(i as int, *final(r)),
    {
        proof {
            assert forall|x: T| #[trigger] T::get(x) == Some(x) by {
                T::lemma_get(x);
            }
            assert forall|x: T| self.buf@.update(i as int, x).len() == self.buf@.len() by {}
        }
        &mut self.buf[i]
    }

    pub fn as_slice(&self) -> (r: &[T])
        requires
            self.wf(),
        ensures
            r@ == self@,
    {
        let s = vstd::slice::slice_subrange(self.buf.as_slice(), 0, self.len);
        proof {
            assert forall|i: int| 0 <= i < self.len implies #[trigger] T::get(self.buf@[i]) == Some(self.buf@[i]) by {
                T::lemma_get(self.buf@[i]);
            }
            assert(s@ =~= self@);
        }
        s
    }

    /// The buffer cut to its filled prefix (`truncate`, which never reallocates): no copy.
    pub fn into_vec(self) -> (r: Vec<T>)
        requires
            self.wf(),
        ensures
            r@ == self@,
    {
        let ghost s0 = self;
        // the mark goes with nothing to do: a `Plain` type owns nothing (`Elem::dropped`)
        let CapVec { buf: mut v, len: n, own: _ } = self;
        v.truncate(n);
        proof {
            assert forall|i: int| 0 <= i < s0.len implies #[trigger] T::get(s0.buf@[i]) == Some(s0.buf@[i]) by {
                T::lemma_get(s0.buf@[i]);
            }
            assert(v@ =~= s0@);
        }
        v
    }
}

impl CapVec<u8> {
    /// `s.len()` counted pushes; costs one unit per byte.
    pub fn push_slice(&mut self, s: &[u8]) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(self)@.len() + s@.len() <= old(self).cap(),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@ + s@,
            final(self).cap() == old(self).cap(),
            r@ == s@.len(),
    {
        let ghost mut work: nat = 0;
        let mut i: usize = 0;
        while i < s.len()
            invariant
                self.wf(),
                self.cap() == old(self).cap(),
                old(self)@.len() + s@.len() <= self.cap(),
                i <= s@.len(),
                self@ == old(self)@ + s@.subrange(0, i as int),
                work == i,
            decreases s@.len() - i,
        {
            self.push(s[i]);
            proof {
                assert(s@.subrange(0, i + 1) == s@.subrange(0, i as int).push(s@[i as int]));
                assert(old(self)@ + s@.subrange(0, i + 1) =~= (old(self)@ + s@.subrange(0, i as int)).push(
                    s@[i as int],
                ));
            }
            i = i + 1;
            proof {
                work = work + 1;
            }
        }
        assert(s@.subrange(0, s@.len() as int) =~= s@);
        Ghost(work)
    }

    /// `push_slice` on the budget (9b4 spec §12 B1): one tick per byte. `push_slice` stays budget-less (crypto calls
    /// it and its object code is digest-pinned, docs/crypto-binary-digests.txt); budgeted callers call this one.
    pub fn push_slice_b(&mut self, s: &[u8], Tracked(b): Tracked<&mut Budget>) -> (r: Ghost<nat>)
        requires
            old(self).wf(),
            old(self)@.len() + s@.len() <= old(self).cap(),
            old(b).n() >= s@.len(),
        ensures
            final(b).asked() == old(b).asked(),
            forall|z: nat| #[trigger] owed(*final(b), z) <= owed(*old(b), z),
            final(self).wf(),
            final(self)@ == old(self)@ + s@,
            final(self).cap() == old(self).cap(),
            r@ == s@.len(),
            r@ == old(b).n() - final(b).n(),
    {
        let ghost n0 = b.n();
        let mut i: usize = 0;
        while i < s.len()
            invariant
                forall|z: nat| #[trigger] owed(*b, z) <= owed(*old(b), z),
                b.asked() == old(b).asked(),
                self.wf(),
                self.cap() == old(self).cap(),
                old(self)@.len() + s@.len() <= self.cap(),
                i <= s@.len(),
                self@ == old(self)@ + s@.subrange(0, i as int),
                n0 >= s@.len(),
                b.n() + i == n0,
            decreases b.n(),
        {
            tick(Tracked(b), 1);
            self.push(s[i]);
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
}

} // verus!

#[cfg(feature = "test-support")]
impl<T: Elem> CapVec<T> {
    /// Test support: the allocated capacity. Verus models `Vec` length, not capacity (TRUSTED.md).
    #[doc(hidden)]
    pub fn capacity(&self) -> usize {
        self.buf.capacity()
    }

    /// Test support: the elements of `v`, in an exact buffer.
    #[doc(hidden)]
    pub fn from_vec(v: Vec<T>) -> Self {
        let n = v.len();
        let mut r = CapVec::new(n);
        for x in v {
            r.push(x);
        }
        r
    }

    /// Test support: the elements, in order.
    #[doc(hidden)]
    pub fn to_refs(&self) -> Vec<&T> {
        (0..self.len).map(|i| T::peek(&self.buf[i])).collect()
    }
}

#[cfg(feature = "test-support")]
impl<T: Elem + PartialEq> PartialEq for CapVec<T> {
    fn eq(&self, o: &Self) -> bool {
        self.to_refs() == o.to_refs()
    }
}

#[cfg(feature = "test-support")]
impl<T: Elem + Eq> Eq for CapVec<T> {}

#[cfg(feature = "test-support")]
impl<T: Elem + core::fmt::Debug> core::fmt::Debug for CapVec<T> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_list().entries(self.to_refs()).finish()
    }
}
