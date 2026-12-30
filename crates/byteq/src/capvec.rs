//! `CapVec<T>`: a fixed-length buffer (`buf.len() == cap`, made once by `vec![blank; cap]`, never pushed, never grown)
//! and the count `len` of its filled prefix. A push is a slot write plus the counter, so no `Vec::push` is reachable
//! and nothing relies on std's "a push below capacity never reallocates". `Elem` picks the slot type: a `Plain` type
//! (u8, bool, u64, the `Copy` tuples below; h3's `FieldLine`, quic's `Frame` and `PlainPacket`) is its own slot, so `CapVec<u8>`'s bytes are a `Vec<u8>` and `as_slice`/`into_vec` copy nothing;
//! any other type opts in with `SlotType` and sits in a `Slot<T>`. Making any `CapVec` writes every slot (a `Plain` one
//! zero-fills: cost `cap`, ruling R8, charged at the callers) and dropping a slot-type one visits every slot: O(cap).
#[cfg(verus_keep_ghost)]
use crate::budget::{lemma_owed_k, owed};
use crate::budget::{tick, Budget};
use vstd::prelude::*;

verus! {

/// The bytes of one slot of a `CapVec<T>`, as rustc lays it out.
pub open spec fn slot_bytes<T: Elem>() -> nat {
    vstd::layout::size_of::<T::S>()
}

/// `slot_bytes`, asked of the compiler: a clause about a size holds because a caller looked, not because it was assumed.
pub fn x_slot_bytes<T: Elem>() -> (r: usize)
    ensures
        r == slot_bytes::<T>(),
{
    core::mem::size_of::<T::S>()
}

/// How a `CapVec` holds a `T`: `get(s)` is the value slot `s` holds, `vacant(s)` says it owns no `T`.
pub trait Elem: Sized {
    /// `new` and `with_slots_b` ask it to be `Clone`, not this trait: Verus takes `(u64, u64): Clone`, not `T::S: Clone` where it is one.
    type S;

    spec fn get(s: Self::S) -> Option<Self>;

    spec fn vacant(s: Self::S) -> bool;

    /// The slot `vec![blank(); c]` fills the buffer with.
    fn blank() -> (s: Self::S)
        ensures
            Self::vacant(s),
    ;

    /// A clone of a vacant slot is vacant (what `vec![blank(); c]` makes).
    proof fn lemma_cloned(a: Self::S, b: Self::S)
        where
            Self::S: Clone,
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

/// A link word of quic's `route::owners`.
impl Elem for u32 {
    type S = u32;

    open spec fn get(s: u32) -> Option<u32> {
        Some(s)
    }

    open spec fn vacant(s: u32) -> bool {
        true
    }

    fn blank() -> (s: u32) {
        0
    }

    proof fn lemma_cloned(a: u32, b: u32) {
    }

    fn put(x: u32) -> (s: u32) {
        x
    }

    fn peek(s: &u32) -> (r: &u32) {
        s
    }

    fn take(s: &mut u32) -> (r: u32) {
        *s
    }
}

impl Plain for u32 {
    proof fn lemma_get(s: u32) {
    }
}

/// A key of quic's `route::owners`.
impl Elem for [u64; 9] {
    type S = [u64; 9];

    open spec fn get(s: [u64; 9]) -> Option<[u64; 9]> {
        Some(s)
    }

    open spec fn vacant(s: [u64; 9]) -> bool {
        true
    }

    fn blank() -> (s: [u64; 9]) {
        [0u64; 9]
    }

    proof fn lemma_cloned(a: [u64; 9], b: [u64; 9]) {
    }

    fn put(x: [u64; 9]) -> (s: [u64; 9]) {
        x
    }

    fn peek(s: &[u64; 9]) -> (r: &[u64; 9]) {
        s
    }

    fn take(s: &mut [u64; 9]) -> (r: [u64; 9]) {
        *s
    }
}

impl Plain for [u64; 9] {
    proof fn lemma_get(s: [u64; 9]) {
    }
}

/// A slot for a type that is not its own slot. Its `clone` is the vacant slot: `vec![Slot(None); c]` needs a `Clone`,
/// and it is only ever called on the vacant slot.
pub struct Slot<T>(pub Option<T>);

impl<T> Clone for Slot<T> {
    fn clone(&self) -> (r: Self)
        ensures
            r.0 is None,
    {
        Slot(None)
    }
}

/// A type held in a `Slot` (any type that is not `Plain`); each opts in with an empty impl.
pub trait SlotType: Sized {

}

impl<T: SlotType> Elem for T {
    type S = Slot<T>;

    open spec fn get(s: Slot<T>) -> Option<T> {
        s.0
    }

    open spec fn vacant(s: Slot<T>) -> bool {
        s.0 is None
    }

    fn blank() -> (s: Slot<T>) {
        Slot(None)
    }

    proof fn lemma_cloned(a: Slot<T>, b: Slot<T>) {
        if a != b {
            assert(call_ensures(<Slot<T> as Clone>::clone, (&a,), b));
        }
    }

    fn put(x: T) -> (s: Slot<T>) {
        Slot(Some(x))
    }

    fn peek(s: &Slot<T>) -> (r: &T) {
        match &s.0 {
            Some(x) => x,
            None => vstd::pervasive::unreached(),
        }
    }

    fn take(s: &mut Slot<T>) -> (r: T) {
        match s.0.take() {
            Some(x) => x,
            None => vstd::pervasive::unreached(),
        }
    }
}

/// The slot of an optional box: the box's own `Option` (8 bytes, where a `Slot` of it would take 16), vacant when
/// `None`. Like `Slot`'s, its `clone` is the vacant slot, only ever called on it.
pub struct OptSlot<U>(pub Option<Box<U>>);

impl<U> Clone for OptSlot<U> {
    fn clone(&self) -> (r: Self)
        ensures
            r.0 is None,
    {
        OptSlot(None)
    }
}

impl<U> Elem for Option<Box<U>> {
    type S = OptSlot<U>;

    open spec fn get(s: OptSlot<U>) -> Option<Option<Box<U>>> {
        Some(s.0)
    }

    open spec fn vacant(s: OptSlot<U>) -> bool {
        s.0 is None
    }

    fn blank() -> (s: OptSlot<U>) {
        OptSlot(None)
    }

    proof fn lemma_cloned(a: OptSlot<U>, b: OptSlot<U>) {
        if a != b {
            assert(call_ensures(<OptSlot<U> as Clone>::clone, (&a,), b));
        }
    }

    fn put(x: Option<Box<U>>) -> (s: OptSlot<U>) {
        OptSlot(x)
    }

    fn peek(s: &OptSlot<U>) -> (r: &Option<Box<U>>) {
        &s.0
    }

    fn take(s: &mut OptSlot<U>) -> (r: Option<Box<U>>) {
        s.0.take()
    }
}


/// A type that owns nothing: whatever its slot holds, the slot is as good as vacant.
pub trait FlatType: Elem {
    proof fn lemma_vacant(s: Self::S)
        ensures
            Self::vacant(s),
    ;
}

/// quic's ranges: packet numbers received, and an ACK frame's (Gap, ACK Range Length).
impl Elem for (u64, u64) {
    type S = (u64, u64);

    open spec fn get(s: (u64, u64)) -> Option<(u64, u64)> {
        Some(s)
    }

    open spec fn vacant(s: (u64, u64)) -> bool {
        true
    }

    fn blank() -> (s: (u64, u64)) {
        (0, 0)
    }

    proof fn lemma_cloned(a: (u64, u64), b: (u64, u64)) {
    }

    fn put(x: (u64, u64)) -> (s: (u64, u64)) {
        x
    }

    fn peek(s: &(u64, u64)) -> (r: &(u64, u64)) {
        s
    }

    fn take(s: &mut (u64, u64)) -> (r: (u64, u64)) {
        *s
    }
}

impl FlatType for (u64, u64) {
    proof fn lemma_vacant(s: (u64, u64)) {
    }
}
/// A connection ID we issued, with its sequence number and its reset token.
impl Elem for (u64, [u8; 8], [u8; 16]) {
    type S = (u64, [u8; 8], [u8; 16]);

    open spec fn get(s: (u64, [u8; 8], [u8; 16])) -> Option<(u64, [u8; 8], [u8; 16])> {
        Some(s)
    }

    open spec fn vacant(s: (u64, [u8; 8], [u8; 16])) -> bool {
        true
    }

    fn blank() -> (s: (u64, [u8; 8], [u8; 16])) {
        (0, [0u8; 8], [0u8; 16])
    }

    proof fn lemma_cloned(a: (u64, [u8; 8], [u8; 16]), b: (u64, [u8; 8], [u8; 16])) {
    }

    fn put(x: (u64, [u8; 8], [u8; 16])) -> (s: (u64, [u8; 8], [u8; 16])) {
        x
    }

    fn peek(s: &(u64, [u8; 8], [u8; 16])) -> (r: &(u64, [u8; 8], [u8; 16])) {
        s
    }

    fn take(s: &mut (u64, [u8; 8], [u8; 16])) -> (r: (u64, [u8; 8], [u8; 16])) {
        *s
    }
}

impl FlatType for (u64, [u8; 8], [u8; 16]) {
    proof fn lemma_vacant(s: (u64, [u8; 8], [u8; 16])) {
    }
}
/// A connection ID we issued and its reset token.
impl Elem for ([u8; 8], [u8; 16]) {
    type S = ([u8; 8], [u8; 16]);

    open spec fn get(s: ([u8; 8], [u8; 16])) -> Option<([u8; 8], [u8; 16])> {
        Some(s)
    }

    open spec fn vacant(s: ([u8; 8], [u8; 16])) -> bool {
        true
    }

    fn blank() -> (s: ([u8; 8], [u8; 16])) {
        ([0u8; 8], [0u8; 16])
    }

    proof fn lemma_cloned(a: ([u8; 8], [u8; 16]), b: ([u8; 8], [u8; 16])) {
    }

    fn put(x: ([u8; 8], [u8; 16])) -> (s: ([u8; 8], [u8; 16])) {
        x
    }

    fn peek(s: &([u8; 8], [u8; 16])) -> (r: &([u8; 8], [u8; 16])) {
        s
    }

    fn take(s: &mut ([u8; 8], [u8; 16])) -> (r: ([u8; 8], [u8; 16])) {
        *s
    }
}

impl FlatType for ([u8; 8], [u8; 16]) {
    proof fn lemma_vacant(s: ([u8; 8], [u8; 16])) {
    }
}
/// A reset token.
impl Elem for [u8; 16] {
    type S = [u8; 16];

    open spec fn get(s: [u8; 16]) -> Option<[u8; 16]> {
        Some(s)
    }

    open spec fn vacant(s: [u8; 16]) -> bool {
        true
    }

    fn blank() -> (s: [u8; 16]) {
        [0u8; 16]
    }

    proof fn lemma_cloned(a: [u8; 16], b: [u8; 16]) {
    }

    fn put(x: [u8; 16]) -> (s: [u8; 16]) {
        x
    }

    fn peek(s: &[u8; 16]) -> (r: &[u8; 16]) {
        s
    }

    fn take(s: &mut [u8; 16]) -> (r: [u8; 16]) {
        *s
    }
}

impl Plain for [u8; 16] {
    proof fn lemma_get(s: [u8; 16]) {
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

impl<T: Elem> SlotType for (u64, CapVec<T>) {

}

impl<T: Elem> SlotType for CapVec<T> {

}

pub struct CapVec<T: Elem> {
    buf: Vec<T::S>,
    len: usize,
}

impl<T: Elem> View for CapVec<T> {
    type V = Seq<T>;

    closed spec fn view(&self) -> Seq<T> {
        Seq::new(self.len as nat, |i: int| T::get(self.buf@[i])->Some_0)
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
    pub fn new<S: Clone>(c: usize) -> (r: CapVec<T>)
        where
            T: Elem<S = S>,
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
        let r = CapVec { buf, len: 0 };
        assert(r@ =~= Seq::<T>::empty());
        r
    }

    /// `new` on the budget: the allocation and its `c` slot writes are ticked where they are done, so ctmir's relative
    /// bound pays them (`cost_rel_mir`: a fill is paid by a tick of its own length in the same fn). A budgeted fn calls this
    /// one: a tick beside a call of `new` leaves the fill unpaid.
    pub fn with_slots_b<S: Clone>(c: usize, Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<T>)
        where
            T: Elem<S = S>,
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
        tick(Tracked(b), 1);
        if c == 0 {
            let r = CapVec { buf: Vec::new(), len: 0 };
            assert(r@ =~= Seq::<T>::empty());
            return r;
        }
        tick(Tracked(b), c as u64);
        let e = T::blank();
        let buf = vec![e; c];
        proof {
            Budget::ask(b, c as nat * slot_bytes::<T>());
            assert forall|z: nat| z >= slot_bytes::<T>() implies #[trigger] owed(*b, z) <= owed(*old(b), z) by {
                assert(c * slot_bytes::<T>() <= c * z) by (nonlinear_arith)
                    requires
                        slot_bytes::<T>() <= z,
                ;
                lemma_owed_k(*old(b), *b, c as nat, z);
            }
            assert forall|i: int| 0 <= i < c implies #[trigger] T::vacant(buf@[i]) by {
                T::lemma_cloned(e, buf@[i]);
            }
        }
        let r = CapVec { buf, len: 0 };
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
        self.buf.set(i, T::put(x));
        proof {
            assert(self@ =~= old(self)@.update(i as int, x));
        }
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

impl<T: SlotType> CapVec<T> {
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
        assert(T::get(self.buf@[i as int]) is Some);
        match &mut self.buf[i].0 {
            Some(x) => x,
            None => vstd::pervasive::unreached(),
        }
    }
}

impl<T: FlatType> CapVec<T> {
    /// Forgets the elements from `n` on. The buffer keeps its length; one write, whatever it held.
    pub fn cut(&mut self, n: usize)
        requires
            old(self).wf(),
            n <= old(self)@.len(),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.take(n as int),
            final(self).cap() == old(self).cap(),
    {
        self.len = n;
        proof {
            assert forall|i: int| n <= i < self.buf@.len() implies #[trigger] T::vacant(self.buf@[i]) by {
                T::lemma_vacant(self.buf@[i]);
            }
            assert(self@ =~= old(self)@.take(n as int));
        }
    }
}

impl<T: Plain> CapVec<T> {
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
        let mut v = self.buf;
        v.truncate(self.len);
        proof {
            assert forall|i: int| 0 <= i < self.len implies #[trigger] T::get(self.buf@[i]) == Some(self.buf@[i]) by {
                T::lemma_get(self.buf@[i]);
            }
            assert(v@ =~= self@);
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
    pub fn from_vec(v: Vec<T>) -> Self
    where
        T::S: Clone,
    {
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
