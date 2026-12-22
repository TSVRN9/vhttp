//! `List`: a `Vec` whose elements are released one by one, on the budget. A `Vec` of a type that owns memory has drop glue
//! that walks the whole buffer, a loop no tick can reach. Here the elements are in `ManuallyDrop`, so the buffer's own drop
//! is one free, and the elements go through `pop` or `free`, which pays a tick for each.
//!
//! A `List` that is dropped instead runs `unpaid`, which ctmir's `cost_ctl` refuses: in the shipped server every list is
//! freed or shown to be empty (`gone`).
use crate::budget::{tick, unpaid, Budget};
use crate::capvec::Slot;
use core::mem::ManuallyDrop;
use vstd::prelude::*;

verus! {

/// A copy of `s`: one tick for the allocation and one per byte, in one amount (a `bulk` row of `cost_ctl`).
pub fn copied(s: &[u8], Tracked(b): Tracked<&mut Budget>) -> (r: Vec<u8>)
    requires
        old(b).n() >= s@.len() + 1,
    ensures
        r@ == s@,
        old(b).n() - final(b).n() == s@.len() + 1,
{
    tick(Tracked(b), 1);
    if s.len() > 0 {
        tick(Tracked(b), s.len() as u64);
    }
    vstd::slice::slice_to_vec(s)
}

/// Every slot is full.
pub struct List<T> {
    v: Vec<Slot<T>>,
}

impl<T> View for List<T> {
    type V = Seq<T>;

    closed spec fn view(&self) -> Seq<T> {
        self.v@.map_values(|x: Slot<T>| x.val()->Some_0)
    }
}

/// `l.len()` in a specification is `l@.len()`.
pub broadcast proof fn lemma_len<T>(l: &List<T>)
    ensures
        #[trigger] l.spec_len() == l@.len(),
{
}

impl<T> List<T> {
    #[verifier::type_invariant]
    closed spec fn inv(self) -> bool {
        forall|i: int| 0 <= i < self.v@.len() ==> (#[trigger] self.v@[i]).val() is Some
    }

    /// `len` in a specification: `lemma_len` says it is the view's.
    pub closed spec fn spec_len(&self) -> usize {
        self.v.len()
    }

    /// An empty list: no allocation.
    pub fn new() -> (r: Self)
        ensures
            r@ == Seq::<T>::empty(),
    {
        let r = List { v: Vec::new() };
        assert(r@ =~= Seq::<T>::empty());
        r
    }

    /// An empty list with a buffer of `n` elements, not written.
    pub fn with_capacity(n: usize) -> (r: Self)
        ensures
            r@ == Seq::<T>::empty(),
    {
        let r = List { v: Vec::with_capacity(n) };
        assert(r@ =~= Seq::<T>::empty());
        r
    }

    #[verifier::when_used_as_spec(spec_len)]
    pub fn len(&self) -> (r: usize)
        ensures
            r == self@.len(),
            r == self.spec_len(),
    {
        self.v.len()
    }

    pub fn push(&mut self, x: T)
        ensures
            final(self)@ == old(self)@.push(x),
    {
        proof {
            use_type_invariant(&*self);
        }
        // The buffer out while it changes: a field of a type with an invariant is not lent to what might unwind.
        let mut v = Vec::new();
        core::mem::swap(&mut self.v, &mut v);
        v.push(Slot::of(Some(x)));
        core::mem::swap(&mut self.v, &mut v);
        assert(self@ =~= old(self)@.push(x));
    }

    pub fn pop(&mut self) -> (r: Option<T>)
        ensures
            old(self)@.len() == 0 ==> r is None && final(self)@ == old(self)@,
            old(self)@.len() > 0 ==> r == Some(old(self)@.last()) && final(self)@ == old(self)@.drop_last(),
    {
        proof {
            use_type_invariant(&*self);
        }
        let mut v = Vec::new();
        core::mem::swap(&mut self.v, &mut v);
        let r = v.pop();
        core::mem::swap(&mut self.v, &mut v);
        match r {
            Some(x) => {
                assert(self@ =~= old(self)@.drop_last());
                let mut x = x;
                x.out()
            },
            None => None,
        }
    }

    pub fn at(&self, i: usize) -> (r: &T)
        requires
            i < self@.len(),
        ensures
            *r == self@[i as int],
    {
        proof {
            use_type_invariant(self);
        }
        match self.v[i].get() {
            Some(x) => x,
            None => vstd::pervasive::unreached(),
        }
    }

    /// Element `i` out, `x` in its place.
    pub fn replace(&mut self, i: usize, x: T) -> (r: T)
        requires
            i < old(self)@.len(),
        ensures
            r == old(self)@[i as int],
            final(self)@ == old(self)@.update(i as int, x),
    {
        proof {
            use_type_invariant(&*self);
        }
        let mut y = Slot::of(Some(x));
        let mut v = Vec::new();
        core::mem::swap(&mut self.v, &mut v);
        v.set_and_swap(i, &mut y);
        core::mem::swap(&mut self.v, &mut v);
        assert(self@ =~= old(self)@.update(i as int, x));
        match y.out() {
            Some(z) => z,
            None => vstd::pervasive::unreached(),
        }
    }

    /// Moves `o`'s elements behind this list's, in order, keeping `o`'s buffer: one tick and one per element, in one
    /// amount (a `bulk` row of `cost_ctl`: one block copy).
    pub fn append(&mut self, o: &mut List<T>, Tracked(b): Tracked<&mut Budget>)
        requires
            old(b).n() >= old(o)@.len() + 1,
        ensures
            final(self)@ == old(self)@ + old(o)@,
            final(o)@ == Seq::<T>::empty(),
            old(b).n() - final(b).n() == old(o)@.len() + 1,
    {
        proof {
            use_type_invariant(&*self);
            use_type_invariant(&*o);
        }
        tick(Tracked(b), 1);
        if o.v.len() > 0 {
            tick(Tracked(b), o.v.len() as u64);
        }
        let ghost a0 = self.v@;
        let ghost b0 = o.v@;
        let mut v = Vec::new();
        let mut w = Vec::new();
        core::mem::swap(&mut self.v, &mut v);
        core::mem::swap(&mut o.v, &mut w);
        v.append(&mut w);
        core::mem::swap(&mut self.v, &mut v);
        core::mem::swap(&mut o.v, &mut w);
        proof {
            assert(self.v@ =~= a0 + b0);
            assert(self@ =~= old(self)@ + old(o)@);
            assert(o@ =~= Seq::<T>::empty());
        }
    }

    /// Drops the elements, a tick each; the buffer stays.
    pub fn clear(&mut self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(b).n() >= old(self)@.len() + 1,
        ensures
            final(self)@ == Seq::<T>::empty(),
            old(b).n() - final(b).n() == old(self)@.len() + 1,
    {
        let ghost n0 = b.n();
        let ghost l0 = self@.len();
        tick(Tracked(b), 1);
        while self.len() > 0
            invariant
                b.n() >= self@.len(),
                n0 - b.n() == l0 - self@.len() + 1,
            decreases self@.len(),
        {
            tick(Tracked(b), 1);
            let _x = self.pop();
        }
        assert(self@ =~= Seq::<T>::empty());
    }

    /// The buffer, out of the list.
    fn buf(self) -> (r: Vec<Slot<T>>)
        ensures
            r == self.v,
    {
        let mut s = self;
        let mut v = Vec::new();
        core::mem::swap(&mut s.v, &mut v);
        // `s` has no buffer left; its own `Drop` is not run.
        let _ = ManuallyDrop::new(s);
        v
    }

    /// Drops an empty list: one free.
    pub fn gone(self)
        requires
            self@.len() == 0,
    {
        let _ = self.buf();
    }

    /// Drops the elements, a tick each, then the buffer. An element that owns a list of its own must be taken out with
    /// `pop` and freed by its own parts.
    pub fn free(self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(b).n() >= self@.len() + 1,
        ensures
            old(b).n() - final(b).n() == self@.len() + 1,
    {
        let mut s = self;
        s.clear(Tracked(b));
        s.gone();
    }

    /// The elements one by one, from the first.
    pub fn feed(self) -> (r: Feed<T>)
        ensures
            r@ == self@,
    {
        proof {
            use_type_invariant(&self);
        }
        let ghost s0 = self@;
        let r = Feed { s: Rest { v: self.buf(), i: 0 } };
        assert(r@ =~= s0);
        r
    }
}

impl<T> Drop for List<T> {
    fn drop(&mut self)
        opens_invariants none
        no_unwind
    {
        unpaid();
    }
}

#[cfg(verus_keep_ghost)]
impl<T> vstd::std_specs::core::IndexSpecImpl<usize> for List<T> {
    open spec fn index_req(&self, i: &usize) -> bool {
        *i < self@.len()
    }
}

impl<T> core::ops::Index<usize> for List<T> {
    type Output = T;

    fn index(&self, i: usize) -> (r: &T)
        ensures
            *r == self@[i as int],
    {
        self.at(i)
    }
}

/// A list being taken apart from its front.
pub struct Feed<T> {
    s: Rest<T>,
}

/// The elements from `i` on are left.
struct Rest<T> {
    v: Vec<Slot<T>>,
    i: usize,
}

impl<T> View for Feed<T> {
    type V = Seq<T>;

    closed spec fn view(&self) -> Seq<T> {
        Seq::new((self.s.v@.len() - self.s.i) as nat, |k: int| self.s.v@[self.s.i + k].val()->Some_0)
    }
}

impl<T> Feed<T> {
    #[verifier::type_invariant]
    closed spec fn inv(self) -> bool {
        &&& self.s.i <= self.s.v@.len()
        &&& forall|k: int| self.s.i <= k < self.s.v@.len() ==> (#[trigger] self.s.v@[k]).val() is Some
    }

    pub fn next(&mut self) -> (r: Option<T>)
        ensures
            old(self)@.len() == 0 ==> r is None && final(self)@ == old(self)@,
            old(self)@.len() > 0 ==> r == Some(old(self)@[0]) && final(self)@ == old(self)@.skip(1),
    {
        proof {
            use_type_invariant(&*self);
        }
        if self.s.i >= self.s.v.len() {
            return None;
        }
        let mut y = Slot::of(None);
        let mut s = Rest { v: Vec::new(), i: 0 };
        core::mem::swap(&mut self.s, &mut s);
        s.v.set_and_swap(s.i, &mut y);
        s.i = s.i + 1;
        core::mem::swap(&mut self.s, &mut s);
        assert(self@ =~= old(self)@.skip(1));
        y.out()
    }

    /// Drops what is left, a tick each, then the buffer.
    pub fn free(self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(b).n() >= self@.len() + 1,
        ensures
            old(b).n() - final(b).n() == self@.len() + 1,
    {
        let ghost n0 = b.n();
        let mut s = self;
        tick(Tracked(b), 1);
        while s.left() > 0
            invariant
                b.n() >= s@.len(),
                n0 - b.n() == self@.len() - s@.len() + 1,
            decreases s@.len(),
        {
            tick(Tracked(b), 1);
            let _x = s.next();
        }
        s.gone();
    }

    /// How many are left.
    pub fn left(&self) -> (r: usize)
        ensures
            r == self@.len(),
    {
        proof {
            use_type_invariant(self);
        }
        self.s.v.len() - self.s.i
    }

    /// Drops an exhausted one: one free.
    pub fn gone(self)
        requires
            self@.len() == 0,
    {
        let mut f = self;
        let mut s = Rest { v: Vec::new(), i: 0 };
        core::mem::swap(&mut f.s, &mut s);
        let _ = ManuallyDrop::new(f);
    }
}

impl<T> Drop for Feed<T> {
    fn drop(&mut self)
        opens_invariants none
        no_unwind
    {
        unpaid();
    }
}

} // verus!
impl<T: core::fmt::Debug> core::fmt::Debug for List<T> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_list().entries(self.v.iter().filter_map(|x| x.get().as_ref())).finish()
    }
}

/// What the tests build and compare lists with; no shipped code uses it.
#[cfg(feature = "test-support")]
mod test_support {
    use super::*;

    impl<T> From<Vec<T>> for List<T> {
        fn from(v: Vec<T>) -> Self {
            v.into_iter().collect()
        }
    }

    impl<T> FromIterator<T> for List<T> {
        fn from_iter<I: IntoIterator<Item = T>>(i: I) -> Self {
            List { v: i.into_iter().map(|x| Slot::of(Some(x))).collect() }
        }
    }

    impl<T> List<T> {
        pub fn iter(&self) -> impl DoubleEndedIterator<Item = &T> {
            self.v.iter().filter_map(|x| x.get().as_ref())
        }

        pub fn is_empty(&self) -> bool {
            self.v.is_empty()
        }

        pub fn capacity(&self) -> usize {
            self.v.capacity()
        }

        pub fn into_vec(mut self) -> Vec<T> {
            core::mem::take(&mut self.v).into_iter().filter_map(|mut x| x.out()).collect()
        }
    }

    impl<T> IntoIterator for List<T> {
        type Item = T;
        type IntoIter = std::vec::IntoIter<T>;

        fn into_iter(self) -> Self::IntoIter {
            self.into_vec().into_iter()
        }
    }

    impl<'a, T> IntoIterator for &'a List<T> {
        type Item = &'a T;
        type IntoIter = std::vec::IntoIter<&'a T>;

        fn into_iter(self) -> Self::IntoIter {
            self.iter().collect::<Vec<_>>().into_iter()
        }
    }

    impl<T: PartialEq, const N: usize> PartialEq<[T; N]> for List<T> {
        fn eq(&self, o: &[T; N]) -> bool {
            self.iter().eq(o.iter())
        }
    }

    impl<T: Clone> Clone for List<T> {
        fn clone(&self) -> Self {
            self.iter().cloned().collect()
        }
    }

    impl<T: PartialEq> PartialEq for List<T> {
        fn eq(&self, o: &Self) -> bool {
            self.v.len() == o.v.len() && self.iter().zip(o.iter()).all(|(a, b)| a == b)
        }
    }

    impl<T: PartialEq> PartialEq<Vec<T>> for List<T> {
        fn eq(&self, o: &Vec<T>) -> bool {
            self.v.len() == o.len() && self.iter().zip(o).all(|(a, b)| a == b)
        }
    }

    impl<T: Eq> Eq for List<T> {}
}
