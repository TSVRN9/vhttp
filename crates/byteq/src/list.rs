//! `List`: a `Vec` whose elements are released one by one, on the budget. A `Vec` of a type that owns memory has drop glue
//! that walks the whole buffer, a loop no tick can reach. Here the elements are in `ManuallyDrop`, so the buffer's own drop
//! is one free, and the elements go through `pop` or `free`, which pays a tick for each.
//!
//! A `List` that is dropped instead (its `Drop` impl) still releases every element, so a forgotten `free` leaks nothing; but
//! that loop pays nothing, so ctmir's `cost_ctl` refuses a server that can reach it.
use crate::budget::{tick, Budget};
use core::mem::ManuallyDrop;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::manually_drop::*;

verus! {

pub struct List<T> {
    v: Vec<ManuallyDrop<T>>,
}

impl<T> View for List<T> {
    type V = Seq<T>;

    closed spec fn view(&self) -> Seq<T> {
        self.v@.map_values(|x: ManuallyDrop<T>| x@)
    }
}

impl<T> List<T> {
    pub open spec fn spec_len(&self) -> usize {
        self@.len() as usize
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
        self.v.push(ManuallyDrop::new(x));
        assert(self@ =~= old(self)@.push(x));
    }

    pub fn pop(&mut self) -> (r: Option<T>)
        ensures
            old(self)@.len() == 0 ==> r is None && final(self)@ == old(self)@,
            old(self)@.len() > 0 ==> r == Some(old(self)@.last()) && final(self)@ == old(self)@.drop_last(),
    {
        match self.v.pop() {
            Some(x) => {
                assert(self@ =~= old(self)@.drop_last());
                Some(ManuallyDrop::into_inner(x))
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
        &*self.v[i]
    }

    /// Element `i` out, `x` in its place.
    pub fn replace(&mut self, i: usize, x: T) -> (r: T)
        requires
            i < old(self)@.len(),
        ensures
            r == old(self)@[i as int],
            final(self)@ == old(self)@.update(i as int, x),
    {
        let mut y = ManuallyDrop::new(x);
        let ghost y0 = y;
        core::mem::swap(&mut self.v[i], &mut y);
        assert(self@ =~= old(self)@.update(i as int, x));
        ManuallyDrop::into_inner(y)
    }

    /// Drops an empty list: one free.
    pub fn gone(self)
        requires
            self@.len() == 0,
    {
        let mut s = self;
        let v = core::mem::replace(&mut s.v, Vec::new());
        // `s` has no buffer and no element left; its own `Drop` is not run.
        let _ = ManuallyDrop::new(s);
    }

    /// Drops the elements, a tick each, then the buffer. An element that owns a list of its own must be taken out with
    /// `pop` and freed by its own parts.
    pub fn free(self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(b).n() >= self@.len() + 1,
        ensures
            old(b).n() - final(b).n() == self@.len() + 1,
    {
        let ghost n0 = b.n();
        let mut s = self;
        tick(Tracked(b), 1);
        while s.len() > 0
            invariant
                b.n() >= s@.len(),
                n0 - b.n() == self@.len() - s@.len() + 1,
            decreases s@.len(),
        {
            tick(Tracked(b), 1);
            let _x = s.pop();
        }
        s.gone();
    }
}

impl<T> Drop for List<T> {
    fn drop(&mut self)
        opens_invariants none
        no_unwind
    {
        while self.v.len() > 0
            decreases self.v.len(),
        {
            match self.v.pop() {
                Some(x) => {
                    let _x = ManuallyDrop::into_inner(x);
                },
                None => {},
            }
        }
    }
}

} // verus!
impl<T: core::fmt::Debug> core::fmt::Debug for List<T> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_list().entries(self.v.iter().map(|x| &**x)).finish()
    }
}
