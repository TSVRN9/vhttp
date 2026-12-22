//! Octets that a list's element owns, held so that the element has no drop glue: a list of a length the operator's file
//! picks is then let go by one free, and what its elements own is freed before that, a tick for each element
//! (`pem::free_blocks`). Nothing frees an `Octets` by itself: whoever lets the element go calls `free`.
use byteq::budget::{tick, Budget};
use core::mem::ManuallyDrop;
use vstd::prelude::*;

verus! {

pub struct Octets(ManuallyDrop<Vec<u8>>);

impl View for Octets {
    type V = Seq<u8>;

    closed spec fn view(&self) -> Seq<u8> {
        self.0@@
    }
}

impl Octets {
    pub fn of(v: Vec<u8>) -> (r: Self)
        ensures
            r@ == v@,
    {
        Octets(ManuallyDrop::new(v))
    }

    pub fn vec(&self) -> (r: &Vec<u8>)
        ensures
            r@ == self@,
    {
        &*self.0
    }

    pub fn as_slice(&self) -> (r: &[u8])
        ensures
            r@ == self@,
    {
        self.vec().as_slice()
    }

    pub fn len(&self) -> (r: usize)
        ensures
            r == self@.len(),
    {
        self.vec().len()
    }

    /// A copy, one unit per octet.
    pub fn copied(&self, Tracked(b): Tracked<&mut Budget>) -> (r: Vec<u8>)
        requires
            old(b).n() >= self@.len(),
        ensures
            r@ == self@,
            old(b).n() - final(b).n() == self@.len(),
    {
        if self.len() > 0 {
            tick(Tracked(b), self.len() as u64);
        }
        self.vec().clone()
    }

    /// Zeroed in place (tr-43), one unit per octet.
    pub fn forget(&mut self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(b).n() >= old(self)@.len(),
        ensures
            final(self)@ == byteq::wipe::zeroed(old(self)@.len()),
            final(b).n() == old(b).n() - old(self)@.len(),
    {
        let mut h = ManuallyDrop::new(Vec::new());
        core::mem::swap(&mut self.0, &mut h);
        let mut v = ManuallyDrop::into_inner(h);
        crate::load::pem::forget(&mut v, Tracked(b));
        let mut h = ManuallyDrop::new(v);
        core::mem::swap(&mut self.0, &mut h);
    }

    /// The octets' one free.
    pub fn free(self) {
        let _v = ManuallyDrop::into_inner(self.0);
    }
}

} // verus!
