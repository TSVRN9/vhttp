//! `Octets`: octets in a buffer made once, by `vec![0; n]`, that is never pushed and never grown, so its length is the
//! octets it takes (as `CapVec`'s, whose count of filled slots it does without: here every octet counts, and a holder of a
//! secret has no other length beside it). For what is built once and then only read: the configuration's key, Certificate
//! messages and scheme index (docs/rca/2026-12-22-mem-grown-vecs.md).
use vstd::prelude::*;

use crate::budget::{tick, Budget};
#[cfg(verus_keep_ghost)]
use crate::budget::owed;
use crate::capvec::filled;
use crate::wipe::*;

verus! {

pub struct Octets {
    buf: Vec<u8>,
}

impl View for Octets {
    type V = Seq<u8>;

    closed spec fn view(&self) -> Seq<u8> {
        self.buf@
    }
}

/// `Octets::of`'s work: the allocation, the fill and the copy.
pub open spec fn c_octets(n: nat) -> nat {
    2 * n + 1
}

impl Octets {
    /// The octets it takes behind its pointer: all it has, from its making on.
    pub open spec fn cap(&self) -> nat {
        self@.len()
    }

    /// No octets and no allocation.
    pub fn none() -> (r: Octets)
        ensures
            r@ == Seq::<u8>::empty(),
    {
        let r = Octets { buf: Vec::new() };
        assert(r@ =~= Seq::<u8>::empty());
        r
    }

    pub fn zeroed(n: usize, Tracked(b): Tracked<&mut Budget>) -> (r: Octets)
        requires
            old(b).n() >= n + 1,
        ensures
            r@ == zeroed(n as nat),
            old(b).n() - final(b).n() == n + 1,
            final(b).asked() == old(b).asked() + n,
            forall|z: nat| z >= 1 ==> #[trigger] owed(*final(b), z) <= owed(*old(b), z),
    {
        broadcast use vstd::layout::layout_of_primitives;
        let buf = filled(0u8, n, Tracked(b));
        let r = Octets { buf };
        assert(r@ =~= zeroed(n as nat));
        r
    }

    /// A copy of `s`.
    pub fn of(s: &[u8], Tracked(b): Tracked<&mut Budget>) -> (r: Octets)
        requires
            old(b).n() >= c_octets(s@.len()),
        ensures
            r@ == s@,
            old(b).n() - final(b).n() == c_octets(s@.len()),
            final(b).asked() == old(b).asked() + s@.len(),
            forall|z: nat| z >= 1 ==> #[trigger] owed(*final(b), z) <= owed(*old(b), z),
    {
        let n = s.len();
        let mut r = Octets::zeroed(n, Tracked(b));
        let ghost b1 = b.n();
        let mut i: usize = 0;
        while i < n
            invariant
                i <= n,
                n == s@.len(),
                r@.len() == n,
                forall|j: int| 0 <= j < i ==> #[trigger] r@[j] == s@[j],
                b1 >= n,
                b1 - b.n() == i,
                b.asked() == old(b).asked() + n,
                forall|z: nat| z >= 1 ==> #[trigger] owed(*b, z) <= owed(*old(b), z),
            decreases n - i,
        {
            tick(Tracked(b), 1);
            r.set(i, s[i]);
            i += 1;
        }
        assert(r@ =~= s@);
        r
    }

    pub fn set(&mut self, i: usize, x: u8)
        requires
            i < old(self)@.len(),
        ensures
            final(self)@ == old(self)@.update(i as int, x),
    {
        self.buf.set(i, x);
    }

    pub fn get(&self, i: usize) -> (r: u8)
        requires
            i < self@.len(),
        ensures
            r == self@[i as int],
    {
        self.buf[i]
    }

    pub fn as_slice(&self) -> (r: &[u8])
        ensures
            r@ == self@,
    {
        self.buf.as_slice()
    }

    /// Every octet zeroed in place, before a holder of a secret is dropped: one unit an octet.
    pub fn wipe(&mut self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(b).n() >= old(self)@.len(),
        ensures
            final(self)@ == zeroed(old(self)@.len()),
            old(b).n() - final(b).n() == old(self)@.len(),
    {
        let n = self.buf.len();
        wipe_prefix(&mut self.buf, n, Tracked(b));
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    /// The allocated capacity is the length, which Verus does not model (TRUSTED.md, the allocator row).
    #[test]
    fn exact() {
        for n in [0usize, 1, 7, 8, 9, 255, 512, 0x1_0000, 0x1_0008] {
            assert_eq!(Octets::zeroed(n, Tracked::assume_new()).buf.capacity(), n);
            let s: Vec<u8> = (0..n).map(|i| i as u8).collect();
            let r = Octets::of(&s, Tracked::assume_new());
            assert_eq!((r.as_slice(), r.buf.capacity()), (&s[..], n));
            let mut r = r;
            r.wipe(Tracked::assume_new());
            assert_eq!((r.as_slice(), r.buf.capacity()), (&vec![0u8; n][..], n));
        }
    }
}
