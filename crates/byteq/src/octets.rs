//! `Octets`: octets in a buffer made once, by `vec![0; n]`, that is never pushed and never grown, so its length is the
//! octets it takes (as `CapVec`'s, whose count of filled slots it does without: here every octet counts, and a holder of a
//! secret has no other length beside it). For what is built once and then only read: the configuration's key, Certificate
//! messages and scheme index (docs/rca/2026-12-22-mem-grown-vecs.md).
use vstd::prelude::*;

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

/// `Octets::of`'s work: the fill and the copy, one unit an octet each.
pub open spec fn c_octets(n: nat) -> nat {
    2 * n
}

impl Octets {
    /// The octets it takes behind its pointer: all it has, from its making on.
    pub open spec fn cap(&self) -> nat {
        self@.len()
    }

    pub fn zeroed(n: usize) -> (r: Octets)
        ensures
            r@ == Seq::new(n as nat, |i: int| 0u8),
    {
        let r = Octets { buf: vec![0u8; n] };
        assert(r@ =~= Seq::new(n as nat, |i: int| 0u8));
        r
    }

    /// A copy of `s`.
    pub fn of(s: &[u8]) -> (r: (Octets, Ghost<nat>))
        ensures
            r.0@ == s@,
            r.1@ == c_octets(s@.len()),
    {
        let n = s.len();
        let mut r = Octets::zeroed(n);
        let ghost mut work: nat = n as nat;
        let mut i: usize = 0;
        while i < n
            invariant
                i <= n,
                n == s@.len(),
                r@.len() == n,
                r@.take(i as int) == s@.take(i as int),
                work == n + i,
            decreases n - i,
        {
            r.set(i, s[i]);
            proof {
                assert(r@.take(i + 1) =~= s@.take(i + 1)) by {
                    assert forall|j: int| 0 <= j < i implies r@[j] == s@[j] by {
                        assert(s@.take(i as int)[j] == s@[j]);
                    }
                }
                work = work + 1;
            }
            i += 1;
        }
        proof {
            assert(r@.take(i as int) =~= r@);
            assert(s@.take(i as int) =~= s@);
        }
        (r, Ghost(work))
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
    pub fn wipe(&mut self) -> (w: Ghost<nat>)
        ensures
            final(self)@ == zeroed(old(self)@.len()),
            w@ == old(self)@.len(),
    {
        let n = self.buf.len();
        wipe_prefix(&mut self.buf, n)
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
            assert_eq!(Octets::zeroed(n).buf.capacity(), n);
            let s: Vec<u8> = (0..n).map(|i| i as u8).collect();
            let r = Octets::of(&s).0;
            assert_eq!((r.as_slice(), r.buf.capacity()), (&s[..], n));
            let mut r = r;
            r.wipe();
            assert_eq!((r.as_slice(), r.buf.capacity()), (&vec![0u8; n][..], n));
        }
    }
}
