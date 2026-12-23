//! Small values kept in their owner, with no buffer of their own: a connection ID (at most `MAX_CID_LEN` bytes, RFC 9000
//! §17.2) and a path's owed PATH_RESPONSEs. An owner of these has nothing to walk or free when it ends.
use crate::codes::MAX_CID_LEN;
use crate::path::MAX_RESPONSES;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

/// A connection ID.
#[derive(Clone, Copy)]
#[cfg_attr(feature = "test-support", derive(Debug, PartialEq, Eq))]
pub struct Cid {
    /// The ID, then zeros.
    b: [u8; MAX_CID_LEN],
    n: u8,
}

impl View for Cid {
    type V = Seq<u8>;

    closed spec fn view(&self) -> Seq<u8> {
        self.b@.take(self.n as int)
    }
}

/// `s[i]`, or 0 past its end.
fn at(s: &[u8], i: usize) -> (r: u8)
    ensures
        i < s@.len() ==> r == s@[i as int],
{
    if i < s.len() {
        s[i]
    } else {
        0
    }
}

impl Cid {
    #[verifier::type_invariant]
    closed spec fn inv(self) -> bool {
        self.n <= MAX_CID_LEN
    }

    /// A copy of `s`: `MAX_CID_LEN` bytes, whatever its length.
    pub fn of(s: &[u8]) -> (r: Cid)
        requires
            s@.len() <= MAX_CID_LEN,
        ensures
            r@ == s@,
    {
        let b = [
            at(s, 0), at(s, 1), at(s, 2), at(s, 3), at(s, 4), at(s, 5), at(s, 6), at(s, 7), at(s, 8), at(s, 9),
            at(s, 10), at(s, 11), at(s, 12), at(s, 13), at(s, 14), at(s, 15), at(s, 16), at(s, 17), at(s, 18), at(s, 19),
        ];
        let r = Cid { b, n: s.len() as u8 };
        assert(r@ =~= s@);
        r
    }

    pub fn as_slice(&self) -> (r: &[u8])
        ensures
            r@ == self@,
    {
        proof {
            use_type_invariant(self);
        }
        slice_subrange(self.b.as_slice(), 0, self.n as usize)
    }
}

/// The PATH_RESPONSE data a path owes, oldest first.
#[derive(Clone, Copy)]
pub struct Owed {
    b: [[u8; 8]; MAX_RESPONSES],
    n: u8,
}

impl View for Owed {
    type V = Seq<[u8; 8]>;

    closed spec fn view(&self) -> Seq<[u8; 8]> {
        self.b@.take(self.n as int)
    }
}

impl Owed {
    #[verifier::type_invariant]
    closed spec fn inv(self) -> bool {
        self.n <= MAX_RESPONSES
    }

    pub fn new() -> (r: Owed)
        ensures
            r@ == Seq::<[u8; 8]>::empty(),
    {
        let z = [0u8, 0, 0, 0, 0, 0, 0, 0];
        let r = Owed { b: [z, z, z, z], n: 0 };
        assert(r@ =~= Seq::<[u8; 8]>::empty());
        r
    }

    pub fn len(&self) -> (r: usize)
        ensures
            r == self@.len(),
            r <= MAX_RESPONSES,
    {
        proof {
            use_type_invariant(self);
        }
        self.n as usize
    }

    /// `x` in, the newest.
    pub fn push(&mut self, x: [u8; 8])
        requires
            old(self)@.len() < MAX_RESPONSES,
        ensures
            final(self)@ == old(self)@.push(x),
    {
        proof {
            use_type_invariant(&*self);
        }
        let mut b = self.b;
        let n = self.n;
        b[n as usize] = x;
        *self = Owed { b, n: n + 1 };
        assert(self@ =~= old(self)@.push(x));
    }

    /// The oldest out; the others move up.
    pub fn pop_front(&mut self) -> (r: [u8; 8])
        requires
            old(self)@.len() > 0,
        ensures
            r == old(self)@[0],
            final(self)@ == old(self)@.drop_first(),
    {
        proof {
            use_type_invariant(&*self);
        }
        let b = self.b;
        *self = Owed { b: [b[1], b[2], b[3], b[3]], n: self.n - 1 };
        assert(self@ =~= old(self)@.drop_first());
        b[0]
    }
}

} // verus!
