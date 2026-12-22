//! What the standard library does in one call for many elements, paid: each fn here ticks the elements its one library call
//! writes or moves, before the call. A budgeted fn makes such a call through one of these, since `ctmir::cost_ctl` counts a library copy of a
//! length as one step (the `open` rows of tools/ct-driver/cost-rows.txt).
use crate::budget::{tick, Budget};
use vstd::prelude::*;

verus! {

/// `v.push(x)`, at what it costs when `v` has no room and moves: every element. For the short lists only.
pub fn push<T>(v: &mut Vec<T>, x: T, Tracked(b): Tracked<&mut Budget>)
    requires
        old(b).n() >= old(v)@.len() + 1,
    ensures
        final(v)@ == old(v)@.push(x),
        old(b).n() - final(b).n() == old(v)@.len() + 1,
{
    moved(v, Tracked(b));
    v.push(x);
}

/// `v.insert(i, x)`: the elements from `i` on move, or all of them.
pub fn insert<T>(v: &mut Vec<T>, i: usize, x: T, Tracked(b): Tracked<&mut Budget>)
    requires
        i <= old(v)@.len(),
        old(b).n() >= old(v)@.len() + 1,
    ensures
        final(v)@ == old(v)@.insert(i as int, x),
        old(b).n() - final(b).n() == old(v)@.len() + 1,
{
    moved(v, Tracked(b));
    v.insert(i, x);
}

/// `v.remove(i)`: the elements after `i` move, and `i`'s leaves.
pub fn remove<T>(v: &mut Vec<T>, i: usize, Tracked(b): Tracked<&mut Budget>) -> (r: T)
    requires
        i < old(v)@.len(),
        old(b).n() >= old(v)@.len() - i,
    ensures
        r == old(v)@[i as int],
        final(v)@ == old(v)@.remove(i as int),
        old(b).n() - final(b).n() == old(v)@.len() - i,
{
    tick(Tracked(b), (v.len() - i) as u64);
    v.remove(i)
}

/// One tick, and one per element of `v`.
fn moved<T>(v: &Vec<T>, Tracked(b): Tracked<&mut Budget>)
    requires
        old(b).n() >= v@.len() + 1,
    ensures
        old(b).n() - final(b).n() == v@.len() + 1,
{
    tick(Tracked(b), 1);
    if v.len() > 0 {
        tick(Tracked(b), v.len() as u64);
    }
}

/// A `Vec` made with room for `cap` elements and never given more, so no push moves it.
pub struct Room<T> {
    v: Vec<T>,
    cap: Ghost<nat>,
}

impl<T> View for Room<T> {
    type V = Seq<T>;

    closed spec fn view(&self) -> Seq<T> {
        self.v@
    }
}

impl<T> Room<T> {
    pub closed spec fn cap(&self) -> nat {
        self.cap@
    }

    /// Room for `n`: one allocation, which writes nothing.
    pub fn new(n: usize, Tracked(b): Tracked<&mut Budget>) -> (r: Self)
        requires
            old(b).n() >= 1,
        ensures
            r@ == Seq::<T>::empty(),
            r.cap() == n,
            old(b).n() - final(b).n() == 1,
    {
        tick(Tracked(b), 1);
        Room { v: Vec::with_capacity(n), cap: Ghost(n as nat) }
    }

    pub fn push(&mut self, x: T, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self)@.len() < old(self).cap(),
            old(b).n() >= 1,
        ensures
            final(self)@ == old(self)@.push(x),
            final(self).cap() == old(self).cap(),
            old(b).n() - final(b).n() == 1,
    {
        tick(Tracked(b), 1);
        self.v.push(x);
    }

    pub fn into_vec(self) -> (r: Vec<T>)
        ensures
            r@ == self@,
    {
        self.v
    }
}

impl Room<u8> {
    /// `s` after what is there.
    pub fn extend(&mut self, s: &[u8], Tracked(b): Tracked<&mut Budget>)
        requires
            old(self)@.len() + s@.len() <= old(self).cap(),
            old(b).n() >= s@.len() + 1,
        ensures
            final(self)@ == old(self)@ + s@,
            final(self).cap() == old(self).cap(),
            old(b).n() - final(b).n() == s@.len() + 1,
    {
        tick(Tracked(b), 1);
        if s.len() > 0 {
            tick(Tracked(b), s.len() as u64);
        }
        self.v.extend_from_slice(s);
        assert(self@ =~= old(self)@ + s@);
    }
}

/// `Room::push` for a packet being sealed (`quic::pkt_ct::seal_ct`): its bytes are secret, their number is not. Not a method:
/// ctmir finds a callee's label by a path without the type arguments a method's own has.
#[ct::secret(r, x)]
pub fn push_secret(r: &mut Room<u8>, x: u8, Tracked(b): Tracked<&mut Budget>)
    requires
        old(r)@.len() < old(r).cap(),
        old(b).n() >= 1,
    ensures
        final(r)@ == old(r)@.push(x),
        final(r).cap() == old(r).cap(),
        old(b).n() - final(b).n() == 1,
{
    tick(Tracked(b), 1);
    r.v.push(x);
}

/// `Room::into_vec` of what `push_secret` wrote.
#[ct::secret(r)]
pub fn into_secret(r: Room<u8>) -> (v: Vec<u8>)
    ensures
        v@ == r@,
{
    r.v
}

/// The 8 bytes of `s` from `at`: no loop, so nothing to pay.
pub fn eight(s: &[u8], at: usize) -> (r: [u8; 8])
    requires
        at + 8 <= s@.len(),
    ensures
        r@ == s@.subrange(at as int, at + 8),
{
    let r = [s[at], s[at + 1], s[at + 2], s[at + 3], s[at + 4], s[at + 5], s[at + 6], s[at + 7]];
    assert(r@ =~= s@.subrange(at as int, at + 8));
    r
}

/// The 16 bytes of `s` from `at`, as `eight`.
pub fn sixteen(s: &[u8], at: usize) -> (r: [u8; 16])
    requires
        at + 16 <= s@.len(),
    ensures
        r@ == s@.subrange(at as int, at + 16),
{
    let r = [
        s[at], s[at + 1], s[at + 2], s[at + 3], s[at + 4], s[at + 5], s[at + 6], s[at + 7], s[at + 8], s[at + 9],
        s[at + 10], s[at + 11], s[at + 12], s[at + 13], s[at + 14], s[at + 15],
    ];
    assert(r@ =~= s@.subrange(at as int, at + 16));
    r
}

} // verus!
