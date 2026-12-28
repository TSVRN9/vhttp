//! The ways to ask the allocator (row mem-ask-sites): each counts what it asks on the Budget, exactly. Code of a shipped crate
//! outside byteq makes no buffer and no box in any other way; crates/textgate (asks.rs) keeps a list of the places that still
//! do, and the list may only get shorter.
//!
//! A list that grows is a `CapVec`: `vec_b(n)`, then `CapVec::push`, which asks to stay below the capacity, and `into_vec` at
//! the end. There is no push on a bare `Vec` here: vstd says nothing of a `Vec`'s capacity, so nothing would show that it
//! does not grow, and how std grows one would be a new premise.
#[cfg(verus_keep_ghost)]
use crate::budget::{lemma_owed_up, owed};
use crate::budget::{tick, Budget, Meter, Room};
use crate::capvec::{CapVec, Elem};
#[cfg(verus_keep_ghost)]
use crate::capvec::{lemma_slot_bytes, slot_bytes};
use vstd::prelude::*;

verus! {

/// Room for `n` entries, for `n + 1` units.
pub fn vec_b<T: Elem<S = S>, S: Clone>(n: usize, Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<T>)
    requires
        old(b).n() > n,
    ensures
        final(b).asked() == old(b).asked() + n * slot_bytes::<T>(),
        forall|z: nat| z >= slot_bytes::<T>() ==> #[trigger] owed(*final(b), z) <= owed(*old(b), z),
        r.wf(),
        r@ == Seq::<T>::empty(),
        r.cap() == n,
        old(b).n() - final(b).n() == n + 1,
{
    CapVec::with_slots_b(n, Tracked(b))
}

/// A copy of `s`, for two units a byte and one more.
pub fn copy_b(s: &[u8], Tracked(b): Tracked<&mut Budget>) -> (r: Vec<u8>)
    requires
        old(b).n() >= 2 * s@.len() + 1,
    ensures
        final(b).asked() == old(b).asked() + s@.len(),
        forall|z: nat| z >= 1 ==> #[trigger] owed(*final(b), z) <= owed(*old(b), z),
        r@ == s@,
        old(b).n() - final(b).n() == 2 * s@.len() + 1,
{
    proof {
        lemma_slot_bytes();
    }
    let mut v: CapVec<u8> = CapVec::with_slots_b(s.len(), Tracked(b));
    let _ = v.push_slice_b(s, Tracked(b));
    proof {
        lemma_owed_up(*old(b), *b, s@.len(), 1);
        assert(v@ =~= s@);
    }
    v.into_vec()
}

/// A copy of `s`, whose bytes were reported: `rm` is the Budget's word for it (`Budget::room`), for at least its length. It takes no
/// Budget: the steps of a copy are its caller's.
pub fn copy_in(s: &[u8], Tracked(rm): Tracked<Room>) -> (r: Vec<u8>)
    requires
        s@.len() <= rm.bytes(),
    ensures
        r@ == s@,
{
    vstd::slice::slice_to_vec(s)
}

/// `n` zero octets, taken from a `Room` that a fn whose signature takes no Budget was lent: what it makes this way is within
/// what its caller counted.
#[ct::public(n)]
pub fn zeros_in(n: usize, Tracked(rm): Tracked<&mut Room>) -> (r: Vec<u8>)
    requires
        n <= old(rm).bytes(),
    ensures
        r@ == Seq::new(n as nat, |i: int| 0u8),
        final(rm).bytes() == old(rm).bytes() - n,
{
    proof {
        Room::room_take(rm, n as nat);
    }
    let r = vec![0u8; n];
    assert(r@ =~= Seq::new(n as nat, |i: int| 0u8));
    r
}

/// `n` zero words of 64 bits, taken from a `Room` like `zeros_in`.
#[ct::public(n)]
pub fn zeros64_in(n: usize, Tracked(rm): Tracked<&mut Room>) -> (r: Vec<u64>)
    requires
        8 * n <= old(rm).bytes(),
    ensures
        r@ == Seq::new(n as nat, |i: int| 0u64),
        final(rm).bytes() == old(rm).bytes() - 8 * n,
{
    proof {
        Room::room_take(rm, (8 * n) as nat);
    }
    let r = vec![0u64; n];
    assert(r@ =~= Seq::new(n as nat, |i: int| 0u64));
    r
}

/// A copy of `s`, taken from a `Room` like `zeros_in`.
pub fn to_vec_in(s: &[u8], Tracked(rm): Tracked<&mut Room>) -> (r: Vec<u8>)
    requires
        s@.len() <= old(rm).bytes(),
    ensures
        r@ == s@,
        final(rm).bytes() == old(rm).bytes() - s@.len(),
{
    proof {
        Room::room_take(rm, s@.len());
    }
    vstd::slice::slice_to_vec(s)
}

/// A copy of `s`, counted on a lent `Meter`: for a parser, whose bytes are known only as it reads.
pub fn copy_counted(s: &[u8], Tracked(m): Tracked<&mut Meter>) -> (r: Vec<u8>)
    ensures
        r@ == s@,
        final(m).count() == old(m).count() + s@.len(),
{
    proof {
        Meter::meter_note(m, s@.len());
    }
    vstd::slice::slice_to_vec(s)
}

/// `x` in a box of its own, whose bytes were reported.
pub fn box_in<T>(x: T, Tracked(rm): Tracked<Room>) -> (r: Box<T>)
    requires
        vstd::layout::size_of::<T>() <= rm.bytes(),
    ensures
        *r == x,
{
    Box::new(x)
}

/// `x` in a box of its own, for one unit.
pub fn box_b<T>(x: T, Tracked(b): Tracked<&mut Budget>) -> (r: Box<T>)
    requires
        old(b).n() >= 1,
    ensures
        final(b).asked() == old(b).asked() + vstd::layout::size_of::<T>(),
        forall|z: nat| z >= vstd::layout::size_of::<T>() ==> #[trigger] owed(*final(b), z) <= owed(*old(b), z),
        *r == x,
        old(b).n() - final(b).n() == 1,
{
    tick(Tracked(b), 1);
    proof {
        Budget::ask(b, vstd::layout::size_of::<T>());
        lemma_owed_up(*old(b), *b, 1, vstd::layout::size_of::<T>());
    }
    Box::new(x)
}

} // verus!
