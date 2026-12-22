//! The ordered map the query layer runs on: what the transaction layer must provide.
#[cfg(verus_only)]
use crate::val::bytes_cmp;
#[cfg(verus_only)]
use core::cmp::Ordering;
use vstd::prelude::*;

verus! {

pub type Bytes = Seq<u8>;

/// `k` is the least key of `m` that is `>= from`.
pub open spec fn is_least_from(m: Map<Bytes, Bytes>, from: Bytes, k: Bytes) -> bool {
    &&& m.dom().contains(k)
    &&& bytes_cmp(from, k) != Ordering::Greater
    &&& forall|j: Bytes| #[trigger] m.dom().contains(j) && bytes_cmp(from, j) != Ordering::Greater ==> bytes_cmp(k, j) != Ordering::Greater
}

/// A map from byte strings to byte strings, ordered lexicographically (`val::bytes_cmp`): one open transaction's view of
/// the store, its own writes included.
///
/// An operation may fail (an I/O error, a serialization conflict, a key or value over the store's size limit). A failure is
/// final: `failed` holds from then on, nothing is promised about `view`, and the only thing left to do is to abort the
/// transaction. `failed` holds only after an `Err`, so a caller can be held to report no failure of its own invention.
///
/// Reads take `&mut self` so that an implementation can record a read set, move a cursor or fill a cache.
pub trait OrderedMap: Sized {
    type Error;

    /// What an implementation wants to say of the rest of the store behind this map.
    type Base;

    /// Never changed by an operation of this trait, whether it fails or not. So a caller of the query layer still knows, after
    /// a statement, everything about the store that it knew before and that is not the content of this map. Prophetic, so that
    /// a map that borrows the store can say what the store will be when the borrow ends.
    #[verifier::prophetic]
    spec fn base(&self) -> Self::Base;

    spec fn view(&self) -> Map<Bytes, Bytes>;

    /// The implementation's own invariant.
    spec fn inv(&self) -> bool;

    spec fn failed(&self) -> bool;

    fn get(&mut self, key: &[u8]) -> (r: Result<Option<Vec<u8>>, Self::Error>)
        requires
            old(self).inv(),
            !old(self).failed(),
        ensures
            final(self).inv(),
            final(self).base() == old(self).base(),
            final(self).failed() <==> r is Err,
            r matches Ok(o) ==> final(self).view() == old(self).view() && match o {
                Some(v) => old(self).view().dom().contains(key@) && old(self).view()[key@] == v@,
                None => !old(self).view().dom().contains(key@),
            },
    ;

    /// The first entry at or after `from`.
    fn seek(&mut self, from: &[u8]) -> (r: Result<Option<(Vec<u8>, Vec<u8>)>, Self::Error>)
        requires
            old(self).inv(),
            !old(self).failed(),
        ensures
            final(self).inv(),
            final(self).base() == old(self).base(),
            final(self).failed() <==> r is Err,
            r matches Ok(o) ==> final(self).view() == old(self).view() && match o {
                Some((k, v)) => is_least_from(old(self).view(), from@, k@) && old(self).view()[k@] == v@,
                None => forall|j: Bytes| #[trigger] old(self).view().dom().contains(j) ==> bytes_cmp(from@, j) == Ordering::Greater,
            },
    ;

    /// Inserts or overwrites.
    fn put(&mut self, key: &[u8], val: &[u8]) -> (r: Result<(), Self::Error>)
        requires
            old(self).inv(),
            !old(self).failed(),
        ensures
            final(self).inv(),
            final(self).base() == old(self).base(),
            final(self).failed() <==> r is Err,
            r is Ok ==> final(self).view() == old(self).view().insert(key@, val@),
    ;

    /// Removes the key; does nothing when it is absent.
    fn delete(&mut self, key: &[u8]) -> (r: Result<(), Self::Error>)
        requires
            old(self).inv(),
            !old(self).failed(),
        ensures
            final(self).inv(),
            final(self).base() == old(self).base(),
            final(self).failed() <==> r is Err,
            r is Ok ==> final(self).view() == old(self).view().remove(key@),
    ;
}

} // verus!
