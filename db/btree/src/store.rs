//! What the tree needs of the layer below: pages of `PAGE` bytes by id, inside one atomic batch. The implementer (a write
//! buffer over `dbspec::seams::PageStore`, or `mem::MemStore`) proves these contracts; nothing here is trusted.
use vstd::prelude::*;

verus! {

/// Bytes of a page the tree may use. The proofs need only `node`'s `lemma_consts` inequalities, so a lower layer that
/// keeps a header of its own in a physical page changes this one number.
pub const PAGE: usize = 4092;

pub trait PageTxn: Sized {
    type Err;

    type Base;

    spec fn wf(&self) -> bool;

    /// What no call here touches, for the implementer to choose: the pager's committed state and its past.
    spec fn base(&self) -> Self::Base;

    /// The allocated pages and what a read of each returns now.
    spec fn pages(&self) -> Map<u64, Seq<u8>>;

    /// Ghost count of `read` calls so far. A caller's bound on it bounds the reads it can have made.
    spec fn reads(&self) -> nat;

    /// Ghost count of `write`, `alloc` and `free` calls so far.
    spec fn writes(&self) -> nat;

    fn read(&mut self, id: u64) -> (r: Result<Vec<u8>, Self::Err>)
        requires
            old(self).wf(),
            old(self).pages().dom().contains(id),
        ensures
            final(self).wf(),
            final(self).base() == old(self).base(),
            final(self).pages() == old(self).pages(),
            final(self).reads() == old(self).reads() + 1,
            final(self).writes() == old(self).writes(),
            r matches Ok(b) ==> b@ == old(self).pages()[id],
    ;

    /// On an error the page `id` may hold anything, every other page is as it was.
    fn write(&mut self, id: u64, data: Vec<u8>) -> (r: Result<(), Self::Err>)
        requires
            old(self).wf(),
            old(self).pages().dom().contains(id),
            data@.len() == PAGE,
        ensures
            final(self).wf(),
            final(self).base() == old(self).base(),
            final(self).reads() == old(self).reads(),
            final(self).writes() == old(self).writes() + 1,
            r is Ok ==> final(self).pages() == old(self).pages().insert(id, data@),
            r is Err ==> final(self).pages().remove(id) == old(self).pages().remove(id),
    ;

    /// A page not allocated before, its content unspecified.
    fn alloc(&mut self) -> (r: Result<u64, Self::Err>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).base() == old(self).base(),
            final(self).reads() == old(self).reads(),
            final(self).writes() == old(self).writes() + 1,
            r matches Ok(id) ==> {
                &&& !old(self).pages().dom().contains(id)
                &&& final(self).pages().dom().contains(id)
                &&& final(self).pages() == old(self).pages().insert(id, final(self).pages()[id])
            },
            r is Err ==> final(self).pages() == old(self).pages(),
    ;

    fn free(&mut self, id: u64) -> (r: Result<(), Self::Err>)
        requires
            old(self).wf(),
            old(self).pages().dom().contains(id),
        ensures
            final(self).wf(),
            final(self).base() == old(self).base(),
            final(self).reads() == old(self).reads(),
            final(self).writes() == old(self).writes() + 1,
            r is Ok ==> final(self).pages() == old(self).pages().remove(id),
            r is Err ==> final(self).pages().remove(id) == old(self).pages().remove(id),
    ;
}

} // verus!
