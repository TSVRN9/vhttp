//! What the tree needs of the layer below: pages of `PAGE` bytes by id. The implementer (the pager, or `mem::MemStore`)
//! proves these contracts; nothing here is trusted.
//!
//! Nothing here speaks of a crash, so no theorem of this crate does either: an implementer that writes each page through to
//! a device meets every clause and can lose the whole map. All writes between two commits must reach the device
//! atomically, and that is the implementer's theorem (`dbpager::vol::Vol::commit`, lifted by `btree::lemma_unique`).
use std::sync::Arc;
use vstd::prelude::*;

verus! {

/// Bytes of a page the tree may use: a 4096-byte block less `db-disk`'s checksum. The proofs need only the inequalities of
/// `node::lemma_consts`.
pub const PAGE: usize = 4092;

pub trait PageStore: Sized {
    type Err;

    type Base;

    spec fn wf(&self) -> bool;

    /// What no call here touches, for the implementer to choose: the pager's committed state and its past.
    spec fn base(&self) -> Self::Base;

    /// The devices below may fail. A read that fails means they did.
    spec fn faulty(b: Self::Base) -> bool;

    /// The allocated pages and what a read of each returns now.
    spec fn pages(&self) -> Map<u64, Seq<u8>>;

    /// Ghost count of `read` calls so far. A caller's bound on it bounds the reads it can have made.
    spec fn reads(&self) -> nat;

    /// Ghost count of `write`, `alloc` and `free` calls so far.
    spec fn writes(&self) -> nat;

    /// No page is left to `alloc`.
    spec fn full(&self) -> bool;

    /// Page `id`, which the store may go on sharing: nothing is copied.
    fn read(&mut self, id: u64) -> (r: Result<Arc<Vec<u8>>, Self::Err>)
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
            r is Err ==> Self::faulty(old(self).base()),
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
            r is Err ==> Self::faulty(old(self).base()) || final(self).full(),
    ;

    /// A page not allocated before, a whole one, its bytes unspecified. It may read a page to find it (the pager's free list),
    /// which `reads()` does not count. An error can also mean that there is no page left (`full`).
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
                &&& final(self).pages()[id].len() == PAGE
            },
            r is Err ==> final(self).pages() == old(self).pages(),
            r is Err ==> Self::faulty(old(self).base()) || final(self).full(),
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
            r is Err ==> Self::faulty(old(self).base()) || final(self).full(),
    ;
}

} // verus!
