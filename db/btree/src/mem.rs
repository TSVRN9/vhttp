//! `MemStore`: a page store in memory. It shows `PageStore`'s contract can be met, and runs the tests.
use crate::store::{PageStore, PAGE};
use std::sync::Arc;
use vstd::prelude::*;

verus! {

pub struct Full;

pub struct MemStore {
    slots: Vec<Option<Vec<u8>>>,
    /// The empty slots, so an `alloc` needs no search.
    spare: Vec<u64>,
    m: Ghost<Map<u64, Seq<u8>>>,
    r: Ghost<nat>,
    w: Ghost<nat>,
}

impl MemStore {
    pub closed spec fn inv(&self) -> bool {
        &&& forall|x: u64| #[trigger]
            self.m@.dom().contains(x) <==> x < self.slots@.len() && self.slots@[x as int] is Some
        &&& forall|x: u64| #[trigger]
            self.m@.dom().contains(x) ==> self.m@[x] == self.slots@[x as int]->0@
        &&& forall|i: int|
            0 <= i < self.spare@.len() ==> #[trigger] self.spare@[i] < self.slots@.len()
                && self.slots@[self.spare@[i] as int] is None
        &&& forall|i: int, j: int| #![trigger self.spare@[i], self.spare@[j]]
            0 <= i < j < self.spare@.len() ==> self.spare@[i] != self.spare@[j]
    }

    pub fn new() -> (s: MemStore)
        ensures
            s.wf(),
            s.pages() == Map::<u64, Seq<u8>>::empty(),
            s.reads() == 0,
            s.writes() == 0,
    {
        MemStore {
            slots: Vec::new(),
            spare: Vec::new(),
            m: Ghost(Map::empty()),
            r: Ghost(0),
            w: Ghost(0),
        }
    }
}

impl PageStore for MemStore {
    type Err = Full;

    type Base = ();

    open spec fn base(&self) -> () {
        ()
    }

    open spec fn faulty(b: ()) -> bool {
        false
    }

    closed spec fn wf(&self) -> bool {
        self.inv()
    }

    closed spec fn pages(&self) -> Map<u64, Seq<u8>> {
        self.m@
    }

    closed spec fn reads(&self) -> nat {
        self.r@
    }

    closed spec fn writes(&self) -> nat {
        self.w@
    }

    open spec fn full(&self) -> bool {
        false
    }

    fn read(&mut self, id: u64) -> (r: Result<Arc<Vec<u8>>, Full>) {
        self.r = Ghost(self.r@ + 1);
        assert(old(self).m@.dom().contains(id));
        assert(id < self.slots.len());
        match &self.slots[id as usize] {
            Some(b) => Ok(Arc::new(crate::order::copy(b.as_slice()))),
            None => {
                assert(false);
                Err(Full)
            },
        }
    }

    fn write(&mut self, id: u64, data: Vec<u8>) -> (r: Result<(), Full>) {
        self.w = Ghost(self.w@ + 1);
        assert(old(self).m@.dom().contains(id));
        assert(id < self.slots.len());
        self.m = Ghost(self.m@.insert(id, data@));
        self.slots.set(id as usize, Some(data));
        Ok(())
    }

    fn alloc(&mut self) -> (r: Result<u64, Full>) {
        self.w = Ghost(self.w@ + 1);
        let page: Vec<u8> = vec![0; PAGE];
        if let Some(id) = self.spare.pop() {
            self.m = Ghost(self.m@.insert(id, page@));
            self.slots.set(id as usize, Some(page));
            return Ok(id);
        }
        let id = self.slots.len();
        self.m = Ghost(self.m@.insert(id as u64, page@));
        self.slots.push(Some(page));
        Ok(id as u64)
    }

    fn free(&mut self, id: u64) -> (r: Result<(), Full>) {
        self.w = Ghost(self.w@ + 1);
        assert(old(self).m@.dom().contains(id));
        assert(id < self.slots.len());
        self.m = Ghost(self.m@.remove(id));
        self.slots.set(id as usize, None);
        self.spare.push(id);
        Ok(())
    }
}

} // verus!
