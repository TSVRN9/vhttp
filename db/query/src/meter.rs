//! What a statement costs. `Meter` is the map a statement runs on, and counts what is asked of it: nothing in this crate reaches
//! the store in another way, and the counts are private to this file, so `reads` and `writes` cannot be understated.
//!
//! `held` is a ledger, not a law of the language: next to each list of rows or keys that can grow with the data, the code says
//! how much it takes (`hold`) and when it lets go (`free`), and `peak` is the most there ever was. `cmps` is the comparisons of
//! rows that sorting and grouping made (`sort::Tally`).
use crate::map::*;
#[cfg(verus_only)]
use crate::val::bytes_cmp;
#[cfg(verus_only)]
use core::cmp::Ordering;
use vstd::prelude::*;

verus! {

pub ghost struct Work {
    /// Calls of `get` and `seek`, and steps of a `Cursor`: each is one search of the map at most, and gives one entry or none. A
    /// step that makes no search, as the entry was read ahead, counts the same (`asked`). What is read ahead is
    /// `cursor::LARGEST` entries at most, whatever the data, so `held` does not count it.
    pub reads: nat,
    /// Calls of `put` and `delete`.
    pub writes: nat,
    /// Comparisons of two rows.
    pub cmps: nat,
    /// Rows and keys in memory: now.
    pub held: nat,
    /// The most rows and keys in memory at one time.
    pub peak: nat,
}

/// A bound: at most so many more reads, writes and comparisons, and at most `peak` rows and keys more in memory at one time
/// than at the start.
pub ghost struct Cost {
    pub reads: nat,
    pub writes: nat,
    pub cmps: nat,
    pub peak: nat,
}

pub open spec fn free_of_charge() -> Cost {
    Cost { reads: 0, writes: 0, cmps: 0, peak: 0 }
}

pub open spec fn most(a: nat, b: nat) -> nat {
    if a >= b {
        a
    } else {
        b
    }
}

/// One thing after the other: memory is used again.
pub open spec fn then(a: Cost, b: Cost) -> Cost {
    Cost { reads: a.reads + b.reads, writes: a.writes + b.writes, cmps: a.cmps + b.cmps, peak: most(a.peak, b.peak) }
}

/// From `a` to `b` no more than `c` was spent, and `kept` more rows and keys stay in memory. After a failure of the map (`ok` is
/// false) nothing is said of memory: all that the statement held is gone.
pub open spec fn spent(a: Work, b: Work, c: Cost, kept: nat, ok: bool) -> bool {
    &&& a.reads <= b.reads <= a.reads + c.reads
    &&& a.writes <= b.writes <= a.writes + c.writes
    &&& a.cmps <= b.cmps <= a.cmps + c.cmps
    &&& ok ==> b.held == a.held + kept
    &&& ok ==> a.peak <= b.peak <= most(a.peak, a.held + kept + c.peak)
}

/// What a `Meter` keeps of the map that it borrows: its `base`, and what the map is when the borrow ends.
pub ghost struct MeterBase<M: OrderedMap> {
    pub base: M::Base,
    pub end: M,
}

pub struct Meter<'a, M: OrderedMap> {
    m: &'a mut M,
    w: Ghost<Work>,
}

impl<'a, M: OrderedMap> Meter<'a, M> {
    pub closed spec fn map(&self) -> M {
        *self.m
    }

    pub closed spec fn work(&self) -> Work {
        self.w@
    }

    pub fn new(m: &'a mut M) -> (r: Self)
        requires
            old(m).inv(),
            !old(m).failed(),
        ensures
            r.inv(),
            !r.failed(),
            r.map() == *old(m),
            r.view() == old(m).view(),
            r.work() == (Work { reads: 0, writes: 0, cmps: 0, held: 0, peak: 0 }),
            r.base().base == old(m).base(),
            r.base().end == *final(m),
    {
        Meter { m, w: Ghost(Work { reads: 0, writes: 0, cmps: 0, held: 0, peak: 0 }) }
    }

    /// What is known of the map itself.
    pub proof fn lemma_map(&self)
        ensures
            self.inv() == self.map().inv(),
            self.failed() == self.map().failed(),
            self.view() == self.map().view(),
            self.base().base == self.map().base(),
    {
    }

    /// Gives the map back.
    pub fn finish(self)
        ensures
            self.base().end == self.map(),
    {
    }

    /// `n` more rows or keys are in memory.
    pub fn hold(&mut self, Ghost(n): Ghost<nat>)
        ensures
            same_map(*old(self), *final(self)),
            final(self).work() == (Work {
                held: old(self).work().held + n,
                peak: most(old(self).work().peak, old(self).work().held + n),
                ..old(self).work()
            }),
    {
        let ghost w = self.w@;
        self.w = Ghost(Work { held: w.held + n, peak: most(w.peak, w.held + n), ..w });
    }

    /// `n` of them are not any more.
    pub fn free(&mut self, Ghost(n): Ghost<nat>)
        requires
            n <= old(self).work().held,
        ensures
            same_map(*old(self), *final(self)),
            final(self).work() == (Work { held: (old(self).work().held - n) as nat, ..old(self).work() }),
    {
        let ghost w = self.w@;
        self.w = Ghost(Work { held: (w.held - n) as nat, ..w });
    }

    /// An entry was asked for that is at hand.
    pub fn asked(&mut self)
        ensures
            same_map(*old(self), *final(self)),
            final(self).work() == (Work { reads: old(self).work().reads + 1, ..old(self).work() }),
    {
        self.w = Ghost(Work { reads: self.w@.reads + 1, ..self.w@ });
    }

    /// `n` comparisons were made.
    pub fn compared(&mut self, Ghost(n): Ghost<nat>)
        ensures
            same_map(*old(self), *final(self)),
            final(self).work() == (Work { cmps: old(self).work().cmps + n, ..old(self).work() }),
    {
        let ghost w = self.w@;
        self.w = Ghost(Work { cmps: w.cmps + n, ..w });
    }
}

/// Nothing happened but bookkeeping.
#[verifier::prophetic]
pub open spec fn same_map<M: OrderedMap>(a: Meter<M>, b: Meter<M>) -> bool {
    &&& b.base() == a.base()
    &&& b.map() == a.map()
    &&& b.view() == a.view()
    &&& b.inv() == a.inv()
    &&& b.failed() == a.failed()
}

impl<'a, M: OrderedMap> OrderedMap for Meter<'a, M> {
    type Error = M::Error;

    type Base = MeterBase<M>;

    #[verifier::prophetic]
    closed spec fn base(&self) -> MeterBase<M> {
        MeterBase { base: self.m.base(), end: *final(self.m) }
    }

    closed spec fn view(&self) -> Map<Bytes, Bytes> {
        self.m.view()
    }

    closed spec fn inv(&self) -> bool {
        self.m.inv()
    }

    closed spec fn failed(&self) -> bool {
        self.m.failed()
    }

    fn get(&mut self, key: &[u8]) -> (r: Result<Option<Vec<u8>>, M::Error>)
        ensures
            final(self).work() == (Work { reads: old(self).work().reads + 1, ..old(self).work() }),
    {
        self.w = Ghost(Work { reads: self.w@.reads + 1, ..self.w@ });
        self.m.get(key)
    }

    fn seek(&mut self, from: &[u8]) -> (r: Result<Option<(Vec<u8>, Vec<u8>)>, M::Error>)
        ensures
            final(self).work() == (Work { reads: old(self).work().reads + 1, ..old(self).work() }),
    {
        self.w = Ghost(Work { reads: self.w@.reads + 1, ..self.w@ });
        self.m.seek(from)
    }

    fn chunk(&mut self, from: &[u8], to: Option<&[u8]>, most: usize) -> (r: Result<Rows, M::Error>)
        ensures
            final(self).work() == (Work { reads: old(self).work().reads + 1, ..old(self).work() }),
    {
        self.w = Ghost(Work { reads: self.w@.reads + 1, ..self.w@ });
        self.m.chunk(from, to, most)
    }

    fn put(&mut self, key: &[u8], val: &[u8]) -> (r: Result<(), M::Error>)
        ensures
            final(self).work() == (Work { writes: old(self).work().writes + 1, ..old(self).work() }),
    {
        self.w = Ghost(Work { writes: self.w@.writes + 1, ..self.w@ });
        self.m.put(key, val)
    }

    fn delete(&mut self, key: &[u8]) -> (r: Result<(), M::Error>)
        ensures
            final(self).work() == (Work { writes: old(self).work().writes + 1, ..old(self).work() }),
    {
        self.w = Ghost(Work { writes: self.w@.writes + 1, ..self.w@ });
        self.m.delete(key)
    }
}

} // verus!
