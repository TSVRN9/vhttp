//! `crate::copy` of a database that many threads use: the snapshot is a handle, and what a handle sees nobody else can change. A step has two
//! halves: `Txn::read_for` reads and takes the lock only for that, any number of reads at once; `Copier::add` writes the copy, and no
//! lock of the source is held. So whoever waits for the source never waits for the device of the copy.
use super::*;
use crate::copy::*;
#[cfg(verus_only)]
use db_disk::disk::steps;
#[cfg(verus_only)]
use db_disk::part::any;
#[cfg(verus_only)]
use dbpager::pager::too_small;

verus! {

/// Only reads of ranges.
pub open spec fn all_scans(evs: Seq<TxEv>) -> bool {
    forall|i: int| 0 <= i < evs.len() ==> (#[trigger] evs[i]) is Scan
}

/// From `a` to `b` a handle only read ranges, as `Txn::read_scan` does: it sees what it saw, and nobody else learned of it yet.
pub open spec fn read_more<D: Disk>(a: &Txn<D>, b: &Txn<D>) -> bool {
    &&& b.whole()
    &&& b.names() == a.names()
    &&& b.id() == a.id()
    &&& b.snap() == a.snap()
    &&& b.past() == a.past()
    &&& b.view() == a.view()
    &&& exists|evs: Seq<TxEv>| #[trigger] all_scans(evs) && b.calls() == a.calls() + evs
}

proof fn lemma_read_more<D: Disk>(a: &Txn<D>, b: &Txn<D>, c: &Txn<D>, ev: Option<TxEv>)
    requires
        read_more(a, b),
        b.read_on(*c, ev),
        ev matches Some(ev) ==> ev is Scan,
    ensures
        read_more(a, c),
{
    let evs = choose|evs: Seq<TxEv>| #[trigger] all_scans(evs) && b.calls() == a.calls() + evs;
    let more = match ev {
        Some(ev) => evs.push(ev),
        None => evs,
    };
    assert(all_scans(more));
    assert(c.calls() =~= a.calls() + more);
}

/// Why a read of the handle `t` failed.
pub open spec fn why_not<D: Disk>(t: &Txn<D>, e: Error) -> bool {
    e is Closed || e is Busy || (e is Read || e is Corrupt) && t.names().faulty
}

impl<D: Disk> Txn<D> {
    /// `Snap::copier`: a copy to be of what this handle sees, which is `snap()` if it wrote nothing.
    pub fn copier<E: Disk>(&self, dev: E, log: u64) -> (r: Result<Copier<E>, Error>)
        requires
            dev@.ready(),
        ensures
            r matches Ok(c) ==> c.whole() && !c.closed() && c.on_track() && c.snap() == self.view() && c.next() == Some(
                Seq::<u8>::empty(),
            ) && steps(dev@, device(&c.db()), any()) && (self.whole() ==> flushes(&c.db()) == self.flushes()),
            r is Err ==> dev@.faulty || too_small(dev@.blocks(), log),
    {
        self.copier_for(dev, log, Content::Pairs)
    }

    /// The same from a file that was made for `what`, which the copy will say too.
    pub fn copier_for<E: Disk>(&self, dev: E, log: u64, what: Content) -> (r: Result<Copier<E>, Error>)
        requires
            dev@.ready(),
        ensures
            r matches Ok(c) ==> c.whole() && !c.closed() && c.on_track() && c.snap() == self.view() && c.next() == Some(
                Seq::<u8>::empty(),
            ) && steps(dev@, device(&c.db()), any()) && (self.whole() ==> flushes(&c.db()) == self.flushes()),
            r is Err ==> dev@.faulty || too_small(dev@.blocks(), log),
    {
        let k = match &self.open {
            Some(o) => o.db.flushes,
            None => Flushes::Two,
        };
        Copier::create(dev, log, Ghost(self.view()), what, k)
    }

    /// Entries for `to`, at most `most`, that it has not yet: the first half of a step, for `Copier::add`. None if `to` is whole. `Busy`: ask
    /// again when the device is back; no error is of consequence for the copy.
    pub fn read_for<E: Disk>(&mut self, to: &Copier<E>, most: usize) -> (r: Result<Chunk, Error>)
        ensures
            old(self).whole() ==> read_more(old(self), final(self)),
            !old(self).whole() ==> r is Err && !final(self).whole(),
            r matches Ok(c) ==> c.rows@.len() <= if most == 0 { 1 } else { most } && (to.next() is Some ==> gives(c, old(self).view(), to.next())),
            r matches Err(e) ==> why_not(old(self), e),
    {
        proof {
            assert(all_scans(Seq::<TxEv>::empty()));
            assert(self.calls() + Seq::<TxEv>::empty() =~= self.calls());
        }
        if self.open.is_none() {
            return Err(Error::Closed);
        }
        match to.place() {
            Some(from) => self.gather(from, most),
            None => Ok(Chunk { rows: Vec::new(), next: None, pages: Ghost(0) }),
        }
    }

    /// `copy::gather` for a handle.
    fn gather(&mut self, from: &[u8], most: usize) -> (r: Result<Chunk, Error>)
        requires
            old(self).whole(),
            read_more(old(self), old(self)),
        ensures
            read_more(old(self), final(self)),
            r matches Ok(c) ==> c.rows@.len() <= if most == 0 { 1 } else { most } && gives(c, old(self).view(), Some(from@)),
            r matches Err(e) ==> why_not(old(self), e),
    {
        hide(is_scan);
        let top = if most == 0 {
            1
        } else {
            most
        };
        let ghost m = self.view();
        let r = self.read_chunk(from, top);
        proof {
            lemma_read_more(old(self), old(self), self, asked(r, from@));
        }
        let mut c = r?;
        let mut n = mass(&c.rows);
        while c.next.is_some() && c.rows.len() < top && n < ENOUGH
            invariant
                m == old(self).view(),
                read_more(old(self), self),
                gives(c, m, Some(from@)),
                c.rows@.len() <= top == if most == 0 { 1 } else { most },
            decreases top - c.rows@.len(),
        {
            let ghost (a, x) = (*self, c);
            let r = match &c.next {
                Some(k) => self.read_chunk(k.as_slice(), top - c.rows.len()),
                None => return Ok(c),
            };
            proof {
                lemma_read_more(old(self), &a, self, asked(r, x.next->0@));
            }
            let mut more = match r {
                Ok(more) => more,
                // what there is will do; who asks again gets the error
                Err(_) => return Ok(c),
            };
            let ghost y = more;
            let last = more.rows.len() == 0;
            n = n.saturating_add(mass(&more.rows));
            c.rows.append(&mut more.rows);
            c.next = more.next;
            proof {
                lemma_gives(x, y, c, m, from@);
            }
            if last {
                return Ok(c);
            }
        }
        Ok(c)
    }

    /// `Snap::step`, both halves. `Err(Stop::Source(Error::Busy))` while a flush is out, as from any read.
    pub fn copy_step<E: Disk>(&mut self, to: &mut Copier<E>, most: usize) -> (r: Result<bool, Stop>)
        ensures
            stepped(old(to), final(to), old(self).view(), old(self).whole(), r),
            old(self).whole() ==> read_more(old(self), final(self)),
            r matches Err(Stop::Source(e)) ==> why_not(old(self), e),
    {
        proof {
            assert(all_scans(Seq::<TxEv>::empty()));
            assert(self.calls() + Seq::<TxEv>::empty() =~= self.calls());
        }
        if to.is_closed() {
            return Err(Stop::Dest(Error::Closed));
        }
        if to.is_done() {
            return Ok(true);
        }
        match self.read_for(to, most) {
            Ok(c) => go_on(to, c, Ghost(old(self).view())),
            Err(e) => Err(Stop::Source(e)),
        }
    }
}

/// The event of a read of a chunk from `from` on.
spec fn asked(r: Result<Chunk, Error>, from: Bytes) -> Option<TxEv> {
    match r {
        Ok(c) => Some(TxEv::Scan(from, ends(c.next, None), pairs_view(c.rows@))),
        Err(_) => None,
    }
}

} // verus!
