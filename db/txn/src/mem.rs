//! A `Kv` in memory. It shows that the seam this crate stands on can be met, and serves its tests. A "crash" recovers what
//! was last synced, so it is not a database: that is the disk and B-tree layers' work.
use crate::batch::*;
use crate::merge::*;
use crate::model::*;
use crate::range::*;
use dbspec::bytes::*;
use dbspec::seams::*;
#[cfg(verus_only)]
use dbspec::serial::lookup;
use vstd::prelude::*;

verus! {

/// A crash recovers `s`.
spec fn only(s: KvMap) -> ISet<Option<KvMap>> {
    iset![Some(s)]
}

pub struct MemKv {
    /// The entries; a deleted key stays as a `None`.
    rows: Batch,
    h: Ghost<History<KvMap>>,
    s: Ghost<KvMap>,
}

impl MemKv {
    pub fn new() -> (r: Self)
        ensures
            r.wf(),
            !r.dead(),
            r.view() == Map::<Bytes, Bytes>::empty(),
    {
        proof {
            lemma_over_empty(Map::empty());
        }
        MemKv { rows: Batch::new(), h: Ghost(Seq::empty().push(only(Map::empty()))), s: Ghost(Map::empty()) }
    }
}

impl Kv for MemKv {
    closed spec fn wf(&self) -> bool {
        self.rows.inv() && durable(self.h@, self.s@)
    }

    closed spec fn view(&self) -> KvMap {
        over(Map::empty(), self.rows@)
    }

    closed spec fn synced(&self) -> KvMap {
        self.s@
    }

    closed spec fn hist(&self) -> History<KvMap> {
        self.h@
    }

    closed spec fn dead(&self) -> bool {
        false
    }

    closed spec fn faulty(&self) -> bool {
        false
    }

    type Made = ();

    closed spec fn made(&self) -> () {
        ()
    }

    /// There is no device to lend.
    type Loan = ();

    closed spec fn lent(&self) -> Option<()> {
        None
    }

    closed spec fn ready(l: ()) -> bool {
        false
    }

    closed spec fn flushed(a: (), b: (), ok: bool) -> bool {
        false
    }

    closed spec fn scrubbed(&self, from: u64, s: Scrub) -> bool {
        s.next is None && s.bad@.len() == 0
    }

    fn check(&self, from: u64, n: u64) -> (r: Scrub) {
        Scrub { next: None, bad: Vec::new(), logged: 0, got: Ghost(Map::empty()) }
    }

    fn keep(&self, pages: usize) {
    }

    fn is_lent(&self) -> (r: bool) {
        false
    }

    fn lend(&mut self) -> (r: Option<()>) {
        None
    }

    fn flush(l: &mut ()) -> (r: Result<(), DbError>) {
        Ok(())
    }

    fn land(&mut self, l: (), r: Result<(), DbError>, from: Ghost<()>) {
    }

    closed spec fn fits(&self, ws: Seq<Write>) -> bool {
        true
    }

    /// Never short of pages: it has none.
    closed spec fn spare(&self) -> int {
        1
    }

    closed spec fn needs(m: KvMap, ws: Seq<Write>) -> nat {
        0
    }

    proof fn lemma_wf(&self) {
    }

    fn get(&self, k: &[u8]) -> (r: Result<Option<Vec<u8>>, DbError>) {
        proof {
            lemma_over(Map::empty(), self.rows@, k@);
        }
        match self.rows.find(k) {
            Some(e) => Ok(copy_opt(&e.1)),
            None => Ok(None),
        }
    }

    fn scan(&self, lo: &[u8], hi: Option<&[u8]>) -> (r: Result<Vec<(Vec<u8>, Vec<u8>)>, DbError>) {
        let none: Vec<(Vec<u8>, Vec<u8>)> = Vec::new();
        proof {
            assert(is_scan(pairs_view(none@), Map::<Bytes, Bytes>::empty(), lo@, opt_view(hi)));
        }
        Ok(merge_scan(none, &self.rows, lo, hi, Ghost(Map::empty())))
    }

    closed spec fn deep(&self) -> nat {
        0
    }

    closed spec fn edge(&self, k: Bytes) -> bool {
        false
    }

    fn chunk(&self, from: &[u8], to: Option<&[u8]>, most: usize) -> (r: Result<Outline, DbError>) {
        let none: Vec<(Vec<u8>, Slot)> = Vec::new();
        let ghost e = Map::<Bytes, Bytes>::empty();
        assert(is_rows(none@, e, from@, opt_view(to)));
        let mut rows = merge(none, &self.rows, from, to, Ghost(e));
        let next = cut(&mut rows, None, most, from, to, Ghost(over(e, self.rows@)));
        Ok(Outline { rows, next, pages: Ghost(0) })
    }

    fn append(&mut self, ws: &Vec<WriteV>) -> (r: Result<Appended, DbError>) {
        let ghost s = self.view();
        let ghost all = writes_view(ws@);
        let mut i = 0;
        let mut olds: Vec<Option<Vec<u8>>> = Vec::with_capacity(ws.len());
        while i < ws.len()
            invariant
                i <= ws@.len(),
                all == writes_view(ws@),
                self.rows.inv(),
                self.h@ == old(self).h@,
                self.s@ == old(self).s@,
                over(Map::empty(), self.rows@) == apply(s, all.take(i as int)),
                olds@.len() == i,
                forall|j: int| 0 <= j < i ==> was(#[trigger] olds@[j]) == lookup(apply(s, all.take(j)), all[j].0),
            decreases ws@.len() - i,
        {
            let ghost w = write_view(ws@[i as int]);
            proof {
                lemma_over_insert(Map::empty(), self.rows@, w.0, w.1);
                assert(all.take(i + 1).drop_last() =~= all.take(i as int));
                assert(all.take(i + 1).last() == w);
            }
            let old = match self.rows.find(&ws[i].0) {
                Some(e) => copy_opt(&e.1),
                None => None,
            };
            proof {
                lemma_over(Map::empty(), self.rows@, w.0);
            }
            olds.push(old);
            self.rows.put(crate::key::copy(&ws[i].0), copy_opt(&ws[i].1));
            i += 1;
        }
        proof {
            assert(all.take(i as int) =~= all);
        }
        Ok(Appended { flushed: false, olds })
    }

    fn sync(&mut self) -> (r: Result<(), DbError>) {
        self.h = Ghost(self.h@.push(only(self.view())));
        self.s = Ghost(self.view());
        assert(only(self.view()).contains(Some(self.view())));
        Ok(())
    }
}

} // verus!
