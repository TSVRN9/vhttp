//! A `Kv` in memory. It shows that the seam this crate stands on can be met, and serves its tests. A "crash" recovers what
//! was last synced, so it is not a database: that is the disk and B-tree layers' work.
use crate::batch::*;
use crate::merge::*;
use crate::model::*;
use crate::range::*;
use dbspec::bytes::*;
use dbspec::seams::*;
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

    closed spec fn fits(&self, ws: Seq<Write>) -> bool {
        true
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
        Ok(merge(none, &self.rows, lo, hi, Ghost(Map::empty())))
    }

    fn seek(&self, from: &[u8]) -> (r: Result<Option<(Vec<u8>, Vec<u8>)>, DbError>) {
        broadcast use crate::key::group_key;

        let ghost e = self.rows.ents@;
        let n = self.rows.ents.len();
        let mut j = self.rows.lower(from);
        proof {
            lemma_set_of(e);
        }
        while j < n
            invariant
                self.rows.inv(),
                e == self.rows.ents@,
                n == e.len(),
                j <= n,
                forall|i: int| 0 <= i < j ==> lex_lt(#[trigger] e[i].0@, from@) || e[i].1 is None,
                forall|i: int| j <= i < n ==> lex_le(from@, #[trigger] e[i].0@),
            decreases n - j,
        {
            if let Some(v) = &self.rows.ents.at(j).1 {
                proof {
                    broadcast use crate::key::group_key;

                    lemma_set_of(e);
                    let m = self.view();
                    let k = e[j as int].0@;
                    assert forall|x: Bytes| #[trigger] m.contains_key(x) && lex_le(from@, x) implies lex_le(k, x) by {
                        let i = choose|i: int| 0 <= i < e.len() && #[trigger] e[i].0@ == x;
                        assert(i > j ==> lex_lt(e[j as int].0@, e[i].0@));
                    }
                    assert(m.contains_pair(k, v@));
                }
                return Ok(Some((crate::key::copy(&self.rows.ents.at(j).0), crate::key::copy(v))));
            }
            j += 1;
        }
        proof {
            lemma_set_of(e);
            let m = self.view();
            assert forall|x: Bytes| #[trigger] m.contains_key(x) implies !lex_le(from@, x) by {
                let i = choose|i: int| 0 <= i < e.len() && #[trigger] e[i].0@ == x;
                assert(lex_lt(e[i].0@, from@));
            }
        }
        Ok(None)
    }

    fn chunk(&self, from: &[u8]) -> (r: Result<Chunk, DbError>) {
        Ok(Chunk { rows: self.scan(from, None)?, next: None })
    }

    fn append(&mut self, ws: &Vec<WriteV>) -> (r: Result<bool, DbError>) {
        let ghost s = self.view();
        let ghost all = writes_view(ws@);
        let mut i = 0;
        while i < ws.len()
            invariant
                i <= ws@.len(),
                all == writes_view(ws@),
                self.rows.inv(),
                self.h@ == old(self).h@,
                self.s@ == old(self).s@,
                over(Map::empty(), self.rows@) == apply(s, all.take(i as int)),
            decreases ws@.len() - i,
        {
            let ghost w = write_view(ws@[i as int]);
            proof {
                lemma_over_insert(Map::empty(), self.rows@, w.0, w.1);
                assert(all.take(i + 1).drop_last() =~= all.take(i as int));
                assert(all.take(i + 1).last() == w);
            }
            self.rows.put(crate::key::copy(&ws[i].0), copy_opt(&ws[i].1));
            i += 1;
        }
        proof {
            assert(all.take(i as int) =~= all);
        }
        Ok(false)
    }

    fn sync(&mut self) -> (r: Result<(), DbError>) {
        self.h = Ghost(self.h@.push(only(self.view())));
        self.s = Ghost(self.view());
        assert(only(self.view()).contains(Some(self.view())));
        Ok(())
    }
}

} // verus!
