//! A verified in-memory `OrderedMap` (a sorted vector): shows that the trait can be implemented, and what the tests run on.
use crate::map::*;
use crate::val::*;
use core::cmp::Ordering;
use vstd::prelude::*;

verus! {

pub struct RefMap {
    ents: Vec<(Vec<u8>, Vec<u8>)>,
}

/// Every key of `RefMap`'s view, at its position.
spec fn at(e: Seq<(Vec<u8>, Vec<u8>)>, i: int) -> Bytes {
    e[i].0@
}

spec fn sorted(e: Seq<(Vec<u8>, Vec<u8>)>) -> bool {
    forall|i: int, j: int| 0 <= i < j < e.len() ==> bytes_lt(#[trigger] at(e, i), #[trigger] at(e, j))
}

spec fn ents_map(e: Seq<(Vec<u8>, Vec<u8>)>) -> Map<Bytes, Bytes>
    decreases e.len(),
{
    if e.len() == 0 {
        Map::empty()
    } else {
        ents_map(e.drop_last()).insert(e.last().0@, e.last().1@)
    }
}

proof fn lemma_ents(e: Seq<(Vec<u8>, Vec<u8>)>)
    requires
        sorted(e),
    ensures
        forall|i: int| 0 <= i < e.len() ==> ents_map(e).dom().contains(#[trigger] at(e, i)) && ents_map(e)[at(e, i)] == e[i].1@,
        forall|k: Bytes| #[trigger] ents_map(e).dom().contains(k) ==> exists|i: int| 0 <= i < e.len() && at(e, i) == k,
    decreases e.len(),
{
    if e.len() > 0 {
        let d = e.drop_last();
        assert forall|i: int, j: int| 0 <= i < j < d.len() implies bytes_lt(#[trigger] at(d, i), #[trigger] at(d, j)) by {
            assert(at(d, i) == at(e, i) && at(d, j) == at(e, j));
        }
        lemma_ents(d);
        assert forall|i: int| 0 <= i < e.len() implies ents_map(e).dom().contains(#[trigger] at(e, i)) && ents_map(e)[at(e, i)]
            == e[i].1@ by {
            if i < d.len() {
                assert(at(d, i) == at(e, i));
                lemma_bytes_eq(at(e, i), at(e, e.len() - 1));
            }
        }
        assert forall|k: Bytes| #[trigger] ents_map(e).dom().contains(k) implies exists|i: int|
            0 <= i < e.len() && at(e, i) == k by {
            if k == e.last().0@ {
                assert(at(e, e.len() - 1) == k);
            } else {
                assert(ents_map(d).dom().contains(k));
                let i = choose|i: int| 0 <= i < d.len() && at(d, i) == k;
                assert(at(e, i) == k);
            }
        }
    }
}

impl RefMap {
    pub closed spec fn ok(&self) -> bool {
        sorted(self.ents@)
    }

    pub fn new() -> (r: Self)
        ensures
            r.inv(),
            !r.failed(),
            r.view() == Map::<Bytes, Bytes>::empty(),
    {
        RefMap { ents: Vec::new() }
    }

    /// The number of entries with a key below `key`.
    fn find(&self, key: &[u8]) -> (r: usize)
        requires
            sorted(self.ents@),
        ensures
            r <= self.ents@.len(),
            forall|i: int| 0 <= i < r ==> bytes_lt(#[trigger] at(self.ents@, i), key@),
            forall|i: int| r <= i < self.ents@.len() ==> bytes_cmp(#[trigger] at(self.ents@, i), key@) != Ordering::Less,
    {
        let mut lo: usize = 0;
        let mut hi: usize = self.ents.len();
        while lo < hi
            invariant
                lo <= hi <= self.ents@.len(),
                sorted(self.ents@),
                forall|i: int| 0 <= i < lo ==> bytes_lt(#[trigger] at(self.ents@, i), key@),
                forall|i: int| hi <= i < self.ents@.len() ==> bytes_cmp(#[trigger] at(self.ents@, i), key@) != Ordering::Less,
            decreases hi - lo,
        {
            let mid = lo + (hi - lo) / 2;
            let c = bytes_cmp_exec(self.ents[mid].0.as_slice(), key);
            assert(c == bytes_cmp(at(self.ents@, mid as int), key@));
            match c {
                Ordering::Less => {
                    assert forall|i: int| 0 <= i < mid + 1 implies bytes_lt(#[trigger] at(self.ents@, i), key@) by {
                        if i < mid {
                            lemma_bytes_trans(at(self.ents@, i), at(self.ents@, mid as int), key@);
                        }
                    }
                    lo = mid + 1;
                },
                _ => {
                    assert forall|i: int| mid <= i < self.ents@.len() implies bytes_cmp(#[trigger] at(self.ents@, i), key@)
                        != Ordering::Less by {
                        if i > mid {
                            lemma_bytes_flip(at(self.ents@, mid as int), key@);
                            lemma_bytes_trans(key@, at(self.ents@, mid as int), at(self.ents@, i));
                            lemma_bytes_flip(key@, at(self.ents@, i));
                        }
                    }
                    hi = mid;
                },
            }
        }
        lo
    }

    /// Where `find` stopped, the key is present exactly when the entry there has it.
    proof fn lemma_find(&self, key: Bytes, r: int)
        requires
            sorted(self.ents@),
            0 <= r <= self.ents@.len(),
            forall|i: int| 0 <= i < r ==> bytes_lt(#[trigger] at(self.ents@, i), key),
            forall|i: int| r <= i < self.ents@.len() ==> bytes_cmp(#[trigger] at(self.ents@, i), key) != Ordering::Less,
        ensures
            ents_map(self.ents@).dom().contains(key) <==> r < self.ents@.len() && at(self.ents@, r) == key,
            forall|i: int| r < i < self.ents@.len() ==> bytes_lt(key, #[trigger] at(self.ents@, i)),
    {
        let e = self.ents@;
        lemma_ents(e);
        assert forall|i: int| r < i < e.len() implies bytes_lt(key, #[trigger] at(e, i)) by {
            assert(bytes_lt(at(e, r), at(e, i)));
            lemma_bytes_flip(at(e, r), key);
            lemma_bytes_trans(key, at(e, r), at(e, i));
        }
        if ents_map(e).dom().contains(key) {
            let i = choose|i: int| 0 <= i < e.len() && at(e, i) == key;
            lemma_bytes_eq(key, key);
        }
    }
}

impl OrderedMap for RefMap {
    type Error = ();

    type Base = ();

    closed spec fn base(&self) -> () {
        ()
    }

    closed spec fn view(&self) -> Map<Bytes, Bytes> {
        ents_map(self.ents@)
    }

    closed spec fn inv(&self) -> bool {
        self.ok()
    }

    closed spec fn failed(&self) -> bool {
        false
    }

    fn get(&mut self, key: &[u8]) -> (r: Result<Option<Vec<u8>>, ()>) {
        let p = self.find(key);
        proof {
            lemma_ents(self.ents@);
            self.lemma_find(key@, p as int);
            if p < self.ents@.len() {
                lemma_bytes_eq(at(self.ents@, p as int), key@);
            }
        }
        if p < self.ents.len() {
            if let Ordering::Equal = bytes_cmp_exec(self.ents[p].0.as_slice(), key) {
                return Ok(Some(copy_bytes(self.ents[p].1.as_slice())));
            }
        }
        Ok(None)
    }

    fn seek(&mut self, from: &[u8]) -> (r: Result<Option<(Vec<u8>, Vec<u8>)>, ()>) {
        let p = self.find(from);
        let ghost e = self.ents@;
        proof {
            lemma_ents(e);
            assert forall|j: Bytes| #[trigger] ents_map(e).dom().contains(j) implies if bytes_cmp(from@, j) == Ordering::Greater {
                true
            } else {
                p < e.len() && bytes_cmp(at(e, p as int), j) != Ordering::Greater
            } by {
                let i = choose|i: int| 0 <= i < e.len() && at(e, i) == j;
                lemma_bytes_flip(j, from@);
                lemma_bytes_eq(j, j);
                if i > p {
                    assert(bytes_lt(at(e, p as int), at(e, i)));
                }
            }
        }
        if p < self.ents.len() {
            proof {
                assert(bytes_cmp(at(e, p as int), from@) != Ordering::Less);
                lemma_bytes_flip(at(e, p as int), from@);
            }
            Ok(Some((copy_bytes(self.ents[p].0.as_slice()), copy_bytes(self.ents[p].1.as_slice()))))
        } else {
            Ok(None)
        }
    }

    fn put(&mut self, key: &[u8], val: &[u8]) -> (r: Result<(), ()>) {
        self.delete(key)?;
        let p = self.find(key);
        let ghost e = self.ents@;
        let k = copy_bytes(key);
        let v = copy_bytes(val);
        self.ents.insert(p, (k, v));
        proof {
            let n = self.ents@;
            let s = RefMap { ents: self.ents };
            assert(!ents_map(e).dom().contains(key@));
            lemma_ents(e);
            assert forall|i: int| p <= i < e.len() implies bytes_lt(key@, #[trigger] at(e, i)) by {
                lemma_bytes_flip(at(e, i), key@);
                lemma_bytes_eq(at(e, i), key@);
                assert(ents_map(e).dom().contains(at(e, i)));
            }
            assert forall|i: int| 0 <= i < n.len() implies #[trigger] at(n, i) == if i < p {
                at(e, i)
            } else if i == p {
                key@
            } else {
                at(e, i - 1)
            } by {}
            assert(sorted(n));
            lemma_ents(n);
            let m = ents_map(e).insert(key@, val@);
            assert forall|x: Bytes| #[trigger] ents_map(n).dom().contains(x) <==> m.dom().contains(x) by {
                if ents_map(n).dom().contains(x) {
                    let i = choose|i: int| 0 <= i < n.len() && at(n, i) == x;
                    if i < p {
                        assert(at(e, i) == x);
                    } else if i > p {
                        assert(at(e, i - 1) == x);
                    }
                }
                if m.dom().contains(x) {
                    if x == key@ {
                        assert(at(n, p as int) == x);
                    } else {
                        let i = choose|i: int| 0 <= i < e.len() && at(e, i) == x;
                        assert(at(n, if i < p { i } else { i + 1 }) == x);
                    }
                }
            }
            assert forall|x: Bytes| #[trigger] m.dom().contains(x) implies ents_map(n)[x] == m[x] by {
                if x == key@ {
                    assert(at(n, p as int) == x);
                } else {
                    let i = choose|i: int| 0 <= i < e.len() && at(e, i) == x;
                    assert(at(n, if i < p { i } else { i + 1 }) == x);
                }
            }
            assert(ents_map(n) =~= m);
        }
        Ok(())
    }

    fn delete(&mut self, key: &[u8]) -> (r: Result<(), ()>) {
        let p = self.find(key);
        let ghost e = self.ents@;
        proof {
            lemma_ents(e);
            self.lemma_find(key@, p as int);
            if p < e.len() {
                lemma_bytes_eq(at(e, p as int), key@);
            }
        }
        if p < self.ents.len() {
            if let Ordering::Equal = bytes_cmp_exec(self.ents[p].0.as_slice(), key) {
                self.ents.remove(p);
                proof {
                    let n = self.ents@;
                    assert forall|i: int| 0 <= i < n.len() implies #[trigger] at(n, i) == if i < p {
                        at(e, i)
                    } else {
                        at(e, i + 1)
                    } by {}
                    assert(sorted(n));
                    lemma_ents(n);
                    lemma_ents(e);
                    let m = ents_map(e).remove(key@);
                    assert forall|x: Bytes| #[trigger] ents_map(n).dom().contains(x) <==> m.dom().contains(x) by {
                        if ents_map(n).dom().contains(x) {
                            let i = choose|i: int| 0 <= i < n.len() && at(n, i) == x;
                            let i2 = if i < p { i } else { i + 1 };
                            assert(at(e, i2) == x);
                            lemma_bytes_eq(x, key@);
                        }
                        if m.dom().contains(x) {
                            let i = choose|i: int| 0 <= i < e.len() && at(e, i) == x;
                            assert(at(n, if i < p { i } else { i - 1 }) == x);
                        }
                    }
                    assert forall|x: Bytes| #[trigger] m.dom().contains(x) implies ents_map(n)[x] == m[x] by {
                        let i = choose|i: int| 0 <= i < e.len() && at(e, i) == x;
                        assert(at(n, if i < p { i } else { i - 1 }) == x);
                    }
                    assert(ents_map(n) =~= m);
                }
                return Ok(());
            }
        }
        assert(ents_map(e).remove(key@) =~= ents_map(e));
        Ok(())
    }
}

} // verus!
