//! A write set as a list sorted by key: what a transaction buffers and what one commit hands to the store.
use crate::key::*;
use crate::model::*;
use crate::range::*;
use crate::runs::*;
use dbspec::bytes::*;
use dbspec::seams::*;
use vstd::prelude::*;

verus! {

pub struct Batch {
    pub ents: Runs<WriteV>,
}

pub open spec fn val_view(o: Option<Vec<u8>>) -> Option<Bytes> {
    match o {
        Some(v) => Some(v@),
        None => None,
    }
}

pub open spec fn sorted(s: Seq<WriteV>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> lex_lt(#[trigger] s[i].0@, #[trigger] s[j].0@)
}

/// The write set of a sorted vector.
pub open spec fn set_of(s: Seq<WriteV>) -> Writes
    decreases s.len(),
{
    if s.len() == 0 {
        Map::empty()
    } else {
        set_of(s.drop_last()).insert(s.last().0@, val_view(s.last().1))
    }
}

pub proof fn lemma_set_of(s: Seq<WriteV>)
    requires
        sorted(s),
    ensures
        forall|i: int|
            0 <= i < s.len() ==> set_of(s).dom().contains(#[trigger] s[i].0@) && set_of(s)[s[i].0@] == val_view(
                s[i].1,
            ),
        forall|k: Bytes| #[trigger]
            set_of(s).dom().contains(k) ==> exists|i: int| 0 <= i < s.len() && #[trigger] s[i].0@ == k,
    decreases s.len(),
{
    broadcast use group_key;

    if s.len() > 0 {
        let p = s.drop_last();
        assert(forall|i: int| 0 <= i < p.len() ==> p[i] == s[i]);
        lemma_set_of(p);
        assert forall|i: int| 0 <= i < s.len() implies set_of(s).dom().contains(#[trigger] s[i].0@) && set_of(
            s,
        )[s[i].0@] == val_view(s[i].1) by {
            if i < p.len() {
                assert(p[i].0@ == s[i].0@);
                assert(lex_lt(s[i].0@, s[p.len() as int].0@));
            }
        }
        assert forall|k: Bytes| #[trigger] set_of(s).dom().contains(k) implies exists|i: int|
            0 <= i < s.len() && #[trigger] s[i].0@ == k by {
            if k == s.last().0@ {
                assert(s[s.len() - 1].0@ == k);
            } else {
                let i = choose|i: int| 0 <= i < p.len() && #[trigger] p[i].0@ == k;
                assert(s[i].0@ == k);
            }
        }
    }
}

/// As a list of writes, the vector is its write set.
pub proof fn lemma_last_writes(e: Seq<WriteV>)
    ensures
        last_writes(writes_view(e)) == set_of(e),
    decreases e.len(),
{
    if e.len() > 0 {
        lemma_last_writes(e.drop_last());
        assert(writes_view(e).drop_last() =~= writes_view(e.drop_last()));
        assert(writes_view(e).last() == write_view(e.last()));
    }
}

impl View for Batch {
    type V = Writes;

    open spec fn view(&self) -> Writes {
        set_of(self.ents@)
    }
}

impl Batch {
    pub open spec fn inv(&self) -> bool {
        &&& self.ents.wf()
        &&& sorted(self.ents@)
    }

    pub fn new() -> (r: Batch)
        ensures
            r.inv(),
            r@ == Map::<Bytes, Option<Bytes>>::empty(),
    {
        Batch { ents: Runs::new() }
    }

    pub fn is_empty(&self) -> (b: bool)
        requires
            self.inv(),
        ensures
            b == (self@ == Map::<Bytes, Option<Bytes>>::empty()),
    {
        proof {
            lemma_set_of(self.ents@);
            if self.ents@.len() > 0 {
                assert(self@.dom().contains(self.ents@[0].0@));
            }
        }
        self.ents.len() == 0
    }

    /// The index of the first entry whose key is not below `k`.
    pub fn lower(&self, k: &[u8]) -> (n: usize)
        requires
            self.inv(),
        ensures
            n <= self.ents@.len(),
            forall|i: int| 0 <= i < n ==> lex_lt(#[trigger] self.ents@[i].0@, k@),
            forall|i: int| n <= i < self.ents@.len() ==> lex_le(k@, #[trigger] self.ents@[i].0@),
    {
        broadcast use group_key;

        let n = self.ents.len();
        // appending in key order is the common case
        if n == 0 || matches!(cmp(&self.ents.at(n - 1).0, k), Ord3::Less) {
            return n;
        }
        let mut lo = 0usize;
        let mut hi = n;
        while lo < hi
            invariant
                self.inv(),
                lo <= hi <= n == self.ents@.len(),
                forall|i: int| 0 <= i < lo ==> lex_lt(#[trigger] self.ents@[i].0@, k@),
                forall|i: int| hi <= i < n ==> lex_le(k@, #[trigger] self.ents@[i].0@),
            decreases hi - lo,
        {
            broadcast use group_key;

            let mid = lo + (hi - lo) / 2;
            match cmp(&self.ents.at(mid).0, k) {
                Ord3::Less => {
                    assert forall|i: int| 0 <= i < mid + 1 implies lex_lt(#[trigger] self.ents@[i].0@, k@) by {
                        assert(i < mid ==> lex_lt(self.ents@[i].0@, self.ents@[mid as int].0@));
                    }
                    lo = mid + 1;
                },
                _ => {
                    proof {
                        lemma_lex_total(self.ents@[mid as int].0@, k@);
                    }
                    assert forall|i: int| mid <= i < n implies lex_le(k@, #[trigger] self.ents@[i].0@) by {
                        assert(i > mid ==> lex_lt(self.ents@[mid as int].0@, self.ents@[i].0@));
                    }
                    hi = mid;
                },
            }
        }
        lo
    }

    /// The write to `k`, if any.
    pub fn find(&self, k: &[u8]) -> (r: Option<&WriteV>)
        requires
            self.inv(),
        ensures
            r is Some == self@.dom().contains(k@),
            r is Some ==> (r->0).0@ == k@ && val_view((r->0).1) == self@[k@],
    {
        broadcast use group_key;

        let n = self.lower(k);
        proof {
            lemma_set_of(self.ents@);
        }
        if n < self.ents.len() && matches!(cmp(&self.ents.at(n).0, k), Ord3::Same) {
            Some(self.ents.at(n))
        } else {
            proof {
                if self@.dom().contains(k@) {
                    let i = choose|i: int| 0 <= i < self.ents@.len() && #[trigger] self.ents@[i].0@ == k@;
                    assert(i > n ==> lex_lt(self.ents@[n as int].0@, self.ents@[i].0@));
                }
            }
            None
        }
    }

    /// Whether some write has its key in `r`.
    pub fn touches(&self, r: &KeyRange) -> (b: bool)
        requires
            self.inv(),
        ensures
            b == (exists|k: Bytes| #[trigger] self@.dom().contains(k) && r.has(k)),
    {
        broadcast use group_key;

        let n = self.lower(&r.lo);
        proof {
            lemma_set_of(self.ents@);
        }
        if n < self.ents.len() && r.below(&self.ents.at(n).0) {
            proof {
                assert(self@.dom().contains(self.ents@[n as int].0@));
                assert(r.has(self.ents@[n as int].0@));
            }
            true
        } else {
            proof {
                assert forall|k: Bytes| #[trigger] self@.dom().contains(k) implies !r.has(k) by {
                    let i = choose|i: int| 0 <= i < self.ents@.len() && #[trigger] self.ents@[i].0@ == k;
                    assert(i > n ==> lex_lt(self.ents@[n as int].0@, self.ents@[i].0@));
                }
            }
            false
        }
    }

    /// Records a write; it replaces an earlier one to the same key.
    pub fn put(&mut self, key: Vec<u8>, val: Option<Vec<u8>>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self)@ == old(self)@.insert(key@, val_view(val)),
    {
        broadcast use group_key;

        let n = self.lower(&key);
        let ghost s0 = self.ents@;
        let ghost k = key@;
        let ghost v = val_view(val);
        if n < self.ents.len() && matches!(cmp(&self.ents.at(n).0, &key), Ord3::Same) {
            self.ents.set(n, (key, val));
            proof {
                let s1 = self.ents@;
                assert(forall|i: int| 0 <= i < s0.len() && i != n ==> s1[i] == s0[i]);
                assert(forall|i: int| 0 <= i < s0.len() ==> #[trigger] s1[i].0@ == s0[i].0@);
                assert(sorted(s1));
                lemma_put(s0, s1, k, v, n as int, false);
            }
        } else {
            self.ents.insert(n, (key, val));
            proof {
                let s1 = self.ents@;
                assert(forall|i: int| 0 <= i < n ==> s1[i] == s0[i]);
                assert(forall|i: int| n < i < s1.len() ==> s1[i] == s0[i - 1]);
                assert forall|i: int, j: int| 0 <= i < j < s1.len() implies lex_lt(
                    #[trigger] s1[i].0@,
                    #[trigger] s1[j].0@,
                ) by {
                    if n < s0.len() {
                        assert(lex_lt(k, s0[n as int].0@));
                    }
                }
                lemma_put(s0, s1, k, v, n as int, true);
            }
        }
    }
}

proof fn lemma_put(s0: Seq<WriteV>, s1: Seq<WriteV>, k: Bytes, v: Option<Bytes>, n: int, grew: bool)
    requires
        sorted(s0),
        sorted(s1),
        0 <= n < s1.len(),
        s1[n].0@ == k,
        val_view(s1[n].1) == v,
        s1.len() == s0.len() + if grew { 1int } else { 0 },
        !grew ==> s0[n].0@ == k,
        forall|i: int| 0 <= i < n ==> s1[i] == s0[i],
        forall|i: int| n < i < s1.len() ==> s1[i] == s0[if grew { i - 1 } else { i }],
    ensures
        set_of(s1) == set_of(s0).insert(k, v),
{
    broadcast use group_key;

    lemma_set_of(s0);
    lemma_set_of(s1);
    let a = set_of(s1);
    let b = set_of(s0).insert(k, v);
    assert forall|x: Bytes| a.dom().contains(x) implies b.dom().contains(x) && #[trigger] a[x] == b[x] by {
        let i = choose|i: int| 0 <= i < s1.len() && #[trigger] s1[i].0@ == x;
        if i < n {
            assert(s0[i].0@ == x);
            assert(lex_lt(s1[i].0@, s1[n].0@));
        } else if i > n {
            assert(s0[if grew { i - 1 } else { i }].0@ == x);
            assert(lex_lt(s1[n].0@, s1[i].0@));
        }
    }
    assert forall|x: Bytes| b.dom().contains(x) implies a.dom().contains(x) by {
        if x != k {
            let i = choose|i: int| 0 <= i < s0.len() && #[trigger] s0[i].0@ == x;
            let j = if i < n || !grew { i } else { i + 1 };
            assert(s1[j] == s0[i]);
            assert(s1[j].0@ == x);
        }
    }
    assert(a =~= b);
}

} // verus!
