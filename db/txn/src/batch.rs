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

/// What there was at a key before a write to it: no write, or this one.
pub type Before = (Vec<u8>, Option<Option<Vec<u8>>>);

/// `w` with one key as it was.
pub open spec fn undo1(w: Writes, b: Before) -> Writes {
    match b.1 {
        None => w.remove(b.0@),
        Some(v) => w.insert(b.0@, val_view(v)),
    }
}

/// `w` with every key of `u` as it was, the newest first.
pub open spec fn undo(w: Writes, u: Seq<Before>) -> Writes
    decreases u.len(),
{
    if u.len() == 0 {
        w
    } else {
        undo(undo1(w, u.last()), u.drop_last())
    }
}

impl Batch {
    /// Takes the write to `key` out, if there is one.
    pub fn take(&mut self, key: &[u8]) -> (r: Option<WriteV>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self)@ == old(self)@.remove(key@),
            r is Some == old(self)@.dom().contains(key@),
            r matches Some(e) ==> e.0@ == key@ && val_view(e.1) == old(self)@[key@],
    {
        broadcast use group_key;

        let n = self.lower(key);
        let ghost s0 = self.ents@;
        proof {
            lemma_set_of(s0);
        }
        if n < self.ents.len() && matches!(cmp(&self.ents.at(n).0, key), Ord3::Same) {
            let e = self.ents.remove(n);
            proof {
                let s1 = self.ents@;
                assert(forall|i: int| 0 <= i < n ==> s1[i] == s0[i]);
                assert(forall|i: int| n <= i < s1.len() ==> s1[i] == s0[i + 1]);
                lemma_taken(s0, s1, key@, n as int);
            }
            Some(e)
        } else {
            proof {
                if self@.dom().contains(key@) {
                    let i = choose|i: int| 0 <= i < self.ents@.len() && #[trigger] self.ents@[i].0@ == key@;
                    assert(i > n ==> lex_lt(self.ents@[n as int].0@, self.ents@[i].0@));
                }
                assert(self@.remove(key@) =~= self@);
            }
            None
        }
    }

    /// `put` that notes in `u` what it replaced.
    pub fn put_noting(&mut self, key: Vec<u8>, val: Option<Vec<u8>>, u: &mut Vec<Before>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self)@ == old(self)@.insert(key@, val_view(val)),
            undo(final(self)@, final(u)@) == undo(old(self)@, old(u)@),
    {
        let ghost w = self@;
        let was = match self.take(&key) {
            Some(e) => (e.0, Some(e.1)),
            None => (copy(&key), None),
        };
        u.push(was);
        self.put(key, val);
        proof {
            assert(self@ =~= w.insert(key@, val_view(val)));
            assert(u@.drop_last() =~= old(u)@);
            assert(undo1(self@, was) =~= w);
        }
    }

    /// Back to where `u` starts.
    pub fn restore(&mut self, u: Vec<Before>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self)@ == undo(old(self)@, u@),
    {
        let mut u = u;
        let ghost end = undo(self@, u@);
        while u.len() > 0
            invariant
                self.inv(),
                undo(self@, u@) == end,
            decreases u.len(),
        {
            let ghost (w, s) = (self@, u@);
            let b = u.pop();
            assert(u@ =~= s.drop_last());
            if let Some((k, v)) = b {
                match v {
                    None => {
                        let _x = self.take(&k);
                    },
                    Some(v) => self.put(k, v),
                }
            }
        }
    }
}

proof fn lemma_taken(s0: Seq<WriteV>, s1: Seq<WriteV>, k: Bytes, n: int)
    requires
        sorted(s0),
        0 <= n < s0.len(),
        s0[n].0@ == k,
        s1.len() == s0.len() - 1,
        forall|i: int| 0 <= i < n ==> s1[i] == s0[i],
        forall|i: int| n <= i < s1.len() ==> s1[i] == s0[i + 1],
    ensures
        sorted(s1),
        set_of(s1) == set_of(s0).remove(k),
{
    broadcast use group_key;

    lemma_set_of(s0);
    lemma_set_of(s1);
    let a = set_of(s1);
    let b = set_of(s0).remove(k);
    assert forall|x: Bytes| a.dom().contains(x) implies b.dom().contains(x) && #[trigger] a[x] == b[x] by {
        let i = choose|i: int| 0 <= i < s1.len() && #[trigger] s1[i].0@ == x;
        let j = if i < n { i } else { i + 1 };
        assert(s0[j].0@ == x);
        assert(if j < n { lex_lt(s0[j].0@, s0[n].0@) } else { lex_lt(s0[n].0@, s0[j].0@) });
    }
    assert forall|x: Bytes| b.dom().contains(x) implies a.dom().contains(x) by {
        let i = choose|i: int| 0 <= i < s0.len() && #[trigger] s0[i].0@ == x;
        let j = if i < n { i } else { i - 1 };
        assert(s1[j] == s0[i]);
        assert(s1[j].0@ == x);
    }
    assert(a =~= b);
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

// ---- two lists of old values as one ----

/// `a` and `b` as one: where both have a key, `a` has the say.
pub open spec fn is_fold(u: Writes, a: Writes, b: Writes) -> bool {
    forall|k: Bytes| #![trigger u.dom().contains(k)]
        (u.dom().contains(k) <==> a.dom().contains(k) || b.dom().contains(k)) && (u.dom().contains(k) ==> u[k] == (
        if a.dom().contains(k) {
            a[k]
        } else {
            b[k]
        }))
}

/// The shorter one is put into the longer one, so an entry moves only into a list of at least twice the length it was in.
pub fn fold(a: Batch, b: Batch) -> (u: Batch)
    requires
        a.inv(),
        b.inv(),
    ensures
        u.inv(),
        is_fold(u@, a@, b@),
{
    if a.ents.len() <= b.ents.len() {
        let ghost e = a.ents@;
        let ghost n = e.len();
        let mut xs = a.ents.into_vec();
        let mut u = b;
        proof {
            lemma_set_of(e);
        }
        while xs.len() > 0
            invariant
                u.inv(),
                a@ == set_of(e),
                n == e.len(),
                xs@.len() <= n,
                xs@ == e.take(xs@.len() as int),
                forall|i: int| 0 <= i < n ==> a@.dom().contains(#[trigger] e[i].0@) && a@[e[i].0@] == val_view(e[i].1),
                forall|k: Bytes| #![trigger u@.dom().contains(k)]
                    (u@.dom().contains(k) <==> b@.dom().contains(k) || exists|i: int| xs@.len() <= i < n && #[trigger] e[i].0@ == k)
                        && ((exists|i: int| xs@.len() <= i < n && #[trigger] e[i].0@ == k) ==> u@[k] == a@[k]) && (!(exists|
                        i: int,
                    |
                        xs@.len() <= i < n && #[trigger] e[i].0@ == k) ==> u@[k] == b@[k]),
            decreases xs@.len(),
        {
            let ghost u0 = u@;
            let ghost m = xs@.len() as int;
            if let Some((k, v)) = xs.pop() {
                assert(e[m - 1] == (k, v));
                u.put(k, v);
                proof {
                    assert forall|x: Bytes| #![trigger u@.dom().contains(x)]
                        (exists|i: int| m - 1 <= i < n && #[trigger] e[i].0@ == x) == (x == k@ || exists|i: int|
                            m <= i < n && #[trigger] e[i].0@ == x) by {
                        assert(e[m - 1].0@ == k@);
                    }
                    assert forall|x: Bytes| #[trigger] u@.dom().contains(x) == (x == k@ || u0.dom().contains(x)) by {}
                }
            }
        }
        u
    } else {
        let ghost e = b.ents@;
        let ghost n = e.len();
        let mut xs = b.ents.into_vec();
        let mut u = a;
        proof {
            lemma_set_of(e);
        }
        while xs.len() > 0
            invariant
                u.inv(),
                b@ == set_of(e),
                n == e.len(),
                xs@.len() <= n,
                xs@ == e.take(xs@.len() as int),
                forall|i: int| 0 <= i < n ==> b@.dom().contains(#[trigger] e[i].0@) && b@[e[i].0@] == val_view(e[i].1),
                forall|k: Bytes| #![trigger u@.dom().contains(k)]
                    (u@.dom().contains(k) <==> a@.dom().contains(k) || exists|i: int| xs@.len() <= i < n && #[trigger] e[i].0@ == k)
                        && (a@.dom().contains(k) ==> u@[k] == a@[k]) && (!a@.dom().contains(k) && u@.dom().contains(k) ==> u@[k]
                        == b@[k]),
            decreases xs@.len(),
        {
            let ghost u0 = u@;
            let ghost m = xs@.len() as int;
            if let Some((k, v)) = xs.pop() {
                assert(e[m - 1] == (k, v));
                let new = u.find(&k).is_none();
                if new {
                    u.put(k, v);
                }
                proof {
                    assert forall|x: Bytes| #![trigger u@.dom().contains(x)]
                        (exists|i: int| m - 1 <= i < n && #[trigger] e[i].0@ == x) == (x == k@ || exists|i: int|
                            m <= i < n && #[trigger] e[i].0@ == x) by {
                        assert(e[m - 1].0@ == k@);
                    }
                    assert forall|x: Bytes| #[trigger] u@.dom().contains(x) == (x == k@ || u0.dom().contains(x)) by {}
                }
            }
        }
        u
    }
}

} // verus!
