//! `VersionedStore` on `dbspec::seams::Kv`. The `Kv` holds the newest version and its atomic batch is the commit log, and a version
//! is durable when the `Kv` has synced its batch (`dur`). The older versions that open snapshots still read are kept in memory
//! as undo records, one per commit: what each key it wrote held before (as InnoDB does; a crash needs none of them).
use crate::batch::*;
use crate::key::*;
use crate::merge::*;
use crate::model::*;
use crate::range::*;
use crate::runs::*;
use crate::seek::*;
use crate::store::*;
use dbspec::bytes::*;
use dbspec::seams::*;
use dbspec::serial::*;
use vstd::prelude::*;

verus! {

pub struct Mvcc<K: Kv> {
    kv: K,
    base: u64,
    /// `undo[i]` leads from version `base + i + 1` back to `base + i`.
    undo: Vec<Batch>,
    dead: bool,
    /// The newest durable version, at most: exactly, while the store is in use.
    dur: u64,
    v: Ghost<StoreView>,
}

/// The keys of `m` at and after `from`.
spec fn from_on(m: KvMap, from: Bytes) -> Set<Bytes> {
    m.dom().filter(|k: Bytes| lex_le(from, k))
}

/// They are fewer beyond one of them.
proof fn lemma_from_on(m: KvMap, from: Bytes, k: Bytes, next: Bytes)
    requires
        m.contains_key(k),
        in_range(k, from, Some(next)),
        lex_lt(from, next),
    ensures
        from_on(m, next).len() < from_on(m, from).len(),
{
    broadcast use group_key;

    let (a, b) = (from_on(m, next), from_on(m, from));
    assert forall|x: Bytes| #[trigger] a.contains(x) implies b.remove(k).contains(x) by {}
    assert(b.contains(k));
    vstd::set_lib::lemma_len_subset(a, b.remove(k));
}

/// Writing back what each written key held restores the contents.
proof fn lemma_undo(s: KvMap, e: Seq<WriteV>, u: Seq<WriteV>)
    requires
        sorted(e),
        u.len() == e.len(),
        forall|i: int|
            0 <= i < e.len() ==> (#[trigger] u[i]).0@ == e[i].0@ && val_view(u[i].1) == lookup(s, e[i].0@),
    ensures
        sorted(u),
        set_of(u).dom() == set_of(e).dom(),
        over(over(s, set_of(e)), set_of(u)) == s,
{
    assert forall|i: int, j: int| 0 <= i < j < u.len() implies lex_lt(#[trigger] u[i].0@, #[trigger] u[j].0@) by {
        assert(lex_lt(e[i].0@, e[j].0@));
    }
    lemma_set_of(e);
    lemma_set_of(u);
    let (a, b) = (set_of(e), set_of(u));
    assert forall|k: Bytes| a.dom().contains(k) <==> b.dom().contains(k) by {
        if a.dom().contains(k) {
            let i = choose|i: int| 0 <= i < e.len() && #[trigger] e[i].0@ == k;
            assert(u[i].0@ == k);
        }
        if b.dom().contains(k) {
            let i = choose|i: int| 0 <= i < u.len() && #[trigger] u[i].0@ == k;
            assert(e[i].0@ == k);
        }
    }
    assert(a.dom() =~= b.dom());
    let t = over(over(s, a), b);
    assert forall|k: Bytes| #[trigger] lookup(t, k) == lookup(s, k) by {
        lemma_over(over(s, a), b, k);
        lemma_over(s, a, k);
        if b.dom().contains(k) {
            let i = choose|i: int| 0 <= i < u.len() && #[trigger] u[i].0@ == k;
            assert(b[k] == val_view(u[i].1));
        }
    }
    lemma_map_ext(t, s);
}

/// The keys of the undo records from `i` on.
spec fn undo_keys(u: Seq<Batch>, i: int) -> Set<Bytes>
    decreases u.len() - i,
{
    if i < 0 || i >= u.len() {
        Set::empty()
    } else {
        u[i]@.dom().union(undo_keys(u, i + 1))
    }
}

proof fn lemma_undo_keys(u: Seq<Batch>, i: int, k: Bytes)
    requires
        0 <= i,
    ensures
        undo_keys(u, i).contains(k) <==> exists|j: int| i <= j < u.len() && (#[trigger] u[j])@.dom().contains(k),
    decreases u.len() - i,
{
    if i < u.len() {
        lemma_undo_keys(u, i + 1, k);
        if exists|j: int| i <= j < u.len() && (#[trigger] u[j])@.dom().contains(k) {
            let j = choose|j: int| i <= j < u.len() && (#[trigger] u[j])@.dom().contains(k);
            assert(j == i || i + 1 <= j);
        }
    }
}

/// The keys of `d` at or after `cur`: what a seek still has to look at.
spec fn ahead(d: Set<Bytes>, cur: Bytes) -> Set<Bytes> {
    d.filter(|k: Bytes| lex_le(cur, k))
}

/// Passing `k` leaves fewer.
proof fn lemma_ahead(d: Set<Bytes>, cur: Bytes, k: Bytes)
    requires
        d.contains(k),
        lex_le(cur, k),
    ensures
        ahead(d, succ(k)).len() < ahead(d, cur).len(),
{
    broadcast use group_key;

    let (a, b) = (ahead(d, cur), ahead(d, succ(k)));
    lemma_succ(k, k);
    assert forall|x: Bytes| b.contains(x) implies #[trigger] a.remove(k).contains(x) by {}
    vstd::set_lib::lemma_len_subset(b, a.remove(k));
}

impl<K: Kv> Mvcc<K> {
    /// A key no undo record from `i` on mentions reads the same at version `base + i` as now.
    proof fn lemma_no_undo(&self, i: int, k: Bytes)
        requires
            self.ok(),
            !self.v@.dead,
            0 <= i <= self.undo@.len(),
            !undo_keys(self.undo@, i).contains(k),
        ensures
            lookup(self.v@.at(self.v@.base + i), k) == lookup(self.kv.view(), k),
        decreases self.undo@.len() - i,
    {
        if i < self.undo@.len() {
            self.lemma_no_undo(i + 1, k);
            assert(self.undoes(i));
            lemma_over(self.v@.at(self.v@.base + i + 1), self.undo@[i]@, k);
        }
    }

    /// The least key at or after `cur` of `a` and of the undo records from `i0` on.
    fn candidate(&self, i0: usize, cur: &[u8], a: &Option<(Vec<u8>, Vec<u8>)>) -> (c: Option<Vec<u8>>)
        requires
            self.ok(),
            i0 <= self.undo@.len(),
            at_least(pair_view(*a), cur@),
        ensures
            c matches Some(k) ==> {
                &&& lex_le(cur@, k@)
                &&& at_least(pair_view(*a), k@)
                &&& (a is Some && (a->0).0@ == k@) || undo_keys(self.undo@, i0 as int).contains(k@)
                &&& forall|x: Bytes| #[trigger] undo_keys(self.undo@, i0 as int).contains(x) && lex_le(cur@, x) ==> lex_le(k@, x)
            },
            c is None ==> a is None && forall|x: Bytes| #[trigger]
                undo_keys(self.undo@, i0 as int).contains(x) ==> !lex_le(cur@, x),
    {
        broadcast use group_key;

        let n = self.undo.len();
        let mut c: Option<Vec<u8>> = match a {
            Some(e) => Some(copy(&e.0)),
            None => None,
        };
        let mut i = i0;
        while i < n
            invariant
                self.ok(),
                n == self.undo@.len(),
                i0 <= i <= n,
                at_least(pair_view(*a), cur@),
                c matches Some(k) ==> {
                    &&& lex_le(cur@, k@)
                    &&& at_least(pair_view(*a), k@)
                    &&& (a is Some && (a->0).0@ == k@) || exists|j: int| i0 <= j < i && (#[trigger] self.undo@[j])@.dom().contains(k@)
                    &&& forall|j: int, x: Bytes|
                        i0 <= j < i && #[trigger] self.undo@[j]@.dom().contains(x) && lex_le(cur@, x) ==> lex_le(k@, x)
                },
                c is None ==> a is None && forall|j: int, x: Bytes|
                    i0 <= j < i && #[trigger] self.undo@[j]@.dom().contains(x) ==> !lex_le(cur@, x),
            decreases n - i,
        {
            broadcast use group_key;

            assert(self.undoes(i as int));
            let b = &self.undo[i];
            let j = b.lower(cur);
            let ghost e = b.ents@;
            proof {
                lemma_set_of(e);
                assert forall|x: Bytes| #[trigger] b@.dom().contains(x) && lex_le(cur@, x) implies j < e.len() && lex_le(
                    e[j as int].0@,
                    x,
                ) by {
                    let y = choose|y: int| 0 <= y < e.len() && #[trigger] e[y].0@ == x;
                    assert(y > j ==> lex_lt(e[j as int].0@, e[y].0@));
                }
            }
            if j < b.ents.len() {
                let better = match &c {
                    Some(k) => matches!(cmp(&b.ents.at(j).0, k), Ord3::Less),
                    None => true,
                };
                if better {
                    c = Some(copy(&b.ents.at(j).0));
                    assert(self.undo@[i as int]@.dom().contains(e[j as int].0@));
                } else {
                    proof {
                        lemma_lex_total(e[j as int].0@, c->0@);
                    }
                }
            }
            i += 1;
        }
        proof {
            assert forall|x: Bytes| #[trigger] undo_keys(self.undo@, i0 as int).contains(x) implies exists|j: int|
                i0 <= j < n && (#[trigger] self.undo@[j])@.dom().contains(x) by {
                lemma_undo_keys(self.undo@, i0 as int, x);
            }
            if c is Some {
                lemma_undo_keys(self.undo@, i0 as int, c->0@);
            }
        }
        c
    }

    spec fn undoes(&self, i: int) -> bool {
        let v = self.v@;
        &&& self.undo@[i].inv()
        &&& self.undo@[i]@.dom() == v.writes[i].dom()
        &&& over(v.at(v.base + i + 1), self.undo@[i]@) == v.at(v.base + i)
    }

    spec fn ok(&self) -> bool {
        let v = self.v@;
        &&& self.kv.wf()
        &&& v.ok()
        &&& v.base == self.base
        &&& v.dead == self.dead
        &&& v.durable == self.dur
        &&& self.undo@.len() == v.writes.len()
        &&& settled(self.kv.hist(), v)
        &&& !v.dead ==> !self.kv.dead() && v.at(v.latest() as int) == self.kv.view() && v.at(v.durable as int) == self.kv.synced()
        &&& forall|i: int| 0 <= i < self.undo@.len() ==> #[trigger] self.undoes(i)
    }

    /// The layer below, for whoever must tie `hist` to the devices.
    pub closed spec fn kv(&self) -> K {
        self.kv
    }

    /// What the `Kv` is known to be while this store is in use.
    pub proof fn lemma_kv(&self)
        requires
            self.inv(),
        ensures
            self.kv().wf(),
            self.kv().hist() == self.hist(),
            !self.view().dead ==> {
                &&& !self.kv().dead()
                &&& self.kv().view() == self.view().at(self.view().latest() as int)
                &&& self.kv().synced() == self.view().at(self.view().durable as int)
            },
    {
    }

    /// The versioned store of what `kv` holds, as version 0.
    pub fn open(kv: K) -> (r: Self)
        requires
            kv.wf(),
            !kv.dead(),
            kv.synced() == kv.view(),
        ensures
            r.inv(),
            !r.view().dead,
            r.view().durable == r.view().latest(),
            r.view().base == r.view().latest(),
            r.view().at(r.view().latest() as int) == kv.view(),
            r.kv() == kv,
            r.hist() == kv.hist(),
    {
        let ghost v = StoreView {
            base: 0,
            state: kv.view(),
            writes: Seq::empty(),
            durable: 0,
            dead: false,
            doubt: None,
        };
        proof {
            kv.lemma_wf();
            assert(v.writes.take(0) =~= Seq::empty());
            assert(v.at(0) == kv.view());
            lemma_settled(kv.hist(), v);
        }
        Mvcc { kv, base: 0, undo: Vec::new(), dead: false, dur: 0, v: Ghost(v) }
    }

    /// What the keys of `w` hold now.
    fn before(&self, w: &Batch) -> (r: Result<Batch, DbError>)
        requires
            self.ok(),
            !self.dead,
            w.inv(),
        ensures
            r is Err ==> self.kv.faulty(),
            r matches Ok(u) ==> u.ents.wf() && u.ents@.len() == w.ents@.len() && forall|i: int|
                0 <= i < w.ents@.len() ==> (#[trigger] u.ents@[i]).0@ == w.ents@[i].0@ && val_view(u.ents@[i].1) == lookup(
                    self.kv.view(),
                    w.ents@[i].0@,
                ),
    {
        let n = w.ents.len();
        let mut ents: Runs<WriteV> = Runs::new();
        let mut j = 0;
        while j < n
            invariant
                self.ok(),
                !self.dead,
                n == w.ents@.len(),
                j <= n,
                w.inv(),
                ents.wf(),
                ents@.len() == j,
                forall|i: int|
                    0 <= i < j ==> (#[trigger] ents@[i]).0@ == w.ents@[i].0@ && val_view(ents@[i].1) == lookup(
                        self.kv.view(),
                        w.ents@[i].0@,
                    ),
            decreases n - j,
        {
            match self.kv.get(&w.ents.at(j).0) {
                Ok(o) => {
                    ents.insert(j, (copy(&w.ents.at(j).0), o));
                },
                Err(e) => return Err(e),
            }
            j += 1;
        }
        Ok(Batch { ents })
    }
}

/// A `Kv` between calls recovers its newest durable version.
proof fn lemma_settled(h: History<KvMap>, v: StoreView)
    requires
        durable(h, v.at(v.durable as int)),
        v.durable <= v.latest(),
    ensures
        settled(h, v),
{
    assert forall|r: Option<KvMap>| #[trigger] h.last().contains(r) implies r is Some && v.may_leave(r->0) by {
        assert(iset![Some(v.at(v.durable as int))].contains(r));
    }
}

/// Forgetting versions that are durable takes nothing from what a crash can leave.
proof fn lemma_settled_forgot(h: History<KvMap>, v: StoreView, ver: int)
    requires
        settled(h, v),
        v.ok(),
        v.base <= ver <= v.durable,
    ensures
        settled(h, v.forgot(ver)),
{
    let f = v.forgot(ver);
    lemma_at_forgot(v, ver);
    assert forall|r: Option<KvMap>| #[trigger] h.last().contains(r) implies r is Some && f.may_leave(r->0) by {
        assert(v.may_leave(r->0));
        if exists|u: int| v.durable <= u <= v.latest() && r->0 == #[trigger] v.at(u) {
            let u = choose|u: int| v.durable <= u <= v.latest() && r->0 == #[trigger] v.at(u);
            assert(f.at(u) == v.at(u));
        }
    }
}

/// An atomic flush is covered by the versions before and after it.
proof fn lemma_covered(h0: History<KvMap>, h1: History<KvMap>, a: StoreView, b: StoreView, s: KvMap, t: KvMap)
    requires
        atomic(h0, h1, s, t),
        a.may_leave(s),
        a.may_leave(t) || b.may_leave(t),
    ensures
        covered(h0, h1, a, b),
{
    assert forall|k: int, r: Option<KvMap>| h0.len() <= k < h1.len() && #[trigger] h1[k].contains(r) implies r is Some && (
    a.may_leave(r->0) || b.may_leave(r->0)) by {
        assert(r == Some(s) || r == Some(t));
    }
}

/// After a covered call that left `a`'s possibilities open, `b` is settled.
proof fn lemma_still_settled(h0: History<KvMap>, h1: History<KvMap>, a: StoreView, b: StoreView)
    requires
        settled(h0, a),
        covered(h0, h1, a, b),
        forall|s: KvMap| #[trigger] a.may_leave(s) ==> b.may_leave(s),
    ensures
        settled(h1, b),
{
    assert forall|r: Option<KvMap>| #[trigger] h1.last().contains(r) implies r is Some && b.may_leave(r->0) by {
        if h1.len() == h0.len() {
            assert(h1[h0.len() - 1] == h0[h0.len() - 1]);
            assert(h0.last().contains(r));
        } else {
            assert(h1[h1.len() - 1].contains(r));
        }
    }
}

impl<K: Kv> VersionedStore for Mvcc<K> {
    closed spec fn view(&self) -> StoreView {
        self.v@
    }

    closed spec fn inv(&self) -> bool {
        self.ok()
    }

    open spec fn hist(&self) -> History<KvMap> {
        self.kv().hist()
    }

    open spec fn faulty(&self) -> bool {
        self.kv().faulty()
    }

    open spec fn fits(&self, ws: Seq<Write>) -> bool {
        self.kv().fits(ws)
    }

    proof fn lemma_ok(&self) {
    }

    fn base(&self) -> (r: u64) {
        self.base
    }

    fn latest(&self) -> (r: u64) {
        self.base + self.undo.len() as u64
    }

    fn durable(&self) -> (r: u64) {
        self.dur
    }

    fn is_dead(&self) -> (r: bool) {
        self.dead
    }

    fn get(&self, key: &[u8], ver: u64) -> (r: Result<Option<Vec<u8>>, DbError>) {
        let ghost v = self.v@;
        let n = self.undo.len();
        let mut i = (ver - self.base) as usize;
        while i < n
            invariant
                self.ok(),
                v == self.v@,
                n == self.undo@.len(),
                i <= n,
                lookup(v.at(ver as int), key@) == lookup(v.at(v.base + i), key@),
            decreases n - i,
        {
            proof {
                assert(self.undoes(i as int));
                lemma_over(v.at(v.base + i + 1), self.undo@[i as int]@, key@);
            }
            if let Some(e) = self.undo[i].find(key) {
                return Ok(copy_opt(&e.1));
            }
            i += 1;
        }
        self.kv.get(key)
    }

    fn scan(&self, lo: &[u8], hi: Option<&[u8]>, ver: u64) -> (r: Result<Vec<(Vec<u8>, Vec<u8>)>, DbError>) {
        let ghost v = self.v@;
        let mut rows = match self.kv.scan(lo, hi) {
            Ok(r) => r,
            Err(e) => return Err(e),
        };
        let i0 = (ver - self.base) as usize;
        let mut i = self.undo.len();
        while i > i0
            invariant
                self.ok(),
                v == self.v@,
                i0 <= i <= self.undo@.len(),
                is_scan(pairs_view(rows@), v.at(v.base + i), lo@, opt_view(hi)),
            decreases i,
        {
            i -= 1;
            proof {
                assert(self.undoes(i as int));
            }
            rows = merge(rows, &self.undo[i], lo, hi, Ghost(v.at(v.base + i + 1)));
        }
        Ok(rows)
    }

    fn seek(&self, from: &[u8], ver: u64) -> (r: Result<Option<(Vec<u8>, Vec<u8>)>, DbError>) {
        let ghost m = self.v@.at(ver as int);
        let len = self.undo.len();
        assert(ver - self.base <= len);
        let i0 = (ver - self.base) as usize;
        let ghost d = undo_keys(self.undo@, i0 as int);
        let mut cur = copy(from);
        let mut a = match self.kv.seek(from) {
            Ok(a) => a,
            Err(e) => return Err(e),
        };
        if i0 == len {
            // nothing is newer than `ver`
            return Ok(a);
        }
        loop
            invariant
                self.ok(),
                !self.dead,
                self.v@.holds(ver as int),
                i0 == ver - self.v@.base,
                m == self.v@.at(ver as int),
                d == undo_keys(self.undo@, i0 as int),
                skipped(m, from@, cur@),
                is_seek(pair_view(a), self.kv.view(), cur@),
            decreases ahead(d, cur@).len(),
        {
            broadcast use group_key;

            let c = self.candidate(i0, &cur, &a);
            proof {
                assert forall|x: Bytes| #[trigger] m.contains_key(x) implies self.kv.view().contains_key(x) || d.contains(x) by {
                    if !d.contains(x) {
                        self.lemma_no_undo(i0 as int, x);
                        assert(lookup(m, x) == lookup(self.kv.view(), x));
                    }
                }
            }
            let k = match c {
                None => return Ok(None),
                Some(k) => k,
            };
            match self.get(&k, ver) {
                Err(e) => return Err(e),
                Ok(Some(v)) => {
                    assert(m.contains_pair(k@, v@));
                    return Ok(Some((k, v)));
                },
                Ok(None) => {},
            }
            // `k` is newer than `ver`
            let next = succ_of(&k);
            proof {
                assert(!m.contains_key(k@));
                if !d.contains(k@) {
                    self.lemma_no_undo(i0 as int, k@);
                    assert(self.kv.view().contains_key(k@));
                }
                lemma_skip(m, from@, cur@, k@);
                lemma_ahead(d, cur@, k@);
                lemma_succ(k@, k@);
            }
            let same = match &a {
                Some(e) => matches!(cmp(&e.0, &k), Ord3::Same),
                None => false,
            };
            if same {
                a = match self.kv.seek(&next) {
                    Ok(a) => a,
                    Err(e) => return Err(e),
                };
            } else {
                proof {
                    if let Some(x) = pair_view(a) {
                        lemma_succ(x.0, k@);
                        lemma_lex_total(x.0, next@);
                    }
                    lemma_seek_on(pair_view(a), self.kv.view(), cur@, next@);
                }
            }
            cur = next;
        }
    }

    closed spec fn left(&self, from: Bytes) -> nat {
        from_on(self.kv.view(), from).len()
    }

    fn chunk(&self, from: &[u8], ver: u64) -> (r: Result<Chunk, DbError>) {
        let ghost v = self.v@;
        let c = self.kv.chunk(from)?;
        let next = c.next;
        let mut rows = c.rows;
        proof {
            if let Some(n) = val_view(next) {
                assert(rows@[0].0@ == pairs_view(rows@)[0].0);
                lemma_from_on(self.kv.view(), from@, rows@[0].0@, n);
            }
        }
        let i0 = (ver - self.base) as usize;
        let mut i = self.undo.len();
        while i > i0
            invariant
                self.ok(),
                v == self.v@,
                i0 <= i <= self.undo@.len(),
                is_scan(pairs_view(rows@), v.at(v.base + i), from@, val_view(next)),
            decreases i,
        {
            i -= 1;
            proof {
                assert(self.undoes(i as int));
            }
            let hi = match &next {
                Some(n) => Some(n.as_slice()),
                None => None,
            };
            rows = merge(rows, &self.undo[i], from, hi, Ghost(v.at(v.base + i + 1)));
        }
        Ok(Chunk { rows, next })
    }

    fn touched(&self, r: &KeyRange, since: u64) -> (b: bool) {
        let ghost v = self.v@;
        let n = self.undo.len();
        let mut i = (since - self.base) as usize;
        let ghost i0 = i as int;
        while i < n
            invariant
                self.ok(),
                v == self.v@,
                n == self.undo@.len(),
                i0 <= i <= n,
                i0 == since - v.base,
                forall|j: int, k: Bytes|
                    i0 <= j < i && #[trigger] v.writes[j].dom().contains(k) ==> !#[trigger] in_range(k, r.lo@, val_view(r.hi)),
            decreases n - i,
        {
            proof {
                assert(self.undoes(i as int));
            }
            if self.undo[i].touches(r) {
                proof {
                    let k = choose|k: Bytes| #[trigger] self.undo@[i as int]@.dom().contains(k) && r.has(k);
                    let w = v.base + i;
                    assert(v.writes[w - v.base].dom().contains(k) && in_range(k, r.lo@, val_view(r.hi)));
                }
                return true;
            }
            i += 1;
        }
        false
    }

    fn append(&mut self, w: Batch) -> (r: Result<(), DbError>) {
        let ghost v = self.v@;
        let ghost s = self.kv.view();
        let ghost s0 = self.kv.synced();
        let ghost dead = StoreView { dead: true, doubt: Some(w@), ..v };
        proof {
            self.kv.lemma_wf();
            assert(v.at(v.latest() as int) == s);
            assert(v.may_leave(s));
            assert(v.at(v.durable as int) == s0);
            assert(v.may_leave(s0));
            assert forall|x: KvMap| #[trigger] v.may_leave(x) implies dead.may_leave(x) by {
                let u = choose|u: int| v.durable <= u <= v.latest() && x == #[trigger] v.at(u);
                assert(dead.at(u) == v.at(u));
            }
            assert(dead.at(v.latest() as int) == s);
            assert(dead.at(v.durable as int) == s0);
        }
        let u = match self.before(&w) {
            Ok(u) => u,
            Err(e) => {
                if matches!(e, DbError::Io) {
                    // the first failure of the device ends the use of it, a read too
                    self.dead = true;
                    self.v = Ghost(dead);
                    proof {
                        lemma_still_settled(self.kv.hist(), self.kv.hist(), v, dead);
                        assert forall|i: int| 0 <= i < self.undo@.len() implies #[trigger] self.undoes(i) by {
                            assert(old(self).undoes(i));
                            assert(dead.at(v.base + i + 1) == v.at(v.base + i + 1));
                            assert(dead.at(v.base + i) == v.at(v.base + i));
                        }
                    }
                }
                return Err(e);
            },
        };
        let ghost t = over(s, w@);
        let ghost next = v.appended(w@);
        proof {
            lemma_last_writes(w.ents@);
            lemma_apply_last(s, writes_view(w.ents@));
            lemma_undo(s, w.ents@, u.ents@);
            lemma_at_appended(v, w@);
            assert(next.at(v.latest() as int + 1) == t);
            assert(v.holds(v.latest() as int) && v.holds(v.durable as int));
            assert(next.at(v.latest() as int) == s && next.at(v.durable as int) == s0);
        }
        let ws = w.ents.into_vec();
        match self.kv.append(&ws) {
            Ok(flushed) => {
                if flushed {
                    self.dur = self.base + self.undo.len() as u64;
                }
                let ghost next = StoreView { durable: self.dur as nat, ..next };
                self.undo.push(u);
                self.v = Ghost(next);
                proof {
                    self.kv.lemma_wf();
                    assert forall|x: int| #[trigger] next.at(x) == v.appended(w@).at(x) by {}
                    lemma_settled(self.kv.hist(), next);
                    lemma_covered(old(self).kv.hist(), self.kv.hist(), v, next, s0, s);
                    assert forall|i: int| 0 <= i < self.undo@.len() implies #[trigger] self.undoes(i) by {
                        if i < v.writes.len() {
                            assert(old(self).undoes(i));
                            assert(v.holds(v.base + i) && v.holds(v.base + i + 1));
                            assert(next.at(v.base + i) == v.at(v.base + i));
                            assert(next.at(v.base + i + 1) == v.at(v.base + i + 1));
                        } else {
                            assert(v.holds(v.latest() as int));
                            assert(next.at(v.latest() as int) == s);
                        }
                    }
                }
                Ok(())
            },
            Err(e) => {
                if matches!(e, DbError::Io) {
                    self.dead = true;
                    self.v = Ghost(dead);
                    proof {
                        lemma_covered(old(self).kv.hist(), self.kv.hist(), v, dead, s0, s);
                        lemma_still_settled(old(self).kv.hist(), self.kv.hist(), v, dead);
                        assert forall|i: int| 0 <= i < self.undo@.len() implies #[trigger] self.undoes(i) by {
                            assert(old(self).undoes(i));
                            assert(dead.at(v.base + i + 1) == v.at(v.base + i + 1));
                            assert(dead.at(v.base + i) == v.at(v.base + i));
                        }
                    }
                } else {
                    proof {
                        assert forall|i: int| 0 <= i < self.undo@.len() implies #[trigger] self.undoes(i) by {
                            assert(old(self).undoes(i));
                        }
                    }
                }
                Err(e)
            },
        }
    }

    fn sync(&mut self) -> (r: Result<(), DbError>) {
        let ghost v = self.v@;
        let ghost (s0, s) = (self.kv.synced(), self.kv.view());
        let r = self.kv.sync();
        if r.is_ok() {
            self.dur = self.base + self.undo.len() as u64;
        } else {
            self.dead = true;
        }
        let ghost n = StoreView { durable: self.dur as nat, dead: self.dead, ..v };
        self.v = Ghost(n);
        proof {
            assert forall|x: int| #[trigger] n.at(x) == v.at(x) by {}
            assert(v.may_leave(s0) && v.may_leave(s)) by {
                assert(v.at(v.durable as int) == s0 && v.at(v.latest() as int) == s);
            }
            lemma_covered(old(self).kv.hist(), self.kv.hist(), v, n, s0, s);
            if r is Ok {
                self.kv.lemma_wf();
                lemma_settled(self.kv.hist(), n);
            } else {
                assert forall|x: KvMap| #[trigger] v.may_leave(x) implies n.may_leave(x) by {
                    let u = choose|u: int| v.durable <= u <= v.latest() && x == #[trigger] v.at(u);
                    assert(n.at(u) == v.at(u));
                }
                lemma_still_settled(old(self).kv.hist(), self.kv.hist(), v, n);
            }
            assert forall|i: int| 0 <= i < self.undo@.len() implies #[trigger] self.undoes(i) by {
                assert(old(self).undoes(i));
                assert(n.at(v.base + i + 1) == v.at(v.base + i + 1) && n.at(v.base + i) == v.at(v.base + i));
            }
        }
        match r {
            Ok(()) => Ok(()),
            Err(e) => Err(e),
        }
    }

    fn forget(&mut self, ver: u64) {
        let ghost v = self.v@;
        let _len = self.undo.len();
        assert(ver - self.base <= _len);
        let n = (ver - self.base) as usize;
        self.undo = self.undo.split_off(n);
        self.base = ver;
        self.v = Ghost(v.forgot(ver as int));
        proof {
            let f = self.v@;
            lemma_at_forgot(v, ver as int);
            assert(self.undo@ =~= old(self).undo@.skip(n as int));
            assert(f.writes =~= v.writes.skip(n as int));
            assert forall|i: int| 0 <= i < self.undo@.len() implies #[trigger] self.undoes(i) by {
                assert(old(self).undoes(n + i));
                assert(f.base + i + 1 <= f.latest());
                assert(f.at(f.base + i) == v.at(v.base + (n + i)));
                assert(f.at(f.base + i + 1) == v.at(v.base + (n + i) + 1));
                assert(f.writes[i] == v.writes[n + i]);
            }
            assert(f.at(f.latest() as int) == v.at(v.latest() as int));
            assert(f.at(f.durable as int) == v.at(v.durable as int));
            lemma_settled_forgot(self.kv.hist(), v, ver as int);
        }
    }
}

} // verus!
