//! `VersionedStore` on `dbspec::seams::Kv`. The `Kv` holds the newest version and its atomic batch is the commit log, and a version
//! is durable when the `Kv` has synced its batch (`dur`). The older versions that open snapshots still read are kept in memory
//! as undo records, one per commit: what each key it wrote held before (as InnoDB does; a crash needs none of them).
use crate::batch::*;
use crate::key::*;
use crate::merge::*;
use crate::model::*;
use crate::range::*;
use crate::runs::*;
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

impl<K: Kv> Mvcc<K> {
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
}

/// The keys of `ws`, each with what it held before.
fn undo_of(ws: Vec<WriteV>, olds: Vec<Option<Vec<u8>>>) -> (u: Batch)
    requires
        olds@.len() == ws@.len(),
    ensures
        u.ents.wf(),
        u.ents@.len() == ws@.len(),
        forall|i: int| 0 <= i < ws@.len() ==> (#[trigger] u.ents@[i]).0 == ws@[i].0 && u.ents@[i].1 == olds@[i],
{
    let ghost (w0, o0) = (ws@, olds@);
    let n = ws.len();
    let mut ws = reversed(ws);
    let mut olds = reversed(olds);
    let mut ents: Runs<WriteV> = Runs::new();
    let mut j: usize = 0;
    while ws.len() > 0
        invariant
            ents.wf(),
            ents@.len() == j,
            j + ws@.len() == w0.len(),
            olds@.len() == ws@.len(),
            o0.len() == w0.len(),
            w0.len() == n,
            forall|i: int| 0 <= i < ws@.len() ==> #[trigger] ws@[i] == w0[w0.len() - 1 - i],
            forall|i: int| 0 <= i < olds@.len() ==> #[trigger] olds@[i] == o0[w0.len() - 1 - i],
            forall|i: int| 0 <= i < j ==> (#[trigger] ents@[i]).0 == w0[i].0 && ents@[i].1 == o0[i],
        decreases ws@.len(),
    {
        if let (Some(w), Some(o)) = (ws.pop(), olds.pop()) {
            ents.insert(j, (w.0, o));
            j += 1;
        }
    }
    Batch { ents }
}

/// The keys of a sorted batch differ, so what a write replaced is what was there before the batch.
proof fn lemma_olds(s: KvMap, e: Seq<WriteV>, olds: Seq<Option<Vec<u8>>>, u: Seq<WriteV>)
    requires
        sorted(e),
        replaced(olds, s, writes_view(e)),
        u.len() == e.len(),
        forall|i: int| 0 <= i < e.len() ==> (#[trigger] u[i]).0 == e[i].0 && u[i].1 == olds[i],
    ensures
        forall|i: int| 0 <= i < e.len() ==> (#[trigger] u[i]).0@ == e[i].0@ && val_view(u[i].1) == lookup(s, e[i].0@),
{
    let ws = writes_view(e);
    assert forall|i: int| 0 <= i < e.len() implies (#[trigger] u[i]).0@ == e[i].0@ && val_view(u[i].1) == lookup(s, e[i].0@) by {
        assert(was(olds[i]) == lookup(apply(s, ws.take(i)), ws[i].0));
        assert forall|j: int| 0 <= j < i implies (#[trigger] ws.take(i)[j]).0 != e[i].0@ by {
            assert(lex_lt(e[j].0@, e[i].0@));
            lemma_lex_irrefl(e[i].0@);
        }
        lemma_apart(s, ws.take(i), e[i].0@);
    }
}

/// Writes of other keys leave `k` alone.
proof fn lemma_apart(s: KvMap, ws: Seq<Write>, k: Bytes)
    requires
        forall|j: int| 0 <= j < ws.len() ==> (#[trigger] ws[j]).0 != k,
    ensures
        lookup(apply(s, ws), k) == lookup(s, k),
    decreases ws.len(),
{
    if ws.len() > 0 {
        let t = ws.drop_last();
        assert forall|j: int| 0 <= j < t.len() implies (#[trigger] t[j]).0 != k by {
            assert(t[j] == ws[j]);
        }
        lemma_apart(s, t, k);
        assert(ws[ws.len() - 1].0 != k);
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

    open spec fn spare(&self) -> int {
        self.kv().spare()
    }

    open spec fn needs(m: KvMap, ws: Seq<Write>) -> nat {
        K::needs(m, ws)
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
            rows = merge_scan(rows, &self.undo[i], lo, hi, Ghost(v.at(v.base + i + 1)));
        }
        Ok(rows)
    }

    closed spec fn deep(&self) -> nat {
        self.kv.deep()
    }

    closed spec fn left(&self, from: Bytes) -> nat {
        from_on(self.kv.view(), from).len()
    }

    fn chunk(&self, from: &[u8], to: Option<&[u8]>, most: usize, ver: u64) -> (r: Result<Outline, DbError>) {
        let ghost v = self.v@;
        let c = self.kv.chunk(from, to, most)?;
        let next = c.next;
        let mut rows = c.rows;
        let ghost e = ends(next, opt_view(to));
        proof {
            if let Some(n) = val_view(next) {
                let k = filled(rows@, self.kv.view())[0].0;
                lemma_from_on(self.kv.view(), from@, k, n);
            }
        }
        let i0 = (ver - self.base) as usize;
        let mut i = self.undo.len();
        while i > i0
            invariant
                self.ok(),
                v == self.v@,
                i0 <= i <= self.undo@.len(),
                e == ends(next, opt_view(to)),
                is_rows(rows@, v.at(v.base + i), from@, e),
                i == self.undo@.len() && next is Some ==> rows@.len() > 0,
            decreases i,
        {
            i -= 1;
            proof {
                assert(self.undoes(i as int));
            }
            let hi = match &next {
                Some(n) => Some(n.as_slice()),
                None => to,
            };
            rows = merge(rows, &self.undo[i], from, hi, Ghost(v.at(v.base + i + 1)));
        }
        Ok(Outline { rows, next, pages: c.pages })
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
        let ghost t = over(s, w@);
        let ghost next = v.appended(w@);
        proof {
            lemma_last_writes(w.ents@);
            lemma_apply_last(s, writes_view(w.ents@));
            lemma_at_appended(v, w@);
            assert(next.at(v.latest() as int + 1) == t);
            assert(v.holds(v.latest() as int) && v.holds(v.durable as int));
            assert(next.at(v.latest() as int) == s && next.at(v.durable as int) == s0);
        }
        let ws = w.ents.into_vec();
        match self.kv.append(&ws) {
            Ok(a) => {
                let ghost olds = a.olds@;
                let u = undo_of(ws, a.olds);
                proof {
                    lemma_olds(s, w.ents@, olds, u.ents@);
                    lemma_undo(s, w.ents@, u.ents@);
                }
                if a.flushed {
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
