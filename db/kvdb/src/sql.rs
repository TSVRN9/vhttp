//! An open transaction as `db_query::map::OrderedMap`, the map SQL runs on.
use dbtree::big::MAX_VALUE;
use dbtree::node::MAX_KEY;
use db_query::map::{OrderedMap, Rows};
#[cfg(verus_only)]
use db_query::map::{between, is_least_from, is_run};
#[allow(unused_imports)] // most of it is for proofs
use db_query::val::*;
use db_query::val::copy_bytes as copy;
use db_txn::db::TxnDb;
#[cfg(verus_only)]
use db_txn::db::{born, frame, same_room};
#[allow(unused_imports)] // most of it is for proofs
use db_txn::history::*;
#[cfg(verus_only)]
use db_txn::serial::lemma_push;
use db_txn::store::VersionedStore;
#[cfg(verus_only)]
use dbspec::bytes::{in_range, is_scan, lex_le, lex_lt};
use dbspec::seams::DbError;
use dbspec::bytes::{Bytes, KvMap};
#[cfg(verus_only)]
use dbspec::seams::{ends, opt_view, pairs_view};
#[allow(unused_imports)]
use dbspec::seams::History;
#[allow(unused_imports)]
use dbspec::bytes::Write;
#[cfg(verus_only)]
use dbspec::serial::TxEv;
#[cfg(verus_only)]
use core::cmp::Ordering;
use vstd::prelude::*;

verus! {

/// The two layers' orders are one.
pub proof fn lemma_same_order(a: Seq<u8>, b: Seq<u8>)
    ensures
        bytes_cmp(a, b) == Ordering::Less <==> lex_lt(a, b),
        bytes_cmp(a, b) == Ordering::Equal <==> a == b,
        bytes_cmp(a, b) != Ordering::Greater <==> lex_le(a, b),
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 && a[0] == b[0] {
        assert(a.skip(1) =~= a.drop_first());
        assert(b.skip(1) =~= b.drop_first());
        lemma_same_order(a.skip(1), b.skip(1));
        if a.skip(1) == b.skip(1) {
            assert(a =~= seq![a[0]] + a.skip(1));
            assert(b =~= seq![b[0]] + b.skip(1));
        }
    } else if a.len() == 0 && b.len() == 0 {
        assert(a =~= b);
    }
}

proof fn lemma_orders()
    ensures
        forall|a: Seq<u8>, b: Seq<u8>| #![trigger bytes_cmp(a, b)] bytes_cmp(a, b) != Ordering::Greater <==> lex_le(a, b),
{
    assert forall|a: Seq<u8>, b: Seq<u8>| #![trigger bytes_cmp(a, b)] bytes_cmp(a, b) != Ordering::Greater <==> lex_le(a, b) by {
        lemma_same_order(a, b);
    }
}

/// A scan of the store is a run of the map.
proof fn lemma_run(rows: Seq<(Vec<u8>, Vec<u8>)>, m: KvMap, lo: Seq<u8>, hi: Option<Seq<u8>>)
    requires
        is_scan(pairs_view(rows), m, lo, hi),
    ensures
        is_run(rows, m, lo, hi),
{
    let s = pairs_view(rows);
    assert forall|k: Seq<u8>| #[trigger] between(k, lo, hi) <==> in_range(k, lo, hi) by {
        lemma_same_order(lo, k);
        if let Some(h) = hi {
            lemma_same_order(k, h);
        }
    }
    assert forall|i: int| 0 <= i < rows.len() implies s[i] == ((#[trigger] rows[i]).0@, rows[i].1@) && m.contains_pair(s[i].0, s[i].1)
        && in_range(s[i].0, lo, hi) by {}
    assert forall|i: int, j: int| 0 <= i < j < rows.len() implies bytes_lt((#[trigger] rows[i]).0@, (#[trigger] rows[j]).0@) by {
        assert(lex_lt(s[i].0, s[j].0));
        lemma_same_order(s[i].0, s[j].0);
    }
    assert forall|k: Seq<u8>| #[trigger] m.dom().contains(k) && between(k, lo, hi) implies exists|i: int|
        0 <= i < rows.len() && (#[trigger] rows[i]).0@ == k by {
        assert(m.contains_key(k) && in_range(k, lo, hi));
        let i = choose|i: int| 0 <= i < s.len() && (#[trigger] s[i]).0 == k;
        assert(rows[i].0@ == k);
    }
}

/// `h` without what `t` read and wrote.
pub open spec fn others(h: Seq<Event>, t: nat) -> Seq<Event>
    decreases h.len(),
{
    if h.len() == 0 {
        h
    } else if h.last() is Call && of(h.last(), t) {
        others(h.drop_last(), t)
    } else {
        others(h.drop_last(), t).push(h.last())
    }
}

/// All of a database but what transaction `t` does in it. A statement run in `t` keeps this (`OrderedMap::base`): the contents
/// at open and now, what a crash leaves, every event that is not a call of `t`, and every transaction's snapshot.
pub ghost struct Rest {
    pub t: nat,
    pub init: KvMap,
    pub state: KvMap,
    pub hist: History<KvMap>,
    /// How much of `state` a crash can still take back.
    pub waiting: nat,
    pub faulty: bool,
    /// The writes there is room for.
    pub takes: ISet<Seq<Write>>,
    /// The pages left, and whether a number is left for one more version.
    pub spare: int,
    pub worn: bool,
    /// Nothing was committed since `t` began.
    pub newest: bool,
    pub others: Seq<Event>,
    pub snaps: IMap<nat, KvMap>,
}

/// The same for a map that borrows the database, with what the database is when the borrow ends.
pub ghost struct Base<S: VersionedStore> {
    pub rest: Rest,
    pub saved: Option<KvMap>,
    pub end: TxnDb<S>,
}

pub open spec fn rest<S: VersionedStore>(db: &TxnDb<S>, t: nat) -> Rest {
    Rest {
        t,
        init: db.init(),
        state: db.state(),
        hist: db.hist(),
        waiting: db.waiting(),
        faulty: db.faulty(),
        takes: ISet::new(|ws: Seq<Write>| db.takes(ws)),
        spare: db.spare(),
        worn: db.worn(),
        newest: db.newest(t),
        others: others(db.history(), t),
        snaps: IMap::new(|u: nat| born(db.history(), u), |u: nat| db.snapshot(u)),
    }
}

/// Taking out what `t` said leaves what the others said, and where they stand.
proof fn lemma_others(h: Seq<Event>, t: nat, u: nat)
    requires
        u != t,
    ensures
        calls(others(h, t), u) == calls(h, u),
        status(others(h, t), u) == status(h, u),
    decreases h.len(),
{
    if h.len() > 0 {
        let p = h.drop_last();
        lemma_others(p, t, u);
        lemma_push(others(p, t), h.last(), u);
        assert(p.push(h.last()) =~= h);
        lemma_push(p, h.last(), u);
    }
}

/// Databases that agree on the rest look the same to every other transaction.
pub proof fn lemma_rest_same<S: VersionedStore>(a: &TxnDb<S>, b: &TxnDb<S>, t: nat, u: nat)
    requires
        rest(a, t) == rest(b, t),
        a.active(u),
    ensures
        b.init() == a.init(),
        b.state() == a.state(),
        b.hist() == a.hist(),
        b.waiting() == a.waiting(),
        b.faulty() == a.faulty(),
        b.newest(t) == a.newest(t),
        same_room(a, b),
        b.snapshot(u) == a.snapshot(u),
        u != t ==> b.active(u) && calls(b.history(), u) == calls(a.history(), u),
{
    let (x, y) = (rest(a, t).snaps, rest(b, t).snaps);
    assert(x.dom().contains(u));
    assert(x[u] == a.snapshot(u) && y[u] == b.snapshot(u));
    let (p, q) = (rest(a, t).takes, rest(b, t).takes);
    assert forall|ws: Seq<Write>| #[trigger] b.takes(ws) == a.takes(ws) by {
        assert(p.contains(ws) == a.takes(ws) && q.contains(ws) == b.takes(ws));
    }
    if u != t {
        lemma_others(a.history(), t, u);
        lemma_others(b.history(), t, u);
    }
}

/// A call of `t` keeps the rest.
pub proof fn lemma_rest<S: VersionedStore>(a: &TxnDb<S>, b: &TxnDb<S>, t: nat)
    requires
        a.active(t),
        frame(a, b),
        a.hist() == b.hist(),
        a.waiting() == b.waiting(),
        a.state() == b.state(),
        same_room(a, b),
        b.newest(t) == a.newest(t),
        b.history() == a.history() || exists|ev: TxEv| b.history() == a.history().push(Event::Call { t, ev }),
    ensures
        rest(a, t) == rest(b, t),
{
    let (h, g) = (a.history(), b.history());
    if g != h {
        let ev = choose|ev: TxEv| g == h.push(Event::Call { t, ev });
        let e = Event::Call { t, ev };
        assert(g.drop_last() =~= h);
        assert(g.last() == e);
        assert(others(g, t) == others(h, t));
        assert forall|u: nat| born(g, u) implies #[trigger] born(h, u) by {
            lemma_push(h, e, u);
        }
    }
    assert(rest(a, t).takes =~= rest(b, t).takes);
    assert(rest(a, t).snaps =~= rest(b, t).snaps) by {
        assert forall|u: nat| born(h, u) implies #[trigger] born(g, u) && b.snapshot(u) == a.snapshot(u) by {}
        assert forall|u: nat| born(g, u) implies #[trigger] born(h, u) by {}
    }
}

/// A read fails for the device, whatever the store below calls it.
fn why_not(e: DbError) -> (r: DbError)
    ensures
        r is Read || r is Corrupt,
{
    match e {
        DbError::Corrupt => DbError::Corrupt,
        _ => DbError::Read,
    }
}

/// Transaction `t` of `db`.
pub struct SqlMap<'a, S: VersionedStore> {
    db: &'a mut TxnDb<S>,
    t: u64,
    /// The first failure.
    why: Option<DbError>,
}

impl<'a, S: VersionedStore> SqlMap<'a, S> {
    pub closed spec fn db(&self) -> TxnDb<S> {
        *self.db
    }

    pub closed spec fn txn(&self) -> nat {
        self.t as nat
    }

    pub proof fn lemma_base(&self)
        ensures
            self.base().rest == rest(&self.db(), self.txn()),
            self.base().saved == self.db().saved(self.txn()),
            self.view() == self.db().seen(self.txn()),
            self.inv() ==> self.db().inv() && !self.db().dead() && self.db().active(self.txn()),
    {
    }

    pub fn new(db: &'a mut TxnDb<S>, t: u64) -> (r: Self)
        requires
            old(db).inv(),
            !old(db).dead(),
            old(db).active(t as nat),
        ensures
            r.inv(),
            !r.failed(),
            r.view() == old(db).seen(t as nat),
            r.db() == *old(db),
            r.txn() == t,
            r.base().rest == rest(old(db), t as nat),
            r.base().saved == old(db).saved(t as nat),
            r.base().end == *final(db),
    {
        SqlMap { db, t, why: None }
    }

    /// Gives the database back, and why the map failed if it did.
    pub fn finish(self) -> (r: Option<DbError>)
        requires
            self.inv(),
        ensures
            self.base().end == self.db(),
            r is Some == self.failed(),
            r matches Some(e) ==> e is TooBig || (e is Read || e is Corrupt) && self.db().faulty(),
    {
        self.why
    }
}

impl<'a, S: VersionedStore> OrderedMap for SqlMap<'a, S> {
    type Error = DbError;

    type Base = Base<S>;

    #[verifier::prophetic]
    closed spec fn base(&self) -> Base<S> {
        Base { rest: rest(self.db, self.t as nat), saved: self.db.saved(self.t as nat), end: *final(self.db) }
    }

    closed spec fn view(&self) -> Map<Bytes, Bytes> {
        self.db.seen(self.t as nat)
    }

    closed spec fn inv(&self) -> bool {
        &&& self.db.inv() && !self.db.dead() && self.db.active(self.t as nat)
        &&& self.why matches Some(e) ==> e is TooBig || (e is Read || e is Corrupt) && self.db.faulty()
    }

    closed spec fn failed(&self) -> bool {
        self.why is Some
    }

    fn get(&mut self, key: &[u8]) -> (r: Result<Option<Vec<u8>>, DbError>) {
        let r = self.db.get(self.t, key);
        proof {
            lemma_rest(old(self).db, self.db, self.t as nat);
        }
        if let Err(e) = &r {
            self.why = Some(why_not(*e));
        }
        r
    }

    fn seek(&mut self, from: &[u8]) -> (r: Result<Option<(Vec<u8>, Vec<u8>)>, DbError>) {
        let r = self.db.seek(self.t, from);
        proof {
            lemma_rest(old(self).db, self.db, self.t as nat);
        }
        if let Err(e) = &r {
            self.why = Some(why_not(*e));
        }
        proof {
            lemma_orders();
        }
        r
    }

    fn chunk(&mut self, from: &[u8], to: Option<&[u8]>, most: usize) -> (r: Result<Rows, DbError>) {
        let ghost v = self.view();
        let r = self.db.chunk(self.t, from, to, most);
        proof {
            lemma_rest(old(self).db, self.db, self.t as nat);
        }
        if let Err(e) = &r {
            self.why = Some(why_not(*e));
        }
        let c = r?;
        proof {
            lemma_run(c.rows@, v, from@, ends(c.next, opt_view(to)));
            if c.next is Some {
                lemma_same_order(from@, c.next->0@);
                if let Some(t) = to {
                    lemma_same_order(c.next->0@, t@);
                }
            }
        }
        Ok(Rows { rows: c.rows, next: c.next })
    }

    fn put(&mut self, key: &[u8], val: &[u8]) -> (r: Result<(), DbError>) {
        // the statement is refused, not the COMMIT after it
        if key.len() > MAX_KEY || val.len() > MAX_VALUE {
            self.why = Some(DbError::TooBig);
            return Err(DbError::TooBig);
        }
        self.db.write(self.t, copy(key), Some(copy(val)));
        proof {
            lemma_rest(old(self).db, self.db, self.t as nat);
        }
        Ok(())
    }

    fn delete(&mut self, key: &[u8]) -> (r: Result<(), DbError>) {
        self.db.write(self.t, copy(key), None);
        proof {
            lemma_rest(old(self).db, self.db, self.t as nat);
        }
        Ok(())
    }
}

} // verus!
