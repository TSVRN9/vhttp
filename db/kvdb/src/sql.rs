//! An open transaction as `db_query::map::OrderedMap`, the map SQL runs on.
use dbtree::big::MAX_VALUE;
use dbtree::node::MAX_KEY;
use db_query::map::*;
#[cfg(verus_only)]
use db_query::layout::lemma_next_key;
#[allow(unused_imports)] // most of it is for proofs
use db_query::val::*;
use db_query::val::copy_bytes as copy;
use db_txn::db::TxnDb;
#[cfg(verus_only)]
use db_txn::db::{born, frame};
#[allow(unused_imports)] // most of it is for proofs
use db_txn::history::*;
#[cfg(verus_only)]
use db_txn::serial::lemma_push;
use db_txn::store::VersionedStore;
#[cfg(verus_only)]
use dbspec::bytes::{lex_le, lex_lt};
use dbspec::seams::DbError;
use dbspec::bytes::KvMap;
use dbspec::seams::History;
#[cfg(verus_only)]
use dbspec::serial::TxEv;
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
    pub others: Seq<Event>,
    pub snaps: IMap<nat, KvMap>,
}

/// The same for a map that borrows the database, with what the database is when the borrow ends.
pub ghost struct Base<S: VersionedStore> {
    pub rest: Rest,
    pub end: TxnDb<S>,
}

pub open spec fn rest<S: VersionedStore>(db: &TxnDb<S>, t: nat) -> Rest {
    Rest {
        t,
        init: db.init(),
        state: db.state(),
        hist: db.hist(),
        waiting: db.waiting(),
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
        b.snapshot(u) == a.snapshot(u),
        u != t ==> b.active(u) && calls(b.history(), u) == calls(a.history(), u),
{
    let (x, y) = (rest(a, t).snaps, rest(b, t).snaps);
    assert(x.dom().contains(u));
    assert(x[u] == a.snapshot(u) && y[u] == b.snapshot(u));
    if u != t {
        lemma_others(a.history(), t, u);
        lemma_others(b.history(), t, u);
    }
}

/// A call of `t` keeps the rest.
proof fn lemma_rest<S: VersionedStore>(a: &TxnDb<S>, b: &TxnDb<S>, t: nat)
    requires
        a.active(t),
        frame(a, b),
        a.hist() == b.hist(),
        a.waiting() == b.waiting(),
        a.state() == b.state(),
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
    assert(rest(a, t).snaps =~= rest(b, t).snaps) by {
        assert forall|u: nat| born(h, u) implies #[trigger] born(g, u) && b.snapshot(u) == a.snapshot(u) by {}
        assert forall|u: nat| born(g, u) implies #[trigger] born(h, u) by {}
    }
}

/// Transaction `t` of `db`.
pub struct SqlMap<'a, S: VersionedStore> {
    db: &'a mut TxnDb<S>,
    t: u64,
    failed: Ghost<bool>,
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
            r.base().end == *final(db),
    {
        SqlMap { db, t, failed: Ghost(false) }
    }

    /// Gives the database back.
    pub fn finish(self)
        ensures
            self.base().end == self.db(),
    {
    }
}

impl<'a, S: VersionedStore> OrderedMap for SqlMap<'a, S> {
    type Error = DbError;

    type Base = Base<S>;

    #[verifier::prophetic]
    closed spec fn base(&self) -> Base<S> {
        Base { rest: rest(self.db, self.t as nat), end: *final(self.db) }
    }

    closed spec fn view(&self) -> Map<Bytes, Bytes> {
        self.db.seen(self.t as nat)
    }

    closed spec fn inv(&self) -> bool {
        self.db.inv() && !self.db.dead() && self.db.active(self.t as nat)
    }

    closed spec fn failed(&self) -> bool {
        self.failed@
    }

    fn get(&mut self, key: &[u8]) -> (r: Result<Option<Vec<u8>>, DbError>) {
        let r = self.db.get(self.t, key);
        proof {
            lemma_rest(old(self).db, self.db, self.t as nat);
        }
        self.failed = Ghost(r is Err);
        r
    }

    fn seek(&mut self, from: &[u8]) -> (r: Result<Option<(Vec<u8>, Vec<u8>)>, DbError>) {
        let r = self.db.seek(self.t, from);
        proof {
            lemma_rest(old(self).db, self.db, self.t as nat);
        }
        self.failed = Ghost(r is Err);
        proof {
            lemma_orders();
        }
        r
    }

    fn chunk(&mut self, from: &[u8], to: Option<&[u8]>, _most: usize) -> (r: Result<Rows, DbError>) {
        let ghost v = self.view();
        let mut rows: Vec<(Vec<u8>, Vec<u8>)> = Vec::new();
        let mut next: Option<Vec<u8>> = None;
        if let Some((k, x)) = self.seek(from)? {
            proof {
                lemma_same_order(k@, k@);
                assert forall|j: Seq<u8>| #[trigger] v.dom().contains(j) && between(j, from@, key_view(to)) implies !bytes_lt(j, k@) by {
                    lemma_bytes_flip(k@, j);
                }
            }
            let inside = match to {
                Some(t) => matches!(bytes_cmp_exec(k.as_slice(), t), Ordering::Less),
                None => true,
            };
            proof {
                assert forall|j: Seq<u8>| #[trigger] v.dom().contains(j) && between(j, from@, key_view(to)) implies inside by {
                    if let Some(t) = key_view(to) {
                        lemma_bytes_trans(k@, j, t);
                    }
                }
            }
            if inside {
                let mut n = copy(k.as_slice());
                n.push(0);
                proof {
                    assert(n@ =~= k@ + seq![0u8]);
                    lemma_bytes_eq(n@, n@);
                    lemma_next_key(k@, n@);
                    lemma_bytes_trans(from@, k@, n@);
                    assert forall|j: Seq<u8>| bytes_lt(j, n@) && !bytes_lt(j, k@) implies j == k@ by {
                        lemma_next_key(k@, j);
                        lemma_bytes_flip(n@, j);
                        lemma_bytes_flip(k@, j);
                        lemma_bytes_eq(k@, j);
                    }
                }
                let more = match to {
                    Some(t) => matches!(bytes_cmp_exec(n.as_slice(), t), Ordering::Less),
                    None => true,
                };
                proof {
                    assert forall|j: Seq<u8>| #[trigger] v.dom().contains(j) && between(j, from@, if more { Some(n@) } else { key_view(to) }) implies j
                        == k@ by {
                        if !more {
                            lemma_bytes_flip(n@, to->0@);
                            lemma_bytes_trans(j, to->0@, n@);
                        }
                        lemma_bytes_flip(j, k@);
                    }
                }
                if more {
                    next = Some(n);
                }
                rows.push((k, x));
            }
        }
        let c = Rows { rows, next };
        proof {
            assert forall|j: Seq<u8>| #[trigger] v.dom().contains(j) && between(j, from@, c.end(key_view(to))) implies exists|i: int|
                0 <= i < c.rows@.len() && (#[trigger] c.rows@[i]).0@ == j by {
                assert(c.rows@.len() > 0);
                assert(c.rows@[0].0@ == j);
            }
        }
        Ok(c)
    }

    fn put(&mut self, key: &[u8], val: &[u8]) -> (r: Result<(), DbError>) {
        // the statement is refused, not the COMMIT after it
        if key.len() > MAX_KEY || val.len() > MAX_VALUE {
            self.failed = Ghost(true);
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
