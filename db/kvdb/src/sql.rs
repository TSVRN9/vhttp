//! An open transaction as `db_query::map::OrderedMap`, the map SQL runs on.
use db_query::map::*;
#[cfg(verus_only)]
use db_query::val::bytes_cmp;
use db_query::val::copy_bytes as copy;
use db_txn::db::TxnDb;
use db_txn::store::VersionedStore;
#[cfg(verus_only)]
use dbspec::bytes::{lex_le, lex_lt};
use dbspec::seams::DbError;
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
    {
        SqlMap { db, t, failed: Ghost(false) }
    }
}

impl<'a, S: VersionedStore> OrderedMap for SqlMap<'a, S> {
    type Error = DbError;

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
        self.failed = Ghost(r is Err);
        r
    }

    fn seek(&mut self, from: &[u8]) -> (r: Result<Option<(Vec<u8>, Vec<u8>)>, DbError>) {
        let r = self.db.seek(self.t, from);
        self.failed = Ghost(r is Err);
        proof {
            lemma_orders();
        }
        r
    }

    fn put(&mut self, key: &[u8], val: &[u8]) -> (r: Result<(), DbError>) {
        self.db.write(self.t, copy(key), Some(copy(val)));
        Ok(())
    }

    fn delete(&mut self, key: &[u8]) -> (r: Result<(), DbError>) {
        self.db.write(self.t, copy(key), None);
        Ok(())
    }
}

} // verus!
