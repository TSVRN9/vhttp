//! One open transaction as `dbspec::seams::KvTxn`, the seam SQL runs on. It borrows the database for as long as it is
//! used; the transaction itself lives in the database, so other transactions can run between two borrows.
use crate::batch::*;
use crate::db::*;
use crate::store::*;
use dbspec::bytes::*;
use dbspec::seams::*;
use dbspec::serial::*;
use vstd::prelude::*;

verus! {

pub struct Handle<'a, S: VersionedStore> {
    pub db: &'a mut TxnDb<S>,
    pub t: u64,
}

impl<'a, S: VersionedStore> Handle<'a, S> {
    pub fn new(db: &'a mut TxnDb<S>, t: u64) -> (r: Self)
        requires
            old(db).inv(),
            !old(db).dead(),
            old(db).active(t as nat),
        ensures
            r.wf(),
            r.t == t,
            *r.db == *old(db),
            r.view() == old(db).seen(t as nat),
            *final(r.db) == *final(db),
    {
        Handle { db, t }
    }
}

impl<'a, S: VersionedStore> KvTxn for Handle<'a, S> {
    open spec fn wf(&self) -> bool {
        self.db.inv() && !self.db.dead() && self.db.active(self.t as nat)
    }

    open spec fn view(&self) -> KvMap {
        self.db.seen(self.t as nat)
    }

    fn get(&mut self, k: &[u8]) -> (r: Result<Option<Vec<u8>>, DbError>) {
        self.db.get(self.t, k)
    }

    fn scan(&mut self, lo: &[u8], hi: Option<&[u8]>) -> (r: Result<Vec<(Vec<u8>, Vec<u8>)>, DbError>) {
        self.db.scan(self.t, lo, hi)
    }

    fn seek(&mut self, from: &[u8]) -> (r: Result<Option<(Vec<u8>, Vec<u8>)>, DbError>) {
        self.db.seek(self.t, from)
    }

    fn write(&mut self, k: Vec<u8>, v: Option<Vec<u8>>) -> (r: Result<(), DbError>) {
        self.db.write(self.t, k, v);
        Ok(())
    }
}

} // verus!
