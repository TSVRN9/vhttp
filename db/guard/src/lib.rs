//! `dbkv::shared` with what Verus has no way to write: a transaction that aborts when it is dropped, a database that closes
//! when it is, threads that sleep while they wait, and an answer, not a hang, after a panic. Plain Rust, and nothing proved
//! rests on it: it calls only functions without preconditions, so a mistake here can leave a transaction open or a thread
//! waiting, not break the database.
#![forbid(unsafe_code)]
use db_disk::disk::Disk;
use dbkv::api::{Database, Error};
use dbkv::shared;
use std::sync::{Arc, Mutex, MutexGuard};

/// One database and the gate before it.
struct Inner<L: Disk, P: Disk> {
    db: shared::Shared<L, P>,
    /// Taken around every call. The lock in `shared` spins, and a commit holds it while the drive flushes; behind the gate
    /// nobody else ever tries it. A panic inside a call leaves that lock taken for ever, and the gate poisoned.
    gate: Mutex<()>,
}

impl<L: Disk, P: Disk> Inner<L, P> {
    fn pass(&self) -> Result<MutexGuard<'_, ()>, Error> {
        self.gate.lock().map_err(|_| Error::Closed)
    }
}

impl<L: Disk, P: Disk> Drop for Inner<L, P> {
    /// The lock in `shared` does not drop what it holds. After a panic the devices stay open until the process ends.
    fn drop(&mut self) {
        if !self.gate.is_poisoned() {
            drop(self.db.close());
        }
    }
}

/// A database for any number of threads, if its devices are `Send` and `Sync`; a clone is the same database. The devices are
/// closed when the last clone and the last transaction are gone.
pub struct Db<L: Disk, P: Disk>(Arc<Inner<L, P>>);

impl<L: Disk, P: Disk> Clone for Db<L, P> {
    fn clone(&self) -> Self {
        Db(self.0.clone())
    }
}

impl<L: Disk, P: Disk> Db<L, P> {
    pub fn new(db: Database<L, P>) -> Result<Self, Error> {
        Ok(Db(Arc::new(Inner { db: shared::Shared::new(db)?, gate: Mutex::new(()) })))
    }

    pub fn begin(&self) -> Result<Txn<L, P>, Error> {
        let _g = self.0.pass()?;
        Ok(Txn { txn: Some(self.0.db.begin()?), db: self.0.clone() })
    }

    /// `Ok`: every commit so far survives any crash.
    pub fn sync(&self) -> Result<(), Error> {
        let _g = self.0.pass()?;
        self.0.db.sync().map(|_| ())
    }

    pub fn is_closed(&self) -> bool {
        self.0.pass().map_or(true, |_g| self.0.db.is_closed())
    }
}

/// An open transaction; dropping it aborts it.
pub struct Txn<L: Disk, P: Disk> {
    /// `None` once it has ended.
    txn: Option<shared::Txn<L, P>>,
    db: Arc<Inner<L, P>>,
}

impl<L: Disk, P: Disk> Txn<L, P> {
    fn call<R>(&mut self, f: impl FnOnce(&mut shared::Txn<L, P>) -> Result<R, Error>) -> Result<R, Error> {
        let _g = self.db.pass()?;
        self.txn.as_mut().map_or(Err(Error::NoTxn), f)
    }

    pub fn get(&mut self, k: &[u8]) -> Result<Option<Vec<u8>>, Error> {
        self.call(|t| t.get(k))
    }

    /// The entries of `[lo, hi)`, in key order; no upper bound when `hi` is `None`.
    pub fn scan(&mut self, lo: &[u8], hi: Option<&[u8]>) -> Result<Vec<(Vec<u8>, Vec<u8>)>, Error> {
        self.call(|t| t.scan(lo, hi))
    }

    /// The first entry at or after `from`.
    pub fn seek(&mut self, from: &[u8]) -> Result<Option<(Vec<u8>, Vec<u8>)>, Error> {
        self.call(|t| t.seek(from))
    }

    pub fn put(&mut self, k: &[u8], v: &[u8]) -> Result<(), Error> {
        self.call(|t| t.put(k, v))
    }

    pub fn delete(&mut self, k: &[u8]) -> Result<(), Error> {
        self.call(|t| t.delete(k))
    }

    fn end(&mut self, f: impl FnOnce(shared::Txn<L, P>) -> Result<(), Error>) -> Result<(), Error> {
        let _g = self.db.pass()?;
        self.txn.take().map_or(Err(Error::NoTxn), f)
    }

    /// Commits durably. `Conflict`: run the transaction again. `Io`: open the database again to see whether it is there.
    pub fn commit(mut self) -> Result<(), Error> {
        self.end(|t| t.commit().map(|_| ()).map_err(|f| f.why))
    }

    /// Commits, durable from the next `sync` or `commit` that returns `Ok`.
    pub fn commit_lazy(mut self) -> Result<(), Error> {
        self.end(|t| t.commit_lazy().map(|_| ()).map_err(|f| f.why))
    }

    pub fn abort(mut self) -> Result<(), Error> {
        self.end(|t| t.abort().map(|_| ()))
    }
}

impl<L: Disk, P: Disk> Drop for Txn<L, P> {
    fn drop(&mut self) {
        if self.txn.is_some() {
            let _ = self.end(|t| t.abort().map(|_| ()));
        }
    }
}
