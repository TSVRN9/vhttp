//! `dbkv::shared` with what Verus has no way to write: a transaction that aborts when it is dropped, a database that closes
//! when it is, threads that sleep while they wait, and an answer, not a hang, after a panic. Plain Rust, and nothing proved
//! rests on it: it calls only functions without preconditions, so a mistake here can leave a transaction open or a thread
//! waiting, not break the database.
#![forbid(unsafe_code)]
use db_disk::disk::Disk;
use dbkv::api::{Database, Error};
use dbkv::shared;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, PoisonError, RwLock};

/// One database and the gate before it.
struct Inner<D: Disk> {
    db: shared::Shared<D>,
    /// Taken around every call, by any number of reads at once or by one other call. The lock in `shared` spins, and a commit holds it while the
    /// drive flushes; behind the gate nobody waits there.
    gate: RwLock<()>,
    /// A call panicked, which leaves the lock in `shared` taken for ever: nobody may go there again.
    stuck: AtomicBool,
}

/// Sets `stuck` when it is dropped before the call is done. The gate's own poison does not say so when the thread was unwinding already.
struct Call<'a> {
    stuck: &'a AtomicBool,
    done: bool,
}

impl Drop for Call<'_> {
    fn drop(&mut self) {
        if !self.done {
            self.stuck.store(true, Ordering::Release);
        }
    }
}

impl<D: Disk> Inner<D> {
    /// Runs `f` with the gate held by the caller.
    fn call<R>(&self, f: impl FnOnce(&shared::Shared<D>) -> Result<R, Error>) -> Result<R, Error> {
        if self.stuck.load(Ordering::Acquire) {
            return Err(Error::Closed);
        }
        let mut c = Call { stuck: &self.stuck, done: false };
        let r = f(&self.db);
        c.done = true;
        r
    }

    /// A call that nothing else may run beside.
    fn pass<R>(&self, f: impl FnOnce(&shared::Shared<D>) -> Result<R, Error>) -> Result<R, Error> {
        let _g = self.gate.write().unwrap_or_else(PoisonError::into_inner);
        self.call(f)
    }

    /// A read, beside any others. `f` must take the lock in `shared` only for reading, or it would spin until the others are done.
    fn pass_read<R>(&self, f: impl FnOnce() -> Result<R, Error>) -> Result<R, Error> {
        let _g = self.gate.read().unwrap_or_else(PoisonError::into_inner);
        self.call(|_| f())
    }
}

impl<D: Disk> Drop for Inner<D> {
    /// Makes what waits durable, then lets go of the device: the lock in `shared` does not drop what it holds. After a panic the
    /// device stays open until the process ends. Who wants to know whether the flush worked calls `sync` before.
    fn drop(&mut self) {
        let _ = self.pass(|db| {
            let r = db.sync();
            drop(db.close());
            r
        });
    }
}

/// A database for any number of threads, if its device is `Send` and `Sync`; a clone is the same database. The device is
/// closed when the last clone and the last transaction are gone.
pub struct Db<D: Disk>(Arc<Inner<D>>);

impl<D: Disk> Clone for Db<D> {
    fn clone(&self) -> Self {
        Db(self.0.clone())
    }
}

impl<D: Disk> Db<D> {
    pub fn new(db: Database<D>) -> Result<Self, Error> {
        Ok(Db(Arc::new(Inner { db: shared::Shared::new(db)?, gate: RwLock::new(()), stuck: AtomicBool::new(false) })))
    }

    pub fn begin(&self) -> Result<Txn<D>, Error> {
        let t = self.0.pass(|db| db.begin().map_err(|f| f.why))?;
        Ok(Txn { txn: Some(t), db: self.0.clone() })
    }

    /// `Ok`: every commit so far survives any crash.
    pub fn sync(&self) -> Result<(), Error> {
        self.0.pass(|db| db.sync().map(|_| ()))
    }

    pub fn is_closed(&self) -> bool {
        self.0.pass(|db| Ok(db.is_closed())).unwrap_or(true)
    }
}

/// An open transaction; dropping it aborts it.
pub struct Txn<D: Disk> {
    /// `None` once it has ended.
    txn: Option<shared::Txn<D>>,
    db: Arc<Inner<D>>,
}

impl<D: Disk> Txn<D> {
    fn call<R>(&mut self, f: impl FnOnce(&mut shared::Txn<D>) -> Result<R, Error>) -> Result<R, Error> {
        let t = &mut self.txn;
        self.db.pass(|_| t.as_mut().map_or(Err(Error::NoTxn), f))
    }

    /// A read: any number run at once, whatever their transactions. Every other call waits for them, and they for it.
    fn read<R>(&mut self, f: impl FnOnce(&mut shared::Txn<D>) -> Result<R, Error>) -> Result<R, Error> {
        let t = &mut self.txn;
        self.db.pass_read(|| t.as_mut().map_or(Err(Error::NoTxn), f))
    }

    pub fn get(&mut self, k: &[u8]) -> Result<Option<Vec<u8>>, Error> {
        self.read(|t| t.read(k))
    }

    /// The entries of `[lo, hi)`, in key order; no upper bound when `hi` is `None`.
    pub fn scan(&mut self, lo: &[u8], hi: Option<&[u8]>) -> Result<Vec<(Vec<u8>, Vec<u8>)>, Error> {
        self.read(|t| t.read_scan(lo, hi))
    }

    /// The first entry at or after `from`.
    pub fn seek(&mut self, from: &[u8]) -> Result<Option<(Vec<u8>, Vec<u8>)>, Error> {
        self.read(|t| t.read_seek(from))
    }

    pub fn put(&mut self, k: &[u8], v: &[u8]) -> Result<(), Error> {
        self.call(|t| t.put(k, v))
    }

    pub fn delete(&mut self, k: &[u8]) -> Result<(), Error> {
        self.call(|t| t.delete(k))
    }

    fn end(&mut self, f: impl FnOnce(shared::Txn<D>) -> Result<(), Error>) -> Result<(), Error> {
        let t = &mut self.txn;
        self.db.pass(|_| t.take().map_or(Err(Error::NoTxn), f))
    }

    /// Commits durably. `Conflict`: run the transaction again. `Io`: open the database again to see whether it is there.
    pub fn commit(mut self) -> Result<(), Error> {
        self.end(|t| t.commit().map(|_| ()).map_err(|f| f.why))
    }

    /// Commits, durable from the next `sync` or `commit` that returns `Ok`. Until then it is in this process's memory: lost when
    /// that ends, however it ends, unless the last clone of the database is dropped before, which syncs.
    pub fn commit_lazy(mut self) -> Result<(), Error> {
        self.end(|t| t.commit_lazy().map(|_| ()).map_err(|f| f.why))
    }

    pub fn abort(mut self) -> Result<(), Error> {
        self.end(|t| t.abort().map(|_| ()))
    }
}

impl<D: Disk> Drop for Txn<D> {
    fn drop(&mut self) {
        if self.txn.is_some() {
            let _ = self.end(|t| t.abort().map(|_| ()));
        }
    }
}
