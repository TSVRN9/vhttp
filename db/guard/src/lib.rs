//! `dbkv::shared` with what Verus has no way to write: a transaction that aborts when it is dropped, a database that closes
//! when it is, threads that sleep while they wait, and an answer, not a hang, after a panic. Plain Rust, and nothing proved
//! rests on it: it calls only functions without preconditions, so a mistake here can leave a transaction open or a thread
//! waiting, not break the database.
#![forbid(unsafe_code)]
pub mod file;
pub mod sql;
pub mod transact;

use db_disk::disk::Disk;
use dbkv::api::{Database, Error};
pub use dbkv::copy::Content;
use dbkv::copy::{Copier, Stop};
use dbkv::shared;
use dbspec::seams::Damage;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError, RwLock};

/// The pages `Db::check` reads before it lets others go on.
const STEP: u64 = 64;

/// One database and the gate before it.
struct Inner<D: Disk> {
    db: shared::Shared<D>,
    /// Taken around every call, by any number of reads at once or by one other call. The lock in `shared` spins; behind the gate nobody waits
    /// there.
    gate: RwLock<()>,
    /// Who may have the device. Taken before the gate, never after it.
    air: Mutex<Air>,
    /// `air` changed.
    news: Condvar,
    /// A call panicked, which leaves the lock in `shared` taken for ever: nobody may go there again.
    stuck: AtomicBool,
}

/// One thread flushes for all whose commits wait for it, and holds no lock meanwhile: then others read, write and begin, and those that commit
/// or read what is not in memory wait until the device is back.
#[derive(Default)]
struct Air {
    /// The device is out for a flush.
    out: bool,
    /// How many wait for the device, or have it and are not done.
    waiting: u64,
    /// How many of them have waited since before the last flush ended. The next one lets them by: so a commit that slept goes with it and needs
    /// none of its own, and a read is not put off twice.
    old: u64,
    /// Flushes that ended.
    landed: u64,
    /// Commits so far, and how many of them are durable. The first stands for what waited in the database when it came here.
    commits: u64,
    durable: u64,
    /// A flush failed: what waited for it may be there or not.
    failed: bool,
}

/// A turn in `Air::waiting`; dropped when it is over.
struct Turn<'a, D: Disk> {
    of: &'a Inner<D>,
    /// `landed` when it began.
    since: u64,
}

impl<'a, D: Disk> Turn<'a, D> {
    /// Waits for the device.
    fn wait(of: &'a Inner<D>) -> Self {
        let mut a = of.air();
        a.waiting += 1;
        let since = a.landed;
        while a.out && !of.is_stuck() {
            a = of.wait(a);
        }
        Turn { of, since }
    }
}

impl<D: Disk> Drop for Turn<'_, D> {
    fn drop(&mut self) {
        let mut a = self.of.air();
        a.waiting -= 1;
        if self.since < a.landed {
            a.old -= 1;
        }
        let last = a.old == 0;
        drop(a);
        if last {
            self.of.news.notify_all();
        }
    }
}

/// The one flush that is out; dropped when the device is back. A panic in it loses the device.
struct Out<'a, D: Disk> {
    of: &'a Inner<D>,
    back: bool,
}

impl<D: Disk> Drop for Out<'_, D> {
    fn drop(&mut self) {
        if !self.back {
            self.of.stuck.store(true, Ordering::Release);
        }
        let mut a = self.of.air();
        a.out = false;
        a.landed += 1;
        a.old = a.waiting;
        drop(a);
        self.of.news.notify_all();
    }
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

    fn is_stuck(&self) -> bool {
        self.stuck.load(Ordering::Acquire)
    }

    fn air(&self) -> MutexGuard<'_, Air> {
        self.air.lock().unwrap_or_else(PoisonError::into_inner)
    }

    fn wait<'a>(&self, a: MutexGuard<'a, Air>) -> MutexGuard<'a, Air> {
        self.news.wait(a).unwrap_or_else(PoisonError::into_inner)
    }

    /// A commit, not yet durable; `wrote`, unless it changes nothing. Returns how many there are with it.
    fn append(&self, wrote: bool, f: impl FnOnce() -> Result<(), Error>) -> Result<u64, Error> {
        let _turn = Turn::wait(self);
        let mut a = self.air();
        // another flush may have begun since: `air` is held from here on, so none begins now
        while a.out && !self.is_stuck() {
            a = self.wait(a);
        }
        self.pass(|_| f())?;
        a.commits += u64::from(wrote);
        Ok(a.commits)
    }

    /// Returns when the first `n` commits are durable; without `n`, when all are that there are now. If not this thread, another flushes.
    fn settle(&self, n: Option<u64>) -> Result<(), Error> {
        let mut a = self.air();
        let n = n.unwrap_or(a.commits);
        loop {
            if a.durable >= n {
                return Ok(());
            }
            if a.failed || self.is_stuck() {
                return Err(Error::Io);
            }
            if !a.out && a.old == 0 {
                break;
            }
            a = self.wait(a);
        }
        a.out = true;
        let all = a.commits;
        drop(a);
        let mut out = Out { of: self, back: false };
        let r = match self.pass(|db| db.depart()) {
            Ok(shared::Departed::Done(_)) => Ok(()),
            Ok(shared::Departed::Out(f)) => {
                let f = f.flush();
                self.pass(|_| f.land().map(|_| ()))
            },
            Err(e) => Err(e),
        };
        out.back = true;
        let mut a = self.air();
        if r.is_err() {
            a.failed = true;
            return Err(Error::Io);
        }
        a.durable = all;
        Ok(())
    }

    /// A call that nothing else may run beside.
    fn pass<R>(&self, f: impl FnOnce(&shared::Shared<D>) -> Result<R, Error>) -> Result<R, Error> {
        let _g = self.gate.write().unwrap_or_else(PoisonError::into_inner);
        self.call(f)
    }

    /// A read, beside any others. `f` must take the lock in `shared` only for reading, or it would spin until the others are done.
    fn pass_read<R>(&self, mut f: impl FnMut() -> Result<R, Error>) -> Result<R, Error> {
        let mut once = || {
            let _g = self.gate.read().unwrap_or_else(PoisonError::into_inner);
            self.call(|_| f())
        };
        let mut r = once();
        while matches!(r, Err(Error::Busy)) {
            let _turn = Turn::wait(self);
            r = once();
        }
        r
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
        Ok(Db(Arc::new(Inner { db: shared::Shared::new(db)?, gate: RwLock::new(()), air: Mutex::new(Air { commits: 1, ..Air::default() }), news: Condvar::new(), stuck: AtomicBool::new(false) })))
    }

    /// Reads every page in use from the device and returns the damaged ones, and how many pages were not read since the log still has them
    /// (`Database::check`): with an empty list all others were read as they were committed. Others go on meanwhile: it lets go of the database after every `STEP` pages, and waits while a flush is out.
    pub fn check(&self) -> Result<(Vec<Damage>, u64), Error> {
        let (mut bad, mut logged, mut from) = (Vec::new(), 0, Some(0));
        while let Some(p) = from {
            let s = self.0.pass_read(|| self.0.db.check(p, STEP))?;
            bad.extend(s.bad);
            logged += s.logged;
            from = s.next;
        }
        Ok((bad, logged))
    }

    /// Keeps about `pages` pages of 4 KiB in memory from now on, instead of the 8 MiB there are at the start. It changes no answer, only the time they take.
    pub fn set_cache(&self, pages: usize) {
        let _ = self.0.pass_read(|| {
            self.0.db.set_cache(pages);
            Ok(())
        });
    }

    pub fn begin(&self) -> Result<Txn<D>, Error> {
        let t = self.0.pass(|db| db.begin().map_err(|f| f.why))?;
        Ok(Txn { txn: Some(t), wrote: false, db: self.0.clone() })
    }

    /// Runs `f` as one transaction and commits it (`Txn::commit`). If it conflicts with others, nothing of it has happened, and `f` is run again from its start, on what is there then: so it should do nothing outside of the
    /// database that must not be done twice. If `f` returns `Err`, or panics, all is rolled back. `Io` leaves open whether it was committed, and is never followed by another try.
    pub fn transact<T, E: From<Error>>(&self, mut f: impl FnMut(&mut Txn<D>) -> Result<T, E>) -> Result<T, E> {
        let mut tries = 0u32;
        loop {
            tries = tries.saturating_add(1);
            let mut t = self.begin()?;
            let x = f(&mut t)?;
            match t.commit() {
                Ok(()) => return Ok(x),
                Err(Error::Conflict) => transact::rest(tries),
                Err(e) => return Err(e.into()),
            }
        }
    }

    /// `Ok`: every commit so far survives any crash.
    pub fn sync(&self) -> Result<(), Error> {
        if self.is_closed() {
            return Err(Error::Closed);
        }
        self.0.settle(None)
    }

    /// Copies what is committed now to a new database on `dev`, with a log of `log` blocks, `most` entries a step, while others read and write.
    /// It is durable, and the source is sure to keep what is in it. `Txn::copy_step` is for who wants to do something between the steps.
    /// The copy says that it was made for keys and values.
    pub fn backup<E: Disk>(&self, dev: E, log: u64, most: usize) -> Result<Database<E>, Stop> {
        self.backup_for(dev, log, most, Content::Pairs)
    }

    /// `backup` of a file that was made for `what`, which the copy will say too: with `Content::Tables` a file of tables can be copied without the query layer, and `session::Sql` opens the copy.
    pub fn backup_for<E: Disk>(&self, dev: E, log: u64, most: usize, what: Content) -> Result<Database<E>, Stop> {
        let mut t = self.begin().map_err(Stop::Source)?;
        let mut to = t.copier_for(dev, log, what).map_err(Stop::Dest)?;
        while !t.copy_step(&mut to, most)? {}
        t.commit().map_err(Stop::Source)?;
        to.finish().map_err(|_| Stop::Dest(Error::Closed))
    }

    pub fn is_closed(&self) -> bool {
        self.0.pass(|db| Ok(db.is_closed())).unwrap_or(true)
    }
}

/// An open transaction; dropping it aborts it.
pub struct Txn<D: Disk> {
    /// `None` once it has ended.
    txn: Option<shared::Txn<D>>,
    wrote: bool,
    db: Arc<Inner<D>>,
}

impl<D: Disk> Txn<D> {
    fn call<R>(&mut self, f: impl FnOnce(&mut shared::Txn<D>) -> Result<R, Error>) -> Result<R, Error> {
        let t = &mut self.txn;
        self.db.pass(|_| t.as_mut().map_or(Err(Error::NoTxn), f))
    }

    /// A read: any number run at once, whatever their transactions. Every other call waits for them, and they for it.
    fn read<R>(&mut self, mut f: impl FnMut(&mut shared::Txn<D>) -> Result<R, Error>) -> Result<R, Error> {
        let t = &mut self.txn;
        self.db.pass_read(|| t.as_mut().map_or(Err(Error::NoTxn), &mut f))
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

    /// Some entries from `from` on, `most` at most, and where to read on: a long scan in pieces, so that others get their turn.
    pub fn chunk(&mut self, from: &[u8], most: usize) -> Result<(Vec<(Vec<u8>, Vec<u8>)>, Option<Vec<u8>>), Error> {
        self.read(|t| t.read_chunk(from, most)).map(|c| (c.rows, c.next))
    }

    /// A copy to be, on the new device `dev`, of what this transaction sees. `finish` of the copier gives it when `copy_step` has said `true`. The source
    /// is sure to keep what is in the copy only when this transaction's `commit` has returned `Ok`.
    pub fn copier<E: Disk>(&self, dev: E, log: u64) -> Result<Copier<E>, Error> {
        self.copier_for(dev, log, Content::Pairs)
    }

    /// The same from a file that was made for `what`, which the copy will say too.
    pub fn copier_for<E: Disk>(&self, dev: E, log: u64, what: Content) -> Result<Copier<E>, Error> {
        self.txn.as_ref().ok_or(Error::NoTxn)?.copier_for(dev, log, what)
    }

    /// Copies at most `most` entries more; `true` when all are there. Others wait at most while they are read, not while the copy is written. After an
    /// error the copy goes on with the next call, unless its own device failed.
    pub fn copy_step<E: Disk>(&mut self, to: &mut Copier<E>, most: usize) -> Result<bool, Stop> {
        let c = self.read(|t| t.read_for(to, most)).map_err(Stop::Source)?;
        to.add(c)
    }

    pub fn put(&mut self, k: &[u8], v: &[u8]) -> Result<(), Error> {
        self.wrote = true;
        self.call(|t| t.put(k, v))
    }

    pub fn delete(&mut self, k: &[u8]) -> Result<(), Error> {
        self.wrote = true;
        self.call(|t| t.delete(k))
    }

    fn end(&mut self, f: impl FnOnce(shared::Txn<D>) -> Result<(), Error>) -> Result<(), Error> {
        let t = &mut self.txn;
        self.db.pass(|_| t.take().map_or(Err(Error::NoTxn), f))
    }

    fn append(&mut self) -> Result<u64, Error> {
        let t = &mut self.txn;
        self.db.append(self.wrote, || t.take().map_or(Err(Error::NoTxn), |t| t.commit_lazy().map(|_| ()).map_err(|f| f.why)))
    }

    /// Commits durably, and with it all that it read: others see a commit while the drive still works on it, so what a transaction read is sure
    /// to survive a crash only when its own `commit` has returned `Ok`, though it wrote nothing. `Conflict`: run the transaction again. `Io`:
    /// open the database again to see whether it is there.
    pub fn commit(mut self) -> Result<(), Error> {
        let n = self.append()?;
        self.db.settle(Some(n))
    }

    /// Commits, durable from the next `sync` or `commit` that returns `Ok`. Until then it is in this process's memory: lost when
    /// that ends, however it ends, unless the last clone of the database is dropped before, which syncs.
    pub fn commit_lazy(mut self) -> Result<(), Error> {
        self.append().map(|_| ())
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
