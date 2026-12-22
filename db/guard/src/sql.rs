//! `dbkv::session::many`, SQL for many threads, with what Verus has no way to write: handles that give themselves back when they are dropped, threads that sleep while they wait, and
//! an answer, not a hang, after a panic. As with `Db`, nothing proved rests on it.
use db_disk::disk::Disk;
use db_query::exec::Out;
use db_query::val::Value;
use dbkv::copy::Stop;
use dbkv::session::many::{self, Gate, Many, Refused};
use dbkv::session::{self, Fail};
use dbspec::seams::Damage;
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};

/// The pages `Sql::check` reads before it lets others go on.
const STEP: u64 = 64;

/// Any number of reads at once, or one other call. Who waits to be alone goes before reads that come later, and reads that waited for it go before the next.
#[derive(Default)]
struct Door {
    state: Mutex<State>,
    news: Condvar,
}

#[derive(Default)]
struct State {
    readers: u32,
    alone: bool,
    /// How many wait to be alone, and how many to read.
    alones: u32,
    reads: u32,
    /// Reads that go before anybody who wants to be alone.
    first: u32,
    /// A call panicked, which leaves the lock behind the door taken for ever.
    stuck: bool,
}

impl Door {
    fn state(&self) -> MutexGuard<'_, State> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    fn wait<'a>(&self, s: MutexGuard<'a, State>) -> MutexGuard<'a, State> {
        self.news.wait(s).unwrap_or_else(PoisonError::into_inner)
    }
}

pub struct Way(Arc<Door>);

impl Gate for Way {
    fn enter(&self) -> bool {
        let mut s = self.0.state();
        while !s.stuck && (s.alone || s.alones > 0 && s.first == 0) {
            s.reads += 1;
            s = self.0.wait(s);
            s.reads -= 1;
        }
        s.first = s.first.saturating_sub(1);
        s.readers += u32::from(!s.stuck);
        !s.stuck
    }

    fn leave(&self) {
        let mut s = self.0.state();
        s.readers -= 1;
        if s.readers == 0 && s.alones > 0 {
            drop(s);
            self.0.news.notify_all();
        }
    }

    fn enter_alone(&self) -> bool {
        let mut s = self.0.state();
        s.alones += 1;
        while !s.stuck && (s.alone || s.readers > 0 || s.first > 0) {
            s = self.0.wait(s);
        }
        s.alones -= 1;
        s.alone = !s.stuck;
        !s.stuck
    }

    fn leave_alone(&self) {
        let mut s = self.0.state();
        s.alone = false;
        s.first = s.reads;
        drop(s);
        self.0.news.notify_all();
    }
}

struct Inner<D: Disk> {
    db: Many<D, Way>,
    door: Arc<Door>,
}

/// Closes the door when a call does not return.
struct Call<'a> {
    door: &'a Door,
    done: bool,
}

impl Drop for Call<'_> {
    fn drop(&mut self) {
        if !self.done {
            self.door.state().stuck = true;
            self.door.news.notify_all();
        }
    }
}

impl<D: Disk> Inner<D> {
    fn call<R>(&self, f: impl FnOnce(&Many<D, Way>) -> R) -> R {
        let mut c = Call { door: &self.door, done: false };
        let r = f(&self.db);
        c.done = true;
        r
    }
}

impl<D: Disk> Drop for Inner<D> {
    /// Lets go of the device: the lock does not drop what it holds.
    fn drop(&mut self) {
        drop(self.call(|db| db.close()));
    }
}

/// A SQL database for any number of threads, if its device is `Send` and `Sync`; a clone is the same database. The device is closed when the last clone and the last handle are gone.
pub struct Sql<D: Disk>(Arc<Inner<D>>);

impl<D: Disk> Clone for Sql<D> {
    fn clone(&self) -> Self {
        Sql(self.0.clone())
    }
}

impl<D: Disk> Sql<D> {
    pub fn new(sql: session::Sql<D>) -> Self {
        let door = Arc::new(Door::default());
        Sql(Arc::new(Inner { db: Many::new(sql, Way(door.clone())), door }))
    }

    /// A connection: `BEGIN`, `COMMIT` and every other statement. Its calls wait for those of others, and for reads that are at the store just then.
    pub fn session(&self) -> Result<Session<D>, Fail> {
        Ok(Session { of: self.0.clone(), it: Some(self.0.call(|db| db.session())?) })
    }

    /// What has committed, as it is now, for any number of statements that only read.
    pub fn reader(&self) -> Result<Reader<D>, Fail> {
        Ok(Reader { of: self.0.clone(), it: Some(self.0.call(|db| db.reader())?) })
    }

    /// Copies what is committed now to a new database on `dev`, with a log of `log` blocks, `most` entries a step, while others read and write.
    pub fn backup<E: Disk>(&self, dev: E, log: u64, most: usize) -> Result<session::Sql<E>, Stop> {
        use dbkv::api::Error;
        let r = self.reader().map_err(|e| Stop::Source(if matches!(e, Fail::Store(_)) { Error::Full } else { Error::Closed }))?;
        let mut to = r.with(|r| r.copier(dev, log)).map_err(Stop::Dest)?;
        while !r.with(|r| r.step(&mut to, most))? {}
        r.with(|r| r.finish(to)).map_err(|_| Stop::Dest(Error::Closed))
    }

    /// Reads every page in use and returns the damaged ones, and how many were not read since the log still has them, while others go on. `None`: the device failed before.
    pub fn check(&self) -> Option<(Vec<Damage>, u64)> {
        let (mut bad, mut logged, mut from) = (Vec::new(), 0, Some(0));
        while let Some(p) = from {
            let s = self.0.call(|db| db.check(p, STEP))?;
            bad.extend(s.bad);
            logged += s.logged;
            from = s.next;
        }
        Some((bad, logged))
    }

    /// Keeps about `pages` pages of 4 KiB in memory from now on.
    pub fn set_cache(&self, pages: usize) {
        self.0.call(|db| db.set_cache(pages));
    }
}

/// A connection; dropping it rolls back what it has open.
pub struct Session<D: Disk> {
    of: Arc<Inner<D>>,
    /// `None` only while it is dropped.
    it: Option<many::Session<D, Way>>,
}

impl<D: Disk> Session<D> {
    /// Runs one statement (`dbkv::session::Sql::run`).
    pub fn run(&mut self, sql: &[u8], params: &Vec<Value>) -> Result<Out, Fail> {
        let it = self.it.as_mut().ok_or(Fail::Closed)?;
        self.of.call(|_| it.run(sql, params))
    }
}

impl<D: Disk> Drop for Session<D> {
    fn drop(&mut self) {
        if let Some(it) = self.it.take() {
            self.of.call(|_| it.end());
        }
    }
}

/// A snapshot; any number of threads may ask it at once. While it is there the database keeps what it sees, so it should not be kept for long.
pub struct Reader<D: Disk> {
    of: Arc<Inner<D>>,
    it: Option<many::Reader<D, Way>>,
}

impl<D: Disk> Reader<D> {
    fn with<R>(&self, f: impl FnOnce(&many::Reader<D, Way>) -> R) -> R {
        // it is there until `drop`
        self.of.call(|_| f(self.it.as_ref().unwrap()))
    }

    /// Runs one statement that only reads. Others go on beside it, those that write too.
    pub fn query(&self, sql: &[u8], params: &Vec<Value>) -> Result<Out, Refused> {
        self.with(|r| r.query(sql, params))
    }
}

impl<D: Disk> Drop for Reader<D> {
    fn drop(&mut self) {
        if let Some(it) = self.it.take() {
            self.of.call(|_| it.end());
        }
    }
}
