//! `dbkv::session::many`, SQL for many threads, with what Verus has no way to write: handles that give themselves back when they are dropped, threads that sleep while they wait, and
//! an answer, not a hang, after a panic. As with `Db`, nothing proved rests on it.
use db_disk::disk::Disk;
use db_query::exec::Out;
use db_query::val::Value;
use dbkv::copy::Stop;
use dbkv::session::many::{self, Departed, Gate, Many, Refused};
use dbkv::session::{self, Fail};
use dbspec::seams::{Damage, DbError};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};

/// The pages `Sql::check` reads before it lets others go on.
const STEP: u64 = 64;

/// Any number of reads at once, or one other call. Who waits to be alone goes before reads that come later, and reads that waited for it go before the next.
///
/// Of those who want to be alone, who needs the device and who does not (to begin or end a snapshot) take turns, or a crowd of readers would let no statement through.
///
/// Calls that need the device wait while it is out for a flush, and then go in the order they came. So a commit that waited is made before the next flush, which comes after it in the row, and
/// is flushed by it: however many sessions commit at once, each waits for two flushes at most, and one flush serves them all.
#[derive(Default)]
struct Door {
    state: Mutex<State>,
    news: Condvar,
}

#[derive(Default)]
struct State {
    readers: u32,
    alone: bool,
    /// The device is out.
    out: bool,
    /// Those who wait to be alone, and to read, where the device need not be there.
    alones: u32,
    reads: u32,
    /// Those who wait to be alone with the device: the numbers `served..drawn`.
    served: u64,
    drawn: u64,
    /// It is the turn of one of these.
    homes: bool,
    /// Reads that wait for the device.
    home_reads: u32,
    /// Reads that go before anybody who wants to be alone.
    first: u32,
    /// How often the device came back, and whether a flush failed.
    landed: u64,
    failed: bool,
    /// A thread is at a flush, or on the way to one.
    leading: bool,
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
    fn enter(&self, home: bool) -> bool {
        let mut s = self.0.state();
        let mut waited = false;
        while !s.stuck && (s.alone || home && s.out || s.first == 0 && (s.alones > 0 || !s.out && s.served < s.drawn)) {
            waited = true;
            *(if home { &mut s.home_reads } else { &mut s.reads }) += 1;
            s = self.0.wait(s);
            *(if home { &mut s.home_reads } else { &mut s.reads }) -= 1;
        }
        if waited {
            s.first = s.first.saturating_sub(1);
        }
        s.readers += u32::from(!s.stuck);
        let (ok, news) = (!s.stuck, waited && s.first == 0);
        drop(s);
        if news {
            self.0.news.notify_all();
        }
        ok
    }

    fn leave(&self) {
        let mut s = self.0.state();
        s.readers -= 1;
        if s.readers == 0 && (s.alones > 0 || s.served < s.drawn) {
            drop(s);
            self.0.news.notify_all();
        }
    }

    fn enter_alone(&self, home: bool) -> bool {
        let mut s = self.0.state();
        if home {
            let n = s.drawn;
            s.drawn += 1;
            while !s.stuck && (s.alone || s.readers > 0 || s.first > 0 || s.out || s.alones > 0 && !s.homes || s.served != n) {
                s = self.0.wait(s);
            }
            s.served += 1;
            s.homes = false;
        } else {
            s.alones += 1;
            while !s.stuck && (s.alone || s.readers > 0 || s.first > 0 || s.homes && !s.out && s.served < s.drawn) {
                s = self.0.wait(s);
            }
            s.alones -= 1;
            s.homes = true;
        }
        s.alone = !s.stuck;
        !s.stuck
    }

    fn leave_alone(&self) {
        let mut s = self.0.state();
        s.alone = false;
        s.first = s.reads + if s.out { 0 } else { s.home_reads };
        drop(s);
        self.0.news.notify_all();
    }

    fn away(&self) {
        self.0.state().out = true;
    }

    fn back(&self, ok: bool) {
        let mut s = self.0.state();
        s.out = false;
        s.landed += 1;
        s.failed |= !ok;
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

    /// Returns when all is on the drive that has committed before, by this thread or by one it heard of. If not this thread, another flushes.
    fn settle(&self) -> Result<(), Fail> {
        let mut s = self.door.state();
        // a flight that comes back from now on left after those commits: they are made only while the device is there, and `back` counts before anybody can make one
        let since = s.landed;
        loop {
            if s.failed || s.stuck {
                return Err(Fail::Store(DbError::Io));
            }
            if s.landed > since {
                return Ok(());
            }
            if !s.leading {
                break;
            }
            s = self.door.wait(s);
        }
        s.leading = true;
        drop(s);
        let r = self.call(|db| match db.depart()? {
            Departed::Done(_) => Ok(()),
            Departed::Out(f) => f.flush().land().map(|_| ()),
        });
        self.door.state().leading = false;
        self.door.news.notify_all();
        r
    }
}

impl<D: Disk> Drop for Inner<D> {
    /// Lets go of the device: the lock does not drop what it holds. What `Session::run_lazy` left is flushed; who wants to know how that went calls `Sql::sync`.
    fn drop(&mut self) {
        let _ = self.settle();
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

    /// What has committed, as it is now, for any number of statements that only read. It waits until all of that is on the drive, one flush at most; its statements wait for no
    /// flush, unless they need a page that is not in memory.
    pub fn reader(&self) -> Result<Reader<D>, Fail> {
        let it = self.0.call(|db| db.reader())?;
        let late = it.is_late();
        let r = Reader { of: self.0.clone(), it: Some(it) };
        if late {
            self.0.settle()?;
        }
        Ok(r)
    }

    /// Returns when all that has committed is on the drive: after `Session::run_lazy`.
    pub fn sync(&self) -> Result<(), Fail> {
        self.0.settle()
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
    /// Runs one statement (`dbkv::session::Sql::run`). It returns when all that its answer rests on is on the drive, its own commit and those it saw. Sessions that
    /// commit at the same time share a flush.
    pub fn run(&mut self, sql: &[u8], params: &Vec<Value>) -> Result<Out, Fail> {
        let it = self.it.as_mut().ok_or(Fail::Closed)?;
        let (r, late) = self.of.call(|_| it.run_lazy(sql, params));
        if late {
            self.of.settle()?;
        }
        r
    }

    /// `run`, but it does not wait: a crash may take back what this commits, and what it saw of others, until `Sql::sync` or any later `run` that waited has returned. What is
    /// taken back are always the last transactions, never one without all that committed after it.
    pub fn run_lazy(&mut self, sql: &[u8], params: &Vec<Value>) -> Result<Out, Fail> {
        let it = self.it.as_mut().ok_or(Fail::Closed)?;
        self.of.call(|_| it.run_lazy(sql, params)).0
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
