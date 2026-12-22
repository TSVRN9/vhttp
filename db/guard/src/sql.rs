//! `dbkv::session::many`, SQL for many threads, with what Verus has no way to write: handles that give themselves back when they are dropped, threads that sleep while they wait, and
//! an answer, not a hang, after a panic. As with `Db`, nothing proved rests on it.
use crate::transact::{transact, Runs, Tx};
use db_disk::disk::Disk;
use db_query::exec::Out;
use db_query::val::Value;
use dbkv::copy::Stop;
use dbkv::session::many::{self, Departed, Gate, Many, Refused};
use dbkv::session::{self, Fail};
use dbkv::stmt::{read, Kind};
use dbspec::seams::{Damage, DbError};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering::SeqCst};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError, RwLock};
use std::thread::{self, ThreadId};

/// The pages `Sql::check` reads before it lets others go on.
const STEP: u64 = 64;

/// So many calls may be alone, one after the other, while reads wait.
const TURN: u32 = 8;

/// Any number of reads at once, or one other call. Who waits to be alone goes before reads that come later; reads that waited for `TURN` of those
/// go before the next. (If they went before every next one, a commit, which is alone about four times, would wait that often until each reader has been woken.)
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
    /// Calls that were alone while reads waited, since a read got in.
    streak: u32,
    /// Reads that go before anybody who wants to be alone.
    first: u32,
    /// How often the device came back with all that had been written on the drive, and whether a flush failed.
    landed: u64,
    failed: bool,
    /// `Inner::shut` is closing it, or has.
    closing: bool,
    /// It is done: what had committed is on the drive, unless `failed`.
    shut: bool,
    /// How many calls of `Session::run_lazy` have returned.
    lazy: u64,
    /// It has flushed and brings the device back: before anybody else who wants to be alone.
    landing: Option<ThreadId>,
    /// The thread that is at a flush, or on the way to one.
    leader: Option<ThreadId>,
    /// A call panicked, which leaves the lock behind the door taken for ever.
    stuck: bool,
}

impl State {
    /// A call that was refused as `Closed` may go to the database that `reopen` opens (`House::now` waits for it).
    fn moved(&self) -> bool {
        self.closing && !self.stuck
    }

    /// Another number, and there may be a commit that somebody was told of since.
    fn age(&self) -> (u64, u64) {
        (self.landed, self.lazy)
    }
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
        s.streak = 0;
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
            let me = thread::current().id();
            while !s.stuck && (s.landing.is_some_and(|t| t != me) || s.alone || s.readers > 0 || s.first > 0 || s.homes && !s.out && s.served < s.drawn) {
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
        let waiting = s.reads + if s.out { 0 } else { s.home_reads };
        s.streak += u32::from(waiting > 0);
        if s.streak >= TURN {
            s.first = waiting;
        }
        drop(s);
        self.0.news.notify_all();
    }

    fn away(&self) {
        self.0.state().out = true;
    }

    fn back(&self, ok: bool) {
        let mut s = self.0.state();
        s.out = false;
        s.landing = None;
        s.landed += u64::from(ok);
        s.failed |= !ok;
    }

    /// If nobody else is on the way to a flush, nor waits to make a commit that could share it.
    fn lead(&self) -> bool {
        let mut s = self.0.state();
        let ok = s.leader.is_none() && s.served == s.drawn;
        if ok {
            s.leader = Some(thread::current().id());
        }
        ok
    }
}

struct Inner<D: Disk> {
    db: Many<D, Way>,
    door: Arc<Door>,
    fresh: Mutex<Fresh<D>>,
}

/// A snapshot of all that was on the drive at the last landing, for whoever wants one until the next. It has every commit that a client was told of, since `run` returns after the
/// landing, and none that a crash could take back: so a reader waits for no flush, and need not be made.
struct Fresh<D: Disk> {
    /// With `State::age` from before it was made.
    it: Option<((u64, u64), Arc<Held<D>>)>,
    /// Somebody asked for a reader since the last landing. If nobody did, the next leaves none: a snapshot costs memory while others write.
    wanted: bool,
}

/// A snapshot that gives itself back.
struct Held<D: Disk> {
    /// `None` only while it is dropped.
    it: Option<many::Reader<D, Way>>,
    door: Arc<Door>,
}

impl<D: Disk> Drop for Held<D> {
    fn drop(&mut self) {
        if let Some(it) = self.it.take() {
            guarded(&self.door, || it.shed());
        }
    }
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

fn guarded<R>(door: &Door, f: impl FnOnce() -> R) -> R {
    let mut c = Call { door, done: false };
    let r = f();
    c.done = true;
    r
}

impl<D: Disk> Inner<D> {
    fn new(sql: session::Sql<D>) -> Arc<Self> {
        let door = Arc::new(Door::default());
        Arc::new(Inner { db: Many::new(sql, Way(door.clone())), door, fresh: Mutex::new(Fresh { it: None, wanted: false }) })
    }

    fn call<R>(&self, f: impl FnOnce(&Many<D, Way>) -> R) -> R {
        guarded(&self.door, || f(&self.db))
    }

    fn fresh(&self) -> MutexGuard<'_, Fresh<D>> {
        self.fresh.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Whoever asks from now on gets this one. The one before is given back when nobody has it any more.
    fn renew(&self, it: Option<((u64, u64), Arc<Held<D>>)>) {
        let old = std::mem::replace(&mut self.fresh().it, it);
        drop(old);
    }

    fn held(&self, it: many::Reader<D, Way>) -> Arc<Held<D>> {
        Arc::new(Held { it: Some(it), door: self.door.clone() })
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
            if s.landed > since || s.shut {
                return Ok(());
            }
            if s.leader.is_none() {
                break;
            }
            s = self.door.wait(s);
        }
        s.leader = Some(thread::current().id());
        drop(s);
        let r = self.call(|db| db.depart()).and_then(|d| self.fly(d)).map_err(|e| {
            // it was not closed (`shut` leads when it does that), so its device failed in a commit
            self.door.state().failed = true;
            if matches!(e, Fail::Closed) { Fail::Store(DbError::Io) } else { e }
        });
        self.resign();
        r
    }

    /// Brings home what departed. This thread leads.
    fn fly(&self, d: Departed<D, Way>) -> Result<(), Fail> {
        let Departed::Out(f) = d else { return Ok(()) };
        let look = std::mem::take(&mut self.fresh().wanted);
        self.call(|_| {
            let f = f.flush();
            let (landed, lazy) = {
                let mut s = self.door.state();
                s.landing = Some(thread::current().id());
                s.age()
            };
            let (_, view) = f.land_with(look)?;
            // nobody else lands while this thread leads
            self.renew(view.map(|v| ((landed + 1, lazy), self.held(v))));
            Ok(())
        })
    }

    /// Closes the database, with all that had committed on the drive if that can be, and drops the device. `None`: a call that panicked has it. `false`: the flush failed. Who waits in `settle` learns it too.
    fn shut(&self) -> Option<bool> {
        self.renew(None);
        let mut s = self.door.state();
        while s.leader.is_some() && !s.stuck {
            s = self.door.wait(s);
        }
        if s.stuck {
            return None;
        }
        // so nobody flies, and no `settle` comes between closing and flushing
        s.leader = Some(thread::current().id());
        s.closing = true;
        drop(s);
        let ok = self.call(|db| db.close().map(|(mut sql, _)| sql.sync().is_ok()))?;
        let mut s = self.door.state();
        s.shut = true;
        s.failed |= !ok;
        s.leader = None;
        drop(s);
        self.door.news.notify_all();
        Some(ok)
    }

    /// Another may lead, if it was this thread.
    fn resign(&self) {
        let mut s = self.door.state();
        if s.leader == Some(thread::current().id()) {
            s.leader = None;
            drop(s);
            self.door.news.notify_all();
        }
    }
}

impl<D: Disk> Drop for Inner<D> {
    /// Lets go of the device, unless a call panicked and has the lock for ever: the lock does not drop what it holds. What `Session::run_lazy` left is flushed; who wants to know how that went calls `Sql::sync`.
    fn drop(&mut self) {
        if !self.door.state().shut {
            self.shut();
        }
    }
}

struct House<D: Disk> {
    now: RwLock<Now<D>>,
    /// `Now::turn`, to look at without the lock.
    turn: AtomicU64,
    /// The last turn before which the flush failed.
    gone: AtomicU64,
    /// What `set_cache` said last; 0: nothing.
    cache: AtomicUsize,
}

struct Now<D: Disk> {
    /// `None` after a `reopen` that failed.
    db: Option<Arc<Inner<D>>>,
    /// How often it was opened again.
    turn: u64,
    /// The flush before it was closed failed.
    short: bool,
}

impl<D: Disk> House<D> {
    /// Waits for a `reopen` that is under way.
    fn now(&self) -> Result<(Arc<Inner<D>>, u64), Fail> {
        let now = self.now.read().unwrap_or_else(PoisonError::into_inner);
        Ok((now.db.clone().ok_or(Fail::Closed)?, now.turn))
    }
}

/// What `Sql::reopen` did.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Reopened {
    /// Every commit is there.
    Whole,
    /// The last flush failed, or the device had failed before. Commits that nobody but the caller of a `run_lazy` was told of may be gone, and so may those that were answered with `Io`.
    Short,
    /// Nothing: somebody else had opened it again.
    Before,
}

/// Why `Sql::reopen` failed.
#[derive(Debug)]
pub enum Reopen<E> {
    /// A call panicked and has the device for ever; it can be opened when the process has ended.
    Stuck,
    /// What the function said that was to open it.
    Open(E),
}

/// A SQL database for any number of threads, if its device is `Send` and `Sync`; a clone is the same database. The device is closed when the last clone and the last handle are gone.
pub struct Sql<D: Disk>(Arc<House<D>>, /** `House::gone` as this handle has told it. */ AtomicU64);

impl<D: Disk> Clone for Sql<D> {
    fn clone(&self) -> Self {
        Sql(self.0.clone(), AtomicU64::new(self.1.load(SeqCst)))
    }
}

impl<D: Disk> Sql<D> {
    pub fn new(sql: session::Sql<D>) -> Self {
        Sql(Arc::new(House { now: RwLock::new(Now { db: Some(Inner::new(sql)), turn: 0, short: false }), turn: AtomicU64::new(0), cache: AtomicUsize::new(0), gone: AtomicU64::new(0) }), AtomicU64::new(0))
    }

    /// Closes the database, and goes on with the one that `open` opens: after `Io`, or to make its file longer after `Full`. The clones and the sessions stay good, and their calls wait meanwhile. A transaction
    /// that was open is rolled back, and its session answers `RolledBack` until it is told ROLLBACK; a `Reader` answers `Closed`. What `run_lazy` left is flushed before, if that can be.
    ///
    /// `open` is called when the device was dropped, and must not use this database. If it fails, all calls answer `Closed`, and this can be tried again.
    pub fn reopen<E>(&self, open: impl FnOnce() -> Result<session::Sql<D>, E>) -> Result<Reopened, Reopen<E>> {
        self.told(self.reopen_as(None, open))
    }

    /// How often it was opened again.
    pub fn turn(&self) -> u64 {
        self.0.turn.load(SeqCst)
    }

    /// `turn`, once a `reopen` under way is over: that one closes the database before it counts, so who finds it closed could still read the turn before.
    pub(crate) fn turn_after(&self) -> u64 {
        self.0.now.read().unwrap_or_else(PoisonError::into_inner).turn
    }

    /// `reopen`, unless that was done since `turn` was read: of many threads that all see the same failure, one opens the database.
    pub fn reopen_since<E>(&self, turn: u64, open: impl FnOnce() -> Result<session::Sql<D>, E>) -> Result<Reopened, Reopen<E>> {
        self.told(self.reopen_as(Some(turn), open))
    }

    /// Whoever hears `Short` needs no `Io` from `sync` for it.
    fn told<E>(&self, r: Result<Reopened, Reopen<E>>) -> Result<Reopened, Reopen<E>> {
        if matches!(r, Ok(Reopened::Short)) {
            self.1.fetch_max(self.0.gone.load(SeqCst), SeqCst);
        }
        r
    }

    /// `reopen_since`, for one who passes on to nobody what it says: `sync` will tell of a `Short`.
    pub(crate) fn reopen_as<E>(&self, turn: Option<u64>, open: impl FnOnce() -> Result<session::Sql<D>, E>) -> Result<Reopened, Reopen<E>> {
        let mut now = self.0.now.write().unwrap_or_else(PoisonError::into_inner);
        if now.db.is_some() && turn.is_some_and(|t| t != now.turn) {
            return Ok(Reopened::Before);
        }
        // if there is none, a call of this that failed has closed it
        if let Some(old) = &now.db {
            now.short = !old.shut().ok_or(Reopen::Stuck)?;
            if now.short {
                self.0.gone.store(now.turn + 1, SeqCst);
            }
        }
        now.db = None;
        now.turn += 1;
        self.0.turn.store(now.turn, SeqCst);
        let db = Inner::new(open().map_err(Reopen::Open)?);
        match self.0.cache.load(SeqCst) {
            0 => {}
            n => db.call(|db| db.set_cache(n)),
        }
        now.db = Some(db);
        Ok(if now.short { Reopened::Short } else { Reopened::Whole })
    }

    /// A connection: `BEGIN`, `COMMIT` and every other statement. Its calls wait for those of others, and for reads that are at the store just then.
    pub fn session(&self) -> Result<Session<D>, Fail> {
        // if it is closed just now, the first call moves on
        let (of, turn) = self.0.now()?;
        let it = match of.call(|db| db.session()) {
            Err(_) if of.door.state().moved() => None,
            r => Some(r?),
        };
        Ok(Session { it, of, house: self.0.clone(), turn, lost: false, owes: None, firm: false })
    }

    /// A snapshot for any number of statements that only read: every commit that was told to anybody before this call, and none that is not on the drive. Its statements wait for no flush,
    /// unless they need a page that is not in memory; nor does this, but for the first after a while.
    pub fn reader(&self) -> Result<Reader<D>, Fail> {
        loop {
            let me = self.0.now()?.0;
            match Self::reader_of(&me) {
                // `reopen` closed it just then
                Err(Fail::Closed) if me.door.state().moved() => {}
                r => return r,
            }
        }
    }

    fn reader_of(me: &Arc<Inner<D>>) -> Result<Reader<D>, Fail> {
        let now = {
            let s = me.door.state();
            if s.failed || s.stuck {
                return Err(Fail::Closed);
            }
            s.age()
        };
        {
            let mut f = me.fresh();
            f.wanted = true;
            match &f.it {
                Some((n, it)) if *n == now => return Ok(Reader { it: it.clone(), of: me.clone() }),
                _ => {},
            }
        }
        let it = me.call(|db| db.reader())?;
        let late = it.is_late();
        let it = me.held(it);
        if late {
            me.settle()?;
        } else {
            // if it is older than `now` says, nobody will take it
            me.renew(Some((now, it.clone())));
        }
        Ok(Reader { it, of: me.clone() })
    }

    /// Returns when all that has committed is on the drive. If the last flush before a `reopen` failed, so that commits by `run_lazy` may be gone, it says `Io`, once to each
    /// clone that did not hear `Short`.
    pub fn sync(&self) -> Result<(), Fail> {
        let r = loop {
            let me = self.0.now()?.0;
            let r = me.settle();
            // `reopen` closed it just then, and flushed: `settle` knows how that went
            if !matches!(r, Err(Fail::Closed)) || !me.door.state().moved() {
                break r;
            }
        };
        // set before anybody can use what was opened
        let gone = self.0.gone.load(SeqCst);
        if self.1.fetch_max(gone, SeqCst) < gone {
            return Err(Fail::Store(DbError::Io));
        }
        r
    }

    /// Copies what is committed now to a new database on `dev`, with a log of `log` blocks, `most` entries a step, while others read and write.
    pub fn backup<E: Disk>(&self, dev: E, log: u64, most: usize) -> Result<session::Sql<E>, Stop> {
        use dbkv::api::Error;
        let r = self.reader().map_err(|e| Stop::Source(match e {
            Fail::Store(DbError::Full) => Error::Full,
            Fail::Store(_) => Error::Io,
            _ => Error::Closed,
        }))?;
        // only what reads the source is a call: a panic of `dev` is not its business
        let mut to = r.snap().copier(dev, log).map_err(Stop::Dest)?;
        loop {
            r.of.call(|_| to.fetch(most))?;
            let (next, done) = to.store();
            to = next;
            if done? {
                return to.finish().map_err(|_| Stop::Dest(Error::Closed));
            }
        }
    }

    /// Reads every page in use and returns the damaged ones, and how many were not read since the log still has them, while others go on. `None`: the device failed before.
    pub fn check(&self) -> Option<(Vec<Damage>, u64)> {
        'anew: loop {
            let me = self.0.now().ok()?.0;
            let (mut bad, mut logged, mut from) = (Vec::new(), 0, Some(0));
            while let Some(p) = from {
                let Some(s) = me.call(|db| db.check(p, STEP)) else {
                    if me.door.state().moved() {
                        continue 'anew;
                    }
                    return None;
                };
                bad.extend(s.bad);
                logged += s.logged;
                from = s.next;
            }
            return Some((bad, logged));
        }
    }

    /// Keeps about `pages` pages of 4 KiB in memory from now on, also after `reopen`.
    pub fn set_cache(&self, pages: usize) {
        let pages = pages.max(1);
        self.0.cache.store(pages, SeqCst);
        if let Ok((me, _)) = self.0.now() {
            me.call(|db| db.set_cache(pages));
        }
    }
}

/// A connection; dropping it rolls back what it has open.
pub struct Session<D: Disk> {
    /// `None` while it is dropped or `reopen` is under way or failed.
    it: Option<many::Session<D, Way>>,
    of: Arc<Inner<D>>,
    house: Arc<House<D>>,
    /// `Now::turn` of `of`.
    turn: u64,
    /// `reopen` ended its transaction, and it was not told ROLLBACK or COMMIT since.
    lost: bool,
    /// `State::landed` when `run_lazy` last returned, unless this session waited since: if nothing has landed after that, a crash or a `reopen` can take back what it did.
    owes: Option<u64>,
    /// It has waited since its open transaction began, and that sees no more than it saw then.
    firm: bool,
}

impl<D: Disk> Session<D> {
    /// Runs one statement (`dbkv::session::Sql::run`). It returns when all that its answer rests on is on the drive, its own commit and those it saw. Sessions that
    /// commit at the same time share a flush.
    pub fn run(&mut self, sql: &[u8], params: &Vec<Value>) -> Result<Out, Fail> {
        let firm = self.firm;
        // in a firm transaction only a COMMIT may have to wait, and it can do that by itself
        let f = |_: &Inner<D>, it: &mut many::Session<D, Way>| if firm { (it.run_lazy(sql, params), None) } else { it.run_off(sql, params) };
        let ((r, late), off) = self.ask(sql, f, |r| ((r, false), None), |r| &r.0 .0)?;
        let open = self.it.as_ref().is_some_and(|it| !it.is_idle());
        self.firm &= open;
        if let Some(d) = off {
            let home = self.of.fly(d);
            self.of.resign();
            home?;
        } else if late {
            // it may have been told to lead, and could not depart
            self.of.resign();
            // `Io`: whether it is there is seen when the database is open again. `Closed`: nothing was done
            if self.firm || firm && matches!((read(sql).0, &r), (Kind::Rollback, Ok(_))) || matches!(r, Err(Fail::Closed | Fail::Store(DbError::Io))) {
                return r;
            }
            self.of.settle()?;
        }
        if !matches!(r, Err(Fail::Closed | Fail::Store(DbError::Io))) && !self.lost {
            self.firm = open;
            if late {
                self.owes = None;
            }
        }
        r
    }

    /// `run`, but it does not wait: a crash may take back what this commits, and what it saw of others, until `Session::sync` or any later `run` that waited has returned. What is
    /// taken back are always the last transactions, never one without all that committed after it. If `Sql::reopen` could not flush them, the next call of this session does nothing and says `Io`.
    pub fn run_lazy(&mut self, sql: &[u8], params: &Vec<Value>) -> Result<Out, Fail> {
        let f = |of: &Inner<D>, it: &mut many::Session<D, Way>| {
            // it would keep in memory what each of these changes
            of.renew(None);
            let (r, late) = it.run_lazy(sql, params);
            let mut s = of.door.state();
            s.lazy += 1;
            // if nothing is late, all it was told of so far is on the drive
            let kept = !late && matches!(r, Err(Fail::Closed | Fail::Store(DbError::Busy | DbError::Io)));
            (r, (!kept).then_some(late.then_some(s.landed)))
        };
        let (r, owes) = self.ask(sql, f, |r| (r, None), |r| &r.0)?;
        self.owes = owes.unwrap_or(self.owes);
        self.firm = false;
        r
    }

    /// Returns when all that this session was told of is on the drive: after `run_lazy`.
    pub fn sync(&mut self) -> Result<(), Fail> {
        self.stay()?;
        self.of.settle()?;
        self.owes = None;
        Ok(())
    }

    /// Runs `f` as one transaction and commits it: `Ok` when it is on the drive, whole, with all that it read. If others changed what it read (`Conflict`), or the database was opened again meanwhile (a longer file, `compact`),
    /// nothing of it has happened, and `f` is **run again** from its start, on what is there then: so it should do nothing outside of the database that must not be done twice. Each time it sees one state, that no other transaction changes under it.
    /// If `f` returns `Err`, or panics, all is rolled back. If the transaction ended by an error, `f` cannot make an `Ok` of it. `Io` leaves open whether it was committed, and is never followed by another try.
    /// With BEGIN sent and not ended it is `TxnControl`, and that transaction stays.
    pub fn transact<T, E: From<Fail>>(&mut self, f: impl FnMut(&mut Tx) -> Result<T, E>) -> Result<T, E> {
        transact(self, f)
    }

    /// `Sql::turn` of the database that the last call ran on.
    pub fn turn(&self) -> u64 {
        self.turn
    }

    /// No transaction is open, and none is lost.
    pub fn is_idle(&self) -> bool {
        !self.lost && self.it.as_ref().is_none_or(|it| it.is_idle())
    }

    /// One call of this connection, on the database as it was opened last. `own` makes the answer when the call is not needed, `says` finds it.
    fn ask<R>(
        &mut self,
        sql: &[u8],
        f: impl Fn(&Inner<D>, &mut many::Session<D, Way>) -> R,
        own: impl Fn(Result<Out, Fail>) -> R,
        says: impl Fn(&R) -> &Result<Out, Fail>,
    ) -> Result<R, Fail> {
        loop {
            self.stay()?;
            if self.lost {
                // as `session::Sql` answers after an error that ended the transaction
                let k = read(sql).0;
                self.lost = !matches!(k, Kind::Commit | Kind::Rollback);
                return Ok(own(if matches!(k, Kind::Rollback) { Ok(Out::Done) } else { Err(Fail::RolledBack) }));
            }
            let it = self.it.as_mut().ok_or(Fail::Closed)?;
            let r = self.of.call(|_| f(&self.of, it));
            // `reopen` closed it before it came to the statement: nothing was done, so do it on the next one, when that is there
            let closed = matches!(says(&r), Err(Fail::Closed)) && self.of.door.state().moved();
            if !closed || self.house.now().is_err() {
                return Ok(r);
            }
        }
    }

    /// Sees to it that this has a connection to the database that was opened last.
    fn stay(&mut self) -> Result<(), Fail> {
        while self.turn != self.house.turn.load(SeqCst) || self.it.is_none() {
            if let Some(it) = self.it.take() {
                self.lost |= !it.is_idle();
                self.of.call(|_| it.end());
            }
            self.firm = false;
            {
                let s = self.of.door.state();
                // what it did before the last landing is there, and after it too if the last flush went well
                if self.owes.is_some_and(|n| s.failed && s.landed <= n) {
                    self.owes = None;
                    return Err(Fail::Store(DbError::Io));
                }
            }
            let (of, turn) = self.house.now()?;
            (self.of, self.turn, self.owes) = (of, turn, None);
            match self.of.call(|db| db.session()) {
                Err(_) if self.of.door.state().moved() => {}
                r => self.it = Some(r?),
            }
        }
        Ok(())
    }
}

impl<D: Disk> Runs for Session<D> {
    fn run(&mut self, sql: &[u8], params: &Vec<Value>) -> Result<Out, Fail> {
        Session::run(self, sql, params)
    }
    fn is_idle(&self) -> bool {
        Session::is_idle(self)
    }
    fn behind(&self) -> bool {
        self.turn != self.house.turn.load(SeqCst)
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
    it: Arc<Held<D>>,
    /// Dropped after the snapshot is given back.
    of: Arc<Inner<D>>,
}

impl<D: Disk> Reader<D> {
    fn snap(&self) -> &many::Reader<D, Way> {
        // it is there until `drop`
        self.it.it.as_ref().unwrap()
    }

    /// Runs one statement that only reads. Others go on beside it, those that write too.
    pub fn query(&self, sql: &[u8], params: &Vec<Value>) -> Result<Out, Refused> {
        self.of.call(|_| self.snap().query(sql, params))
    }
}
