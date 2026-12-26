//! A SQL database in one file, for any number of threads: made whole or not at all, refused if it is something else, longer by itself when it is full, and open again after the device failed.
//! Plain Rust around `crate::sql`; docs/db/kvdb/threads.md, "In a file".
use crate::sql::{self, Reopen, Reopened, Sql};
use crate::transact::{transact, Runs, Tx};
pub use db_disk::either::Flushes;
use db_disk::disk::{Disk, BLOCK};
use db_disk_file::{FileDisk, Held, Lock};
use db_query::exec::Out;
use db_query::val::Value;
use dbkv::api::Error;
use dbkv::copy::Stop;
use dbkv::session::{self, copy::SqlSnap, Fail};
use dbpager::duo::{made_for, Content};
use dbpager::refused::{glance, Refused};
use dbpager::tree::MOST;
use dbpager::vol::{blocks_for, parts, MAX_LOG};
use dbspec::seams::{Damage, DbError, Harm};
use std::fs::{File, Metadata};
use std::io::{self, ErrorKind, Read};
use std::ops::Deref;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};

/// Why there is no database.
#[derive(Debug)]
pub enum NotOpened {
    File(io::Error),
    /// Another process has it, or this one, or somebody is making it.
    InUse,
    /// A new one was asked for.
    Exists,
    /// No database has a log or as many pages as this.
    Size,
    /// It is no database of this format, or a damaged one.
    Refused(Refused),
    /// It was made for keys and values.
    Pairs,
    /// A call that panicked has the device until the process ends.
    Stuck,
}

impl std::fmt::Display for NotOpened {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            NotOpened::File(e) => write!(f, "the file: {e}"),
            NotOpened::InUse => write!(f, "the database is in use, or being made"),
            NotOpened::Exists => write!(f, "there is a file already"),
            NotOpened::Size => write!(f, "no database has a log or as many pages as this, or a row is too long for the log"),
            NotOpened::Refused(Refused::Io) => write!(f, "the device failed"),
            NotOpened::Refused(e) => write!(f, "no database of this format, or a damaged one: {e:?}"),
            NotOpened::Pairs => write!(f, "the database holds keys and values, not tables"),
            NotOpened::Stuck => write!(f, "a call that panicked has the device until the process ends"),
        }
    }
}

impl std::error::Error for NotOpened {}

impl From<io::Error> for NotOpened {
    fn from(e: io::Error) -> Self {
        match e.kind() {
            ErrorKind::WouldBlock => NotOpened::InUse,
            ErrorKind::AlreadyExists => NotOpened::Exists,
            _ => NotOpened::File(e),
        }
    }
}

/// Sizes in blocks of 4096 bytes. The log's is fixed for ever and bounds one transaction; the pages' can be raised.
#[derive(Clone, Copy, Debug)]
pub struct Size {
    pub log: u64,
    pub pages: u64,
}

impl Size {
    /// The length of a file; `Size` if there is no such database.
    fn blocks(&self) -> Result<u64, NotOpened> {
        if !(5..=MAX_LOG).contains(&self.log) || self.pages > MOST {
            return Err(NotOpened::Size);
        }
        Ok(blocks_for(self.log, self.pages))
    }
}

impl Default for Size {
    /// 4 MiB, as SQLite's log before a checkpoint, and 64 MiB.
    fn default() -> Self {
        Size { log: 1024, pages: 16384 }
    }
}

/// A file being made: under a temporary name until `publish` or `replace`, and gone if neither comes.
pub struct Draft(db_disk_file::Draft);

impl Draft {
    /// The file that is to be `path`, of `size`, with zeros.
    pub fn new(path: &Path, size: Size) -> Result<(Draft, FileDisk), NotOpened> {
        let (d, disk) = db_disk_file::Draft::new(path, size.blocks()?)?;
        Ok((Draft(d), disk))
    }

    /// `new`, of a copy of the file whose `Metadata` are `old` (`db_disk_file::Draft::like`).
    pub fn like(path: &Path, size: Size, old: &Metadata, owner: bool) -> Result<(Draft, FileDisk), NotOpened> {
        let (d, disk) = db_disk_file::Draft::like(path, size.blocks()?, old, owner)?;
        Ok((Draft(d), disk))
    }

    pub fn len(&self) -> io::Result<u64> {
        Ok(std::fs::metadata(self.0.temporary())?.len())
    }

    /// `db_disk_file::Draft::publish`
    pub fn publish(self) -> io::Result<()> {
        self.0.publish()
    }

    /// `db_disk_file::Draft::replace`
    pub fn replace(self, old: &Lock) -> io::Result<()> {
        self.0.replace(old)
    }
}

/// `Exists` if something has this name.
pub fn must_be_free(path: &Path) -> Result<(), NotOpened> {
    if path.symlink_metadata().is_ok() { Err(NotOpened::Exists) } else { Ok(()) }
}

/// What the first block of a file says, before anything vouches for it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Head {
    /// The blocks of both logs.
    pub logs: u64,
    pub made_for: Content,
    pub flushes: Flushes,
}

/// Nothing is written, so what does not begin as a database that this program knows stays as it is.
pub fn head(path: &Path) -> Result<Head, NotOpened> {
    if !std::fs::metadata(path)?.is_file() {
        return Err(NotOpened::Refused(Refused::NotOurs));
    }
    let mut b = [0; 18];
    match File::open(path).and_then(|mut f| f.read_exact(&mut b)) {
        Err(e) if e.kind() == ErrorKind::UnexpectedEof => Err(NotOpened::Refused(Refused::NotOurs)),
        Err(e) => Err(e.into()),
        Ok(()) => match (glance(&b), Content::of(b[16]), Flushes::of(b[17])) {
            (Some(e), ..) => Err(NotOpened::Refused(e)),
            (_, None, _) => Err(NotOpened::Refused(Refused::Header(Harm::Wrong))),
            (.., None) => Err(NotOpened::Refused(Refused::Flushes(b[17]))),
            (_, Some(made_for), Some(flushes)) => {
                Ok(Head { logs: u64::from_le_bytes([b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15]]), made_for, flushes })
            }
        },
    }
}

/// How the file gets longer.
#[derive(Clone, Copy, Debug)]
pub struct Growth {
    /// Blocks added at a time, at least; a quarter of the file if that is more.
    pub step: u64,
    /// The file never gets longer than this many blocks by itself.
    pub most: u64,
}

impl Default for Growth {
    /// 16 MiB, and as long as a database can be.
    fn default() -> Self {
        Growth { step: 4096, most: u64::MAX }
    }
}

/// How many pages entries take in a new database: a guess, so who relies on it must be ready for `Full`.
#[derive(Clone, Copy, Default)]
pub struct Need {
    cells: u64,
    long: u64,
}

impl Need {
    pub fn add(&mut self, rows: &[(Vec<u8>, Vec<u8>)]) {
        for (k, v) in rows {
            let long = k.len() + v.len() >= 1018;
            self.cells += (k.len() + if long { 17 } else { v.len() + 5 }) as u64;
            self.long += if long { (v.len() as u64).div_ceil(4084) } else { 0 };
        }
    }

    /// Entries stored in order leave their pages at least two thirds full, as a rule. Then an eighth and a MiB of room for what comes.
    pub fn pages(&self) -> u64 {
        let n = self.cells / 2700 + self.long;
        n + n / 8 + 256
    }
}

/// Entries a step of a copy: a commit of the copy, a MiB at most if no value is long.
pub const STEP: usize = 1000;

struct Place {
    file: Arc<Held>,
    /// Blocks of both logs.
    logs: u64,
    /// The file that was to take the place of `file`, if it is not known which of the two has the name.
    new: Option<(Arc<Held>, u64)>,
}

struct Home {
    /// Its name when it was opened, without links.
    path: PathBuf,
    place: Mutex<Place>,
    growth: Growth,
    /// Taken by who makes the file longer: when that last failed.
    failed: Mutex<Option<Instant>>,
}

impl Home {
    fn place(&self) -> MutexGuard<'_, Place> {
        self.place.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// The file, after it is known which it is.
    fn settled(&self) -> Result<MutexGuard<'_, Place>, NotOpened> {
        let mut at = self.place();
        if let Some((new, logs)) = &at.new {
            // while this fails neither may be used: a commit into the one without the name would be lost
            let (new, logs) = (new.settle(&self.path)?.then(|| new.clone()), *logs);
            if let Some(file) = new {
                (at.file, at.logs) = (file, logs);
            }
            at.new = None;
        }
        Ok(at)
    }

    fn open(&self) -> Result<session::Sql<FileDisk>, NotOpened> {
        open(self.settled()?.file.open()?)
    }

    /// A copy with nothing in it that is not needed, in the place of the file, which nobody has open; the length before and after. `None`: the file is as short as it gets.
    /// The copy is the database to go on with: that it holds the same tables is proved (`SqlSnap::finish`).
    fn remake(&self, log: Option<u64>) -> Result<(Option<session::Sql<FileDisk>>, (u64, u64)), NotOpened> {
        let at = self.settled()?;
        let (file, was) = (at.file.clone(), log_like(at.logs).ok_or(NotOpened::Size)?);
        drop(at);
        // `replace` looks again, but that is after all the work
        if !file.settle(&self.path)? {
            return Err(NotOpened::File(io::Error::other("another file has the name now, or none")));
        }
        let disk = file.open()?;
        let (before, lock) = (disk.blocks(), disk.lock()?);
        let like = file.metadata()?;
        let mut src = open(disk)?;
        let c = src.connect();
        let snap = SqlSnap::begin(&mut src, c).map_err(|_| broken("the file's device failed"))?;
        let mut need = Need::default();
        let mut from = Some(vec![]);
        while let Some(k) = from {
            let rows = snap.rows(&mut src, &k, STEP).map_err(|e| copying(Stop::Source(e)))?;
            need.add(&rows.rows);
            from = rows.next;
        }
        let mut size = Size { log: log.unwrap_or(was), pages: need.pages() };
        loop {
            if log.is_none() && blocks_for(size.log, size.pages) >= before {
                return Ok((None, (before, before)));
            }
            let (draft, disk) = Draft::like(&self.path, size, &like, true)?;
            let new = Arc::new(disk.hold(draft.0.temporary())?);
            let mut copy = snap.copier(disk, size.log).map_err(|_| NotOpened::Size)?;
            let done = loop {
                match snap.step(&mut src, &mut copy, STEP) {
                    Ok(false) => {},
                    Ok(true) => break true,
                    Err(Stop::Dest(Error::Full)) => break false,
                    Err(e) => return Err(copying(e)),
                }
            };
            if !done {
                size.pages += size.pages / 2;
                continue;
            }
            let db = snap.finish(copy).map_err(|_| broken("the copy's device failed"))?;
            let (after, logs) = (new.blocks()?, parts(size.log));
            let r = draft.replace(&lock);
            let mut at = self.place();
            if let Err(e) = r {
                // it is `open` that finds out which file it is
                at.new = Some((new, logs));
                return Err(e.into());
            }
            (at.file, at.logs) = (new, logs);
            return Ok((Some(db), (before, after)));
        }
    }

    /// Makes the file longer, which the open database does not notice. `false`: it is as long as it may be, or the drive has no room, or had none a moment ago.
    fn grow(&self, failed: &mut Option<Instant>) -> bool {
        if failed.is_some_and(|t| t.elapsed() < Duration::from_secs(1)) {
            return false;
        }
        let (file, logs) = {
            let at = self.place();
            (at.file.clone(), at.logs)
        };
        let Ok(now) = file.blocks() else { return false };
        // more than `MOST` pages are of no use
        let end = self.growth.most.min(logs.saturating_add(MOST));
        let to = now.saturating_add((now / 4).max(self.growth.step).max(1)).min(end);
        if to <= now {
            return false;
        }
        let ok = file.grow(to).is_ok();
        *failed = (!ok).then(Instant::now);
        ok
    }
}

fn broken(what: &str) -> NotOpened {
    NotOpened::File(io::Error::other(what))
}

fn copying(e: Stop) -> NotOpened {
    match e {
        Stop::Source(Error::Read(place)) => NotOpened::Refused(Refused::Damaged(Damage { place, kind: Harm::Unreadable })),
        Stop::Source(Error::Corrupt(place)) => NotOpened::Refused(Refused::Damaged(Damage { place, kind: Harm::Wrong })),
        Stop::Source(_) => broken("the file's device failed"),
        // an entry that does not fit the new log
        Stop::Dest(Error::TooBig) => NotOpened::Size,
        Stop::Dest(_) => broken("the copy's device failed, or has no room"),
    }
}

fn open(disk: FileDisk) -> Result<session::Sql<FileDisk>, NotOpened> {
    if made_for(&disk) == Some(Content::Pairs) {
        return Err(NotOpened::Pairs);
    }
    session::Sql::open(disk).map_err(|e| NotOpened::Refused(e.why))
}

/// A SQL database in a file. A clone is the same database; it is closed when the last clone, session and reader are gone. `sql::Sql` has the other calls.
///
/// It stays with its file, whatever becomes of the name: renamed or deleted, the file is used, and made longer, until this is closed.
///
/// Closed, the file can be opened again at once, also in a program that is just starting others: the lock is given back, not only closed. If the program is killed at such a moment, the child has it until it runs its own program.
#[derive(Clone)]
pub struct SqlFile {
    db: Sql<FileDisk>,
    home: Arc<Home>,
}

impl Deref for SqlFile {
    type Target = Sql<FileDisk>;

    fn deref(&self) -> &Sql<FileDisk> {
        &self.db
    }
}

impl SqlFile {
    /// A new one. The file has its name only once it is whole and on the drive.
    pub fn create(path: &Path, size: Size, growth: Growth) -> Result<Self, NotOpened> {
        Self::create_as(path, size, growth, Flushes::Two)
    }

    /// `create`, of a file whose commits flush as often as `flushes` says, for ever (`head` tells it). A commit with one takes 0.5 to 0.75 of the time on a fast drive, and half on a slow one.
    /// The price: if the drive loses a write that it said was flushed, a file with one can come back without the commits since the last checkpoint and say nothing, where one with two still has them or is refused
    /// (docs/db/pager/interface.md, "One flush a commit, or two").
    pub fn create_as(path: &Path, size: Size, growth: Growth, flushes: Flushes) -> Result<Self, NotOpened> {
        must_be_free(path)?;
        let (draft, disk) = Draft::new(path, size)?;
        let file = disk.hold(draft.0.temporary())?;
        let db = session::Sql::create_as(disk, size.log, flushes).map_err(|e| match e {
            DbError::Io => NotOpened::File(io::Error::other("the device failed")),
            _ => NotOpened::Size,
        })?;
        draft.publish()?;
        Self::of(path, db, file, growth, parts(size.log))
    }

    /// What a crash or an orderly end left. The file must have been made here or by `dbkv::session::Sql::create`: if it says so and lies, answers mean nothing.
    pub fn open(path: &Path, growth: Growth) -> Result<Self, NotOpened> {
        // before anything is written to it
        let logs = head(path)?.logs;
        let disk = FileDisk::open(path)?;
        let file = disk.hold(path)?;
        Self::of(path, open(disk)?, file, growth, logs)
    }

    pub fn open_or_create(path: &Path, size: Size, growth: Growth) -> Result<Self, NotOpened> {
        Self::open_or_create_as(path, size, growth, Flushes::Two)
    }

    /// `flushes` is for a new file; one that is there keeps what it has.
    pub fn open_or_create_as(path: &Path, size: Size, growth: Growth, flushes: Flushes) -> Result<Self, NotOpened> {
        match Self::open(path, growth) {
            Err(NotOpened::File(e)) if e.kind() == ErrorKind::NotFound => match Self::create_as(path, size, growth, flushes) {
                // another was faster
                Err(NotOpened::Exists) => Self::open(path, growth),
                r => r,
            },
            r => r,
        }
    }

    fn of(path: &Path, db: session::Sql<FileDisk>, file: Held, growth: Growth, logs: u64) -> Result<Self, NotOpened> {
        let place = Mutex::new(Place { file: Arc::new(file), logs, new: None });
        let home = Home { path: path.canonicalize()?, place, growth, failed: Mutex::new(None) };
        Ok(SqlFile { db: Sql::new(db), home: Arc::new(home) })
    }

    /// Copies what is committed now into the new file `to`, while others read and write. It has that name only once it is whole and on the drive, may be read by whom this file may be read, and is a database of its own, with as much room and as long a log as this;
    /// a file that is there is not touched (`Exists`). If this file is made longer or compacted meanwhile, it begins anew, with what is committed then; and that time who wants to do either waits until the copy is there, a statement that finds the file full too.
    pub fn backup_to(&self, to: &Path) -> Result<(), NotOpened> {
        must_be_free(to)?;
        let (mut room, mut tries) = (0, 0);
        loop {
            // or who writes fast enough would never let it finish
            let _still = (tries > 0).then(|| self.home.failed.lock().unwrap_or_else(PoisonError::into_inner));
            let turn = self.db.turn();
            let (file, logs) = {
                let at = self.home.place();
                (at.file.clone(), at.logs)
            };
            let pages = file.blocks()?.saturating_sub(logs).saturating_add(room).min(MOST);
            let size = Size { log: log_like(logs).ok_or(NotOpened::Size)?, pages };
            let (draft, disk) = Draft::like(to, size, &file.metadata()?, false)?;
            match self.db.backup(disk, size.log, STEP) {
                Ok(_copy) => return Ok(draft.publish()?),
                // the same entries can take a little more in another order
                Err(Stop::Dest(Error::Full)) if pages < MOST => room += pages / 4 + 256,
                // more than twice: somebody calls `again`
                Err(Stop::Source(Error::Closed)) if tries < 8 && self.db.turn_after() != turn => tries += 1,
                Err(e) => return Err(copying(e)),
            }
        }
    }

    /// Makes the file as short as its entries allow, with a little room, while the program goes on using it: a copy takes its place. Its length before and after, in bytes; the same twice if it was as short.
    ///
    /// Calls of others wait until it is done, some 10 us for a short row and 40 for one of a KiB, about half of that if there is nothing to gain, and as when the file is made longer, what is open ends: transactions (`RolledBack`) and every `Reader` (`Closed`). It takes room on the drive for both files.
    /// If it fails the database goes on, in the old file or in the new one, which hold the same; unless opening that fails: then all calls say `Closed`, and `again` tries once more.
    /// It refuses if the file no longer has the name that it was opened by (that of the file itself, if that was a link's), and if the new file could not have the same owner and group. Another hard link keeps the old file, which is then another database.
    pub fn compact(&self) -> Result<(u64, u64), NotOpened> {
        self.remake(None)
    }

    /// `compact`, with a log of `log` blocks from now on, whatever that makes of the file's length (`Size`, if it is too short for the longest row there is): for a transaction that was `TooBig`, since each page that one changes takes a block of the log.
    pub fn compact_with(&self, log: u64) -> Result<(u64, u64), NotOpened> {
        // before anybody's transaction ends for it
        Size { log, pages: 0 }.blocks()?;
        self.remake(Some(log))
    }

    fn remake(&self, log: Option<u64>) -> Result<(u64, u64), NotOpened> {
        // the file must not be made longer meanwhile
        let _still = self.home.failed.lock().unwrap_or_else(PoisonError::into_inner);
        let mut said = Err(NotOpened::Stuck);
        let r = self.db.reopen_as(None, || {
            let (db, lengths) = match self.home.remake(log) {
                Ok((db, (a, b))) => (db, Ok((a * BLOCK as u64, b * BLOCK as u64))),
                Err(e) => (None, Err(e)),
            };
            said = lengths;
            db.map_or_else(|| self.home.open(), Ok)
        });
        match r {
            Ok(_) => said,
            Err(Reopen::Stuck) => Err(NotOpened::Stuck),
            Err(Reopen::Open(e)) => Err(e),
        }
    }

    /// A connection; its `run` makes the file longer when it is full.
    pub fn session(&self) -> Result<Session, Fail> {
        Ok(Session { it: self.db.session()?, file: self.clone() })
    }

    /// Opens the file again after `Io`: to see what was kept, and to go on (`Sql::reopen`). Of many threads that saw the same failure one does it, if each gives the `turn` it had before.
    pub fn again(&self, turn: u64) -> Result<Reopened, NotOpened> {
        self.db.reopen_since(turn, || self.home.open()).map_err(|e| match e {
            Reopen::Stuck => NotOpened::Stuck,
            Reopen::Open(e) => e,
        })
    }

    /// Makes the file longer, unless it was opened again since `turn`. `false`: it stays as it is, and so does all that is open.
    fn grow(&self, turn: u64) -> bool {
        let mut failed = self.home.failed.lock().unwrap_or_else(PoisonError::into_inner);
        if self.db.turn() != turn {
            return true;
        }
        self.home.grow(&mut failed) && self.db.reopen_as(Some(turn), || self.home.open()).is_ok()
    }
}

/// A connection to a `SqlFile`; dropping it rolls back what it has open.
pub struct Session {
    it: sql::Session<FileDisk>,
    file: SqlFile,
}

impl Session {
    /// `sql::Session::run`. If the file is full it is made longer first, which ends the open transactions of all sessions (`RolledBack`) and every `Reader` (`Closed`: take another), and a `backup` under way. That happens also for a statement that turns out to be `TooBig` then. A statement outside of BEGIN and COMMIT is then run again; a transaction gets its `Full`, and can be run again.
    pub fn run(&mut self, sql: &[u8], params: &Vec<Value>) -> Result<Out, Fail> {
        self.room(|it| it.run(sql, params))
    }

    /// `sql::Session::run_lazy`, with room made as in `run`.
    pub fn run_lazy(&mut self, sql: &[u8], params: &Vec<Value>) -> Result<Out, Fail> {
        self.room(|it| it.run_lazy(sql, params))
    }

    /// `sql::Session::sync`.
    pub fn sync(&mut self) -> Result<(), Fail> {
        self.it.sync()
    }

    /// `sql::Session::transact`; when the file is full it is made longer, and `f` run again. `Full` comes only when it cannot get longer.
    pub fn transact<T, E: From<Fail>>(&mut self, f: impl FnMut(&mut Tx) -> Result<T, E>) -> Result<T, E> {
        transact(self, f)
    }

    /// No transaction is open, and none is lost.
    pub fn is_idle(&self) -> bool {
        self.it.is_idle()
    }

    /// The `turn` of the database that the last statement ran on, for `SqlFile::again`.
    pub fn turn(&self) -> u64 {
        self.it.turn()
    }

    fn room(&mut self, f: impl Fn(&mut sql::Session<FileDisk>) -> Result<Out, Fail>) -> Result<Out, Fail> {
        loop {
            let alone = self.it.is_idle();
            let r = f(&mut self.it);
            // `Full`: nothing was done
            if !matches!(r, Err(Fail::Store(DbError::Full))) || !self.file.grow(self.it.turn()) || !alone {
                return r;
            }
        }
    }
}

impl Runs for Session {
    fn run(&mut self, sql: &[u8], params: &Vec<Value>) -> Result<Out, Fail> {
        Session::run(self, sql, params)
    }
    fn is_idle(&self) -> bool {
        self.it.is_idle()
    }
    fn behind(&self) -> bool {
        self.it.behind()
    }
}

/// The log, as `Size::log` has it, of a file whose first block says `both` (`head`). `None`: there is no such log.
pub fn log_like(both: u64) -> Option<u64> {
    // `parts` rises with the log, by 2 at least
    let (mut lo, mut hi) = (5, MAX_LOG);
    while lo < hi {
        let mid = (lo + hi) / 2;
        if parts(mid) < both { lo = mid + 1 } else { hi = mid }
    }
    (parts(lo) == both).then_some(lo)
}
