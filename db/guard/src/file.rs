//! A SQL database in one file, for any number of threads: made whole or not at all, refused if it is something else, longer by itself when it is full, and open again after the device failed.
//! Plain Rust around `crate::sql`; docs/db/kvdb/threads.md, "In a file".
use crate::sql::{self, Reopen, Reopened, Sql};
use db_disk_file::{FileDisk, Held};
use db_query::exec::Out;
use db_query::val::Value;
use dbkv::session::{self, Fail};
use dbpager::duo::{made_for, Content};
use dbpager::refused::{glance, Refused};
use dbpager::tree::MOST;
use dbpager::vol::{blocks_for, parts, MAX_LOG};
use dbspec::seams::{DbError, Harm};
use std::fs::{File, Permissions};
use std::io::{self, ErrorKind, Read};
use std::ops::Deref;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering::SeqCst};
use std::sync::{Arc, Mutex, PoisonError};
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

impl Default for Size {
    /// 4 MiB, as SQLite's log before a checkpoint, and 64 MiB.
    fn default() -> Self {
        Size { log: 1024, pages: 16384 }
    }
}

/// The new file's name until it is whole. A file of this name is nobody's but a creation's, and is written over.
fn draft_name(p: &Path) -> PathBuf {
    let mut s = p.as_os_str().to_owned();
    s.push("-unfinished");
    s.into()
}

/// The file `path`, opened and locked. A `publish` cut short by a crash may have left it its temporary name too; that name goes, or the next draft would find it in use.
pub fn disk(path: &Path) -> Result<FileDisk, NotOpened> {
    let d = FileDisk::open(path)?;
    let new = draft_name(path);
    // both must be names of the file itself: were `path` a link to `new`, that would be the only one
    if d.has_name(path)? && d.has_name(&new)? {
        std::fs::remove_file(new)?;
    }
    Ok(d)
}

/// A file being made: under a temporary name until `publish` or `replace`, and gone if neither comes.
pub struct Draft {
    new: PathBuf,
    path: PathBuf,
    /// The lock, with which the temporary name goes: nobody else can have a file under it as long as this lives (`FileDisk::draft`).
    _lock: File,
    done: bool,
}

impl Draft {
    /// The file that is to be `path`, of `size`, with zeros.
    pub fn new(path: &Path, size: Size) -> Result<(Draft, FileDisk), NotOpened> {
        if !(5..=MAX_LOG).contains(&size.log) || size.pages > MOST {
            return Err(NotOpened::Size);
        }
        let new = draft_name(path);
        let disk = FileDisk::draft(&new, blocks_for(size.log, size.pages))?;
        Ok((Draft { _lock: disk.lock()?, new, path: path.into(), done: false }, disk))
    }

    /// Who may read and write it.
    pub fn allow(&self, p: Permissions) -> io::Result<()> {
        std::fs::set_permissions(&self.new, p)
    }

    pub fn len(&self) -> io::Result<u64> {
        Ok(std::fs::metadata(&self.new)?.len())
    }

    /// It is whole, and gets its name, which no file has yet.
    pub fn publish(mut self) -> io::Result<()> {
        FileDisk::publish(&self.new, &self.path)?;
        self.done = true;
        Ok(())
    }

    /// It is whole, and takes the place of the file that has its name (`FileDisk::replace`).
    pub fn replace(mut self) -> io::Result<()> {
        FileDisk::replace(&self.new, &self.path)?;
        self.done = true;
        Ok(())
    }
}

impl Drop for Draft {
    fn drop(&mut self) {
        if !self.done {
            let _ = std::fs::remove_file(&self.new);
        }
    }
}

/// `Exists` if something has this name.
pub fn must_be_free(path: &Path) -> Result<(), NotOpened> {
    if path.symlink_metadata().is_ok() { Err(NotOpened::Exists) } else { Ok(()) }
}

/// The blocks of both logs, and what the file was made for, as its first block says. Nothing is written, so what does not begin as a database does stays as it is.
pub fn head(path: &Path) -> Result<(u64, Content), NotOpened> {
    if !std::fs::metadata(path)?.is_file() {
        return Err(NotOpened::Refused(Refused::NotOurs));
    }
    let mut b = [0; 17];
    match File::open(path).and_then(|mut f| f.read_exact(&mut b)) {
        Err(e) if e.kind() == ErrorKind::UnexpectedEof => Err(NotOpened::Refused(Refused::NotOurs)),
        Err(e) => Err(e.into()),
        Ok(()) => match (glance(&b), Content::of(b[16])) {
            (Some(e), _) => Err(NotOpened::Refused(e)),
            (_, None) => Err(NotOpened::Refused(Refused::Header(Harm::Wrong))),
            (_, Some(c)) => Ok((u64::from_le_bytes([b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15]]), c)),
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

struct Home {
    file: Held,
    growth: Growth,
    /// Blocks of both logs.
    logs: u64,
    /// Taken by who makes the file longer: when that last failed.
    failed: Mutex<Option<Instant>>,
    /// `Sql::turn` after the last `reopen` that was `Short`.
    short: AtomicU64,
}

impl Home {
    fn open(&self) -> Result<session::Sql<FileDisk>, NotOpened> {
        open(self.file.open()?)
    }

    /// Makes the file longer, which the open database does not notice. `false`: it is as long as it may be, or the drive has no room, or had none a moment ago.
    fn grow(&self, failed: &mut Option<Instant>) -> bool {
        if failed.is_some_and(|t| t.elapsed() < Duration::from_secs(1)) {
            return false;
        }
        let Ok(now) = self.file.blocks() else { return false };
        // more than `MOST` pages are of no use
        let end = self.growth.most.min(self.logs.saturating_add(MOST));
        let to = now.saturating_add((now / 4).max(self.growth.step).max(1)).min(end);
        if to <= now {
            return false;
        }
        let ok = self.file.grow(to).is_ok();
        *failed = (!ok).then(Instant::now);
        ok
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
/// The lock is the open file's: a child process has it too between `fork` and `exec`, so opening a file just closed can say `InUse` for a moment in a program that starts others.
pub struct SqlFile {
    db: Sql<FileDisk>,
    home: Arc<Home>,
    /// `Home::short` as `sync` of this handle has told it.
    told: AtomicU64,
}

impl Clone for SqlFile {
    fn clone(&self) -> Self {
        SqlFile { db: self.db.clone(), home: self.home.clone(), told: AtomicU64::new(self.told.load(SeqCst)) }
    }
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
        must_be_free(path)?;
        let (draft, disk) = Draft::new(path, size)?;
        let file = disk.hold(&draft.new)?;
        let db = session::Sql::create(disk, size.log).map_err(|e| match e {
            DbError::Io => NotOpened::File(io::Error::other("the device failed")),
            _ => NotOpened::Size,
        })?;
        draft.publish()?;
        Ok(Self::of(db, file, growth, parts(size.log)))
    }

    /// What a crash or an orderly end left. The file must have been made here or by `dbkv::session::Sql::create`: if it says so and lies, answers mean nothing.
    pub fn open(path: &Path, growth: Growth) -> Result<Self, NotOpened> {
        // before anything is written to it
        let (logs, _) = head(path)?;
        let disk = disk(path)?;
        let file = disk.hold(path)?;
        Ok(Self::of(open(disk)?, file, growth, logs))
    }

    pub fn open_or_create(path: &Path, size: Size, growth: Growth) -> Result<Self, NotOpened> {
        match Self::open(path, growth) {
            Err(NotOpened::File(e)) if e.kind() == ErrorKind::NotFound => match Self::create(path, size, growth) {
                // another was faster
                Err(NotOpened::Exists) => Self::open(path, growth),
                r => r,
            },
            r => r,
        }
    }

    fn of(db: session::Sql<FileDisk>, file: Held, growth: Growth, logs: u64) -> Self {
        let home = Home { file, growth, logs, failed: Mutex::new(None), short: AtomicU64::new(0) };
        SqlFile { db: Sql::new(db), home: Arc::new(home), told: AtomicU64::new(0) }
    }

    /// A connection; its `run` makes the file longer when it is full.
    pub fn session(&self) -> Result<Session, Fail> {
        Ok(Session { it: self.db.session()?, file: self.clone() })
    }

    /// Opens the file again after `Io`: to see what was kept, and to go on (`Sql::reopen`). Of many threads that saw the same failure one does it, if each gives the `turn` it had before.
    pub fn again(&self, turn: u64) -> Result<Reopened, NotOpened> {
        self.reopened(turn, || self.home.open())
    }

    fn reopened(&self, turn: u64, open: impl FnOnce() -> Result<session::Sql<FileDisk>, NotOpened>) -> Result<Reopened, NotOpened> {
        let r = self.db.reopen_since(turn, open).map_err(|e| match e {
            Reopen::Stuck => NotOpened::Stuck,
            Reopen::Open(e) => e,
        });
        if matches!(r, Ok(Reopened::Short)) {
            self.home.short.fetch_max(self.db.turn(), SeqCst);
        }
        r
    }

    /// `Sql::sync`. If the last flush before the file was opened again failed, so that commits by `run_lazy` may be gone, this says `Io`, once to each clone.
    pub fn sync(&self) -> Result<(), Fail> {
        let r = self.db.sync();
        let short = self.home.short.load(SeqCst);
        if self.told.fetch_max(short, SeqCst) < short {
            return Err(Fail::Store(DbError::Io));
        }
        r
    }

    /// Makes the file longer, unless it was opened again since `turn`. `false`: it stays as it is, and so does all that is open.
    fn grow(&self, turn: u64) -> bool {
        let mut failed = self.home.failed.lock().unwrap_or_else(PoisonError::into_inner);
        if self.db.turn() != turn {
            return true;
        }
        self.home.grow(&mut failed) && self.reopened(turn, || self.home.open()).is_ok()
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
