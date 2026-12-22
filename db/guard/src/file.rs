//! A SQL database in one file, for any number of threads: made whole or not at all, refused if it is something else, longer by itself when it is full, and open again after the device failed.
//! Plain Rust around `crate::sql`; docs/db/kvdb/threads.md, "In a file".
use crate::sql::{self, Reopen, Reopened, Sql};
use db_disk::disk::BLOCK;
pub use db_disk::either::Flushes;
use db_disk_file::FileDisk;
use db_query::exec::Out;
use db_query::val::Value;
use dbkv::session::{self, Fail};
use dbpager::duo::Content;
use dbpager::refused::{glance, Refused};
use dbpager::tree::MOST;
use dbpager::vol::{blocks_for, parts, MAX_LOG};
use dbspec::seams::{DbError, Harm};
use std::fs::{File, Permissions, TryLockError};
use std::io::{self, ErrorKind, Read};
use std::ops::Deref;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::sync::Arc;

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
    /// Another file has the name now. Nothing was done to it; the database is where its file went.
    Moved,
    /// A call that panicked has the device until the process ends.
    Stuck,
}

impl From<io::Error> for NotOpened {
    fn from(e: io::Error) -> Self {
        match e.kind() {
            ErrorKind::WouldBlock => NotOpened::InUse,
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

/// The new file's name until it is whole.
fn new_name(p: &Path) -> PathBuf {
    let mut s = p.as_os_str().to_owned();
    s.push("-new");
    s.into()
}

/// Removes what a creation that a crash cut short left under a temporary name; refuses while one is under way.
fn clear(p: &Path) -> Result<(), NotOpened> {
    match File::open(p) {
        Err(e) if e.kind() == ErrorKind::NotFound => Ok(()),
        Err(e) => Err(e.into()),
        Ok(f) => match f.try_lock() {
            Err(TryLockError::WouldBlock) => Err(NotOpened::InUse),
            Err(TryLockError::Error(e)) => Err(e.into()),
            Ok(()) => Ok(std::fs::remove_file(p)?),
        },
    }
}

/// A file being made: under a temporary name until `publish` or `replace`, and gone if neither comes.
pub struct Draft {
    new: PathBuf,
    path: PathBuf,
    done: bool,
}

impl Draft {
    /// The file that is to be `path`, of `size`, with zeros.
    pub fn new(path: &Path, size: Size) -> Result<(Draft, FileDisk), NotOpened> {
        let new = new_name(path);
        clear(&new)?;
        if !(5..=MAX_LOG).contains(&size.log) || size.pages > MOST {
            return Err(NotOpened::Size);
        }
        let disk = FileDisk::create(&new, blocks_for(size.log, size.pages))?;
        Ok((Draft { new, path: path.into(), done: false }, disk))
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
    path: PathBuf,
    growth: Growth,
    /// Device and number of the file: its name may be given to another while it is open.
    file: (u64, u64),
}

fn number(path: &Path) -> io::Result<(u64, u64)> {
    let m = std::fs::metadata(path)?;
    Ok((m.dev(), m.ino()))
}

impl Home {
    fn new(path: &Path, growth: Growth) -> io::Result<Home> {
        let path = std::path::absolute(path)?;
        let file = number(&path)?;
        Ok(Home { path, growth, file })
    }

    fn open(&self) -> Result<session::Sql<FileDisk>, NotOpened> {
        if number(&self.path)? != self.file {
            return Err(NotOpened::Moved);
        }
        if head(&self.path)?.1 == Content::Pairs {
            return Err(NotOpened::Pairs);
        }
        session::Sql::open(FileDisk::open(&self.path)?).map_err(|e| NotOpened::Refused(e.why))
    }

    /// Makes the closed file longer. `false`: it is as long as it may be, or the drive has no room.
    fn grow(&self) -> bool {
        let longer = || {
            if number(&self.path).ok()? != self.file {
                return None;
            }
            let (log, _) = head(&self.path).ok()?;
            let now = std::fs::metadata(&self.path).ok()?.len() / BLOCK as u64;
            // no log has more than `parts` says, and more than `MOST` pages are of no use
            let end = self.growth.most.min(log.saturating_add(MOST));
            let to = now.saturating_add((now / 4).max(self.growth.step).max(1)).min(end);
            (to > now).then(|| FileDisk::grow(&self.path, to).ok())?
        };
        longer().is_some()
    }
}

/// A SQL database in a file. A clone is the same database; it is closed when the last clone, session and reader are gone. `sql::Sql` has the other calls.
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

    /// `create`, of a file whose commits flush as often as `flushes` says, for ever: once is about twice as fast, and what it costs is in docs/db/pager/interface.md, "One flush a commit, or two".
    pub fn create_as(path: &Path, size: Size, growth: Growth, flushes: Flushes) -> Result<Self, NotOpened> {
        must_be_free(path)?;
        let (draft, disk) = Draft::new(path, size)?;
        let db = session::Sql::create_as(disk, size.log, flushes).map_err(|_| NotOpened::Size)?;
        draft.publish()?;
        Self::of(path, growth, db)
    }

    /// What a crash or an orderly end left. The file must have been made here or by `dbkv::session::Sql::create`: if it says so and lies, answers mean nothing.
    pub fn open(path: &Path, growth: Growth) -> Result<Self, NotOpened> {
        let home = Home::new(path, growth)?;
        let db = home.open()?;
        Ok(SqlFile { db: Sql::new(db), home: Arc::new(home) })
    }

    pub fn open_or_create(path: &Path, size: Size, growth: Growth) -> Result<Self, NotOpened> {
        Self::open_or_create_as(path, size, growth, Flushes::Two)
    }

    /// `flushes` is for a new file; one that is there keeps what it has.
    pub fn open_or_create_as(path: &Path, size: Size, growth: Growth, flushes: Flushes) -> Result<Self, NotOpened> {
        match Self::open(path, growth) {
            Err(NotOpened::File(e)) if e.kind() == ErrorKind::NotFound => Self::create_as(path, size, growth, flushes),
            r => r,
        }
    }

    fn of(path: &Path, growth: Growth, db: session::Sql<FileDisk>) -> Result<Self, NotOpened> {
        Ok(SqlFile { db: Sql::new(db), home: Arc::new(Home::new(path, growth)?) })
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
        self.db.reopen_since(turn, open).map_err(|e| match e {
            Reopen::Stuck => NotOpened::Stuck,
            Reopen::Open(e) => e,
        })
    }

    /// Makes the file longer, unless it was opened again since `turn`. `false`: it stays as it is.
    fn grow(&self, turn: u64) -> bool {
        let mut longer = true;
        let r = self.reopened(turn, || {
            longer = self.home.grow();
            self.home.open()
        });
        r.is_ok() && longer
    }
}

/// A connection to a `SqlFile`; dropping it rolls back what it has open.
pub struct Session {
    it: sql::Session<FileDisk>,
    file: SqlFile,
}

impl Session {
    /// `sql::Session::run`. If the file is full it is made longer first, which ends the open transactions of all sessions (`RolledBack`) and every `Reader` (`Closed`: take another), and a `backup` under way. A statement outside of BEGIN and COMMIT is then run again; a transaction gets its `Full`, and can be run again.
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
