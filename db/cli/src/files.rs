//! A database's file (docs/db/disk/interface.md, "Files"): made under a temporary name, opened, made longer.
use crate::count::{Counted, Tallies};
use crate::shell::refused;
use db_disk::disk::BLOCK;
use db_disk_file::FileDisk;
use dbkv::session::Sql;
use dbpager::duo::{made_for, Content};
use dbpager::refused::{glance, Refused};
use dbpager::tree::MOST;
use dbpager::vol::{blocks_for, parts, MAX_LOG};
use dbspec::seams::Harm;
use std::fs::{File, Permissions, TryLockError};
use std::io::{ErrorKind, Read};
use std::path::{Path, PathBuf};

pub type Dev = Counted<FileDisk>;
pub type FileSql = Sql<Dev>;

/// Sizes in blocks of 4096 bytes. The log's is fixed for ever and bounds one transaction; the pages' can be raised by `grow`.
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

pub(crate) fn at(p: &Path, e: impl std::fmt::Display) -> String {
    format!("{}: {e}", p.display())
}

/// The new file's name until it is whole.
fn new_name(p: &Path) -> PathBuf {
    let mut s = p.as_os_str().to_owned();
    s.push("-new");
    s.into()
}

/// Removes what a creation that a crash cut short left under a temporary name; refuses while one is under way.
fn clear(p: &Path) -> Result<(), String> {
    match File::open(p) {
        Err(e) if e.kind() == ErrorKind::NotFound => Ok(()),
        Err(e) => Err(at(p, e)),
        Ok(f) => match f.try_lock() {
            Err(TryLockError::WouldBlock) => Err(at(p, "another process is creating it")),
            Err(TryLockError::Error(e)) => Err(at(p, e)),
            Ok(()) => std::fs::remove_file(p).map_err(|e| at(p, e)),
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
    pub fn new(path: &Path, size: Size) -> Result<(Draft, FileDisk), String> {
        let new = new_name(path);
        clear(&new)?;
        if !(5..=MAX_LOG).contains(&size.log) || size.pages > MOST {
            return Err(at(path, format!("no database has {} blocks of log and {} of pages", size.log, size.pages)));
        }
        let disk = FileDisk::create(&new, blocks_for(size.log, size.pages)).map_err(|e| at(&new, e))?;
        Ok((Draft { new, path: path.into(), done: false }, disk))
    }

    /// Who may read and write it.
    pub fn allow(&self, p: Permissions) -> Result<(), String> {
        std::fs::set_permissions(&self.new, p).map_err(|e| at(&self.new, e))
    }

    pub fn len(&self) -> Result<u64, String> {
        Ok(std::fs::metadata(&self.new).map_err(|e| at(&self.new, e))?.len())
    }

    /// It is whole, and gets its name, which no file has yet.
    pub fn publish(mut self) -> Result<(), String> {
        FileDisk::publish(&self.new, &self.path).map_err(|e| at(&self.path, e))?;
        self.done = true;
        Ok(())
    }

    /// It is whole, and takes the place of the file that has its name (`FileDisk::replace`).
    pub fn replace(mut self) -> Result<(), String> {
        FileDisk::replace(&self.new, &self.path).map_err(|e| at(&self.path, e))?;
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

pub(crate) fn must_be_free(path: &Path) -> Result<(), String> {
    if path.symlink_metadata().is_ok() { Err(at(path, "exists")) } else { Ok(()) }
}

/// A new file of `size` that `format` makes a database. It has its name only once it is whole and on the drive.
pub fn create_with<T>(path: &Path, size: Size, format: impl FnOnce(Dev, u64) -> Result<T, String>) -> Result<(T, Tallies), String> {
    must_be_free(path)?;
    let (draft, disk) = Draft::new(path, size)?;
    let (dev, t) = Counted::new(disk, parts(size.log));
    let db = format(dev, size.log)?;
    draft.publish()?;
    Ok((db, t))
}

pub fn create(path: &Path, size: Size) -> Result<(FileSql, Tallies), String> {
    create_with(path, size, |dev, log| {
        Sql::create(dev, log).map_err(|e| format!("cannot format {log} blocks of log and {} of pages: {e:?}", size.pages))
    })
}

/// The blocks of both logs, which the file's first block names. A file that does not begin as a database does is refused here, before
/// anything can write to it.
fn log_of(path: &Path) -> Result<u64, String> {
    head_of(path).map(|(log, _)| log)
}

/// That, and what the file was made for.
fn head_of(path: &Path) -> Result<(u64, Content), String> {
    let mut b = [0; 17];
    match File::open(path).and_then(|mut f| f.read_exact(&mut b)) {
        Err(e) if e.kind() != ErrorKind::UnexpectedEof => Err(at(path, e)),
        Ok(()) => match glance(&b) {
            None => match Content::of(b[16]) {
                Some(c) => Ok((u64::from_le_bytes(b[8..16].try_into().unwrap_or_default()), c)),
                None => Err(at(path, refused(&Refused::Header(Harm::Wrong)))),
            },
            Some(e) => Err(at(path, refused(&e))),
        },
        _ => Err(at(path, refused(&Refused::NotOurs))),
    }
}

/// What the database `path` was made for.
pub(crate) fn content(path: &Path) -> Result<Content, String> {
    head_of(path).map(|(_, c)| c)
}

/// The size that a new file needs for a log like that of the database `path`.
pub(crate) fn log_like(path: &Path) -> Result<u64, String> {
    let both = log_of(path)?;
    // `parts` rises with the log, by 2 at least
    let (mut lo, mut hi) = (5, MAX_LOG);
    while lo < hi {
        let mid = (lo + hi) / 2;
        if parts(mid) < both { lo = mid + 1 } else { hi = mid }
    }
    if parts(lo) == both { Ok(lo) } else { Err(at(path, "not a database")) }
}

/// The device of an existing database.
pub fn device(path: &Path) -> Result<(Dev, Tallies), String> {
    let log = log_of(path)?;
    let disk = FileDisk::open(path).map_err(|e| match e.kind() {
        ErrorKind::WouldBlock => at(path, "in use by another process"),
        _ => at(path, e),
    })?;
    Ok(Counted::new(disk, log.min(u64::MAX - 1)))
}

/// The database a crash or an orderly end left. It must have been made by `create`, for tables: `Sql::open` relies on it. `check` reads
/// every page in use first. A file made for keys and values is refused, as far as block 0 can tell.
pub fn open(path: &Path, check: bool) -> Result<(FileSql, Tallies), String> {
    let (dev, t) = device(path)?;
    if made_for(&dev) == Some(Content::Pairs) {
        return Err(at(path, "made for keys and values, not for tables; if it holds tables nevertheless, --adopt opens it"));
    }
    match if check { Sql::open_checked(dev) } else { Sql::open(dev) } {
        Ok(db) => Ok((db, t)),
        Err(e) => Err(at(path, refused(&e.why))),
    }
}

pub fn open_or_create(path: &Path, size: Size, check: bool) -> Result<(FileSql, Tallies), String> {
    if path.exists() {
        open(path, check)
    } else {
        create(path, size)
    }
}

/// Adds `blocks` to a closed database's pages.
pub fn grow(path: &Path, blocks: u64) -> Result<(), String> {
    log_of(path)?;
    let len = std::fs::metadata(path).map_err(|e| at(path, e))?.len();
    FileDisk::grow(path, len / BLOCK as u64 + blocks).map_err(|e| at(path, e))
}
