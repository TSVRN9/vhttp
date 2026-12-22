//! A database's file (docs/db/disk/interface.md, "Files"): made under a temporary name, opened, made longer.
use crate::count::{Counted, Tallies};
use db_disk::disk::BLOCK;
use db_disk_file::FileDisk;
use dbkv::session::Sql;
use dbpager::tree::MOST;
use dbpager::vol::{blocks_for, parts, MAX_LOG};
use std::fs::{File, TryLockError};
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

fn at(p: &Path, e: impl std::fmt::Display) -> String {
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

/// A new file of `size` that `format` makes a database. It has its name only once it is whole and on the drive.
pub fn create_with<T>(path: &Path, size: Size, format: impl FnOnce(Dev, u64) -> Result<T, String>) -> Result<(T, Tallies), String> {
    if path.symlink_metadata().is_ok() {
        return Err(at(path, "exists"));
    }
    let new = new_name(path);
    clear(&new)?;
    if !(5..=MAX_LOG).contains(&size.log) || size.pages > MOST {
        return Err(at(path, format!("no database has {} blocks of log and {} of pages", size.log, size.pages)));
    }
    let disk = FileDisk::create(&new, blocks_for(size.log, size.pages)).map_err(|e| at(&new, e))?;
    let (dev, t) = Counted::new(disk, parts(size.log));
    let db = format(dev, size.log).inspect_err(|_| {
        let _ = std::fs::remove_file(&new);
    })?;
    FileDisk::publish(&new, path).map_err(|e| at(path, e))?;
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
    let mut b = [0; 16];
    match File::open(path).and_then(|mut f| f.read_exact(&mut b)) {
        Err(e) if e.kind() != ErrorKind::UnexpectedEof => Err(at(path, e)),
        Ok(()) if b.starts_with(b"vdbfile3") => Ok(u64::from_le_bytes(b[8..].try_into().unwrap_or_default())),
        _ => Err(at(path, "not a database")),
    }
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
/// every page in use first.
pub fn open(path: &Path, check: bool) -> Result<(FileSql, Tallies), String> {
    let (dev, t) = device(path)?;
    match if check { Sql::open_checked(dev) } else { Sql::open(dev) } {
        Ok(db) => Ok((db, t)),
        Err(_) => Err(at(path, "cannot be opened: the file is damaged or could not be read")),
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
