//! A database's file (docs/db/disk/interface.md, "Files"): made under a temporary name, opened, made longer.
use crate::count::{Counted, Tallies};
use crate::shell::refused;
use db_disk::disk::BLOCK;
use db_disk_file::FileDisk;
use db_guard::file::{self, NotOpened};
pub use db_guard::file::{Draft, Flushes, Size};
use dbkv::session::Sql;
use dbpager::duo::{made_for, Content};
use dbpager::vol::parts;
use std::path::Path;

pub type Dev = Counted<FileDisk>;
pub type FileSql = Sql<Dev>;

pub(crate) fn at(p: &Path, e: impl std::fmt::Display) -> String {
    format!("{}: {e}", p.display())
}

/// `e` in words, for the file `p`.
pub(crate) fn opened(p: &Path, e: NotOpened) -> String {
    match e {
        NotOpened::File(e) => at(p, e),
        NotOpened::InUse => at(p, "in use by another process"),
        NotOpened::Exists => at(p, "exists"),
        NotOpened::Size => at(p, "no database has a log or as many pages as that"),
        NotOpened::Refused(e) => at(p, refused(&e)),
        NotOpened::Pairs => at(p, "made for keys and values, not for tables; if it holds tables nevertheless, --adopt opens it"),
        NotOpened::Moved => at(p, "another file has this name now"),
        NotOpened::Stuck => at(p, "a call that panicked has the file"),
    }
}

pub(crate) fn must_be_free(path: &Path) -> Result<(), String> {
    file::must_be_free(path).map_err(|e| opened(path, e))
}

pub(crate) fn draft(path: &Path, size: Size) -> Result<(Draft, FileDisk), String> {
    Draft::new(path, size).map_err(|e| opened(path, e))
}

/// A new file of `size` that `format` makes a database. It has its name only once it is whole and on the drive.
pub fn create_with<T>(path: &Path, size: Size, format: impl FnOnce(Dev, u64) -> Result<T, String>) -> Result<(T, Tallies), String> {
    must_be_free(path)?;
    let (draft, disk) = draft(path, size)?;
    let (dev, t) = Counted::new(disk, parts(size.log));
    let db = format(dev, size.log)?;
    draft.publish().map_err(|e| at(path, e))?;
    Ok((db, t))
}

pub fn create(path: &Path, size: Size) -> Result<(FileSql, Tallies), String> {
    create_as(path, size, Flushes::Two)
}

pub fn create_as(path: &Path, size: Size, flushes: Flushes) -> Result<(FileSql, Tallies), String> {
    create_with(path, size, |dev, log| {
        Sql::create_as(dev, log, flushes).map_err(|e| format!("cannot format {log} blocks of log and {} of pages: {e:?}", size.pages))
    })
}

/// The blocks of both logs. A file that does not begin as a database does is refused here, before anything can write to it.
fn log_of(path: &Path) -> Result<u64, String> {
    file::head(path).map(|h| h.0).map_err(|e| opened(path, e))
}

/// What the database `path` was made for.
pub(crate) fn content(path: &Path) -> Result<Content, String> {
    file::head(path).map(|h| h.1).map_err(|e| opened(path, e))
}

/// The size that a new file needs for a log like that of the database `path`.
pub(crate) fn log_like(path: &Path) -> Result<u64, String> {
    file::log_like(log_of(path)?).ok_or_else(|| at(path, "not a database"))
}

/// The device of an existing database.
pub fn device(path: &Path) -> Result<(Dev, Tallies), String> {
    let log = log_of(path)?;
    let disk = FileDisk::open(path).map_err(|e| opened(path, e.into()))?;
    Ok(Counted::new(disk, log.min(u64::MAX - 1)))
}

/// The database a crash or an orderly end left. It must have been made by `create`, for tables: `Sql::open` relies on it. `check` reads
/// every page in use first. A file made for keys and values is refused, as far as block 0 can tell.
pub fn open(path: &Path, check: bool) -> Result<(FileSql, Tallies), String> {
    let (dev, t) = device(path)?;
    if made_for(&dev) == Some(Content::Pairs) {
        return Err(opened(path, NotOpened::Pairs));
    }
    match if check { Sql::open_checked(dev) } else { Sql::open(dev) } {
        Ok(db) => Ok((db, t)),
        Err(e) => Err(at(path, refused(&e.why))),
    }
}

/// `flushes` is for a new file; one that is there keeps what it has.
pub fn open_or_create(path: &Path, size: Size, flushes: Flushes, check: bool) -> Result<(FileSql, Tallies), String> {
    if path.exists() {
        open(path, check)
    } else {
        create_as(path, size, flushes)
    }
}

/// Adds `blocks` to a closed database's pages.
pub fn grow(path: &Path, blocks: u64) -> Result<(), String> {
    log_of(path)?;
    let len = std::fs::metadata(path).map_err(|e| at(path, e))?.len();
    FileDisk::grow(path, len / BLOCK as u64 + blocks).map_err(|e| at(path, e))
}
