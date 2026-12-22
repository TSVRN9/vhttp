//! The database's files: `X` holds the pages and `X-log` the log (docs/db/disk/interface.md, "Files").
use crate::count::{Counted, Tally};
use db_disk::disk::BLOCK;
use db_disk_file::FileDisk;
use dbkv::session::Sql;
use std::fs::{File, TryLockError};
use std::io::ErrorKind;
use std::path::{Path, PathBuf};

pub type Dev = Counted<FileDisk>;
pub type FileSql = Sql<Dev, Dev>;

/// Sizes in blocks of 4096 bytes. They are fixed when the database is made: the log bounds one transaction, the pages all data.
#[derive(Clone, Copy, Debug)]
pub struct Size {
    pub log: u64,
    pub pages: u64,
}

impl Default for Size {
    /// 4 MiB, as SQLite's log before a checkpoint, and 256 MiB.
    fn default() -> Self {
        Size { log: 1024, pages: 65536 }
    }
}

/// What the devices were asked, by file.
#[derive(Clone)]
pub struct Tallies {
    pub log: Tally,
    pub pages: Tally,
}

pub fn log_name(p: &Path) -> PathBuf {
    with(p, "-log")
}

fn with(p: &Path, suffix: &str) -> PathBuf {
    let mut s = p.as_os_str().to_owned();
    s.push(suffix);
    s.into()
}

/// Removes what a creation that a crash cut short left under a temporary name; refuses while one is under way.
fn clear(p: &Path) -> Result<(), String> {
    let say = |e: std::io::Error| format!("{}: {e}", p.display());
    match File::open(p) {
        Err(e) if e.kind() == ErrorKind::NotFound => Ok(()),
        Err(e) => Err(say(e)),
        Ok(f) => match f.try_lock() {
            Err(TryLockError::WouldBlock) => Err(format!("{}: another process is creating it", p.display())),
            Err(TryLockError::Error(e)) => Err(say(e)),
            Ok(()) => std::fs::remove_file(p).map_err(say),
        },
    }
}

fn over(log: FileDisk, pages: FileDisk) -> (Dev, Dev, Tallies) {
    let ((l, log), (p, pages)) = (Counted::new(log), Counted::new(pages));
    (l, p, Tallies { log, pages })
}

/// A new database. It has its name only once it is whole and on the drive.
pub fn create(path: &Path, size: Size) -> Result<(FileSql, Tallies), String> {
    let log = log_name(path);
    let (path_new, log_new) = (with(path, "-new"), with(&log, "-new"));
    for p in [path, &log] {
        if p.symlink_metadata().is_ok() {
            return Err(format!("{}: exists", p.display()));
        }
    }
    clear(&path_new)?;
    clear(&log_new)?;
    let make = |p: &Path, n| FileDisk::create(p, n).map_err(|e| format!("{}: {e}", p.display()));
    let (l, p, t) = over(make(&log_new, size.log)?, make(&path_new, size.pages)?);
    let db = Sql::create(l, p).map_err(|e| {
        format!("cannot format {} blocks of log and {} of pages of {BLOCK} bytes: {e:?}", size.log, size.pages)
    });
    let db = db.inspect_err(|_| {
        let _ = (std::fs::remove_file(&path_new), std::fs::remove_file(&log_new));
    })?;
    // the log last: where it has its name, there is a database
    FileDisk::publish(&path_new, path).map_err(|e| format!("{}: {e}", path.display()))?;
    FileDisk::publish(&log_new, &log).map_err(|e| format!("{}: {e}", log.display()))?;
    Ok((db, t))
}

/// The database a crash or an orderly end left. The files must be this database's (docs/db/TRUSTED.md).
pub fn open(path: &Path) -> Result<(FileSql, Tallies), String> {
    let log = log_name(path);
    let get = |p: &Path| {
        FileDisk::open(p).map_err(|e| match e.kind() {
            ErrorKind::WouldBlock => format!("{}: in use by another process", p.display()),
            _ => format!("{}: {e}", p.display()),
        })
    };
    let pages = get(path)?;
    let (l, p, t) = over(get(&log)?, pages);
    match Sql::open(l, p) {
        Ok(db) => Ok((db, t)),
        Err(e) => Err(format!("{}: cannot be opened: {:?}", path.display(), e.err)),
    }
}

/// The database, made if neither file is there. A page file without its log is refused, not removed: it is a creation that a crash
/// cut short, or somebody's file.
pub fn open_or_create(path: &Path, size: Size) -> Result<(FileSql, Tallies), String> {
    match (path.exists(), log_name(path).exists()) {
        (false, false) => create(path, size),
        (true, false) => Err(format!(
            "{}: has no log beside it: not a database, or one whose creation was cut short; remove it to begin again",
            path.display()
        )),
        _ => open(path),
    }
}
