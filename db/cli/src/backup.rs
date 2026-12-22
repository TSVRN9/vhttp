//! Online backup and compaction of files: `dbkv::copy`, which is proved, and around it what is not: how large the new file is, and when it
//! gets its name. docs/db/kvdb/backup.md.
use crate::files::{at, content, log_like, draft, opened, must_be_free, Draft, Size};
use crate::shell::refused;
use db_disk::disk::{Disk, BLOCK};
use db_disk_file::FileDisk;
use dbkv::api::{Database, Error};
use dbkv::copy::{Copier, Snap, Stop};
use dbkv::session::{copy::SqlSnap, Sql};
use dbpager::duo::Content;
use std::path::Path;

/// Entries a step: a commit of the copy, a MiB at most if no value is long.
pub const STEP: usize = 1000;

/// Entries, and where to read on.
pub type Rows = (Vec<(Vec<u8>, Vec<u8>)>, Option<Vec<u8>>);

/// What a snapshot is read from: a database, one for threads, or a connection of an SQL database that is in no transaction.
pub trait Source {
    type Snap;
    fn begin(&mut self) -> Result<Self::Snap, String>;
    fn rows(&mut self, s: &mut Self::Snap, from: &[u8], most: usize) -> Result<Rows, Error>;
    /// `what`: what the source's file was made for, and so the copy.
    fn copier<E: Disk>(s: &Self::Snap, dev: E, log: u64, what: Content) -> Result<Copier<E>, Error>;
    fn step<E: Disk>(&mut self, s: &mut Self::Snap, to: &mut Copier<E>, most: usize) -> Result<bool, Stop>;
    /// Forgets the snapshot. `Ok`: the source is sure to keep what was in it, so a copy is never ahead of its source.
    fn end(&mut self, s: Self::Snap) -> Result<(), Error>;
}

impl<D: Disk> Source for Database<D> {
    type Snap = Snap;

    fn begin(&mut self) -> Result<Snap, String> {
        Snap::begin(self).map_err(|e| format!("cannot begin: {e:?}"))
    }

    fn rows(&mut self, s: &mut Snap, from: &[u8], most: usize) -> Result<Rows, Error> {
        s.rows(self, from, most).map(|c| (c.rows, c.next))
    }

    fn copier<E: Disk>(s: &Snap, dev: E, log: u64, what: Content) -> Result<Copier<E>, Error> {
        s.copier_for(dev, log, what)
    }

    fn step<E: Disk>(&mut self, s: &mut Snap, to: &mut Copier<E>, most: usize) -> Result<bool, Stop> {
        s.step(self, to, most)
    }

    fn end(&mut self, s: Snap) -> Result<(), Error> {
        s.end(self)?;
        self.sync()
    }
}

impl<D: Disk> Source for (&mut Sql<D>, usize) {
    type Snap = SqlSnap;

    fn begin(&mut self) -> Result<SqlSnap, String> {
        SqlSnap::begin(self.0, self.1).map_err(|e| crate::shell::why(&e))
    }

    fn rows(&mut self, s: &mut SqlSnap, from: &[u8], most: usize) -> Result<Rows, Error> {
        s.rows(self.0, from, most).map(|c| (c.rows, c.next))
    }

    /// What an SQL database wrote is tables, also in an adopted file that was made for something else.
    fn copier<E: Disk>(s: &SqlSnap, dev: E, log: u64, _: Content) -> Result<Copier<E>, Error> {
        s.copier(dev, log)
    }

    fn step<E: Disk>(&mut self, s: &mut SqlSnap, to: &mut Copier<E>, most: usize) -> Result<bool, Stop> {
        s.step(self.0, to, most)
    }

    fn end(&mut self, s: SqlSnap) -> Result<(), Error> {
        // a COMMIT is durable before anybody else sees it
        s.end(self.0);
        Ok(())
    }
}

/// From many threads: others go on, steps or not.
impl<D: Disk> Source for db_guard::Db<D> {
    type Snap = db_guard::Txn<D>;

    fn begin(&mut self) -> Result<Self::Snap, String> {
        db_guard::Db::begin(self).map_err(|e| format!("cannot begin: {e:?}"))
    }

    fn rows(&mut self, s: &mut Self::Snap, from: &[u8], most: usize) -> Result<Rows, Error> {
        s.chunk(from, most)
    }

    fn copier<E: Disk>(s: &Self::Snap, dev: E, log: u64, what: Content) -> Result<Copier<E>, Error> {
        s.copier_for(dev, log, what)
    }

    fn step<E: Disk>(&mut self, s: &mut Self::Snap, to: &mut Copier<E>, most: usize) -> Result<bool, Stop> {
        s.copy_step(to, most)
    }

    fn end(&mut self, s: Self::Snap) -> Result<(), Error> {
        s.commit()
    }
}

/// How many pages entries take in a new database: a guess, which `Backup` corrects when it was too low.
#[derive(Clone, Copy, Default)]
struct Need {
    cells: u64,
    long: u64,
}

impl Need {
    fn add(&mut self, rows: &[(Vec<u8>, Vec<u8>)]) {
        for (k, v) in rows {
            let long = k.len() + v.len() >= 1018;
            self.cells += (k.len() + if long { 17 } else { v.len() + 5 }) as u64;
            self.long += if long { (v.len() as u64).div_ceil(4084) } else { 0 };
        }
    }

    /// Entries stored in order leave their pages at least two thirds full, as a rule. Then an eighth and a MiB of room for what comes.
    fn pages(&self) -> u64 {
        let n = self.cells / 2700 + self.long;
        n + n / 8 + 256
    }
}

enum Stage {
    /// Adding up the entries, now from this key.
    Count(Vec<u8>, Need),
    Copy(Draft, Copier<FileDisk>),
}

/// A copy of a database under way, into a file that has only a temporary name yet. Dropped, it leaves no file; but `end` must be called
/// for the source to forget the snapshot.
pub struct Backup<S: Source> {
    snap: S::Snap,
    stage: Stage,
    size: Size,
}

impl<S: Source> Backup<S> {
    /// The snapshot is the contents now. `like` is the file of the source: the copy gets a log as long.
    pub fn begin(src: &mut S, like: &Path) -> Result<Self, String> {
        let size = Size { log: log_like(like)?, pages: 0 };
        Ok(Backup { snap: src.begin()?, stage: Stage::Count(vec![], Need::default()), size })
    }

    /// A bounded piece of work on what is to be the file `to`; `true` when nothing is left but `finish`.
    pub fn step(&mut self, src: &mut S, like: &Path, to: &Path, most: usize) -> Result<bool, String> {
        match &mut self.stage {
            Stage::Count(from, n) => {
                let (rows, next) = src.rows(&mut self.snap, from, most).map_err(|e| why(Stop::Source(e)))?;
                n.add(&rows);
                match next {
                    Some(k) => *from = k,
                    None => {
                        self.size.pages = n.pages();
                        self.stage = self.copy_to(like, to)?;
                    }
                }
                Ok(false)
            }
            Stage::Copy(_, c) => match src.step(&mut self.snap, c, most) {
                Err(Stop::Dest(Error::Full)) => {
                    // the guess was too low; the snapshot is still there
                    self.size.pages += self.size.pages / 2;
                    self.stage = Stage::Count(vec![], Need::default());
                    self.stage = self.copy_to(like, to)?;
                    Ok(false)
                }
                r => r.map_err(why),
            },
        }
    }

    fn copy_to(&self, like: &Path, to: &Path) -> Result<Stage, String> {
        let (draft, disk) = draft(to, self.size)?;
        // nobody may read the copy who may not read the original
        draft.allow(std::fs::metadata(like).map_err(|e| at(like, e))?.permissions()).map_err(|e| at(to, e))?;
        let c = S::copier(&self.snap, disk, self.size.log, content(like)?).map_err(|e| why(Stop::Dest(e)))?;
        Ok(Stage::Copy(draft, c))
    }

    /// Lets the source forget the snapshot. The copy, whole and durable but still without its name, if `step` said `true` and the source did not
    /// fail.
    pub fn end(self, src: &mut S) -> Option<(Draft, Database<FileDisk>)> {
        src.end(self.snap).ok()?;
        match self.stage {
            Stage::Copy(draft, c) => c.finish().ok().map(|d| (draft, d)),
            _ => None,
        }
    }
}

pub fn why(s: Stop) -> String {
    match s {
        Stop::Source(e) => format!("the database that is copied: {e:?}"),
        Stop::Dest(e) => format!("the copy: {e:?}"),
    }
}

/// `log`: the blocks of the copy's log, if not as many as the original has.
fn run<S: Source>(src: &mut S, like: &Path, to: &Path, log: Option<u64>) -> Result<(Draft, Database<FileDisk>), String> {
    let mut b = Backup::begin(src, like)?;
    b.size.log = log.unwrap_or(b.size.log);
    let r = loop {
        match b.step(src, like, to, STEP) {
            Ok(true) => break Ok(()),
            Ok(false) => {}
            Err(e) => break Err(e),
        }
    };
    let c = b.end(src);
    r?;
    c.ok_or_else(|| at(to, "the copy did not finish"))
}

/// Copies what `src`, whose file is `like`, holds now into the new file `to`, which has that name only once it is whole and on the drive.
/// For a source that others use meanwhile, take `Backup` and its steps.
pub fn backup<S: Source>(src: &mut S, like: &Path, to: &Path) -> Result<(), String> {
    must_be_free(to)?;
    let (draft, _db) = run(src, like, to, None)?;
    draft.publish().map_err(|e| opened(to, e.into()))
}

/// Makes the file of a database that nobody has open as small as its entries allow, with a little room: a copy takes its place. Returns
/// its length before and after. The old file is locked until the new one has its name for good; a crash leaves one of the two there,
/// and both hold the same. It leaves the file alone if the copy is no smaller.
pub fn compact(path: &Path) -> Result<(u64, u64), String> {
    remake(path, None)
}

/// `compact`, with a log of `log` blocks from now on, whatever that makes of the file's length: for a transaction that was `TooBig`, since each page that one changes takes a block of the log.
pub fn compact_with(path: &Path, log: u64) -> Result<(u64, u64), String> {
    remake(path, Some(log))
}

fn remake(path: &Path, log: Option<u64>) -> Result<(u64, u64), String> {
    // not the link but the file is replaced
    let path = &std::fs::canonicalize(path).map_err(|e| at(path, e))?;
    log_like(path)?;
    let disk = FileDisk::open(path).map_err(|e| opened(path, e.into()))?;
    let old = disk.blocks() * BLOCK as u64;
    let lock = disk.lock().map_err(|e| at(path, e))?;
    let mut src = Database::open(disk).map_err(|e| at(path, refused(&e.why)))?;
    let (draft, db) = run(&mut src, path, path, log)?;
    let new = draft.len().map_err(|e| at(path, e))?;
    if new >= old && log.is_none() {
        return Ok((old, old));
    }
    draft.replace(&lock).map_err(|e| at(path, e))?;
    drop((db, src));
    Ok((old, new))
}
