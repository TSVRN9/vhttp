//! `FileDisk`: a file as a `db_disk::disk::Disk`. Unverified: docs/db/TRUSTED.md, "The adapter", says what it must do, and
//! docs/db/reviews/disk.md lists what it is trusted for.
#![deny(unsafe_code)]
#[cfg(test)]
mod model;
mod names;
use db_disk::disk::{Disk, IoError, BLOCK};
use names::{Fs, Number};
use std::fs::{File, OpenOptions};
use std::io;
use std::os::unix::fs::{FileExt, MetadataExt, OpenOptionsExt as _, PermissionsExt};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::{Relaxed, SeqCst}};
use std::sync::{Arc, Mutex, PoisonError};

/// An open file with its lock, which the last one that has it gives back. To close the file would not be enough: a process that this one is just
/// starting has a copy of the descriptor until it runs its program, and for so long the file would seem to be in use.
struct Locked(File);

impl std::ops::Deref for Locked {
    type Target = File;

    fn deref(&self) -> &File {
        &self.0
    }
}

impl Drop for Locked {
    fn drop(&mut self) {
        let _ = self.0.unlock();
    }
}

pub struct FileDisk {
    file: Arc<Locked>,
    blocks: u64,
    /// The file past the kernel's cache, and the blocks that need no look at it any more: a bit for each that was compared or
    /// written since `open`. `None`: the file is new, or the platform has no such way.
    drive: Option<(File, Vec<AtomicU64>)>,
    /// A write or flush failed: no more calls, as `DiskState::ready` demands of callers.
    dead: bool,
    /// True as long as this lives; for `Held`.
    lives: Arc<AtomicBool>,
}

impl Drop for FileDisk {
    fn drop(&mut self) {
        self.lives.store(false, SeqCst);
    }
}

/// The file of a `FileDisk`, kept when that is dropped, and its lock with it: no other process comes in between, and it is the same file whatever became of its name.
pub struct Held {
    file: Arc<Locked>,
    drive: Option<File>,
    /// The same file opened by itself. A failed write-back is told once to each opening: a sync through `file` could take the news from the `FileDisk`.
    longer: Arc<Locked>,
    lives: Arc<AtomicBool>,
    /// Held for the whole of `open` and of `grow`: a database must not count blocks that `grow` may take away again.
    one: Mutex<()>,
}

/// The lock of a file. It is locked as long as this or its `FileDisk` lives.
pub struct Lock(Arc<Locked>);

impl Held {
    /// The file again. `WouldBlock` while the last `FileDisk` lives.
    pub fn open(&self) -> io::Result<FileDisk> {
        let _one = self.one.lock().unwrap_or_else(PoisonError::into_inner);
        if self.lives.swap(true, SeqCst) {
            return Err(io::ErrorKind::WouldBlock.into());
        }
        // from here on `lives` is false again if this fails, by the drop of what is made or here
        let copy = || Ok((self.file.clone(), self.drive.as_ref().map(File::try_clone).transpose()?));
        let r = copy().and_then(|(file, drive)| FileDisk::found(file, drive, self.lives.clone()));
        if r.is_err() {
            self.lives.store(false, SeqCst);
        }
        r
    }

    /// After a `Draft::replace` that failed: whether this, the file of that draft, has the name `path` now, and then for good. Until this said so nothing may be written to it, and until it said no nothing to the old one.
    pub fn settle(&self, path: &Path) -> io::Result<bool> {
        names::settle(&OS, &self.longer, path)
    }

    pub fn metadata(&self) -> io::Result<std::fs::Metadata> {
        self.longer.metadata()
    }

    /// Blocks in the file.
    pub fn blocks(&self) -> io::Result<u64> {
        Ok(self.longer.metadata()?.len() / BLOCK as u64)
    }

    /// `FileDisk::grow`, also while a `FileDisk` is open on the file, which goes on as long as it was. If it fails the file is as long as before.
    pub fn grow(&self, blocks: u64) -> io::Result<()> {
        let _one = self.one.lock().unwrap_or_else(PoisonError::into_inner);
        let was = self.longer.metadata()?.len();
        let r = fill(&self.longer, was / BLOCK as u64, blocks);
        if r.is_err() {
            self.longer.set_len(was)?;
        }
        r
    }
}

/// Zeros in the blocks from `from` to `to`, durably.
fn fill(file: &File, from: u64, to: u64) -> io::Result<()> {
    let zeros = [0u8; BLOCK];
    for b in from..to {
        file.write_all_at(&zeros, b * BLOCK as u64)?;
    }
    file.sync_all()
}

/// Device and number of a file.
fn number(m: &std::fs::Metadata) -> Number {
    (m.dev(), m.ino())
}

fn dir_of(path: &Path) -> PathBuf {
    match path.parent() {
        Some(p) if !p.as_os_str().is_empty() => p.to_path_buf(),
        _ => PathBuf::from("."),
    }
}

/// `Os`, but a file it makes has these rights before anything is in it, and until then none but its maker may open it.
#[derive(Clone, Copy)]
struct Like {
    mode: u32,
    owner: Option<(u32, u32)>,
}

impl Like {
    fn give(&self, h: &File) -> io::Result<()> {
        if let Some((u, g)) = self.owner {
            let m = h.metadata()?;
            if (m.uid(), m.gid()) != (u, g) {
                std::os::unix::fs::fchown(h, Some(u), Some(g)).map_err(|e| io::Error::new(e.kind(), "the new file would have another owner"))?;
            }
        }
        h.set_permissions(std::fs::Permissions::from_mode(self.mode))
    }
}

/// How files are made: as the process makes its files, or like another.
#[derive(Clone, Copy)]
struct Os(Option<Like>);

/// Nothing is made here.
const OS: Os = Os(None);

impl Fs for Os {
    type H = Arc<Locked>;

    fn stat(&self, p: &Path) -> io::Result<Option<(Number, bool)>> {
        found(p.symlink_metadata())
    }

    fn opens(&self, p: &Path) -> io::Result<Option<(Number, bool)>> {
        found(p.metadata())
    }

    fn open(&self, p: &Path, create: bool) -> io::Result<Self::H> {
        let mode = if self.0.is_some() { 0o600 } else { 0o666 };
        OpenOptions::new().read(true).write(true).create(create).truncate(false).mode(mode).open(p).map(|f| Arc::new(Locked(f)))
    }

    fn dup(&self, h: &Self::H) -> io::Result<Self::H> {
        Ok(h.clone())
    }

    fn lock(&self, h: &Self::H) -> io::Result<()> {
        h.try_lock().map_err(io::Error::from)
    }

    fn links(&self, h: &Self::H) -> io::Result<(Number, u64)> {
        let m = h.metadata()?;
        Ok((number(&m), m.nlink()))
    }

    fn zero(&self, h: &Self::H, blocks: u64) -> io::Result<()> {
        h.set_len(0)?;
        if let Some(l) = &self.0 {
            l.give(h)?;
        }
        fill(h, 0, blocks)
    }

    fn link(&self, from: &Path, to: &Path) -> io::Result<()> {
        std::fs::hard_link(from, to)
    }

    fn rename(&self, from: &Path, to: &Path) -> io::Result<()> {
        std::fs::rename(from, to)
    }

    fn unlink(&self, p: &Path) -> io::Result<()> {
        std::fs::remove_file(p)
    }

    fn sync_dir(&self, p: &Path) -> io::Result<()> {
        File::open(dir_of(p))?.sync_all()?;
        if p.is_symlink() {
            File::open(dir_of(&p.canonicalize()?))?.sync_all()?;
        }
        Ok(())
    }
}

fn found(m: io::Result<std::fs::Metadata>) -> io::Result<Option<(Number, bool)>> {
    match m {
        Ok(m) => Ok(Some((number(&m), m.is_file()))),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e),
    }
}

/// A file being made: under a temporary name until `publish` or `replace`, and gone if neither comes.
pub struct Draft(names::Draft<Os>);

impl Draft {
    /// The file that is to be `path`, `blocks` blocks of zeros. Its temporary name is `path` and `-unfinished`; a file of that name is nobody's but a creation's, and is written over. `WouldBlock`: somebody is making one now.
    pub fn new(path: &Path, blocks: u64) -> io::Result<(Draft, FileDisk)> {
        let (d, file) = names::Draft::new(OS, path, blocks)?;
        Ok((Draft(d), FileDisk::fresh(file, blocks)))
    }

    /// `new`, of a file that will hold what another holds, whose `Metadata` are `old`: at no time may anybody read it who may not read that one. `owner`: it is to take its place, and has the same owner and group, or this fails.
    pub fn like(path: &Path, blocks: u64, old: &std::fs::Metadata, owner: bool) -> io::Result<(Draft, FileDisk)> {
        let like = Like { mode: old.permissions().mode() & 0o7777, owner: owner.then(|| (old.uid(), old.gid())) };
        let (d, file) = names::Draft::new(Os(Some(like)), path, blocks)?;
        Ok((Draft(d), FileDisk::fresh(file, blocks)))
    }

    /// The name it has now.
    pub fn temporary(&self) -> &Path {
        self.0.temporary()
    }

    /// It is whole and flushed, and gets its name, which no file has yet.
    pub fn publish(self) -> io::Result<()> {
        self.0.publish()
    }

    /// It is whole and flushed, and takes the place of the file that has its name, durably, if that is still `old`. Nobody keeps a program that ignores locks from moving files between that look and the change. After a crash the name is one of the
    /// two, whole. If this fails it may be either; so nothing may be written to the new one before this returned `Ok`.
    pub fn replace(self, old: &Lock) -> io::Result<()> {
        self.0.replace(&old.0)
    }
}

/// Has the kernel drop its copy of the file, which must have been flushed. After a write-back that failed Linux calls the
/// page clean, though the drive never got it; reads must then come from the drive, or a flush would vouch for bytes only
/// the cache has.
#[cfg(all(target_os = "linux", target_pointer_width = "64", not(target_arch = "s390x")))]
#[allow(unsafe_code)]
fn drop_cache(file: &File) -> io::Result<()> {
    use std::os::fd::AsRawFd;
    extern "C" {
        fn posix_fadvise(fd: i32, offset: i64, len: i64, advice: i32) -> i32;
    }
    const DONTNEED: i32 = 4;
    // SAFETY: the call takes no pointer, and `file` keeps the descriptor open
    match unsafe { posix_fadvise(file.as_raw_fd(), 0, 0, DONTNEED) } {
        0 => Ok(()),
        e => Err(io::Error::from_raw_os_error(e)),
    }
}

/// The same file, read past the kernel's cache (`O_DIRECT`).
#[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64", target_arch = "riscv64")))]
fn open_drive(path: &Path, file: &File) -> io::Result<Option<File>> {
    use std::os::unix::fs::OpenOptionsExt;
    const O_DIRECT: i32 = if cfg!(target_arch = "aarch64") { 0o200000 } else { 0o40000 };
    let drive = OpenOptions::new().read(true).custom_flags(O_DIRECT).open(path)?;
    if number(&drive.metadata()?) != number(&file.metadata()?) {
        return Err(names::moved());
    }
    Ok(Some(drive))
}

#[cfg(not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64", target_arch = "riscv64"))))]
fn open_drive(_: &Path, _: &File) -> io::Result<Option<File>> {
    Ok(None)
}

/// Elsewhere it is up to the user not to open the file again after a failure before a reboot.
#[cfg(not(all(target_os = "linux", target_pointer_width = "64", not(target_arch = "s390x"))))]
fn drop_cache(_: &File) -> io::Result<()> {
    Ok(())
}

impl FileDisk {
    /// A new file of `blocks` zeroed blocks; fails if `path` exists. The zeros, the size and the directory entry are
    /// durable on return, so later writes change no metadata. A crash before that can leave a shorter file, which `Draft` does not.
    pub fn create(path: &Path, blocks: u64) -> io::Result<FileDisk> {
        let file = OpenOptions::new().read(true).write(true).create_new(true).open(path).map(|f| Arc::new(Locked(f)))?;
        let r = file.try_lock().map_err(io::Error::from).and_then(|()| OS.zero(&file, blocks)).and_then(|()| OS.sync_dir(path)).map(|()| Self::fresh(file, blocks));
        if r.is_err() {
            let _ = std::fs::remove_file(path);
        }
        r
    }

    fn fresh(file: Arc<Locked>, blocks: u64) -> FileDisk {
        FileDisk { file, blocks, drive: None, dead: false, lives: Arc::new(AtomicBool::new(true)) }
    }

    /// The file for later, when this is dropped. `path` is its name now.
    pub fn hold(&self, path: &Path) -> io::Result<Held> {
        let longer = OpenOptions::new().read(true).write(true).open(path)?;
        if number(&longer.metadata()?) != number(&self.file.metadata()?) {
            return Err(names::moved());
        }
        let drive = match &self.drive {
            Some((d, _)) => Some(d.try_clone()?),
            None => open_drive(path, &self.file)?,
        };
        Ok(Held { file: self.file.clone(), drive, longer: Arc::new(Locked(longer)), lives: self.lives.clone(), one: Mutex::new(()) })
    }

    pub fn lock(&self) -> io::Result<Lock> {
        Ok(Lock(self.file.clone()))
    }

    /// Makes the file `path`, which no `FileDisk` is open on, at least `blocks` blocks long, with zeros, durably. To a database this
    /// only adds pages (`dbpager::grow`). After a crash, or a failure, some of the new blocks may be there: that is no harm, and
    /// the call can be repeated.
    pub fn grow(path: &Path, blocks: u64) -> io::Result<()> {
        let d = Self::open(path)?;
        fill(&d.file, d.blocks, blocks)
    }

    /// An existing file of at least one block. A part of a block at its end, which a `grow` cut off by a crash can leave, is not
    /// counted. What it holds is read from the drive.
    pub fn open(path: &Path) -> io::Result<FileDisk> {
        // the lock keeps a second process from writing the file (assumption 5), and `create` from still growing it
        let file = names::open(&OS, path)?;
        names::tidy(&OS, &file, path)?;
        let drive = open_drive(path, &file)?;
        Self::found(file, drive, Arc::new(AtomicBool::new(true)))
    }

    fn found(file: Arc<Locked>, drive: Option<File>, lives: Arc<AtomicBool>) -> io::Result<FileDisk> {
        let len = file.metadata()?.len();
        if len < BLOCK as u64 {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "not one block"));
        }
        file.sync_data()?;
        drop_cache(&file)?;
        let blocks = len / BLOCK as u64;
        let words = blocks.div_ceil(64) as usize;
        let drive = drive.map(|d| (d, (0..words).map(|_| AtomicU64::new(0)).collect()));
        Ok(FileDisk { file, blocks, drive, dead: false, lives })
    }

    /// Whether `x`, read from block `b` through the kernel's cache, is what the drive has. The advice of `drop_cache` is only
    /// advice; this, once for each block, makes a stale copy an error and not a premise.
    fn is_true(&self, b: u64, x: &[u8]) -> io::Result<bool> {
        let Some((drive, seen)) = &self.drive else { return Ok(true) };
        let (word, bit) = (&seen[(b / 64) as usize], 1 << (b % 64));
        if word.load(Relaxed) & bit == 0 {
            // direct reads need an aligned buffer
            let mut y = vec![0u8; 2 * BLOCK];
            let i = y.as_ptr().align_offset(BLOCK);
            let y = &mut y[i..i + BLOCK];
            drive.read_exact_at(y, b * BLOCK as u64)?;
            if x != &*y {
                return Ok(false);
            }
            word.fetch_or(bit, Relaxed);
        }
        Ok(true)
    }

    fn done(&mut self, r: io::Result<()>) -> Result<(), IoError> {
        self.dead = r.is_err();
        r.map_err(|_| IoError)
    }
}

impl Disk for FileDisk {
    fn blocks(&self) -> u64 {
        self.blocks
    }

    fn read(&self, b: u64) -> Result<Vec<u8>, IoError> {
        if self.dead {
            return Err(IoError);
        }
        let mut x = vec![0u8; BLOCK];
        let r = self.file.read_exact_at(&mut x, b * BLOCK as u64).and_then(|()| self.is_true(b, &x));
        if matches!(r, Ok(true)) { Ok(x) } else { Err(IoError) }
    }

    fn write(&mut self, b: u64, data: &[u8]) -> Result<(), IoError> {
        debug_assert!(b < self.blocks && data.len() == BLOCK);
        if self.dead {
            return Err(IoError);
        }
        // from here on the cache has what the next flush puts on the drive
        if let Some((_, seen)) = &self.drive {
            seen[(b / 64) as usize].fetch_or(1 << (b % 64), Relaxed);
        }
        let r = self.file.write_all_at(data, b * BLOCK as u64);
        self.done(r)
    }

    fn flush(&mut self) -> Result<(), IoError> {
        if self.dead {
            return Err(IoError);
        }
        let r = self.file.sync_data();
        self.done(r)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use db_disk::journal::Journal;
    use db_disk::page::{PageStore, PAGE};
    use db_disk::part::Part;

    fn tmp(name: &str) -> PathBuf {
        let p = std::env::temp_dir().join(format!("db-disk-file-{}-{name}", std::process::id()));
        let _ = std::fs::remove_file(&p);
        p
    }

    #[test]
    fn journal_survives_reopen() {
        let p = tmp("wal");
        let part = Part { lo: 2, n: 26 };
        let mut f = FileDisk::create(&p, 29).unwrap();
        let mut w = Journal::create(part, &mut f).unwrap();
        w.turn(&mut f, &vec![vec![1, 0, 0, 0]]).unwrap();
        w.append(b"one").unwrap();
        w.append(&[7; 9000]).unwrap();
        w.sync(&mut f).unwrap();
        w.append(b"lost").unwrap();
        assert!(FileDisk::open(&p).is_err(), "locked");
        drop(f);
        let mut f = FileDisk::open(&p).unwrap();
        let (_, recs) = Journal::open(part, &mut f).unwrap();
        assert_eq!(recs, vec![vec![1, 0, 0, 0], b"one".to_vec(), vec![7; 9000]]);
        drop(f);
        std::fs::remove_file(&p).unwrap();
    }

    #[test]
    fn pages_survive_reopen() {
        let p = tmp("pages");
        let part = Part { lo: 1, n: 3 };
        let mut f = FileDisk::create(&p, 4).unwrap();
        let s = PageStore::new(part);
        s.write(&mut f, 2, vec![9; PAGE]).unwrap();
        s.flush(&mut f).unwrap();
        drop(f);
        let f = FileDisk::open(&p).unwrap();
        assert_eq!(s.read(&f, 2).unwrap(), vec![9; PAGE]);
        assert!(s.read(&f, 1).is_err());
        drop(f);
        std::fs::remove_file(&p).unwrap();
    }

    #[test]
    fn a_draft_gets_a_free_name() {
        let b = tmp("to");
        let (draft, mut d) = Draft::new(&b, 2).unwrap();
        let a = draft.temporary().to_path_buf();
        assert!(a.exists() && !b.exists());
        draft.publish().unwrap();
        assert!(!a.exists());
        // the open device is the published file, lock included
        d.write(1, &[5; BLOCK]).unwrap();
        d.flush().unwrap();
        assert!(FileDisk::open(&b).is_err(), "locked");
        drop(d);
        assert_eq!(FileDisk::open(&b).unwrap().read(1).unwrap(), vec![5; BLOCK]);
        let (draft, _d) = Draft::new(&b, 1).unwrap();
        assert!(draft.publish().is_err());
        assert!(!a.exists());
        assert_eq!(FileDisk::open(&b).unwrap().blocks(), 2);
        std::fs::remove_file(&b).unwrap();
    }

    #[test]
    fn a_draft_replaces_the_file_it_was_told_of() {
        let b = tmp("old");
        let old = FileDisk::create(&b, 2).unwrap();
        let (draft, new) = Draft::new(&b, 3).unwrap();
        draft.replace(&old.lock().unwrap()).unwrap();
        assert!(FileDisk::open(&b).is_err(), "the lock is on the new file");
        let (draft, _new) = Draft::new(&b, 4).unwrap();
        assert!(draft.replace(&old.lock().unwrap()).is_err(), "it has the name no more");
        drop((old, new));
        assert_eq!(FileDisk::open(&b).unwrap().blocks(), 3);
        std::fs::remove_file(&b).unwrap();
    }

    #[test]
    fn a_file_still_empty_is_refused() {
        let p = tmp("empty");
        std::fs::write(&p, b"").unwrap();
        assert!(FileDisk::open(&p).is_err());
        std::fs::remove_file(&p).unwrap();
    }

    #[test]
    fn grow_adds_blocks_and_goes_on_after_a_crash() {
        let p = tmp("grow");
        let mut d = FileDisk::create(&p, 2).unwrap();
        d.write(1, &[3; BLOCK]).unwrap();
        d.flush().unwrap();
        assert!(FileDisk::grow(&p, 5).is_err(), "locked");
        drop(d);
        FileDisk::grow(&p, 5).unwrap();
        FileDisk::grow(&p, 4).unwrap();
        // as a crash in the middle of a grow could leave it
        OpenOptions::new().write(true).open(&p).unwrap().set_len(6 * BLOCK as u64 + 100).unwrap();
        let d = FileDisk::open(&p).unwrap();
        assert_eq!((d.blocks(), d.read(1).unwrap(), d.read(5).unwrap()), (6, vec![3; BLOCK], vec![0; BLOCK]));
        drop(d);
        FileDisk::grow(&p, 8).unwrap();
        assert_eq!(std::fs::metadata(&p).unwrap().len(), 8 * BLOCK as u64);
        std::fs::remove_file(&p).unwrap();
    }

    #[test]
    fn a_failed_write_ends_the_device() {
        let p = tmp("dead");
        drop(FileDisk::create(&p, 1).unwrap());
        // no right to write
        let mut d = FileDisk { file: Arc::new(Locked(File::open(&p).unwrap())), blocks: 1, drive: None, dead: false, lives: Arc::new(AtomicBool::new(true)) };
        assert!(d.read(0).is_ok());
        assert!(d.write(0, &[1; BLOCK]).is_err());
        assert!(d.read(0).is_err() && d.flush().is_err());
        std::fs::remove_file(&p).unwrap();
    }

    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64", target_arch = "riscv64")))]
    #[test]
    fn what_the_drive_has_is_compared() {
        let (p, q) = (tmp("same"), tmp("other"));
        drop(FileDisk::create(&p, 70).unwrap());
        let mut d = FileDisk::open(&p).unwrap();
        d.write(66, &[7; BLOCK]).unwrap();
        // not yet on the drive, and known to be ours
        assert_eq!(d.read(66).unwrap(), vec![7; BLOCK]);
        assert_eq!(d.read(69).unwrap(), vec![0; BLOCK]);
        d.flush().unwrap();
        // a drive that has something else: another file in its place
        let mut other = FileDisk::create(&q, 70).unwrap();
        other.write(3, &[1; BLOCK]).unwrap();
        other.flush().unwrap();
        d.drive.as_mut().unwrap().0 = open_drive(&q, &other.file).unwrap().unwrap();
        assert!(d.read(2).is_ok());
        assert!(d.read(3).is_err() && d.read(3).is_err());
        // compared before, or written: not looked at again
        assert!(d.read(66).is_ok() && d.read(69).is_ok());
        assert!(open_drive(&q, &d.file).is_err());
        for f in [p, q] {
            std::fs::remove_file(&f).unwrap();
        }
    }

    #[cfg(all(target_os = "linux", target_pointer_width = "64", not(target_arch = "s390x")))]
    #[test]
    fn the_advice_is_taken_or_reported() {
        let p = tmp("advice");
        drop(FileDisk::create(&p, 3).unwrap());
        assert!(drop_cache(&File::open(&p).unwrap()).is_ok());
        // a pipe takes no advice (ESPIPE): the result is looked at
        let (r, _w) = io::pipe().unwrap();
        assert!(drop_cache(&File::from(std::os::fd::OwnedFd::from(r))).is_err());
        std::fs::remove_file(&p).unwrap();
    }
}
