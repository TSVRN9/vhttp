//! `FileDisk`: a file as a `db_disk::disk::Disk`. Unverified: docs/db/TRUSTED.md, "The adapter", says what it must do, and
//! docs/db/reviews/disk.md lists what it is trusted for.
#![deny(unsafe_code)]
use db_disk::disk::{Disk, IoError, BLOCK};
use std::fs::{File, OpenOptions};
use std::io;
use std::os::unix::fs::{FileExt, MetadataExt};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::{Relaxed, SeqCst}};
use std::sync::{Arc, Mutex, PoisonError};

pub struct FileDisk {
    file: File,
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
    file: File,
    drive: Option<File>,
    /// The same file opened by itself. A failed write-back is told once to each opening: a sync through `file` could take the news from the `FileDisk`.
    longer: File,
    lives: Arc<AtomicBool>,
    /// Held for the whole of `open` and of `grow`: a database must not count blocks that `grow` may take away again.
    one: Mutex<()>,
}

/// The lock of a file. It is locked as long as this or its `FileDisk` lives.
pub struct Lock(File);

impl Lock {
    /// Whether `path` itself, not what it links to, is a name of this file.
    pub fn has_name(&self, path: &Path) -> io::Result<bool> {
        match path.symlink_metadata() {
            Ok(m) => Ok(number(&m) == number(&self.0.metadata()?)),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(false),
            Err(e) => Err(e),
        }
    }

    /// Takes the name `path` away if it is this file's. For a name under which nobody touches a file without its lock, it is never another's.
    pub fn unname(&self, path: &Path) -> io::Result<()> {
        if self.has_name(path)? { std::fs::remove_file(path) } else { Ok(()) }
    }
}

impl Held {
    /// The file again. `WouldBlock` while the last `FileDisk` lives.
    pub fn open(&self) -> io::Result<FileDisk> {
        let _one = self.one.lock().unwrap_or_else(PoisonError::into_inner);
        if self.lives.swap(true, SeqCst) {
            return Err(io::ErrorKind::WouldBlock.into());
        }
        // from here on `lives` is false again if this fails, by the drop of what is made or here
        let copy = || Ok((self.file.try_clone()?, self.drive.as_ref().map(File::try_clone).transpose()?));
        let r = copy().and_then(|(file, drive)| FileDisk::found(file, drive, self.lives.clone()));
        if r.is_err() {
            self.lives.store(false, SeqCst);
        }
        r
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
fn number(m: &std::fs::Metadata) -> (u64, u64) {
    (m.dev(), m.ino())
}

fn moved() -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, "another file has the name now")
}

/// A pipe would wait for ever for its other end.
fn must_be_a_file(path: &Path) -> io::Result<()> {
    if std::fs::metadata(path)?.is_file() { Ok(()) } else { Err(io::Error::new(io::ErrorKind::InvalidInput, "not a regular file")) }
}

fn dir_of(path: &Path) -> PathBuf {
    match path.parent() {
        Some(p) if !p.as_os_str().is_empty() => p.to_path_buf(),
        _ => PathBuf::from("."),
    }
}

/// Makes the names in the directory of `path` durable.
fn sync_dir(path: &Path) -> io::Result<()> {
    File::open(dir_of(path))?.sync_all()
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
        return Err(moved());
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
    /// durable on return, so later writes change no metadata. A crash before that can leave a shorter file: create under
    /// a name nothing opens, and `publish`.
    pub fn create(path: &Path, blocks: u64) -> io::Result<FileDisk> {
        let file = OpenOptions::new().read(true).write(true).create_new(true).open(path)?;
        let r = file.try_lock().map_err(io::Error::from).and_then(|()| Self::zeroed(file, blocks)).and_then(|d| sync_dir(path).map(|()| d));
        if r.is_err() {
            let _ = std::fs::remove_file(path);
        }
        r
    }

    /// `create` under a name that only this function uses, for a file that is to be published or to replace another. What a creation that was cut short left there is used again. `WouldBlock`: somebody is making one now.
    ///
    /// Whoever has locked the file that has the name, and nobody else, may write to it, give it another name or take the name away. So two who create at once never meet in one file.
    pub fn draft(path: &Path, blocks: u64) -> io::Result<FileDisk> {
        loop {
            match path.symlink_metadata() {
                Ok(m) if !m.is_file() => return Err(io::Error::new(io::ErrorKind::InvalidInput, "not a regular file")),
                Err(e) if e.kind() != io::ErrorKind::NotFound => return Err(e),
                _ => {}
            }
            let file = OpenOptions::new().read(true).write(true).create(true).truncate(false).open(path)?;
            file.try_lock().map_err(io::Error::from)?;
            // it may have lost the name before it was locked
            let is = file.metadata()?;
            match path.symlink_metadata() {
                Ok(m) if number(&m) == number(&is) => {}
                Err(e) if e.kind() != io::ErrorKind::NotFound => return Err(e),
                _ => continue,
            }
            if is.nlink() != 1 {
                // a `publish` that was cut short: the file has its other name already, and is whole
                std::fs::remove_file(path)?;
                continue;
            }
            let lock = Lock(file.try_clone()?);
            let r = file.set_len(0).and_then(|()| Self::zeroed(file, blocks)).and_then(|d| sync_dir(path).map(|()| d));
            if r.is_err() {
                let _ = lock.unname(path);
            }
            return r;
        }
    }

    fn zeroed(file: File, blocks: u64) -> io::Result<FileDisk> {
        fill(&file, 0, blocks)?;
        Ok(FileDisk { file, blocks, drive: None, dead: false, lives: Arc::new(AtomicBool::new(true)) })
    }

    /// The file for later, when this is dropped. `path` is its name now.
    pub fn hold(&self, path: &Path) -> io::Result<Held> {
        let longer = OpenOptions::new().read(true).write(true).open(path)?;
        if number(&longer.metadata()?) != number(&self.file.metadata()?) {
            return Err(moved());
        }
        let drive = match &self.drive {
            Some((d, _)) => Some(d.try_clone()?),
            None => open_drive(path, &self.file)?,
        };
        Ok(Held { file: self.file.try_clone()?, drive, longer, lives: self.lives.clone(), one: Mutex::new(()) })
    }

    pub fn lock(&self) -> io::Result<Lock> {
        self.file.try_clone().map(Lock)
    }

    /// Gives a finished file the name `to`, durably; fails if `to` exists. After a crash `to` is the whole file or is not
    /// there; the name `from` may be left, and can be removed. A `FileDisk` open on the file stays good.
    pub fn publish(from: &Path, to: &Path) -> io::Result<()> {
        std::fs::hard_link(from, to)?;
        sync_dir(to)?;
        std::fs::remove_file(from)?;
        sync_dir(from)
    }

    /// Gives a finished file the name `to` in place of the file that has it, durably. After a crash `to` is one of the two, whole. If
    /// this fails it may be either; so nothing may be written to the new one before this returned `Ok`. A `FileDisk` open on the old file
    /// must live until then: whoever opened it by its name meanwhile finds it locked, and after that finds that another file has the name.
    pub fn replace(from: &Path, to: &Path) -> io::Result<()> {
        std::fs::rename(from, to)?;
        sync_dir(to)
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
        must_be_a_file(path)?;
        let file = OpenOptions::new().read(true).write(true).open(path)?;
        // the lock keeps a second process from writing the file (assumption 5), and `create` from still growing it
        file.try_lock().map_err(io::Error::from)?;
        let drive = open_drive(path, &file)?;
        Self::found(file, drive, Arc::new(AtomicBool::new(true)))
    }

    fn found(file: File, drive: Option<File>, lives: Arc<AtomicBool>) -> io::Result<FileDisk> {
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
    fn publish_moves_and_does_not_replace() {
        let (a, b) = (tmp("from"), tmp("to"));
        let mut d = FileDisk::create(&a, 2).unwrap();
        FileDisk::publish(&a, &b).unwrap();
        assert!(!a.exists());
        // the open device is the published file, lock included
        d.write(1, &[5; BLOCK]).unwrap();
        d.flush().unwrap();
        assert!(FileDisk::open(&b).is_err(), "locked");
        drop(d);
        assert_eq!(FileDisk::open(&b).unwrap().read(1).unwrap(), vec![5; BLOCK]);
        drop(FileDisk::create(&a, 1).unwrap());
        assert!(FileDisk::publish(&a, &b).is_err());
        assert_eq!(FileDisk::open(&b).unwrap().blocks(), 2);
        std::fs::remove_file(&a).unwrap();
        std::fs::remove_file(&b).unwrap();
    }

    #[test]
    fn replace_leaves_the_new_file() {
        let (a, b) = (tmp("new"), tmp("old"));
        let old = FileDisk::create(&b, 2).unwrap();
        let new = FileDisk::create(&a, 3).unwrap();
        FileDisk::replace(&a, &b).unwrap();
        assert!(!a.exists() && FileDisk::open(&b).is_err(), "the lock is on the new file");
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
        let mut d = FileDisk { file: File::open(&p).unwrap(), blocks: 1, drive: None, dead: false, lives: Arc::new(AtomicBool::new(true)) };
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
