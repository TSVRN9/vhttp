//! `FileDisk`: a file as a `db_disk::disk::Disk`. Unverified: docs/db/TRUSTED.md, "The adapter", says what it must do, and
//! docs/db/reviews/disk.md lists what it is trusted for.
#![deny(unsafe_code)]
use db_disk::disk::{Disk, IoError, BLOCK};
use std::fs::{File, OpenOptions};
use std::io;
use std::os::unix::fs::FileExt;
use std::path::{Path, PathBuf};

pub struct FileDisk {
    file: File,
    blocks: u64,
    /// A write or flush failed: no more calls, as `DiskState::ready` demands of callers.
    dead: bool,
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

/// Bytes compared at a time.
const CHUNK: usize = 1 << 20;

/// Whether the kernel's copy of the file is what the drive has: reads it whole both ways, past the cache (`O_DIRECT`) and
/// through it. The advice above is only advice; this is what makes a stale copy an error and not a premise.
#[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64", target_arch = "riscv64")))]
fn cache_is_true(path: &Path, file: &File, len: u64) -> io::Result<bool> {
    use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
    const O_DIRECT: i32 = if cfg!(target_arch = "aarch64") { 0o200000 } else { 0o40000 };
    let drive = OpenOptions::new().read(true).custom_flags(O_DIRECT).open(path)?;
    let (a, b) = (drive.metadata()?, file.metadata()?);
    if (a.dev(), a.ino()) != (b.dev(), b.ino()) {
        return Ok(false);
    }
    // direct reads need an aligned buffer
    let mut x = vec![0u8; CHUNK + BLOCK];
    let i = x.as_ptr().align_offset(BLOCK);
    let mut y = vec![0u8; CHUNK];
    let mut at = 0;
    while at < len {
        let n = CHUNK.min((len - at) as usize);
        drive.read_exact_at(&mut x[i..i + n], at)?;
        file.read_exact_at(&mut y[..n], at)?;
        if x[i..i + n] != y[..n] {
            return Ok(false);
        }
        at += n as u64;
    }
    Ok(true)
}

#[cfg(not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64", target_arch = "riscv64"))))]
fn cache_is_true(_: &Path, _: &File, _: u64) -> io::Result<bool> {
    Ok(true)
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
        let r = Self::fill(file, blocks).and_then(|d| sync_dir(path).map(|()| d));
        if r.is_err() {
            let _ = std::fs::remove_file(path);
        }
        r
    }

    fn fill(file: File, blocks: u64) -> io::Result<FileDisk> {
        file.try_lock().map_err(io::Error::from)?;
        let zeros = [0u8; BLOCK];
        for b in 0..blocks {
            file.write_all_at(&zeros, b * BLOCK as u64)?;
        }
        file.sync_all()?;
        Ok(FileDisk { file, blocks, dead: false })
    }

    /// Gives a finished file the name `to`, durably; fails if `to` exists. After a crash `to` is the whole file or is not
    /// there; the name `from` may be left, and can be removed. A `FileDisk` open on the file stays good.
    pub fn publish(from: &Path, to: &Path) -> io::Result<()> {
        std::fs::hard_link(from, to)?;
        sync_dir(to)?;
        std::fs::remove_file(from)?;
        sync_dir(from)
    }

    /// Makes the file `path`, which no `FileDisk` is open on, at least `blocks` blocks long, with zeros, durably. To a database this
    /// only adds pages (`dbpager::grow`). After a crash, or a failure, some of the new blocks may be there: that is no harm, and
    /// the call can be repeated.
    pub fn grow(path: &Path, blocks: u64) -> io::Result<()> {
        let d = Self::open(path)?;
        let zeros = [0u8; BLOCK];
        for b in d.blocks..blocks {
            d.file.write_all_at(&zeros, b * BLOCK as u64)?;
        }
        d.file.sync_all()
    }

    /// An existing file of at least one block. A part of a block at its end, which a `grow` cut off by a crash can leave, is not
    /// counted. What it holds is read from the drive.
    pub fn open(path: &Path) -> io::Result<FileDisk> {
        let file = OpenOptions::new().read(true).write(true).open(path)?;
        // the lock keeps a second process from writing the file (assumption 5), and `create` from still growing it
        file.try_lock().map_err(io::Error::from)?;
        let len = file.metadata()?.len();
        if len < BLOCK as u64 {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "not one block"));
        }
        file.sync_data()?;
        drop_cache(&file)?;
        if !cache_is_true(path, &file, len)? {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "the kernel's copy of the file is not what the drive has"));
        }
        Ok(FileDisk { file, blocks: len / BLOCK as u64, dead: false })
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
        self.file.read_exact_at(&mut x, b * BLOCK as u64).map_err(|_| IoError)?;
        Ok(x)
    }

    fn write(&mut self, b: u64, data: &[u8]) -> Result<(), IoError> {
        debug_assert!(b < self.blocks && data.len() == BLOCK);
        if self.dead {
            return Err(IoError);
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
    use db_disk::page::{PageStore, PAGE};
    use db_disk::part::Part;
    use db_disk::wal::Wal;

    fn tmp(name: &str) -> PathBuf {
        let p = std::env::temp_dir().join(format!("db-disk-file-{}-{name}", std::process::id()));
        let _ = std::fs::remove_file(&p);
        p
    }

    #[test]
    fn wal_survives_reopen() {
        let p = tmp("wal");
        let part = Part { lo: 2, n: 13 };
        let mut f = FileDisk::create(&p, 16).unwrap();
        let mut w = Wal::create(part, &mut f).unwrap();
        w.append(b"one").unwrap();
        w.append(&[7; 9000]).unwrap();
        w.sync(&mut f).unwrap();
        w.append(b"lost").unwrap();
        assert!(FileDisk::open(&p).is_err(), "locked");
        drop(f);
        let mut f = FileDisk::open(&p).unwrap();
        let (_, recs) = Wal::open(part, &mut f).unwrap();
        assert_eq!(recs, vec![b"one".to_vec(), vec![7; 9000]]);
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
        let mut d = FileDisk { file: File::open(&p).unwrap(), blocks: 1, dead: false };
        assert!(d.read(0).is_ok());
        assert!(d.write(0, &[1; BLOCK]).is_err());
        assert!(d.read(0).is_err() && d.flush().is_err());
        std::fs::remove_file(&p).unwrap();
    }

    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64", target_arch = "riscv64")))]
    #[test]
    fn what_the_drive_has_is_compared() {
        let (p, q) = (tmp("same"), tmp("other"));
        // more than one chunk, and a last one that is not full
        let n = (CHUNK / BLOCK) as u64 + 3;
        let len = n * BLOCK as u64;
        let mut d = FileDisk::create(&p, n).unwrap();
        d.write(n - 1, &[7; BLOCK]).unwrap();
        d.flush().unwrap();
        assert!(cache_is_true(&p, &d.file, len).unwrap());
        // another file under the name, with the same bytes
        std::fs::copy(&p, &q).unwrap();
        assert!(!cache_is_true(&q, &d.file, len).unwrap());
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
