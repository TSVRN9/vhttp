//! `FileDisk`: a file as a `db_disk::disk::Disk`. Unverified: docs/db/TRUSTED.md, "The adapter", says what it must do, and
//! docs/db/reviews/disk.md lists what it is trusted for.
use db_disk::disk::{Disk, IoError, BLOCK};
use std::fs::{File, OpenOptions};
use std::io;
use std::os::unix::fs::FileExt;
use std::path::{Path, PathBuf};

pub struct FileDisk {
    file: File,
    blocks: u64,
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

impl FileDisk {
    /// A new file of `blocks` zeroed blocks; fails if `path` exists. The zeros, the size and the directory entry are
    /// durable on return, so later writes change no metadata. A crash before that can leave a shorter file: create under
    /// a name nothing opens.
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
        Ok(FileDisk { file, blocks })
    }

    /// An existing file, whose length must be whole blocks, at least one.
    pub fn open(path: &Path) -> io::Result<FileDisk> {
        let file = OpenOptions::new().read(true).write(true).open(path)?;
        // the lock keeps a second process from writing the file (assumption 5), and `create` from still growing it
        file.try_lock().map_err(io::Error::from)?;
        let len = file.metadata()?.len();
        if len == 0 || len % BLOCK as u64 != 0 {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "not whole blocks"));
        }
        Ok(FileDisk { file, blocks: len / BLOCK as u64 })
    }
}

impl Disk for FileDisk {
    fn blocks(&self) -> u64 {
        self.blocks
    }

    fn read(&self, b: u64) -> Result<Vec<u8>, IoError> {
        let mut x = vec![0u8; BLOCK];
        self.file.read_exact_at(&mut x, b * BLOCK as u64).map_err(|_| IoError)?;
        Ok(x)
    }

    fn write(&mut self, b: u64, data: &[u8]) -> Result<(), IoError> {
        debug_assert!(b < self.blocks && data.len() == BLOCK);
        self.file.write_all_at(data, b * BLOCK as u64).map_err(|_| IoError)
    }

    fn flush(&mut self) -> Result<(), IoError> {
        self.file.sync_data().map_err(|_| IoError)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use db_disk::page::{PageStore, PAGE};
    use db_disk::wal::Wal;

    fn tmp(name: &str) -> PathBuf {
        let p = std::env::temp_dir().join(format!("db-disk-file-{}-{name}", std::process::id()));
        let _ = std::fs::remove_file(&p);
        p
    }

    #[test]
    fn wal_survives_reopen() {
        let p = tmp("wal");
        let mut w = Wal::create(FileDisk::create(&p, 16).unwrap()).map_err(|e| e.0).unwrap();
        w.append(b"one").unwrap();
        w.append(&[7; 9000]).unwrap();
        w.sync().unwrap();
        w.append(b"lost").unwrap();
        assert!(FileDisk::open(&p).is_err(), "locked");
        drop(w);
        let (w, recs) = Wal::open(FileDisk::open(&p).unwrap()).map_err(|e| e.0).unwrap();
        assert_eq!(recs, vec![b"one".to_vec(), vec![7; 9000]]);
        drop(w);
        std::fs::remove_file(&p).unwrap();
    }

    #[test]
    fn pages_survive_reopen() {
        let p = tmp("pages");
        let mut s = PageStore::open(FileDisk::create(&p, 4).unwrap()).map_err(|e| e.0).unwrap();
        s.write(2, vec![9; PAGE]).unwrap();
        s.flush().unwrap();
        drop(s);
        let s = PageStore::open(FileDisk::open(&p).unwrap()).map_err(|e| e.0).unwrap();
        assert_eq!(s.read(2).unwrap(), vec![9; PAGE]);
        assert!(s.read(1).is_err());
        drop(s);
        std::fs::remove_file(&p).unwrap();
    }

    #[test]
    fn a_file_still_empty_is_refused() {
        let p = tmp("empty");
        std::fs::write(&p, b"").unwrap();
        assert!(FileDisk::open(&p).is_err());
        std::fs::remove_file(&p).unwrap();
    }
}
