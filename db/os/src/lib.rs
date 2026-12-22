//! The adapter: `dbspec::disk::Disk` on a file (docs/db/TRUSTED.md, P-ADAPTER), and `sim`, a disk in memory whose
//! crashes are as bad as the premise allows, for tests.
use dbspec::disk::{Disk, IoError, BLOCK};
use std::fs::{File, OpenOptions};
use std::io;
use std::os::unix::fs::FileExt;
use std::path::Path;

pub mod sim;

/// A file of fixed length, locked for this process while it is open.
pub struct FileDisk {
    file: File,
    blocks: u64,
}

impl FileDisk {
    /// A new file of `blocks` zero blocks. Its length and its name are on disk when this returns.
    pub fn create(path: &Path, blocks: u64) -> io::Result<FileDisk> {
        let bytes = blocks.checked_mul(BLOCK as u64).ok_or(io::ErrorKind::InvalidInput)?;
        let file = OpenOptions::new().read(true).write(true).create_new(true).open(path)?;
        file.try_lock()?;
        file.set_len(bytes)?;
        file.sync_all()?;
        let dir = match path.parent() {
            Some(p) if !p.as_os_str().is_empty() => p,
            _ => Path::new("."),
        };
        File::open(dir)?.sync_all()?;
        Ok(FileDisk { file, blocks })
    }

    pub fn open(path: &Path) -> io::Result<FileDisk> {
        let file = OpenOptions::new().read(true).write(true).open(path)?;
        file.try_lock()?;
        let len = file.metadata()?.len();
        if len % BLOCK as u64 != 0 {
            return Err(io::ErrorKind::InvalidData.into());
        }
        Ok(FileDisk { file, blocks: len / BLOCK as u64 })
    }
}

impl Disk for FileDisk {
    fn len(&self) -> u64 {
        self.blocks
    }

    fn read(&self, i: u64) -> Result<Vec<u8>, IoError> {
        let mut b = vec![0; BLOCK];
        self.file.read_exact_at(&mut b, i * BLOCK as u64).map_err(|_| IoError)?;
        Ok(b)
    }

    fn write(&mut self, i: u64, b: &[u8]) -> Result<(), IoError> {
        self.file.write_all_at(b, i * BLOCK as u64).map_err(|_| IoError)
    }

    fn sync(&mut self) -> Result<(), IoError> {
        self.file.sync_all().map_err(|_| IoError)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn file_round_trip() {
        let p = std::env::temp_dir().join(format!("dbos-{}", std::process::id()));
        let _ = std::fs::remove_file(&p);
        let mut d = FileDisk::create(&p, 3).unwrap();
        assert!(FileDisk::open(&p).is_err(), "locked");
        d.write(2, &[7; BLOCK]).ok().unwrap();
        d.sync().ok().unwrap();
        drop(d);
        let d = FileDisk::open(&p).unwrap();
        assert_eq!(d.len(), 3);
        assert!(d.read(2).ok().unwrap() == vec![7; BLOCK]);
        assert!(d.read(1).ok().unwrap() == vec![0; BLOCK]);
        std::fs::remove_file(&p).unwrap();
    }
}
