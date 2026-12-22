//! What a copy costs and how many pages it takes, for docs/db/kvdb/backup.md: `cargo run --release -p db-cli --example copies [DIR]`.
use db_cli::backup::STEP;
use db_cli::sim::Rng;
use db_disk::disk::{Disk, IoError, BLOCK};
use db_disk_file::FileDisk;
use dbkv::api::Database;
use dbkv::copy::copy_all;
use dbpager::vol::{blocks_for, parts};
use std::cell::Cell;
use std::path::PathBuf;
use std::rc::Rc;
use std::time::Instant;

/// A device that knows the last block written.
struct Top<D>(D, Rc<Cell<u64>>);

impl<D: Disk> Disk for Top<D> {
    fn blocks(&self) -> u64 {
        self.0.blocks()
    }
    fn read(&self, b: u64) -> Result<Vec<u8>, IoError> {
        self.0.read(b)
    }
    fn write(&mut self, b: u64, data: &[u8]) -> Result<(), IoError> {
        self.1.set(self.1.get().max(b));
        self.0.write(b, data)
    }
    fn flush(&mut self) -> Result<(), IoError> {
        self.0.flush()
    }
}

const LOG: u64 = 1024;
/// The copy's is short, so that its pages do not all stay in there.
const SHORT: u64 = 256;

fn path(name: &str) -> PathBuf {
    std::env::args().nth(1).map_or(std::env::temp_dir(), Into::into).join(format!("copies-{}-{name}", std::process::id()))
}

fn device(name: &str, log: u64) -> FileDisk {
    let _ = std::fs::remove_file(path(name));
    FileDisk::create(&path(name), blocks_for(log, 40000)).unwrap()
}

/// The blocks up to the last page in use: opening a database writes all of them (docs/db/pager/interface.md).
fn used(name: &str, log: u64) -> u64 {
    let top = Rc::new(Cell::new(0));
    assert!(Database::open(Top(FileDisk::open(&path(name)).unwrap(), top.clone())).is_ok());
    top.get().saturating_sub(parts(log))
}

fn fill(db: &mut Database<FileDisk>, keys: impl Iterator<Item = u64>, len: Option<usize>) {
    let keys: Vec<u64> = keys.collect();
    for part in keys.chunks(200) {
        let t = db.begin().unwrap();
        for k in part {
            match len {
                Some(n) => db.put(t, &k.to_be_bytes(), &vec![7; n]).unwrap(),
                None => db.delete(t, &k.to_be_bytes()).unwrap(),
            }
        }
        db.commit(t).unwrap();
    }
}

fn main() {
    println!("source                      pages   copy  entries' own    MiB/s");
    for (name, n, len, random, delete) in [
        ("100 bytes, in order", 200_000u64, 100, false, false),
        ("100 bytes, in any order", 200_000, 100, true, false),
        ("the same, 9 of 10 deleted", 200_000, 100, true, true),
        ("900 bytes, in any order", 50_000, 900, true, false),
        ("10000 bytes, in any order", 5_000, 10000, true, false),
    ] {
        let mut db = Database::create(device("a", LOG), LOG).ok().unwrap();
        let mut keys: Vec<u64> = (0..n).collect();
        if random {
            let mut r = Rng::new(1);
            (1..keys.len()).rev().for_each(|i| keys.swap(i, r.below(i as u64 + 1) as usize));
        }
        fill(&mut db, keys.iter().copied(), Some(len));
        let mut left = n;
        if delete {
            fill(&mut db, keys.iter().copied().filter(|k| k % 10 != 0), None);
            left = n / 10;
        }
        let dev = device("b", SHORT);
        let start = Instant::now();
        let Ok(copy) = copy_all(&mut db, dev, SHORT, STEP) else { panic!("{name}") };
        let took = start.elapsed().as_secs_f64();
        drop((db, copy));
        println!(
            "{name:26} {:6} {:6}  {:10}   {:8.0}",
            used("a", LOG),
            used("b", SHORT),
            left * (len as u64 + 13) / BLOCK as u64,
            (left * (len as u64 + 8)) as f64 / took / 1048576.0
        );
    }
    for f in ["a", "b"] {
        let _ = std::fs::remove_file(path(f));
    }
}
