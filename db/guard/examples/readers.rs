//! How reads grow with threads, alone and beside a writer, and commits with writers: `cargo run --release -p db-guard --example readers -- DIR [SECONDS [FLUSH_US]]`.
//! `FLUSH_US`: each flush takes this much longer, as on a slower drive.
use db_disk::disk::{Disk, IoError};
use db_disk_file::FileDisk;
use db_guard::Db;
use dbkv::api::Database;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

struct Slow(FileDisk, Duration);

impl Disk for Slow {
    fn blocks(&self) -> u64 {
        self.0.blocks()
    }

    fn read(&self, b: u64) -> Result<Vec<u8>, IoError> {
        self.0.read(b)
    }

    fn write(&mut self, b: u64, data: &[u8]) -> Result<(), IoError> {
        self.0.write(b, data)
    }

    fn flush(&mut self) -> Result<(), IoError> {
        if !self.1.is_zero() {
            std::thread::sleep(self.1);
        }
        self.0.flush()
    }
}

const ROWS: u64 = 20_000;

fn key(i: u64) -> Vec<u8> {
    format!("key{i:09}").into_bytes()
}

fn main() {
    let mut a = std::env::args().skip(1);
    let dir = std::path::PathBuf::from(a.next().expect("DIR"));
    let secs: f64 = a.next().map_or(0.5, |s| s.parse().expect("SECONDS"));
    let slow = Duration::from_micros(a.next().map_or(0, |s| s.parse().expect("FLUSH_US")));
    let path = dir.join(format!("readers-{}", std::process::id()));
    let db = Db::new(Database::create(Slow(FileDisk::create(&path, 20_000).unwrap(), slow), 2000).ok().unwrap()).unwrap();
    for from in (0..ROWS).step_by(1000) {
        let mut t = db.begin().unwrap();
        for i in from..from + 1000 {
            t.put(&key(i), &[7; 100]).unwrap();
        }
        t.commit().unwrap();
    }
    println!("threads  writer  reads/s  commits/s  longest 100 reads, ms");
    for writer in [false, true] {
        for n in [1u64, 2, 3, 4] {
            let stop = AtomicBool::new(false);
            let start = Instant::now();
            let (reads, commits, longest) = std::thread::scope(|s| {
                let w = writer.then(|| {
                    s.spawn(|| {
                        let mut c = 0u64;
                        while !stop.load(Ordering::Relaxed) {
                            let mut t = db.begin().unwrap();
                            t.put(&key(c * 7919 % ROWS), &[8; 100]).unwrap();
                            t.commit().unwrap();
                            c += 1;
                        }
                        c
                    })
                });
                let rs: Vec<_> = (0..n)
                    .map(|r| {
                        let (db, stop) = (&db, &stop);
                        s.spawn(move || {
                            let (mut c, mut x, mut most) = (0u64, r + 1, Duration::ZERO);
                            while !stop.load(Ordering::Relaxed) {
                                let from = Instant::now();
                                let mut t = db.begin().unwrap();
                                for _ in 0..100 {
                                    x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                                    assert!(t.get(&key((x >> 33) % ROWS)).unwrap().is_some());
                                }
                                c += 100;
                                most = most.max(from.elapsed());
                            }
                            (c, most)
                        })
                    })
                    .collect();
                std::thread::sleep(Duration::from_secs_f64(secs));
                stop.store(true, Ordering::Relaxed);
                let rs: Vec<_> = rs.into_iter().map(|r| r.join().unwrap()).collect();
                (rs.iter().map(|r| r.0).sum::<u64>(), w.map_or(0, |w| w.join().unwrap()), rs.iter().map(|r| r.1).max().unwrap())
            });
            let t = start.elapsed().as_secs_f64();
            println!("{n:7}  {writer:6}  {:7.0}  {:9.0}  {:.1}", reads as f64 / t, commits as f64 / t, longest.as_secs_f64() * 1e3);
        }
    }
    println!("writers  commits/s");
    for n in [1u64, 2, 4, 8, 16] {
        let start = Instant::now();
        let commits: u64 = std::thread::scope(|s| {
            let ws: Vec<_> = (0..n)
                .map(|w| {
                    let db = &db;
                    s.spawn(move || {
                        let mut c = 0u64;
                        while start.elapsed().as_secs_f64() < secs {
                            let mut t = db.begin().unwrap();
                            t.put(&key((c * 7919 * n + w) % ROWS), &[9; 100]).unwrap();
                            t.commit().unwrap();
                            c += 1;
                        }
                        c
                    })
                })
                .collect();
            ws.into_iter().map(|w| w.join().unwrap()).sum()
        });
        println!("{n:7}  {:9.0}", commits as f64 / start.elapsed().as_secs_f64());
    }
    drop(db);
    let _ = std::fs::remove_file(&path);
}
