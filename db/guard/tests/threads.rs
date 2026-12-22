//! Threads on one database: increments are not lost, a total stays whole for every reader, handles end when dropped, and a panic
//! in a device closes the database for all instead of hanging them. And the same on a real file, opened again.
use db_disk::disk::{Disk, IoError, BLOCK};
use db_disk_file::FileDisk;
use db_guard::{Db, Txn};
use dbkv::api::{Database, Error};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::SeqCst};
use std::sync::Arc;
use std::thread;

struct Dev(Vec<Vec<u8>>, Arc<AtomicBool>);

impl Disk for Dev {
    fn blocks(&self) -> u64 {
        self.0.len() as u64
    }

    fn read(&self, b: u64) -> Result<Vec<u8>, IoError> {
        Ok(self.0[b as usize].clone())
    }

    fn write(&mut self, b: u64, data: &[u8]) -> Result<(), IoError> {
        assert!(!self.1.load(SeqCst), "device");
        self.0[b as usize] = data.to_vec();
        Ok(())
    }

    fn flush(&mut self) -> Result<(), IoError> {
        thread::yield_now();
        Ok(())
    }
}

fn fresh() -> (Db<Dev>, Arc<AtomicBool>) {
    let bad = Arc::new(AtomicBool::new(false));
    let dev = |n| Dev(vec![vec![0; BLOCK]; n], bad.clone());
    let Ok(db) = Database::create(dev(121), 60) else { panic!() };
    (Db::new(db).ok().unwrap(), bad)
}

fn num<D: Disk>(t: &mut Txn<D>, k: &[u8]) -> Result<u64, Error> {
    Ok(t.get(k)?.map_or(0, |v| u64::from_le_bytes(v.try_into().unwrap())))
}

/// Moves one from `a` to `b` in a transaction of its own, over and over until it commits.
fn shift<D: Disk>(db: &Db<D>, a: &[u8], b: &[u8]) -> u64 {
    let mut lost = 0;
    loop {
        let mut t = db.begin().unwrap();
        let (x, y) = (num(&mut t, a).unwrap(), num(&mut t, b).unwrap());
        t.put(a, &x.wrapping_sub(1).to_le_bytes()).unwrap();
        thread::yield_now();
        t.put(b, &(y + 1).to_le_bytes()).unwrap();
        match t.commit() {
            Ok(()) => return lost,
            Err(e) => assert_eq!(e, Error::Conflict),
        }
        lost += 1;
    }
}

fn storm<D: Disk + Send + Sync>(db: &Db<D>, each: u64) {
    let lost = AtomicU64::new(0);
    thread::scope(|s| {
        for w in 0..4u8 {
            let lost = &lost;
            // every pair of writers shares a key
            s.spawn(move || {
                let db = db.clone();
                for _ in 0..each {
                    lost.fetch_add(shift(&db, b"pool", &[w]), SeqCst);
                }
            });
        }
        for _ in 0..2 {
            s.spawn(move || {
                for _ in 0..each {
                    let mut t = db.begin().unwrap();
                    let gone = num(&mut t, b"pool").unwrap().wrapping_neg();
                    thread::yield_now();
                    let there: u64 = (0..4u8).map(|w| num(&mut t, &[w]).unwrap()).sum();
                    assert_eq!(gone, there);
                    // dropped, not ended
                }
            });
        }
    });
    let mut t = db.begin().unwrap();
    assert_eq!(num(&mut t, b"pool").unwrap(), (4 * each).wrapping_neg());
    println!("{} conflicts", lost.into_inner());
}

#[test]
fn nothing_is_lost_or_torn() {
    storm(&fresh().0, 200);
}

#[test]
fn a_dropped_transaction_is_gone() {
    let (db, _) = fresh();
    for _ in 0..3 {
        let mut t = db.begin().unwrap();
        t.put(b"k", b"v").unwrap();
        assert_eq!(t.put(&[0; 600], b""), Err(Error::TooBig));
    }
    // also by a panic of the program's own, which leaves the database open
    let r = catch_unwind(AssertUnwindSafe(|| {
        let mut t = db.begin().unwrap();
        t.put(b"k", b"v").unwrap();
        panic!("not the device");
    }));
    assert!(r.is_err() && !db.is_closed());
    let mut t = db.begin().unwrap();
    assert_eq!(t.scan(b"", None), Ok(vec![]));
    assert_eq!(t.seek(b""), Ok(None));
    t.abort().unwrap();
    db.sync().unwrap();
}

#[test]
fn a_panic_closes_it_for_everyone() {
    let (db, bad) = fresh();
    let mut other = db.begin().unwrap();
    let mut t = db.begin().unwrap();
    t.put(b"k", b"v").unwrap();
    bad.store(true, SeqCst);
    assert!(catch_unwind(AssertUnwindSafe(|| t.commit())).is_err());
    let db2 = db.clone();
    thread::spawn(move || {
        assert!(db2.is_closed());
        assert_eq!(other.get(b"k"), Err(Error::Closed));
        assert_eq!(db2.begin().err(), Some(Error::Closed));
    })
    .join()
    .unwrap();
}

/// A panic of the device in a thread that unwinds already does not poison a mutex.
#[test]
fn a_panic_within_a_panic_closes_it_too() {
    struct Late(Option<db_guard::Txn<Dev>>);
    impl Drop for Late {
        fn drop(&mut self) {
            let t = self.0.take().unwrap();
            assert!(catch_unwind(AssertUnwindSafe(|| t.commit())).is_err());
        }
    }
    let (db, bad) = fresh();
    let mut t = db.begin().unwrap();
    t.put(b"k", b"v").unwrap();
    bad.store(true, SeqCst);
    let r = catch_unwind(AssertUnwindSafe(|| {
        let _late = Late(Some(t));
        panic!("not the device");
    }));
    assert!(r.is_err() && db.is_closed());
    assert_eq!(db.begin().err(), Some(Error::Closed));
}

#[test]
fn a_file() {
    let dir = std::env::temp_dir().join(format!("db-guard-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let p = dir.join("db");
    let Ok(db) = Database::create(FileDisk::create(&p, 201).unwrap(), 100) else { panic!() };
    let db = Db::new(db).ok().unwrap();
    storm(&db, 25);
    // the last clone takes lazy commits to the drive
    let mut t = db.begin().unwrap();
    t.put(b"lazy", b"v").unwrap();
    t.commit_lazy().unwrap();
    drop(db);
    let Ok(db) = Database::open(FileDisk::open(&p).unwrap()) else { panic!() };
    let db = Db::new(db).ok().unwrap();
    assert_eq!(num(&mut db.begin().unwrap(), b"pool").unwrap(), 100u64.wrapping_neg());
    assert_eq!(db.begin().unwrap().get(b"lazy"), Ok(Some(b"v".to_vec())));
    drop(db);
    std::fs::remove_dir_all(&dir).unwrap();
}
