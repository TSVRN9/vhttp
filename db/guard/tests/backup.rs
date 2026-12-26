//! A backup beside readers and writers on other threads, and of a source whose device is slow, fails or panics.
use db_disk::disk::{Disk, IoError, BLOCK};
use db_guard::{Content, Db};
use dbkv::api::{Database, Error};
use db_query::exec::Out;
use dbkv::copy::Stop;
use dbkv::session;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::SeqCst};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Duration;

#[derive(Default)]
struct Ctl {
    slow_us: AtomicU64,
    /// Every so many reads two in a row fail; 0: none. After one alone a step gives what it has, and the next, which reads there again, sees no error.
    bad_read: AtomicU64,
    reads: AtomicU64,
    bad_flush: AtomicBool,
    panics: AtomicBool,
    /// What the last flush made sure of.
    kept: Mutex<Vec<Arc<Vec<u8>>>>,
}

struct Dev(Vec<Arc<Vec<u8>>>, Arc<Ctl>);

impl Disk for Dev {
    fn blocks(&self) -> u64 {
        self.0.len() as u64
    }
    fn read(&self, b: u64) -> Result<Vec<u8>, IoError> {
        let (n, every) = (self.1.reads.fetch_add(1, SeqCst), self.1.bad_read.load(SeqCst));
        if every > 0 && n % every < 2 {
            assert!(!self.1.panics.load(SeqCst), "the device panics");
            return Err(IoError);
        }
        Ok((*self.0[b as usize]).clone())
    }
    fn write(&mut self, b: u64, d: &[u8]) -> Result<(), IoError> {
        self.0[b as usize] = Arc::new(d.to_vec());
        Ok(())
    }
    fn flush(&mut self) -> Result<(), IoError> {
        thread::sleep(Duration::from_micros(self.1.slow_us.load(SeqCst)));
        if self.1.bad_flush.load(SeqCst) {
            return Err(IoError);
        }
        *self.1.kept.lock().unwrap() = self.0.clone();
        Ok(())
    }
}

fn dev(blocks: usize) -> (Dev, Arc<Ctl>) {
    let c = Arc::new(Ctl::default());
    (Dev(vec![Arc::new(vec![0; BLOCK]); blocks], c.clone()), c)
}

const KEYS: u32 = 4000;

fn key(i: u32) -> [u8; 4] {
    i.to_be_bytes()
}

/// All keys with the value 0, on the device and with few pages in memory.
fn source() -> (Db<Dev>, Arc<Ctl>) {
    let (d, c) = dev(4000);
    let db = Db::new(Database::create(d, 200).ok().unwrap()).unwrap();
    for part in (0..KEYS).collect::<Vec<_>>().chunks(200) {
        let mut t = db.begin().unwrap();
        for i in part {
            t.put(&key(*i), &value(0)).unwrap();
        }
        t.commit().unwrap();
    }
    db.set_cache(32);
    (db, c)
}

fn value(n: u64) -> Vec<u8> {
    let mut v = n.to_be_bytes().to_vec();
    v.resize(200, 7);
    v
}

fn sum(rows: &[(Vec<u8>, Vec<u8>)]) -> u64 {
    rows.iter().map(|(_, v)| u64::from_be_bytes(v[..8].try_into().unwrap())).sum()
}

fn all<D: Disk>(mut db: Database<D>) -> Vec<(Vec<u8>, Vec<u8>)> {
    let t = db.begin().unwrap();
    db.scan(t, b"", None).unwrap()
}

/// Each writer adds 1 to one key and takes 1 from another in a transaction, so every state has the sum of the first.
#[test]
fn beside_readers_and_writers() {
    let (db, c) = source();
    let mut t = db.begin().unwrap();
    for i in 0..KEYS {
        t.put(&key(i), &value(1000)).unwrap();
        if i % 200 == 199 {
            t.commit().unwrap();
            t = db.begin().unwrap();
        }
    }
    drop(t);
    c.slow_us.store(500, SeqCst);
    let (stop, moved) = (AtomicBool::new(false), AtomicU64::new(0));
    thread::scope(|s| {
        for w in 0..4u32 {
            let (db, stop, moved) = (db.clone(), &stop, &moved);
            s.spawn(move || {
                let mut i = w;
                while !stop.load(SeqCst) {
                    i = i.wrapping_mul(1664525).wrapping_add(1013904223);
                    let (a, b) = (key((i >> 8) % KEYS), key((i >> 16) % KEYS));
                    if a == b {
                        continue;
                    }
                    let mut t = db.begin().unwrap();
                    let x = t.get(&a).unwrap().unwrap();
                    let y = t.get(&b).unwrap().unwrap();
                    let n = |v: &[u8]| u64::from_be_bytes(v[..8].try_into().unwrap());
                    if n(&x) == 0 {
                        continue;
                    }
                    t.put(&a, &value(n(&x) - 1)).unwrap();
                    t.put(&b, &value(n(&y) + 1)).unwrap();
                    match t.commit() {
                        Ok(()) => moved.fetch_add(1, SeqCst),
                        Err(Error::Conflict) => 0,
                        Err(e) => panic!("{e:?}"),
                    };
                }
            });
        }
        let mut last = vec![];
        for _ in 0..5 {
            // the same snapshot by a scan and by a copy
            let mut t = db.begin().unwrap();
            let mut to = t.copier(dev(4000).0, 100).unwrap();
            let before = moved.load(SeqCst);
            while !t.copy_step(&mut to, 100).unwrap() {}
            assert!(moved.load(SeqCst) > before, "the writers stood still");
            let want = t.scan(b"", None).unwrap();
            t.commit().unwrap();
            let got = all(to.finish().ok().unwrap());
            assert!(got == want && got.len() == KEYS as usize && sum(&got) == 1000 * KEYS as u64 && got != last);
            last = got;
        }
        let got = all(db.backup(dev(4000).0, 100, 1000).ok().unwrap());
        assert_eq!(sum(&got), 1000 * KEYS as u64);
        stop.store(true, SeqCst);
    });
}

#[test]
fn a_source_that_fails() {
    let (db, c) = source();
    // a read: the step can be tried again, and nothing is missing then
    c.bad_read.store(20, SeqCst);
    let before = c.reads.load(SeqCst);
    let mut t = db.begin().unwrap();
    let mut to = t.copier(dev(4000).0, 100).unwrap();
    let mut failed = 0;
    loop {
        match t.copy_step(&mut to, 50) {
            Ok(true) => break,
            Ok(false) => {},
            Err(e) => {
                assert!(matches!(e, Stop::Source(Error::Read(_))), "{e:?}");
                failed += 1;
            },
        }
    }
    assert!(failed > 0, "{} reads", c.reads.load(SeqCst) - before);
    c.bad_read.store(0, SeqCst);
    let got = all(to.finish().ok().unwrap());
    assert!(got.len() == KEYS as usize && sum(&got) == 0);
    t.commit().unwrap();

    // a flush: the snapshot has a commit that the source may lose, so there is no backup
    let mut t = db.begin().unwrap();
    t.put(b"x", &value(1)).unwrap();
    t.commit_lazy().unwrap();
    c.bad_flush.store(true, SeqCst);
    assert_eq!(db.backup(dev(4000).0, 100, 1000).err(), Some(Stop::Source(Error::Io)));

    // a panic, under the lock: an answer, no hang
    let (db, c) = source();
    let mut t = db.begin().unwrap();
    let mut to = t.copier(dev(4000).0, 100).unwrap();
    t.copy_step(&mut to, 50).unwrap();
    c.panics.store(true, SeqCst);
    c.bad_read.store(1, SeqCst);
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| while !t.copy_step(&mut to, 50).unwrap() {}));
    assert!(r.is_err());
    assert_eq!(t.copy_step(&mut to, 50), Err(Stop::Source(Error::Closed)));
    assert!(to.finish().is_err());
}

/// The copy's device is the copy's affair.
#[test]
fn a_copy_that_fails() {
    let (db, _) = source();
    assert_eq!(db.backup(dev(150).0, 50, 1000).err(), Some(Stop::Dest(Error::Full)));
    let (d, c) = dev(4000);
    let mut t = db.begin().unwrap();
    let mut to = t.copier(d, 100).unwrap();
    t.copy_step(&mut to, 50).unwrap();
    c.bad_flush.store(true, SeqCst);
    assert_eq!(t.copy_step(&mut to, 50), Err(Stop::Dest(Error::Io)));
    assert_eq!(t.copy_step(&mut to, 50), Err(Stop::Dest(Error::Closed)));
    assert_eq!(sum(&t.scan(b"", None).unwrap()), 0);
    t.commit().unwrap();
}

/// A file of tables, copied without the query layer, says what it was told to say, and its tables are there.
#[test]
fn a_copy_of_tables() {
    let (d, c) = dev(4000);
    let mut sql = session::Sql::create(d, 200).ok().unwrap();
    let n = sql.connect();
    assert!(sql.run(n, b"CREATE TABLE t (id INT PRIMARY KEY)", &vec![]).is_ok());
    assert!(sql.run(n, b"INSERT INTO t VALUES (1), (2)", &vec![]).is_ok());
    drop(sql);
    let again = |c: &Ctl| Dev(c.kept.lock().unwrap().clone(), Arc::new(Ctl::default()));
    let byte = |c: &Ctl| c.kept.lock().unwrap()[0][16];
    assert_eq!(byte(&c), b't');
    let db = Db::new(Database::open(again(&c)).ok().unwrap()).unwrap();
    for (what, says) in [(Content::Tables, b't'), (Content::Pairs, b'k')] {
        let (to, c) = dev(4000);
        assert!(db.backup_for(to, 200, 100, what).is_ok());
        assert_eq!(byte(&c), says);
        let mut sql = session::Sql::open(again(&c)).ok().unwrap();
        let n = sql.connect();
        assert!(matches!(sql.run(n, b"SELECT id FROM t ORDER BY id", &vec![]), Ok(Out::Rows(_, r)) if r.len() == 2));
    }
}
