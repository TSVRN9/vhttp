//! `db_guard::sql`: writers that take money from each other, readers that must always count the same sum, a long SELECT that holds nobody up, a copy meanwhile.
use db_disk::disk::{Disk, IoError};
use db_disk_file::FileDisk;
use db_guard::sql::{Reader, Session, Sql};
use db_query::exec::Out;
use db_query::val::{Val, Value};
use dbkv::session::{self, Fail};
use dbspec::seams::DbError;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::SeqCst};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Duration;

const N: i64 = 20;

struct File(PathBuf);

impl File {
    fn new(name: &str) -> File {
        File(std::env::temp_dir().join(format!("db-guard-sql-{}-{name}", std::process::id())))
    }

    fn create(&self, blocks: u64) -> FileDisk {
        let _ = std::fs::remove_file(&self.0);
        FileDisk::create(&self.0, blocks).unwrap()
    }
}

impl Drop for File {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

fn run<D: Disk>(s: &mut Session<D>, sql: &str, p: Vec<Value>) -> Out {
    s.run(sql.as_bytes(), &p).unwrap_or_else(|_| panic!("{sql}"))
}

fn int(o: Out) -> i64 {
    match o {
        Out::Rows(_, r) => match r[0][0] {
            Val::Int(i) => i,
            _ => panic!(),
        },
        _ => panic!(),
    }
}

fn ask<D: Disk>(r: &Reader<D>, sql: &str) -> i64 {
    int(r.query(sql.as_bytes(), &vec![]).unwrap_or_else(|_| panic!("{sql}")))
}

fn bank<D: Disk>(dev: D) -> Sql<D> {
    let db = Sql::new(session::Sql::create(dev, 300).ok().unwrap());
    let mut s = db.session().ok().unwrap();
    run(&mut s, "CREATE TABLE t (id INT PRIMARY KEY, n INT NOT NULL)", vec![]);
    for i in 0..N {
        run(&mut s, "INSERT INTO t VALUES ($1, 100)", vec![Val::Int(i)]);
    }
    run(&mut s, "CREATE TABLE did (id INT PRIMARY KEY)", vec![]);
    drop(s);
    db
}

/// Moves money until `stop`; how many times.
fn moves<D: Disk>(db: &Sql<D>, me: i64, stop: &AtomicBool) -> i64 {
    let mut s = db.session().ok().unwrap();
    let mut done = 0;
    let mut x = me as u64 + 1;
    while !stop.load(SeqCst) {
        x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let (a, b) = ((x >> 33) as i64 % N, (x >> 43) as i64 % N);
        run(&mut s, "BEGIN", vec![]);
        let n = int(run(&mut s, "SELECT n FROM t WHERE id = $1", vec![Val::Int(a)]));
        let m = n.min(7);
        run(&mut s, "UPDATE t SET n = n - $1 WHERE id = $2", vec![Val::Int(m), Val::Int(a)]);
        run(&mut s, "UPDATE t SET n = n + $1 WHERE id = $2", vec![Val::Int(m), Val::Int(b)]);
        run(&mut s, "INSERT INTO did VALUES ($1)", vec![Val::Int(me * 1_000_000 + done)]);
        match s.run(b"COMMIT", &vec![]) {
            Ok(_) => done += 1,
            Err(Fail::Store(DbError::Conflict)) => {},
            Err(_) => panic!("commit"),
        }
    }
    done
}

#[test]
fn readers_beside_writers() {
    let (f, g) = (File::new("bank"), File::new("copy"));
    let db = bank(f.create(3000));
    let stop = AtomicBool::new(false);
    let (moved, asked) = thread::scope(|t| {
        let w: Vec<_> = (0..3).map(|i| t.spawn({ let (db, stop) = (&db, &stop); move || moves(db, i, stop) })).collect();
        let r: Vec<_> = (0..3)
            .map(|_| {
                t.spawn(|| {
                    let (mut n, mut last) = (0, 0);
                    while !stop.load(SeqCst) {
                        let r = db.reader().ok().unwrap();
                        let did = ask(&r, "SELECT COUNT(*) FROM did");
                        assert!(did >= last, "a later reader sees more");
                        last = did;
                        assert_eq!(ask(&r, "SELECT SUM(n) FROM t"), 100 * N);
                        // it stays what it was
                        assert_eq!(ask(&r, "SELECT COUNT(*) FROM did"), did);
                        assert!(r.query(b"DELETE FROM t", &vec![]).is_err());
                        assert!(r.query(b"COMMIT", &vec![]).is_err());
                        n += 1;
                    }
                    n
                })
            })
            .collect();
        thread::sleep(Duration::from_millis(1500));
        let copy = db.backup(g.create(3000), 300, 10).ok().unwrap();
        let copy = Sql::new(copy);
        assert_eq!(ask(&copy.reader().ok().unwrap(), "SELECT SUM(n) FROM t"), 100 * N);
        assert!(db.check().unwrap().0.is_empty());
        thread::sleep(Duration::from_millis(500));
        stop.store(true, SeqCst);
        (w.into_iter().map(|h| h.join().unwrap()).sum::<i64>(), r.into_iter().map(|h| h.join().unwrap()).sum::<i64>())
    });
    println!("{moved} moves, {asked} readers");
    assert!(moved > 20 && asked > 20);
    // a client that leaves in the middle leaves nothing
    let mut s = db.session().ok().unwrap();
    run(&mut s, "BEGIN", vec![]);
    run(&mut s, "DELETE FROM t", vec![]);
    drop(s);
    assert_eq!(ask(&db.reader().ok().unwrap(), "SELECT COUNT(*) FROM did"), moved);
    drop(db);
    let db = Sql::new(session::Sql::open(FileDisk::open(&f.0).unwrap()).ok().unwrap());
    assert_eq!(ask(&db.reader().ok().unwrap(), "SELECT COUNT(*) FROM did"), moved);
    assert_eq!(ask(&db.reader().ok().unwrap(), "SELECT SUM(n) FROM t"), 100 * N);
}

/// While one SELECT runs, others commit and read.
#[test]
fn a_long_select_holds_nobody_up() {
    let f = File::new("long");
    let db = bank(f.create(3000));
    let r = db.reader().ok().unwrap();
    let going = AtomicBool::new(false);
    let over = AtomicBool::new(false);
    let commits = AtomicU64::new(0);
    thread::scope(|t| {
        t.spawn(|| {
            let mut s = db.session().ok().unwrap();
            while !going.load(SeqCst) {}
            while !over.load(SeqCst) {
                run(&mut s, "UPDATE t SET n = n + 1 WHERE id = 1", vec![]);
                commits.fetch_add(1, SeqCst);
            }
        });
        going.store(true, SeqCst);
        // more until some committed meanwhile, or it is clear that none can
        for _ in 0..200 {
            let was = commits.load(SeqCst);
            assert_eq!(ask(&r, "SELECT COUNT(*) FROM t a JOIN t b ON a.n = b.n JOIN t c ON b.n = c.n"), N * N * N);
            if commits.load(SeqCst) > was + 1 {
                over.store(true, SeqCst);
                return;
            }
        }
        over.store(true, SeqCst);
        panic!("no commit beside a SELECT");
    });
}

/// A device that panics when told to.
struct Bad(FileDisk, Arc<AtomicBool>);

impl Disk for Bad {
    fn read(&self, b: u64) -> Result<Vec<u8>, IoError> {
        self.0.read(b)
    }

    fn write(&mut self, b: u64, data: &[u8]) -> Result<(), IoError> {
        assert!(!self.1.load(SeqCst));
        self.0.write(b, data)
    }

    fn flush(&mut self) -> Result<(), IoError> {
        self.0.flush()
    }

    fn blocks(&self) -> u64 {
        self.0.blocks()
    }
}

#[test]
fn a_panic_is_an_answer_for_the_others() {
    let f = File::new("panic");
    let bad = Arc::new(AtomicBool::new(false));
    let db = bank(Bad(f.create(3000), bad.clone()));
    let r = db.reader().ok().unwrap();
    let mut other = db.session().ok().unwrap();
    bad.store(true, SeqCst);
    let d = db.clone();
    assert!(thread::spawn(move || run(&mut d.session().ok().unwrap(), "DELETE FROM t", vec![])).join().is_err());
    assert!(matches!(other.run(b"SELECT 1", &vec![]), Err(Fail::Closed)));
    assert!(r.query(b"SELECT COUNT(*) FROM t", &vec![]).is_err());
    assert!(db.reader().is_err());
}

/// A drive whose flush takes a while, or fails, and counts them. `kept` is what was flushed.
struct Slow {
    cur: Vec<Vec<u8>>,
    c: Arc<Ctl>,
}

struct Ctl {
    flushes: AtomicU64,
    ms: AtomicU64,
    fail: AtomicBool,
    flushing: AtomicBool,
    kept: Mutex<Vec<Vec<u8>>>,
}

impl Slow {
    fn new(blocks: usize) -> (Slow, Arc<Ctl>) {
        let cur = vec![vec![0; 4096]; blocks];
        let kept = Mutex::new(cur.clone());
        let c = Arc::new(Ctl { flushes: AtomicU64::new(0), ms: AtomicU64::new(0), fail: AtomicBool::new(false), flushing: AtomicBool::new(false), kept });
        (Slow { cur, c: c.clone() }, c)
    }
}

impl Ctl {
    /// The drive after a power failure now, if it loses all that was not flushed.
    fn after(&self) -> Slow {
        let (mut d, c) = Slow::new(0);
        d.cur = self.kept.lock().unwrap().clone();
        *c.kept.lock().unwrap() = d.cur.clone();
        d
    }
}

impl Disk for Slow {
    fn read(&self, b: u64) -> Result<Vec<u8>, IoError> {
        Ok(self.cur[b as usize].clone())
    }

    fn write(&mut self, b: u64, data: &[u8]) -> Result<(), IoError> {
        self.cur[b as usize] = data.to_vec();
        Ok(())
    }

    fn flush(&mut self) -> Result<(), IoError> {
        self.c.flushing.store(true, SeqCst);
        thread::sleep(Duration::from_millis(self.c.ms.load(SeqCst)));
        self.c.flushing.store(false, SeqCst);
        if self.c.fail.load(SeqCst) {
            return Err(IoError);
        }
        self.c.flushes.fetch_add(1, SeqCst);
        *self.c.kept.lock().unwrap() = self.cur.clone();
        Ok(())
    }

    fn blocks(&self) -> u64 {
        self.cur.len() as u64
    }
}

fn reopened(c: &Ctl) -> Sql<Slow> {
    Sql::new(session::Sql::open(c.after()).ok().unwrap())
}

/// Commits made at the same time share flushes, and whoever was told is on the drive.
#[test]
fn commits_share_a_flush() {
    const W: i64 = 8;
    const EACH: i64 = 12;
    let (d, c) = Slow::new(3000);
    let db = bank(d);
    c.ms.store(10, SeqCst);
    let was = c.flushes.load(SeqCst);
    run(&mut db.session().ok().unwrap(), "INSERT INTO did VALUES (-1)", vec![]);
    let one = c.flushes.load(SeqCst) - was;
    let was = was + one;
    let told = AtomicU64::new(0);
    thread::scope(|t| {
        for w in 0..W {
            let (db, told, c) = (&db, &told, &c);
            t.spawn(move || {
                let mut s = db.session().ok().unwrap();
                for i in 0..EACH {
                    run(&mut s, "INSERT INTO did VALUES ($1)", vec![Val::Int(w * 1000 + i)]);
                    let n = told.fetch_add(1, SeqCst) + 1;
                    if i % 4 == 0 {
                        // the power fails here: nothing anybody was told of is missing
                        let there = ask(&reopened(c).reader().ok().unwrap(), "SELECT COUNT(*) FROM did");
                        assert!(there >= n as i64, "{there} of {n}");
                    }
                }
            });
        }
    });
    let n = c.flushes.load(SeqCst) - was;
    println!("{} commits, {n} flushes; {one} for one alone", W * EACH);
    // half of them go together: who was just told comes too late for the next flight
    assert!(n * 5 < (W * EACH) as u64 * one * 2, "{n} flushes, {one} for one");
}

/// A snapshot answers while a flush is out.
#[test]
fn readers_go_on_during_a_flush() {
    let (d, c) = Slow::new(3000);
    let db = bank(d);
    let r = db.reader().ok().unwrap();
    assert_eq!(ask(&r, "SELECT SUM(n) FROM t"), 100 * N);
    c.ms.store(400, SeqCst);
    let during = thread::scope(|t| {
        t.spawn(|| run(&mut db.session().ok().unwrap(), "UPDATE t SET n = 0", vec![]));
        while !c.flushing.load(SeqCst) {
            thread::yield_now();
        }
        let mut n = 0;
        while c.flushing.load(SeqCst) {
            assert_eq!(ask(&r, "SELECT SUM(n) FROM t"), 100 * N);
            n += 1;
        }
        n
    });
    println!("{during} answers during one flush");
    assert!(during > 3);
    assert_eq!(ask(&db.reader().ok().unwrap(), "SELECT SUM(n) FROM t"), 0);
}

/// `run_lazy` answers before the drive has it, `sync` puts it there.
#[test]
fn a_lazy_commit_waits_for_sync() {
    let (d, c) = Slow::new(3000);
    let db = bank(d);
    let was = c.flushes.load(SeqCst);
    let mut s = db.session().ok().unwrap();
    for i in 0..20 {
        assert!(s.run_lazy(b"INSERT INTO did VALUES ($1)", &vec![Val::Int(i)]).is_ok());
    }
    assert_eq!(c.flushes.load(SeqCst), was);
    db.sync().ok().unwrap();
    assert!(c.flushes.load(SeqCst) > was);
    assert_eq!(ask(&reopened(&c).reader().ok().unwrap(), "SELECT COUNT(*) FROM did"), 20);
}

/// If the shared flush fails, nobody is told that it went well.
#[test]
fn a_flush_that_fails_fails_for_all() {
    let (d, c) = Slow::new(3000);
    let db = bank(d);
    c.ms.store(50, SeqCst);
    c.fail.store(true, SeqCst);
    let good = thread::scope(|t| {
        let h: Vec<_> = (0..6)
            .map(|i| {
                let db = &db;
                t.spawn(move || db.session().ok().unwrap().run(b"INSERT INTO did VALUES ($1)", &vec![Val::Int(i)]).is_ok())
            })
            .collect();
        h.into_iter().map(|h| h.join().unwrap()).filter(|ok| *ok).count()
    });
    assert_eq!(good, 0);
    assert!(db.reader().is_err() && db.sync().is_err());
}

/// A new reader has every commit that anybody was told of, and does not wait for the flush of the next.
#[test]
fn a_new_reader_is_fresh_and_quick() {
    let (d, c) = Slow::new(3000);
    let db = bank(d);
    c.ms.store(20, SeqCst);
    let told = AtomicU64::new(0);
    let over = AtomicBool::new(false);
    thread::scope(|t| {
        t.spawn(|| {
            let mut s = db.session().ok().unwrap();
            for i in 0..25 {
                run(&mut s, "INSERT INTO did VALUES ($1)", vec![Val::Int(i)]);
                told.store(i as u64 + 1, SeqCst);
            }
            over.store(true, SeqCst);
        });
        let h: Vec<_> = (0..2)
            .map(|_| {
                t.spawn(|| {
                    let mut n = 0;
                    while !over.load(SeqCst) {
                        let at_least = told.load(SeqCst) as i64;
                        let r = db.reader().ok().unwrap();
                        let got = ask(&r, "SELECT COUNT(*) FROM did");
                        assert!(got >= at_least, "{got} of {at_least}");
                        if n % 50 == 0 {
                            let kept = ask(&reopened(&c).reader().ok().unwrap(), "SELECT COUNT(*) FROM did");
                            assert!(kept >= got, "read {got}, a crash leaves {kept}");
                        }
                        n += 1;
                    }
                    n
                })
            })
            .collect();
        let n: u64 = h.into_iter().map(|h| h.join().unwrap()).sum();
        println!("{n} new readers beside 25 commits");
        // two that waited for each flush would get about 100
        assert!(n > 150);
    });
}
