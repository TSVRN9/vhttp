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
use std::sync::Arc;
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
