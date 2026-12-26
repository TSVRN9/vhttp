//! `SqlFile::compact`: the file gets shorter, or a longer log, while sessions and threads go on.
use db_guard::file::{Flushes, Growth, NotOpened, Session, Size, SqlFile};
use db_query::exec::Out;
use db_query::val::Val;
use dbkv::session::Fail;
use dbspec::seams::DbError;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, Ordering::SeqCst};

struct Dir(PathBuf);

impl Dir {
    fn new(name: &str) -> Dir {
        let d = std::env::temp_dir().join(format!("db-compact-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir(&d).unwrap();
        Dir(d.canonicalize().unwrap())
    }

    fn at(&self, n: &str) -> PathBuf {
        self.0.join(n)
    }

    fn names(&self) -> Vec<String> {
        let mut v: Vec<_> = std::fs::read_dir(&self.0).unwrap().map(|e| e.unwrap().file_name().into_string().unwrap()).collect();
        v.sort();
        v
    }
}

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

const SMALL: Size = Size { log: 64, pages: 512 };
const STEPS: Growth = Growth { step: 64, most: 1 << 20 };

fn run(s: &mut Session, sql: &str) -> Result<Out, Fail> {
    s.run(sql.as_bytes(), &vec![])
}

fn count(s: &mut Session) -> i64 {
    match run(s, "SELECT COUNT(*) FROM t").unwrap() {
        Out::Rows(_, r) => match r[0][0] {
            Val::Int(n) => n,
            _ => panic!(),
        },
        _ => panic!(),
    }
}

/// Rows `from..to` of a KiB each.
fn fill(s: &mut Session, from: i64, to: i64) {
    let v = "x".repeat(900);
    (from..to).for_each(|i| drop(run(s, &format!("INSERT INTO t VALUES ({i}, '{v}')")).unwrap()));
}

/// Leaves the rows below `n`, a few at a time for the small log.
fn keep(s: &mut Session, n: i64) {
    let mut all = count(s);
    while all > n {
        let to = n.max(all - 40);
        run(s, &format!("DELETE FROM t WHERE id >= {to}")).unwrap();
        all = to;
    }
}

fn made(p: &PathBuf, k: Flushes) -> (SqlFile, Session) {
    let f = SqlFile::create_as(p, SMALL, STEPS, k).unwrap();
    let mut s = f.session().unwrap();
    run(&mut s, "CREATE TABLE t (id INT PRIMARY KEY, v TEXT)").unwrap();
    (f, s)
}

#[test]
fn shorter_and_in_use() {
    for k in [Flushes::Two, Flushes::One] {
        let d = Dir::new(&format!("shorter{k:?}"));
        let p = d.at("a.db");
        let (f, mut s) = made(&p, k);
        fill(&mut s, 0, 4000);
        keep(&mut s, 100);
        let mut other = f.session().unwrap();
        run(&mut other, "BEGIN").unwrap();
        run(&mut other, "DELETE FROM t WHERE id < 10").unwrap();
        let old = f.reader().unwrap();
        let was = std::fs::metadata(&p).unwrap().len();
        let (a, b) = f.compact().unwrap();
        assert_eq!((a, b), (was, std::fs::metadata(&p).unwrap().len()));
        assert!(b < a / 2, "{a} {b}");
        assert_eq!(d.names(), ["a.db"]);
        // what was open is over, and what was committed is there
        assert!(matches!(run(&mut other, "SELECT 1"), Err(Fail::RolledBack)));
        run(&mut other, "ROLLBACK").unwrap();
        assert!(matches!(old.query(b"SELECT COUNT(*) FROM t", &vec![]), Err(dbkv::session::many::Refused::Closed)));
        assert_eq!((count(&mut s), count(&mut other)), (100, 100));
        // it is as short as it gets
        let (c, e) = f.compact().unwrap();
        assert!(e <= c && c == b);
        // the new file is locked, and grows
        assert!(matches!(SqlFile::open(&p, STEPS), Err(NotOpened::InUse)));
        fill(&mut s, 100, 3000);
        assert!(std::fs::metadata(&p).unwrap().len() > b);
        drop((s, other, old, f));
        let f = SqlFile::open(&p, STEPS).unwrap();
        assert_eq!(count(&mut f.session().unwrap()), 3000);
    }
}

#[test]
fn a_longer_log() {
    let d = Dir::new("log");
    let p = d.at("a.db");
    let (f, mut s) = made(&p, Flushes::Two);
    fill(&mut s, 0, 2000);
    assert!(matches!(run(&mut s, "DELETE FROM t"), Err(Fail::Store(DbError::TooBig))));
    assert!(matches!(f.compact_with(3), Err(NotOpened::Size)));
    assert_eq!(count(&mut s), 2000);
    f.compact_with(4000).unwrap();
    run(&mut s, "DELETE FROM t").unwrap();
    f.compact_with(64).unwrap();
    assert_eq!(count(&mut s), 0);
    fill(&mut s, 0, 2000);
    assert!(matches!(run(&mut s, "DELETE FROM t"), Err(Fail::Store(DbError::TooBig))));
}

/// A file that lost its name is not replaced, nor is the one that has the name now; the database goes on in its own.
#[test]
fn moved() {
    let d = Dir::new("moved");
    let (p, q) = (d.at("a.db"), d.at("b.db"));
    let (f, mut s) = made(&p, Flushes::Two);
    fill(&mut s, 0, 1000);
    keep(&mut s, 10);
    std::fs::rename(&p, &q).unwrap();
    assert!(f.compact().is_err());
    assert_eq!(count(&mut s), 10);
    std::fs::write(&p, b"not yours").unwrap();
    assert!(f.compact().is_err());
    assert_eq!(std::fs::read(&p).unwrap(), b"not yours");
    fill(&mut s, 10, 20);
    drop((s, f));
    let f = SqlFile::open(&q, STEPS).unwrap();
    assert_eq!(count(&mut f.session().unwrap()), 20);
    assert_eq!(d.names(), ["a.db", "b.db"]);
}

/// The file behind a link is replaced, not the link.
#[test]
fn a_link() {
    let d = Dir::new("link");
    let (p, l) = (d.at("a.db"), d.at("l.db"));
    let (f, mut s) = made(&p, Flushes::Two);
    fill(&mut s, 0, 1500);
    keep(&mut s, 7);
    drop((s, f));
    std::os::unix::fs::symlink("a.db", &l).unwrap();
    let f = SqlFile::open(&l, STEPS).unwrap();
    let (a, b) = f.compact().unwrap();
    assert!(b < a && l.is_symlink() && !p.is_symlink());
    assert_eq!(std::fs::metadata(&p).unwrap().len(), b);
    assert_eq!(count(&mut f.session().unwrap()), 7);
}

struct Stop<'a>(&'a AtomicBool);

impl Drop for Stop<'_> {
    fn drop(&mut self) {
        self.0.store(true, SeqCst);
    }
}

/// A copy taken while others write and the file grows is one state of the database, and a database.
#[test]
fn backup_to() {
    for k in [Flushes::Two, Flushes::One] {
        let d = Dir::new(&format!("backup{k:?}"));
        let (p, q) = (d.at("a.db"), d.at("b.db"));
        let (f, mut s) = made(&p, k);
        run(&mut s, "CREATE TABLE n (id INT PRIMARY KEY, v INT)").unwrap();
        run(&mut s, "INSERT INTO n VALUES (0, 0), (1, 0)").unwrap();
        std::fs::set_permissions(&p, std::os::unix::fs::PermissionsExt::from_mode(0o640)).unwrap();
        let stop = AtomicBool::new(false);
        std::thread::scope(|sc| {
            // also after a panic here, or the scope would wait for ever
            let _end = Stop(&stop);
            sc.spawn(|| {
                let mut s = f.session().unwrap();
                let mut i = 0;
                while !stop.load(SeqCst) {
                    i += 1;
                    // both at once, and a row that makes the file grow, often
                    s.transact(|t| {
                        t.run(b"UPDATE n SET v = v + 1", &vec![])?;
                        t.run(b"INSERT INTO t VALUES ($1, $2)", &vec![Val::Int(i), Val::Text(vec![b'x'; 900])])
                    })
                    .unwrap();
                }
            });
            for i in 0..8 {
                let c = d.at(&format!("c{i}"));
                f.backup_to(&c).unwrap();
                assert!(matches!(f.backup_to(&c), Err(NotOpened::Exists)));
                assert_eq!(std::os::unix::fs::PermissionsExt::mode(&std::fs::metadata(&c).unwrap().permissions()) & 0o777, 0o640);
                assert_eq!(db_guard::file::head(&c).unwrap(), db_guard::file::head(&p).unwrap());
                let c = SqlFile::open(&c, STEPS).unwrap();
                let mut s = c.session().unwrap();
                let Out::Rows(_, r) = run(&mut s, "SELECT v FROM n").unwrap() else { panic!() };
                let (Val::Int(a), Val::Int(b)) = (&r[0][0], &r[1][0]) else { panic!() };
                assert!(a == b && *a == count(&mut s));
                run(&mut s, "DELETE FROM t WHERE id < 5").unwrap();
            }
        });
        assert!(f.backup_to(&p).is_err() && f.backup_to(&d.at("no/b.db")).is_err());
        f.backup_to(&q).unwrap();
        assert!(!d.names().iter().any(|n| n.contains("unfinished")));
    }
}

/// Four threads write, some lazily, while the file is compacted again and again: what was told to be done is there, once.
#[test]
fn beside_writers() {
    let d = Dir::new("beside");
    let p = d.at("a.db");
    let (f, s) = made(&p, Flushes::One);
    drop(s);
    let stop = AtomicBool::new(false);
    let told: i64 = std::thread::scope(|sc| {
        let _end = Stop(&stop);
        let hs: Vec<_> = (0..4i64)
            .map(|w| {
                let (f, stop) = (&f, &stop);
                sc.spawn(move || {
                    let (mut s, mut n) = (f.session().unwrap(), 0);
                    while !stop.load(SeqCst) {
                        let sql = format!("INSERT INTO t VALUES ({}, '{}')", w * 1_000_000 + n, "y".repeat(300));
                        if w == 0 {
                            s.run_lazy(sql.as_bytes(), &vec![]).unwrap();
                        } else {
                            run(&mut s, &sql).unwrap();
                        }
                        n += 1;
                    }
                    s.sync().unwrap();
                    n
                })
            })
            .collect();
        for _ in 0..15 {
            std::thread::sleep(std::time::Duration::from_millis(20));
            f.compact_with(64).unwrap();
        }
        stop.store(true, SeqCst);
        hs.into_iter().map(|h| h.join().unwrap()).sum()
    });
    assert!(told > 15);
    assert_eq!(count(&mut f.session().unwrap()), told);
    drop(f);
    let f = SqlFile::open(&p, STEPS).unwrap();
    assert_eq!(count(&mut f.session().unwrap()), told);
    assert_eq!(d.names(), ["a.db"]);
}
