//! `db_guard::file`: a database whose file grows while threads use it, and what is refused.
use db_guard::file::{Flushes, Growth, NotOpened, Session, Size, SqlFile};
use db_query::exec::Out;
use db_query::val::Val;
use dbkv::session::Fail;
use dbspec::seams::DbError;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering::SeqCst};
use std::thread;

#[path = "../examples/accounts.rs"]
mod accounts;

struct Dir(PathBuf);

impl Dir {
    fn new(name: &str) -> Dir {
        let d = std::env::temp_dir().join(format!("db-guard-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir(&d).unwrap();
        Dir(d)
    }
    fn at(&self, f: &str) -> PathBuf {
        self.0.join(f)
    }
}

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

const SMALL: Size = Size { log: 64, pages: 60 };
const SLOW: Growth = Growth { step: 40, most: u64::MAX };

fn count(s: &mut Session) -> i64 {
    match s.run(b"SELECT COUNT(*) FROM t", &vec![]) {
        Ok(Out::Rows(_, r)) => match r[0][0] { Val::Int(i) => i, _ => panic!() },
        _ => panic!(),
    }
}

fn put(s: &mut Session, i: i64) -> Result<Out, Fail> {
    s.run(b"INSERT INTO t VALUES ($1, $2)", &vec![Val::Int(i), Val::Text(vec![b'x'; 5000])])
}

/// Four threads fill it many times over. Nobody sees `Full` but in a transaction, and nothing is lost or done twice.
#[test]
fn grows_under_everybody() {
    grows(Flushes::Two);
    grows(Flushes::One);
}

fn grows(k: Flushes) {
    let dir = Dir::new(&format!("grows-{k:?}"));
    let p = dir.at("a.db");
    let db = SqlFile::open_or_create_as(&p, SMALL, SLOW, k).unwrap();
    db.session().ok().unwrap().run(b"CREATE TABLE t (id INT PRIMARY KEY, x TEXT)", &vec![]).ok().unwrap();
    let was = std::fs::metadata(&p).unwrap().len();
    let gone = AtomicU64::new(0);
    thread::scope(|t| {
        for w in 0..4i64 {
            let (db, gone) = (&db, &gone);
            t.spawn(move || {
                let mut s = db.session().ok().unwrap();
                for i in 0..60 {
                    let id = w * 1000 + i * 2;
                    if w % 2 == 0 {
                        assert!(put(&mut s, id).is_ok() && put(&mut s, id + 1).is_ok());
                        continue;
                    }
                    loop {
                        let r = s.run(b"BEGIN", &vec![]).and_then(|_| put(&mut s, id)).and_then(|_| put(&mut s, id + 1)).and_then(|_| s.run(b"COMMIT", &vec![]));
                        match r {
                            Ok(_) => break,
                            Err(Fail::Store(DbError::Full | DbError::Conflict)) => {}
                            // a COMMIT that says so has ended it, and then there is none to roll back
                            Err(Fail::RolledBack) => drop(s.run(b"ROLLBACK", &vec![])),
                            Err(_) => panic!(),
                        }
                        gone.fetch_add(1, SeqCst);
                    }
                }
            });
        }
    });
    println!("{} times opened again, {} transactions run again, {was} bytes, then {}", db.turn(), gone.load(SeqCst), std::fs::metadata(&p).unwrap().len());
    assert!(db.turn() > 2);
    assert_eq!(count(&mut db.session().ok().unwrap()), 480);
    drop(db);
    let db = SqlFile::open(&p, SLOW).unwrap();
    assert_eq!(count(&mut db.session().ok().unwrap()), 480);
    assert!(db.check().is_some_and(|(bad, _)| bad.is_empty()));
}

/// It stops at `most`, says `Full` then, and is of use still.
#[test]
fn as_long_as_it_may_be() {
    let dir = Dir::new("most");
    let p = dir.at("a.db");
    let db = SqlFile::create(&p, SMALL, SLOW).unwrap();
    let most = std::fs::metadata(&p).unwrap().len() / 4096 + 70;
    drop(db);
    let db = SqlFile::open(&p, Growth { step: 40, most }).unwrap();
    let mut s = db.session().ok().unwrap();
    s.run(b"CREATE TABLE t (id INT PRIMARY KEY, x TEXT)", &vec![]).ok().unwrap();
    let mut n = 0;
    while put(&mut s, n).is_ok() {
        n += 1;
        assert!(n < 10_000);
    }
    assert!(matches!(put(&mut s, n), Err(Fail::Store(DbError::Full))));
    assert_eq!(std::fs::metadata(&p).unwrap().len() / 4096, most);
    assert_eq!(count(&mut s), n);
    // each page that is freed takes a block of the log, which has 64 here
    assert!(matches!(s.run(b"DELETE FROM t WHERE id < 50", &vec![]), Err(Fail::Store(DbError::TooBig))));
    assert!(s.run(b"DELETE FROM t WHERE id < 20", &vec![]).is_ok());
    assert!(put(&mut s, n).is_ok());
}

#[test]
fn refusals() {
    let dir = Dir::new("refusals");
    let p = dir.at("a.db");
    assert!(matches!(SqlFile::open(&p, SLOW), Err(NotOpened::File(_))));
    assert!(matches!(SqlFile::create(&p, Size { log: 1, pages: 9 }, SLOW), Err(NotOpened::Size)));
    let db = SqlFile::create(&p, SMALL, SLOW).unwrap();
    assert!(matches!(SqlFile::create(&p, SMALL, SLOW), Err(NotOpened::Exists)));
    assert!(matches!(SqlFile::open(&p, SLOW), Err(NotOpened::InUse)));
    let s = db.session().ok().unwrap();
    drop(db);
    assert!(matches!(SqlFile::open(&p, SLOW), Err(NotOpened::InUse)));
    drop(s);
    assert!(SqlFile::open(&p, SLOW).is_ok());
    let text = dir.at("text");
    for t in [&b""[..], &[b'a'; 5000]] {
        std::fs::write(&text, t).unwrap();
        assert!(matches!(SqlFile::open_or_create(&text, SMALL, SLOW), Err(NotOpened::Refused(_))));
        assert_eq!(std::fs::read(&text).unwrap(), t);
    }
    let kv = dir.at("kv");
    drop(dbkv::api::Database::create(db_disk_file::FileDisk::create(&kv, 400).unwrap(), 64).ok().unwrap());
    assert!(matches!(SqlFile::open(&kv, SLOW), Err(NotOpened::Pairs)));
    // what a creation that was cut short left is no hindrance
    std::fs::write(dir.at("b.db-unfinished"), b"half").unwrap();
    assert!(SqlFile::create(&dir.at("b.db"), SMALL, SLOW).is_ok());
    assert!(!dir.at("b.db-unfinished").exists());
}

/// The name goes to another file while the database is open. That one is left alone, and the database goes on, and grows, where it is.
#[test]
fn another_file_has_the_name() {
    let dir = Dir::new("moved");
    let (p, q) = (dir.at("a.db"), dir.at("b.db"));
    let db = SqlFile::create(&p, SMALL, SLOW).unwrap();
    let mut s = db.session().ok().unwrap();
    s.run(b"CREATE TABLE t (id INT PRIMARY KEY, x TEXT)", &vec![]).ok().unwrap();
    std::fs::rename(&p, &q).unwrap();
    drop(SqlFile::create(&p, SMALL, SLOW).unwrap());
    let was = std::fs::read(&p).unwrap();
    let mut n = 0;
    while db.turn() < 3 {
        assert!(put(&mut s, n).is_ok());
        n += 1;
    }
    assert!(db.again(db.turn()).is_ok());
    assert!(std::fs::read(&p).unwrap() == was);
    assert!(matches!(SqlFile::open(&q, SLOW), Err(NotOpened::InUse)));
    drop((s, db));
    let db = SqlFile::open(&q, SLOW).unwrap();
    assert_eq!(count(&mut db.session().ok().unwrap()), n);
}

#[test]
fn the_example() {
    let dir = Dir::new("example");
    accounts::run(&dir.at("a.db")).unwrap();
}
