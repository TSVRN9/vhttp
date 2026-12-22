//! `db_guard::sql::Sql::reopen`, and what else a reviewer suspected of it.
use db_disk::disk::{Disk, IoError};
use db_guard::sql::{Reopened, Sql};
use db_query::exec::Out;
use db_query::val::Val;
use dbkv::api::Error;
use dbkv::copy::Stop;
use dbkv::session::{self, Fail};
use dbspec::seams::DbError;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::atomic::{AtomicBool, AtomicI64, AtomicU64, Ordering::SeqCst};
use std::sync::{mpsc, Arc, Mutex};
use std::thread;
use std::time::Duration;

#[derive(Default)]
struct Ctl {
    flushes: AtomicU64,
    ms: AtomicU64,
    read_ms: AtomicU64,
    fail: AtomicBool,
    boom: AtomicBool,
    flushing: AtomicBool,
    reads: AtomicU64,
    kept: Mutex<Vec<Arc<Vec<u8>>>>,
}

struct Dev(Vec<Arc<Vec<u8>>>, Arc<Ctl>);

impl Disk for Dev {
    fn read(&self, b: u64) -> Result<Vec<u8>, IoError> {
        self.1.reads.fetch_add(1, SeqCst);
        thread::sleep(Duration::from_micros(self.1.read_ms.load(SeqCst) * 1000));
        Ok(self.0[b as usize].to_vec())
    }
    fn write(&mut self, b: u64, data: &[u8]) -> Result<(), IoError> {
        self.0[b as usize] = Arc::new(data.to_vec());
        Ok(())
    }
    fn flush(&mut self) -> Result<(), IoError> {
        self.1.flushing.store(true, SeqCst);
        thread::sleep(Duration::from_millis(self.1.ms.load(SeqCst)));
        self.1.flushing.store(false, SeqCst);
        assert!(!self.1.boom.load(SeqCst), "boom");
        if self.1.fail.load(SeqCst) {
            return Err(IoError);
        }
        *self.1.kept.lock().unwrap() = self.0.clone();
        self.1.flushes.fetch_add(1, SeqCst);
        Ok(())
    }
    fn blocks(&self) -> u64 {
        self.0.len() as u64
    }
}

fn db(blocks: usize) -> (Sql<Dev>, Arc<Ctl>) {
    let c = Arc::new(Ctl::default());
    let d = Dev(vec![Arc::new(vec![0; 4096]); blocks], c.clone());
    let db = Sql::new(session::Sql::create(d, 100).ok().unwrap());
    assert!(db.session().ok().unwrap().run(b"CREATE TABLE did (id INT PRIMARY KEY, x TEXT)", &vec![]).is_ok());
    (db, c)
}

/// Opens what survived.
fn again(c: &Arc<Ctl>) -> Result<session::Sql<Dev>, ()> {
    let cur = c.kept.lock().unwrap().clone();
    session::Sql::open(Dev(cur, c.clone())).map_err(|_| ())
}

fn say<T>(r: &Result<T, Fail>) -> String {
    match r {
        Ok(_) => "Ok".into(),
        Err(Fail::Sql(_)) => "Sql".into(),
        Err(Fail::Limit) => "Limit".into(),
        Err(Fail::Store(e)) => format!("Store({})", match e { DbError::Io => "Io", DbError::Full => "Full", DbError::Busy => "Busy", _ => "other" }),
        Err(Fail::RolledBack) => "RolledBack".into(),
        Err(Fail::Closed) => "Closed".into(),
        Err(Fail::NoConn) => "NoConn".into(),
    }
}

fn int(o: Out) -> i64 {
    match o {
        Out::Rows(_, r) => match r[0][0] { Val::Int(i) => i, _ => panic!() },
        _ => panic!(),
    }
}

fn count(db: &Sql<Dev>) -> i64 {
    int(db.reader().ok().unwrap().query(b"SELECT COUNT(*) FROM did", &vec![]).ok().unwrap())
}

/// `None`: it hangs.
fn within<R: Send + 'static>(secs: u64, f: impl FnOnce() -> R + Send + 'static) -> Option<R> {
    let (tx, rx) = mpsc::channel();
    thread::spawn(move || tx.send(f()));
    rx.recv_timeout(Duration::from_secs(secs)).ok()
}

/// `run_lazy`: "a crash may take back what this commits until `Sql::sync` or any later `run` that waited has returned".
#[test]
fn sync_after_a_reopen_that_lost_lazy_commits() {
    let (db, c) = db(2000);
    let mut s = db.session().ok().unwrap();
    assert!(s.run_lazy(b"INSERT INTO did VALUES (1, 'x')", &vec![]).is_ok());
    c.fail.store(true, SeqCst);
    let r = db.reopen(|| {
        c.fail.store(false, SeqCst);
        again(&c)
    });
    // the commit is gone, and who calls and who made it hear of it
    assert_eq!(r.ok(), Some(Reopened::Short));
    assert_eq!(say(&s.run(b"INSERT INTO did VALUES (2, 'x')", &vec![])), "Store(Io)");
    assert_eq!(say(&s.run(b"INSERT INTO did VALUES (2, 'x')", &vec![])), "Ok");
    assert_eq!(int(s.run(b"SELECT COUNT(*) FROM did", &vec![]).ok().unwrap()), 1);
    // what was flushed since is there, whoever did that
    assert!(s.run_lazy(b"INSERT INTO did VALUES (3, 'x')", &vec![]).is_ok());
    assert!(db.sync().is_ok());
    c.fail.store(true, SeqCst);
    assert!(db.session().ok().unwrap().run(b"INSERT INTO did VALUES (4, 'x')", &vec![]).is_err());
    c.fail.store(false, SeqCst);
    let turn = db.turn();
    assert_eq!(db.reopen_since(turn, || again(&c)).ok(), Some(Reopened::Short));
    assert_eq!(db.reopen_since(turn, || again(&c)).ok(), Some(Reopened::Before));
    assert_eq!(int(s.run(b"SELECT COUNT(*) FROM did WHERE id < 4", &vec![]).ok().unwrap()), 2);
    assert!(s.run_lazy(b"INSERT INTO did VALUES (5, 'x')", &vec![]).is_ok());
    assert!(s.sync().is_ok());
    assert_eq!(db.reopen(|| again(&c)).ok(), Some(Reopened::Whole));
}

fn panicked_shut() -> (Sql<Dev>, Arc<Ctl>) {
    let (db, c) = db(2000);
    assert!(db.session().ok().unwrap().run_lazy(b"INSERT INTO did VALUES (1, 'x')", &vec![]).is_ok());
    c.boom.store(true, SeqCst);
    let e = db.clone();
    let d = c.clone();
    assert!(catch_unwind(AssertUnwindSafe(|| e.reopen(|| again(&d)).is_ok())).is_err());
    c.boom.store(false, SeqCst);
    (db, c)
}

#[test]
fn panic_in_shut_then_run() {
    let (db, _c) = panicked_shut();
    let r = within(5, move || say(&db.session().and_then(|mut s| s.run(b"SELECT 1", &vec![]))));
    assert!(r.is_some(), "run never returns");
}

#[test]
fn panic_in_shut_then_reader() {
    let (db, _c) = panicked_shut();
    assert!(within(5, move || db.reader().is_ok()).is_some(), "reader never returns");
}

#[test]
fn panic_in_shut_then_sync() {
    let (db, _c) = panicked_shut();
    assert!(within(5, move || db.sync().is_ok()).is_some(), "sync never returns");
}

#[test]
fn panic_in_shut_then_reopen() {
    let (db, c) = panicked_shut();
    assert!(within(5, move || db.reopen(|| again(&c)).is_ok()).is_some(), "reopen never returns");
}

#[test]
fn panic_in_shut_then_drop() {
    let (db, _c) = panicked_shut();
    assert!(within(5, move || drop(db)).is_some(), "drop never returns");
}

/// `open` panics: all is `Closed`, and it can be tried again.
#[test]
fn panic_in_open() {
    let (db, c) = db(2000);
    let mut s = db.session().ok().unwrap();
    assert!(catch_unwind(AssertUnwindSafe(|| db.reopen(|| -> Result<_, ()> { panic!("open") }).is_ok())).is_err());
    assert_eq!(say(&s.run(b"SELECT 1", &vec![])), "Closed");
    assert!(db.reopen(|| again(&c)).is_ok());
    assert_eq!(say(&s.run(b"SELECT COUNT(*) FROM did", &vec![])), "Ok");
}

/// A session that moves in while the next `reopen` is under way: its BEGIN is answered by the newest database, no `reopen` comes after it, and yet its transaction is said to be gone.
#[test]
fn begin_during_a_second_reopen() {
    let (db, c) = db(2000);
    let mut s = db.session().ok().unwrap();
    assert!(db.reopen(|| again(&c)).is_ok());
    let inside = AtomicBool::new(false);
    let (b, i) = thread::scope(|t| {
        // something to flush, so that `shut` takes a while
        assert!(db.session().ok().unwrap().run_lazy(b"INSERT INTO did VALUES (1, 'x')", &vec![]).is_ok());
        c.ms.store(300, SeqCst);
        let h = t.spawn(|| assert!(db.reopen(|| { inside.store(true, SeqCst); again(&c) }).is_ok()));
        while !c.flushing.load(SeqCst) { thread::yield_now(); }
        assert!(!inside.load(SeqCst));
        let b = say(&s.run(b"BEGIN", &vec![]));
        h.join().unwrap();
        (b, say(&s.run(b"INSERT INTO did VALUES (2, 'x')", &vec![])))
    });
    assert_eq!((b.as_str(), i.as_str()), ("Ok", "Ok"));
}

/// How many lazy commits fit before one has to flush the log itself; it fails then.
fn until_full(c: &Ctl, db: &Sql<Dev>, most: i64) -> i64 {
    let mut s = db.session().ok().unwrap();
    c.fail.store(true, SeqCst);
    for i in 0..most {
        let r = s.run_lazy(b"INSERT INTO did VALUES ($1, 'x')", &vec![Val::Int(i)]);
        if r.is_err() {
            assert_eq!(say(&r), "Store(Io)");
            return i;
        }
    }
    most
}

/// `Fail::Store(Io)`: "whether the transaction survived is seen then"; `Closed`: nothing was done. The commit's own flush of a full log fails.
#[test]
fn io_in_the_statement_is_told_as_io() {
    let (one, c) = db(3000);
    let n = until_full(&c, &one, 100_000);
    let (db, c) = db(3000);
    assert_eq!(until_full(&c, &db, n), n);
    let r = say(&db.session().ok().unwrap().run(b"INSERT INTO did VALUES (1000000, 'x')", &vec![]));
    let s = say(&db.sync());
    println!("after {n} lazy commits: run {r}, sync {s}");
    assert_eq!((r.as_str(), s.as_str()), ("Store(Io)", "Store(Io)"));
}

/// A flush that fails is not a full database.
#[test]
fn backup_when_the_flush_fails() {
    let (db, c) = db(2000);
    assert!(db.session().ok().unwrap().run_lazy(b"INSERT INTO did VALUES (1, 'x')", &vec![]).is_ok());
    c.fail.store(true, SeqCst);
    let to = Dev(vec![Arc::new(vec![0; 4096]); 2000], Arc::new(Ctl::default()));
    assert!(!matches!(db.backup(to, 100, 10), Err(Stop::Source(Error::Full))), "told as Full");
}

/// `check`: "`None`: the device failed before".
#[test]
fn check_during_a_reopen() {
    let (db, c) = db(3000);
    {
        let mut s = db.session().ok().unwrap();
        for i in 0..300 {
            assert!(s.run_lazy(b"INSERT INTO did VALUES ($1, $2)", &vec![Val::Int(i), Val::Text(vec![b'a'; 1500])]).is_ok());
        }
        db.sync().ok().unwrap();
    }
    assert!(db.reopen(|| again(&c)).is_ok());
    c.read_ms.store(1, SeqCst);
    let was = c.reads.load(SeqCst);
    let r = thread::scope(|t| {
        let h = t.spawn(|| db.check().is_some());
        while c.reads.load(SeqCst) < was + 5 { thread::yield_now(); }
        assert!(db.reopen(|| again(&c)).is_ok());
        h.join().unwrap()
    });
    assert!(r, "no device failed, and check says so");
}

/// threads.md: a statement in an open transaction does not wait, since it sees what its BEGIN saw. BEGIN was `run`, so all that is on the drive.
#[test]
fn a_transaction_waits_for_others_commits() {
    let mut n = vec![];
    for late in [false, true] {
        let (db, c) = db(3000);
        let (mut a, mut b) = (db.session().ok().unwrap(), db.session().ok().unwrap());
        if late {
            assert!(a.run_lazy(b"INSERT INTO did VALUES (-1, 'x')", &vec![]).is_ok());
        }
        assert!(b.run(b"BEGIN", &vec![]).is_ok());
        let was = c.flushes.load(SeqCst);
        for i in 0..20 {
            assert!(a.run_lazy(b"INSERT INTO did VALUES ($1, 'x')", &vec![Val::Int(i)]).is_ok());
            assert!(b.run(b"SELECT COUNT(*) FROM did", &vec![]).is_ok());
        }
        n.push(c.flushes.load(SeqCst) - was);
    }
    println!("flushes for 20 SELECTs in a transaction: {} if nothing was late at its BEGIN, {} if something was", n[0], n[1]);
    assert_eq!(n[0], n[1]);
}

/// Several `reopen`s at once, a flush that fails now and then, readers and `sync`: what `run` said is there, once.
#[test]
fn many_reopens_at_once() {
    for seed in 0..6 {
        let (db, c) = db(3000);
        c.ms.store(1, SeqCst);
        let (stop, open) = (AtomicBool::new(false), AtomicI64::new(0));
        let ids = AtomicI64::new(0);
        let all: Vec<i64> = thread::scope(|t| {
            let hs: Vec<_> = (0..4).map(|_| db.session().ok().unwrap()).collect::<Vec<_>>().into_iter().map(|mut s| t.spawn(|| {
                let mut mine = vec![];
                while !stop.load(SeqCst) {
                    let i = ids.fetch_add(1, SeqCst);
                    if s.run(b"INSERT INTO did VALUES ($1, 'x')", &vec![Val::Int(i)]).is_ok() {
                        mine.push(i);
                    }
                    if let Ok(r) = db.reader() {
                        if let Ok(o) = r.query(b"SELECT COUNT(*) FROM did", &vec![]) {
                            assert!(int(o) >= mine.len() as i64);
                        }
                    }
                    let _ = db.sync();
                    if i % 7 == 0 { s = match db.session() { Ok(s) => s, Err(_) => s }; }
                }
                mine
            })).collect();
            let rs: Vec<_> = (0..3).map(|w| { let (db, c, open) = (&db, &c, &open); t.spawn(move || for n in 0..25 {
                thread::sleep(Duration::from_millis(5 + w * 3));
                if (n + w + seed) % 5 == 0 { c.fail.store(true, SeqCst); }
                let _ = db.reopen(|| {
                    assert_eq!(open.fetch_add(1, SeqCst), 0);
                    c.fail.store(false, SeqCst);
                    let r = if n % 6 == 5 { Err(()) } else { again(c) };
                    open.fetch_sub(1, SeqCst);
                    r
                });
            }) }).collect();
            rs.into_iter().for_each(|h| h.join().unwrap());
            c.fail.store(false, SeqCst);
            assert!(db.reopen(|| again(&c)).is_ok());
            stop.store(true, SeqCst);
            hs.into_iter().flat_map(|h| h.join().unwrap()).collect()
        });
        let r = db.reader().ok().unwrap();
        for i in &all {
            assert_eq!(int(r.query(b"SELECT COUNT(*) FROM did WHERE id = $1", &vec![Val::Int(*i)]).ok().unwrap()), 1, "{i} lost");
        }
        println!("{} told, {} there", all.len(), count(&db));
    }
}
