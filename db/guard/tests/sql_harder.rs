//! After review of `db_guard::sql` (`firm`, `owes`), on a device in memory that keeps what was flushed.
use db_disk::disk::{Disk, IoError};
use db_guard::file::{Growth, Size, SqlFile};
use db_guard::sql::{Reopened, Session, Sql};
use db_query::exec::Out;
use db_query::val::Val;
use dbkv::session::{self, Fail};
use dbspec::seams::DbError;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::SeqCst};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Duration;

#[derive(Default)]
struct Ctl {
    flushes: AtomicU64,
    us: AtomicU64,
    fail: AtomicBool,
    kept: Mutex<Vec<Arc<Vec<u8>>>>,
}
struct Dev(Vec<Arc<Vec<u8>>>, Arc<Ctl>);
impl Disk for Dev {
    fn read(&self, b: u64) -> Result<Vec<u8>, IoError> {
        Ok(self.0[b as usize].to_vec())
    }
    fn write(&mut self, b: u64, data: &[u8]) -> Result<(), IoError> {
        self.0[b as usize] = Arc::new(data.to_vec());
        Ok(())
    }
    fn flush(&mut self) -> Result<(), IoError> {
        thread::sleep(Duration::from_micros(self.1.us.load(SeqCst)));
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
    let mut s = db.session().ok().unwrap();
    assert!(s.run(b"CREATE TABLE c (id INT PRIMARY KEY, n INT)", &vec![]).is_ok());
    assert!(s.run(b"INSERT INTO c VALUES (0, 0), (1, 0), (2, 0), (3, 0)", &vec![]).is_ok());
    (db, c)
}
fn again(c: &Arc<Ctl>) -> Result<session::Sql<Dev>, ()> {
    let cur = c.kept.lock().unwrap().clone();
    session::Sql::open(Dev(cur, c.clone())).map_err(|_| ())
}
fn ints(o: &Out) -> Vec<i64> {
    match o {
        Out::Rows(_, r) => r.iter().map(|r| match r[0] { Val::Int(i) => i, _ => panic!() }).collect(),
        _ => panic!(),
    }
}
/// The counters that a crash now would leave.
fn left(c: &Arc<Ctl>) -> Vec<i64> {
    let cur = c.kept.lock().unwrap().clone();
    let mut q = session::Sql::open(Dev(cur, Arc::new(Ctl::default()))).ok().unwrap();
    let k = q.connect();
    ints(&q.run(k, b"SELECT n FROM c ORDER BY id", &vec![]).ok().unwrap())
}

/// Counters that only rise, raised lazily and not, in transactions begun by `run` and by `run_lazy`, with errors and `reopen`s between. What an `Ok` of `run` showed, a crash right after it leaves; what a COMMIT by `run` did, too.
#[test]
fn what_run_said_stays() {
    let (mut seen, mut commits, mut intx) = (0u64, 0u64, 0u64);
    for seed in 0..6u64 {
        let (db, c) = db(3000);
        c.us.store(seed * 150, SeqCst);
        let stop = AtomicBool::new(false);
        let r: Vec<_> = thread::scope(|t| {
            let hs: Vec<_> = (0..4u64).map(|w| {
                let (db, c) = (&db, &c);
                t.spawn(move || {
                    let mut x = seed * 7919 + w * 104729 + 1;
                    let mut rnd = |n: u64| { x ^= x << 13; x ^= x >> 7; x ^= x << 17; x % n };
                    let mut s: Session<Dev> = db.session().ok().unwrap();
                    let (mut seen, mut commits, mut intx) = (0, 0, 0);
                    for _ in 0..120 {
                        let tx = rnd(3) > 0;
                        let mut mine = 0;
                        let mut go = |s: &mut Session<Dev>, q: &str, lazy: bool| if lazy { s.run_lazy(q.as_bytes(), &vec![]) } else { s.run(q.as_bytes(), &vec![]) };
                        if tx && go(&mut s, "BEGIN", rnd(2) == 0).is_err() { let _ = go(&mut s, "ROLLBACK", false); continue; }
                        let mut dead = false;
                        for _ in 0..1 + rnd(5) {
                            let lazy = rnd(3) == 0;
                            let r = match rnd(5) {
                                0 => { let r = go(&mut s, &format!("UPDATE c SET n = n + 1 WHERE id = {w}"), lazy); if r.is_ok() { mine += 1; } r }
                                1 => go(&mut s, "INSERT INTO c VALUES (0, 0)", lazy),
                                2 => go(&mut s, "SELECT nothing", lazy),
                                _ => {
                                    let r = go(&mut s, "SELECT n FROM c ORDER BY id", lazy);
                                    if let (Ok(o), false) = (&r, lazy) {
                                        let (mut v, l) = (ints(o), left(c));
                                        if tx { v[w as usize] -= mine; intx += 1; }
                                        assert!(v.iter().zip(&l).all(|(v, l)| v <= l), "told {v:?}, a crash leaves {l:?}, in a transaction: {tx}");
                                        seen += 1;
                                    }
                                    r
                                }
                            };
                            if matches!(r, Err(Fail::RolledBack | Fail::Store(_) | Fail::Closed)) { dead = true; break; }
                        }
                        if tx {
                            let lazy = rnd(2) == 0;
                            if go(&mut s, if dead { "ROLLBACK" } else { "COMMIT" }, lazy).is_ok() && !lazy && !dead { commits += 1; }
                            let _ = go(&mut s, "ROLLBACK", true);
                        }
                    }
                    (seen, commits, intx)
                })
            }).collect();
            t.spawn(|| while !stop.load(SeqCst) { thread::sleep(Duration::from_millis(7)); assert_eq!(db.reopen(|| again(&c)).ok(), Some(Reopened::Whole)); });
            let r = hs.into_iter().map(|h| h.join()).collect();
            stop.store(true, SeqCst);
            r
        });
        for r in r { let r = r.unwrap(); seen += r.0; commits += r.1; intx += r.2; }
    }
    println!("{seen} answers looked at, {intx} in a transaction, {commits} commits");
}

/// "in a firm transaction only a COMMIT may have to wait".
#[test]
fn rollback_of_a_firm_transaction_waits() {
    let (db, c) = db(3000);
    let (mut a, mut b) = (db.session().ok().unwrap(), db.session().ok().unwrap());
    assert!(b.run(b"BEGIN", &vec![]).is_ok());
    assert!(a.run_lazy(b"UPDATE c SET n = 1 WHERE id = 1", &vec![]).is_ok());
    let was = c.flushes.load(SeqCst);
    assert!(b.run(b"SELECT n FROM c", &vec![]).is_ok());
    assert_eq!(c.flushes.load(SeqCst), was);
    assert!(b.run(b"ROLLBACK", &vec![]).is_ok());
    assert_eq!(c.flushes.load(SeqCst), was, "a ROLLBACK flushed what somebody else did");
}

/// README: "the sessions that did it get one `Io`". This one did nothing, and saw nothing that is gone.
#[test]
fn io_for_who_lost_nothing() {
    let (db, c) = db(3000);
    let mut s = db.session().ok().unwrap();
    assert!(s.run_lazy(b"SELECT n FROM c", &vec![]).is_ok());
    c.fail.store(true, SeqCst);
    assert!(db.session().ok().unwrap().run(b"UPDATE c SET n = 1 WHERE id = 1", &vec![]).is_err());
    c.fail.store(false, SeqCst);
    assert!(db.reopen(|| again(&c)).is_ok());
    assert!(!matches!(s.run(b"SELECT n FROM c", &vec![]), Err(Fail::Store(DbError::Io))));
}

/// `set_cache` lasts "until `reopen`"; a program with a `SqlFile` calls none, and the file grows.
#[test]
fn the_cache_after_a_growth() {
    let p = std::env::temp_dir().join(format!("harder-cache-{}", std::process::id()));
    let _ = std::fs::remove_file(&p);
    let db = SqlFile::create(&p, Size { log: 256, pages: 12000 }, Growth { step: 256, most: u64::MAX }).unwrap();
    let mut s = db.session().ok().unwrap();
    assert!(s.run(b"CREATE TABLE t (id INT PRIMARY KEY, x TEXT)", &vec![]).is_ok());
    let mut n = 0;
    let mut put = |s: &mut db_guard::file::Session| { n += 1; assert!(s.run_lazy(b"INSERT INTO t VALUES ($1, $2)", &vec![Val::Int(n), Val::Text(vec![b'x'; 3000])]).is_ok()); };
    for _ in 0..5000 { put(&mut s); }
    db.set_cache(20000);
    let reads = || std::fs::read_to_string("/proc/thread-self/io").unwrap().lines().find_map(|l| l.strip_prefix("syscr: ")?.parse::<u64>().ok()).unwrap();
    let scan = || {
        let r = db.reader().ok().unwrap();
        let q = || assert!(r.query(b"SELECT SUM(LENGTH(x)) FROM t WHERE id <= 5000", &vec![]).is_ok());
        q();
        let was = reads();
        q();
        reads() - was
    };
    let before = scan();
    let t = db.turn();
    while db.turn() == t { put(&mut s); }
    let after = scan();
    println!("reads of the file for a second scan: {before} before the growth, {after} after it");
    let _ = std::fs::remove_file(&p);
    assert!(after <= before + 100);
}
