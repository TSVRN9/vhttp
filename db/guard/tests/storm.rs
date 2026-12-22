//! Everything at once on `db_guard::sql`: whoever is told anything finds it on the drive. By a reviewer.
use db_disk::disk::{Disk, IoError};
use db_guard::sql::{Reader, Session, Sql};
use db_query::exec::Out;
use db_query::val::{Val, Value};
use dbkv::session::{self, Fail};
use std::sync::atomic::{AtomicBool, AtomicI64, AtomicU64, Ordering::SeqCst};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

struct Ctl {
    flushes: AtomicU64,
    ms: AtomicU64,
    fail: AtomicBool,
    boom: AtomicBool,
    boom_write: AtomicBool,
    flushing: AtomicBool,
    kept: Mutex<Vec<Arc<Vec<u8>>>>,
    gone: AtomicBool,
}

struct Slow {
    cur: Vec<Arc<Vec<u8>>>,
    c: Arc<Ctl>,
}

impl Drop for Slow {
    fn drop(&mut self) {
        self.c.gone.store(true, SeqCst);
    }
}

fn slow(cur: Vec<Arc<Vec<u8>>>) -> (Slow, Arc<Ctl>) {
    let c = Arc::new(Ctl {
        flushes: AtomicU64::new(0),
        ms: AtomicU64::new(0),
        fail: AtomicBool::new(false),
        boom: AtomicBool::new(false),
        boom_write: AtomicBool::new(false),
        flushing: AtomicBool::new(false),
        kept: Mutex::new(cur.clone()),
        gone: AtomicBool::new(false),
    });
    (Slow { cur, c: c.clone() }, c)
}

fn new(blocks: usize) -> (Slow, Arc<Ctl>) {
    slow(vec![Arc::new(vec![0; 4096]); blocks])
}

impl Disk for Slow {
    fn read(&self, b: u64) -> Result<Vec<u8>, IoError> {
        Ok(self.cur[b as usize].to_vec())
    }
    fn write(&mut self, b: u64, data: &[u8]) -> Result<(), IoError> {
        assert!(!self.c.boom_write.load(SeqCst), "boom");
        self.cur[b as usize] = Arc::new(data.to_vec());
        Ok(())
    }
    fn flush(&mut self) -> Result<(), IoError> {
        self.c.flushing.store(true, SeqCst);
        let ms = self.c.ms.load(SeqCst);
        if ms > 0 {
            thread::sleep(Duration::from_millis(ms));
        }
        self.c.flushing.store(false, SeqCst);
        assert!(!self.c.boom.load(SeqCst), "boom");
        if self.c.fail.load(SeqCst) {
            return Err(IoError);
        }
        *self.c.kept.lock().unwrap() = self.cur.clone();
        self.c.flushes.fetch_add(1, SeqCst);
        Ok(())
    }
    fn blocks(&self) -> u64 {
        self.cur.len() as u64
    }
}

/// How many rows are there after a power failure now, if all that was not flushed is lost.
fn kept(c: &Ctl) -> i64 {
    let mut d = session::Sql::open(slow(c.kept.lock().unwrap().clone()).0).ok().unwrap();
    let k = d.connect();
    int(d.run(k, b"SELECT COUNT(*) FROM did", &vec![]).ok().unwrap())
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

fn run<D: Disk>(s: &mut Session<D>, q: &str) -> Out {
    s.run(q.as_bytes(), &vec![]).unwrap_or_else(|_| panic!("{q}"))
}

fn ask<D: Disk>(r: &Reader<D>) -> i64 {
    int(r.query(b"SELECT COUNT(*) FROM did", &vec![]).ok().unwrap())
}

fn db(blocks: usize) -> (Sql<Slow>, Arc<Ctl>) {
    let (d, c) = new(blocks);
    let db = Sql::new(session::Sql::create(d, 100).ok().unwrap());
    run(&mut db.session().ok().unwrap(), "CREATE TABLE did (id INT PRIMARY KEY, x TEXT)");
    (db, c)
}

/// A lazy commit that its session was told of is in every reader made after that, also if a flight that left before it lands meanwhile.
#[test]
fn a_reader_has_the_lazy_ones() {
    let (db, c) = db(4000);
    c.ms.store(1, SeqCst);
    let stop = AtomicBool::new(false);
    thread::scope(|t| {
        t.spawn(|| {
            let mut s = db.session().ok().unwrap();
            let mut n = -1;
            while !stop.load(SeqCst) {
                assert!(s.run(b"INSERT INTO did VALUES ($1, 'x')", &vec![Val::Int(n)]).is_ok());
                n -= 1;
            }
        });
        let mut s = db.session().ok().unwrap();
        for i in 1..400 {
            drop(db.reader());
            assert!(s.run_lazy(b"INSERT INTO did VALUES ($1, 'x')", &vec![Val::Int(i)]).is_ok());
            let r = db.reader().ok().unwrap();
            assert_eq!(int(r.query(b"SELECT COUNT(*) FROM did WHERE id > 0", &vec![]).ok().unwrap()), i);
        }
        stop.store(true, SeqCst);
    });
}

const COUNT: &str = "SELECT COUNT(*) FROM did";

/// `Session::run`: "It returns when all that its answer rests on is on the drive, its own commit and those it saw."
#[test]
fn a_run_after_a_lazy_begin() {
    let (db, c) = db(2000);
    let (mut a, mut b) = (db.session().ok().unwrap(), db.session().ok().unwrap());
    assert!(a.run_lazy(b"INSERT INTO did VALUES (1, 'x')", &vec![]).is_ok());
    assert!(b.run_lazy(b"BEGIN", &vec![]).is_ok());
    let saw = int(run(&mut b, COUNT));
    let there = kept(&c);
    println!("run answered {saw}, a power failure leaves {there}");
    assert!(there >= saw, "run answered {saw}, a power failure leaves {there}");
}

/// The panic is the copy's device's, the source has no part in it.
#[test]
fn a_copy_that_panics_leaves_the_source() {
    let (db, _c) = db(2000);
    let (d, bad) = new(2000);
    let e = db.clone();
    let h = thread::spawn(move || {
        bad.boom_write.store(true, SeqCst);
        let _ = e.backup(d, 100, 10);
    });
    assert!(h.join().is_err());
    let ok = db.session().is_ok();
    println!("source usable after the copy's panic: {ok}");
    assert!(ok);
}

/// Handles outlive the last `Sql`, and the last of them closes the device, with what was lazy on it.
#[test]
fn the_last_handle_closes() {
    for last in 0..3 {
        let (db, c) = db(2000);
        let mut s = db.session().ok().unwrap();
        let r = db.reader().ok().unwrap();
        assert!(s.run_lazy(b"INSERT INTO did VALUES (1, 'x')", &vec![]).is_ok());
        assert!(s.run_lazy(b"BEGIN", &vec![]).is_ok());
        assert!(s.run_lazy(b"INSERT INTO did VALUES (2, 'x')", &vec![]).is_ok());
        c.ms.store(5, SeqCst);
        thread::scope(|t| match last {
            0 => {
                t.spawn(|| drop(db));
                t.spawn(|| drop(s));
                t.spawn(|| drop(r));
            }
            1 => {
                drop(db);
                drop(r);
                drop(s);
            }
            _ => {
                drop(s);
                drop(db);
                assert_eq!(ask(&r), 0);
                drop(r);
            }
        });
        assert!(c.gone.load(SeqCst), "{last}");
        assert_eq!(kept(&c), 1);
    }
}

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) % n
    }
}

/// Everything at once, and whoever is told anything finds it on the drive. `end`: 0 all goes well, 1 a flush fails, 2 one panics, 3 a write panics.
fn storm(seed: u64, end: u64) -> (i64, u64) {
    let (db, c) = db(4000);
    {
        let mut s = db.session().ok().unwrap();
        for i in 0..40 {
            assert!(s.run_lazy(b"INSERT INTO did VALUES ($1, $2)", &vec![Val::Int(-1 - i), Val::Text(vec![b'a'; 1500])]).is_ok());
        }
        db.sync().ok().unwrap();
    }
    c.ms.store(seed % 3, SeqCst);
    let id = AtomicI64::new(0);
    let broken = AtomicBool::new(false);
    let checks = AtomicU64::new(0);
    let done = thread::scope(|t| {
        let mut hs = vec![];
        for w in 0..7u64 {
            let (db, c, id, checks, broken) = (db.clone(), c.clone(), &id, &checks, &broken);
            hs.push(t.spawn(move || {
                let mut r = Rng(seed * 1000 + w * 77 + 12345);
                let mut own = None::<Session<Slow>>;
                let told = |n: i64| {
                    checks.fetch_add(1, SeqCst);
                    let k = kept(&c);
                    assert!(k >= n, "TOLD {n}, kept {k}");
                };
                for _ in 0..60 {
                    if own.is_none() {
                        own = db.session().ok();
                    }
                    let Some(s) = own.as_mut() else { break };
                    let ins = vec![Val::Int(id.fetch_add(1, SeqCst)), Val::Text(vec![b'b'; r.below(900) as usize])];
                    match r.below(12) {
                        0..=2 => {
                            if s.run(b"INSERT INTO did VALUES ($1, $2)", &ins).is_ok() {
                                let n = s.run(COUNT.as_bytes(), &vec![]).map(int);
                                if let Ok(n) = n { told(n) }
                            }
                        }
                        3 => drop(s.run_lazy(b"INSERT INTO did VALUES ($1, $2)", &ins)),
                        4 => {
                            if let Ok(o) = s.run(COUNT.as_bytes(), &vec![]) { told(int(o)) }
                        }
                        5 | 6 => {
                            if let Ok(q) = db.reader() {
                                if let Ok(o) = q.query(COUNT.as_bytes(), &vec![]) { told(int(o)) }
                                let _ = q.query(b"SELECT COUNT(*) FROM did WHERE x = 'q'", &vec![]);
                            }
                        }
                        7 => {
                            db.set_cache(1 + r.below(40) as usize);
                            db.check();
                        }
                        8 => {
                            let _ = s.run(b"BEGIN", &vec![]);
                            let _ = s.run(b"INSERT INTO did VALUES ($1, $2)", &ins);
                            let n = s.run(COUNT.as_bytes(), &vec![]).map(int);
                            if s.run(b"COMMIT", &vec![]).is_ok() {
                                if let Ok(n) = n { told(n) }
                            }
                        }
                        9 => {
                            let _ = s.run(b"BEGIN", &vec![]);
                            let _ = s.run(b"DELETE FROM did", &vec![]);
                            own = None;
                        }
                        10 => {
                            let _ = s.run_lazy(b"INSERT INTO did VALUES ($1, $2)", &ins);
                            if let (Ok(o), Ok(())) = (s.run_lazy(COUNT.as_bytes(), &vec![]), db.sync()) { told(int(o)) }
                        }
                        _ => {
                            if w == 0 && r.below(3) == 0 {
                                broken.store(true, SeqCst);
                                match end {
                                    1 => c.fail.store(true, SeqCst),
                                    2 => c.boom.store(true, SeqCst),
                                    3 => c.boom_write.store(true, SeqCst),
                                    _ => {}
                                }
                            }
                        }
                    }
                }
            }));
        }
        let mut msgs = vec![];
        for h in hs {
            if let Err(e) = h.join() {
                let m = e.downcast_ref::<String>().cloned().or(e.downcast_ref::<&str>().map(|s| s.to_string())).unwrap_or_default();
                assert!(m.contains("boom"), "{m}");
                msgs.push(m);
            }
        }
        assert!(msgs.len() <= 1, "{msgs:?}");
        checks.load(SeqCst) as i64
    });
    drop(db);
    if end < 2 {
        assert!(c.gone.load(SeqCst), "the device is still held");
    }
    (done, c.flushes.load(SeqCst))
}

#[test]
fn storms() {
    // a hang is a failure
    let over = Arc::new(AtomicBool::new(false));
    let o = over.clone();
    thread::spawn(move || {
        let t = Instant::now();
        while t.elapsed() < Duration::from_secs(400) {
            thread::sleep(Duration::from_millis(100));
            if o.load(SeqCst) { return }
        }
        eprintln!("HANG");
        std::process::abort();
    });
    let from: u64 = std::env::var("STORM_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(1);
    let (mut checks, mut flushes) = (0, 0);
    for seed in from..from + 24 {
        let (a, b) = storm(seed, seed % 4);
        checks += a;
        flushes += b;
    }
    over.store(true, SeqCst);
    println!("{checks} answers checked, {flushes} flushes");
}

/// A flight must land among a crowd that begins and ends connections and snapshots without a pause.
#[test]
fn a_flight_lands_in_a_crowd() {
    for crowd in [0, 2, 8, 32] {
        let (db, c) = db(3000);
        c.ms.store(2, SeqCst);
        let stop = AtomicBool::new(false);
        let (n, worst, churn) = thread::scope(|t| {
            let churn = Arc::new(AtomicU64::new(0));
            for _ in 0..crowd {
                let (db, stop, churn) = (&db, &stop, churn.clone());
                t.spawn(move || while !stop.load(SeqCst) {
                    drop(db.session().ok().unwrap());
                    churn.fetch_add(1, SeqCst);
                });
            }
            let mut s = db.session().ok().unwrap();
            let (t0, mut n, mut worst) = (Instant::now(), 0, Duration::ZERO);
            while t0.elapsed() < Duration::from_secs(1) {
                let t = Instant::now();
                assert!(s.run(b"INSERT INTO did VALUES ($1, 'x')", &vec![Val::Int(n)]).is_ok());
                worst = worst.max(t.elapsed());
                n += 1;
            }
            stop.store(true, SeqCst);
            (n, worst, churn.load(SeqCst))
        });
        println!("crowd {crowd}: {n} commits in 1 s, the longest {worst:?}, {churn} sessions made");
        assert!(worst < Duration::from_secs(1));
    }
    let _: Option<Fail> = None;
}

/// The database is opened again and again under everybody's hands: nothing that `run` said is lost, and no session has to be made anew.
#[test]
fn opened_again_under_everybody() {
    let (db, c) = db(3000);
    c.ms.store(1, SeqCst);
    let stop = AtomicBool::new(false);
    let id = AtomicI64::new(0);
    let turns = thread::scope(|t| {
        let hs: Vec<_> = (0..4)
            .map(|w| {
                let (db, stop, id) = (&db, &stop, &id);
                t.spawn(move || {
                    let (mut s, mut mine, mut lost) = (db.session().ok().unwrap(), vec![], 0);
                    while !stop.load(SeqCst) {
                        let i = id.fetch_add(1, SeqCst);
                        let ins = vec![Val::Int(i)];
                        if w % 2 == 0 {
                            assert!(s.run(b"INSERT INTO did VALUES ($1, 'x')", &ins).is_ok());
                            mine.push(i);
                        } else {
                            assert!(s.run(b"BEGIN", &vec![]).is_ok());
                            let a = s.run(b"INSERT INTO did VALUES ($1, 'x')", &ins);
                            let b = s.run(b"COMMIT", &vec![]);
                            match (a, b) {
                                (Ok(_), Ok(_)) => mine.push(i),
                                // the COMMIT ended what was left of it
                                (_, Err(Fail::RolledBack)) => lost += 1,
                                (a, b) => panic!("{:?} {:?}", a.is_ok(), b.is_ok()),
                            }
                        }
                        let n = int(db.reader().ok().unwrap().query(b"SELECT COUNT(*) FROM did", &vec![]).unwrap_or(Out::Rows(vec![], vec![vec![Val::Int(i64::MAX)]])));
                        assert!(n >= mine.len() as i64);
                    }
                    (mine, lost)
                })
            })
            .collect();
        for n in 0..60 {
            thread::sleep(Duration::from_millis(15));
            let r = db.reopen(|| {
                assert!(c.gone.swap(false, SeqCst), "the device is still held");
                let mut d = c.kept.lock().unwrap().clone();
                // longer now and then
                d.extend((0..n % 3).map(|_| Arc::new(vec![0; 4096])));
                *c.kept.lock().unwrap() = d.clone();
                session::Sql::open(Slow { cur: d, c: c.clone() }).map_err(|_| ())
            });
            assert!(r.is_ok());
        }
        stop.store(true, SeqCst);
        let all: Vec<_> = hs.into_iter().map(|h| h.join().unwrap()).collect();
        let r = db.reader().ok().unwrap();
        for i in all.iter().flat_map(|(m, _)| m) {
            assert_eq!(int(r.query(b"SELECT COUNT(*) FROM did WHERE id = $1", &vec![Val::Int(*i)]).ok().unwrap()), 1, "{i} is lost");
        }
        println!("{} commits, {} rolled back", all.iter().map(|a| a.0.len()).sum::<usize>(), all.iter().map(|a| a.1).sum::<usize>());
    });
    let () = turns;
}

/// After a failed flush the same handles go on, and an open transaction is known to be gone.
#[test]
fn opened_again_after_io() {
    let (db, c) = db(3000);
    let (mut a, mut b) = (db.session().ok().unwrap(), db.session().ok().unwrap());
    run(&mut a, "INSERT INTO did VALUES (1, 'x')");
    run(&mut b, "BEGIN");
    run(&mut b, "INSERT INTO did VALUES (2, 'x')");
    let old = db.reader().ok().unwrap();
    c.fail.store(true, SeqCst);
    assert!(a.run(b"INSERT INTO did VALUES (3, 'x')", &vec![]).is_err());
    assert!(matches!(a.run(COUNT.as_bytes(), &vec![]), Err(Fail::Closed)));
    assert!(db.reopen(|| Err(())).is_err());
    assert!(matches!(a.run(COUNT.as_bytes(), &vec![]), Err(Fail::Closed)));
    c.fail.store(false, SeqCst);
    let again = || {
        let cur = c.kept.lock().unwrap().clone();
        session::Sql::open(Slow { cur, c: c.clone() }).map_err(|_| ())
    };
    assert!(db.reopen(again).is_ok());
    assert_eq!(int(run(&mut a, COUNT)), 1);
    assert!(matches!(b.run(COUNT.as_bytes(), &vec![]), Err(Fail::RolledBack)));
    assert!(matches!(b.run(b"ROLLBACK", &vec![]), Ok(Out::Done)));
    assert_eq!(int(run(&mut b, COUNT)), 1);
    assert!(old.query(COUNT.as_bytes(), &vec![]).is_err());
    assert_eq!(ask(&db.reader().ok().unwrap()), 1);
}
