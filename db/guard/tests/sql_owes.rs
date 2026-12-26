//! What a session is owed after a `Short` (`Session::owes`), on a device in memory that keeps what was flushed.
use db_disk::disk::{Disk, IoError};
use db_guard::sql::{Reopened, Sql};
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
#[allow(dead_code)]
/// The counters that a crash now would leave.
fn left(c: &Arc<Ctl>) -> Vec<i64> {
    let cur = c.kept.lock().unwrap().clone();
    let mut q = session::Sql::open(Dev(cur, Arc::new(Ctl::default()))).ok().unwrap();
    let k = q.connect();
    ints(&q.run(k, b"SELECT n FROM c ORDER BY id", &vec![]).ok().unwrap())
}

/// A session with a lazy commit meets the dead database by `run_lazy` (`Closed`) before it is opened again. It must hear of its loss as it does without that call.
#[test]
fn a_closed_run_lazy_forgets_what_is_owed() {
    for between in [false, true] {
        let (db, c) = db(3000);
        let mut s = db.session().ok().unwrap();
        assert!(s.run_lazy(b"UPDATE c SET n = 7 WHERE id = 1", &vec![]).is_ok());
        c.fail.store(true, SeqCst);
        assert!(db.session().ok().unwrap().run(b"UPDATE c SET n = 1 WHERE id = 2", &vec![]).is_err());
        c.fail.store(false, SeqCst);
        if between {
            assert!(matches!(s.run_lazy(b"SELECT n FROM c", &vec![]), Err(Fail::Closed)));
        }
        assert_eq!(db.reopen(|| again(&c)).ok(), Some(Reopened::Short));
        assert_eq!(left(&c)[1], 0, "the commit is gone");
        let r = s.sync();
        println!("a run_lazy between: {between}; then sync says {}", r.is_ok());
        assert!(matches!(r, Err(Fail::Store(DbError::Io))), "a call between: {between}");
    }
}
