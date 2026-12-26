//! What stays in memory when readers come and go. One test in a file of its own: it counts the bytes of the whole process.
use db_disk::disk::{Disk, IoError};
use db_guard::sql::Sql;
use dbkv::session::{self, Fail};
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicI64, Ordering::SeqCst};
use std::sync::Arc;
use std::thread;
use std::time::Instant;

struct Count;
static LIVE: AtomicI64 = AtomicI64::new(0);
unsafe impl GlobalAlloc for Count {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        LIVE.fetch_add(l.size() as i64, SeqCst);
        System.alloc(l)
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        LIVE.fetch_sub(l.size() as i64, SeqCst);
        System.dealloc(p, l)
    }
}
#[global_allocator]
static A: Count = Count;

struct Dev(Vec<Arc<Vec<u8>>>);

impl Disk for Dev {
    fn read(&self, b: u64) -> Result<Vec<u8>, IoError> {
        Ok(self.0[b as usize].to_vec())
    }
    fn write(&mut self, b: u64, data: &[u8]) -> Result<(), IoError> {
        self.0[b as usize] = Arc::new(data.to_vec());
        Ok(())
    }
    fn flush(&mut self) -> Result<(), IoError> {
        Ok(())
    }
    fn blocks(&self) -> u64 {
        self.0.len() as u64
    }
}

fn db() -> Sql<Dev> {
    let db = Sql::new(session::Sql::create(Dev(vec![Arc::new(vec![0; 4096]); 3000]), 100).ok().unwrap());
    assert!(db.session().ok().unwrap().run(b"CREATE TABLE did (id INT PRIMARY KEY, x TEXT)", &vec![]).is_ok());
    db
}

#[test]
fn nothing_piles_up() {
    readers_beside_a_lost_session();
    no_pile_otherwise();
}

/// Snapshots given back while one session does nothing but wait for its ROLLBACK.
fn readers_beside_a_lost_session() {
    let db = db();
    let mut s = db.session().ok().unwrap();
    assert!(s.run(b"BEGIN", &vec![]).is_ok());
    assert!(db.reopen(|| session::Sql::create(Dev(vec![Arc::new(vec![0; 4096]); 2000]), 100).map_err(|_| ())).is_ok());
    let mut seen = vec![];
    for _ in 0..4 {
        let t = Instant::now();
        for _ in 0..5000 {
            assert!(matches!(s.run_lazy(b"SELECT 1", &vec![]), Err(Fail::RolledBack)));
            drop(db.reader().ok().unwrap());
        }
        seen.push((LIVE.load(SeqCst), t.elapsed()));
    }
    println!("live bytes and time for each 5000: {seen:?}");
    assert!(seen[3].0 - seen[0].0 < 200_000, "{} bytes more", seen[3].0 - seen[0].0);
}

/// The same with sessions that are in order, or only readers, or lazy commits: no growth.
fn no_pile_otherwise() {
    for how in 0..3 {
        let db = db();
        let mut s = db.session().ok().unwrap();
        assert!(s.run(b"INSERT INTO did VALUES (1, 'x')", &vec![]).is_ok());
        let mut at = vec![];
        for _ in 0..3 {
            for _ in 0..1000 {
                match how {
                    0 => {}
                    1 => assert!(s.run_lazy(b"SELECT COUNT(*) FROM did", &vec![]).is_ok()),
                    _ => assert!(s.run_lazy(b"UPDATE did SET x = 'y' WHERE id = 1", &vec![]).is_ok()),
                }
                let r = db.reader().ok().unwrap();
                thread::scope(|t| { t.spawn(|| drop(r)); });
            }
            at.push(LIVE.load(SeqCst));
        }
        println!("{how}: {at:?}");
        assert!(at[2] - at[1] < 200_000, "{how}: {at:?}");
    }
}
