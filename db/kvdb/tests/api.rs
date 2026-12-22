//! `Database` from plain Rust: what is out of contract for `Db` is an error here, and a device that panics or fails closes it.
use db_disk::disk::{Disk, IoError, BLOCK};
use dbkv::api::{Database, Error};
use std::cell::Cell;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::rc::Rc;

#[derive(Clone, Copy, PartialEq)]
enum Mood {
    Fine,
    Fails,
    Panics,
}

struct Dev(Vec<Vec<u8>>, Rc<Cell<Mood>>);

impl Disk for Dev {
    fn blocks(&self) -> u64 {
        self.0.len() as u64
    }

    fn read(&self, b: u64) -> Result<Vec<u8>, IoError> {
        match self.1.get() {
            Mood::Fine => Ok(self.0[b as usize].clone()),
            Mood::Fails => Err(IoError),
            Mood::Panics => panic!("device"),
        }
    }

    fn write(&mut self, b: u64, data: &[u8]) -> Result<(), IoError> {
        self.0[b as usize] = data.to_vec();
        self.flush()
    }

    fn flush(&mut self) -> Result<(), IoError> {
        match self.1.get() {
            Mood::Fine => Ok(()),
            Mood::Fails => Err(IoError),
            Mood::Panics => panic!("device"),
        }
    }
}

fn fresh() -> (Database<Dev>, Rc<Cell<Mood>>) {
    let mood = Rc::new(Cell::new(Mood::Fine));
    let dev = |n| Dev(vec![vec![0; BLOCK]; n], mood.clone());
    let Ok(db) = Database::create(dev(120), 60) else { panic!() };
    (db, mood)
}

#[test]
fn calls_without_meaning_are_refused() {
    let (mut db, _) = fresh();
    assert_eq!(db.get(7, b"k"), Err(Error::NoTxn));
    let t = db.begin().unwrap();
    assert!(db.is_active(t) && !db.is_active(t + 1));
    db.put(t, b"k", b"v").unwrap();
    assert_eq!(db.put(t, &[1; 512], b""), Err(Error::TooBig));
    assert_eq!(db.put(t, b"k", &vec![2; (1 << 30) + 1]), Err(Error::TooBig));
    db.put(t, &[1; 511], &[2; 5000]).unwrap();
    db.put(t, &[1; 511], &[2; 507]).unwrap();
    db.commit(t).unwrap();
    for r in [db.commit(t), db.commit_lazy(t), db.abort(t), db.put(t, b"k", b"w"), db.delete(t, b"k")] {
        assert_eq!(r, Err(Error::NoTxn));
    }
    assert_eq!(db.scan(t, b"", None), Err(Error::NoTxn));
    assert_eq!(db.seek(t, b""), Err(Error::NoTxn));
    let t = db.begin().unwrap();
    assert_eq!(db.get(t, b"k"), Ok(Some(b"v".to_vec())));
    assert_eq!(db.seek(t, b"l"), Ok(None));
    db.delete(t, b"k").unwrap();
    assert_eq!(db.scan(t, b"", None).unwrap().len(), 1);
    db.abort(t).unwrap();
    assert!(!db.is_closed());
}

#[test]
fn a_conflict_ends_the_transaction() {
    let (mut db, _) = fresh();
    let (a, b) = (db.begin().unwrap(), db.begin().unwrap());
    for t in [a, b] {
        db.get(t, b"n").unwrap();
        db.put(t, b"n", b"1").unwrap();
    }
    db.commit_lazy(a).unwrap();
    assert_eq!(db.commit(b), Err(Error::Conflict));
    assert_eq!(db.commit(b), Err(Error::NoTxn));
    db.sync().unwrap();
}

#[test]
fn a_failed_device_closes_it() {
    let (mut db, mood) = fresh();
    let (a, b) = (db.begin().unwrap(), db.begin().unwrap());
    db.put(a, b"k", b"v").unwrap();
    mood.set(Mood::Fails);
    assert_eq!(db.commit(a), Err(Error::Io));
    mood.set(Mood::Fine);
    assert!(db.is_closed() && db.is_active(b) && !db.is_active(a));
    assert_eq!(db.get(b, b"k"), Err(Error::Closed));
    assert_eq!(db.commit(b), Err(Error::Closed));
    assert_eq!(db.begin(), Err(Error::Closed));
    // what is open can still be let go
    assert_eq!(db.abort(a), Err(Error::NoTxn));
    assert_eq!(db.abort(b), Ok(()));
}

#[test]
fn a_panic_closes_it() {
    let (mut db, mood) = fresh();
    let t = db.begin().unwrap();
    db.put(t, b"k", b"v").unwrap();
    mood.set(Mood::Panics);
    assert!(catch_unwind(AssertUnwindSafe(|| db.commit(t))).is_err());
    mood.set(Mood::Fine);
    assert!(db.is_closed() && !db.is_active(t));
    assert_eq!(db.get(t, b"k"), Err(Error::Closed));
    assert_eq!(db.begin(), Err(Error::Closed));
    assert_eq!(db.sync(), Err(Error::Closed));
    assert_eq!(db.abort(t), Err(Error::Closed));
}

#[test]
fn what_is_no_database_comes_back() {
    let mood = Rc::new(Cell::new(Mood::Fine));
    let Err(e) = Database::open(Dev(vec![vec![0; BLOCK]; 50], mood.clone())) else { panic!() };
    assert!(e.dev.0.len() == 50);
    let Ok(db) = Database::create(e.dev, 20) else { panic!() };
    assert!(!db.is_closed());
}
