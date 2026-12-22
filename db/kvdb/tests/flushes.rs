//! A database with one flush a commit beside one with two: what they cost, what says which it is, and that files made before there was a choice are what `create` makes still.
use db_disk::crc::Crc;
use db_disk::disk::{Disk, IoError, BLOCK};
use db_disk::page::PAGE;
use dbkv::api::Database;
use dbkv::copy::{copy_all, Flushes};
use dbkv::db::{create_as, open};
use dbkv::session::Sql;
use dbpager::duo::Content;
use dbpager::refused::Refused;
use std::cell::RefCell;
use std::rc::Rc;

#[derive(Default)]
struct Machine {
    disk: Vec<Vec<u8>>,
    writes: u64,
    flushes: u64,
    /// This write of the log says it was done and was not.
    lose: Option<u64>,
}

/// A device in memory that keeps all it is told.
#[derive(Clone)]
struct Dev(Rc<RefCell<Machine>>);

impl Dev {
    fn new(blocks: usize) -> Dev {
        Dev(Rc::new(RefCell::new(Machine { disk: vec![vec![0; BLOCK]; blocks], ..Machine::default() })))
    }

    /// Writes and flushes since this was last asked.
    fn cost(&self) -> (u64, u64) {
        let m = &mut *self.0.borrow_mut();
        (std::mem::take(&mut m.writes), std::mem::take(&mut m.flushes))
    }

    fn block(&self, b: usize) -> Vec<u8> {
        self.0.borrow().disk[b].clone()
    }

    fn set(&self, b: usize, x: Vec<u8>) {
        self.0.borrow_mut().disk[b] = x;
    }
}

impl Disk for Dev {
    fn blocks(&self) -> u64 {
        self.0.borrow().disk.len() as u64
    }

    fn read(&self, b: u64) -> Result<Vec<u8>, IoError> {
        Ok(self.block(b as usize))
    }

    fn write(&mut self, b: u64, data: &[u8]) -> Result<(), IoError> {
        let mut m = self.0.borrow_mut();
        m.writes += 1;
        if m.lose == Some(m.writes) && b < 1 + dbpager::vol::parts(LOG) {
            return Ok(());
        }
        drop(m);
        self.set(b as usize, data.to_vec());
        Ok(())
    }

    fn flush(&mut self) -> Result<(), IoError> {
        self.0.borrow_mut().flushes += 1;
        Ok(())
    }
}

const LOG: u64 = 60;

fn make(k: Flushes) -> (Dev, Database<Dev>) {
    let dev = Dev::new(1000);
    let db = Database::create_as(dev.clone(), LOG, Content::Pairs, k).ok().unwrap();
    (dev, db)
}

fn put(db: &mut Database<Dev>, k: u32) {
    let t = db.begin().unwrap();
    db.put(t, &k.to_be_bytes(), &[7; 100]).unwrap();
    db.commit(t).unwrap();
}

fn count(db: &mut Database<Dev>) -> usize {
    let t = db.begin().unwrap();
    let n = db.scan(t, b"", None).unwrap().len();
    db.abort(t).unwrap();
    n
}

/// Block 0 as it was written before there were two logs.
fn old_head(parts: u64, what: u8) -> Vec<u8> {
    let mut x = [&b"vdbfile5"[..], &parts.to_le_bytes(), &[what]].concat();
    x.resize(PAGE, 0);
    Crc::new().stamp(0, &mut x);
    x
}

#[test]
fn an_older_file() {
    let (dev, mut db) = make(Flushes::Two);
    (0..500).for_each(|i| put(&mut db, i));
    drop(db);
    let old = old_head(dbpager::vol::parts(LOG), b'k');
    assert_eq!(dev.block(0), old);
    dev.set(0, old);
    let mut db = Database::open(dev.clone()).ok().unwrap();
    assert_eq!((db.flushes(), count(&mut db)), (Some(Flushes::Two), 500));
    let sql = Dev::new(1000);
    assert!(Sql::create(sql.clone(), LOG).ok().unwrap().flushes() == Flushes::Two);
    assert_eq!(sql.block(0), old_head(dbpager::vol::parts(LOG), b't'));
}

#[test]
fn a_kind_that_is_not_known() {
    let (dev, db) = make(Flushes::One);
    drop(db);
    let mut x = dev.block(0);
    assert_eq!(x[17], 1);
    for k in [2, 255] {
        x.truncate(PAGE);
        x[17] = k;
        Crc::new().stamp(0, &mut x);
        dev.set(0, x.clone());
        assert_eq!(Database::open(dev.clone()).err().unwrap().why, Refused::Flushes(k));
        assert_eq!(open(dev.clone()).err().unwrap().why, Refused::Flushes(k));
    }
}

#[test]
fn what_a_commit_costs() {
    for (k, calls) in [(Flushes::Two, 2), (Flushes::One, 1)] {
        let (dev, mut db) = make(k);
        put(&mut db, 0);
        dev.cost();
        for i in 1..10 {
            put(&mut db, i);
            assert_eq!(dev.cost().1, calls);
        }
    }
}

#[test]
fn a_copy_has_the_kind_of_its_source() {
    for k in [Flushes::Two, Flushes::One] {
        let (_, mut db) = make(k);
        (0..100).for_each(|i| put(&mut db, i));
        let to = Dev::new(1000);
        let mut copy = copy_all(&mut db, to.clone(), LOG, 30).ok().unwrap();
        assert_eq!((copy.flushes(), count(&mut copy)), (Some(k), 100));
        drop(copy);
        assert_eq!(Database::open(to).ok().unwrap().flushes(), Some(k));
    }
}

/// Through checkpoints and opens, both hold the same.
#[test]
fn both_hold_the_same() {
    for k in [Flushes::Two, Flushes::One] {
        let dev = Dev::new(1000);
        let mut db = Database::create_as(dev.clone(), LOG, Content::Pairs, k).ok().unwrap();
        for round in 0..4 {
            (0..300).for_each(|i| put(&mut db, 1000 * round + i));
            drop(db);
            db = Database::open(dev.clone()).ok().unwrap();
            assert_eq!((db.flushes(), count(&mut db)), (Some(k), 300 * (round as usize + 1)));
        }
    }
    assert!(create_as(Dev::new(100), LOG, Content::Pairs, Flushes::One).is_err());
}

/// A drive that loses one write of the log and says nothing. With two flushes a commit all commits are there or the file is refused. With one the last ones may be
/// gone, never one before another that is there: docs/db/pager/interface.md.
#[test]
fn a_lost_write_of_the_log() {
    for k in [Flushes::Two, Flushes::One] {
        let (mut whole, mut short, mut refused) = (0, 0, 0);
        for lose in (1..300).step_by(3) {
            let (dev, mut db) = make(k);
            dev.cost();
            dev.0.borrow_mut().lose = Some(lose);
            (0..150).for_each(|i| put(&mut db, i));
            drop(db);
            dev.0.borrow_mut().lose = None;
            let Ok(mut db) = Database::open(dev) else {
                refused += 1;
                continue;
            };
            let t = db.begin().unwrap();
            let rows = db.scan(t, b"", None).unwrap();
            assert!(rows.iter().enumerate().all(|(i, r)| r.0 == (i as u32).to_be_bytes()));
            if rows.len() == 150 { whole += 1 } else { short += 1 }
        }
        println!("{k:?}: {whole} whole, {short} short, {refused} refused");
        assert!(whole > 0 && (short > 0) == (k == Flushes::One));
    }
}
