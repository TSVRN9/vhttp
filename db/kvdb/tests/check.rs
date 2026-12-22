//! A scrub as compiled: it finds each damaged block that holds something, says which page that is, and finds nothing where nothing is damaged.
use db_disk::disk::{Disk, IoError, BLOCK};
use dbkv::api::{Database, Error};
use dbpager::refused::Refused;
use dbspec::seams::{Damage, Harm, Place};
use std::cell::{Cell, RefCell};
use std::rc::Rc;

#[derive(Clone, Default)]
struct Dev {
    blocks: Rc<RefCell<Vec<Vec<u8>>>>,
    /// This block cannot be read.
    lost: Rc<Cell<Option<u64>>>,
}

impl Disk for Dev {
    fn blocks(&self) -> u64 {
        self.blocks.borrow().len() as u64
    }

    fn read(&self, b: u64) -> Result<Vec<u8>, IoError> {
        if self.lost.get() == Some(b) {
            return Err(IoError);
        }
        Ok(self.blocks.borrow()[b as usize].clone())
    }

    fn write(&mut self, b: u64, data: &[u8]) -> Result<(), IoError> {
        self.blocks.borrow_mut()[b as usize] = data.to_vec();
        Ok(())
    }

    fn flush(&mut self) -> Result<(), IoError> {
        Ok(())
    }
}

fn scrub(db: &Database<Dev>, step: u64) -> Vec<Damage> {
    let (mut bad, mut from) = (Vec::new(), Some(0));
    while let Some(p) = from {
        let s = db.check(p, step).unwrap_or_else(|_| panic!("closed"));
        assert!(s.next.is_none_or(|n| n > p));
        bad.extend(s.bad);
        from = s.next;
    }
    bad
}

/// How many pages are in use.
fn used(db: &Database<Dev>) -> u64 {
    let mut n = 1;
    while let Some(p) = db.check(n - 1, 1).unwrap_or_else(|_| panic!("closed")).next {
        n = p + 1;
    }
    n
}

fn in_log(db: &Database<Dev>, p: u64) -> bool {
    db.check(p, 1).unwrap_or_else(|_| panic!("closed")).logged > 0
}

fn logged(db: &Database<Dev>) -> u64 {
    (0..used(db)).filter(|p| in_log(db, *p)).count() as u64
}

/// 700 pages and more, so there are two tables; some are free, and the log has a few.
fn filled(dev: &Dev) -> Database<Dev> {
    *dev.blocks.borrow_mut() = vec![vec![0; BLOCK]; 2200];
    let Ok(mut db) = Database::create(dev.clone(), 100) else { panic!() };
    for i in 0..45u32 {
        let t = db.begin().unwrap();
        db.put(t, &i.to_be_bytes(), &vec![i as u8; 64 << 10]).unwrap();
        db.commit(t).unwrap();
    }
    let t = db.begin().unwrap();
    db.delete(t, &7u32.to_be_bytes()).unwrap();
    db.commit(t).unwrap();
    drop(db);
    let Ok(db) = Database::open(dev.clone()) else { panic!() };
    db
}

#[test]
fn every_block_in_use_is_looked_at() {
    let dev = Dev::default();
    let mut db = filled(&dev);
    // all of it is in memory, which must not help
    let t = db.begin().unwrap();
    assert_eq!(db.scan(t, b"", None).unwrap().len(), 44);
    db.abort(t).unwrap();
    assert_eq!(scrub(&db, 1000), []);
    assert_eq!(scrub(&db, 0), []);
    let logged = logged(&db);
    assert!(used(&db) - logged > 600, "{logged}");
    let (mut pages, mut tables) = (Vec::new(), Vec::new());
    for b in 0..dev.blocks() {
        // every other block is wrong, the rest cannot be read
        let (rot, kind) = if b % 2 == 0 { (1, Harm::Wrong) } else { (0, Harm::Unreadable) };
        dev.blocks.borrow_mut()[b as usize][100] ^= rot;
        dev.lost.set((rot == 0).then_some(b));
        let bad = scrub(&db, 300);
        dev.lost.set(None);
        dev.blocks.borrow_mut()[b as usize][100] ^= rot;
        assert!(bad.iter().all(|d| d.kind == kind), "{b}: {bad:?}");
        // a table is named by each step that needs it
        let mut at: Vec<Place> = bad.iter().map(|d| d.place).collect();
        at.dedup();
        match at[..] {
            [] => (),
            [Place::Page(p)] => pages.push(p),
            [Place::Table(t)] => tables.push(t),
            _ => panic!("{b}: {at:?}"),
        }
    }
    pages.sort();
    tables.sort();
    assert_eq!(pages, (0..used(&db)).filter(|p| !in_log(&db, *p)).collect::<Vec<_>>());
    assert_eq!(pages.len() as u64, used(&db) - logged);
    assert_eq!(tables, [0, 508]);
    assert_eq!(scrub(&db, 100), []);
}

/// Every block of the page file as it was a while ago, checksums and all.
#[test]
fn old_pages_are_found() {
    let dev = Dev::default();
    let mut db = filled(&dev);
    let was = dev.blocks.borrow().clone();
    for round in 0..3u8 {
        for i in 0..45u32 {
            let t = db.begin().unwrap();
            db.put(t, &i.to_be_bytes(), &[round; 300]).unwrap();
            db.commit(t).unwrap();
        }
    }
    drop(db);
    let Ok(db) = Database::open(dev.clone()) else { panic!() };
    assert_eq!(scrub(&db, 64), []);
    let now = dev.blocks.borrow().clone();
    let mut found = 0;
    for b in 0..was.len() {
        if was[b] != now[b] {
            dev.blocks.borrow_mut()[b] = was[b].clone();
            found += !scrub(&db, 5000).is_empty() as u32;
            dev.blocks.borrow_mut()[b] = now[b].clone();
        }
    }
    assert!(found > 3, "{found}");
}

/// A table that is not in memory either is named, not each of its pages, by a read as by a scrub.
#[test]
fn a_lost_table_is_named_once() {
    let dev = Dev::default();
    let db = filled(&dev);
    let table = (0..dev.blocks()).find(|b| {
        dev.lost.set(Some(*b));
        scrub(&db, 5000) == [Damage { place: Place::Table(508), kind: Harm::Unreadable }]
    });
    dev.lost.set(None);
    drop(db);
    let Ok(mut db) = Database::open_own(dev.clone()) else { panic!() };
    dev.lost.set(table);
    assert_eq!(scrub(&db, 5000), [Damage { place: Place::Table(508), kind: Harm::Unreadable }]);
    let t = db.begin().unwrap();
    assert_eq!(db.scan(t, b"", None), Err(Error::Read(Place::Table(508))));
    dev.lost.set(None);
    assert_eq!(db.scan(t, b"", None).unwrap().len(), 44);
}

fn why(dev: &Dev) -> Refused {
    match Database::open(dev.clone()) {
        Ok(_) => panic!("opened"),
        Err(e) => e.why,
    }
}

fn why_own(dev: &Dev) -> Refused {
    match Database::open_own(dev.clone()) {
        Ok(_) => panic!("opened"),
        Err(e) => e.why,
    }
}

#[test]
fn a_refusal_says_why() {
    let dev = Dev::default();
    assert_eq!(why(&dev), Refused::NotOurs, "no block at all");
    drop(filled(&dev));
    let whole = dev.blocks.borrow().clone();
    let is = whole.len() as u64;
    let with = |f: &dyn Fn(&mut Vec<Vec<u8>>)| {
        let mut b = whole.clone();
        f(&mut b);
        *dev.blocks.borrow_mut() = b;
        let r = (why(&dev), why_own(&dev));
        assert_eq!(r.0, r.1);
        r.0
    };
    assert_eq!(with(&|b| b[0] = b"SQLite format 3".iter().copied().chain([0; BLOCK]).take(BLOCK).collect()), Refused::NotOurs);
    assert_eq!(with(&|b| b[0][7] = b'3'), Refused::Format(b'3'));
    assert_eq!(with(&|b| b[0][9] ^= 1), Refused::Header(Harm::Wrong));
    assert_eq!(with(&|b| b.truncate(2000)), Refused::Shorter { was: is, is: 2000 });
    // not even the log is there: only the header says how long that was
    let Refused::Shorter { was, is: 20 } = with(&|b| b.truncate(20)) else { panic!() };
    assert!(20 < was && was < is);
    assert_eq!(with(&|b| b[1..was as usize - 1].fill(vec![7; BLOCK])), Refused::Log);
    dev.lost.set(Some(0));
    *dev.blocks.borrow_mut() = whole.clone();
    assert_eq!(why(&dev), Refused::Header(Harm::Unreadable));
    dev.lost.set(None);
}

/// An open that looks at every page names the block a scrub does.
#[test]
fn an_open_names_the_damaged_page() {
    let dev = Dev::default();
    let db = filled(&dev);
    let whole = dev.blocks.borrow().clone();
    let mut seen = 0;
    for b in (0..whole.len()).step_by(41) {
        dev.blocks.borrow_mut()[b][100] ^= 1;
        let bad = scrub(&db, 5000);
        if let [d] = bad[..] {
            assert_eq!(why(&dev), Refused::Damaged(d));
            seen += 1;
        }
        *dev.blocks.borrow_mut() = whole.clone();
    }
    assert!(seen > 10, "{seen}");
}
