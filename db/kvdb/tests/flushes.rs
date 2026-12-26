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
    /// Blocks of the log for batches.
    log: u64,
    /// This write of the log says it was done and was not.
    lose: Option<u64>,
    /// The block it was of.
    lost: Option<u64>,
}

/// A device in memory that keeps all it is told.
#[derive(Clone)]
struct Dev(Rc<RefCell<Machine>>);

impl Dev {
    fn new(blocks: usize) -> Dev {
        Dev(Rc::new(RefCell::new(Machine { disk: vec![vec![0; BLOCK]; blocks], log: LOG, ..Machine::default() })))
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
        if m.lose == Some(m.writes) && b < 1 + dbpager::vol::parts(m.log) {
            m.lost = Some(b);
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

/// The same with a small log, and which block it was: the choice of the log that counts, a slot, which says where one starts, or any other. A file that lost the
/// choice opens with commits missing, one that lost a slot is refused. What opens is always a state that was, and with two flushes the last.
#[test]
fn which_write_of_the_log_was_lost() {
    const LOG: u64 = 12;
    for k in [Flushes::Two, Flushes::One] {
        // opened whole, opened short, refused: for the choice, a slot, the rest
        let mut seen = [[0; 3]; 3];
        let mut most = [0; 3];
        for lose in (1..400).step_by(3) {
            let dev = Dev::new(400);
            let mut db = Database::create_as(dev.clone(), LOG, Content::Pairs, k).ok().unwrap();
            dev.cost();
            {
                let mut m = dev.0.borrow_mut();
                (m.log, m.lose) = (LOG, Some(lose));
            }
            // five commits after the one that the drive lost a write of
            let (mut n, mut after) = (0, 0);
            while after < 5 {
                put(&mut db, n);
                n += 1;
                after += (dev.0.borrow().writes >= lose) as u32;
            }
            drop(db);
            let Some(lost) = dev.0.borrow().lost else { continue };
            let what = match (k, lost) { (Flushes::One, 1) => 0, (Flushes::One, 2 | 3) => 1, _ => 2 };
            dev.0.borrow_mut().lose = None;
            let how = match Database::open_own(dev) {
                Err(e) => { assert_eq!(e.why, Refused::Log); 2 }
                Ok(mut db) => {
                    let t = db.begin().unwrap();
                    let rows = db.scan(t, b"", None).unwrap();
                    assert!(rows.iter().enumerate().all(|(i, r)| r.0 == (i as u32).to_be_bytes()));
                    most[what] = most[what].max(n as usize - rows.len());
                    (rows.len() < n as usize) as usize
                }
            };
            seen[what][how] += 1;
        }
        println!("{k:?}: whole, short, refused: choice {:?}, slot {:?}, other {:?}; at most {most:?} commits missing", seen[0], seen[1], seen[2]);
        let short = seen.map(|x| x[1] > 0);
        match k {
            Flushes::Two => assert!(short == [false; 3] && seen[2][0] > 0),
            Flushes::One => assert!(short == [true, false, true] && seen[0][0] + seen[0][2] + seen[1][0] == 0 && seen[1][2] > 0, "{seen:?}"),
        }
    }
}

/// If it was the choice, all commits since the last checkpoint are gone, however many, and the open that reads every page does not notice.
#[test]
fn a_lost_choice_goes_back_to_the_checkpoint() {
    let (dev, mut db) = make(Flushes::One);
    // the choice before the last checkpoint, and the commits there were then
    let (mut old, mut then, mut turns) = (Vec::new(), 0, 0);
    let mut n = 0;
    while turns < 3 || n < then + 20 {
        let was = dev.block(1);
        put(&mut db, n);
        if dev.block(1) != was {
            (old, then) = (was, n);
            turns += 1;
        }
        n += 1;
    }
    drop(db);
    let image = dev.0.borrow().disk.clone();
    for all in [false, true] {
        let dev = Dev::new(1000);
        dev.0.borrow_mut().disk = image.clone();
        dev.set(1, old.clone());
        let mut db = if all { Database::open(dev) } else { Database::open_own(dev) }.ok().unwrap();
        assert_eq!(count(&mut db) as u32, then);
    }
}

/// A device that the power leaves when `fuse` calls were made: then a block written since the last flush can be read as any mix of what it held and was told,
/// another one each time.
#[derive(Clone)]
struct Cut(Rc<RefCell<Wires>>);

#[derive(Clone)]
struct Wires {
    disk: Vec<(Vec<Rc<Vec<u8>>>, bool)>,
    fuse: Option<u64>,
    rng: u64,
}

impl Cut {
    fn of(disk: Vec<(Vec<Rc<Vec<u8>>>, bool)>, fuse: Option<u64>, seed: u64) -> Cut {
        Cut(Rc::new(RefCell::new(Wires { disk, fuse, rng: seed * 2 + 1 })))
    }

    /// What is there when the power comes back.
    fn after(&self) -> Vec<(Vec<Rc<Vec<u8>>>, bool)> {
        self.0.borrow().disk.iter().map(|(may, _)| (may.clone(), may.len() > 1)).collect()
    }
}

impl Wires {
    fn tick(&mut self) -> Result<(), IoError> {
        match &mut self.fuse {
            Some(0) => return Err(IoError),
            Some(n) => *n -= 1,
            None => {}
        }
        Ok(())
    }

    fn next(&mut self, n: usize) -> usize {
        self.rng = self.rng.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.rng >> 33) as usize % n
    }
}

impl Disk for Cut {
    fn blocks(&self) -> u64 {
        self.0.borrow().disk.len() as u64
    }

    fn read(&self, b: u64) -> Result<Vec<u8>, IoError> {
        let m = &mut *self.0.borrow_mut();
        if m.fuse == Some(0) {
            return Err(IoError);
        }
        let (may, loose) = m.disk[b as usize].clone();
        let mut x = may.last().unwrap().to_vec();
        if loose {
            let grain = [1, 7, 512, BLOCK][m.next(4)];
            for y in (0..BLOCK).step_by(grain) {
                let to = (y + grain).min(BLOCK);
                x[y..to].copy_from_slice(&may[m.next(may.len())][y..to]);
            }
        }
        Ok(x)
    }

    fn write(&mut self, b: u64, data: &[u8]) -> Result<(), IoError> {
        let m = &mut *self.0.borrow_mut();
        // the write that the power cut may have got there too
        let r = m.tick();
        let (may, loose) = &mut m.disk[b as usize];
        may.push(Rc::new(data.to_vec()));
        *loose = false;
        r
    }

    fn flush(&mut self) -> Result<(), IoError> {
        let m = &mut *self.0.borrow_mut();
        m.tick()?;
        for (may, loose) in &mut m.disk {
            if !*loose {
                may.drain(..may.len() - 1);
            }
        }
        Ok(())
    }
}

/// The power goes in a commit, with and without a checkpoint, then at every call of the open after it, and the next open finds the commits that were told, and the
/// kind of log.
#[test]
fn cut_in_a_commit_and_in_the_open_after_it() {
    const LOG: u64 = 6;
    let mut opens = 0;
    for k in [Flushes::One, Flushes::Two] {
        for cut in (0..120).step_by(7) {
            let blank = vec![(vec![Rc::new(vec![0; BLOCK])], false); dbpager::vol::blocks_for(LOG, 40) as usize];
            let dev = Cut::of(blank, None, cut);
            let mut db = Database::create_as(dev.clone(), LOG, Content::Pairs, k).ok().unwrap();
            dev.0.borrow_mut().fuse = Some(cut);
            let mut told = 0u32;
            while let Ok(t) = db.begin() {
                let more = db.put(t, b"n", &(told + 1).to_be_bytes()).is_ok() && db.put(t, &[told as u8 % 7], &[1; 600]).is_ok();
                if !more || db.commit(t).is_err() {
                    break;
                }
                told += 1;
            }
            drop(db);
            let base = dev.after();
            for again in 0.. {
                let dev = Cut::of(base.clone(), Some(again), 1000 * cut + again);
                let through = Database::open_own(dev.clone()).is_ok();
                let mut db = Database::open_own(Cut::of(dev.after(), None, again)).ok().unwrap();
                assert_eq!(db.flushes(), Some(k));
                let t = db.begin().unwrap();
                let n = db.get(t, b"n").unwrap().map_or(0, |x| u32::from_be_bytes(x.try_into().unwrap()));
                assert!(n == told || n == told + 1, "{k:?}, cut {cut} and {again}: {n} of {told}");
                opens += 1;
                if through {
                    break;
                }
            }
        }
    }
    println!("{opens} opens");
}
