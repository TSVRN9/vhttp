//! What reads cost, in blocks read from the device: no value is read that nobody asked for.
use db_disk::disk::{Disk, IoError, BLOCK};
use dbkv::api::Database as Db;
use std::cell::{Cell, RefCell};
use std::rc::Rc;

#[derive(Clone)]
struct Mem(Rc<RefCell<Vec<Vec<u8>>>>, Rc<Cell<u64>>);

impl Disk for Mem {
    fn blocks(&self) -> u64 {
        self.0.borrow().len() as u64
    }

    fn read(&self, b: u64) -> Result<Vec<u8>, IoError> {
        self.1.set(self.1.get() + 1);
        Ok(self.0.borrow()[b as usize].clone())
    }

    fn write(&mut self, b: u64, data: &[u8]) -> Result<(), IoError> {
        self.0.borrow_mut()[b as usize] = data.to_vec();
        Ok(())
    }

    fn flush(&mut self) -> Result<(), IoError> {
        Ok(())
    }
}

/// 40 values of 1 MB, more than the cache holds. A seek reads one of them; so does one past a row the transaction deleted, and
/// one past a row that was deleted after the transaction began.
#[test]
fn a_seek_reads_one_value() {
    let len = 1 << 20;
    let reads = Rc::new(Cell::new(0));
    let dev = Mem(Rc::new(RefCell::new(vec![vec![0; BLOCK]; 40_000])), reads.clone());
    let mut db = Db::create(dev, 8_000).ok().unwrap();
    for i in 0..40u8 {
        let t = db.begin().unwrap();
        db.put(t, &[i], &vec![i; len]).unwrap();
        db.commit(t).unwrap();
    }
    let value = (len / BLOCK) as u64;
    let mut seek = |db: &mut Db<Mem>, t: u64, want: u8| {
        let r0 = reads.get();
        let (k, v) = db.seek(t, &[]).unwrap().unwrap();
        assert!(k == [want] && v == vec![want; len]);
        let n = reads.get() - r0;
        assert!(n < 2 * value + 20, "{n} blocks for a value of {value}");
    };
    let t = db.begin().unwrap();
    seek(&mut db, t, 0);
    db.delete(t, &[0]).unwrap();
    seek(&mut db, t, 1);
    let old = db.begin().unwrap();
    db.commit(t).unwrap();
    seek(&mut db, old, 0);
    let t = db.begin().unwrap();
    seek(&mut db, t, 1);
}

/// What an old snapshot costs does not grow with the commits since: 8000 reads after 8000 commits, by a transaction that began
/// before them and has two others open in between, take about as long as by one that began after them.
#[test]
fn an_old_snapshot_is_not_slower_by_the_commits_since() {
    let dev = Mem(Rc::new(RefCell::new(vec![vec![0; BLOCK]; 4000])), Rc::new(Cell::new(0)));
    let mut db = Db::create(dev, 1000).ok().unwrap();
    let key = |i: u32| (i % 1000).to_be_bytes();
    // nobody writes these again, so a list of old values is never the end of the search
    let still = |i: u32| (1000 + i % 1000).to_be_bytes();
    let t = db.begin().unwrap();
    for i in 0..1000 {
        db.put(t, &key(i), b"old").unwrap();
        db.put(t, &still(i), b"old").unwrap();
    }
    db.commit(t).unwrap();
    let mut open = Vec::new();
    for i in 0..8000u32 {
        if i % 3000 == 0 {
            open.push((db.begin().unwrap(), if i == 0 { b"old".to_vec() } else { (i - 1000).to_be_bytes().to_vec() }));
        }
        let t = db.begin().unwrap();
        db.put(t, &key(i), &i.to_be_bytes()).unwrap();
        db.commit(t).unwrap();
    }
    open.push((db.begin().unwrap(), 7000u32.to_be_bytes().to_vec()));
    let mut times = Vec::new();
    for (t, want) in open {
        let start = std::time::Instant::now();
        assert_eq!(db.get(t, &key(0)).unwrap().unwrap(), want);
        for i in 0..8000 {
            db.get(t, &still(i)).unwrap().unwrap();
        }
        times.push(start.elapsed().as_micros());
        db.commit(t).unwrap();
    }
    println!("microseconds: {times:?}");
    assert!(times[0] < 20 * times[3], "{times:?}");
}

/// A cache of the size asked for: 40000 rows, about 2500 pages of 100 bytes a row, read twice in a scattered order. With room for all of them the
/// second round reads nothing from the device, with room for a few it reads most of them again.
#[test]
fn the_cache_is_as_large_as_asked() {
    let reads = Rc::new(Cell::new(0));
    let dev = Mem(Rc::new(RefCell::new(vec![vec![0; BLOCK]; 12_000])), reads.clone());
    let mut db = Db::create(dev.clone(), 1000).ok().unwrap();
    for a in (0..40_000u32).step_by(1000) {
        let t = db.begin().unwrap();
        for i in a..a + 1000 {
            db.put(t, &i.to_be_bytes(), &[1; 100]).unwrap();
        }
        db.commit(t).unwrap();
    }
    drop(db);
    let mut db = Db::open(dev).ok().unwrap();
    let mut round = |db: &mut Db<Mem>| {
        let r0 = reads.get();
        let t = db.begin().unwrap();
        for i in 0..40_000u32 {
            assert!(db.get(t, &(i * 7919 % 40_000).to_be_bytes()).unwrap().is_some());
        }
        db.abort(t).unwrap();
        reads.get() - r0
    };
    db.set_cache(8000);
    round(&mut db);
    assert_eq!(round(&mut db), 0);
    db.set_cache(100);
    round(&mut db);
    let n = round(&mut db);
    assert!(n > 10_000, "{n}");
}
