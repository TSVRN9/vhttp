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
