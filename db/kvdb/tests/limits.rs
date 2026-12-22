//! What a file can make an open do, and that a full database can be emptied.
use db_disk::disk::{Disk, IoError, BLOCK};
use dbkv::api::{Database, Error};
use dbpager::store::Store;
use dbpager::vol::parts;
use std::sync::{Arc, Mutex};

#[derive(Clone)]
struct Mem(Arc<Mutex<Vec<Arc<Vec<u8>>>>>);

impl Disk for Mem {
    fn blocks(&self) -> u64 {
        self.0.lock().unwrap().len() as u64
    }

    fn read(&self, b: u64) -> Result<Vec<u8>, IoError> {
        Ok((*self.0.lock().unwrap()[b as usize]).clone())
    }

    fn write(&mut self, b: u64, d: &[u8]) -> Result<(), IoError> {
        self.0.lock().unwrap()[b as usize] = Arc::new(d.to_vec());
        Ok(())
    }

    fn flush(&mut self) -> Result<(), IoError> {
        Ok(())
    }
}

fn mem(n: usize) -> Mem {
    Mem(Arc::new(Mutex::new(vec![Arc::new(vec![0; BLOCK]); n])))
}

/// The most memory this process ever had, in MiB.
#[cfg(target_os = "linux")]
fn peak() -> u64 {
    let s = std::fs::read_to_string("/proc/self/status").unwrap();
    s.lines().find_map(|l| l.strip_prefix("VmHWM:")).unwrap().trim().trim_end_matches(" kB").parse::<u64>().unwrap() / 1024
}

fn entry(id: u64, x: &[u8]) -> Vec<u8> {
    [&id.to_le_bytes()[..], &(x.len() as u32).to_le_bytes(), x].concat()
}

/// A log whose one record holds page 0 and then a patch of a million pieces, each the whole old page: 4 GB, if one made it.
#[cfg(target_os = "linux")]
#[test]
fn a_patch_makes_no_more_than_a_page() {
    let m = mem((1 + parts(1000) + 600) as usize);
    let mut s = Store::create(m.clone(), parts(1000), dbpager::duo::Content::Pairs, db_disk::either::Flushes::Two).ok().unwrap();
    let mut r = entry(0, &[0; 4092]);
    let n = (s.free() as usize * 4076 - r.len() - 200) / 4;
    r.extend(entry(0, &4092u32.to_le_bytes().repeat(n)));
    s.append(&r).ok().unwrap();
    s.sync().ok().unwrap();
    drop(s);
    let before = peak();
    assert!(Database::open(m).is_err());
    assert!(peak() - before < 200, "{} MiB", peak() - before);
}

/// `Full` is no dead end: whatever filled the file can be deleted, one by one.
#[test]
fn a_full_database_can_be_emptied() {
    let key = |i: u32| i.wrapping_mul(2654435761).to_be_bytes();
    for len in [100, 507, 5000] {
        let mut db = Database::create(mem(1 + parts(400) as usize + 400), 400).ok().unwrap();
        let mut n = 0u32;
        loop {
            let t = db.begin().unwrap();
            db.put(t, &key(n), &vec![7; len]).unwrap();
            match db.commit(t) {
                Ok(()) => n += 1,
                Err(e) => {
                    assert!(matches!(e, Error::Full));
                    break;
                },
            }
        }
        // well over `lemma_space`'s 490 bytes a page
        assert!(n as usize * (len + 9) > 300 * 1500, "{n} of {len}");
        for i in 0..n {
            let t = db.begin().unwrap();
            db.delete(t, &key(i)).unwrap();
            db.commit(t).unwrap();
        }
    }
}
