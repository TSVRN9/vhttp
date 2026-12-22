//! A disk in memory for tests. After a crash every block written since the last sync holds its old content, its new one,
//! a torn mix or garbage, as `dbspec::disk::crash_image` allows.
use dbspec::disk::{Disk, IoError, BLOCK};
use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

/// A small deterministic generator (splitmix64), so a failing run is its seed.
#[derive(Clone)]
pub struct Rng(pub u64);

impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    pub fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

struct State {
    synced: Vec<Vec<u8>>,
    pending: HashMap<u64, Vec<u8>>,
    /// Calls to `write` and `sync` left before every one fails.
    fuel: u64,
}

/// Clones share the disk, so a test keeps one to crash the disk the database owns.
#[derive(Clone)]
pub struct SimDisk(Rc<RefCell<State>>);

impl SimDisk {
    pub fn new(blocks: u64) -> SimDisk {
        SimDisk(Rc::new(RefCell::new(State {
            synced: vec![vec![0; BLOCK]; blocks as usize],
            pending: HashMap::new(),
            fuel: u64::MAX,
        })))
    }

    /// The power fails after `n` more writes and syncs: those later return `Err` and do nothing.
    pub fn fail_after(&self, n: u64) {
        self.0.borrow_mut().fuel = n;
    }

    /// The disk as found after a crash now.
    pub fn crash(&self, rng: &mut Rng) -> SimDisk {
        let s = self.0.borrow();
        let mut blocks = s.synced.clone();
        let mut dirty: Vec<_> = s.pending.iter().collect();
        dirty.sort();
        for (&i, new) in dirty {
            let b = &mut blocks[i as usize];
            match rng.below(4) {
                0 => {}
                1 => b.copy_from_slice(new),
                2 => {
                    let cut = rng.below(BLOCK as u64) as usize;
                    b[..cut].copy_from_slice(&new[..cut]);
                }
                _ => b.iter_mut().for_each(|x| *x = rng.next() as u8),
            }
        }
        SimDisk(Rc::new(RefCell::new(State { synced: blocks, pending: HashMap::new(), fuel: u64::MAX })))
    }
}

impl Disk for SimDisk {
    fn len(&self) -> u64 {
        self.0.borrow().synced.len() as u64
    }

    fn read(&self, i: u64) -> Result<Vec<u8>, IoError> {
        let s = self.0.borrow();
        Ok(s.pending.get(&i).unwrap_or(&s.synced[i as usize]).clone())
    }

    fn write(&mut self, i: u64, b: &[u8]) -> Result<(), IoError> {
        assert!(b.len() == BLOCK);
        let mut s = self.0.borrow_mut();
        assert!(i < s.synced.len() as u64);
        if s.fuel == 0 {
            return Err(IoError);
        }
        s.fuel -= 1;
        s.pending.insert(i, b.to_vec());
        Ok(())
    }

    fn sync(&mut self) -> Result<(), IoError> {
        let mut s = self.0.borrow_mut();
        if s.fuel == 0 {
            return Err(IoError);
        }
        s.fuel -= 1;
        let p = std::mem::take(&mut s.pending);
        for (i, b) in p {
            s.synced[i as usize] = b;
        }
        Ok(())
    }
}
