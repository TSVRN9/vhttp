//! A device that crashes, tears, reorders and damages what is read, as the contract of `Disk` lets it.
#![allow(dead_code)]
use db_disk::disk::{Disk, IoError, BLOCK};
use std::cell::RefCell;
use std::rc::Rc;

/// xorshift64
pub struct Rng(pub u64);
impl Rng {
    pub fn next(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }
}

/// A block: what is durable and the writes since, oldest first. After a crash (`loose`) every read finds a mix of them, each its
/// own, until the block is written again.
pub struct Block {
    pub may: Vec<Vec<u8>>,
    pub loose: bool,
}

pub struct State {
    pub disk: Vec<Block>,
    /// Blocks written since the last flush.
    pub pending: Vec<usize>,
    /// Calls until the power fails.
    pub fuel: u64,
    pub rot: bool,
    pub rng: Rng,
    pub writes: u64,
    pub flushes: u64,
}

#[derive(Clone)]
pub struct Sim(pub Rc<RefCell<State>>);

impl Sim {
    pub fn new(disk: Vec<Block>, rot: bool, seed: u64) -> Sim {
        Sim(Rc::new(RefCell::new(State { disk, pending: vec![], fuel: u64::MAX, rot, rng: Rng(seed), writes: 0, flushes: 0 })))
    }
    pub fn zeros(n: usize, rot: bool, seed: u64) -> Sim {
        Sim::new((0..n).map(|_| Block { may: vec![vec![0; BLOCK]], loose: false }).collect(), rot, seed)
    }
}

impl State {
    pub fn crash(&mut self) {
        for b in std::mem::take(&mut self.pending) {
            self.disk[b].loose = true;
        }
    }
    /// Every byte in flight at a crash falls on its own, as a coin says per block, per 512-byte sector or per byte.
    fn read(&mut self, b: usize) -> Vec<u8> {
        let Block { may, loose } = &self.disk[b];
        let mut x = may.last().unwrap().clone();
        if *loose {
            let grain = [1, 512, BLOCK][self.rng.next(3) as usize];
            for at in (0..BLOCK).step_by(grain) {
                let y = &may[self.rng.next(may.len() as u64) as usize];
                x[at..at + grain].copy_from_slice(&y[at..at + grain]);
            }
        }
        x
    }
    fn burn(&mut self) -> Result<(), IoError> {
        if self.fuel == 0 {
            return Err(IoError);
        }
        self.fuel -= 1;
        Ok(())
    }
}

impl Disk for Sim {
    fn blocks(&self) -> u64 {
        self.0.borrow().disk.len() as u64
    }
    fn read(&self, b: u64) -> Result<Vec<u8>, IoError> {
        let mut s = self.0.borrow_mut();
        let mut x = s.read(b as usize);
        if s.rot && s.rng.next(4) == 0 {
            let k = if s.rng.next(2) == 0 { 4080 + s.rng.next(13) } else { s.rng.next(4093) } as usize;
            // the high bits only, or anything
            let high = s.rng.next(2) == 0;
            for y in &mut x[k..k + 4] {
                let r = s.rng.next(256) as u8;
                *y = if high { *y ^ (r & 0x80) } else { r };
            }
        }
        Ok(x)
    }
    fn write(&mut self, b: u64, data: &[u8]) -> Result<(), IoError> {
        let mut s = self.0.borrow_mut();
        let r = s.burn();
        s.writes += 1;
        s.pending.push(b as usize);
        let x = &mut s.disk[b as usize];
        x.may.push(data.to_vec());
        x.loose = false;
        r
    }
    fn flush(&mut self) -> Result<(), IoError> {
        let mut s = self.0.borrow_mut();
        s.burn()?;
        s.flushes += 1;
        for b in std::mem::take(&mut s.pending) {
            let may = &mut s.disk[b].may;
            may.drain(..may.len() - 1);
        }
        Ok(())
    }
}
