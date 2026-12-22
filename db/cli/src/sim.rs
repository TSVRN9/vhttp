//! A device that loses power, as the premise in docs/db/TRUSTED.md has it: every byte written since the last flush keeps its old value
//! or takes any that was written to it.
use db_disk::disk::{Disk, IoError, BLOCK};
use std::cell::RefCell;
use std::rc::Rc;

/// xorshift; never seed it with 0.
pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Rng {
        // neighbours should not run alike
        let mut r = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
        (0..4).for_each(|_| _ = r.below(1));
        r
    }

    pub fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) % n
    }

    /// True once in `n`.
    pub fn one_in(&mut self, n: u64) -> bool {
        self.below(n) == 0
    }

    pub fn pick<'a, T>(&mut self, s: &'a [T]) -> &'a T {
        &s[self.below(s.len() as u64) as usize]
    }
}

struct Machine {
    solid: Vec<Vec<u8>>,
    /// Writes since the last flush, in order.
    since: Vec<(usize, Vec<u8>)>,
    /// Writes and flushes until the power goes; `Some(0)`: it is gone.
    fuse: Option<u64>,
    /// One read in so many fails and nothing else happens.
    bad_reads: Option<u64>,
    read_failed: bool,
    rng: Rng,
}

/// A handle on the device; the handles share it, as opening a file again does.
#[derive(Clone)]
pub struct Sim(Rc<RefCell<Machine>>);

impl Sim {
    pub fn new(blocks: usize, seed: u64) -> Sim {
        let solid = vec![vec![0; BLOCK]; blocks];
        Sim(Rc::new(RefCell::new(Machine { solid, since: vec![], fuse: None, bad_reads: None, read_failed: false, rng: Rng::new(seed) })))
    }

    pub fn set_fuse(&self, ops: Option<u64>) {
        self.0.borrow_mut().fuse = ops;
    }

    pub fn set_bad_reads(&self, one_in: Option<u64>) {
        self.0.borrow_mut().bad_reads = one_in;
    }

    pub fn is_off(&self) -> bool {
        self.0.borrow().fuse == Some(0)
    }

    /// Whether a read failed since this was last asked, with the power on.
    pub fn read_failed(&self) -> bool {
        std::mem::take(&mut self.0.borrow_mut().read_failed)
    }

    /// The power comes back.
    pub fn crash(&self) {
        let m = &mut *self.0.borrow_mut();
        for (b, data) in std::mem::take(&mut m.since) {
            match m.rng.below(4) {
                0 => m.solid[b] = data,
                1 => (),
                // torn in two, as sectors are
                2 => {
                    let at = m.rng.below(BLOCK as u64) as usize;
                    let part = if m.rng.one_in(2) { 0..at } else { at..BLOCK };
                    m.solid[b][part.clone()].copy_from_slice(&data[part]);
                }
                _ => (0..BLOCK).for_each(|i| {
                    if m.rng.one_in(2) {
                        m.solid[b][i] = data[i]
                    }
                }),
            }
        }
        m.fuse = None;
    }
}

impl Machine {
    fn tick(&mut self) -> Result<(), IoError> {
        match &mut self.fuse {
            Some(0) => return Err(IoError),
            Some(n) => *n -= 1,
            None => return Ok(()),
        }
        if self.fuse == Some(0) { Err(IoError) } else { Ok(()) }
    }
}

impl Disk for Sim {
    fn blocks(&self) -> u64 {
        self.0.borrow().solid.len() as u64
    }

    fn read(&self, b: u64) -> Result<Vec<u8>, IoError> {
        let m = &mut *self.0.borrow_mut();
        if m.fuse == Some(0) {
            return Err(IoError);
        }
        if m.bad_reads.is_some_and(|n| m.rng.one_in(n)) {
            m.read_failed = true;
            return Err(IoError);
        }
        let last = m.since.iter().rev().find(|w| w.0 == b as usize);
        Ok(last.map_or_else(|| m.solid[b as usize].clone(), |w| w.1.clone()))
    }

    fn write(&mut self, b: u64, data: &[u8]) -> Result<(), IoError> {
        let m = &mut *self.0.borrow_mut();
        if m.fuse == Some(0) {
            return Err(IoError);
        }
        let r = m.tick();
        // the one that fails may still land
        m.since.push((b as usize, data.to_vec()));
        r
    }

    fn flush(&mut self) -> Result<(), IoError> {
        let m = &mut *self.0.borrow_mut();
        m.tick()?;
        for (b, data) in std::mem::take(&mut m.since) {
            m.solid[b] = data;
        }
        Ok(())
    }
}
