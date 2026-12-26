//! A device that loses power, as the premise in docs/db/TRUSTED.md has it: every byte written since the last flush keeps its old value
//! or takes any that was written to it. And one that is worse than the premise: it says a write was done that was not (`lie`), and has
//! blocks as they were a while ago (`fork`, `age`).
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

/// Which writes are lost although the device says they are done. The log ends before block `log`.
#[derive(Clone, Copy)]
pub enum Lie {
    /// One of the log's, after so many of them.
    Log(u64),
    /// One in so many of all the others.
    Pages(u64),
}

/// How many former contents of a block are kept.
const PAST: usize = 4;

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
    /// What each block held before, the latest last.
    past: Vec<Vec<Vec<u8>>>,
    lie: Option<Lie>,
    log: usize,
    lost: u64,
}

/// A handle on the device; the handles share it, as opening a file again does.
#[derive(Clone)]
pub struct Sim(Rc<RefCell<Machine>>);

impl Sim {
    pub fn new(blocks: usize, seed: u64) -> Sim {
        let solid = vec![vec![0; BLOCK]; blocks];
        Sim(Rc::new(RefCell::new(Machine {
            solid,
            since: vec![],
            fuse: None,
            bad_reads: None,
            read_failed: false,
            rng: Rng::new(seed),
            past: vec![vec![]; blocks],
            lie: None,
            log: 0,
            lost: 0,
        })))
    }

    pub fn set_fuse(&self, ops: Option<u64>) {
        self.0.borrow_mut().fuse = ops;
    }

    pub fn set_bad_reads(&self, one_in: Option<u64>) {
        self.0.borrow_mut().bad_reads = one_in;
    }

    /// From now on some writes are lost.
    pub fn lie(&self, log: usize, lie: Lie) {
        let m = &mut *self.0.borrow_mut();
        (m.log, m.lie) = (log, Some(lie));
    }

    /// How many were, that would have changed something.
    pub fn lost(&self) -> u64 {
        self.0.borrow().lost
    }

    /// Another device with what this one holds: all of it, or what a power cut now would leave.
    pub fn fork(&self, cut: bool, seed: u64) -> Sim {
        let m = self.0.borrow();
        let new = Sim(Rc::new(RefCell::new(Machine {
            solid: m.solid.clone(),
            since: m.since.clone(),
            fuse: None,
            bad_reads: None,
            read_failed: false,
            rng: Rng::new(seed),
            past: m.past.clone(),
            lie: None,
            log: m.log,
            lost: 0,
        })));
        if !cut {
            new.0.borrow_mut().land();
        }
        new.crash();
        new
    }

    /// The blocks from `lo` on that were written more than once.
    pub fn written(&self, lo: usize) -> Vec<usize> {
        let m = self.0.borrow();
        (lo..m.past.len()).filter(|&b| m.past[b].len() > 1).collect()
    }

    /// Block `b` is as it was some writes ago. False: it was never written, or that is what it is.
    pub fn age(&self, b: usize) -> bool {
        let m = &mut *self.0.borrow_mut();
        if m.past[b].is_empty() {
            return false;
        }
        let old = m.rng.pick(&m.past[b]).clone();
        let new = old != m.solid[b];
        m.solid[b] = old;
        new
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
    /// Everything written is durable.
    fn land(&mut self) {
        for (b, data) in std::mem::take(&mut self.since) {
            let old = std::mem::replace(&mut self.solid[b], data);
            let past = &mut self.past[b];
            if past.last() != Some(&old) {
                past.push(old);
                if past.len() > PAST {
                    past.remove(0);
                }
            }
        }
    }

    /// The device keeps silent about a write to `b` that it does not make.
    fn lies(&mut self, b: usize) -> bool {
        match &mut self.lie {
            Some(Lie::Log(n)) if b < self.log => {
                *n = n.saturating_sub(1);
                *n == 0
            }
            Some(Lie::Pages(n)) if b >= self.log => {
                let n = *n;
                self.rng.one_in(n)
            }
            _ => false,
        }
    }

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
        if r.is_ok() && m.lies(b as usize) {
            let last = m.since.iter().rev().find(|w| w.0 == b as usize).map_or(&m.solid[b as usize], |w| &w.1);
            if last != data {
                m.lost += 1;
                if let Some(Lie::Log(_)) = m.lie {
                    m.lie = None;
                }
            }
            return r;
        }
        // the one that fails may still land
        m.since.push((b as usize, data.to_vec()));
        r
    }

    fn flush(&mut self) -> Result<(), IoError> {
        let m = &mut *self.0.borrow_mut();
        m.tick()?;
        m.land();
        Ok(())
    }
}
