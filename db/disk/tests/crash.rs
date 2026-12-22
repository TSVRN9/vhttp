//! Runs the shipped code on a device that crashes: it shows that the contract of `Disk` can be met by a device that tears,
//! reorders, fails and damages reads as the model says, and that the compiled code behaves as proved.
use db_disk::crc::Crc;
use db_disk::disk::{Disk, IoError, BLOCK};
use db_disk::part::Part;
use db_disk::journal::Journal;
use db_disk::wal::WalError;
use std::cell::RefCell;
use std::rc::Rc;

/// xorshift64
struct Rng(u64);
impl Rng {
    fn next(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }
}

/// A block: what is durable and the writes since, oldest first. After a crash (`loose`) every read finds a mix of them, each its
/// own, until the block is written again.
struct Block {
    may: Vec<Vec<u8>>,
    loose: bool,
}

struct State {
    disk: Vec<Block>,
    /// Blocks written since the last flush.
    pending: Vec<usize>,
    /// Calls until the power fails.
    fuel: u64,
    rot: bool,
    rng: Rng,
}

#[derive(Clone)]
struct Sim(Rc<RefCell<State>>);

impl State {
    fn crash(&mut self) {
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
            for y in &mut x[k..k + 4] {
                *y = s.rng.next(256) as u8;
            }
        }
        Ok(x)
    }
    fn write(&mut self, b: u64, data: &[u8]) -> Result<(), IoError> {
        let mut s = self.0.borrow_mut();
        let r = s.burn();
        s.pending.push(b as usize);
        let x = &mut s.disk[b as usize];
        x.may.push(data.to_vec());
        x.loose = false;
        r
    }
    fn flush(&mut self) -> Result<(), IoError> {
        let mut s = self.0.borrow_mut();
        s.burn()?;
        for b in std::mem::take(&mut s.pending) {
            let may = &mut s.disk[b].may;
            may.drain(..may.len() - 1);
        }
        Ok(())
    }
}

#[test]
fn crc32c_known_answers() {
    let c = Crc::new();
    // RFC 3720 B.4 and the usual check string
    assert_eq!(c.crc32c(b"123456789", 9), 0xE306_9283);
    assert_eq!(c.crc32c(&[0; 32], 32), 0x8A91_36AA);
    assert_eq!(c.crc32c(&[0xff; 32], 32), 0x62A8_AB43);
}

/// The log's blocks on the device.
const LOG: Part = Part { lo: 2, n: 26 };

/// The records with their root, which names the next generation, in front.
fn rooted(w: &Journal, all: &[Vec<u8>]) -> Vec<Vec<u8>> {
    let g = w.gen_exec() % 0x7fff_ffff + 1;
    [&[g.to_le_bytes().to_vec()], all].concat()
}

/// Opens until recovery gets through, with crashes during recovery on the way.
fn reopen(sim: &Sim) -> (Journal, Vec<Vec<u8>>) {
    loop {
        {
            let mut s = sim.0.borrow_mut();
            // a crash of the process alone keeps what the OS holds
            if s.rng.next(3) > 0 {
                s.crash();
            }
            s.fuel = if s.rng.next(2) == 0 { s.rng.next(8) } else { u64::MAX };
        }
        let rot = sim.0.borrow().rot;
        match Journal::open(LOG, &mut sim.clone()) {
            Ok((mut w, mut recs)) => {
                recs.remove(0);
                match w.turn(&mut sim.clone(), &rooted(&w, &recs)) {
                    Ok(()) => return (w, recs),
                    Err(e) => assert_eq!(e, WalError::Io),
                }
            }
            Err(WalError::Io) => {}
            Err(WalError::Corrupt) => assert!(rot, "recovery failed on a sound device"),
            Err(WalError::Full) => unreachable!(),
        }
    }
}

fn soak(seed: u64, rot: bool) {
    let disk = (0..29).map(|_| Block { may: vec![vec![0; BLOCK]], loose: false }).collect();
    let state = State { disk, pending: vec![], fuel: u64::MAX, rot, rng: Rng(seed) };
    let mut sim = Sim(Rc::new(RefCell::new(state)));
    let mut w = Journal::create(LOG, &mut sim).unwrap();
    w.turn(&mut sim, &rooted(&w, &[])).unwrap();
    let (mut all, mut acked): (Vec<Vec<u8>>, usize) = (vec![], 0);
    for _ in 0..40 {
        let fuel = sim.0.borrow_mut().rng.next(24);
        sim.0.borrow_mut().fuel = fuel;
        let mut resetting = false;
        for i in 0u8.. {
            let (what, len) = { let r = &mut sim.0.borrow_mut().rng; (r.next(8), r.next(9000)) };
            let r = match what {
                0..=3 => match w.append(&vec![i; len as usize]) {
                    Ok(()) => { all.push(vec![i; len as usize]); Ok(()) }
                    Err(WalError::Full) => Ok(()),
                    Err(e) => panic!("{e:?}"),
                },
                4..=6 => w.sync(&mut sim).map(|()| acked = all.len()),
                _ => {
                    resetting = true;
                    // what waits for a sync is kept out of it
                    if acked == all.len() {
                        w.turn(&mut sim, &rooted(&w, &[])).map(|()| { all.clear(); acked = 0; resetting = false; }).map_err(|_| IoError)
                    } else {
                        resetting = false;
                        Ok(())
                    }
                }
            };
            if r.is_err() {
                break;
            }
        }
        let (w2, recs) = reopen(&sim);
        assert!(
            (recs.len() >= acked && all.starts_with(&recs)) || (resetting && recs.is_empty()),
            "seed {seed}: {} records, {acked} acknowledged of {}", recs.len(), all.len()
        );
        w = w2;
        acked = recs.len();
        all = recs;
    }
}

#[test]
fn crashes_lose_nothing_acknowledged() {
    for seed in 1..=60 {
        soak(seed, false);
    }
}

/// Any one block of the log put back to what it held before, as if its last write or the last few had been lost: every record is found, or the
/// log is refused.
#[test]
fn lost_writes_are_found() {
    let (mut refused, mut whole) = (0, 0);
    for seed in 1..=40 {
        let disk = (0..29).map(|_| Block { may: vec![vec![0; BLOCK]], loose: false }).collect();
        let mut sim = Sim(Rc::new(RefCell::new(State { disk, pending: vec![], fuel: u64::MAX, rot: false, rng: Rng(seed) })));
        let mut w = Journal::create(LOG, &mut sim).unwrap();
        w.turn(&mut sim, &rooted(&w, &[])).unwrap();
        let mut all: Vec<Vec<u8>> = vec![];
        let now = |s: &Sim| -> Vec<Vec<u8>> { s.0.borrow().disk.iter().map(|b| b.may.last().unwrap().clone()).collect() };
        let mut past = vec![now(&sim)];
        for i in 0..30u8 {
            let (what, len) = { let r = &mut sim.0.borrow_mut().rng; (r.next(5), r.next(9000)) };
            let rec = vec![i; len as usize];
            if what == 0 || w.append(&rec).is_err() {
                w.turn(&mut sim, &rooted(&w, &[])).unwrap();
                all.clear();
            } else {
                w.sync(&mut sim).unwrap();
                all.push(rec);
            }
            let image = now(&sim);
            for b in LOG.lo as usize..(LOG.lo + LOG.n) as usize {
                let Some(old) = past.iter().rev().map(|p| &p[b]).find(|x| **x != image[b]) else { continue };
                let disk = image.iter().enumerate().map(|(c, x)| Block { may: vec![if c == b { old.clone() } else { x.clone() }], loose: false }).collect();
                let mut one = Sim(Rc::new(RefCell::new(State { disk, pending: vec![], fuel: u64::MAX, rot: false, rng: Rng(1) })));
                match Journal::open(LOG, &mut one) {
                    Ok((_, recs)) if recs[1..] == all[..] => whole += 1,
                    // an old root: the file's tables tell, not the log
                    Ok((_, recs)) if recs[0] != past_root(&w) => (),
                    Ok((_, recs)) => panic!("seed {seed}, block {b}: {} records of {}", recs.len() - 1, all.len()),
                    Err(e) => {
                        assert_eq!(e, WalError::Corrupt);
                        refused += 1;
                    }
                }
            }
            past.push(image);
        }
    }
    assert!(refused > 100 && whole > 100, "{refused} {whole}");
}

fn past_root(w: &Journal) -> Vec<u8> {
    w.gen_exec().to_le_bytes().to_vec()
}

#[test]
fn damaged_reads_change_nothing() {
    for seed in 1..=30 {
        soak(seed, true);
    }
}
