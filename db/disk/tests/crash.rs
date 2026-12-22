//! Runs the shipped code on a device that crashes: it shows that the contract of `Disk` can be met by a device that tears,
//! reorders, fails and damages reads as the model says, and that the compiled code behaves as proved.
use db_disk::crc::Crc;
use db_disk::disk::{Disk, IoError, BLOCK};
use db_disk::part::Part;
use db_disk::wal::{Wal, WalError};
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

struct State {
    durable: Vec<Vec<u8>>,
    /// Writes since the last flush, oldest first.
    pending: Vec<(usize, Vec<u8>)>,
    /// Calls until the power fails.
    fuel: u64,
    rot: bool,
    rng: Rng,
}

#[derive(Clone)]
struct Sim(Rc<RefCell<State>>);

impl State {
    /// Every pending byte falls on its own, as a coin says per write, per 512-byte sector or per byte.
    fn crash(&mut self) {
        let grain = [1, 512, BLOCK][self.rng.next(3) as usize];
        for (b, data) in std::mem::take(&mut self.pending) {
            for at in (0..BLOCK).step_by(grain) {
                if self.rng.next(2) == 1 {
                    self.durable[b][at..at + grain].copy_from_slice(&data[at..at + grain]);
                }
            }
        }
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
        self.0.borrow().durable.len() as u64
    }
    fn read(&self, b: u64) -> Result<Vec<u8>, IoError> {
        let mut s = self.0.borrow_mut();
        let mut x = s.pending.iter().rev().find(|w| w.0 == b as usize).map_or_else(|| s.durable[b as usize].clone(), |w| w.1.clone());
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
        s.pending.push((b as usize, data.to_vec()));
        r
    }
    fn flush(&mut self) -> Result<(), IoError> {
        let mut s = self.0.borrow_mut();
        s.burn()?;
        for (b, d) in std::mem::take(&mut s.pending) {
            s.durable[b] = d;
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
const LOG: Part = Part { lo: 2, n: 12 };

/// Opens until recovery gets through, with crashes during recovery on the way.
fn reopen(sim: &Sim) -> (Wal, Vec<Vec<u8>>) {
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
        match Wal::open(LOG, &mut sim.clone()) {
            Ok(r) => return r,
            Err(WalError::Io) => {}
            Err(WalError::Corrupt) => assert!(rot, "recovery failed on a sound device"),
            Err(WalError::Full) => unreachable!(),
        }
    }
}

fn soak(seed: u64, rot: bool) {
    let state = State { durable: vec![vec![0; BLOCK]; 15], pending: vec![], fuel: u64::MAX, rot, rng: Rng(seed) };
    let mut sim = Sim(Rc::new(RefCell::new(state)));
    let mut w = Wal::create(LOG, &mut sim).unwrap();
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
                    w.reset(&mut sim).map(|()| { all.drain(..acked); acked = 0; resetting = false; })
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

#[test]
fn damaged_reads_change_nothing() {
    for seed in 1..=30 {
        soak(seed, true);
    }
}
