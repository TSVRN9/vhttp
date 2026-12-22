//! Runs the ring log on a device that crashes at any call, tears at any byte, lets writes land in any order and damages reads. The same soak as
//! the journal's (`crash.rs`); what a ring does not promise is here too.
use db_disk::disk::{Disk, IoError, BLOCK};
use db_disk::journal::Journal;
use db_disk::part::Part;
use db_disk::ring::Ring;
use db_disk::wal::WalError;

mod sim;
use sim::{Block, Sim};

const LOG: Part = Part { lo: 2, n: 26 };

/// What was opened how often, and with which end.
#[derive(Default, Debug)]
struct Seen {
    opened: u64,
    cut_open: u64,
    refused: u64,
    cut_turn: u64,
    turned: u64,
    grew: u64,
}

/// Opens until recovery gets through, with crashes on the way.
fn reopen(sim: &Sim, seen: &mut Seen) -> (Ring, Vec<Vec<u8>>) {
    loop {
        {
            let mut s = sim.0.borrow_mut();
            if s.rng.next(3) > 0 {
                s.crash();
            }
            s.fuel = if s.rng.next(2) == 0 { s.rng.next(LOG.n + 6) } else { u64::MAX };
        }
        let rot = sim.0.borrow().rot;
        match Ring::open(LOG, &mut sim.clone()) {
            Ok(r) => {
                seen.opened += 1;
                return r;
            }
            Err(WalError::Io) => seen.cut_open += 1,
            Err(WalError::Corrupt) => {
                assert!(rot, "recovery failed on a sound device");
                seen.refused += 1;
            }
            Err(WalError::Full) => unreachable!(),
        }
    }
}

fn soak(seed: u64, rot: bool, seen: &mut Seen) {
    let mut sim = Sim::zeros(29, rot, seed);
    // whatever the device held
    {
        let mut s = sim.0.borrow_mut();
        for b in 0..29 {
            let x = (0..BLOCK).map(|_| s.rng.next(256) as u8).collect();
            s.disk[b].may = vec![x];
        }
    }
    let mut w = Ring::create(LOG, &mut sim).unwrap();
    let mut all: Vec<Vec<u8>> = vec![vec![7; 5]];
    w.turn(&mut sim, &all).unwrap();
    let mut acked = 1;
    for _ in 0..40 {
        let fuel = sim.0.borrow_mut().rng.next(40);
        sim.0.borrow_mut().fuel = fuel;
        // the log that a turn under way puts in the place of this one
        let mut next: Option<Vec<Vec<u8>>> = None;
        for i in 0u8.. {
            let (what, len, many) = { let r = &mut sim.0.borrow_mut().rng; (r.next(8), r.next(9000), r.next(4)) };
            let r = match what {
                0..=3 => match w.append(&vec![i; len as usize]) {
                    Ok(()) => { all.push(vec![i; len as usize]); Ok(()) }
                    Err(WalError::Full) => Ok(()),
                    Err(e) => panic!("{e:?}"),
                },
                4..=6 => w.sync(&mut sim).map(|()| acked = all.len()),
                _ => {
                    let new: Vec<Vec<u8>> = (0..=many).map(|j| vec![i ^ 0x55; (len / (j + 1)) as usize]).collect();
                    match w.turn(&mut sim, &new) {
                        Ok(()) => {
                            seen.turned += 1;
                            acked = new.len();
                            all = new;
                            Ok(())
                        }
                        Err(WalError::Full) => Ok(()),
                        Err(_) => {
                            seen.cut_turn += 1;
                            next = Some(new);
                            Err(IoError)
                        }
                    }
                }
            };
            if r.is_err() {
                break;
            }
        }
        let (w2, recs) = reopen(&sim, seen);
        let old = recs[..] == all[..acked] || (next.is_none() && recs == all);
        assert!(old || next.as_ref() == Some(&recs), "seed {seed}: {} records, {acked} acknowledged of {}", recs.len(), all.len());
        if recs.len() > acked {
            seen.grew += 1;
        }
        w = w2;
        acked = recs.len();
        all = recs;
    }
}

#[test]
fn crashes_lose_nothing_acknowledged() {
    let mut seen = Seen::default();
    for seed in 1..=150 {
        soak(seed, false, &mut seen);
    }
    println!("{seen:?}");
    assert!(seen.cut_open > 500 && seen.cut_turn > 300 && seen.grew > 50 && seen.refused == 0, "{seen:?}");
}

#[test]
fn damaged_reads_change_nothing() {
    let mut seen = Seen::default();
    for seed in 1..=40 {
        soak(seed, true, &mut seen);
    }
    println!("{seen:?}");
    assert!(seen.refused > 100, "{seen:?}");
}

/// Many turns, so that the ring comes round often and in both phases.
#[test]
fn the_ring_comes_round() {
    let mut sim = Sim::zeros(29, false, 5);
    let mut w = Ring::create(LOG, &mut sim).unwrap();
    for i in 0..500u32 {
        let root = i.to_le_bytes().to_vec();
        w.turn(&mut sim, &vec![root.clone()]).unwrap();
        let more = vec![i as u8; (i as usize * 997) % 30000];
        w.append(&more).unwrap();
        w.sync(&mut sim).unwrap();
        let (w2, recs) = Ring::open(LOG, &mut sim).unwrap();
        assert!(recs == [root, more]);
        w = w2;
    }
}

/// A device with an old block somewhere in the log, as if it had lost a write. An older log is refused, or the log ends there: it has the records before that block's commit, and
/// that is not noticed. Never anything else.
#[test]
fn a_lost_write_ends_the_log() {
    let (mut refused, mut whole, mut short) = (0, 0, 0);
    for seed in 1..=40 {
        let mut sim = Sim::zeros(29, false, seed);
        let mut w = Ring::create(LOG, &mut sim).unwrap();
        let mut all = vec![vec![1]];
        w.turn(&mut sim, &all).unwrap();
        let now = |s: &Sim| -> Vec<Vec<u8>> { s.0.borrow().disk.iter().map(|b| b.may.last().unwrap().clone()).collect() };
        let mut past = vec![now(&sim)];
        for i in 0..30u8 {
            let (what, len) = { let r = &mut sim.0.borrow_mut().rng; (r.next(5), r.next(9000)) };
            let rec = vec![i; len as usize];
            if what == 0 || w.append(&rec).is_err() {
                all = vec![vec![i, 1]];
                w.turn(&mut sim, &all).unwrap();
            } else {
                w.sync(&mut sim).unwrap();
                all.push(rec);
            }
            let image = now(&sim);
            for b in LOG.lo as usize + 3..(LOG.lo + LOG.n) as usize {
                for old in past.iter().rev().map(|p| &p[b]).filter(|x| **x != image[b]).take(3) {
                    let disk = image.iter().enumerate().map(|(c, x)| Block { may: vec![if c == b { old.clone() } else { x.clone() }], loose: false }).collect();
                    match Ring::open(LOG, &mut Sim::new(disk, false, 1)) {
                        Ok((_, recs)) if recs == all => whole += 1,
                        Ok((_, recs)) => { assert!(all.starts_with(&recs)); short += 1; }
                        Err(e) => { assert_eq!(e, WalError::Corrupt); refused += 1; }
                    }
                }
            }
            past.push(image);
        }
    }
    println!("refused {refused}, whole {whole}, short {short}");
    assert!(refused > 20 && whole > 100 && short > 100, "{refused} {whole} {short}");
}

/// The same for the block that chooses which log counts and the two slots that say where a log starts: the last write of one of them lost. Without the choice the log
/// is what it was before the last turn. With a slot that is a turn old the log is refused, or, if nothing has been written over it, it is the one before that.
#[test]
fn a_lost_choice_or_slot() {
    let (mut back, mut older, mut refused, mut whole) = (0, 0, 0, 0);
    for seed in 1..=10 {
        let mut sim = Sim::zeros(29, false, seed);
        let mut w = Ring::create(LOG, &mut sim).unwrap();
        // the log as each turn left it when the next one came
        let mut logs = vec![vec![], vec![vec![1]]];
        w.turn(&mut sim, &logs[1]).unwrap();
        let now = |s: &Sim| -> Vec<Vec<u8>> { s.0.borrow().disk.iter().map(|b| b.may.last().unwrap().clone()).collect() };
        let mut past = vec![now(&sim)];
        for i in 0..60u8 {
            let (what, len) = { let r = &mut sim.0.borrow_mut().rng; (r.next(5), r.next(9000)) };
            let rec = vec![i; len as usize];
            if what == 0 || w.append(&rec).is_err() {
                logs.push(vec![vec![i, 1]]);
                w.turn(&mut sim, logs.last().unwrap()).unwrap();
            } else {
                w.sync(&mut sim).unwrap();
                logs.last_mut().unwrap().push(rec);
            }
            let image = now(&sim);
            let n = logs.len();
            for b in LOG.lo as usize..LOG.lo as usize + 3 {
                let Some(old) = past.iter().rev().map(|p| &p[b]).find(|x| **x != image[b]) else { continue };
                let disk = image.iter().enumerate().map(|(c, x)| Block { may: vec![if c == b { old.clone() } else { x.clone() }], loose: false }).collect();
                match Ring::open(LOG, &mut Sim::new(disk, false, 1)) {
                    Ok((_, recs)) if b == LOG.lo as usize => { assert!(recs == logs[n - 2]); back += 1; }
                    Ok((_, recs)) if recs == logs[n - 1] => whole += 1,
                    Ok((_, recs)) => { assert!(recs == logs[n - 3]); older += 1; }
                    Err(e) => { assert!(b != LOG.lo as usize && e == WalError::Corrupt); refused += 1; }
                }
            }
            past.push(image);
        }
    }
    println!("choice: back {back}; slot: back {older}, refused {refused}, whole {whole}");
    assert!(back > 100 && older > 20 && refused > 20 && whole > 100, "{back} {older} {refused} {whole}");
}

/// The write that lost says which slot counts: the log from before the turn is found.
#[test]
fn a_lost_choice_undoes_a_turn() {
    let mut sim = Sim::zeros(29, false, 1);
    let mut w = Ring::create(LOG, &mut sim).unwrap();
    w.turn(&mut sim, &vec![vec![1]]).unwrap();
    let old = sim.0.borrow().disk[2].may[0].clone();
    w.turn(&mut sim, &vec![vec![2]]).unwrap();
    w.append(&[3]).unwrap();
    w.sync(&mut sim).unwrap();
    sim.0.borrow_mut().disk[2].may = vec![old];
    let (_, recs) = Ring::open(LOG, &mut sim).unwrap();
    assert!(recs == [[1]]);
}

/// Writes and flushes, side by side with the journal's.
#[test]
fn what_a_commit_costs() {
    let part = Part { lo: 0, n: 2002 };
    let count = |s: &Sim| (s.0.borrow().writes, s.0.borrow().flushes);
    let (mut js, mut rs) = (Sim::zeros(2002, false, 1), Sim::zeros(2002, false, 1));
    let root = |g: u32| vec![(g % 0x7fff_ffff + 1).to_le_bytes().to_vec()];
    let mut j = Journal::create(part, &mut js).unwrap();
    println!("create: journal {:?}, ring {:?}", count(&js), { let r = Ring::create(part, &mut rs).unwrap(); drop(r); count(&rs) });
    let mut r = Ring::create(part, &mut rs).unwrap();
    let (a, b) = (count(&js), count(&rs));
    j.turn(&mut js, &root(j.gen_exec())).unwrap();
    r.turn(&mut rs, &root(r.gen_exec())).unwrap();
    let (c, d) = (count(&js), count(&rs));
    println!("turn, one small record: journal {:?}, ring {:?}", (c.0 - a.0, c.1 - a.1), (d.0 - b.0, d.1 - b.1));
    assert_eq!((d.0 - b.0, d.1 - b.1), (3, 2));
    for len in [100, 4000, 8200, 40_000, 400_000] {
        let x = vec![3u8; len];
        let (a, b) = (count(&js), count(&rs));
        j.append(&x).unwrap();
        j.sync(&mut js).unwrap();
        r.append(&x).unwrap();
        r.sync(&mut rs).unwrap();
        let (c, d) = (count(&js), count(&rs));
        println!("commit of {len} bytes: journal {:?}, ring {:?}", (c.0 - a.0, c.1 - a.1), (d.0 - b.0, d.1 - b.1));
        assert_eq!(c.1 - a.1, 2);
        assert_eq!((d.0 - b.0, d.1 - b.1), ((len as u64 + 4).div_ceil(3509), 1));
    }
    let (a, b) = (count(&js), count(&rs));
    let (mut j2, recs) = Journal::open(part, &mut js).unwrap();
    j2.turn(&mut js, &[root(j2.gen_exec()), recs[1..].to_vec()].concat()).unwrap();
    let (_, recs2) = Ring::open(part, &mut rs).unwrap();
    assert!(recs[1..] == recs2[1..]);
    let (c, d) = (count(&js), count(&rs));
    println!("open: journal, with its turn, {:?}, ring {:?}", (c.0 - a.0, c.1 - a.1), (d.0 - b.0, d.1 - b.1));
    assert_eq!(rs.blocks(), 2002);
}
