//! Runs the compiled code on `dbos`'s disk, whose crashes leave old, new, torn or garbage blocks: what is proved, seen from
//! outside Verus.
use db_disk::crc::Crc;
use db_disk::store::{self, Pages};
use db_disk::wal::{Wal, WalError};
use dbos::sim::{Rng, SimDisk};
use dbspec::disk::BLOCK;
use dbspec::seams::{DbError, PageStore};

#[test]
fn crc32c_known_answers() {
    let c = Crc::new();
    // RFC 3720 B.4 and the usual check string
    assert_eq!(c.crc32c(b"123456789", 9), 0xE306_9283);
    assert_eq!(c.crc32c(&[0; 32], 32), 0x8A91_36AA);
    assert_eq!(c.crc32c(&[0xff; 32], 32), 0x62A8_AB43);
}

/// The disk after a crash: of the machine, or of the process alone, which loses nothing.
fn after_crash(disk: &SimDisk, rng: &mut Rng) -> SimDisk {
    if rng.below(4) == 0 {
        disk.fail_after(u64::MAX);
        disk.clone()
    } else {
        disk.crash(rng)
    }
}

/// Recovers with `open`, crashing again on the way now and then.
fn reopen<T>(mut disk: SimDisk, rng: &mut Rng, open: impl Fn(SimDisk) -> Option<T>) -> (SimDisk, T) {
    loop {
        disk = after_crash(&disk, rng);
        if rng.below(2) == 0 {
            disk.fail_after(rng.below(6));
        }
        if let Some(t) = open(disk.clone()) {
            return (disk, t);
        }
    }
}

const LOG: (u64, u64) = (3, 24);

fn wal_soak(seed: u64) {
    let mut rng = Rng(seed);
    let mut disk = SimDisk::new(30);
    let mut w = Wal::create(disk.clone(), LOG.0, LOG.1).ok().unwrap();
    let (mut all, mut acked): (Vec<Vec<u8>>, usize) = (vec![], 0);
    for _ in 0..30 {
        disk.fail_after(rng.below(40));
        let mut resetting = false;
        for i in 0u8.. {
            let ok = match rng.below(8) {
                0..=3 => {
                    let rec = vec![i; rng.below(9000) as usize];
                    match w.append(&rec) {
                        Ok(()) => all.push(rec),
                        Err(e) => assert!(e == WalError::Full),
                    }
                    true
                }
                4..=6 => w.sync().map(|()| acked = all.len()).is_ok(),
                _ => {
                    resetting = w.reset().is_err();
                    if !resetting {
                        all.drain(..acked);
                        acked = 0;
                    }
                    !resetting
                }
            };
            if !ok {
                break;
            }
        }
        let (d, (w2, recs)) = reopen(disk, &mut rng, |d| match Wal::open(d, LOG.0, LOG.1) {
            Ok(r) => Some(r),
            Err(e) => {
                assert!(e == WalError::Io, "seed {seed}: recovery refused the log");
                None
            }
        });
        assert!(
            (recs.len() >= acked && all.starts_with(&recs)) || (resetting && recs.is_empty()),
            "seed {seed}: {} records, {acked} acknowledged of {}",
            recs.len(),
            all.len()
        );
        (disk, w, acked, all) = (d, w2, recs.len(), recs);
    }
}

fn contents(s: &Pages<SimDisk>) -> Vec<Vec<u8>> {
    (0..s.page_count()).map(|i| s.read(i).ok().expect("a page fails its checksum")).collect()
}

fn pages_soak(seed: u64) {
    let mut rng = Rng(seed);
    let mut disk = SimDisk::new(40);
    let mut s = store::format(disk.clone(), 20).ok().unwrap();
    let mut now = contents(&s);
    for round in 0..30u8 {
        disk.fail_after(rng.below(60));
        let mut next;
        loop {
            // 7 is half of what a log of 20 blocks holds
            let ws: Vec<(u64, Vec<u8>)> =
                (0..rng.below(8)).map(|k| (rng.below(s.page_count()), vec![round ^ k as u8 ^ rng.next() as u8; BLOCK])).collect();
            next = now.clone();
            for (i, x) in &ws {
                next[*i as usize] = x.clone();
            }
            if s.commit(&ws).is_err() {
                break;
            }
            now = next;
        }
        let (d, s2) = reopen(disk, &mut rng, |d| match store::open(d) {
            Ok(s) => Some(s),
            Err(e) => {
                assert!(matches!(e, DbError::Io), "seed {seed}: recovery refused the disk");
                None
            }
        });
        let found = contents(&s2);
        assert!(found == now || found == next, "seed {seed}: neither the pages before the commit nor those after it");
        (disk, s, now) = (d, s2, found);
    }
}

#[test]
fn wal_keeps_what_it_acknowledged() {
    (1..=40).for_each(wal_soak);
}

#[test]
fn commits_are_atomic_and_durable() {
    (1..=40).for_each(pages_soak);
}

#[test]
fn format_refuses_a_disk_too_small() {
    assert!(matches!(store::format(SimDisk::new(3), 4), Err(DbError::TooBig)));
}
