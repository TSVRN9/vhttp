//! `open` on bytes that are not, or no longer, a database: it answers or refuses, never panics, and what it opened is whole.
use db_disk::disk::{Disk, IoError, BLOCK};
use dbkv::db::{create, open, open_known, Db};
use dbspec::seams::DbError;
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

type Model = BTreeMap<Vec<u8>, Vec<u8>>;
type Blocks = Vec<Vec<u8>>;

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }
}

#[derive(Clone)]
struct Mem(Rc<RefCell<Blocks>>);

impl Mem {
    fn new(b: Blocks) -> Mem {
        Mem(Rc::new(RefCell::new(b)))
    }

    fn all(&self) -> Blocks {
        self.0.borrow().clone()
    }
}

impl Disk for Mem {
    fn blocks(&self) -> u64 {
        self.0.borrow().len() as u64
    }

    fn read(&self, b: u64) -> Result<Vec<u8>, IoError> {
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

fn zeros(n: usize) -> Blocks {
    vec![vec![0; BLOCK]; n]
}

fn contents(db: &mut Db<Mem>) -> Model {
    let t = db.begin().unwrap();
    let all = db.scan(t, b"", None).unwrap();
    db.abort(t);
    all.into_iter().collect()
}

/// Blocks of both logs, after the header, for batches of 60; the pages come after them.
const LOG: usize = 128;

/// A database's file, and every state it was in.
fn sample(rng: &mut Rng) -> (Blocks, Vec<Model>) {
    let f = Mem::new(zeros(1 + LOG + 150));
    let mut db = create(f.clone(), 60).unwrap_or_else(|e| panic!("{e:?}"));
    let mut m = Model::new();
    let mut states = vec![m.clone()];
    for _ in 0..25 {
        let t = db.begin().unwrap();
        for _ in 0..1 + rng.below(10) {
            let k = format!("k{}", rng.below(120)).into_bytes();
            if rng.below(3) == 0 {
                db.write(t, k.clone(), None);
                m.remove(&k);
            } else {
                let n = if rng.below(20) == 0 { rng.below(20_000) } else { rng.below(700) };
                let v = vec![rng.below(256) as u8; n as usize];
                db.write(t, k.clone(), Some(v.clone()));
                m.insert(k, v);
            }
        }
        db.commit(t).unwrap();
        states.push(m.clone());
    }
    (f.all(), states)
}

/// Opens; what opens reads whole, takes a write, and opens again to the same.
fn tries(f: &Blocks) -> Option<Model> {
    let f = Mem::new(f.clone());
    let mut db = match open(f.clone()) {
        Ok(d) => d,
        Err(_) => return None,
    };
    let found = contents(&mut db);
    let mut want = found.clone();
    let t = db.begin().unwrap();
    db.write(t, b"new".to_vec(), Some(b"1".to_vec()));
    match db.commit(t) {
        Ok(()) => {
            want.insert(b"new".to_vec(), b"1".to_vec());
        }
        Err(e) => assert!(matches!(e, DbError::Full | DbError::TooBig), "{e:?}"),
    }
    drop(db);
    let mut db = open(f).unwrap_or_else(|e| panic!("{:?}", e.why));
    assert_eq!(contents(&mut db), want);
    Some(found)
}

#[test]
fn both_opens_agree() {
    let (f, states) = sample(&mut Rng(3));
    assert_eq!(tries(&f).as_ref(), states.last());
    let mut db = open_known(Mem::new(f)).unwrap_or_else(|e| panic!("{:?}", e.why));
    assert_eq!(Some(&contents(&mut db)), states.last());
}

/// The three parts put together.
fn file(head: &[Vec<u8>], log: &[Vec<u8>], pages: &[Vec<u8>]) -> Blocks {
    [head, log, pages].concat()
}

#[test]
fn not_a_database() {
    let mut rng = Rng(11);
    let (f, _) = sample(&mut rng);
    let (head, rest) = f.split_at(1);
    let (log, pages) = rest.split_at(LOG);
    for n in [0, 1, 2, 3, 50] {
        assert!(tries(&zeros(n)).is_none());
        let mut noise = |n| -> Blocks { (0..n).map(|_| (0..BLOCK).map(|_| rng.below(256) as u8).collect()).collect() };
        assert!(tries(&noise(n)).is_none());
        // a good header, and noise or nothing behind it
        assert!(tries(&file(head, &noise(LOG), &noise(n))).is_none());
        assert!(tries(&file(head, &zeros(LOG), &noise(n))).is_none());
        assert!(tries(&file(head, &zeros(n), &[])).is_none());
        // a part of a database
        assert!(tries(&f[..n].to_vec()).is_none());
        assert!(tries(&file(head, log, &pages[..n.min(3)])).is_none());
    }
    assert!(tries(&file(head, pages, log)).is_none());
    assert!(tries(&file(&zeros(1), log, pages)).is_none());
    assert!(tries(&rest.to_vec()).is_none());
}

#[test]
fn damage_is_found_or_harmless() {
    std::thread::scope(|s| {
        for seed in 1..=4 {
            s.spawn(move || {
                let mut rng = Rng(seed * 104729);
                let (mut refused, mut opened) = (0, 0);
                for _ in 0..6 {
                    let (f, states) = sample(&mut rng);
                    for _ in 0..40 {
                        let mut f1 = f.clone();
                        let b = match rng.below(20) {
                            0 => 0,
                            1..=6 => 1 + rng.below(LOG as u64) as usize,
                            _ => 1 + LOG + rng.below((f.len() - 1 - LOG) as u64) as usize,
                        };
                        for _ in 0..1 + rng.below(3) {
                            f1[b][rng.below(BLOCK as u64) as usize] ^= 1 << rng.below(8);
                        }
                        // the log says twice where it ends, so not even there one block can hide a commit
                        match tries(&f1) {
                            Some(m) => {
                                assert!(Some(&m) == states.last(), "seed {seed}: block {b}: not the last state");
                                opened += 1;
                            }
                            None => refused += 1,
                        }
                    }
                }
                assert!(refused > 10 && opened > 10, "{refused} {opened}");
            });
        }
    });
}

/// Blocks as they were a while ago, as a drive leaves them that lost writes it had acknowledged: one of the log, or any number of the pages and
/// their tables. What opens is the last state.
#[test]
fn old_blocks_are_refused() {
    let mut rng = Rng(79);
    let (mut refused, mut opened) = (0, 0);
    for _ in 0..3 {
        let f = Mem::new(zeros(1 + LOG + 150));
        let mut db = create(f.clone(), 60).unwrap_or_else(|e| panic!("{e:?}"));
        let mut past = vec![f.all()];
        for i in 0..60u32 {
            let t = db.begin().unwrap();
            for _ in 0..1 + rng.below(6) {
                db.write(t, format!("k{}", rng.below(60)).into_bytes(), Some(vec![i as u8; rng.below(3000) as usize]));
            }
            db.commit(t).unwrap();
            let now = f.all();
            if i % 3 == 0 {
                let want = contents(&mut db);
                for _ in 0..12 {
                    let mut g = now.clone();
                    let old = &past[rng.below(past.len() as u64) as usize];
                    if rng.below(2) == 0 {
                        let b = 1 + rng.below(LOG as u64) as usize;
                        g[b] = old[b].clone();
                    } else {
                        let one_in = 1 + rng.below(60);
                        (1 + LOG..g.len()).for_each(|b| if rng.below(one_in) == 0 { g[b] = old[b].clone() });
                    }
                    if g != now {
                        match tries(&g) {
                            Some(m) => { assert!(m == want, "after commit {i}"); opened += 1 }
                            None => refused += 1,
                        }
                    }
                }
            }
            past.push(now);
        }
    }
    assert!(refused > 50 && opened > 50, "{refused} {opened}");
}

/// Whole blocks with good checksums, in the wrong place or from another time.
#[test]
fn blocks_moved() {
    let mut rng = Rng(77);
    let mut opened = 0;
    for _ in 0..4 {
        let (f, _) = sample(&mut rng);
        let (g, _) = sample(&mut rng);
        tries(&file(&f[..1], &f[1..1 + LOG], &g[1 + LOG..]));
        tries(&file(&f[..1], &g[1..1 + LOG], &f[1 + LOG..]));
        for _ in 0..60 {
            let mut f1 = f.clone();
            let from = if rng.below(2) == 0 { &f } else { &g };
            let n = f.len() as u64;
            f1[rng.below(n) as usize] = from[rng.below(n) as usize].clone();
            opened += tries(&f1).is_some() as u32;
        }
    }
    assert!(opened > 0);
}

/// A block of the same file in the place of another: refused, or it was a place that nothing is read from.
#[test]
fn misplaced_is_refused() {
    let mut rng = Rng(78);
    let mut refused = 0;
    for _ in 0..4 {
        let (f, states) = sample(&mut rng);
        let n = f.len() as u64;
        for _ in 0..120 {
            let (b, c) = (rng.below(n) as usize, rng.below(n) as usize);
            let mut f1 = f.clone();
            f1[c] = f[b].clone();
            match tries(&f1) {
                Some(m) => assert_eq!(Some(&m), states.last(), "block {b} at {c}"),
                None => refused += 1,
            }
        }
    }
    assert!(refused > 0);
}
