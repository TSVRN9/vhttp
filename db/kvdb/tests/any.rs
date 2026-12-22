//! `open` on bytes that are not, or no longer, a database: it answers or refuses, never panics, and what it opened is whole.
use db_disk::disk::{Disk, IoError, BLOCK};
use dbkv::db::{create, open, open_known, Db};
use dbspec::seams::DbError;
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

type Model = BTreeMap<Vec<u8>, Vec<u8>>;
type Blocks = Vec<Vec<u8>>;

/// Blocks of the file: a header, `LOG` of log, pages.
const LOG: usize = 60;
const ALL: usize = 211;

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

/// A database's file, and every state it was in.
fn sample(rng: &mut Rng) -> (Blocks, Vec<Model>) {
    let f = Mem::new(zeros(ALL));
    let mut db = create(f.clone(), LOG as u64).unwrap_or_else(|e| panic!("{e:?}"));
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
    let mut db = open(f).unwrap_or_else(|e| panic!("{:?}", e.err));
    assert_eq!(contents(&mut db), want);
    Some(found)
}

#[test]
fn both_opens_agree() {
    let (f, states) = sample(&mut Rng(3));
    assert_eq!(tries(&f).as_ref(), states.last());
    let mut db = open_known(Mem::new(f)).unwrap_or_else(|e| panic!("{:?}", e.err));
    assert_eq!(Some(&contents(&mut db)), states.last());
}

#[test]
fn not_a_database() {
    let mut rng = Rng(11);
    for n in [0, 1, 2, 3, 4, 5, 50, ALL] {
        assert!(tries(&zeros(n)).is_none());
        let noise: Blocks = (0..n).map(|_| (0..BLOCK).map(|_| rng.below(256) as u8).collect()).collect();
        assert!(tries(&noise).is_none());
    }
    let (f, _) = sample(&mut rng);
    // cut short, without its header, without its log, without its pages
    assert!(tries(&f[..LOG].to_vec()).is_none());
    for r in [0..1, 1..1 + LOG, 1 + LOG..ALL] {
        let mut g = f.clone();
        for b in r.clone() {
            g[b] = vec![0; BLOCK];
        }
        if let Some(m) = tries(&g) {
            // the log is the truth for what it holds, so pages it covers may be missing
            assert!(r.start > LOG, "{r:?}: {} entries", m.len());
        }
    }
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
                        let mut g = f.clone();
                        let b = match rng.below(12) {
                            0 => 0,
                            1..=4 => 1 + rng.below(LOG as u64) as usize,
                            _ => 1 + LOG + rng.below((ALL - 1 - LOG) as u64) as usize,
                        };
                        for _ in 0..1 + rng.below(3) {
                            g[b][rng.below(BLOCK as u64) as usize] ^= 1 << rng.below(8);
                        }
                        // a damaged log can end early: then an earlier state is found, but always one that was
                        match tries(&g) {
                            Some(m) => {
                                assert!(states.contains(&m), "seed {seed}: a state that never was");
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

/// Whole blocks with good checksums, in the wrong place or from another time.
#[test]
fn blocks_moved() {
    let mut rng = Rng(77);
    let mut opened = 0;
    for _ in 0..4 {
        let (f, _) = sample(&mut rng);
        let (f2, _) = sample(&mut rng);
        tries(&[&f[..1 + LOG], &f2[1 + LOG..]].concat());
        tries(&[&f2[..1 + LOG], &f[1 + LOG..]].concat());
        for _ in 0..60 {
            let mut g = f.clone();
            let from = if rng.below(2) == 0 { &f } else { &f2 };
            g[rng.below(ALL as u64) as usize] = from[rng.below(ALL as u64) as usize].clone();
            opened += tries(&g).is_some() as u32;
        }
    }
    assert!(opened > 0);
}
