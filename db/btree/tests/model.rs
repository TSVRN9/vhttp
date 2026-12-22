//! The tree against `std`'s `BTreeMap` on random operations, with real page operations counted and store failures injected.
//! The proofs carry the guarantee; this runs the compiled code once.
use dbtree::btree::BTree;
use dbtree::store::{PageStore, PAGE};
use std::collections::BTreeMap;
use std::ops::Bound::{Excluded, Included};

#[derive(Clone, Default)]
struct Counting {
    pages: BTreeMap<u64, Vec<u8>>,
    next: u64,
    reads: u64,
    writes: u64,
    /// Fail the operation after this many more.
    fuse: Option<u64>,
}

impl Counting {
    fn tick(&mut self) -> Result<(), ()> {
        match &mut self.fuse {
            Some(0) => Err(()),
            Some(n) => {
                *n -= 1;
                Ok(())
            }
            None => Ok(()),
        }
    }
}

impl PageStore for Counting {
    type Err = ();
    type Base = ();
    fn read(&mut self, id: u64) -> Result<std::sync::Arc<Vec<u8>>, ()> {
        self.reads += 1;
        self.tick()?;
        Ok(std::sync::Arc::new(self.pages[&id].clone()))
    }
    fn write(&mut self, id: u64, data: Vec<u8>) -> Result<(), ()> {
        self.writes += 1;
        self.tick()?;
        assert_eq!(data.len(), PAGE);
        *self.pages.get_mut(&id).unwrap() = data;
        Ok(())
    }
    fn alloc(&mut self) -> Result<u64, ()> {
        self.writes += 1;
        self.tick()?;
        self.next += 1;
        self.pages.insert(self.next, vec![0xa5; PAGE]);
        Ok(self.next)
    }
    fn free(&mut self, id: u64) -> Result<(), ()> {
        self.writes += 1;
        self.tick()?;
        self.pages.remove(&id).unwrap();
        Ok(())
    }
}

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }
    fn bytes(&mut self, n: u64) -> Vec<u8> {
        (0..n).map(|_| self.below(256) as u8).collect()
    }
}

fn lg(n: usize) -> u64 {
    (n as u64).checked_ilog2().unwrap_or(0) as u64
}

fn scan_all(t: &BTree, s: &mut Counting, n: usize, from: &[u8], to: Option<&[u8]>) -> Vec<(Vec<u8>, Vec<u8>)> {
    let (mut all, mut at) = (Vec::new(), from.to_vec());
    loop {
        let r0 = s.reads;
        let b = t.scan(s, &at, to).unwrap();
        assert!(s.reads - r0 <= 2 * lg(n) + 2);
        all.extend(b.entries);
        match b.next {
            Some(k) => at = k,
            None => return all,
        }
    }
}

/// `max_key`, `max_val`: sizes drawn; `keys`: how many distinct keys.
fn run(seed: u64, ops: u64, keys: u64, max_key: u64, max_val: u64) {
    let mut g = Rng(seed);
    let pool: Vec<Vec<u8>> = (0..keys).map(|_| { let n = g.below(max_key + 1); g.bytes(n) }).collect();
    let mut s = Counting::default();
    let mut t = BTree::create(&mut s).unwrap();
    let mut m: BTreeMap<Vec<u8>, Vec<u8>> = BTreeMap::new();
    for op in 0..ops {
        // grow for the first half, shrink for the second
        let put = g.below(10) < if op < ops / 2 { 7 } else { 2 };
        let k = pool[g.below(keys) as usize].clone();
        let (n, saved) = (m.len(), (g.below(8) == 0).then(|| s.clone()));
        if saved.is_some() {
            s.fuse = Some(g.below(12));
        }
        let (r0, w0) = (s.reads, s.writes);
        let v = put.then(|| { let n = g.below(max_val.min(1018 - k.len() as u64) + 1); g.bytes(n) });
        let r = match &v {
            Some(v) => t.put(&mut s, &k, v.clone()).map_err(|_| ()),
            None => t.delete(&mut s, &k),
        };
        assert!(s.reads - r0 <= 2 * lg(n) + 2 && s.writes - w0 <= 5 * lg(n) + 6);
        s.fuse = None;
        match r {
            Ok(old) => assert_eq!(old, match v { Some(v) => m.insert(k.clone(), v), None => m.remove(&k) }),
            Err(()) => s = saved.unwrap(),
        }
        let r0 = s.reads;
        assert_eq!(t.get(&mut s, &k).unwrap().as_ref(), m.get(&k));
        assert!(s.reads - r0 <= lg(m.len()) + 1);
        if op % 97 == 0 {
            let (a, b) = (&pool[g.below(keys) as usize], &pool[g.below(keys) as usize]);
            let got = scan_all(&t, &mut s, m.len(), a, Some(b));
            let want: Vec<_> = if a < b { m.range::<Vec<u8>, _>((Included(a), Excluded(b))).map(|(k, v)| (k.clone(), v.clone())).collect() } else { vec![] };
            assert_eq!(got, want);
            let all: Vec<_> = m.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
            assert_eq!(scan_all(&t, &mut s, m.len(), &[], None), all);
        }
    }
    for k in m.keys().cloned().collect::<Vec<_>>() {
        t.delete(&mut s, &k).unwrap();
    }
    assert_eq!(s.pages.len(), 1);
    t.destroy(&mut s).unwrap();
    assert!(s.pages.is_empty());
}

#[test]
fn small_entries() {
    run(1, 12_000, 4_000, 24, 40);
}

#[test]
fn largest_entries() {
    run(2, 6_000, 1_500, 511, 1018);
}

#[test]
fn long_keys_no_values() {
    run(3, 8_000, 3_000, 511, 0);
}

#[test]
fn too_big_changes_nothing() {
    let mut s = Counting::default();
    let mut t = BTree::create(&mut s).unwrap();
    let w = s.writes;
    assert!(t.put(&mut s, &[0; 512], vec![]).is_err());
    assert!(t.put(&mut s, &[0; 511], vec![0; 508]).is_err());
    assert_eq!(s.writes, w);
    assert_eq!(t.put(&mut s, &[0; 511], vec![7; 507]).map_err(|_| ()), Ok(None));
}

#[test]
fn mem_store() {
    let mut s = dbtree::mem::MemStore::new();
    let mut t = BTree::create(&mut s).map_err(|_| ()).unwrap();
    for i in 0..5_000u32 {
        assert!(matches!(t.put(&mut s, &i.to_be_bytes(), vec![1; 9]), Ok(None)));
    }
    for i in 0..5_000u32 {
        assert!(matches!(t.delete(&mut s, &i.to_be_bytes()), Ok(Some(_))));
    }
    assert!(t.destroy(&mut s).is_ok());
}
