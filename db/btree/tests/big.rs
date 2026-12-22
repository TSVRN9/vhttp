//! The map with long values against `std`'s, with failures injected, and `check` on its pages, whole and damaged.
use dbspec::seams::Slot;
use dbtree::big::{check, BigTree};
use dbtree::store::{PageStore, PAGE};
use std::collections::BTreeMap;

#[derive(Clone, Default)]
struct Pages {
    pages: BTreeMap<u64, Vec<u8>>,
    next: u64,
    reads: u64,
    writes: u64,
    fuse: Option<u64>,
}

impl Pages {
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

    fn avail(&self) -> Vec<bool> {
        (0..=self.next).map(|i| self.pages.contains_key(&i)).collect()
    }
}

impl PageStore for Pages {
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
}

type Model = BTreeMap<Vec<u8>, Vec<u8>>;

fn scan_all(t: &BigTree, s: &mut Pages) -> Model {
    let (mut all, mut at) = (Model::new(), Vec::new());
    loop {
        let b = t.scan(s, &at, None).unwrap();
        all.extend(b.entries);
        match b.next {
            Some(k) => at = k,
            None => return all,
        }
    }
}

/// Around every limit: inline or not, one page or two.
const LENS: [u64; 14] = [0, 1, 40, 505, 506, 507, 1016, 1017, 1018, 4083, 4084, 4085, 8168, 30000];

fn run(seed: u64, ops: u64) -> (Pages, BigTree, Model) {
    let mut g = Rng(seed);
    let mut s = Pages::default();
    let mut t = BigTree::create(&mut s).unwrap();
    let mut m = Model::new();
    for _ in 0..ops {
        let klen = [1, 3, 511][g.below(3) as usize];
        let k = vec![g.below(40) as u8; klen];
        let v = (g.below(5) > 1).then(|| (0..LENS[g.below(14) as usize]).map(|_| g.below(256) as u8).collect::<Vec<u8>>());
        let saved = (g.below(6) == 0).then(|| (s.clone(), t.save()));
        if saved.is_some() {
            s.fuse = Some(g.below(20));
        }
        let (lg, w0) = ((m.len() as u64).checked_ilog2().unwrap_or(0) as u64, s.writes);
        let pages = |v: Option<&Vec<u8>>| v.map_or(0, |v| (v.len() as u64).div_ceil(4084));
        let bound = 5 * lg + 6 + pages(m.get(&k)) + 2 * pages(v.as_ref());
        let r = match &v {
            Some(v) => t.put(&mut s, &k, v).map_err(|_| ()),
            None => t.delete(&mut s, &k),
        };
        assert!(s.writes - w0 <= bound);
        s.fuse = None;
        match r {
            Ok(was) => {
                assert_eq!(was.as_ref(), m.get(&k));
                match v {
                    Some(v) => m.insert(k.clone(), v),
                    None => m.remove(&k),
                };
            }
            Err(()) => (s, t) = saved.unwrap(),
        }
        assert_eq!(t.get(&mut s, &k).unwrap().as_ref(), m.get(&k));
        let r0 = s.reads;
        let most = 1 + g.below(40) as usize;
        let (rows, next) = t.outline(&mut s, &k, None, most).unwrap();
        assert!(s.reads - r0 <= 2 * (m.len() as u64).checked_ilog2().unwrap_or(0) as u64 + 2);
        assert!(rows.len() <= most);
        let mut want = m.range(k.clone()..);
        for (k, v) in &rows {
            let (a, b) = want.next().unwrap();
            assert_eq!(k, a);
            match v {
                Slot::Here(v) => assert_eq!(v, b),
                Slot::Long => assert!(b.len() > 400),
            }
        }
        // the next leaf begins between the last row and the next key, not always at a key
        match (&next, want.next()) {
            (Some(n), after) => {
                assert!(rows.last().unwrap().0 < *n && after.is_none_or(|(k, _)| n <= k));
            }
            (None, after) => assert_eq!(after, None),
        }
    }
    assert_eq!(scan_all(&t, &mut s), m);
    (s, t, m)
}

#[test]
fn model_and_check() {
    for seed in 1..=4 {
        let (mut s, mut t, m) = run(seed, 1500);
        let mut av = s.avail();
        let r0 = s.reads;
        let c = check(&mut s, t.t.root, &mut av).unwrap().unwrap();
        assert!(av.iter().all(|x| !x), "a page no one owns");
        println!("{} pages, {} reads", s.pages.len(), s.reads - r0);
        assert_eq!(scan_all(&c, &mut s), m);
        for k in m.keys() {
            t.delete(&mut s, k).unwrap();
        }
        assert_eq!(s.pages.len(), 1);
    }
}

#[test]
fn damage() {
    let (s, t, m) = run(9, 1500);
    let ids: Vec<u64> = s.pages.keys().copied().collect();
    let mut g = Rng(5);
    let (mut refused, mut other) = (0, 0);
    for _ in 0..400 {
        let mut d = s.clone();
        let id = ids[g.below(ids.len() as u64) as usize];
        if g.below(2) == 0 {
            d.pages.get_mut(&id).unwrap()[g.below(PAGE as u64) as usize] ^= 1 << g.below(8);
        } else {
            let from = d.pages[&ids[g.below(ids.len() as u64) as usize]].clone();
            d.pages.insert(id, from);
        }
        let mut av = d.avail();
        match check(&mut d, t.t.root, &mut av).unwrap() {
            None => refused += 1,
            Some(c) => other += (scan_all(&c, &mut d) != m) as u32,
        }
    }
    assert!(refused > 50 && other > 50, "{refused} {other}");
}
