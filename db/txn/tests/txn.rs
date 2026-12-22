//! Runs the engine. The proofs are the guarantee; these check that the specification describes the thing one wants.
use vstd::prelude::Ghost;
use db_txn::{db::TxnDb, mem::MemKv, mvcc::Mvcc};
use dbspec::seams::{Appended, DbError, Kv, Outline, Scrub, WriteV};
use std::collections::BTreeMap;

type Rows = Vec<(Vec<u8>, Vec<u8>)>;
type Map = BTreeMap<Vec<u8>, Vec<u8>>;

fn db() -> TxnDb<Mvcc<MemKv>> {
    TxnDb::open(Mvcc::open(MemKv::new()))
}

fn put<S: db_txn::store::VersionedStore>(d: &mut TxnDb<S>, t: u64, k: &str, v: &str) {
    d.write(t, k.into(), Some(v.into()));
}

fn ok<T>(r: Result<T, DbError>) -> T {
    r.unwrap_or_else(|_| panic!("error"))
}

fn get<S: db_txn::store::VersionedStore>(d: &mut TxnDb<S>, t: u64, k: &str) -> Option<String> {
    ok(d.get(t, k.as_bytes())).map(|v| String::from_utf8(v).unwrap())
}

#[test]
fn own_writes_and_isolation() {
    let mut d = db();
    let a = ok(d.begin());
    put(&mut d, a, "k", "1");
    assert_eq!(get(&mut d, a, "k").as_deref(), Some("1"));
    let b = ok(d.begin());
    assert_eq!(get(&mut d, b, "k"), None);
    ok(d.commit(a));
    // b keeps its snapshot, and as it wrote nothing it commits
    assert_eq!(get(&mut d, b, "k"), None);
    ok(d.commit(b));
    let c = ok(d.begin());
    assert_eq!(get(&mut d, c, "k").as_deref(), Some("1"));
    d.write(c, b"k".to_vec(), None);
    assert_eq!(get(&mut d, c, "k"), None);
    d.abort(c);
    let e = ok(d.begin());
    assert_eq!(get(&mut d, e, "k").as_deref(), Some("1"));
    assert!(!d.is_active(c) && d.is_active(e));
}

#[test]
fn write_skew_is_a_conflict() {
    let mut d = db();
    let (a, b) = (ok(d.begin()), ok(d.begin()));
    assert_eq!(get(&mut d, a, "x"), None);
    assert_eq!(get(&mut d, b, "y"), None);
    put(&mut d, a, "y", "a");
    put(&mut d, b, "x", "b");
    ok(d.commit(a));
    assert!(matches!(d.commit(b), Err(DbError::Conflict)));
}

#[test]
fn phantom_is_a_conflict_and_a_blind_write_is_not() {
    let mut d = db();
    let (a, b, c) = (ok(d.begin()), ok(d.begin()), ok(d.begin()));
    assert!(ok(d.scan(a, b"p", Some(b"q"))).is_empty());
    put(&mut d, a, "n", "0");
    put(&mut d, b, "p5", "new");
    put(&mut d, c, "p5", "blind");
    ok(d.commit(b));
    ok(d.commit(c));
    assert!(matches!(d.commit(a), Err(DbError::Conflict)));
    // outside the range: no conflict
    let (a, b) = (ok(d.begin()), ok(d.begin()));
    ok(d.scan(a, b"p", Some(b"q")));
    put(&mut d, a, "n", "0");
    put(&mut d, b, "q", "edge");
    ok(d.commit(b));
    ok(d.commit(a));
}

/// A `Kv` that fails the `n`-th batch with `e`.
struct Failing(MemKv, usize, fn() -> DbError);

impl Kv for Failing {
    fn get(&self, k: &[u8]) -> Result<Option<Vec<u8>>, DbError> {
        self.0.get(k)
    }
    fn scan(&self, lo: &[u8], hi: Option<&[u8]>) -> Result<Rows, DbError> {
        self.0.scan(lo, hi)
    }
    fn chunk(&self, from: &[u8], to: Option<&[u8]>, most: usize) -> Result<Outline, DbError> {
        self.0.chunk(from, to, most)
    }
    fn append(&mut self, ws: &Vec<WriteV>) -> Result<Appended, DbError> {
        if self.1 == 0 {
            return Err((self.2)());
        }
        self.1 -= 1;
        self.0.append(ws)
    }
    fn sync(&mut self) -> Result<(), DbError> {
        self.0.sync()
    }
    type Loan = ();
    type Made = ();
    fn keep(&self, _: usize) {}
    fn check(&self, from: u64, n: u64) -> Scrub {
        self.0.check(from, n)
    }
    fn is_lent(&self) -> bool {
        false
    }
    fn lend(&mut self) -> Option<()> {
        None
    }
    fn flush(_: &mut ()) -> Result<(), DbError> {
        Ok(())
    }
    fn land(&mut self, _: (), _: Result<(), DbError>, _: Ghost<()>) {}
}

#[test]
fn store_failures() {
    let mut d = TxnDb::open(Mvcc::open(Failing(MemKv::new(), 0, || DbError::Full)));
    let a = ok(d.begin());
    put(&mut d, a, "k", "1");
    assert!(matches!(d.commit(a), Err(DbError::Full)));
    assert!(!d.is_dead() && !d.is_active(a));
    let mut d = TxnDb::open(Mvcc::open(Failing(MemKv::new(), 1, || DbError::Io)));
    let (a, b, c) = (ok(d.begin()), ok(d.begin()), ok(d.begin()));
    put(&mut d, a, "k", "1");
    put(&mut d, b, "l", "1");
    ok(d.commit(a));
    assert!(matches!(d.commit(b), Err(DbError::Io)));
    assert!(d.is_dead());
    d.abort(c);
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

struct Open {
    id: u64,
    seen: Map,
    snap: Map,
    calls: Vec<Call>,
}

enum Call {
    Get(Vec<u8>, Option<Vec<u8>>),
    Scan(Vec<u8>, Option<Vec<u8>>, Rows),
    Write(Vec<u8>, Option<Vec<u8>>),
}

fn cut(m: &Map, lo: &[u8], hi: &Option<Vec<u8>>) -> Rows {
    m.iter().filter(|(k, _)| k.as_slice() >= lo && hi.as_ref().is_none_or(|h| *k < h)).map(|(k, v)| (k.clone(), v.clone())).collect()
}

/// Whether `calls` give their recorded answers from `m`, and the map after them.
fn replay(m: &Map, calls: &[Call]) -> Option<Map> {
    let mut m = m.clone();
    for c in calls {
        match c {
            Call::Get(k, r) if m.get(k) != r.as_ref() => return None,
            Call::Scan(lo, hi, r) if cut(&m, lo, hi) != *r => return None,
            Call::Write(k, Some(v)) => {
                m.insert(k.clone(), v.clone());
            }
            Call::Write(k, None) => {
                m.remove(k);
            }
            _ => {}
        }
    }
    Some(m)
}

#[test]
fn random_schedules_are_serial_in_commit_order() {
    let mut r = Rng(0x9e3779b97f4a7c15);
    let (mut commits, mut conflicts) = (0, 0);
    for _ in 0..200 {
        let mut d = db();
        let mut now = Map::new();
        let mut open: Vec<Open> = Vec::new();
        for _ in 0..300 {
            if open.is_empty() || (open.len() < 6 && r.below(8) == 0) {
                open.push(Open { id: ok(d.begin()), seen: now.clone(), snap: now.clone(), calls: vec![] });
                continue;
            }
            let i = r.below(open.len() as u64) as usize;
            let mut key = |n: u64| (0..r.below(3)).map(|_| r.below(n) as u8).collect::<Vec<u8>>();
            let (k, k2) = (key(4), key(4));
            let x = &mut open[i];
            match r.below(12) {
                0..=3 => {
                    let v = ok(d.get(x.id, &k));
                    assert_eq!(v.as_ref(), x.seen.get(&k));
                    x.calls.push(Call::Get(k, v));
                }
                4 => {
                    let s = ok(d.seek(x.id, &k));
                    assert_eq!(s, cut(&x.seen, &k, &None).into_iter().next());
                    let hi = s.as_ref().map(|e| [&e.0[..], &[0]].concat());
                    x.calls.push(Call::Scan(k, hi, s.into_iter().collect()));
                }
                5 => {
                    let hi = if r.below(4) == 0 { None } else { Some(k2) };
                    let s = ok(d.scan(x.id, &k, hi.as_deref()));
                    assert_eq!(s, cut(&x.seen, &k, &hi));
                    x.calls.push(Call::Scan(k, hi, s));
                }
                6..=8 => {
                    let v = if r.below(3) == 0 { None } else { Some(vec![r.below(256) as u8]) };
                    d.write(x.id, k.clone(), v.clone());
                    match &v {
                        Some(v) => x.seen.insert(k.clone(), v.clone()),
                        None => x.seen.remove(&k),
                    };
                    x.calls.push(Call::Write(k, v));
                }
                9 => {
                    d.abort(x.id);
                    open.remove(i);
                }
                _ => {
                    let x = open.remove(i);
                    let writes = x.calls.iter().any(|c| matches!(c, Call::Write(..)));
                    match d.commit(x.id) {
                        Ok(()) if writes => now = replay(&now, &x.calls).expect("not serial at commit"),
                        Ok(()) => assert!(replay(&x.snap, &x.calls).is_some()),
                        Err(e) => {
                            assert!(matches!(e, DbError::Conflict) && writes);
                            conflicts += 1;
                            continue;
                        }
                    }
                    commits += 1;
                }
            }
        }
    }
    assert!(commits > 1000 && conflicts > 100, "{commits} {conflicts}");
}

/// The read set is as large as what was read, however often and in whatever order.
#[test]
fn a_list_of_runs_is_a_list() {
    let (mut a, mut b) = (db_txn::runs::Runs::new(), Vec::new());
    let mut x = 1u32;
    let mut rand = |n: usize| {
        x = x.wrapping_mul(1_103_515_245).wrapping_add(12345);
        (x >> 8) as usize % n
    };
    for v in 0..20000 {
        // grows, then shrinks to nothing
        if b.is_empty() || rand(10) < if v < 10000 { 8 } else { 2 } {
            let i = rand(b.len() + 1);
            a.insert(i, v);
            b.insert(i, v);
        } else {
            let i = rand(b.len());
            a.remove(i);
            b.remove(i);
        }
        assert_eq!(a.len(), b.len());
        if v % 1000 == 0 {
            assert!((0..b.len()).all(|i| *a.at(i) == b[i]));
        }
    }
    assert_eq!(a.into_vec(), b);
}

#[test]
fn a_read_set_holds_ranges_once() {
    use db_txn::range::{KeyRange, ReadSet};
    let mut s = ReadSet::new();
    let mut seen = [false; 256];
    let mut x = 1u32;
    for _ in 0..5000 {
        x = x.wrapping_mul(1_103_515_245).wrapping_add(12345);
        let lo = (x >> 8) as u8;
        let hi = lo.saturating_add((x >> 24) as u8 % 5);
        s.add(KeyRange { lo: vec![lo], hi: Some(vec![hi]) });
        for k in lo..hi {
            seen[k as usize] = true;
        }
        let runs = (0..256).filter(|&k| seen[k] && (k == 0 || !seen[k - 1])).count();
        assert_eq!(s.spans.len(), runs);
        for sp in (0..runs).map(|i| s.spans.at(i)) {
            assert!((sp.lo[0]..sp.hi.as_ref().unwrap()[0]).all(|k| seen[k as usize]));
        }
        if x % 97 == 0 {
            s = ReadSet::new();
            seen = [false; 256];
        }
    }
    s.add(KeyRange { lo: vec![], hi: None });
    assert_eq!(s.spans.len(), 1);
}
