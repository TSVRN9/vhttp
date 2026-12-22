//! Flushes beside other calls, on a device that remembers what was flushed, is slow, and fails or panics when told to: what was acknowledged is there, nobody
//! hangs, nobody waits for many flushes.
use db_disk::disk::{Disk, IoError, BLOCK};
use db_guard::Db;
use dbkv::api::{Database, Error};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering::SeqCst};
use std::sync::{mpsc, Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

type Img = Vec<Arc<Vec<u8>>>;
#[derive(Default)]
struct Ctl {
    flushed: Mutex<Img>,
    pending: Mutex<Vec<(u64, Arc<Vec<u8>>)>>,
    slow_us: AtomicU64,
    /// countdowns; 0 = never. op kinds: 0 read 1 write 2 flush; mode true = panic
    cnt: [AtomicU64; 3],
    panics: AtomicBool,
    dropped: AtomicUsize,
    flushes: AtomicU64,
    reads: AtomicU64,
    /// Writes between two flushes after which the device waits for a read to be done, up to 10 s; 0 = never.
    waits_at: AtomicU64,
    reads_done: AtomicU64,
    /// It did, and one was.
    met: AtomicU64,
}
struct Dev { cur: Img, c: Arc<Ctl> }
impl Drop for Dev { fn drop(&mut self) { self.c.dropped.fetch_add(1, SeqCst); } }
impl Ctl {
    fn trip(&self, k: usize) -> Result<(), IoError> {
        let hit = self.cnt[k].fetch_update(SeqCst, SeqCst, |x| if x == 0 { None } else { Some(x - 1) }) == Ok(1);
        if hit {
            if self.panics.load(SeqCst) { panic!("device {k}") }
            return Err(IoError);
        }
        Ok(())
    }
    fn image(&self) -> Img { self.flushed.lock().unwrap().clone() }
    /// flushed plus any subset of what was written since
    fn torn(&self, seed: u64) -> Img {
        let f = self.flushed.lock().unwrap();
        let p = self.pending.lock().unwrap();
        let mut i = f.clone();
        let mut r = seed | 1;
        for (b, d) in p.iter() { r ^= r << 13; r ^= r >> 7; r ^= r << 17; if r & 1 == 1 { i[*b as usize] = d.clone(); } }
        i
    }
}
impl Disk for Dev {
    fn blocks(&self) -> u64 { self.cur.len() as u64 }
    fn read(&self, b: u64) -> Result<Vec<u8>, IoError> { self.c.reads.fetch_add(1, SeqCst); self.c.trip(0)?; Ok((*self.cur[b as usize]).clone()) }
    fn write(&mut self, b: u64, d: &[u8]) -> Result<(), IoError> {
        self.c.trip(1)?;
        let d = Arc::new(d.to_vec());
        self.cur[b as usize] = d.clone();
        let n = { let mut p = self.c.pending.lock().unwrap(); p.push((b, d)); p.len() as u64 };
        if n == self.c.waits_at.load(SeqCst) {
            let (seen, start) = (self.c.reads_done.load(SeqCst), Instant::now());
            while self.c.reads_done.load(SeqCst) < seen + 2 {
                assert!(start.elapsed() < Duration::from_secs(10), "no read while the log is emptied");
                thread::sleep(Duration::from_micros(50));
            }
            self.c.met.fetch_add(1, SeqCst);
        }
        Ok(())
    }
    fn flush(&mut self) -> Result<(), IoError> {
        let us = self.c.slow_us.load(SeqCst);
        if us > 0 { thread::sleep(Duration::from_micros(us)); }
        self.c.trip(2)?;
        let mut f = self.c.flushed.lock().unwrap();
        *f = self.cur.clone();
        self.c.pending.lock().unwrap().clear();
        self.c.flushes.fetch_add(1, SeqCst);
        Ok(())
    }
}
fn dev(img: Img) -> (Dev, Arc<Ctl>) {
    let c = Arc::new(Ctl::default());
    *c.flushed.lock().unwrap() = img.clone();
    (Dev { cur: img, c: c.clone() }, c)
}
fn blank(n: usize) -> Img { let z = Arc::new(vec![0; BLOCK]); vec![z; n] }
fn raw() -> (Database<Dev>, Arc<Ctl>) {
    let (d, c) = dev(blank(600));
    let Ok(db) = Database::create(d, 60) else { panic!() };
    (db, c)
}
fn open(img: Img) -> (Database<Dev>, Arc<Ctl>) {
    let (d, c) = dev(img);
    let Ok(db) = Database::open(d) else { panic!("image does not open") };
    (db, c)
}
fn has(img: Img, k: &[u8]) -> Option<Vec<u8>> {
    let (mut db, _) = open(img);
    let t = db.begin().unwrap();
    db.get(t, k).unwrap()
}
/// Runs `f` in a thread, and fails when it takes longer than `s` seconds.
fn within(s: u64, f: impl FnOnce() + Send + 'static) {
    let (tx, rx) = mpsc::channel();
    let h = thread::spawn(move || { let r = catch_unwind(AssertUnwindSafe(f)); let _ = tx.send(()); r });
    match rx.recv_timeout(Duration::from_secs(s)) {
        Ok(()) => if let Err(e) = h.join().unwrap() { std::panic::resume_unwind(e) },
        Err(_) => { eprintln!("HANG"); std::process::abort() }
    }
}

/// `sync` and a reader's `commit` also answer for what was `commit_lazy` before `Db::new`.
#[test]
fn sync_after_lazy_before_new() {
    let (mut db, c) = raw();
    let t = db.begin().unwrap();
    db.put(t, b"early", b"v").unwrap();
    db.commit_lazy(t).unwrap();
    let g = Db::new(db).ok().unwrap();
    let n = c.flushes.load(SeqCst);
    let mut r = g.begin().unwrap();
    assert_eq!(r.get(b"early"), Ok(Some(b"v".to_vec())));
    assert_eq!(r.commit(), Ok(()), "a reader's commit");
    assert_eq!(g.sync(), Ok(()));
    println!("flushes by sync: {}", c.flushes.load(SeqCst) - n);
    assert_eq!(has(c.image(), b"early"), Some(b"v".to_vec()));
}

/// A scrub beside commits whose flushes are slow never sees `Busy`, and nothing damaged.
#[test]
fn a_scrub_beside_commits() {
    within(60, || {
        let (db, c) = raw();
        c.slow_us.store(3000, SeqCst);
        let g = Db::new(db).ok().unwrap();
        thread::scope(|s| {
            for w in 0..3u8 {
                let g = g.clone();
                s.spawn(move || for i in 0..60u8 {
                    let mut t = g.begin().unwrap();
                    t.put(&[w, i], &[i; 2000]).unwrap();
                    t.commit().unwrap();
                });
            }
            for _ in 0..40 {
                assert_eq!(g.check().unwrap().0, []);
            }
        });
        assert_eq!(g.check().unwrap().0, []);
    });
}

/// After `commit` is Ok, what is flushed has it and all it read. Mixed with lazies, readers, dropped ones, syncs.
#[test]
fn ok_is_durable() {
    within(100, || {
        for (round, us) in [(0u64, 0u64), (1, 300), (2, 2000)] {
            let (db, c) = raw();
            c.slow_us.store(us, SeqCst);
            let g = Db::new(db).ok().unwrap();
            let end = Instant::now() + Duration::from_secs(3);
            let (commits, checks, dur) = (AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0));
            thread::scope(|s| {
                for w in 0..8u64 {
                    let (g, c, commits, checks, dur) = (g.clone(), &c, &commits, &checks, &dur);
                    s.spawn(move || {
                        let mut i = 0u64;
                        while Instant::now() < end {
                            i += 1;
                            let k = [b'w', w as u8];
                            let mut t = g.begin().unwrap();
                            // what others wrote, perhaps not yet durable
                            let o = [b'w', ((w + 1) % 8) as u8];
                            let seen = t.get(&o).unwrap();
                            let kind = (i + w) % 5;
                            if kind != 0 { t.put(&k, &i.to_le_bytes()).unwrap(); }
                            let r = if kind == 1 { t.commit_lazy().and_then(|_| g.sync()) } else { t.commit() };
                            match r { Err(Error::Conflict) => continue, r => r.unwrap() }
                            commits.fetch_add(1, SeqCst);
                            if i % 7 == 0 || us > 0 && i % 2 == 0 {
                                let img = if i % 2 == 0 { c.image() } else { c.torn(i * 7919 + w) };
                                let (mut d, _) = open(img);
                                let t = d.begin().unwrap();
                                let num = |v: Option<Vec<u8>>| v.map_or(0, |v| u64::from_le_bytes(v.try_into().unwrap()));
                                if kind != 0 { assert_eq!(num(d.get(t, &k).unwrap()), i, "round {round} thread {w} kind {kind}"); }
                                assert!(num(d.get(t, &o).unwrap()) >= num(seen), "read and lost: round {round}");
                                checks.fetch_add(1, SeqCst);
                            }
                            dur.fetch_add(1, SeqCst);
                        }
                    });
                }
            });
            println!("slow {us}us: {} commits, {} checked, {} flushes", commits.into_inner(), checks.into_inner(), c.flushes.load(SeqCst));
            drop(g);
            assert_eq!(c.dropped.load(SeqCst), 1);
        }
    });
}

fn rows(n: u32, blocks: usize, log: u64) -> Img {
    let (d, c) = dev(blank(blocks));
    let Ok(mut db) = Database::create(d, log) else { panic!() };
    for a in (0..n).step_by(10) {
        let t = db.begin().unwrap();
        for i in a..(a + 10).min(n) { db.put(t, format!("r{i:06}").as_bytes(), &[7; 300]).unwrap(); }
        db.commit(t).unwrap();
    }
    drop(db);
    c.image()
}

/// Io errors or panics at a random read, write or flush, with committers, cold readers, begins and syncs around, some asleep.
/// Nobody hangs; Ok is durable; after it nobody is told Ok for what is not.
fn faults(panics: bool, secs: u64) {
    let base = rows(300, 200, 24);
    let end = Instant::now() + Duration::from_secs(secs);
    let mut n = 0u64;
    let mut hist = std::collections::BTreeMap::<String, u64>::new();
    let mut undropped = 0;
    while Instant::now() < end {
        n += 1;
        let (db, c) = open(base.clone());
        c.slow_us.store([0, 200, 1500][n as usize % 3], SeqCst);
        c.panics.store(panics, SeqCst);
        let g = Db::new(db).ok().unwrap();
        c.cnt[n as usize / 3 % 3].store(1 + n * 2654435761 % 90, SeqCst);
        let out = Mutex::new(Vec::new());
        thread::scope(|s| {
            for w in 0..8u64 {
                let (g, c, out) = (g.clone(), &c, &out);
                s.spawn(move || {
                    for i in 1..40u64 {
                        let r = catch_unwind(AssertUnwindSafe(|| {
                            let mut t = g.begin().map_err(|e| ("begin", e))?;
                            let k = format!("r{:06}", (n * 7 + w * 501 + i * 97) % 300);
                            let v = t.get(k.as_bytes()).map_err(|e| ("get", e))?;
                            assert!(v.is_some());
                            if w < 5 {
                                let me = [b'w', w as u8];
                                t.put(&me, &i.to_le_bytes()).map_err(|e| ("put", e))?;
                                t.commit().map_err(|e| ("commit", e))?;
                                let v = has(c.image(), &me).map(|v| u64::from_le_bytes(v.try_into().unwrap()));
                                assert_eq!(v, Some(i), "Ok and not durable");
                            } else if w == 5 {
                                let me = [b'w', w as u8];
                                t.put(&me, &i.to_le_bytes()).map_err(|e| ("put", e))?;
                                t.commit_lazy().map_err(|e| ("lazy", e))?;
                                g.sync().map_err(|e| ("sync", e))?;
                                let v = has(c.image(), &me).map(|v| u64::from_le_bytes(v.try_into().unwrap()));
                                assert_eq!(v, Some(i), "sync Ok and not durable");
                            }
                            Ok::<(), (&str, Error)>(())
                        }));
                        let r = match r {
                            Ok(Ok(())) => continue,
                            Ok(Err(e)) => format!("{e:?}"),
                            Err(p) => {
                                let m = p.downcast_ref::<String>().cloned().or(p.downcast_ref::<&str>().map(|s| s.to_string())).unwrap_or_default();
                                assert!(m.starts_with("device"), "{m}");
                                m
                            }
                        };
                        out.lock().unwrap().push(r);
                        if g.is_closed() { let e = g.begin().err(); assert_eq!(e, Some(Error::Closed)); break }
                    }
                });
            }
        });
        for r in out.into_inner().unwrap() { *hist.entry(r).or_default() += 1; }
        drop(g);
        if c.dropped.load(SeqCst) == 0 { undropped += 1; }
    }
    println!("panics {panics}: {n} rounds, device not closed in {undropped}: {hist:#?}");
    assert!(!hist.keys().any(|k| k.contains("Busy") || k.contains("NoTxn")));
}
#[test]
fn io_errors() { within(80, || faults(false, 6)); }
#[test]
fn panics() {
    std::panic::set_hook(Box::new(|i| { let m = i.to_string(); if !m.contains("device ") { eprintln!("{m}") } }));
    within(80, || faults(true, 6));
}

/// How long does one wait beside others: a cold read, and a commit, with many committers and a slow flush.
#[test]
fn nobody_starves() {
    within(100, || {
        let (db, c) = open(rows(4000, 3000, 400));
        c.slow_us.store(3000, SeqCst);
        let g = Db::new(db).ok().unwrap();
        let end = Instant::now() + Duration::from_secs(3);
        thread::scope(|s| {
            for w in 0..24u64 {
                let g = g.clone();
                s.spawn(move || {
                    let (mut max, mut n, mut i) = (Duration::ZERO, 0, 0u64);
                    while Instant::now() < end {
                        i += 1;
                        let a = Instant::now();
                        let mut t = g.begin().unwrap();
                        if w < 16 {
                            t.put(&[b'w', w as u8], &i.to_le_bytes()).unwrap();
                            t.commit().unwrap();
                        } else {
                            t.get(format!("r{:06}", (w * 501 + i * 13) % 4000).as_bytes()).unwrap();
                        }
                        n += 1;
                        max = max.max(a.elapsed());
                        if w >= 16 { thread::sleep(Duration::from_millis(5)); }
                    }
                    println!("{} {w}: {n} done, longest {max:?}", if w < 16 { "commits" } else { "reads" });
                });
            }
        });
        println!("{} flushes", c.flushes.load(SeqCst));
    });
}

/// The last clone goes while a panic is under way; and a lone lazy commit is synced by the drop.
#[test]
fn drops() {
    within(30, || {
        let (db, c) = raw();
        let g = Db::new(db).ok().unwrap();
        let mut t = g.begin().unwrap();
        drop(g);
        t.put(b"k", b"v").unwrap();
        t.commit_lazy().unwrap();
        assert_eq!(c.dropped.load(SeqCst), 1);
        assert_eq!(has(c.image(), b"k"), Some(b"v".to_vec()));
        for k in 1..3 {
            let (db, c) = raw();
            let g = Db::new(db).ok().unwrap();
            let mut t = g.begin().unwrap();
            drop(g);
            t.put(b"k", b"v").unwrap();
            c.panics.store(true, SeqCst);
            c.cnt[k].store(1, SeqCst);
            assert!(catch_unwind(AssertUnwindSafe(|| t.commit())).is_err());
            println!("panic in {k}: device dropped {}", c.dropped.load(SeqCst));
        }
    });
}

/// The log is emptied during a flush, not by a commit under the lock: what is in memory is read meanwhile.
#[test]
fn reads_beside_a_checkpoint() {
    within(60, || {
        let (db, c) = raw();
        let g = Db::new(db).ok().unwrap();
        for i in 0..200u32 {
            let mut t = g.begin().unwrap();
            t.put(&i.to_be_bytes(), &[1; 200]).unwrap();
            t.commit().unwrap();
        }
        // a commit of one row writes fewer
        c.waits_at.store(12, SeqCst);
        let r0 = c.reads.load(SeqCst);
        let stop = AtomicBool::new(false);
        thread::scope(|s| {
            s.spawn(|| {
                while !stop.load(SeqCst) {
                    let mut t = g.begin().unwrap();
                    assert_eq!(t.get(&7u32.to_be_bytes()), Ok(Some(vec![1; 200])));
                    drop(t);
                    c.reads_done.fetch_add(1, SeqCst);
                }
            });
            for i in 0..200u32 {
                let mut t = g.begin().unwrap();
                t.put(&(i * 37 % 200).to_be_bytes(), &[1; 200]).unwrap();
                t.commit().unwrap();
            }
            stop.store(true, SeqCst);
        });
        assert!(c.met.load(SeqCst) > 3, "checkpoints: {}", c.met.load(SeqCst));
        // the pages the log gives up are still in memory
        assert!(c.reads.load(SeqCst) - r0 < 20, "{} reads", c.reads.load(SeqCst) - r0);
        let img = c.image();
        for i in 0..200u32 {
            assert_eq!(has(img.clone(), &i.to_be_bytes()), Some(vec![1; 200]));
        }
    });
}
