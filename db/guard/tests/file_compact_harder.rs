//! A reviewer's attacks on `SqlFile::compact` (docs/db/reviews/compact.md). `c_*` run in a process of their own, started by the test after them.
use db_disk::disk::{Disk, IoError, BLOCK};
use db_guard::file::{head, Draft, Flushes, Growth, NotOpened, Session, Size, SqlFile};
use db_guard::sql::Sql;
use db_query::exec::Out;
use db_query::val::Val;
use dbkv::session::{self, Fail};
use dbspec::seams::DbError;
use std::io::{BufRead, BufReader};
use std::os::unix::fs::{chown, symlink, FileExt, MetadataExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicI64, AtomicU64, Ordering::SeqCst};
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant};

struct Dir(PathBuf);
impl Dir {
    fn new(n: &str) -> Dir {
        let d = std::env::temp_dir().join(format!("compact-harder-{n}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir(&d).unwrap();
        Dir(d.canonicalize().unwrap())
    }
    fn at(&self, n: &str) -> PathBuf { self.0.join(n) }
    fn names(&self) -> Vec<String> { names(&self.0) }
}
impl Drop for Dir {
    fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.0); }
}
fn names(p: &Path) -> Vec<String> {
    let mut v: Vec<_> = std::fs::read_dir(p).unwrap().map(|e| e.unwrap().file_name().into_string().unwrap()).collect();
    v.sort();
    v
}
const SMALL: Size = Size { log: 64, pages: 512 };
const STEPS: Growth = Growth { step: 64, most: 1 << 22 };
fn run(s: &mut Session, q: &str) -> Result<Out, Fail> { s.run(q.as_bytes(), &vec![]) }
fn int(r: Result<Out, Fail>) -> i64 {
    match r { Ok(Out::Rows(_, r)) => match r[0][0] { Val::Int(n) => n, _ => panic!() }, r => panic!("{:?}", r.err()) }
}
fn count(s: &mut Session) -> i64 { int(run(s, "SELECT COUNT(*) FROM t")) }
fn put(s: &mut Session, i: i64, n: usize) -> Result<Out, Fail> { s.run(b"INSERT INTO t VALUES ($1, $2)", &vec![Val::Int(i), Val::Text(vec![b'x'; n])]) }
fn made(p: &Path, k: Flushes) -> (SqlFile, Session) {
    let f = SqlFile::create_as(p, SMALL, STEPS, k).unwrap();
    let mut s = f.session().unwrap();
    run(&mut s, "CREATE TABLE t (id INT PRIMARY KEY, v TEXT)").unwrap();
    (f, s)
}
fn fill(s: &mut Session, a: i64, b: i64) { for i in a..b { s.run_lazy(b"INSERT INTO t VALUES ($1, $2)", &vec![Val::Int(i), Val::Text(vec![b'x'; 900])]).unwrap(); } s.sync().unwrap(); }
fn keep(s: &mut Session, n: i64) {
    let mut all = count(s);
    while all > n { let to = n.max(all - 40); run(s, &format!("DELETE FROM t WHERE id >= {to}")).unwrap(); all = to; }
}
fn draft(p: &Path) -> PathBuf { let mut s = p.as_os_str().to_owned(); s.push("-unfinished"); s.into() }
extern "C" {
    fn setrlimit(r: i32, l: *const [u64; 2]) -> i32;
    fn getrlimit(r: i32, l: *mut [u64; 2]) -> i32;
    fn signal(s: i32, h: usize) -> usize;
}
/// Only the soft limit.
fn limit(r: i32, n: u64) { unsafe { let mut l = [0, 0]; assert_eq!(getrlimit(r, &mut l), 0); l[0] = n.min(l[1]); assert_eq!(setrlimit(r, &l), 0); } }
fn child(name: &str) -> Command {
    let mut c = Command::new(std::env::current_exe().unwrap());
    c.args([name, "--exact", "--ignored", "--nocapture", "--test-threads=1"]).env("CHILD", "1");
    c
}
fn is_child() -> bool { std::env::var("CHILD").is_ok() }
fn rss(what: &str) -> u64 {
    std::fs::read_to_string("/proc/self/status").unwrap().lines().find(|l| l.starts_with(what)).unwrap().split_whitespace().nth(1).unwrap().parse().unwrap()
}

// ---- 1: replace fails after the rename, then compact instead of again
#[test]
#[ignore]
fn c_two_failures() {
    if !is_child() { return }
    let d = Dir::new("two");
    let p = d.at("a.db");
    let (f, mut s) = made(&p, Flushes::Two);
    fill(&mut s, 0, 3000);
    keep(&mut s, 1500);
    let ino = std::fs::metadata(&p).unwrap().ino();
    let q = draft(&p);
    let r = thread::scope(|t| {
        t.spawn(|| loop {
            let mut b = [0u8; 8];
            if std::fs::File::open(&q).is_ok_and(|f| f.read_exact_at(&mut b, 0).is_ok()) && b != [0; 8] { limit(7, 3); return }
        });
        f.compact()
    });
    println!("first compact with no file descriptors left: {r:?}; a statement: {:?}", run(&mut s, "SELECT 1").err());
    limit(7, 1024);
    println!("renamed: {}", std::fs::metadata(&p).unwrap().ino() != ino);
    let r = f.compact();
    println!("second compact, descriptors are back: {r:?}");
    let told = put(&mut s, 777_777, 5).is_ok();
    s.sync().unwrap();
    let there = int(run(&mut s, "SELECT COUNT(*) FROM t WHERE id = 777777"));
    let second = SqlFile::open(&p, STEPS);
    println!("insert acknowledged: {told}, there: {there}; a second open of the same path while the first is in use: {}", second.as_ref().map(|_| "Ok".into()).unwrap_or_else(|e| format!("{e}")));
    let was_open = second.is_ok();
    drop((second, s, f));
    let f = SqlFile::open(&p, STEPS).unwrap();
    let n = int(run(&mut f.session().unwrap(), "SELECT COUNT(*) FROM t WHERE id = 777777"));
    println!("after all is closed and opened: the acknowledged row is there {n} times");
    drop(f);
    drop(d);
    assert!(!was_open && n == 1, "LOST");
}
#[test]
fn two_failures_lose_commits() { assert!(child("c_two_failures").status().unwrap().success()); }
/// The control: `again` recovers.
#[test]
#[ignore]
fn c_failure_then_again() {
    if !is_child() { return }
    let d = Dir::new("again");
    let p = d.at("a.db");
    let (f, mut s) = made(&p, Flushes::One);
    fill(&mut s, 0, 3000);
    keep(&mut s, 1500);
    let q = draft(&p);
    let r = thread::scope(|t| {
        t.spawn(|| loop {
            let mut b = [0u8; 8];
            if std::fs::File::open(&q).is_ok_and(|f| f.read_exact_at(&mut b, 0).is_ok()) && b != [0; 8] { limit(7, 3); return }
        });
        f.compact()
    });
    println!("{r:?}; again {:?}", f.again(f.turn()).err());
    limit(7, 1024);
    assert!(matches!(SqlFile::open(&p, STEPS), Err(NotOpened::InUse)));
    println!("again {:?}", f.again(f.turn()));
    put(&mut s, 777_777, 5).unwrap();
    assert!(matches!(SqlFile::open(&p, STEPS), Err(NotOpened::InUse)));
    drop((s, f));
    assert_eq!(count(&mut SqlFile::open(&p, STEPS).unwrap().session().unwrap()), 1501);
    assert_eq!(d.names(), ["a.db"]);
}
#[test]
fn a_failure_then_again() { assert!(child("c_failure_then_again").status().unwrap().success()); }

// ---- 2: who may read the copy
#[test]
fn the_copy_is_never_more_open_than_the_file() {
    let d = Dir::new("mode");
    let p = d.at("a.db");
    let (f, mut s) = made(&p, Flushes::Two);
    fill(&mut s, 0, 20000);
    std::fs::set_permissions(&p, PermissionsExt::from_mode(0o600)).unwrap();
    if chown(&p, Some(65534), Some(65534)).is_err() { println!("only root can test this"); return }
    let (stop, q) = (AtomicBool::new(false), draft(&p));
    let (seen, len, kept) = thread::scope(|t| {
        let h = t.spawn(|| {
            let (mut worst, mut len, mut kept) = (0, 0, None);
            while !stop.load(SeqCst) {
                if let Ok(m) = std::fs::metadata(&q) {
                    if m.mode() & 0o77 != 0 {
                        (worst, len) = (worst | m.mode() & 0o777, m.len());
                        // what another user could do now
                        if kept.is_none() { kept = std::fs::File::open(&q).ok(); }
                    }
                }
            }
            (worst, len, kept)
        });
        f.compact_with(64).unwrap();
        stop.store(true, SeqCst);
        h.join().unwrap()
    });
    let m = std::fs::metadata(&p).unwrap();
    println!("the copy had mode {seen:o} until it was {len} bytes long; now {:o}, owner {}", m.mode() & 0o777, m.uid());
    if let Some(k) = kept {
        let mut b = vec![0; m.len() as usize];
        k.read_exact_at(&mut b, 0).unwrap();
        println!("through the handle of that moment, now: {} blocks with data, same file {}", b.chunks(BLOCK).filter(|c| c.windows(50).any(|w| w == [b'x'; 50])).count(), k.metadata().unwrap().ino() == m.ino());
    }
    assert_eq!(seen, 0);
}
#[test]
fn the_owner_stays() {
    let d = Dir::new("owner");
    let p = d.at("a.db");
    let (f, _s) = made(&p, Flushes::Two);
    if chown(&p, Some(65534), Some(65534)).is_err() { println!("only root can test this"); return }
    f.compact_with(64).unwrap();
    assert_eq!(std::fs::metadata(&p).unwrap().uid(), 65534);
}

// ---- 3: names
#[test]
fn refuses_without_its_name() {
    let d = Dir::new("name");
    let p = d.at("a.db");
    let (f, mut s) = made(&p, Flushes::Two);
    fill(&mut s, 0, 1500);
    f.compact().unwrap();
    std::fs::rename(&p, d.at("b.db")).unwrap();
    println!("no file of that name: {:?}", f.compact());
    std::fs::write(&p, b"another").unwrap();
    let r = f.compact();
    println!("another file of that name, ours is short already: {r:?}");
    println!("compact_with: {:?}", f.compact_with(64).map_err(|e| e.to_string()));
    assert_eq!(count(&mut s), 1500);
    assert!(r.is_err(), "it said Ok");
}
#[test]
fn a_hard_link() {
    let d = Dir::new("hard");
    let (p, l) = (d.at("a.db"), d.at("l.db"));
    let (f, mut s) = made(&p, Flushes::Two);
    fill(&mut s, 0, 10);
    std::fs::hard_link(&p, &l).unwrap();
    assert!(matches!(SqlFile::open(&l, STEPS), Err(NotOpened::InUse)));
    f.compact_with(100).unwrap();
    put(&mut s, 100, 1).unwrap();
    let o = SqlFile::open(&l, STEPS);
    println!("the other name after a compaction: {}", o.as_ref().map(|o| format!("opens, with {} rows; ours has {}", count(&mut o.session().unwrap()), count(&mut s))).unwrap_or_else(|e| e.to_string()));
}
#[test]
fn directories() {
    let d = Dir::new("dirs");
    std::fs::create_dir(d.at("x")).unwrap();
    symlink("x", d.at("y")).unwrap();
    let p = d.at("y/a.db");
    let (f, mut s) = made(&p, Flushes::Two);
    fill(&mut s, 0, 10);
    // the link to the directory goes elsewhere: the file is what it was
    std::fs::create_dir(d.at("z")).unwrap();
    std::fs::remove_file(d.at("y")).unwrap();
    symlink("z", d.at("y")).unwrap();
    f.compact_with(100).unwrap();
    assert_eq!((names(&d.at("x")), names(&d.at("z"))), (vec!["a.db".into()], vec![]));
    // the directory is renamed, and another has its name
    std::fs::rename(d.at("x"), d.at("w")).unwrap();
    println!("directory moved: {:?}", f.compact_with(64).map_err(|e| e.to_string()));
    std::fs::create_dir(d.at("x")).unwrap();
    std::fs::write(d.at("x/a.db"), b"other").unwrap();
    println!("another in its place: {:?}", f.compact_with(64).map_err(|e| e.to_string()));
    assert_eq!(names(&d.at("x")), ["a.db"]);
    put(&mut s, 50, 3).unwrap();
    drop((s, f));
    assert_eq!(count(&mut SqlFile::open(&d.at("w/a.db"), STEPS).unwrap().session().unwrap()), 11);
}
#[test]
#[ignore]
fn c_relative() {
    if !is_child() { return }
    let d = Dir::new("rel");
    std::fs::create_dir(d.at("e")).unwrap();
    std::env::set_current_dir(&d.0).unwrap();
    let (f, mut s) = made(Path::new("a.db"), Flushes::Two);
    fill(&mut s, 0, 10);
    std::env::set_current_dir(d.at("e")).unwrap();
    f.compact_with(100).unwrap();
    assert_eq!((count(&mut s), d.names(), names(&d.at("e")).len()), (10, vec!["a.db".into(), "e".into()], 0));
}
#[test]
fn relative_and_chdir() { assert!(child("c_relative").status().unwrap().success()); }

// ---- 4: refusals and obstacles
#[test]
fn a_bad_size_ends_nothing() {
    let d = Dir::new("size");
    let (f, mut s) = made(&d.at("a.db"), Flushes::Two);
    fill(&mut s, 0, 10);
    let mut lost = vec![];
    for log in [0, 4, 1_000_001, u64::MAX / 4096, u64::MAX] {
        run(&mut s, "BEGIN").unwrap();
        put(&mut s, 11, 3).unwrap();
        let r = f.reader().unwrap();
        assert!(matches!(f.compact_with(log), Err(NotOpened::Size)));
        let (a, b) = (run(&mut s, "SELECT 1"), r.query(b"SELECT 1", &vec![]).is_ok());
        println!("compact_with({log}): Size; the open transaction then: {:?}, the reader lives: {b}", a.as_ref().err().map(|e| e.to_string()));
        if a.is_err() { lost.push(log); }
        run(&mut s, "ROLLBACK").unwrap();
    }
    assert!(lost.is_empty(), "a wrong argument rolled transactions back: {lost:?}");
}
#[test]
fn obstacles() {
    let d = Dir::new("obst");
    let p = d.at("a.db");
    let (f, mut s) = made(&p, Flushes::Two);
    fill(&mut s, 0, 1000);
    let q = draft(&p);
    let mut n = 1000;
    let mut go = |what: &str, ok: bool| {
        let r = f.compact_with(100);
        println!("{what}: {:?}", r.as_ref().map_err(|e| e.to_string()));
        assert_eq!(r.is_ok(), ok, "{what}");
        put(&mut s, n, 3).unwrap();
        n += 1;
        assert_eq!(count(&mut s), n);
        assert!(matches!(SqlFile::open(&p, STEPS), Err(NotOpened::InUse)));
    };
    std::fs::create_dir(&q).unwrap();
    go("a directory", false);
    std::fs::remove_dir(&q).unwrap();
    symlink("elsewhere", &q).unwrap();
    go("a dangling link", false);
    assert!(q.is_symlink() && !d.at("elsewhere").exists());
    std::fs::remove_file(&q).unwrap();
    let (other, dev) = Draft::new(&p, SMALL).unwrap();
    go("somebody makes one", false);
    assert!(q.exists());
    drop((other, dev));
    std::fs::write(&q, vec![7; 9_000_000]).unwrap();
    go("a foreign file", true);
    assert_eq!(d.names(), ["a.db"]);
    if Command::new("chattr").arg("+i").arg(&d.0).status().is_ok_and(|s| s.success()) {
        go("a directory nobody may write", false);
        assert!(Command::new("chattr").arg("-i").arg(&d.0).status().unwrap().success());
    } else { println!("no chattr"); }
    assert_eq!(d.names(), ["a.db"]);
}
struct Mnt(PathBuf);
impl Drop for Mnt { fn drop(&mut self) { let _ = Command::new("umount").arg("-l").arg(&self.0).status(); } }
/// It mounts a file system in its own directory, so not by itself.
#[test]
#[ignore]
fn no_room() {
    let d = Dir::new("room");
    let m = d.at("m");
    std::fs::create_dir(&m).unwrap();
    if !Command::new("mount").args(["-t", "tmpfs", "-o", "size=9m", "tmpfs"]).arg(&m).status().is_ok_and(|s| s.success()) { println!("cannot mount"); return }
    let _m = Mnt(m.clone());
    let p = m.join("a.db");
    let (f, mut s) = made(&p, Flushes::Two);
    fill(&mut s, 0, 3000);
    let len = std::fs::metadata(&p).unwrap().len();
    for i in 0..3 {
        println!("no room, file {len}: {:?}", f.compact_with(300).map_err(|e| e.to_string()));
        put(&mut s, 5000 + i, 3).unwrap();
        assert_eq!((names(&m), std::fs::metadata(&p).unwrap().len()), (vec!["a.db".into()], len));
    }
    println!("a log of 1,000,000 blocks: {:?}", f.compact_with(1_000_000).map_err(|e| e.to_string()));
    keep(&mut s, 500);
    println!("fewer rows: {:?}", f.compact());
    assert_eq!(count(&mut s), 500);
    drop((s, f));
    assert_eq!(count(&mut SqlFile::open(&p, STEPS).unwrap().session().unwrap()), 500);
}
#[test]
#[ignore]
fn c_fsize() {
    if !is_child() { return }
    unsafe { signal(25, 1); }
    let d = Dir::new("fsize");
    for (i, back) in [false, true].into_iter().enumerate() {
        let p = d.at(&format!("{i}.db"));
        let (f, mut s) = made(&p, Flushes::Two);
        fill(&mut s, 0, 100);
        let r = thread::scope(|t| {
            if back { t.spawn(|| { while f.turn() == 0 { std::hint::spin_loop() } limit(1, u64::MAX) }); }
            limit(1, 4096);
            for i in 100..110 { s.run_lazy(b"INSERT INTO t VALUES ($1, 'lazy')", &vec![Val::Int(i)]).unwrap(); }
            f.compact_with(100)
        });
        println!("writes fail{}: compact {:?}", if back { " only until the database is closed" } else { "" }, r.as_ref().map_err(|e| e.to_string()));
        println!("  a statement {:?}", run(&mut f.session().unwrap_or_else(|_| { limit(1, u64::MAX); println!("  again {:?}", f.again(f.turn())); f.session().unwrap() }), "SELECT 1").is_ok());
        limit(1, u64::MAX);
        let (a, b) = (f.sync(), s.sync());
        let n = count(&mut f.session().unwrap());
        println!("  sync of the file {:?}, of the session {:?}, rows {n} of 110, turn {}, {:?}", a, b, f.turn(), d.names());
        assert!(n == 110 || a.is_err() || b.is_err(), "lost and nobody told");
    }
}
#[test]
fn failing_writes() {
    // through a pipe: the limit is for its output too, if that is a file
    let o = child("c_fsize").output().unwrap();
    assert!(o.status.success(), "{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
}

// ---- 5: contents
#[test]
fn a_row_too_long_for_the_new_log() {
    let d = Dir::new("long");
    let p = d.at("a.db");
    let f = SqlFile::create(&p, Size { log: 4000, pages: 9000 }, STEPS).unwrap();
    let mut s = f.session().unwrap();
    run(&mut s, "CREATE TABLE t (id INT PRIMARY KEY, v TEXT)").unwrap();
    let mut n = 0;
    for l in [900_000, 3_000_000, 8_000_000] { let r = put(&mut s, n, l); println!("a row of {l}: {:?}", r.as_ref().err()); if r.is_ok() { n += 1 } }
    println!("compact {:?}", f.compact());
    for log in [5, 64, 300, 4000] {
        let t = Instant::now();
        println!("log {log}: {:?} {:?}", f.compact_with(log).map_err(|e| e.to_string()), t.elapsed());
        assert_eq!(count(&mut s), n);
        assert_eq!(d.names(), ["a.db"]);
    }
}
#[test]
fn empty_and_kinds() {
    let d = Dir::new("empty");
    for (i, k) in [Flushes::One, Flushes::Two].into_iter().enumerate() {
        let p = d.at(&format!("{i}.db"));
        let f = SqlFile::create_as(&p, SMALL, STEPS, k).unwrap();
        println!("{:?} {:?}", f.compact(), f.compact());
        println!("smallest log {:?}", f.compact_with(5));
        f.compact_with(64).unwrap();
        let mut s = f.session().unwrap();
        run(&mut s, "CREATE TABLE t (id INT PRIMARY KEY, v TEXT)").unwrap();
        run(&mut s, "CREATE INDEX i ON t (v)").unwrap();
        for i in 0..200 { put(&mut s, i, 100).unwrap(); }
        f.compact_with(64).unwrap();
        assert_eq!(count(&mut s), 200);
        assert_eq!(head(&p).unwrap().flushes, k);
        drop((s, f));
        assert_eq!(count(&mut SqlFile::open(&p, STEPS).unwrap().session().unwrap()), 200);
    }
}
#[test]
fn damaged() {
    let d = Dir::new("damage");
    let p = d.at("a.db");
    let (f, mut s) = made(&p, Flushes::Two);
    fill(&mut s, 0, 3000);
    drop((s, f));
    // a page of rows
    let h = std::fs::File::options().read(true).write(true).open(&p).unwrap();
    let n = h.metadata().unwrap().len() / BLOCK as u64;
    let mut hit = 0;
    for b in (0..n).rev() {
        let mut x = vec![0; BLOCK];
        h.read_exact_at(&mut x, b * BLOCK as u64).unwrap();
        if x.windows(300).any(|w| w == [b'x'; 300]) && b > n / 3 { hit += 1; if hit == 100 { h.write_all_at(b"BAD", b * BLOCK as u64 + 2000).unwrap(); break } }
    }
    let f = SqlFile::open(&p, STEPS).unwrap();
    println!("check {:?}", f.check().map(|c| c.0.len()));
    let ino = std::fs::metadata(&p).unwrap().ino();
    let (a, b) = (f.compact(), f.compact_with(300));
    println!("compact: {:?}, compact_with: {:?}", a.as_ref().map_err(|e| e.to_string()), b.as_ref().map_err(|e| e.to_string()));
    assert!(a.is_err() && b.is_err());
    assert_eq!((std::fs::metadata(&p).unwrap().ino(), d.names()), (ino, vec!["a.db".to_string()]));
    let mut s = f.session().unwrap();
    println!("goes on: insert {:?}, scan {:?}, check {:?}", put(&mut s, 9000, 1).is_ok(), run(&mut s, "SELECT SUM(LENGTH(v)) FROM t").err().map(|e| e.to_string()), f.check().map(|c| c.0.len()));
    let e = b.unwrap_err().to_string();
    assert!(!e.contains("a device failed"), "damage is told as: {e}");
}

// ---- 6: threads
#[test]
fn all_at_once() {
    let d = Dir::new("all");
    let p = d.at("a.db");
    let f = SqlFile::create(&p, Size { log: 64, pages: 60 }, Growth { step: 20, most: 1 << 22 }).unwrap();
    let mut s = f.session().unwrap();
    run(&mut s, "CREATE TABLE t (id INT PRIMARY KEY, v TEXT)").unwrap();
    run(&mut s, "CREATE TABLE a (id INT PRIMARY KEY, n INT)").unwrap();
    for i in 0..4 { run(&mut s, &format!("INSERT INTO a VALUES ({i}, 1000)")).unwrap(); }
    run(&mut s, "INSERT INTO a VALUES (9, 0)").unwrap();
    let (stop, over) = (AtomicBool::new(false), Arc::new(AtomicBool::new(false)));
    let o = over.clone();
    thread::spawn(move || { for _ in 0..900 { thread::sleep(Duration::from_millis(100)); if o.load(SeqCst) { return } } println!("DEADLOCK"); std::process::abort() });
    let (rows, incs, compacts, agains, backups, moved, opened) = (AtomicI64::new(0), AtomicI64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0));
    thread::scope(|t| {
        for w in 0..3i64 {
            let (f, stop, rows, incs) = (&f, &stop, &rows, &incs);
            t.spawn(move || {
                let mut s = f.session().unwrap();
                let mut i = 0;
                while !stop.load(SeqCst) {
                    // an autocommitted statement that would show it if it were run twice, or not at all
                    if w == 0 { s.run_lazy(b"UPDATE a SET n = n + 1 WHERE id = 9", &vec![]).unwrap(); } else { run(&mut s, "UPDATE a SET n = n + 1 WHERE id = 9").unwrap(); }
                    incs.fetch_add(1, SeqCst);
                    put(&mut s, w * 10_000_000 + i, 1500).unwrap();
                    rows.fetch_add(1, SeqCst);
                    i += 1;
                }
                s.sync().unwrap();
            });
        }
        for w in 0..2 {
            let (f, stop, moved) = (&f, &stop, &moved);
            t.spawn(move || {
                let mut s = f.session().unwrap();
                while !stop.load(SeqCst) {
                    let r = ["BEGIN", &format!("UPDATE a SET n = n - 1 WHERE id = {w}"), &format!("UPDATE a SET n = n + 1 WHERE id = {}", w + 2), "COMMIT"].iter().try_for_each(|q| run(&mut s, q).map(drop));
                    match r { Ok(()) => { moved.fetch_add(1, SeqCst); }, Err(Fail::RolledBack | Fail::Store(DbError::Full | DbError::Conflict)) => { let _ = run(&mut s, "ROLLBACK"); }, Err(e) => panic!("{e:?}") }
                }
            });
        }
        t.spawn(|| while !stop.load(SeqCst) {
            let r = f.reader().unwrap();
            match r.query(b"SELECT SUM(n) FROM a WHERE id < 5", &vec![]) { Ok(o) => assert_eq!(int(Ok(o)), 4000), Err(dbkv::session::many::Refused::Closed) => {}, Err(_) => panic!("reader") }
        });
        for k in 0..2 { let (f, stop, compacts) = (&f, &stop, &compacts); t.spawn(move || while !stop.load(SeqCst) { if k == 0 { f.compact().unwrap(); } else { f.compact_with(64 + compacts.load(SeqCst) % 9).unwrap(); } compacts.fetch_add(1, SeqCst); thread::sleep(Duration::from_millis(150)); }); }
        t.spawn(|| while !stop.load(SeqCst) { f.again(f.turn()).unwrap(); agains.fetch_add(1, SeqCst); thread::sleep(Duration::from_millis(90)); });
        t.spawn(|| { let b = d.at("b.db"); while !stop.load(SeqCst) {
            let (dr, dev) = Draft::new(&b, Size { log: 64, pages: 30000 }).unwrap();
            if let Ok(x) = f.backup(dev, 64, 500) { let x = Sql::new(x); let n = int(x.session().unwrap().run(b"SELECT SUM(n) FROM a WHERE id < 5", &vec![])); assert_eq!(n, 4000); backups.fetch_add(1, SeqCst); }
            drop(dr);
        } });
        for _ in 0..2 { t.spawn(|| while !stop.load(SeqCst) { match SqlFile::open(&p, STEPS) { Ok(_) => { opened.fetch_add(1, SeqCst); }, Err(NotOpened::InUse) => {}, Err(NotOpened::File(e)) if e.to_string().contains("another file has the name") => {}, Err(e) => panic!("{e:?}") } }); }
        thread::sleep(Duration::from_secs(20));
        stop.store(true, SeqCst);
    });
    over.store(true, SeqCst);
    println!("{} rows, {} transfers, {} compactions, {} agains, {} backups, opened by another {}, turn {}", rows.load(SeqCst), moved.load(SeqCst), compacts.load(SeqCst), agains.load(SeqCst), backups.load(SeqCst), opened.load(SeqCst), f.turn());
    let look = |s: &mut Session| (count(s), int(run(s, "SELECT n FROM a WHERE id = 9")), int(run(s, "SELECT SUM(n) FROM a WHERE id < 5")));
    let want = (rows.load(SeqCst), incs.load(SeqCst), 4000);
    assert_eq!(look(&mut s), want);
    assert_eq!(opened.load(SeqCst), 0);
    drop((s, f));
    let f = SqlFile::open(&p, STEPS).unwrap();
    assert_eq!(look(&mut f.session().unwrap()), want);
    assert!(f.check().unwrap().0.is_empty());
    assert_eq!(d.names(), ["a.db"]);
}

// ---- 7: kills
#[test]
#[ignore]
fn c_kill() {
    let Ok(p) = std::env::var("DBFILE") else { return };
    let base: i64 = std::env::var("BASE").unwrap().parse().unwrap();
    let f = match SqlFile::open_or_create_as(Path::new(&p), Size { log: 64, pages: 60 }, Growth { step: 40, most: 1 << 22 }, if p.contains("one") { Flushes::One } else { Flushes::Two }) { Ok(f) => f, Err(e) => { println!("\nno {e:?}"); return } };
    let mut s = f.session().unwrap();
    let _ = run(&mut s, "CREATE TABLE t (id INT PRIMARY KEY, v TEXT)");
    thread::scope(|t| {
        for w in 0..3 {
            let f = &f;
            t.spawn(move || {
                let mut s = f.session().unwrap();
                for i in 0.. {
                    let id = base + i * 3 + w;
                    if w == 2 {
                        let r = (0..5).try_for_each(|j| s.run_lazy(b"INSERT INTO t VALUES ($1, 'z')", &vec![Val::Int(-(id * 5 + j) - 1)]).map(drop)).and_then(|_| s.sync());
                        println!("\n{} {}", if r.is_ok() { "ok" } else { "err" }, (0..5).map(|j| (-(id * 5 + j) - 1).to_string()).collect::<Vec<_>>().join(" "));
                    } else {
                        let r = put(&mut s, id, 2000);
                        println!("\n{} {id}", if r.is_ok() { "ok" } else { "err" });
                    }
                }
            });
        }
        t.spawn(|| for i in 0.. { match if i % 2 == 0 { f.compact_with(64 + i % 5) } else { f.compact() } { Ok(_) => println!("\ncompacted"), Err(e) => println!("\nerr compact {e:?}") } });
    });
}
#[test]
fn killed_while_compacting() {
    let d = Dir::new("kill");
    for kind in ["one", "two"] {
        let p = d.at(&format!("{kind}.db"));
        let (mut told, mut compacted, mut left) = (vec![], 0, 0);
        // 50 kills, and more until they have met enough, however slow the machine
        for k in 0..500u64 {
            if k >= 50 && compacted > 20 && left > 3 { break }
            let mut c = child("c_kill").env("DBFILE", &p).env("BASE", (k * 1_000_000).to_string()).stdout(Stdio::piped()).stderr(Stdio::null()).spawn().unwrap();
            thread::sleep(Duration::from_millis(20 + k * 37 % 211 + k / 50 * 200));
            c.kill().unwrap();
            for l in BufReader::new(c.stdout.take().unwrap()).lines().map_while(Result::ok) {
                assert!(!l.starts_with("err") && !l.starts_with("no "), "round {k}: {l}");
                if let Some(x) = l.strip_prefix("ok ") { told.extend(x.split(' ').filter_map(|x| x.parse::<i64>().ok())); }
                compacted += usize::from(l == "compacted");
            }
            c.wait().unwrap();
            left += usize::from(draft(&p).exists());
            if !p.exists() { continue }
            let f = SqlFile::open(&p, STEPS).unwrap();
            let mut s = f.session().unwrap();
            for id in told.iter().rev().take(300) { assert_eq!(int(run(&mut s, &format!("SELECT COUNT(*) FROM t WHERE id = {id}"))), 1, "round {k}: {id} was told and is gone"); }
            if k % 10 == 9 { assert!(f.check().unwrap().0.is_empty()); assert!(count(&mut s) >= told.len() as i64); }
        }
        println!("{kind}: {} rows told, {compacted} compactions, {left} kills left an -unfinished", told.len());
        assert!(compacted > 20 && left > 3);
        SqlFile::open(&p, STEPS).unwrap().compact_with(64).unwrap();
        assert!(!draft(&p).exists());
    }
}

// ---- 8: claims
#[test]
#[ignore]
fn c_time() {
    let Ok(what) = std::env::var("CHILD_HOW") else { return };
    let (n, len, index) = match &*what { "small" => (200_000, 20, false), "index" => (100_000, 20, true), "kib" => (60_000, 900, false), _ => (6_000, 20_000, false) };
    let d = Dir::new("time");
    let f = SqlFile::create(&d.at("a.db"), Size { log: 4000, pages: 40000 }, Growth::default()).unwrap();
    f.set_cache(500);
    let mut s = f.session().unwrap();
    run(&mut s, "CREATE TABLE t (id INT PRIMARY KEY, v TEXT)").unwrap();
    if index { run(&mut s, "CREATE INDEX i ON t (v)").unwrap(); }
    for i in 0..n { s.run_lazy(b"INSERT INTO t VALUES ($1, $2)", &vec![Val::Int(i), Val::Text(format!("{i:0>len$}").into_bytes())]).unwrap(); }
    s.sync().unwrap();
    std::fs::write("/proc/self/clear_refs", "5").unwrap();
    let (r0, t) = (rss("VmRSS"), Instant::now());
    let r = f.compact_with(4000).unwrap();
    let e = t.elapsed();
    let t2 = Instant::now();
    let r2 = f.compact().unwrap();
    println!("{what}: {n} rows of {len}, {r:?}, {e:?}, {:.1} us a row; memory {r0} kB, peak {} kB; again {r2:?} {:?}", e.as_micros() as f64 / n as f64, rss("VmHWM"), t2.elapsed());
}
#[test]
#[ignore]
fn time_and_memory() { for w in ["small", "index", "kib", "long"] { assert!(child("c_time").env("CHILD_HOW", w).status().unwrap().success()); } }

struct Dev(Vec<Vec<u8>>, Arc<(AtomicBool, std::sync::Mutex<Vec<Vec<u8>>>)>);
impl Disk for Dev {
    fn read(&self, b: u64) -> Result<Vec<u8>, IoError> { Ok(self.0[b as usize].clone()) }
    fn write(&mut self, b: u64, x: &[u8]) -> Result<(), IoError> { self.0[b as usize] = x.to_vec(); Ok(()) }
    /// All gets to the drive, and then it says that it failed.
    fn flush(&mut self) -> Result<(), IoError> { *self.1 .1.lock().unwrap() = self.0.clone(); if self.1 .0.load(SeqCst) { Err(IoError) } else { Ok(()) } }
    fn blocks(&self) -> u64 { self.0.len() as u64 }
}
#[test]
fn what_io_says() {
    let c = Arc::new((AtomicBool::new(false), Default::default()));
    let db = Sql::new(session::Sql::create_as(Dev(vec![vec![0; 4096]; 900], c.clone()), 100, Flushes::One).ok().unwrap());
    let mut s = db.session().unwrap();
    s.run(b"CREATE TABLE t (id INT PRIMARY KEY)", &vec![]).unwrap();
    c.0.store(true, SeqCst);
    let e = s.run(b"INSERT INTO t VALUES (1)", &vec![]).err().unwrap();
    c.0.store(false, SeqCst);
    let media = c.1.lock().unwrap().clone();
    db.reopen(|| session::Sql::open(Dev(media, c.clone())).map_err(|_| ())).unwrap();
    let n = int(db.session().unwrap().run(b"SELECT COUNT(*) FROM t", &vec![]));
    println!("said: \"{e}\"; after a reopen the row is there {n} times");
    assert!(n == 0 || !e.to_string().contains("rolled back"));
}

/// The longest row that the log took, at every place in a page: the copy's log, which is as long, must take it too.
#[test]
fn the_longest_row_is_copied() {
    let d = Dir::new("most");
    for k in [Flushes::One, Flushes::Two] {
        let (mut bad, mut at) = (vec![], 0);
        for before in 0..24 {
            let p = d.at(&format!("{k:?}{before}.db"));
            let f = SqlFile::create_as(&p, Size { log: 64, pages: 700 }, STEPS, k).unwrap();
            let mut s = f.session().unwrap();
            run(&mut s, "CREATE TABLE t (id INT PRIMARY KEY, v TEXT)").unwrap();
            for i in 0..before * 5 { put(&mut s, i, 150 + i as usize % 7 * 90).unwrap(); }
            let (mut lo, mut hi) = (1000, 400_000);
            while hi - lo > 1 {
                let m = (lo + hi) / 2;
                if put(&mut s, 5000, m).is_ok() { run(&mut s, "DELETE FROM t WHERE id = 5000").unwrap(); lo = m } else { hi = m }
            }
            put(&mut s, 5000, lo).unwrap();
            at = lo;
            if let Err(e) = f.compact_with(64) { bad.push((before, lo, e.to_string())); }
        }
        println!("{k:?}: longest {at}, refused by the copy: {bad:?}");
        assert!(bad.is_empty());
    }
}
#[test]
#[ignore]
fn c_leaks() {
    if !is_child() { return }
    let d = Dir::new("leak");
    let (f, mut s) = made(&d.at("a.db"), Flushes::Two);
    fill(&mut s, 0, 500);
    f.compact_with(64).unwrap();
    let fds = || std::fs::read_dir("/proc/self/fd").unwrap().count();
    let (a, m) = (fds(), rss("VmRSS"));
    for i in 0..100 { f.compact_with(64 + i % 3).unwrap(); if i % 10 == 0 { assert!(f.compact_with(0).is_err()); } }
    println!("100 compactions: {a} descriptors, then {}; {m} kB, then {}", fds(), rss("VmRSS"));
    assert_eq!(a, fds());
    // each once left the pages of two caches
    assert!(rss("VmRSS") < m + 8000);
}
#[test]
fn leaks() { assert!(child("c_leaks").status().unwrap().success()); }
/// What each of `again`, `compact`, `compact_with` leaves in memory, for two sizes of database.
#[test]
#[ignore]
fn c_leak_of() {
    let Ok(what) = std::env::var("CHILD_HOW") else { return };
    let d = Dir::new("leakof");
    for rows in [100, 3000] {
        let p = d.at(&format!("{rows}.db"));
        let (f, mut s) = made(&p, Flushes::Two);
        fill(&mut s, 0, rows);
        f.compact_with(64).unwrap();
        let mut at = vec![rss("VmRSS")];
        for _ in 0..4 {
            for _ in 0..40 {
                match &*what {
                    "again" => drop(f.again(f.turn()).unwrap()),
                    "compact" => drop(f.compact().unwrap()),
                    "with" => drop(f.compact_with(64).unwrap()),
                    "again+reads" => { f.again(f.turn()).unwrap(); run(&mut s, "SELECT SUM(LENGTH(v)) FROM t").unwrap(); },
                    "new" => { let q = d.at("n.db"); drop(SqlFile::create(&q, SMALL, STEPS).unwrap()); std::fs::remove_file(&q).unwrap(); },
                    _ => {
                        // the same work without a `Sql` around it
                        let c = SqlFile::open(&p, STEPS).err();
                        assert!(c.is_some());
                    },
                }
            }
            at.push(rss("VmRSS"));
        }
        println!("{what}, {rows} rows: kB after 0, 40, 80, 120, 160 times: {at:?}");
    }
}
#[test]
#[ignore]
fn leak_of() { for w in ["again", "again+reads", "compact", "with", "new"] { assert!(child("c_leak_of").env("CHILD_HOW", w).status().unwrap().success()); } }

/// For valgrind: ten times `again` with all pages in memory.
#[test]
#[ignore]
fn c_ten() {
    let d = Dir::new("ten");
    let (f, mut s) = made(&d.at("a.db"), Flushes::Two);
    fill(&mut s, 0, 300);
    for _ in 0..10 { f.again(f.turn()).unwrap(); run(&mut s, "SELECT SUM(LENGTH(v)) FROM t").unwrap(); }
}
