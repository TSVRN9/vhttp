//! `db_guard::file` where it is hard: many who create at once, the greatest length, no room, no name, kills (docs/db/reviews/file.md).
use db_disk::disk::BLOCK;
use db_guard::file::{log_like, Growth, NotOpened, Session, Size, SqlFile};
use db_query::exec::Out;
use db_query::val::Val;
use dbkv::session::Fail;
use dbpager::vol::{blocks_for, parts, MAX_LOG};
use dbspec::seams::DbError;
use std::fs::File;
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::SeqCst};
use std::sync::{mpsc, Barrier};
use std::thread;
use std::time::{Duration, Instant};

struct Dir(PathBuf);
impl Dir {
    fn new(name: &str) -> Dir {
        let d = std::env::temp_dir().join(format!("harder-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir(&d).unwrap();
        Dir(d)
    }
    fn at(&self, f: &str) -> PathBuf {
        self.0.join(f)
    }
}
impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

const SMALL: Size = Size { log: 64, pages: 60 };
const SLOW: Growth = Growth { step: 40, most: u64::MAX };

fn say<T>(r: &Result<T, Fail>) -> String {
    match r {
        Ok(_) => "Ok".into(),
        Err(Fail::Sql(_)) => "Sql".into(),
        Err(Fail::Limit) => "Limit".into(),
        Err(Fail::Store(e)) => format!("{e:?}"),
        Err(Fail::RolledBack) => "RolledBack".into(),
        Err(Fail::Closed) => "Closed".into(),
        Err(Fail::NoConn) => "NoConn".into(),
    }
}
fn blocks(p: &Path) -> u64 {
    std::fs::metadata(p).unwrap().len() / BLOCK as u64
}
fn table(db: &SqlFile) -> Session {
    let mut s = db.session().ok().unwrap();
    assert!(s.run(b"CREATE TABLE t (id INT PRIMARY KEY, x TEXT)", &vec![]).is_ok());
    s
}
fn put(s: &mut Session, i: i64, n: usize) -> Result<Out, Fail> {
    s.run(b"INSERT INTO t VALUES ($1, $2)", &vec![Val::Int(i), Val::Text(vec![b'x'; n])])
}
fn int(r: Result<Out, Fail>) -> i64 {
    match r {
        Ok(Out::Rows(_, r)) => match r[0][0] { Val::Int(i) => i, _ => panic!() },
        r => panic!("{}", say(&r)),
    }
}
fn count(s: &mut Session) -> i64 {
    int(s.run(b"SELECT COUNT(*) FROM t", &vec![]))
}
/// A file at its greatest length and full; and how long that is.
fn at_the_limit(p: &Path) -> (SqlFile, i64) {
    drop(SqlFile::create(p, SMALL, SLOW).unwrap());
    let db = SqlFile::open(p, Growth { step: 40, most: blocks(p) }).unwrap();
    let mut s = table(&db);
    let mut n = 0;
    while put(&mut s, n, 5000).is_ok() {
        n += 1;
    }
    (db, n)
}

/// A statement that no log of this size takes: `TooBig` whatever the file's length. The file may grow for it, but that ends.
#[test]
fn growth_for_a_statement_that_can_never_run() {
    let dir = Dir::new("toobig");
    let p = dir.at("a.db");
    let db = SqlFile::create(&p, SMALL, Growth { step: 40, most: 60_000 }).unwrap();
    let mut s = table(&db);
    let vals: Vec<String> = (0..4000).map(|i| format!("({i}, 'xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx')")).collect();
    let was = blocks(&p);
    let r = s.run(format!("INSERT INTO t VALUES {}", vals.join(",")).as_bytes(), &vec![]);
    println!("{}: {was} blocks, then {}, opened {} times", say(&r), blocks(&p), db.turn());
    assert_eq!(say(&r), "TooBig");
    assert!(blocks(&p) < 2 * was);
}

/// It cannot get longer: then `Full` has no reason to end what others have open.
#[test]
fn full_at_the_limit_ends_others_transactions() {
    let dir = Dir::new("limit");
    let (db, n) = at_the_limit(&dir.at("a.db"));
    let (mut a, mut b) = (db.session().ok().unwrap(), db.session().ok().unwrap());
    assert!(a.run(b"BEGIN", &vec![]).is_ok());
    // the one who would make room
    let d = a.run(b"DELETE FROM t WHERE id < 5", &vec![]);
    let r = db.reader().ok().unwrap();
    let f = put(&mut b, n, 5000);
    let c = a.run(b"COMMIT", &vec![]);
    println!("delete {}, other's insert {}, commit {}, reader {}", say(&d), say(&f), say(&c), r.query(b"SELECT 1", &vec![]).is_ok());
    assert_eq!(say(&c), "Ok");
}

/// Four threads insert at the limit; one wants to make room with a transaction of three statements.
#[test]
fn starvation_at_the_limit() {
    let dir = Dir::new("starve");
    let (db, n) = at_the_limit(&dir.at("a.db"));
    let stop = AtomicBool::new(false);
    let fulls = AtomicU64::new(0);
    let (mut tries, mut ok) = (0, false);
    let t0 = db.turn();
    thread::scope(|t| {
        for w in 0..4 {
            let (db, stop, fulls) = (&db, &stop, &fulls);
            t.spawn(move || {
                let mut s = db.session().ok().unwrap();
                while !stop.load(SeqCst) {
                    if put(&mut s, n + w, 5000).is_err() { fulls.fetch_add(1, SeqCst); }
                }
            });
        }
        let mut s = db.session().ok().unwrap();
        let end = Instant::now() + Duration::from_secs(5);
        while Instant::now() < end && !ok {
            tries += 1;
            ok = s.run(b"BEGIN", &vec![]).and_then(|_| s.run(b"SELECT COUNT(*) FROM t", &vec![])).and_then(|_| s.run(b"DELETE FROM t WHERE id < 5", &vec![])).and_then(|_| s.run(b"COMMIT", &vec![])).is_ok();
            if !ok { let _ = s.run(b"ROLLBACK", &vec![]); }
        }
        stop.store(true, SeqCst);
    });
    println!("room made: {ok} after {tries} tries; {} Full answers, {} reopens", fulls.load(SeqCst), db.turn() - t0);
    assert!(ok && tries < 5);
}

/// The file is deleted while it is open. What is in it can still be saved with `backup`, also after it was full.
#[test]
fn deleted_then_full() {
    let dir = Dir::new("deleted");
    let p = dir.at("a.db");
    let db = SqlFile::create(&p, SMALL, SLOW).unwrap();
    let mut s = table(&db);
    assert!(put(&mut s, -1, 10).is_ok());
    std::fs::remove_file(&p).unwrap();
    assert_eq!(count(&mut s), 1);
    let (mut n, mut r) = (0, String::new());
    for i in 0..1000 {
        r = say(&put(&mut s, i, 5000));
        if r != "Ok" { break; }
        n += 1;
    }
    let after = say(&s.run(b"SELECT COUNT(*) FROM t", &vec![]));
    println!("{n} acknowledged; the next said {r}; a SELECT now says {after}; again: {:?}", db.again(db.turn()).err());
    assert_eq!(after, "Ok");
}

/// The same with a rename: the database goes on, and grows, under its new name.
#[test]
fn renamed_then_full() {
    let dir = Dir::new("renamed");
    let p = dir.at("a.db");
    let db = SqlFile::create(&p, SMALL, SLOW).unwrap();
    let mut s = table(&db);
    std::fs::rename(&p, dir.at("b.db")).unwrap();
    let mut n = 0;
    while db.turn() < 3 { put(&mut s, n, 5000).ok().unwrap(); n += 1; }
    drop((s, db));
    let db = SqlFile::open(&dir.at("b.db"), SLOW).unwrap();
    assert_eq!(count(&mut db.session().ok().unwrap()), n);
}

struct Mnt(PathBuf);
impl Drop for Mnt {
    fn drop(&mut self) {
        let _ = Command::new("umount").arg("-l").arg(&self.0).status();
    }
}
/// threads.md: "If the drive has no room the old file is opened as it was, and `Full` is the answer."
#[test]
fn no_room_on_the_drive() {
    let dir = Dir::new("enospc");
    let m = dir.at("m");
    std::fs::create_dir(&m).unwrap();
    if !Command::new("mount").args(["-t", "tmpfs", "-o", "size=3m", "tmpfs"]).arg(&m).status().is_ok_and(|s| s.success()) {
        println!("cannot mount");
        return;
    }
    let _m = Mnt(m.clone());
    let p = m.join("a.db");
    // a quarter of the drive; the step does not fit
    let db = SqlFile::create(&p, SMALL, Growth { step: 4096, most: u64::MAX }).unwrap();
    let mut s = table(&db);
    let was = blocks(&p);
    let mut n = 0;
    let mut first = None;
    for i in 0..2000 {
        let r = put(&mut s, i, 5000);
        if r.is_ok() { n += 1; } else if first.is_none() { first = Some((n, say(&r), blocks(&p))); } else { println!("second refusal after {n}: {}", say(&r)); break; }
    }
    let other = std::fs::write(m.join("other"), [1; 4096]);
    println!("{was} blocks at first; first refusal (rows, answer, blocks) {first:?}; now {n} rows, {} blocks; another file: {:?}", blocks(&p), other.as_ref().err());
    assert_eq!(count(&mut s), n);
    drop(s);
    drop(db);
    let db = SqlFile::open(&p, SLOW).unwrap();
    assert_eq!(count(&mut db.session().ok().unwrap()), n);
    assert_eq!(first.unwrap().2, was, "the file is not as it was, and the drive is full");
}

extern "C" {
    fn setrlimit(r: i32, l: *const [u64; 2]) -> i32;
    fn signal(s: i32, h: usize) -> usize;
}
fn fsize(n: u64) {
    unsafe {
        signal(25, 1);
        assert_eq!(setrlimit(1, &[n, u64::MAX]), 0);
    }
}
/// The flush before a growth fails: `SqlFile::sync` must say so. Run alone (the limit is of the process):
/// writes past the first 4 KiB fail until the database is closed.
#[test]
#[ignore]
fn growth_swallows_short() {
    let dir = Dir::new("short");
    // how many fit
    let db = SqlFile::create(&dir.at("probe"), SMALL, SLOW).unwrap();
    let mut s = table(&db);
    let mut fit = 0;
    while db.turn() == 0 { put(&mut s, fit, 5000).ok().unwrap(); fit += 1; }
    let mut seen = 0;
    for round in 0..30 {
        let db = SqlFile::create(&dir.at(&format!("{round}")), SMALL, SLOW).unwrap();
        let mut s = table(&db);
        for i in 0..fit - 4 { put(&mut s, i, 5000).ok().unwrap(); }
        assert_eq!(db.turn(), 0);
        let (go, over) = (AtomicBool::new(false), AtomicBool::new(false));
        let r = thread::scope(|sc| {
            let (go, db, over) = (&go, &db, &over);
            sc.spawn(move || {
                go.store(true, SeqCst);
                while db.turn() == 0 && !over.load(SeqCst) { std::hint::spin_loop(); }
                fsize(u64::MAX);
            });
            while !go.load(SeqCst) {}
            fsize(4096);
            // a lazy commit by a session that is gone; who made it will ask `db.sync()`
            let first = db.session().ok().unwrap().run_lazy(b"UPDATE t SET x = 'lazy' WHERE id = 0", &vec![]);
            assert!(first.is_ok());
            // another session finds the file full
            let mut r = String::new();
            for i in 0..10 {
                r = say(&s.run_lazy(b"INSERT INTO t VALUES ($1, $2)", &vec![Val::Int(1000 + i), Val::Text(vec![b'x'; 5000])]));
                if db.turn() > 0 || r != "Ok" { break; }
            }
            over.store(true, SeqCst);
            fsize(u64::MAX);
            r
        });
        let sync = db.sync();
        let there = db.session().ok().and_then(|mut s| s.run(b"SELECT COUNT(*) FROM t WHERE x = 'lazy'", &vec![]).ok());
        let there = match there { Some(o) => int(Ok(o)), None => -1 };
        println!("the insert {r}, sync {}, lazy commit there: {there}, turn {}", say(&sync), db.turn());
        seen += u32::from(sync.is_ok() && there == 0);
    }
    assert_eq!(seen, 0, "the commit is gone, and `db.sync()` says all is on the drive");
}

#[test]
fn many_create_at_once() {
    create_at_once(true);
}
#[test]
fn many_create_at_once_with_nothing_left_over() {
    create_at_once(false);
}
/// Another test that starts a process has all locks for a moment, between `fork` and `exec`.
fn opened(p: &Path) -> Option<SqlFile> {
    for _ in 0..200 {
        match SqlFile::open(p, SLOW) {
            Err(NotOpened::InUse) => thread::sleep(Duration::from_millis(5)),
            r => return r.ok(),
        }
    }
    None
}
/// Someone holds the lock of `path-new` or removes it while another makes its own: `create` that says `Ok` must have made the file that has the name.
fn create_at_once(left: bool) {
    let dir = Dir::new(if left { "race" } else { "race2" });
    let (mut bad, mut errs) = (0, std::collections::BTreeMap::new());
    for round in 0..600 {
        let p = dir.at(&format!("{round}.db"));
        if left { std::fs::write(dir.at(&format!("{round}.db-unfinished")), b"left by a crash").unwrap(); }
        let b = Barrier::new(4);
        let oks: Vec<_> = thread::scope(|t| {
            let hs: Vec<_> = (0..4i64).map(|w| {
                let (b, p) = (&b, &p);
                t.spawn(move || {
                    b.wait();
                    let db = SqlFile::create(p, Size { log: 5, pages: 20 }, SLOW)?;
                    let r = (|| { let mut s = db.session()?; s.run(b"CREATE TABLE t (id INT PRIMARY KEY, x TEXT)", &vec![])?; put(&mut s, w, 1) })();
                    Ok::<_, NotOpened>((w, say(&r)))
                })
            }).collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        let mut told = vec![];
        for r in oks {
            match r { Ok(x) => told.push(x), Err(e) => *errs.entry(format!("{e:?}")).or_insert(0) += 1 }
        }
        for (w, r) in told {
            let there = opened(&p).and_then(|db| db.session().ok()?.run(format!("SELECT COUNT(*) FROM t WHERE id = {w}").as_bytes(), &vec![]).ok());
            let there = there.map(|o| int(Ok(o)));
            if r == "Ok" && there != Some(1) { bad += 1; println!("round {round}: insert of {w} said Ok, and then {there:?}"); }
        }
    }
    println!("{bad} lost; {errs:?}");
    assert_eq!(bad, 0);
}

/// "refuses what is not its own".
#[test]
fn a_pipe() {
    let dir = Dir::new("pipe");
    let p = dir.at("a.db");
    assert!(Command::new("mkfifo").arg(&p).status().unwrap().success());
    let (tx, rx) = mpsc::channel();
    thread::spawn(move || tx.send(SqlFile::open(&p, SLOW).is_err()));
    assert_eq!(rx.recv_timeout(Duration::from_secs(3)), Ok(true), "open never returns");
}

/// Shortened while open: what is gone is named, not made up.
#[test]
fn shortened_while_open() {
    let dir = Dir::new("cut");
    let p = dir.at("a.db");
    let db = SqlFile::create(&p, SMALL, SLOW).unwrap();
    let mut s = table(&db);
    let mut n = 0;
    while db.turn() < 3 { put(&mut s, n, 5000).ok().unwrap(); n += 1; }
    File::options().write(true).open(&p).unwrap().set_len(180 * 4096).unwrap();
    let mut said = vec![];
    for i in 0..200 { said.push(say(&put(&mut s, n + i, 5000))); }
    said.dedup();
    println!("{n} rows, cut; then {said:?}; count {}; again {:?}; count {}; check {:?}", say(&s.run(b"SELECT SUM(LENGTH(x)) FROM t", &vec![])), db.again(s.turn()), say(&s.run(b"SELECT MAX(x) FROM t", &vec![])), db.check().map(|c| c.0.len()));
}

#[test]
fn a_symlink_and_a_relative_path() {
    let dir = Dir::new("link");
    std::fs::create_dir(dir.at("d")).unwrap();
    let p = dir.at("d/a.db");
    let l = dir.at("l.db");
    drop(SqlFile::create(&p, SMALL, SLOW).unwrap());
    std::os::unix::fs::symlink("d/a.db", &l).unwrap();
    let db = SqlFile::open(&l, SLOW).unwrap();
    let mut s = table(&db);
    let mut n = 0;
    while db.turn() < 2 { put(&mut s, n, 5000).ok().unwrap(); n += 1; }
    assert!(matches!(SqlFile::open(&p, SLOW), Err(NotOpened::InUse)));
    // the link goes elsewhere: the database stays with its file
    drop(SqlFile::create(&dir.at("b.db"), SMALL, SLOW).unwrap());
    std::fs::remove_file(&l).unwrap();
    std::os::unix::fs::symlink("b.db", &l).unwrap();
    assert!(db.again(db.turn()).is_ok());
    std::fs::remove_file(&l).unwrap();
    std::os::unix::fs::symlink("d/a.db", &l).unwrap();
    assert!(db.again(db.turn()).is_ok());
    assert_eq!(count(&mut s), n);
    let d = dir.at("dangling");
    std::os::unix::fs::symlink("nowhere", &d).unwrap();
    println!("dangling link: {:?}", SqlFile::open_or_create(&d, SMALL, SLOW).err());
}

#[test]
fn log_like_is_the_inverse_of_parts() {
    for n in 5..=MAX_LOG {
        assert_eq!(log_like(parts(n)), Some(n));
        assert!(log_like(parts(n) + 1).is_none_or(|m| parts(m) == parts(n) + 1));
    }
    assert_eq!((log_like(0), log_like(u64::MAX)), (None, None));
}

/// The child of `killed`: prints what it was told.
#[test]
#[ignore]
fn child() {
    let Ok(p) = std::env::var("DBFILE") else { return };
    let mut out = std::io::stdout();
    let db = match SqlFile::open_or_create(Path::new(&p), SMALL, SLOW) { Ok(d) => d, Err(e) => { writeln!(out, "\nno {e:?}").unwrap(); return } };
    let mut s = db.session().ok().unwrap();
    let _ = s.run(b"CREATE TABLE t (id INT PRIMARY KEY, x TEXT)", &vec![]);
    let base = std::env::var("BASE").unwrap().parse::<i64>().unwrap();
    writeln!(out, "\nopen").unwrap();
    thread::scope(|t| for w in 0..3 {
        let db = &db;
        t.spawn(move || {
            let mut s = db.session().ok().unwrap();
            for i in 0.. {
                let id = base + i * 3 + w;
                let r = put(&mut s, id, 5000);
                println!("\n{} {id}", if r.is_ok() { "ok" } else { "err" });
            }
        });
    });
}
/// kill -9 while it is made, filled and made longer, many times: each acknowledged row is there once, no error.
#[test]
fn killed() {
    let dir = Dir::new("kill");
    let mut left = std::collections::BTreeMap::new();
    for round in 0..6u64 {
        let p = dir.at(&format!("{round}.db"));
        let mut told: Vec<i64> = vec![];
        for k in 0..12u64 {
            let mut c = Command::new(std::env::current_exe().unwrap()).args(["child", "--exact", "--ignored", "--nocapture", "--test-threads=1"])
                .env("DBFILE", &p).env("BASE", (k * 1_000_000).to_string()).stdout(Stdio::piped()).stderr(Stdio::null()).spawn().unwrap();
            let ms = if k < 4 { 4 + (round * 7 + k * 5) % 23 } else { 30 + (round * 37 + k * 53) % 200 };
            thread::sleep(Duration::from_millis(ms));
            c.kill().unwrap();
            let lines: Vec<String> = BufReader::new(c.stdout.take().unwrap()).lines().map_while(Result::ok).collect();
            c.wait().unwrap();
            for l in lines {
                assert!(!l.starts_with("err") && !l.starts_with("no "), "{l}");
                if let Some(n) = l.strip_prefix("ok ") { told.extend(n.parse::<i64>()); }
            }
            let new = dir.at(&format!("{round}.db-unfinished"));
            *left.entry((p.exists(), new.exists())).or_insert(0) += 1;
        }
        if !p.exists() { continue; }
        let db = SqlFile::open(&p, SLOW).unwrap();
        let mut s = db.session().ok().unwrap();
        for id in &told {
            assert_eq!(int(s.run(b"SELECT COUNT(*) FROM t WHERE id = $1", &vec![Val::Int(*id)])), 1);
        }
        assert!(db.check().unwrap().0.is_empty());
        println!("round {round}: {} told, {} there, {} blocks", told.len(), if told.is_empty() { 0 } else { count(&mut s) }, blocks(&p));
    }
    println!("(path, path-new) after a kill: {left:?}");
}

#[test]
fn a_new_one_has_the_size_that_was_asked() {
    let dir = Dir::new("size");
    drop(SqlFile::create(&dir.at("a.db"), Size { log: 5, pages: 0 }, SLOW).map(|db| println!("{}", say(&db.session().ok().unwrap().run(b"CREATE TABLE t (id INT PRIMARY KEY)", &vec![])))));
    println!("{}", blocks_for(5, 0));
}

/// How far the file grows for an UPDATE that is `TooBig` at any length.
#[test]
fn growth_for_a_large_update() {
    let dir = Dir::new("update");
    let p = dir.at("a.db");
    let db = SqlFile::create(&p, SMALL, Growth { step: 40, most: 100_000 }).unwrap();
    let mut s = table(&db);
    for i in 0..200 {
        let v: Vec<String> = (0..100).map(|k| format!("({}, 'aaaaaaaaaaaaaaaaaaaa')", i * 100 + k)).collect();
        assert!(s.run_lazy(format!("INSERT INTO t VALUES {}", v.join(",")).as_bytes(), &vec![]).is_ok());
    }
    let (was, t) = (blocks(&p), db.turn());
    let start = Instant::now();
    let r = s.run(b"UPDATE t SET x = 'b'", &vec![]);
    println!("{}: {was} blocks, then {}, opened {} times, {:?}", say(&r), blocks(&p), db.turn() - t, start.elapsed());
    assert!(r.is_ok() || blocks(&p) == was);
}
