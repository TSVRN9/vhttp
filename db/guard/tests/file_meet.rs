//! `db_guard::file` when calls meet in the middle: a growth that fails, a rename whose flush fails, a `sync` during a `reopen` (docs/db/reviews/file.md, second round).
use db_disk::disk::BLOCK;
use db_guard::file::{Draft, Growth, Session, Size, SqlFile};
use db_guard::sql::Reopened;
use db_query::exec::Out;
use db_query::val::Val;
use dbkv::session::Fail;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicBool, Ordering::SeqCst};
use std::sync::mpsc;
use std::thread;
use std::time::Duration;

struct Dir(PathBuf);
impl Dir {
    fn new(name: &str) -> Dir {
        let d = std::env::temp_dir().join(format!("meet-{name}-{}", std::process::id()));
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
struct Mnt(PathBuf);
impl Drop for Mnt {
    fn drop(&mut self) {
        let _ = Command::new("umount").arg("-l").arg(&self.0).status();
    }
}
/// `None`: only root can mount.
fn tmpfs(dir: &Dir, size: &str) -> Option<Mnt> {
    let m = dir.at("m");
    std::fs::create_dir(&m).unwrap();
    let ok = Command::new("mount").args(["-t", "tmpfs", "-o", &format!("size={size}"), "tmpfs"]).arg(&m).status().is_ok_and(|s| s.success());
    ok.then_some(Mnt(m))
}
extern "C" {
    fn setrlimit(r: i32, l: *const [u64; 2]) -> i32;
    fn signal(s: i32, h: usize) -> usize;
}
fn limit(what: i32, n: u64, hard: u64) {
    unsafe {
        signal(25, 1);
        assert_eq!(setrlimit(what, &[n, hard]), 0);
    }
}

/// `again` while another thread makes the file longer: the new device counts blocks that are cut off when the drive turns out to be full.
#[test]
fn again_during_a_growth_that_fails() {
    let mut lost = 0;
    for round in 0..8 {
        let dir = Dir::new(&format!("cut{round}"));
        let Some(m) = tmpfs(&dir, "120m") else { return };
        let p = m.0.join("a.db");
        let db = SqlFile::create(&p, SMALL, Growth { step: 100_000, most: u64::MAX }).unwrap();
        let mut s = table(&db);
        let was = blocks(&p);
        let probe = {
            let q = SqlFile::create(&dir.at("probe"), SMALL, SLOW).unwrap();
            let mut z = table(&q);
            let mut n = 0;
            while q.turn() == 0 { put(&mut z, n, 5000).ok().unwrap(); n += 1; }
            n - 1
        };
        for i in 0..probe { put(&mut s, i, 5000).ok().unwrap(); }
        assert_eq!((db.turn(), blocks(&p)), (0, was));
        let over = AtomicBool::new(false);
        let (first, told) = thread::scope(|t| {
            let h = t.spawn(|| { let r = put(&mut s, 100_000, 5000); over.store(true, SeqCst); say(&r) });
            while blocks(&p) < was + 3000 && !over.load(SeqCst) { std::hint::spin_loop(); }
            let turn = db.turn();
            let _ = db.again(turn);
            let mut s = db.session().ok().unwrap();
            let mut told = vec![];
            for i in 0..5000 {
                if over.load(SeqCst) { break; }
                if put(&mut s, 200_000 + i, 5000).is_ok() { told.push(200_000 + i); }
            }
            (h.join().unwrap(), told)
        });
        let long = blocks(&p);
        drop(s);
        drop(db);
        let r = SqlFile::open(&p, SLOW);
        let mut gone = 0;
        let mut bad = 0;
        match &r {
            Err(e) => { println!("cannot be opened: {e:?}"); gone = told.len(); }
            Ok(db) => {
                bad = db.check().unwrap().0.len();
                let mut s = db.session().ok().unwrap();
                for id in &told {
                    let r = s.run(b"SELECT x FROM t WHERE id = $1", &vec![Val::Int(*id)]);
                    if !matches!(&r, Ok(Out::Rows(_, r)) if r.len() == 1) { gone += 1; }
                }
            }
        }
        println!("{was} blocks, then {long}; the one who grew: {first}; {} commits told meanwhile, {gone} of them gone, {bad} damaged pages", told.len());
        lost += gone;
    }
    assert_eq!(lost, 0);
}

/// README: "made whole or not at all". A creation that fails must not keep the room it took.
#[test]
fn a_creation_without_room_leaves_nothing() {
    let dir = Dir::new("left");
    let Some(m) = tmpfs(&dir, "3m") else { return };
    let p = m.0.join("a.db");
    let r = SqlFile::create(&p, Size { log: 64, pages: 2000 }, SLOW);
    let left: Vec<_> = std::fs::read_dir(&m.0).unwrap().map(|e| { let e = e.unwrap(); (e.file_name(), e.metadata().unwrap().len()) }).collect();
    println!("{:?}; left: {left:?}; another file: {:?}", r.err(), std::fs::write(m.0.join("other"), [1; 4096]).err());
    assert!(left.is_empty());
}

/// `Draft::replace`: the rename went well and the flush of the directory did not (no descriptor is left). The name is free then, and another creation takes it: the drop of the first `Draft` removes it.
/// The thread stands for another process that begins a draft; a rename needs no descriptor.
#[test]
#[ignore]
fn a_draft_that_was_renamed_removes_anothers() {
    let dir = Dir::new("window");
    let (p, new, other) = (dir.at("a.db"), dir.at("a.db-unfinished"), dir.at("theirs"));
    let mut hits = 0;
    for _ in 0..3000 {
        std::fs::write(&p, [1; BLOCK]).unwrap();
        let old = db_disk_file::FileDisk::open(&p).unwrap();
        let lock = old.lock().unwrap();
        std::fs::write(&other, b"theirs").unwrap();
        let (draft, _disk) = Draft::new(&p, Size { log: 5, pages: 1 }).unwrap();
        let (go, over) = (AtomicBool::new(false), AtomicBool::new(false));
        thread::scope(|t| {
            t.spawn(|| {
                go.store(true, SeqCst);
                while !over.load(SeqCst) {
                    if new.symlink_metadata().is_err() { let _ = std::fs::rename(&other, &new); break; }
                }
            });
            while !go.load(SeqCst) {}
            limit(7, 0, 4096);
            let r = draft.replace(&lock);
            limit(7, 1024, 4096);
            assert!(r.is_err());
            over.store(true, SeqCst);
        });
        if !new.exists() && !other.exists() { hits += 1; }
        let _ = std::fs::remove_file(&new);
        let _ = std::fs::remove_file(&other);
    }
    println!("{hits} times the file of another went");
    assert_eq!(hits, 0);
}

/// `sync` right after the turn changed: what was lost must be known by then.
#[test]
#[ignore]
fn sync_just_after_a_short() {
    let dir = Dir::new("window2");
    let (mut early, mut late) = (0, 0);
    for round in 0..400 {
        let p = dir.at(&format!("{round}"));
        let db = SqlFile::create(&p, SMALL, SLOW).unwrap();
        let mut s = table(&db);
        put(&mut s, 0, 10).ok().unwrap();
        assert!(s.run_lazy(b"UPDATE t SET x = 'lazy'", &vec![]).is_ok());
        drop(s);
        let go = AtomicBool::new(false);
        let r = thread::scope(|t| {
            let hs: Vec<_> = (0..3).map(|_| {
                let (db, go) = (db.clone(), &go);
                t.spawn(move || {
                    while !go.load(SeqCst) {}
                    while db.turn() == 0 { std::hint::spin_loop(); }
                    limit(1, u64::MAX, u64::MAX);
                    say(&db.sync())
                })
            }).collect();
            limit(1, 4096, u64::MAX);
            go.store(true, SeqCst);
            let a = db.again(0);
            limit(1, u64::MAX, u64::MAX);
            assert!(!matches!(a, Ok(Reopened::Whole)));
            (a.is_ok(), hs.into_iter().map(|h| h.join().unwrap()).collect::<Vec<_>>())
        });
        if r.0 {
            if r.1.iter().any(|x| x == "Ok") { early += 1; } else { late += 1; }
        }
        let _ = std::fs::remove_file(&p);
    }
    println!("{early} times `sync` said Ok for a commit that was gone, {late} times not");
    assert_eq!(early, 0);
}

/// Threads that fill, open again, sync, take clones and drop, with a greatest length.
#[test]
fn everything_at_once() {
    for round in 0..6 {
        let dir = Dir::new(&format!("all{round}"));
        let p = dir.at("a.db");
        let most = 1500;
        let db = SqlFile::create(&p, SMALL, Growth { step: 30, most }).unwrap();
        drop(table(&db));
        let (tx, rx) = mpsc::channel();
        let q = p.clone();
        thread::spawn(move || {
            let stop = AtomicBool::new(false);
            let told: Vec<i64> = thread::scope(|t| {
                for _ in 0..2 { t.spawn(|| while !stop.load(SeqCst) { let c = db.clone(); let _ = c.again(c.turn()); let _ = c.sync(); thread::sleep(Duration::from_millis(3)); }); }
                let hs: Vec<_> = (0..4i64).map(|w| { let (db, q) = (&db, &q); t.spawn(move || {
                    let mut told = vec![];
                    for i in 0..150 {
                        let c = db.clone();
                        let mut s = c.session().ok().unwrap();
                        drop(c);
                        let id = w * 1000 + i;
                        match put(&mut s, id, 5000) { Ok(_) => told.push(id), r => assert_eq!(say(&r), "Full") }
                        assert!(blocks(q) <= most);
                    }
                    told
                }) }).collect();
                let r = hs.into_iter().flat_map(|h| h.join().unwrap()).collect();
                stop.store(true, SeqCst);
                r
            });
            let mut s = db.session().ok().unwrap();
            for id in &told { assert_eq!(int(s.run(b"SELECT COUNT(*) FROM t WHERE id = $1", &vec![Val::Int(*id)])), 1); }
            assert!(db.check().unwrap().0.is_empty());
            assert_eq!(count(&mut s), told.len() as i64);
            tx.send((told.len(), db.turn())).unwrap();
        });
        println!("{:?}", rx.recv_timeout(Duration::from_secs(60)).expect("it hangs or failed"));
    }
}
