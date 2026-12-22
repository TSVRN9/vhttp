//! Files that `adopt` should take, and one that is far longer than what it holds. By a reviewer.
use db_cli::adopt::adopt;
use db_cli::files::{self, Size};
use db_cli::shell::why;
use db_query::val::{Val, Value};
use std::path::PathBuf;
use std::time::Instant;

struct Dir(PathBuf);
impl Dir {
    fn new(name: &str) -> Dir {
        let d = std::env::temp_dir().join(format!("adopt-more-{}-{name}", std::process::id()));
        std::fs::create_dir(&d).unwrap();
        Dir(d)
    }
}
impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn check(name: &str, size: Size, sql: Vec<(Vec<u8>, Vec<Value>)>) -> Result<(), String> {
    let d = Dir::new(name);
    let f = d.0.join("d");
    {
        let (mut db, _) = files::create(&f, size).unwrap();
        let c = db.connect();
        for (s, p) in sql {
            db.run(c, &s, &p).unwrap_or_else(|e| panic!("{}: {}", String::from_utf8_lossy(&s[..s.len().min(200)]), why(&e)));
        }
    }
    let r = adopt(&f).map(|_| ());
    println!("{name}: {r:?}");
    r
}

fn q(s: &str) -> (Vec<u8>, Vec<Value>) {
    (s.into(), vec![])
}

/// A row and its index were made by two transactions; the model makes them in one, which the same log does not hold.
#[test]
fn a_long_text_indexed_later() {
    let log = Size { log: 256, pages: 4000 };
    let t = Val::Text((0..700_000u32).map(|i| (i * 31 % 251) as u8).collect());
    check("late-index", log, vec![
        q("CREATE TABLE t (k INT PRIMARY KEY, x TEXT)"),
        (b"INSERT INTO t VALUES (1, $1)".to_vec(), vec![t]),
        q("CREATE INDEX i ON t (x)"),
    ]).unwrap();
}

#[test]
fn wide_tables() {
    let cols: Vec<_> = (0..999).map(|i| format!("c{i} TEXT")).collect();
    let mut v = vec![q(&format!("CREATE TABLE t (k INT PRIMARY KEY, {})", cols.join(", ")))];
    for i in 0..30 {
        v.push(q(&format!("INSERT INTO t (k, c{i}) VALUES ({i}, 'a')")));
    }
    check("wide", Size { log: 256, pages: 2000 }, v).unwrap();
}

#[test]
fn many_indexes() {
    let mut v = vec![q("CREATE TABLE t (k INT PRIMARY KEY, a TEXT, b TEXT)")];
    for i in 0..30 {
        v.push((b"INSERT INTO t VALUES ($1, $2, $2)".to_vec(), vec![Val::Int(i), Val::Text(vec![i as u8; 3000])]));
    }
    for i in 0..200 {
        v.push(q(&format!("CREATE INDEX i{i} ON t (a, b, a, k)").replace("a, b, a, k", if i % 2 == 0 { "a, b" } else { "b" })));
    }
    check("indexes", Size { log: 1024, pages: 16384 }, v).unwrap();
}

#[test]
fn odd_names_and_defaults() {
    let mut v = vec![];
    for (i, s) in ["CREATE TABLE \"\" (\"\" INT PRIMARY KEY)", "CREATE TABLE \"A\" (\"B\" INT DEFAULT -5, \"b\" TEXT DEFAULT '', PRIMARY KEY (\"b\", \"B\"))",
        "CREATE TABLE n (a INT PRIMARY KEY DEFAULT 7, b TEXT DEFAULT NULL, c BOOL NOT NULL DEFAULT TRUE, UNIQUE (b, c))"].iter().enumerate() {
        let d = Dir::new(&format!("try{i}"));
        let (mut db, _) = files::create(&d.0.join("d"), Size { log: 60, pages: 600 }).unwrap();
        let c = db.connect();
        match db.run(c, s.as_bytes(), &vec![]) {
            Ok(_) => v.push(q(s)),
            Err(e) => println!("not SQL here: {s}: {}", why(&e)),
        }
    }
    v.push((b"CREATE TABLE \"x\0\xff\x01\" (\"\0\" TEXT PRIMARY KEY DEFAULT '\0\xff\n''')".to_vec(), vec![]));
    v.push((b"INSERT INTO \"x\0\xff\x01\" VALUES (DEFAULT)".to_vec(), vec![]));
    v.pop();
    v.push((b"INSERT INTO \"x\0\xff\x01\" VALUES ($1)".to_vec(), vec![Val::Text(vec![0, 1, 0, 255, 0])]));
    check("odd", Size { log: 60, pages: 600 }, v).unwrap();
}

/// A file of a few hundred KiB on the drive, 4 GiB long.
#[test]
fn a_file_with_a_hole() {
    let d = Dir::new("hole");
    let f = d.0.join("d");
    drop(files::create(&f, Size { log: 60, pages: 256 }).unwrap());
    let h = std::fs::OpenOptions::new().write(true).open(&f).unwrap();
    h.set_len(1 << 31).unwrap();
    drop(h);
    use std::os::unix::fs::MetadataExt;
    let before = std::fs::metadata(&f).unwrap();
    let (new, t) = (d.0.join("d-unfinished"), Instant::now());
    let over = std::sync::atomic::AtomicBool::new(false);
    let (r, most) = std::thread::scope(|s| {
        let w = s.spawn(|| {
            let mut most = 0;
            while !over.load(std::sync::atomic::Ordering::SeqCst) {
                most = most.max(std::fs::metadata(&new).map_or(0, |m| m.blocks() * 512));
                std::thread::sleep(std::time::Duration::from_millis(2));
            }
            most
        });
        let r = adopt(&f).map(|_| ());
        over.store(true, std::sync::atomic::Ordering::SeqCst);
        (r, w.join().unwrap())
    });
    println!("{r:?} after {:?}: the file has {} KiB on the drive, the model took {} KiB", t.elapsed(), before.blocks() / 2, most / 1024);
    assert!(r.is_ok() && most < 64 << 20);
}
