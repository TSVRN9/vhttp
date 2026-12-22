//! After review of `db_cli::backup::compact_with` and `dbsh`.
use db_cli::backup::{compact, compact_with};
use db_guard::file::{head, log_like, Growth, Size, SqlFile};
use db_query::exec::Out;
use db_query::val::Val;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Duration;

struct Dir(PathBuf);
impl Dir {
    fn new(name: &str) -> Dir {
        let d = std::env::temp_dir().join(format!("harderc-{name}-{}", std::process::id()));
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
const SIZE: Size = Size { log: 64, pages: 60 };
fn filled(p: &Path, n: i64) {
    let db = SqlFile::create(p, SIZE, Growth { step: 40, most: u64::MAX }).unwrap();
    let mut s = db.session().ok().unwrap();
    assert!(s.run(b"CREATE TABLE t (id INT PRIMARY KEY, x TEXT)", &vec![]).is_ok());
    for i in 0..n {
        assert!(s.run_lazy(b"INSERT INTO t VALUES ($1, $2)", &vec![Val::Int(i), Val::Text(vec![b'x'; 3000])]).is_ok());
    }
}
fn count(p: &Path) -> i64 {
    let db = SqlFile::open(p, Growth::default()).unwrap();
    assert!(db.check().unwrap().0.is_empty());
    match db.session().ok().unwrap().run(b"SELECT COUNT(*) FROM t", &vec![]) {
        Ok(Out::Rows(_, r)) => match r[0][0] { Val::Int(i) => i, _ => panic!() },
        _ => panic!(),
    }
}
fn log(p: &Path) -> u64 {
    log_like(head(p).unwrap().logs).unwrap()
}

/// `publish` is a second link, a flush of the directory and the removal of the first name: a crash between leaves both names on one file.
/// backup.md: "`path-new` may be left over, and the next `compact` or backup to that name removes it."
#[test]
fn compact_after_a_crash_in_publish() {
    let dir = Dir::new("links");
    let p = dir.at("a.db");
    filled(&p, 20);
    std::fs::hard_link(&p, dir.at("a.db-unfinished")).unwrap();
    assert_eq!(count(&p), 20);
    assert_eq!(compact_with(&p, 128).err(), None);
}
#[test]
fn adopt_after_a_crash_in_publish() {
    let dir = Dir::new("links2");
    let p = dir.at("a.db");
    filled(&p, 20);
    std::fs::hard_link(&p, dir.at("a.db-unfinished")).unwrap();
    assert_eq!(db_cli::adopt::adopt(&p).err(), None);
}

/// Shorter and longer logs, too short for an entry, and each time the rows are there.
#[test]
fn logs_of_all_lengths() {
    let dir = Dir::new("logs");
    let p = dir.at("a.db");
    filled(&p, 50);
    {
        let db = SqlFile::open(&p, Growth::default()).unwrap();
        assert!(db.session().ok().unwrap().run(b"INSERT INTO t VALUES (100, $1)", &vec![Val::Text(vec![b'y'; 60000])]).is_ok());
    }
    for n in [0, 4, 5, 6, 12, 30, 1000, 64, 1_000_001] {
        let was = log(&p);
        let r = compact_with(&p, n);
        println!("{n}: {r:?}, now {}", log(&p));
        assert_eq!(log(&p), if r.is_ok() { n } else { was });
        assert_eq!(count(&p), 51);
        assert!(!dir.at("a.db-unfinished").exists());
    }
}

#[test]
fn what_compact_says_of_a_file_in_use() {
    let dir = Dir::new("use");
    let p = dir.at("a.db");
    filled(&p, 1);
    let _db = SqlFile::open(&p, Growth::default()).unwrap();
    let e = compact(&p).unwrap_err();
    println!("{e}");
    assert!(e.contains("in use"));
}

fn dbsh(args: &[&str], input: &str) -> (String, String, Option<i32>) {
    use std::io::Write;
    let mut c = Command::new(env!("CARGO_BIN_EXE_dbsh")).args(args).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
    c.stdin.take().unwrap().write_all(input.as_bytes()).unwrap();
    let o = c.wait_with_output().unwrap();
    (String::from_utf8_lossy(&o.stdout).into(), String::from_utf8_lossy(&o.stderr).into(), o.status.code())
}
#[test]
fn the_shell() {
    let dir = Dir::new("shell");
    let p = dir.at("a.db");
    let f = p.to_str().unwrap();
    for c in ["0", "1", "1048576", "1048577", "x"] {
        println!("--cache-mib {c}: {:?}", dbsh(&["--log-mib", "1", "--pages-mib", "1", "--cache-mib", c, f, "SELECT 1"], ""));
    }
    let (o, e, s) = dbsh(&[f], "CREATE TABLE t (id INT PRIMARY KEY);\nINSERT INTO t VALUES (1);\n.compact 0\n.compact 5000\nSELECT * FROM t;\n.compact 2\nSELECT * FROM t;\n.compact 1048576\n.compact 1 2\nSELECT * FROM t;\n");
    println!("{o}\n{e}\n{s:?}");
    assert_eq!(o, "1\n1\n1\n");
    assert_eq!(log(&p), 512);
}

/// kill -9 while it is made anew with another log: one of the two is there, whole.
#[test]
fn killed_in_compact() {
    let dir = Dir::new("kill");
    let p = dir.at("a.db");
    filled(&p, 700);
    let mut seen = std::collections::BTreeMap::new();
    for k in 0..60u64 {
        let mut c = Command::new(env!("CARGO_BIN_EXE_dbsh")).arg(&p).stdin(Stdio::piped()).stdout(Stdio::null()).stderr(Stdio::null()).spawn().unwrap();
        use std::io::Write;
        let _ = c.stdin.as_mut().unwrap().write_all(format!(".compact {}\n", 1 + k % 2).as_bytes());
        std::thread::sleep(Duration::from_millis(150 + (k * 37) % 900));
        c.kill().unwrap();
        c.wait().unwrap();
        *seen.entry((log(&p), dir.at("a.db-unfinished").exists())).or_insert(0) += 1;
        assert_eq!(count(&p), 700);
    }
    println!("(log, path-new): {seen:?}");
    compact(&p).unwrap();
    assert!(!dir.at("a.db-unfinished").exists());
}

/// Somebody moves the database away while it is made anew, and puts another in its place: `replace` takes the name from that one, which was never opened.
#[test]
fn compact_replaces_what_it_did_not_open() {
    let dir = Dir::new("other");
    let (p, z) = (dir.at("a.db"), dir.at("z.db"));
    filled(&p, 700);
    filled(&z, 3);
    let r = std::thread::scope(|t| {
        let h = t.spawn(|| compact_with(&p, 128));
        while !dir.at("a.db-unfinished").exists() { std::hint::spin_loop(); }
        std::fs::rename(&p, dir.at("b.db")).unwrap();
        std::fs::rename(&z, &p).unwrap();
        h.join().unwrap()
    });
    let n = count(&p);
    println!("compact said {r:?}; a.db has {n} rows, b.db {}", count(&dir.at("b.db")));
    assert_eq!(n, 3, "the only copy of the other database is gone");
}
