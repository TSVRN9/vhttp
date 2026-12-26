//! The program itself, on real files.
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

struct Dir(PathBuf);

impl Dir {
    fn new(name: &str) -> Dir {
        let d = std::env::temp_dir().join(format!("dbsh-{}-{name}", std::process::id()));
        std::fs::create_dir(&d).unwrap();
        Dir(d)
    }

    /// Runs the shell on `d` here: what it said, its errors, its status.
    fn sh(&self, args: &[&str], input: &str) -> (String, String, i32) {
        let mut c = Command::new(env!("CARGO_BIN_EXE_dbsh"))
            .args(["--log-mib", "1", "--pages-mib", "1"])
            .args(args)
            .current_dir(&self.0)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        // the shell may have stopped reading
        let _ = c.stdin.take().unwrap().write_all(input.as_bytes());
        let r = c.wait_with_output().unwrap();
        let text = |b| String::from_utf8(b).unwrap();
        (text(r.stdout), text(r.stderr), r.status.code().unwrap())
    }
}

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

#[test]
fn a_database_that_stays() {
    let d = Dir::new("stays");
    assert_eq!(d.sh(&["d", "CREATE TABLE t (a INT PRIMARY KEY, b TEXT)", "INSERT INTO t VALUES (1, 'x;y'), (2, NULL)"], ""), (String::new(), String::new(), 0));
    let script = "-- a comment;\nBEGIN; INSERT INTO t VALUES (3, 'it''s');\n.conn 1\nSELECT COUNT(*)\n FROM t;\n.conn 0\nCOMMIT;\n.conn 1\n\
                  SELECT * FROM t;\n.mode quote\n.open\nSELECT * FROM t";
    assert_eq!(d.sh(&["d"], script), ("2\n1|x;y\n2|\n3|it's\n1,'x;y'\n2,NULL\n3,'it''s'\n".into(), String::new(), 0));
    // an error is on the other stream and in the status, and what follows runs unless told not to
    let (out, err, rc) = d.sh(&["d"], "SELECT 1/0; SELECT 7;\n");
    assert!(out == "7\n" && err.contains("DivisionByZero") && rc == 1, "{out} {err} {rc}");
    assert_eq!(d.sh(&["--bail", "d"], "nonsense; SELECT 7;\nSELECT 8;\n").0, "");
    // open transactions end with the shell
    assert_eq!(d.sh(&["d"], "BEGIN; DELETE FROM t;").2, 0);
    assert_eq!(d.sh(&["d", "SELECT COUNT(*) FROM t"], "").0, "3\n");
}

#[test]
fn a_scrub() {
    let d = Dir::new("scrub");
    let (out, err, rc) = d.sh(&["d"], "CREATE TABLE t (a INT PRIMARY KEY);\nINSERT INTO t VALUES (1);\n.check\n");
    assert!(out.starts_with("ok") && err.is_empty() && rc == 0, "{out} {err} {rc}");
}

#[test]
fn a_refusal_says_why() {
    let d = Dir::new("refusal");
    let f = d.0.join("d");
    let err = |x: &[u8]| {
        std::fs::write(&f, x).unwrap();
        let (_, err, rc) = d.sh(&["d", "SELECT 1"], "");
        assert_eq!(rc, 2, "{err}");
        err
    };
    assert!(err(b"SQLite format 3, and what follows").contains("not a database"));
    assert!(err(b"").contains("not a database"));
    assert!(err(&[&b"vdbfile4"[..], &[0; 9000]].concat()).contains("format 4; this program reads format 5 only"));
    std::fs::remove_file(&f).unwrap();
    assert_eq!(d.sh(&["d", "CREATE TABLE t (a INT PRIMARY KEY)"], "").2, 0);
    let whole = std::fs::read(&f).unwrap();
    assert!(err(&whole[..whole.len() - 40960]).contains("cut short"));
}

#[test]
fn a_backup_and_a_smaller_file() {
    let d = Dir::new("backup");
    let row = |i: u32| format!("INSERT INTO t VALUES ({i}, '{}');\n", "x".repeat(900));
    let make = format!("CREATE TABLE t (a INT PRIMARY KEY, b TEXT);\nBEGIN;\n{}COMMIT;\n", (0..200).map(row).collect::<String>());
    assert_eq!(d.sh(&["--pages-mib", "16", "d"], &make).2, 0);
    // what is not committed is not in the copy, and stays open
    let r = d.sh(&["d"], "BEGIN; DELETE FROM t WHERE a > 9;\n.backup a copy\nCOMMIT; SELECT COUNT(*) FROM t;\n.backup a copy\n");
    assert!(r.0 == "10\n" && r.1.contains("exists") && r.2 == 1, "{r:?}");
    let r = d.sh(&["d"], ".compact\nSELECT COUNT(*) FROM t;\n");
    assert!(r.0 == "10\n" && r.2 == 0, "{r:?}");
    let len = |n: &str| std::fs::metadata(d.0.join(n)).unwrap().len();
    assert!(len("d") < 6 << 20 && len("a copy") < 6 << 20, "{} {}", len("d"), len("a copy"));
    assert_eq!(d.sh(&["a copy", "SELECT COUNT(*) FROM t"], "").0, "200\n");
    assert_eq!(std::fs::read_dir(&d.0).unwrap().count(), 2);
}

/// `--one-flush` is for a new file, which remembers it, and so do its copies.
#[test]
fn one_flush_a_commit() {
    let d = Dir::new("one");
    let kind = |n: &str| std::fs::read(d.0.join(n)).unwrap()[17];
    assert_eq!(d.sh(&["--one-flush", "--pages-mib", "8", "d", "CREATE TABLE t (a INT PRIMARY KEY)", "INSERT INTO t VALUES (1)"], "").2, 0);
    assert_eq!(d.sh(&["two", "CREATE TABLE t (a INT PRIMARY KEY)"], "").2, 0);
    let (out, err, rc) = d.sh(&["--one-flush", "two", "SELECT COUNT(*) FROM t"], "");
    assert!(out == "0\n" && err.contains("keeps them") && rc == 0, "{err}");
    // a kind that is not known is refused before the file is made longer
    let mut b = std::fs::read(d.0.join("two")).unwrap();
    b[17] = 2;
    std::fs::write(d.0.join("newer"), &b).unwrap();
    let (_, err, rc) = d.sh(&["--grow-mib", "1", "newer"], "");
    assert!(rc == 2 && err.contains("kind 2"), "{err}");
    assert_eq!(std::fs::metadata(d.0.join("newer")).unwrap().len(), b.len() as u64);
    assert_eq!((kind("d"), kind("two")), (1, 0));
    assert_eq!(d.sh(&["d"], ".backup copy\n.compact\nINSERT INTO t VALUES (2);\n").2, 0);
    assert_eq!((kind("d"), kind("copy")), (1, 1));
    assert_eq!(d.sh(&["--grow-mib", "1", "d", "INSERT INTO t VALUES (3)"], "").2, 0);
    assert_eq!(d.sh(&["d", "SELECT COUNT(*) FROM t"], "").0, "3\n");
    assert_eq!(d.sh(&["copy", "SELECT COUNT(*) FROM t"], "").0, "1\n");
}

#[test]
fn a_full_file_can_grow() {
    let d = Dir::new("grow");
    d.sh(&["d", "CREATE TABLE t (a INT PRIMARY KEY, b TEXT)"], "");
    // 1 MiB of pages holds less than 2000 rows of 900 bytes
    let row = |i: u32| format!("INSERT INTO t VALUES ({i}, '{}');\n", "x".repeat(900));
    let (_, err, rc) = d.sh(&["--bail", "d"], &(0..2000).map(row).collect::<String>());
    assert!(rc == 1 && err.contains("Full"), "{err}");
    let kept: u32 = d.sh(&["d", "SELECT COUNT(*) FROM t"], "").0.trim().parse().unwrap();
    assert!(kept > 500);
    let r = d.sh(&["--grow-mib", "1", "d"], &(kept + 1..kept + 50).map(row).collect::<String>());
    assert_eq!((r.1, r.2), (String::new(), 0));
    assert_eq!(d.sh(&["d", "SELECT COUNT(*) FROM t"], "").0, format!("{}\n", kept + 49));
}

#[test]
fn files_that_are_not_ours() {
    let d = Dir::new("not-ours");
    let notes = d.0.join("notes");
    std::fs::write(&notes, "text").unwrap();
    let (_, err, rc) = d.sh(&["notes", "SELECT 1"], "");
    assert!(rc == 2 && !err.is_empty(), "{err}");
    assert_eq!(std::fs::read(&notes).unwrap(), b"text");
    // whole blocks, but no database: nothing is written there either
    std::fs::write(&notes, [7; 8192]).unwrap();
    assert_eq!(d.sh(&["notes", "SELECT 1"], "").2, 2);
    assert_eq!(std::fs::read(&notes).unwrap(), [7; 8192]);
    assert_eq!(d.sh(&["no/such/dir/d", "SELECT 1"], "").2, 2);
    // what an interrupted creation left does not stop the next
    std::fs::write(d.0.join("d-unfinished"), "").unwrap();
    assert_eq!(d.sh(&["d", "SELECT 1"], "").0, "1\n");
    assert_eq!(std::fs::read_dir(&d.0).unwrap().count(), 2);
}
