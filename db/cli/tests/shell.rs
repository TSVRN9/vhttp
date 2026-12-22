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
fn files_that_are_not_ours() {
    let d = Dir::new("not-ours");
    let notes = d.0.join("notes");
    std::fs::write(&notes, "text").unwrap();
    let (_, err, rc) = d.sh(&["notes", "SELECT 1"], "");
    assert!(rc == 2 && !err.is_empty(), "{err}");
    assert_eq!(std::fs::read(&notes).unwrap(), b"text");
    assert_eq!(d.sh(&["no/such/dir/d", "SELECT 1"], "").2, 2);
    // what an interrupted creation left does not stop the next
    std::fs::write(d.0.join("d-new"), "").unwrap();
    std::fs::write(d.0.join("d-log-new"), "x").unwrap();
    assert_eq!(d.sh(&["d", "SELECT 1"], "").0, "1\n");
    assert_eq!(std::fs::read_dir(&d.0).unwrap().count(), 3);
}
