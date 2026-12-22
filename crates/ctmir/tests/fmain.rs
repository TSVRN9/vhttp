//! ct-front's `main` (`fmain::main_x`) over an OS that lives in memory: the calls it makes, in order, and its exit code.
//! `main_ok` is proved for every OS; these runs pin what the calls look like from outside.
use ctmir::fmain::{main_x, Ct, Os};
use std::cell::RefCell;

const TINY: &[u8] = include_bytes!("data/tiny.json");

/// Holds `files`; the call whose log line starts with `fail` fails.
struct Mem<'a> { args: &'a [&'a str], files: &'a [(&'a str, &'a [u8])], fail: &'a str, log: &'a RefCell<Vec<String>> }

impl Mem<'_> {
    fn say(&self, l: String) -> Result<(), Vec<u8>> {
        let bad = !self.fail.is_empty() && l.starts_with(self.fail);
        self.log.borrow_mut().push(l);
        if bad { Err(b"no".to_vec()) } else { Ok(()) }
    }
}

fn s(b: &[u8]) -> String { String::from_utf8_lossy(b).into_owned() }

impl Os for Mem<'_> {
    fn args(&mut self) -> Vec<Vec<u8>> { self.args.iter().map(|a| a.as_bytes().to_vec()).collect() }
    fn read(&mut self, p: &Vec<u8>) -> Result<Vec<u8>, Vec<u8>> {
        self.say(format!("read {}", s(p)))?;
        self.files.iter().find(|f| f.0.as_bytes() == &p[..]).map(|f| f.1.to_vec()).ok_or(b"absent".to_vec())
    }
    fn write(&mut self, p: &Vec<u8>, _: &Vec<u8>) -> Result<(), Vec<u8>> { self.say(format!("write {}", s(p))) }
    fn out(&mut self, b: &Vec<u8>) -> Result<(), Vec<u8>> { self.say(format!("out {}", s(b))) }
    fn err(&mut self, b: &Vec<u8>) -> Result<(), Vec<u8>> { self.say(format!("err {}", s(b))) }
}

fn go(args: &[&str], files: &[(&str, &[u8])], fail: &str) -> (u8, Vec<String>) {
    let log = RefCell::new(Vec::new());
    let c = main_x::<Ct, _>(Mem { args, files, fail, log: &log }).0;
    (c, log.into_inner())
}

const CHECK: &[&str] = &["check", "d", "o", "m"];
const FILES: &[(&str, &[u8])] = &[("d", TINY), ("m", b"root tiny::opt\n")];

#[test]
fn passes_in_order() {
    let (c, l) = go(CHECK, FILES, "");
    assert_eq!((c, l), (0, ["read d", "read m", "write o", "out ", "err "].map(String::from).to_vec()));
}

/// A call that fails ends the run: its message, exit 1, nothing after.
#[test]
fn stops_at_a_failure() {
    let (c, l) = go(CHECK, &FILES[..1], "");
    assert_eq!((c, l), (1, ["read d", "read m", "err ct-front: m: absent\n"].map(String::from).to_vec()));
    let (c, l) = go(CHECK, FILES, "write");
    assert_eq!((c, l), (1, ["read d", "read m", "write o", "err ct-front: o: no\n"].map(String::from).to_vec()));
    let (c, l) = go(CHECK, FILES, "out");
    assert_eq!((c, l.len(), &l[4][..]), (1, 5, "err ct-front: stdout: no\n"));
}

#[test]
fn usage_reads_nothing() {
    let (c, l) = go(&["chekc"], FILES, "");
    assert!(c == 1 && l.len() == 2 && l[0] == "out " && l[1].starts_with("err ct-front: usage: "), "{c} {l:?}");
}
