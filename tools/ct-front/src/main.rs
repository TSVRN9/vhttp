//! ct-front (forwarding only, checked on its MIR against tools/ct-driver/expected-forward.txt): `ctmir::fmain::Os` over std, and
//! the exit. Trusted: that std's calls do what their docs say. What is read,
//! written and printed, in what order, and the exit code are the verified `ctmir::fmain::main_x`'s; the usage is
//! `ctmir::front`'s.
use std::ffi::OsStr;
use std::io::Write;
use std::os::unix::ffi::{OsStrExt, OsStringExt};

struct Std;

fn why<T>(r: std::io::Result<T>) -> Result<T, Vec<u8>> {
    match r {
        Ok(t) => Ok(t),
        Err(e) => Err(e.to_string().into_bytes()),
    }
}

impl ctmir::fmain::Os for Std {
    fn args(&mut self) -> Vec<Vec<u8>> { std::env::args_os().skip(1).map(OsStringExt::into_vec).collect() }
    fn read(&mut self, p: &Vec<u8>) -> Result<Vec<u8>, Vec<u8>> { why(std::fs::read(OsStr::from_bytes(p))) }
    fn write(&mut self, p: &Vec<u8>, b: &Vec<u8>) -> Result<(), Vec<u8>> { why(std::fs::write(OsStr::from_bytes(p), b)) }
    fn out(&mut self, b: &Vec<u8>) -> Result<(), Vec<u8>> {
        let mut o = std::io::stdout();
        match o.write_all(b) {
            Ok(()) => why(o.flush()),
            Err(e) => why(Err(e)),
        }
    }
    fn err(&mut self, b: &Vec<u8>) -> Result<(), Vec<u8>> { why(std::io::stderr().write_all(b)) }
}

fn main() { std::process::exit(i32::from(ctmir::fmain::main_x(Std).0)) }
