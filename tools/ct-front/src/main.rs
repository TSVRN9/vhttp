//! ct-front (TRUSTED, forwarding only): `ctmir::fmain::Os` over std, each method one std operation, and the exit. What is read,
//! written and printed, in what order, and the exit code are the verified `ctmir::fmain::main_x`'s over
//! `ctasm::front::Asm`; the usage is `ctmir::front`'s and `ctasm::front`'s.
use std::ffi::OsStr;
use std::io::Write;
use std::os::unix::ffi::{OsStrExt, OsStringExt};

struct Std;

fn why<T>(r: std::io::Result<T>) -> Result<T, Vec<u8>> { r.map_err(|e| e.to_string().into_bytes()) }

impl ctmir::fmain::Os for Std {
    fn args(&mut self) -> Vec<Vec<u8>> { std::env::args_os().skip(1).map(OsStringExt::into_vec).collect() }
    fn read(&mut self, p: &Vec<u8>) -> Result<Vec<u8>, Vec<u8>> { why(std::fs::read(OsStr::from_bytes(p))) }
    fn write(&mut self, p: &Vec<u8>, b: &Vec<u8>) -> Result<(), Vec<u8>> { why(std::fs::write(OsStr::from_bytes(p), b)) }
    fn out(&mut self, b: &Vec<u8>) -> Result<(), Vec<u8>> { why(std::io::stdout().write_all(b).and_then(|()| std::io::stdout().flush())) }
    fn err(&mut self, b: &Vec<u8>) -> Result<(), Vec<u8>> { why(std::io::stderr().write_all(b)) }
}

fn main() { std::process::exit(i32::from(ctmir::fmain::main_x::<ctasm::front::Asm, _>(Std).0)) }
