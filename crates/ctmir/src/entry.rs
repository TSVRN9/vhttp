//! What `tools/ct-front`, which Verus does not see, may rely on (catalog C9), as `shell::entry` does for `crates/os`: `main_x`
//! called on any OS, and an OS that answers anything. It verifies only while `main_x` has no `requires` and `Os` no `ensures`.
//! Nothing calls this module.
use crate::fmain::{main_x, Os};
use crate::text::copy;
use vstd::prelude::*;

verus! {

pub fn calls<S: Os>(io: S) { let _ = main_x(io); }

pub struct Any { pub args: Vec<Vec<u8>>, pub bytes: Vec<u8>, pub ok: bool }

impl Any {
    fn unit(&self) -> Result<(), Vec<u8>> { if self.ok { Ok(()) } else { Err(copy(&self.bytes)) } }
}

impl Os for Any {
    fn args(&mut self) -> (r: Vec<Vec<u8>>) { self.args.clone() }

    fn read(&mut self, _p: &Vec<u8>) -> (r: Result<Vec<u8>, Vec<u8>>) { if self.ok { Ok(copy(&self.bytes)) } else { Err(copy(&self.bytes)) } }

    fn write(&mut self, _p: &Vec<u8>, _b: &Vec<u8>) -> (r: Result<(), Vec<u8>>) { self.unit() }

    fn out(&mut self, _b: &Vec<u8>) -> (r: Result<(), Vec<u8>>) { self.unit() }

    fn err(&mut self, _b: &Vec<u8>) -> (r: Result<(), Vec<u8>>) { self.unit() }
}

} // verus!
