#![allow(unused)]
use vstd::prelude::*;
verus! {
#[inline(never)]
pub fn rev_ext_dbg(x: u8) -> u8 { let mut y = x; revmac::dbg_false!(y); y }
}
