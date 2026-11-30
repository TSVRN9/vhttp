#![allow(unused)]
use vstd::prelude::*;
verus! {
#[inline(never)]
pub fn rev_nested(x: u8) -> u8 { let mut y = x; revmac::outer2!(y); y }
}
