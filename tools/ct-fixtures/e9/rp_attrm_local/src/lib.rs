#![allow(unused)]
use vstd::prelude::*;
macro_rules! am { ($m:ident, $p:ident, $y:ident) => { #[$m($p)] { $y = 0; } }; }
verus! {
#[inline(never)]
pub fn rp_attrm(x: u8) -> u8 { let mut y = x; am!(cfg, debug_assertions, y); y }
}
