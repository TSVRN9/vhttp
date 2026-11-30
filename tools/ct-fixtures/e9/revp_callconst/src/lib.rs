#![allow(unused)]
use vstd::prelude::*;
verus! {
pub const KC: bool = revmac::call_m!(cfg, debug_assertions);
#[inline(never)]
pub fn rev_call_const() -> u8 { if KC { 1 } else { 0 } }
}
