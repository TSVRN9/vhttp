#![allow(unused)]
use vstd::prelude::*;
macro_rules! wrap { ($p:tt) => { e9mac::pass!(#[cfg $p] rp_wrapped); }; }
wrap!((debug_assertions));
verus! {
#[inline(never)]
pub fn rp_passwrap_root() -> u8 { 2 }
}
