#![allow(unused)]
use vstd::prelude::*;
macro_rules! cfgp { ($p:tt, $y:ident) => { #[cfg $p] { $y = 0; } }; }
verus! {
#[inline(never)]
pub fn rp_cfg_tt(x: u8) -> u8 { let mut y = x; cfgp!((debug_assertions), y); y }
}
