#![allow(unused)]
use vstd::prelude::*;
verus! {
#[inline(never)]
pub fn rev_cfg_stmt(x: u8) -> u8 { let mut y = x; #[cfg(verus_keep_ghost_body)] { y = 0; } y }
#[inline(never)]
pub fn rev_cfg_debug(x: u8) -> u8 { let mut y = x; #[cfg(not(debug_assertions))] { y = 9; } y }
#[inline(never)]
pub fn rev_cfg_arm(x: u8) -> u8 { match x { #[cfg(verus_keep_ghost_body)] 0 => 1, _ => 2 } }
}
pub use core::cfg as kfg;
verus! {
#[inline(never)]
pub fn rev_cfg_alias() -> bool { kfg!(verus_keep_ghost_body) }
}
