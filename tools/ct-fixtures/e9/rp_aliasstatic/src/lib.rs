#![allow(unused)]
use vstd::prelude::*;
pub use core::cfg as kfg3;
verus! {
pub static KS: bool = kfg3!(debug_assertions);
#[inline(never)]
pub fn rp_alias_static() -> u8 { if KS { 1 } else { 0 } }
}
