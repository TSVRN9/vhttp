#![allow(unused)]
use vstd::prelude::*;
pub use core::cfg as kfg2;
verus! {
pub const KA: bool = kfg2!(debug_assertions);
#[inline(never)]
pub fn rev_alias_const() -> (r: u8) { if KA { 1 } else { 0 } }
}
