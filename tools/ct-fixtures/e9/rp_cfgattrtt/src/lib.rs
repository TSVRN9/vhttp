#![allow(unused)]
use vstd::prelude::*;
macro_rules! cap { ($p:tt) => { #[cfg_attr $p] pub fn rp_gone() -> u8 { 1 } }; }
cap!((debug_assertions, cfg(any())));
verus! {
#[inline(never)]
pub fn rp_cfgattr_tt() -> u8 { 2 }
}
