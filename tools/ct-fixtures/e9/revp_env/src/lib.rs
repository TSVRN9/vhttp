#![allow(unused)]
use vstd::prelude::*;
verus! {
#[inline(never)]
pub fn rev_env() -> u8 { if option_env!("REV_SHIP").is_some() { 1 } else { 0 } }
}
