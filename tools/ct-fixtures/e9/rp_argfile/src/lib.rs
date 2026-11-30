#![allow(unused)]
use vstd::prelude::*;
verus! {
#[inline(never)]
pub fn rp_arg_file(x: u8) -> u8 { let mut y = x; #[cfg(ct_negative)] { y = 0; } y }
}
