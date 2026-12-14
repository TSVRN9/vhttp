#![allow(unused)]
use vstd::prelude::*;
verus! {
#[inline(never)]
pub fn rev_target_custom(x: u8) -> u8 {
    let mut y = x;
    #[cfg(target_shipped)]
    { y = 0; }
    y
}
}
