//! `verus_keep_ghost` named in a crate compiled without `--cfg verus_keep_ghost` (a plain build): `Args`. In the
//! Erase-mode build (which sets it) the same source is `ok` (expected-erase.txt).
#![allow(unused)]
use vstd::prelude::*;

verus! {

#[inline(never)]
pub fn vkg(x: u8) -> u8 {
    let mut y = x;
    #[cfg(not(verus_keep_ghost))]
    { y = y; }
    let k: bool = cfg!(verus_keep_ghost);
    y
}

} // verus!
