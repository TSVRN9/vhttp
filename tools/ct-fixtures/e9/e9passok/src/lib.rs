//! A pass-through carrying an allowed cfg: `ok`.
#![allow(unused)]
use vstd::prelude::*;

e9mac::pass!(#[cfg(not(test))] pos_pass);

verus! {

#[inline(never)]
pub fn pos_pass_root() -> u8 { 2 }

} // verus!
