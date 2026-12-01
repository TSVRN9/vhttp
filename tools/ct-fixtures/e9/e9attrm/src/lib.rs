//! `e9mac::attr_m!(cfg, debug_assertions)`: the body's `#[$m($p)]` lex row is refused (`Lex`).
#![allow(unused)]
use vstd::prelude::*;

e9mac::attr_m!(cfg, debug_assertions);

verus! {

#[inline(never)]
pub fn neg_attr_m() -> u8 { 1 }

} // verus!
