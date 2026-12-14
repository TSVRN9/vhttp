//! A pass-through carrying `cfg(debug_assertions)`: the invocation's `cfg (` row is refused (`Lex`).
#![allow(unused)]
use vstd::prelude::*;

e9mac::pass!(#[cfg(debug_assertions)] neg_pass);

verus! {

#[inline(never)]
pub fn neg_pass_root() -> u8 { 2 }

} // verus!
