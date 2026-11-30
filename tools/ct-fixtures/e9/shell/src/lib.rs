//! E9's fixture: `shell::run`, the one fn that may carry `exec_allows_no_decreases_clause`.
#![allow(unused)]
use vstd::prelude::*;

verus! {

#[verifier::exec_allows_no_decreases_clause]
#[inline(never)]
pub fn run(n: u8) -> u8 {
    let mut i = n;
    while i > 0 { i = i - 1; }
    i
}

} // verus!
