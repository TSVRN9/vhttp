#![allow(unused)]
use vstd::prelude::*;
verus! {
#[inline(never)]
pub fn rev_call_fn() -> bool { revmac::call_m!(cfg, debug_assertions) }
}
