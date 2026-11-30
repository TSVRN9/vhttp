#![feature(cfg_eval)]
#![allow(unused)]
use vstd::prelude::*;
verus! {
#[inline(never)]
pub fn rp_cfgeval_root() -> u8 { 3 }
}
#[cfg_eval]
#[derive(Clone)]
pub struct Ev2 { pub a: u8 }
