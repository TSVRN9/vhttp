//! The cfg-family builtin attribute macros `cfg_eval` and `cfg_accessible` are off the builtin allow-list: `Macro`.
#![feature(cfg_eval, cfg_accessible)]
#![allow(unused)]
use vstd::prelude::*;

#[cfg_eval]
#[derive(Clone)]
pub struct Ev { pub a: u8 }

#[cfg_accessible(std::vec::Vec)]
pub fn accessible() -> u8 { 1 }

verus! {

#[inline(never)]
pub fn neg_cfg_eval() -> u8 { 3 }

} // verus!
