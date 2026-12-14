//! E9's expansion fixture: a crate whose source lex is clean and whose only refusal is an expansion of another
//! crate's proc macro (`expns_ok`): its root reads `Macro`.
#![allow(unused)]
use vstd::prelude::*;

verus! {

#[inline(never)]
pub fn neg_proc_macro() -> u8 { e9pm::pm_one!() }

} // verus!
