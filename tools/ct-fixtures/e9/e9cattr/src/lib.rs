//! Dumped with `RUSTFLAGS=-Zcrate-attr=cfg_attr(debug_assertions,allow(unused))` (scripts/ct-check.sh): the injected
//! attribute is lexed (`crate-attr <k>`) and its predicate refused: `Lex`. (Every dump carries the driver's own
//! `-Zcrate-attr=feature(register_tool)` and `register_tool(ct)`, which pass.)
use vstd::prelude::*;

verus! {

#[inline(never)]
pub fn neg_crate_attr() -> u8 { 1 }

} // verus!
