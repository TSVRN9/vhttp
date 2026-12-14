//! E9's cfg fixtures: one negative witness per refusal kind of the source lex. A refused lex row fails every def of
//! the crate (`marked`'s `lex_ok`), so each one shows as its own `e9-lex <file>:<offset> <ident> Refused` line, and
//! the roots as `Lex` (or `Cfg`, for the alias, which the HIR record refuses first). The positive witnesses are in
//! `e9fix` (`pos_cfg_allowed`, `pos_cfg_attr`).
#![allow(unused)]
use vstd::prelude::*;

/// `cfg!` through an alias: its expansion's call site is no lexed `cfg !`.
pub use core::cfg as kfg;

verus! {

/// An item that exists only where `verus_keep_ghost_body` is unset (the compile, not Verus's run).
#[cfg(not(verus_keep_ghost_body))]
#[inline(never)]
pub fn neg_cfg_item() -> u8 { 9 }

/// A branch on `verus_keep_ghost_body`: the compile takes the side Verus did not verify.
#[inline(never)]
pub fn neg_cfg_macro() -> u8 {
    if cfg!(verus_keep_ghost_body) { 1 } else { 2 }
}

/// A statement and a match arm the compile drops (no HIR trace survives).
#[inline(never)]
pub fn neg_cfg_stmt(x: u8) -> u8 {
    let mut y = x;
    #[cfg(verus_keep_ghost_body)]
    { y = 0; }
    match y {
        #[cfg(verus_keep_ghost_body)]
        0 => 1,
        _ => 2,
    }
}

/// `debug_assertions`: Verus runs a dev profile, the shipped build is `--release`.
#[inline(never)]
pub fn neg_cfg_debug(x: u8) -> u8 {
    let mut y = x;
    #[cfg(not(debug_assertions))]
    { y = 9; }
    y
}

/// A feature and a `--cfg` key.
#[inline(never)]
pub fn neg_cfg_feature(x: u8) -> u8 {
    let mut y = x;
    #[cfg(feature = "x")]
    { y = 1; }
    #[cfg(foo)]
    { y = 2; }
    y
}

/// A `cfg_attr` whose predicate names `debug_assertions`.
#[cfg_attr(debug_assertions, inline(never))]
pub fn neg_cfg_attr() -> u8 { 4 }

/// `cfg!` of a macro variable.
macro_rules! cfg_of { ($p:meta) => { cfg!($p) } }

#[inline(never)]
pub fn neg_cfg_var() -> bool { cfg_of!(test) }

/// An identifier naming Verus's cfgs outside any cfg.
#[inline(never)]
pub fn verus_verify_probe() -> u8 { 5 }

#[inline(never)]
pub fn neg_cfg_alias() -> bool { kfg!(test) }

/// Another crate's macro whose body holds `#[cfg(debug_assertions)]` on a statement, and one whose whole output is
/// such a block (no HIR node keeps its expansion; the expansion table does): their bodies' lex rows are refused.
#[inline(never)]
pub fn neg_macro_debug(x: u8) -> u8 {
    let mut y = x;
    e9mac::debug_stmt!(y);
    e9mac::only_debug!(y);
    y
}

/// A proc macro of another crate: `e9-macro e9pm e9pm::pm_one Refused` (`e9pmuse` holds its `Macro` witness).
#[inline(never)]
pub fn neg_proc_macro() -> u8 { e9pm::pm_one!() }

} // verus!

verus! {
/// `cfg_select!` (its arms are no single predicate).
#[inline(never)]
pub fn neg_cfg_select() -> u8 { cfg_select! { test => { 1 } _ => { 2 } } }
}

/// `verus_verify(external)` (the attribute-macro spelling) outside `verus!`: `Unmarked`, and its identifier is a refused lex row.
#[vstd::prelude::verus_verify(external)]
#[inline(never)]
pub fn neg_esc_verus_verify() -> u8 { 7 }


// neg_cfg_feature: its `feature` predicate is admitted since E9 checks feature sets (ctmir::e9_feat); it stays a Lex
// witness through its `cfg(foo)`.
