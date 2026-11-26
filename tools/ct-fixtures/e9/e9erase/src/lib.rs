//! E9's Erase-mode fixtures: they exist only in Verus's Erase-mode compile (a plain build erases spec fns and the Verus
//! attributes), so this crate is built and judged only once the shipped build is that compile
//! (tools/ct-fixtures/e9/expected-erase.txt, manifest e9-crates-erase.txt).
#![allow(unused)]
use vstd::prelude::*;

verus! {

pub struct SE { pub a: u8 }

/// A ghost stub (A) whose `fn` pointer a constant holds.
pub open spec fn up_ghost() -> u8 { 4 }

} // verus!

pub const BY_GHOST: fn() -> u8 = up_ghost;

verus! {

/// Reaches e9up's ghost stub `up_ghost` only through a fn pointer in a constant: `StubReached`.
#[inline(never)]
pub fn neg_const_stub() -> u8 {
    let f = BY_GHOST;
    f()
}

/// `#[verifier::external]` on the enclosing impl: `Escape`.
#[verifier::external]
impl SE {
    #[inline(never)]
    pub fn neg_external(&self) -> u8 { self.a }
}

/// `exec_allows_no_decreases_clause` off `shell::run`: `NoDecreases`.
#[verifier::exec_allows_no_decreases_clause]
#[inline(never)]
pub fn neg_no_decreases(n: u8) -> u8 {
    let mut i = n;
    while i > 0 { i = i - 1; }
    i
}

/// A non-stub reaching a ghost stub: `StubReached` (Verus's mode check rejects this; the dump shows what E9 sees).
#[inline(never)]
pub fn neg_stub_reached() -> u8 { e9fix::neg_stub_root() }

/// A private spec fn: Erase mode keeps it as verus!'s stub (B) `fn stub_b_priv() { unimplemented!() }`.
spec fn stub_b_priv() { }

/// A non-stub reaching that stub (B): `StubReached`.
#[inline(never)]
pub fn neg_stub_b_reached() { stub_b_priv(); }

/// Reaching it: `StubReached`.
#[inline(never)]
pub fn neg_spec_checked_reached() -> u8 { e9fix::stub_spec_checked() }

/// Every escape spelling is refused (allow-list): `Escape`.
#[verifier::external_body]
#[inline(never)]
pub fn neg_esc_external_body() -> u8 { 7 }

#[verifier(external_body)]
#[inline(never)]
pub fn neg_esc_external_body_old() -> u8 { 7 }

#[verus::internal(external_body)]
#[inline(never)]
pub fn neg_esc_internal_external_body() -> u8 { 7 }

#[verifier::external_fn_specification]
#[inline(never)]
pub fn neg_esc_external_fn_spec() -> u8 { 7 }

#[verus::internal(trusted)]
#[inline(never)]
pub fn neg_esc_unknown_internal() -> u8 { 7 }

/// A ghost mode on a fn with a real body (not a stub): `GhostMode`.
#[verus::internal(proof)]
#[inline(never)]
pub fn neg_ghost_exec() -> u8 { 7 }

/// `#[verifier::external]` on a type whose `Clone` is derived inside `verus!`: the derived clone is refused.
#[verifier::external]
#[derive(Clone)]
pub struct NegExtClone { pub a: Vec<u8> }

#[inline(never)]
pub fn neg_ext_clone(x: &NegExtClone) -> NegExtClone { x.clone() }

/// `exec_allows_no_decreases_clause` on a fn named `run` outside crate `shell`: `NoDecreases`.
#[verifier::exec_allows_no_decreases_clause]
#[inline(never)]
pub fn run(n: u8) -> u8 {
    let mut i = n;
    while i > 0 { i = i - 1; }
    i
}

} // verus!

/// `verus_verify(external)` (the attribute-macro spelling) outside `verus!`: `Unmarked` and the escape.
#[vstd::prelude::verus_verify(external)]
#[inline(never)]
pub fn neg_esc_verus_verify() -> u8 { 7 }

