//! E9's fixtures. `pos_*` must get `e9 <path> ok`, `neg_*` a reason. The ones under `cfg(verus_keep_ghost)` exist only
//! in Verus's Erase-mode compile (spec fns and the escape attributes are erased in a plain build), so they are judged
//! only once the shipped build is that compile. Every witness is `#[inline(never)]`: a small fn is otherwise
//! cross-crate-inlinable and codegenned only where it is used (then judged there, through the join).
#![allow(unused)]
use vstd::prelude::*;

/// Outside `verus!`: `Unmarked`.
#[inline(never)]
pub fn neg_outside() -> u8 { 1 }

verus! {

/// Inside `verus!`, a plain verified fn (and a non-stub root).
#[inline(never)]
pub fn pos_inside() -> (r: u8)
    ensures r == 1,
{
    1
}

/// A derive Verus does not verify (PartialEq) inside `verus!`: `Derive`.
#[derive(PartialEq, Eq)]
pub struct NegDerived { pub a: u8 }

#[inline(never)]
pub fn neg_derive_eq(x: &NegDerived, y: &NegDerived) -> bool { x.eq(y) }

/// The derive Verus verifies (Clone) inside `verus!` (controller ruling "E9 derives").
#[derive(Clone)]
pub struct PosClone { pub a: Vec<u8> }

#[inline(never)]
pub fn pos_derive_clone(x: &PosClone) -> PosClone { x.clone() }

pub struct S { pub a: u8 }

/// The enclosing impl carries no escape.
impl S {
    #[inline(never)]
    pub fn pos_not_external(&self) -> u8 { self.a }
}

/// A ghost closure as `Ghost::assume_new_fallback`'s argument: the allowed stub mention.
#[inline(never)]
pub fn pos_ghost_closure(x: u8) -> (r: u8)
    ensures r == x,
{
    let g: Ghost<u8> = Ghost(x);
    x
}

/// A closure shaped like a ghost stub (C), reified and called: only `assume_new_fallback`'s argument may be one, so
/// `StubReached`.
#[inline(never)]
pub fn neg_closure_reified() -> u8 {
    let f: fn() -> u8 = || { unimplemented!() };
    f()
}

/// Reaches e9up's `<U as Tr>::m` (outside `verus!`) only through a vtable: `Unmarked` at that fn.
#[inline(never)]
pub fn neg_vtable(u: &e9up::U) -> u8 {
    let d: &dyn e9up::Tr = u;
    d.m()
}

/// Reaches e9up's `up_by_const` (outside `verus!`) only through a fn pointer in a constant: `Unmarked` at that fn.
#[inline(never)]
pub fn neg_const_fnptr() -> u8 {
    let f = e9up::BY_CONST;
    f()
}

/// Reaches e9up's `up_by_static` (outside `verus!`) only through a fn pointer in a static: `Unmarked` at that fn.
#[inline(never)]
pub fn neg_static_fnptr() -> u8 {
    let f = e9up::BY_STATIC;
    f()
}

/// Reaches e9up's ghost stub `up_ghost` only through a fn pointer in a constant: `StubReached`.
#[cfg(verus_keep_ghost)]
#[inline(never)]
pub fn neg_const_stub() -> u8 {
    let f = e9up::BY_GHOST;
    f()
}

/// `#[verifier::external]` on the enclosing impl: `Escape`.
#[cfg(verus_keep_ghost)]
#[verifier::external]
impl S {
    #[inline(never)]
    pub fn neg_external(&self) -> u8 { self.a }
}

/// `exec_allows_no_decreases_clause` off `shell::run`: `NoDecreases`.
#[cfg(verus_keep_ghost)]
#[verifier::exec_allows_no_decreases_clause]
#[inline(never)]
pub fn neg_no_decreases(n: u8) -> u8 {
    let mut i = n;
    while i > 0 { i = i - 1; }
    i
}

/// A ghost stub (A): not a root.
pub open spec fn neg_stub_root() -> u8 { 1 }

/// A non-stub reaching a ghost stub: `StubReached` (Verus's mode check rejects this; the dump shows what E9 sees).
#[cfg(verus_keep_ghost)]
#[inline(never)]
pub fn neg_stub_reached() -> u8 { neg_stub_root() }

/// A called-from-outside-MIR root that is not a stub: `e9-entry .. ok`.
#[no_mangle]
pub extern "C" fn pos_entry() -> u8 { 5 }

/// A ghost-stub-shaped (B) fn called from outside MIR: `e9-entry .. Stub`, and E9 incomplete.
#[allow(unused_imports)]
#[no_mangle]
pub extern "C" fn neg_entry_stub() { unimplemented!() }

/// A private spec fn: Erase mode keeps it as verus!'s stub (B) `fn stub_b_priv() { unimplemented!() }`.
#[cfg(verus_keep_ghost)]
spec fn stub_b_priv() { }

/// A non-stub reaching that stub (B): `StubReached`.
#[cfg(verus_keep_ghost)]
#[inline(never)]
pub fn neg_stub_b_reached() { stub_b_priv(); }

/// A pub `spec(checked)` fn: a stub (A) by its mode.
pub open spec(checked) fn stub_spec_checked() -> u8 { 1 }

/// Reaching it: `StubReached`.
#[cfg(verus_keep_ghost)]
#[inline(never)]
pub fn neg_spec_checked_reached() -> u8 { stub_spec_checked() }

/// Every escape spelling is refused (allow-list): `Escape`.
#[cfg(verus_keep_ghost)]
#[verifier::external_body]
#[inline(never)]
pub fn neg_esc_external_body() -> u8 { 7 }

#[cfg(verus_keep_ghost)]
#[verifier(external_body)]
#[inline(never)]
pub fn neg_esc_external_body_old() -> u8 { 7 }

#[cfg(verus_keep_ghost)]
#[verus::internal(external_body)]
#[inline(never)]
pub fn neg_esc_internal_external_body() -> u8 { 7 }

#[cfg(verus_keep_ghost)]
#[verifier::external_fn_specification]
#[inline(never)]
pub fn neg_esc_external_fn_spec() -> u8 { 7 }

#[cfg(verus_keep_ghost)]
#[verus::internal(trusted)]
#[inline(never)]
pub fn neg_esc_unknown_internal() -> u8 { 7 }

/// A ghost mode on a fn with a real body (not a stub): `GhostMode`.
#[cfg(verus_keep_ghost)]
#[verus::internal(proof)]
#[inline(never)]
pub fn neg_ghost_exec() -> u8 { 7 }

/// `#[verifier::external]` on a type whose `Clone` is derived inside `verus!`: the derived clone is refused.
#[cfg(verus_keep_ghost)]
#[verifier::external]
#[derive(Clone)]
pub struct NegExtClone { pub a: Vec<u8> }

#[cfg(verus_keep_ghost)]
#[inline(never)]
pub fn neg_ext_clone(x: &NegExtClone) -> NegExtClone { x.clone() }

/// `exec_allows_no_decreases_clause` on a fn named `run` outside crate `shell`: `NoDecreases`.
#[cfg(verus_keep_ghost)]
#[verifier::exec_allows_no_decreases_clause]
#[inline(never)]
pub fn run(n: u8) -> u8 {
    let mut i = n;
    while i > 0 { i = i - 1; }
    i
}

} // verus!

/// `verus_verify(external)` (the attribute-macro spelling) outside `verus!`: `Unmarked` and the escape.
#[cfg(verus_keep_ghost)]
#[vstd::prelude::verus_verify(external)]
#[inline(never)]
pub fn neg_esc_verus_verify() -> u8 { 7 }
