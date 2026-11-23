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

} // verus!
