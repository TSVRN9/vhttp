//! E9's fixtures. `pos_*` must get `e9 <path> ok`, `neg_*` a reason. The ones that exist only in Verus's Erase-mode
//! compile (spec fns and the escape attributes are erased in a plain build) are in `e9erase`, judged once the shipped
//! build is that compile. Every witness is `#[inline(never)]`: a small fn is otherwise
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

/// A ghost stub (A): not a root.
pub open spec fn neg_stub_root() -> u8 { 1 }

/// A called-from-outside-MIR root that is not a stub: `e9-entry .. ok`.
#[no_mangle]
pub extern "C" fn pos_entry() -> u8 { 5 }

/// A ghost-stub-shaped (B) fn called from outside MIR: `e9-entry .. Stub`, and E9 incomplete.
#[allow(unused_imports)]
#[no_mangle]
pub extern "C" fn neg_entry_stub() { unimplemented!() }

/// A pub `spec(checked)` fn: a stub (A) by its mode.
pub open spec(checked) fn stub_spec_checked() -> u8 { 1 }

/// Another crate's macro whose body names only allowed cfgs (its body lexed from metadata): `ok`.
#[inline(never)]
pub fn pos_macro_allowed(x: u8) -> u8 {
    let mut y = x;
    e9mac::allowed_cfg!(y);
    y
}

/// A `cfg_attr` on an allowed predicate (its HIR record has no predicate; the lex judges the source's): `ok`.
#[cfg_attr(not(test), allow(dead_code))]
#[inline(never)]
pub fn pos_cfg_attr() -> u8 { 3 }

/// `verus_keep_ghost` exactly (set in Verus's run and in the shipped Erase-mode build alike): `ok`.
#[inline(never)]
pub fn pos_vkg(x: u8) -> u8 {
    let mut y = x;
    #[cfg(not(verus_keep_ghost))]
    { y = y; }
    let k: bool = cfg!(verus_keep_ghost);
    y
}

/// `spinoff_prover` on an exec fn (an attribute E9 accepts on a def that runs): `ok`.
#[verifier::spinoff_prover]
#[inline(never)]
pub fn pos_spinoff_exec() -> u8 { 6 }

/// cfg predicates whose keys agree between the shipped build and Verus's run (`test`, `target_*`, `ct_negative`) and a
/// variable named `cfg`: `ok` (their lex rows pass).
#[inline(never)]
pub fn pos_cfg_allowed(x: u8) -> u8 {
    let mut y = x;
    #[cfg(not(test))]
    { y = y; }
    #[cfg(all(not(ct_negative), target_pointer_width = "64"))]
    { y = y; }
    let cfg: u8 = if cfg!(target_os = "linux") { 1 } else { 0 };
    y
}

} // verus!