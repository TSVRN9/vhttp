//! E9's upstream fixture crate: fns a downstream crate (e9fix) reaches only through a `dyn` vtable or a fn pointer
//! held in a constant or a static, none of which rustc's collector reports downstream.
#![allow(unused)]
use vstd::prelude::*;

verus! {

/// A trait inside `verus!`: a `dyn` call resolves to its (marked) method, not to the impl.
pub trait Tr {
    fn m(&self) -> u8;
}

pub struct U { pub a: u8 }

} // verus!

/// The impl outside `verus!`: reached downstream only through `U`'s vtable.
impl Tr for U {
    #[inline(never)]
    fn m(&self) -> u8 { self.a }
}

/// Outside `verus!`: reached downstream only through a fn pointer in a constant.
#[inline(never)]
pub fn up_by_const() -> u8 { 2 }

pub const BY_CONST: fn() -> u8 = up_by_const;

/// Outside `verus!`: reached downstream only through a fn pointer in a static.
#[inline(never)]
pub fn up_by_static() -> u8 { 3 }

pub static BY_STATIC: fn() -> u8 = up_by_static;

verus! {

/// A ghost stub (A) whose `fn` pointer a constant holds (Erase mode only: a plain build erases spec fns).
#[cfg(verus_keep_ghost)]
pub open spec fn up_ghost() -> u8 { 4 }

} // verus!

#[cfg(verus_keep_ghost)]
pub const BY_GHOST: fn() -> u8 = up_ghost;
