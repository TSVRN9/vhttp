use vstd::prelude::*;

verus! {
/// The types a declassify shim accepts: integers and `bool` only, so every instance is a scalar.
pub trait Declassifiable {}
impl Declassifiable for u8 {}
impl Declassifiable for u16 {}
impl Declassifiable for u32 {}
impl Declassifiable for u64 {}
impl Declassifiable for usize {}
impl Declassifiable for i8 {}
impl Declassifiable for i16 {}
impl Declassifiable for i32 {}
impl Declassifiable for i64 {}
impl Declassifiable for isize {}
impl Declassifiable for bool {}
/// Constant-time checker marker: the result is treated as public. Every call site has a
/// `ct-declassify:` row in TRUSTED.md.
#[inline(never)]
pub(crate) fn declassify<T: Declassifiable>(x: T) -> (r: T)
    ensures r == x,
{ x }
}
