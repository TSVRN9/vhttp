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
/// `ct-declassify:` row in TRUSTED.md, and keeps its call in the shipped object code (CT-ASM's judge reads the call;
/// scripts/declassify-binary.sh checks it). `optimize(none)` makes the body LLVM `optnone`, which LLVM's attribute
/// inference skips: without it the identity body is inferred `readnone` with a `returned` argument, and LLVM deletes
/// the call wherever the instance shares the caller's codegen unit (docs/rca/2026-12-14-declassify-call-deleted.md).
#[inline(never)]
#[optimize(none)]
pub(crate) fn declassify<T: Declassifiable>(x: T) -> (r: T)
    ensures r == x,
{ x }
}
