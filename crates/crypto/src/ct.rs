use vstd::prelude::*;

verus! {
/// `x` may be released: one of the two rules below was applied to this value. Closed, and established nowhere else, so
/// a `declassify` without its rule fails Verus. It is bookkeeping, not a claim about secrecy: what a rule's use says is
/// the rule's own `requires` and the site's TRUSTED.md row.
pub(crate) closed spec fn released<T>(x: T) -> bool { true }

/// Outcome rule: `x` is `o`, a value the caller states in terms of its own `ensures` (`spec(..) is Some`), so that
/// releasing `x` reveals only what the fn's public result does. `o` must be that outcome, never `x` again.
pub(crate) proof fn outcome<T>(x: T, o: T)
    requires x == o,
    ensures released(x),
{ }

/// Row rule: nothing is proved of `x`. Only its TRUSTED.md row says why it is public (the RFC 6979 retries).
pub(crate) proof fn row_only<T>(x: T)
    ensures released(x),
{ }

/// Constant-time checker marker: the result is treated as public. Every call site has a
/// `ct-declassify:` row in TRUSTED.md and applies `outcome` or `row_only` to the value first.
#[inline(always)]
pub(crate) fn declassify<T>(x: T) -> (r: T)
    requires released(x),
    ensures r == x,
{ x }
}
