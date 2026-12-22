//! Where nothing is freed: an assignment or the end of a scope runs the drop glue of a type that may hold a tree or a
//! list, on a value the contract says is empty. `ctmir::paid_drops` refuses such glue in any other budgeted fn, unless
//! tools/ct-driver/dropped-budget.txt names the place.
use vstd::prelude::*;

verus! {

/// `*slot = x`, where `slot` holds nothing.
#[inline]
pub fn refill<T>(slot: &mut Option<T>, x: Option<T>)
    requires
        *old(slot) is None,
    ensures
        *final(slot) == x,
{
    // no assignment: MIR would drop the old value there
    let mut x = x;
    core::mem::swap(slot, &mut x);
    spent(x);
}

/// The end of an empty `o`.
#[inline]
pub fn spent<T>(o: Option<T>)
    requires
        o is None,
{
    // the only arm that could hold something gives it to no drop
    if let Some(v) = o {
        let _ = core::mem::ManuallyDrop::new(v);
    }
}

} // verus!
