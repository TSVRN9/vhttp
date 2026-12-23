//! Where nothing is freed: an assignment or the end of a scope runs the drop glue of a type that may hold a tree or a
//! list, on a value the contract says is empty. `ctmir::cost_ctl` refuses such glue where no tick pays it.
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

/// The end of an emptied `v`: one free. The drop of a `Vec<T>` whose `T` owns memory walks the elements, here none. The one
/// fn where `cost_ctl` lets such a drop go unread (its `const` row); any other is refused.
pub fn emptied<T>(v: Vec<T>)
    requires
        v@.len() == 0,
{
}

} // verus!
