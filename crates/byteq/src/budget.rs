//! `Budget` (9b4 D3, spec §6.3): a linear ghost count of work units. A cost carrier takes `Tracked<&mut Budget>`,
//! ticks each unit it charges itself, passes the same budget to every cost callee, and ensures that its returned cost
//! equals what it took from the budget; every loop and recursion in it decreases `n()`. The field is private and the
//! struct is neither `Copy` nor `Clone`, so outside this module a budget is only ever lowered by the exec `tick`.
//!
//! Minting (ruling 7): `mint` is `#[cfg(feature = "root")]`, the only way to make a budget; a budget-less caller has no
//! way to fund a cost fn (phase mint deleted the pre-D3 minting wrappers and `mint_transit`).
use vstd::prelude::*;

verus! {

pub tracked struct Budget {
    /// Only spec and proof code reads it, which a plain `cargo build` erases.
    #[allow(dead_code)]
    ghost n: nat,
}

impl Budget {
    /// The units left.
    pub closed spec fn n(&self) -> nat {
        self.n
    }
}

/// Charges `k` units (spec §6.3): a no-op at run time and the only way to lower a budget, so each unit consumed is a call
/// in MIR whose amount is an exec value. A site whose charge can be 0 branches around the call.
pub fn tick(Tracked(b): Tracked<&mut Budget>, k: u64)
    requires
        1 <= k,
        k <= old(b).n(),
    ensures
        final(b).n() == old(b).n() - k,
{
    proof {
        b.n = (b.n - k) as nat;
    }
}

/// What the `Drop` of a buffer that may still own values does: a loop that pays nothing, so ctmir's `cost_ctl` refuses a
/// server that can reach it. The buffer's owner must instead take the values out and pay for each (`CapVec::free`,
/// `List::free`), or show that there are none (`gone`). It does not release the values (Verus lets a `Drop` call only what
/// cannot unwind, and `Vec::pop` is not known to be), so where it is reached they leak: never in the shipped server.
pub fn unpaid()
    opens_invariants none
    no_unwind
{
    let mut i: u64 = 1;
    while i > 0
        decreases i,
    {
        i = i - 1;
    }
}

/// The same for a type that owns nothing: nothing to release. `Copy` types have no drop glue.
pub fn flat<T: Copy>()
    opens_invariants none
    no_unwind
{
}

/// A fresh budget of `n` units (spec §6.3). Only under the `root` feature, which no crate enables yet: the first root
/// caller (the shell's turn, the tests' entry points) adds it.
#[cfg(feature = "root")]
pub fn mint(n: Ghost<nat>) -> (r: Tracked<Budget>)
    ensures
        r@.n() == n@,
{
    let tracked b = Budget { n: n@ };
    Tracked(b)
}

} // verus!
