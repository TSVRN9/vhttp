//! Design §6.3's budget API, verbatim: the stub the relative-cost fixtures call until FD-5 lands `byteq::budget`.
use vstd::prelude::*;

verus! {

pub tracked struct Budget { ghost n: nat }

impl Budget {
    pub closed spec fn n(&self) -> nat { self.n }
}

/// Exec marker: a no-op at run time, a call terminator in MIR. The only way to consume budget.
pub fn tick(Tracked(b): Tracked<&mut Budget>, k: u64)
    requires 1 <= k, k <= old(b).n(),
    ensures final(b).n() == old(b).n() - k,
{
    proof { b.n = (b.n - k) as nat; }
}

/// Exec marker. Only under the `root` feature.
#[cfg(feature = "root")]
pub fn mint(n: Ghost<nat>) -> (r: Tracked<Budget>)
    ensures r@.n() == n@,
{
    Tracked(Budget { n: n@ })
}

} // verus!
