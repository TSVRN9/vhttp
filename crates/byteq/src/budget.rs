//! `Budget` (9b4 D3, spec §12): a linear ghost count of work units. A cost carrier takes `Tracked<&mut Budget>`,
//! ticks each unit it charges itself, passes the same budget to every cost callee, and ensures that its returned cost
//! equals what it took from the budget; every loop and recursion in it decreases `n()`. The field is private and the
//! struct is neither `Copy` nor `Clone`, so outside this module a budget is only ever lowered by `tick`; only
//! the cfg'd minting wrappers can call `mint` (spec §12 B4: a Cargo feature no verified crate's own build enables).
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

    /// Charge `k` units.
    pub proof fn tick(tracked &mut self, k: nat)
        requires
            old(self).n() >= k,
        ensures
            final(self).n() == old(self).n() - k,
    {
        self.n = (self.n - k) as nat;
    }
}

/// A fresh budget of `n` units (spec §12 B4). Only under the `mint` feature, which no verified crate's own build
/// enables: only the cfg'd minting wrappers (the shell's roots, the tests' entry points) call it.
#[cfg(feature = "mint")]
pub proof fn mint(n: nat) -> (tracked b: Budget)
    ensures
        b.n() == n,
{
    Budget { n }
}

/// The migration's mint (spec §12 B4). Its callers are byteq's three pre-D3 wrappers (`ByteQueue::push_slice`,
/// `take_front`, `drop_front`), which mint the budget their `_b` twin spends so that unconverted quic, tls, h3 and
/// quictls callers keep their signatures. `pub(crate)`, so the compiler bounds its reach to byteq; Task 17's last lane
/// deletes it (TRUSTED.md's open row).
pub(crate) proof fn mint_transit(n: nat) -> (tracked b: Budget)
    ensures
        b.n() == n,
{
    Budget { n }
}

} // verus!
