//! `Budget` (9b4 D3, spec §6.3): a linear ghost count of work units. A cost carrier takes `Tracked<&mut Budget>`,
//! ticks each unit it charges itself, passes the same budget to every cost callee, and ensures that its returned cost
//! equals what it took from the budget; every loop and recursion in it decreases `n()`. The field is private and the
//! struct is neither `Copy` nor `Clone`, so outside this module a budget is only ever lowered by the exec `tick`.
//!
//! Minting (ruling 7): `mint` is `#[cfg(feature = "root")]` and no crate enables `root` yet. The pre-D3 wrappers
//! (`ByteQueue::{push_slice, take_front}`) stay ungated and keep minting through `pub(crate)`
//! `mint_transit`, because unconverted quic, tls, h3 and quictls call them in their own no-feature builds; Task 17's
//! last lane deletes them and `mint_transit` together.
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

/// The migration's mint (spec §12 B4). Its callers are byteq's two pre-D3 wrappers (`ByteQueue::push_slice`,
/// `take_front`), which mint the budget their `_b` twin spends so that unconverted quic, tls, h3 and
/// quictls callers keep their signatures. `pub` for one more caller, h3's pre-D3 `H3Conn::on_stream_data` (quic's `h3_server` calls it until the Budget lane
/// cuts over); Task 17's last lane deletes it with both wrappers (TRUSTED.md's open row).
pub proof fn mint_transit(n: nat) -> (tracked b: Budget)
    ensures
        b.n() == n,
{
    Budget { n }
}

} // verus!
