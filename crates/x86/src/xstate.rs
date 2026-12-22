//! A concrete state the exec semantics runs on (docs/x86/design.md §4): `state::MState` with its memory one window of
//! bytes, enough for the differential test and for folding constants in the checker.
use crate::state::{Flags, Doitm};
#[cfg(verus_keep_ghost)]
use crate::state::MState;
use vstd::prelude::*;

verus! {

/// Memory is `mem` at `[base, base + mem.len())`, of which the offsets `[wlo, whi)` are writable.
pub struct XState { pub rip: u64, pub gpr: [u64; 16], pub xmm: [u128; 16], pub flags: Flags, pub df: bool, pub doitm: Doitm, pub base: u64,
    pub mem: Vec<u8>, pub wlo: usize, pub whi: usize }

impl XState {
    pub open spec fn wf(&self) -> bool {
        self.base + self.mem@.len() <= u64::MAX && self.wlo <= self.whi <= self.mem@.len()
    }

    pub open spec fn view(&self) -> MState {
        MState {
            rip: self.rip, gpr: self.gpr@, xmm: self.xmm@, flags: self.flags, df: self.df, doitm: self.doitm,
            mem: Map::new(Set::range(self.base, (self.base + self.mem@.len()) as u64), |a: u64| self.mem@[a - self.base]),
            wr: Set::range((self.base + self.wlo) as u64, (self.base + self.whi) as u64),
        }
    }
}

} // verus!
