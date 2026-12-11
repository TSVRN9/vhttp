//! The verified startup loader (design §5.2, §9.2), in a crate of its own so that its proofs share no context with the
//! shell's (docs/rca/2026-12-11-loader-seed-unstable.md). `Addr` lives here; the shell re-exports it.
// The `ct::` tool attributes (labels read by ctmir; the RSA key checks of `load`) are in every build. Verus and the
// shipped config (.cargo/shipped.toml) enable `register_tool` themselves; a plain build enables it here.
#![cfg_attr(not(verus_keep_ghost), feature(register_tool))]
#![register_tool(ct)]
pub mod load;

use vstd::prelude::*;

verus! {

/// A peer address: family (1), address (16, v4 mapped), port (2); compared by bytes. Task 22's `Io` uses it.
#[derive(Clone, Copy)]
pub struct Addr {
    pub b: [u8; 19],
}

} // verus!
