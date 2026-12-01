//! E9's expansion fixtures: macros of a crate outside E9's dumps, whose bodies the dumper lexes from metadata.

/// A statement under `#[cfg(debug_assertions)]` (on in Verus's dev-profile run, off in the release build): refused.
#[macro_export]
macro_rules! debug_stmt { ($y:ident) => { $y = $y + 1; #[cfg(debug_assertions)] { $y = 0; } }; }

/// Its whole output is a `#[cfg(debug_assertions)]` block: in the release build nothing of it reaches HIR: refused.
#[macro_export]
macro_rules! only_debug { ($y:ident) => { #[cfg(debug_assertions)] { $y = 9; } }; }

/// Only allowed predicates: accepted.
#[macro_export]
macro_rules! allowed_cfg { ($y:ident) => { #[cfg(all(not(test), not(ct_negative)))] { $y = $y + 2; } }; }

/// An attribute built from macro variables (`#[$m($p)]`): with `m = cfg` it is a cfg no text holds: refused.
#[macro_export]
macro_rules! attr_m { ($m:ident, $p:ident) => { #[$m($p)] pub fn attr_m_fn() -> u8 { 1 } }; }

/// A whole-meta pass-through (`#[$a]`): accepted; the invocation's own `cfg (` predicates are lexed where written.
#[macro_export]
macro_rules! pass { ($(#[$a:meta])* $f:ident) => { $(#[$a])* #[inline(never)] pub fn $f() -> u8 { 4 } }; }
