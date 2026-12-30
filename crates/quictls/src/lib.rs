//! QUIC-TLS glue (RFC 9001): the Initial secrets and packet keys, and the server glue between
//! `ServerHandshake` and `Connection` (4c).
// The `ct::` tool attributes (labels read by ctmir) are in every build. Verus and the shipped config (.cargo/shipped.toml)
// enable `register_tool` themselves (both set `verus_keep_ghost`); a plain build enables it here.
#![cfg_attr(not(verus_keep_ghost), feature(register_tool))]
#![register_tool(ct)]
pub mod api;
pub mod api_spec;
pub mod chals;
pub mod cids;
mod latch;
pub mod closing;
pub mod closing_h3;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod closing_read;
pub mod closing_tls;
pub mod closing_why;
pub mod compose;
pub mod drawn;
pub mod ended;
/// Proof only: the connection follows its client (RFC 9000 §9.3).
#[cfg(verus_keep_ghost)]
pub mod followed;
pub mod keys;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod keys_run;
#[cfg(verus_keep_ghost)]
pub mod rest_run;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod updates;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod worn_out;
pub mod qsg;
pub mod glue;
pub mod said;
// the lemmas are erased in a plain build
#[cfg(verus_keep_ghost)]
pub mod ends;
#[cfg(verus_keep_ghost)]
pub mod shut;
pub mod talked;
#[cfg(verus_keep_ghost)]
pub mod redraw;
pub mod resets;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod told_marks;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod resets_idle;
pub mod told;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod polled;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod pkts_run;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod one_short;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod held;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod why_known;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod ended_still;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod ate;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod unbroken;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod plain_early;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod rested;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod hearing;
