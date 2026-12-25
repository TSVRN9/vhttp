//! TLS 1.3 (RFC 8446) as used by QUIC (RFC 9001): codepoints and message codecs.
// The `ct::` tool attributes (labels read by ctmir) are in every build. Verus and the shipped config (.cargo/shipped.toml)
// enable `register_tool` themselves (both set `verus_keep_ghost`); a plain build enables it here.
#![cfg_attr(not(verus_keep_ghost), feature(register_tool))]
#![register_tool(ct)]
pub mod ch_ext;
pub mod bits;
pub mod ch_machine;
pub mod ch_raw;
pub mod ch_parser;
pub mod client_hello;
pub mod api;
pub mod api_spec;
pub mod codes;
pub mod config;
pub mod ext;
pub mod flight;
pub mod flight_s;
pub mod handshake;
pub mod hs_machine;
pub mod hkdf_label;
pub mod hs_exec;
pub mod negotiate;
pub mod pl;
pub mod recorded;
pub mod rfc_scope;
pub mod rfc8446;
pub mod rfc8446_hello;
pub mod rfc8446_inv;
pub mod rfc8446_run;
pub mod rfc8446_sent;
pub mod schedule;
pub mod send_bound;
pub mod tp_held;
pub mod server;
pub mod server_msgs;
pub mod sign;
pub mod transcript;
pub mod whole;
#[cfg(verus_keep_ghost)]
pub mod whole_done;
// last, so no other module's queries move
pub mod label_block;
pub mod ask;
