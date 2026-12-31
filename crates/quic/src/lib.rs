//! QUIC (RFC 9000) wire codecs: codepoints, packet numbers, packet headers, Version
//! Negotiation, ACK and the other transport frames, and packet payloads
//! with their per-packet-type frame permissions, and transport parameters (3b).
//! Credit counters (flow control) and stream-ID accounting, stream reassembly, CRYPTO
//! streams, the receiving and sending parts of a stream, and the connection's streams (3c).
//! Received packet numbers and ACK generation, sent-packet records and incoming ACKs, the
//! loss recovery hook, connection IDs, and the handshake's connection IDs and transport
//! parameter checks, the anti-amplification budget, outgoing datagram lengths and datagram
//! routing, the idle timeout with the closing and draining states, the path table, and the
//! connection that joins them (3d), and the HTTP/3 server on top of it. Header protection
//! (RFC 9001 §5.4) over the verified AES, AEAD packet protection (§5.3) over the verified
//! GCM, packet and datagram protection on both sides, and the receive and send pipelines
//! between them and the connection (3e).
// The `ct::` tool attributes (labels read by ctmir) are in every build. Verus and the shipped config (.cargo/shipped.toml)
// enable `register_tool` themselves (both set `verus_keep_ghost`); a plain build enables it here.
#![cfg_attr(not(verus_keep_ghost), feature(register_tool))]
#![register_tool(ct)]
pub mod ack;
pub mod codec_c;
pub mod ack_runs;
pub mod ack_track;
pub mod admission;
pub mod aead;
pub mod amp;
pub mod bits;
pub mod api;
pub mod api_spec;
pub mod ask;
pub use byteq::avl;
pub mod cid;
pub mod cid_evict;
pub mod cid_went;
pub mod codes;
pub mod conn;
pub mod crypto_count;
pub mod crypto_stream;
mod crx;
pub mod datagram;
pub mod flow;
pub mod frags;
pub mod frame;
pub mod h3_server_api;
pub mod h3_server_compose;
pub mod h3s_drain;
pub mod h3s_drive;
pub mod h3s_event;
pub mod h3s_cut;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod h3s_fine;
/// Why a request stream of an open connection was cut off, read off what the connection took. Proof only.
#[cfg(verus_keep_ghost)]
pub mod h3s_cut_off;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod permitted;
pub mod h3s_fed;
pub mod h3s_g1;
pub mod h3s_impl;
pub mod h3s_glue;
pub mod h3s_kp;
pub mod h3s_held;
pub mod h3s_ans;
pub mod h3s_quits;
pub mod h3s_rejects;
pub mod h3s_unsaid;
/// Proof only.
pub mod h3s_live;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod h3s_waits;
pub mod h3s_heard;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod h3s_once;
pub mod h3s_own;
pub mod h3s_said;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod h3s_credit;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod h3s_rest;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod h3s_sent;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod h3s_new;
#[cfg(verus_keep_ghost)]
pub mod h3s_queued;
#[cfg(verus_keep_ghost)]
pub mod h3s_cuts;
#[cfg(verus_keep_ghost)]
pub mod h3s_over;
pub mod h3s_resets;
pub mod h3s_tops;
pub mod h3s_pend;
pub mod h3s_rr;
pub mod h3s_pump;
pub mod h3s_queue;
pub mod h3s_relall;
pub mod h3s_rx;
pub mod h3s_rxall;
pub mod h3s_rxrun;
pub mod h3s_send;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod h3s_shed;
pub mod h3s_tx;
pub mod h3s_why;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod h3s_whyread;
pub mod h3s_whyrun;
pub mod handshake;
pub mod header;
pub mod hp;
pub mod idq;
pub mod smallq;
pub mod lifecycle;
pub mod mem;
pub mod passes;
pub mod path;
pub mod payload;
pub mod pipeline;
pub mod key_phase;
pub mod pkt_ct;
pub mod pn;
pub mod protect;
pub mod protect_b;
pub mod refusal;
pub mod protect_kp;
pub mod protect_token;
pub mod ranges;
pub mod reassembly;
pub mod recovery;
pub mod recv_order;
pub mod recv_stream;
pub mod rfc_cids;
pub mod rfc_close;
pub mod rfc_conn;
pub mod rfc_dcids;
pub mod rfc_resets;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod rfc_stops;
pub mod rfc_tokens;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod rfc_given;
pub mod rfc_crypto;
pub mod ring;
pub mod route;
pub mod after_reset;
pub mod send_stream;
pub mod sent;
pub mod sent_store;
pub mod rec_link;
pub mod rec_frames;
pub mod stateless;
pub mod taken_mark;
pub mod stream_id;
pub mod streams;
pub mod tp;
pub mod tp_machine;
pub mod tp_ids;
pub mod tp_exec;
pub mod walk_own;

/// quictls builds its CRYPTO reads in exact buffers through this re-export (no byteq dependency of its own).
pub use byteq::capvec::CapVec;
