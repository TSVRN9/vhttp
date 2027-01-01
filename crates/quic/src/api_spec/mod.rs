//! The scaffold's spec layer for quic (SC-3, design §5.3, §9.6, §9.10): the connection's view `SpecConn`,
//! `Connection`'s spec vocabulary over it, the step relations `ConnApi` (Task 20) ensures, the pipeline's relations,
//! the route and recovery views, and `H3ServerApi`'s view and relations (Task 21). Spec only: no exec fn lives here.
//! conn_vocab.rs and conn_step.rs are written by tools/sc_conn_view.py, h3s_ensures.rs by tools/sc_rel.py
//! (tools/sc_rel/h3s.json); `--check` tells whether they still match their sources.
/// RFC 9000 §9.5 over the history of sends.
pub mod cid_hist;
// RFC 9000 §9.3.2, §9.5: the IDs of the handshake's path stay with proven paths.
pub mod home_ids;
pub mod conn_api;
/// RFC 9001 §4, §4.9: TLS's bytes over the history of sends.
pub mod crypto_log;
/// Proof only (RCA 2026-12-07-h3s-contract-gaps §4).
#[cfg(verus_keep_ghost)]
pub mod conn_ended;
/// N7 (ruling COORD-R3).
pub mod conn_paths;
#[cfg(verus_keep_ghost)]
pub mod conn_counted;
#[cfg(verus_keep_ghost)]
pub mod conn_fed;
#[cfg(verus_keep_ghost)]
pub mod echoes;
pub mod conn_record;
#[cfg(verus_keep_ghost)]
pub mod conn_on;
/// Proof only: what `conn_step_on_datagram` owes (RFC 9000 §8.2.3, §14).
#[cfg(verus_keep_ghost)]
pub mod dgram_owes;
pub mod conn_rx;
/// Proof only (ruling H34F-R14).
#[cfg(verus_keep_ghost)]
pub mod conn_events;
pub mod conn_step;
pub mod conn_view;
pub mod conn_vocab;
/// S3: h3's connection errors close the connection.
pub mod h3s_closes;
pub mod h3s_compose;
pub mod h3s_ensures;
/// RFC 9000 §4: the credit the client gave.
#[cfg(verus_keep_ghost)]
pub mod grants;
/// Proof only: RFC 9000 §4 of every datagram sent.
#[cfg(verus_keep_ghost)]
pub mod credit;
/// Proof only: RFC 9000 §13 of every datagram sent.
pub mod acks;
/// Proof only: what a packet makes us owe is sent (RFC 9000 §13.2.1).
#[cfg(verus_keep_ghost)]
pub mod owed;
/// Proof only: why a packet number is refused, by the logs (RFC 9000 §12.3).
pub mod refusals;
#[cfg(verus_keep_ghost)]
pub mod turn_why;
/// Proof only: the connection follows its client (RFC 9000 §9.3), by the log of packets processed.
#[cfg(verus_keep_ghost)]
pub mod followed;
/// Round-robin vocabulary (ruling H34F6-R1).
pub mod h3s_rr;
pub mod h3s_view;
/// CONN-IF-2: the spec layer of Phases 4d, 6, 9c and 10a.
pub mod evict;
/// Proof only: a packet opens only under its own level's keys (RFC 9001 §4.9.1).
#[cfg(verus_keep_ghost)]
pub mod open_kinds;
/// A history with nothing sent has the initial round trip.
/// RFC 9002 over a connection's whole life: every step its loss recovery took.
pub mod ld_run;
pub mod ld_told;
#[cfg(verus_keep_ghost)]
pub mod one_due;
#[cfg(verus_keep_ghost)]
pub mod one_lot;
pub mod held;
pub mod hs_home;
pub mod numbered;
pub mod ld_held;
#[cfg(verus_keep_ghost)]
pub mod ld_once;
pub mod ld_set;
pub mod ld_caught;
pub mod ld_sized;
pub mod conn_held;
pub mod conn_crypt;
pub mod crypt_kept;
pub mod conn_flown;
pub mod conn_marks;
pub mod marks_run;
#[cfg(verus_keep_ghost)]
pub mod ld_sent;
#[cfg(verus_keep_ghost)]
pub mod ld_heard;
/// What one ACK frame makes of loss recovery's state.
#[cfg(verus_keep_ghost)]
pub mod ld_after;
/// What loss recovery's timers read, said of the packets in flight.
#[cfg(verus_keep_ghost)]
pub mod ld_last;
/// The loss timer is never set later than it must run.
#[cfg(verus_keep_ghost)]
pub mod ld_due;
#[cfg(verus_keep_ghost)]
pub mod ld_fits;
#[cfg(verus_keep_ghost)]
pub mod ld_fits_on;
#[cfg(verus_keep_ghost)]
pub mod ld_out;
#[cfg(verus_keep_ghost)]
pub mod ld_owed;
#[cfg(verus_keep_ghost)]
pub mod ld_verdict;
#[cfg(verus_keep_ghost)]
pub mod ld_above;
#[cfg(verus_keep_ghost)]
pub mod ld_late;
#[cfg(verus_keep_ghost)]
pub mod ld_marks;
#[cfg(verus_keep_ghost)]
pub mod ld_aloft;
#[cfg(verus_keep_ghost)]
pub mod ld_batches;
#[cfg(verus_keep_ghost)]
pub mod ld_cwnd;
/// Spaces given up and the PTO backoff over many steps.
#[cfg(verus_keep_ghost)]
pub mod ld_gone;
#[cfg(verus_keep_ghost)]
pub mod ld_from;
#[cfg(verus_keep_ghost)]
pub mod ld_named;
#[cfg(verus_keep_ghost)]
pub mod ld_path;
#[cfg(verus_keep_ghost)]
pub mod ld_begun;
#[cfg(verus_keep_ghost)]
pub mod ld_rtt;
#[cfg(verus_keep_ghost)]
pub mod ld_fence;
#[cfg(verus_keep_ghost)]
pub mod ld_fired;
#[cfg(verus_keep_ghost)]
pub mod ld_floor;
#[cfg(verus_keep_ghost)]
pub mod ld_judged;
#[cfg(verus_keep_ghost)]
pub mod ld_lots;
#[cfg(verus_keep_ghost)]
pub mod ld_persist;
#[cfg(verus_keep_ghost)]
pub mod ld_anew;
pub mod ld_reported;
#[cfg(verus_keep_ghost)]
pub mod ld_order;
#[cfg(verus_keep_ghost)]
pub mod ld_sane;
#[cfg(verus_keep_ghost)]
pub mod ld_acked;
#[cfg(verus_keep_ghost)]
pub mod ld_frames;
/// A connection that sent nothing takes no step for an ACK.
#[cfg(verus_keep_ghost)]
pub mod ld_unsent;
#[cfg(verus_keep_ghost)]
pub mod ld_resp;
#[cfg(verus_keep_ghost)]
pub mod rec_at;
#[cfg(verus_keep_ghost)]
pub mod stamp;
#[cfg(verus_keep_ghost)]
pub mod ids_held;
#[cfg(verus_keep_ghost)]
pub mod ld_fate;
#[cfg(verus_keep_ghost)]
pub mod ld_fold;
pub mod path_run;
#[cfg(verus_keep_ghost)]
pub mod road;
#[cfg(verus_keep_ghost)]
pub mod road_early;
#[cfg(verus_keep_ghost)]
pub mod ack_due;
pub mod path_by;
pub mod chals_by;
pub mod path_heard;
pub mod path_sent;
pub mod path_reset;
#[cfg(verus_keep_ghost)]
pub mod ld_thm;
#[cfg(verus_keep_ghost)]
pub mod run_thm;
pub mod p10a;
pub mod p4d;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod p4d_order;
pub mod opened;
#[cfg(verus_keep_ghost)]
pub mod walk_order;
pub mod walk_gen;
pub mod p4d_pipe;
pub mod passes;
pub mod passes_flat;
pub mod p6;
pub mod p9c;
pub mod pipe_step;
/// The bytes a call may ask of the allocator.
pub mod mem_ask;
