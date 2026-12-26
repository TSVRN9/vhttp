//! The scaffold's spec layer for quictls (SC-3, design §9.3, §9.10): the connection's view `SpecQuicServer`,
//! today's `QuicServer` ensures over it (qs_ensures.rs, written by tools/sc_rel.py from tools/sc_rel/qs.json), and
//! `QuicServerApi`'s step relations (qs_step.rs). Spec only: no exec fn lives here.
pub mod qs_ensures;
pub mod qs_acts;
#[cfg(verus_keep_ghost)]
pub mod qs_undone;
#[cfg(verus_keep_ghost)]
pub mod qs_ate;
pub mod qs_link;
#[cfg(verus_keep_ghost)]
pub mod qs_first;
#[cfg(verus_keep_ghost)]
pub mod qs_met;
#[cfg(verus_keep_ghost)]
pub mod qs_where;
#[cfg(verus_keep_ghost)]
pub mod qs_opens;
pub mod qs_early;
pub mod qs_gone;
pub mod qs_credit;
pub mod qs_told;
pub mod qs_drops;
pub mod qs_taken;
pub mod qs_ran;
pub mod qs_heard;
pub mod qs_fed;
#[cfg(verus_keep_ghost)]
pub mod qs_floor;
pub mod qs_late;
pub mod qs_nums;
pub mod qs_gen;
pub mod qs_held;
pub mod qs_keyed;
pub mod qs_kp;
pub mod qs_refused;
pub mod qs_rest;
pub mod qs_sealed;
#[cfg(verus_keep_ghost)]
pub mod qs_second;
pub mod qs_step;
pub mod qs_tls;
pub mod qs_tp;
pub mod qs_view;
pub mod qs_walk;
#[cfg(verus_keep_ghost)]
pub mod tls_broke;
pub mod tls_stop;
/// The bytes a call may ask of the allocator.
pub mod mem_ask;
