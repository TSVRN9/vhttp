//! What `shell`'s statement and its proofs are made of, below the server itself: the specs of the history and the master theorem, and
//! the lemmas about them. `shell` re-exports every module here under the same path, so a change confined to the server or its units
//! re-verifies `shell` alone.
#![cfg_attr(not(verus_keep_ghost), feature(register_tool))]
#![register_tool(ct)]
pub mod amps;
pub mod attributed;
pub mod blind;
#[cfg(verus_keep_ghost)]
pub mod blind_gone;
pub mod blind_recv;
pub mod blind_early;
pub mod blind_first;
pub mod blind_rest;
pub mod came;
pub mod challenged;
pub mod closed_why;
pub mod closes;
pub mod compose;
pub mod cost;
pub mod crowd;
pub mod dropped;
pub mod ended;
pub mod fair;
pub mod flushed;
pub mod fed;
pub mod fed_once;
pub mod tp_ids;
pub mod story;
pub mod strip;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod held_back;
pub mod heard;
pub mod heard_fold;
pub mod heard_step;
pub mod lives;
pub mod outs;
pub mod master;
pub mod mem_ask;
pub mod acked_run;
pub mod decided;
#[cfg(verus_keep_ghost)]
pub mod doomed;
#[cfg(verus_keep_ghost)]
pub mod ruling;
#[cfg(verus_keep_ghost)]
pub mod fated;
pub mod judged_run;
#[cfg(verus_keep_ghost)]
pub mod held;
#[cfg(verus_keep_ghost)]
pub mod home;
#[cfg(verus_keep_ghost)]
pub mod home_wait;
#[cfg(verus_keep_ghost)]
pub mod home_near;
#[cfg(verus_keep_ghost)]
pub mod late;
#[cfg(verus_keep_ghost)]
pub mod home_load;
#[cfg(verus_keep_ghost)]
pub mod home_cc;
#[cfg(verus_keep_ghost)]
pub mod home_end;
#[cfg(verus_keep_ghost)]
pub mod home_fired;
#[cfg(verus_keep_ghost)]
pub mod home_lasting;
#[cfg(verus_keep_ghost)]
pub mod home_room;
#[cfg(verus_keep_ghost)]
pub mod home_full;
#[cfg(verus_keep_ghost)]
pub mod home_used;
#[cfg(verus_keep_ghost)]
pub mod home_ack;
#[cfg(verus_keep_ghost)]
pub mod home_log;
#[cfg(verus_keep_ghost)]
pub mod home_run;
#[cfg(verus_keep_ghost)]
pub mod home_unit;
#[cfg(verus_keep_ghost)]
pub mod home_rtt;
#[cfg(verus_keep_ghost)]
pub mod tally;
#[cfg(verus_keep_ghost)]
pub mod home_tally;
#[cfg(verus_keep_ghost)]
pub mod probed;
#[cfg(verus_keep_ghost)]
pub mod home_probe;
#[cfg(verus_keep_ghost)]
pub mod home_road;
#[cfg(verus_keep_ghost)]
pub mod home_fits;
#[cfg(verus_keep_ghost)]
pub mod home_held;
#[cfg(verus_keep_ghost)]
pub mod home_frames;
#[cfg(verus_keep_ghost)]
pub mod home_retires;
#[cfg(verus_keep_ghost)]
pub mod home_streams;
#[cfg(verus_keep_ghost)]
pub mod home_begun;
#[cfg(verus_keep_ghost)]
pub mod home_reset;
#[cfg(verus_keep_ghost)]
pub mod home_sent;
#[cfg(verus_keep_ghost)]
pub mod came_when;
#[cfg(verus_keep_ghost)]
pub mod home_idle;
#[cfg(verus_keep_ghost)]
pub mod home_wake;
#[cfg(verus_keep_ghost)]
pub mod home_new;
#[cfg(verus_keep_ghost)]
pub mod home_early;
#[cfg(verus_keep_ghost)]
pub mod home_crypto;
#[cfg(verus_keep_ghost)]
pub mod home_over;
#[cfg(verus_keep_ghost)]
pub mod home_replies;
#[cfg(verus_keep_ghost)]
pub mod home_short;
#[cfg(verus_keep_ghost)]
pub mod rest_held;
#[cfg(verus_keep_ghost)]
pub mod rest_echo;
#[cfg(verus_keep_ghost)]
pub mod home_pto;
#[cfg(verus_keep_ghost)]
pub mod idled;
#[cfg(verus_keep_ghost)]
pub mod gone;
#[cfg(verus_keep_ghost)]
pub mod gone_first;
#[cfg(verus_keep_ghost)]
pub mod gone_kept;
#[cfg(verus_keep_ghost)]
pub mod gone_lift;
#[cfg(verus_keep_ghost)]
pub mod gone_tied;
#[cfg(verus_keep_ghost)]
pub mod gone_told;
#[cfg(verus_keep_ghost)]
pub mod gone_took;
#[cfg(verus_keep_ghost)]
pub mod gone_waited;
#[cfg(verus_keep_ghost)]
pub mod open_until;
#[cfg(verus_keep_ghost)]
pub mod slept;
#[cfg(verus_keep_ghost)]
pub mod live_rx;
#[cfg(verus_keep_ghost)]
pub mod settling;
pub mod firsts;
#[cfg(verus_keep_ghost)]
pub mod reaches;
#[cfg(verus_keep_ghost)]
pub mod calm;
#[cfg(verus_keep_ghost)]
pub mod since;
#[cfg(verus_keep_ghost)]
pub mod received;
#[cfg(verus_keep_ghost)]
pub mod left;
#[cfg(verus_keep_ghost)]
pub mod whys;
#[cfg(verus_keep_ghost)]
pub mod reason_ids;
#[cfg(verus_keep_ghost)]
pub mod over;
pub mod lifted;
pub mod named;
pub mod causes;
pub mod credit;
pub mod id_nums;
pub mod numbers;
pub mod once;
#[cfg(verus_keep_ghost)]
pub mod opens_here;
#[cfg(verus_keep_ghost)]
pub mod met_run;
#[cfg(verus_keep_ghost)]
pub mod stays;
#[cfg(verus_keep_ghost)]
pub mod record;
pub mod shut;
pub mod slot_paths;
pub mod token_table;
pub mod tokens_room;
pub mod id_table;
pub mod answers;
pub mod begun;
pub mod unlucky;
pub mod turn_lives;
pub mod moves;
pub mod assembly;
#[cfg(verus_keep_ghost)]
pub mod shut_owes;
#[cfg(verus_keep_ghost)]
pub mod drain_told;
#[cfg(verus_keep_ghost)]
pub mod soon;
#[cfg(verus_keep_ghost)]
pub mod replies;
pub mod master_proof;
pub mod peak;
pub mod phases;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod aead_worn;
#[cfg(verus_keep_ghost)]
pub mod aead_cause;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod first_ended;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod theirs;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod drained;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod key_early;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod gens;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod phase;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod why_run;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod open_sent;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod ends_on;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod frame_ends;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod judged;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod tls_judged;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod closed_h3;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod quiet_h3;
#[cfg(verus_keep_ghost)]
pub mod uncut;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod closing_frame;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod grounds;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod reasons;
pub mod plain;
pub mod sealed;
pub mod spent;
mod rfc9110;
pub mod reads;
pub mod requests;
pub mod given;
pub mod parted;
#[cfg(verus_keep_ghost)]
pub mod early;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod asked_from;
#[cfg(verus_keep_ghost)]
pub mod echo_from;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod echo_told;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod birthplace;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod heard_out;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod early_home;
#[cfg(verus_keep_ghost)]
pub mod first_out;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod first_met;
#[cfg(verus_keep_ghost)]
pub mod second_out;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod tokens_here;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod token_lives;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod reset_out;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod packets_left;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod resets_left;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod over_why;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod opened_from;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod excused;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod excused_run;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod heeds;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod blind_reads;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod first_read;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod timely;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod blind_timely;
#[cfg(verus_keep_ghost)]
pub mod rested;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod client_reset;
pub mod goaway;
pub mod resets;
pub mod said;
pub mod settled;
pub mod share;
pub mod taken;
pub mod theorem;
pub mod issued;
pub mod waits;
pub mod wake;
pub mod wire;
pub mod drawn;
pub mod exact;
pub mod h3_told;
pub mod h3_run;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod used;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod no_reply_lost;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod away;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod not_cut;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod waited_lives;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod cut_run;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod resting;
pub mod owed;
pub mod sourced;
pub mod spoken;
pub mod draws;
pub mod recovered;
pub mod ran;
pub mod recs;
pub mod pathed;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod roads;
pub mod woven;
pub mod worn;
pub mod wrote;
pub mod handler;
pub mod host;
pub mod io;
pub mod sockaddr;
pub mod sys;
pub mod units;
pub mod units_g;
