//! The verified shell (design §5.2, §9.2): `theorem` holds the history, the server's view and `server_ok` (SC-3,
//! Task 19); `io` the `Io` boundary the adapter implements, `handler` the request handler, `units` the units `turn`
//! dispatches, `server` the requires-free `Server` the adapter holds with its `turn` (Tasks 22, 23), `run` its endless loop, and
//! `closes` T4's clause on what is sent after a close,
//! `compose` the composition lemmas `turn`'s proof rests on, with `cost` T7's and T8's sums (SC-4, Task 23).
// The `ct::` tool attributes (labels read by ctmir; the RSA key checks of `load`) are in every build. Verus and the
// shipped config (.cargo/shipped.toml) enable `register_tool` themselves (both set `verus_keep_ghost`); a plain build
// enables it here.
#![cfg_attr(not(verus_keep_ghost), feature(register_tool))]
#![register_tool(ct)]
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod act_ok;
pub mod amps;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod beside;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod placed;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod whole_heard;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod stand;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod cid_table;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod sent_ids;
pub mod went;
pub mod one_road;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod no_id;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod skel;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod noid_run;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod sent_known;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod sent_shut;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod shut_why;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod sent_from;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod mtu_acts;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod news;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod born_on;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod kept_paths;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod echoes;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod asks;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod goaway_sent;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod aborted;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod one_id;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod credit_open;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod ids_count;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod sent_order;
#[cfg(verus_keep_ghost)]
pub mod dgram_order;
#[cfg(verus_keep_ghost)]
pub mod gone_later;
#[cfg(verus_keep_ghost)]
pub mod amps_low;
#[cfg(verus_keep_ghost)]
pub mod amps_named;
#[cfg(verus_keep_ghost)]
pub mod gone_held;
#[cfg(verus_keep_ghost)]
pub mod early_acts;
#[cfg(verus_keep_ghost)]
pub mod early_facts;
#[cfg(verus_keep_ghost)]
pub mod early_period;
#[cfg(verus_keep_ghost)]
pub mod early_view;
#[cfg(verus_keep_ghost)]
pub mod gone_early;
#[cfg(verus_keep_ghost)]
pub mod gone_woken;
pub mod attributed;
pub mod backlog;
pub mod blind;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod blind_first;
#[cfg(verus_keep_ghost)]
pub mod blind_gone;
pub mod blind_recv;
pub mod blind_early;
pub mod blind_rest;
pub mod came;
pub mod challenged;
pub mod closed_why;
pub mod closes;
pub mod compose;
pub mod cost;
pub mod critic;
pub mod crowd;
pub mod dropped;
#[cfg(verus_keep_ghost)]
pub mod ended;
pub mod fair;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod gated;
pub mod flushed;
pub mod handler;
pub mod fed;
pub mod fed_once;
#[cfg(verus_keep_ghost)]
pub mod flags;
pub mod tp_ids;
pub mod story;
pub mod strip;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod held_back;
pub mod heard;
pub mod heard_fold;
pub mod heard_step;
pub mod host;
pub mod io;
pub mod lives;
pub mod outs;
#[cfg(verus_keep_ghost)]
pub mod path_link;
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
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod late_room;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod closing_period;
#[cfg(verus_keep_ghost)]
pub mod late_reply;
#[cfg(verus_keep_ghost)]
pub mod home_load;
#[cfg(verus_keep_ghost)]
pub mod home_cc;
#[cfg(verus_keep_ghost)]
pub mod paths_home;
#[cfg(verus_keep_ghost)]
pub mod paths_burst;
#[cfg(verus_keep_ghost)]
pub mod paths_fits;
#[cfg(verus_keep_ghost)]
pub mod paths_fits_run;
#[cfg(verus_keep_ghost)]
pub mod paths_run;
#[cfg(verus_keep_ghost)]
pub mod paths_carry;
#[cfg(verus_keep_ghost)]
pub mod paths_quiet;
#[cfg(verus_keep_ghost)]
pub mod paths_all;
#[cfg(verus_keep_ghost)]
pub mod paths_born;
#[cfg(verus_keep_ghost)]
pub mod paths_cc;
#[cfg(verus_keep_ghost)]
pub mod paths_q;
#[cfg(verus_keep_ghost)]
pub mod paths_q_ack;
#[cfg(verus_keep_ghost)]
pub mod paths_q_weave;
#[cfg(verus_keep_ghost)]
pub mod paths_q_quiet;
#[cfg(verus_keep_ghost)]
pub mod paths_met;
#[cfg(verus_keep_ghost)]
pub mod paths_met_run;
#[cfg(verus_keep_ghost)]
pub mod paths_kept;
#[cfg(verus_keep_ghost)]
pub mod paths_rtt;
#[cfg(verus_keep_ghost)]
pub mod paths_load;
#[cfg(verus_keep_ghost)]
pub mod paths_calm;
#[cfg(verus_keep_ghost)]
pub mod paths_fated;
#[cfg(verus_keep_ghost)]
pub mod paths_walk;
#[cfg(verus_keep_ghost)]
pub mod paths_win;
#[cfg(verus_keep_ghost)]
pub mod counted;
#[cfg(verus_keep_ghost)]
pub mod paths_resp;
#[cfg(verus_keep_ghost)]
pub mod paths_agree;
#[cfg(verus_keep_ghost)]
pub mod paths_view;
#[cfg(verus_keep_ghost)]
pub mod paths_packet;
#[cfg(verus_keep_ghost)]
pub mod paths_unit;
#[cfg(verus_keep_ghost)]
pub mod paths_pto;
#[cfg(verus_keep_ghost)]
pub mod paths_lasting;
#[cfg(verus_keep_ghost)]
pub mod paths_lasts;
#[cfg(verus_keep_ghost)]
pub mod paths_valid;
#[cfg(verus_keep_ghost)]
#[cfg(verus_keep_ghost)]
pub mod paths_counted;
#[cfg(verus_keep_ghost)]
pub mod paths_heard;
#[cfg(verus_keep_ghost)]
pub mod paths_cases;
#[cfg(verus_keep_ghost)]
pub mod paths_fresh;
#[cfg(verus_keep_ghost)]
pub mod paths_pumped;
#[cfg(verus_keep_ghost)]
pub mod sent_persisted;
#[cfg(verus_keep_ghost)]
pub mod home_end;
#[cfg(verus_keep_ghost)]
pub mod ending_home;
#[cfg(verus_keep_ghost)]
pub mod cut_left;
#[cfg(verus_keep_ghost)]
pub mod ending_heard;
#[cfg(verus_keep_ghost)]
pub mod rooms;
#[cfg(verus_keep_ghost)]
pub mod home_fits;
#[cfg(verus_keep_ghost)]
pub mod fits_run;
#[cfg(verus_keep_ghost)]
pub mod hushed;
#[cfg(verus_keep_ghost)]
pub mod cut_let;
#[cfg(verus_keep_ghost)]
pub mod stay_sent;
#[cfg(verus_keep_ghost)]
pub mod home_fired;
#[cfg(verus_keep_ghost)]
pub mod probe_owed;
#[cfg(verus_keep_ghost)]
pub mod probe_at;
#[cfg(verus_keep_ghost)]
pub mod home_lasting;
#[cfg(verus_keep_ghost)]
pub mod home_lots;
#[cfg(verus_keep_ghost)]
pub mod home_timed;
#[cfg(verus_keep_ghost)]
pub mod home_judged;
#[cfg(verus_keep_ghost)]
pub mod home_look;
pub mod order;
#[cfg(verus_keep_ghost)]
pub mod home_excepted;
#[cfg(verus_keep_ghost)]
pub mod home_told;
#[cfg(verus_keep_ghost)]
pub mod home_judged_life;
#[cfg(verus_keep_ghost)]
pub mod linked_all;
#[cfg(verus_keep_ghost)]
pub mod home_room;
#[cfg(verus_keep_ghost)]
pub mod home_full;
#[cfg(verus_keep_ghost)]
pub mod burst_run;
#[cfg(verus_keep_ghost)]
pub mod home_used;
#[cfg(verus_keep_ghost)]
pub mod home_ack;
#[cfg(verus_keep_ghost)]
pub mod home_log;
#[cfg(verus_keep_ghost)]
pub mod home_tidy;
#[cfg(verus_keep_ghost)]
pub mod home_run;
#[cfg(verus_keep_ghost)]
pub mod home_unit;
#[cfg(verus_keep_ghost)]
pub mod home_rtt;
#[cfg(verus_keep_ghost)]
pub mod when_came;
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
pub mod home_owed;
#[cfg(verus_keep_ghost)]
pub mod table_at;
#[cfg(verus_keep_ghost)]
pub mod tabled;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod stuck_acts;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod done_stuck;
#[cfg(verus_keep_ghost)]
pub mod tabled_chain;
#[cfg(verus_keep_ghost)]
pub mod tabled_end;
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
pub mod home_first;
#[cfg(verus_keep_ghost)]
pub mod home_first_wake;
#[cfg(verus_keep_ghost)]
pub mod home_crypto;
#[cfg(verus_keep_ghost)]
pub mod home_over;
#[cfg(verus_keep_ghost)]
pub mod home_replies;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod never_out;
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
pub mod gone_fed;
#[cfg(verus_keep_ghost)]
pub mod gone_first;
#[cfg(verus_keep_ghost)]
pub mod gone_halt;
#[cfg(verus_keep_ghost)]
pub mod gone_stopped;
#[cfg(verus_keep_ghost)]
pub mod gone_probed;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod gone_fits;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod gone_probed_room;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod gone_past;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod gone_brought;
#[cfg(verus_keep_ghost)]
pub mod gone_lead;
#[cfg(verus_keep_ghost)]
pub mod gone_spaced;
#[cfg(verus_keep_ghost)]
pub mod gone_exact;
#[cfg(verus_keep_ghost)]
mod gone_wake;
#[cfg(verus_keep_ghost)]
pub mod uses_wake;
#[cfg(verus_keep_ghost)]
pub mod gone_home;
#[cfg(verus_keep_ghost)]
pub mod gone_paths;
#[cfg(verus_keep_ghost)]
pub mod gone_paths_took;
#[cfg(verus_keep_ghost)]
pub mod road_upto;
#[cfg(verus_keep_ghost)]
pub mod road_held;
#[cfg(verus_keep_ghost)]
pub mod road_dgram;
#[cfg(verus_keep_ghost)]
pub mod road_units;
#[cfg(verus_keep_ghost)]
pub mod road_joined;
#[cfg(verus_keep_ghost)]
pub mod road_late;
#[cfg(verus_keep_ghost)]
pub mod rtts_step;
#[cfg(verus_keep_ghost)]
pub mod paths_join;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod calm_road;
// No validation on a path is over when the connection sends (rows mm-late-answer, mm-rec-paths).
pub mod served_paths;
#[cfg(verus_keep_ghost)]
pub mod served_run;
// `master::waits_until` against the connection's `conn_chal_pto`, at a view (row mm-rec-paths).
#[cfg(verus_keep_ghost)]
pub mod chal_wait;
#[cfg(verus_keep_ghost)]
pub mod chal_answered;
#[cfg(verus_keep_ghost)]
pub mod chal_sends;
#[cfg(verus_keep_ghost)]
pub mod chal_live_run;
#[cfg(verus_keep_ghost)]
pub mod chal_due;
#[cfg(verus_keep_ghost)]
pub mod chal_dgram;
#[cfg(verus_keep_ghost)]
pub mod chal_kept;
#[cfg(verus_keep_ghost)]
pub mod chal_live;
#[cfg(verus_keep_ghost)]
pub mod chal_time;
#[cfg(verus_keep_ghost)]
pub mod chal_poll;
#[cfg(verus_keep_ghost)]
pub mod chal_run;
#[cfg(verus_keep_ghost)]
pub mod chal_still;
#[cfg(verus_keep_ghost)]
pub mod chal_unit;
#[cfg(verus_keep_ghost)]
pub mod chal_went;
#[cfg(verus_keep_ghost)]
pub mod gone_kept;
#[cfg(verus_keep_ghost)]
pub mod gone_late;
#[cfg(verus_keep_ghost)]
pub mod gone_latest;
#[cfg(verus_keep_ghost)]
pub mod flown;
#[cfg(verus_keep_ghost)]
pub mod gone_lift;
#[cfg(verus_keep_ghost)]
pub mod gone_tied;
#[cfg(verus_keep_ghost)]
pub mod gone_told;
#[cfg(verus_keep_ghost)]
pub mod gone_took;
#[cfg(verus_keep_ghost)]
pub mod born_rtt;
#[cfg(verus_keep_ghost)]
pub mod born_shut;
#[cfg(verus_keep_ghost)]
pub mod gone_closed;
#[cfg(verus_keep_ghost)]
pub mod gone_stop;
#[cfg(verus_keep_ghost)]
pub mod gone_app;
#[cfg(verus_keep_ghost)]
pub mod gone_aead;
#[cfg(verus_keep_ghost)]
pub mod gone_still;
#[cfg(verus_keep_ghost)]
pub mod gone_tls;
#[cfg(verus_keep_ghost)]
pub mod gone_tls_born;
#[cfg(verus_keep_ghost)]
pub mod mad_heard;
#[cfg(verus_keep_ghost)]
pub mod gone_tls_lone;
#[cfg(verus_keep_ghost)]
pub mod gone_lone;
#[cfg(verus_keep_ghost)]
pub mod gone_spread;
#[cfg(verus_keep_ghost)]
pub mod gone_idle;
#[cfg(verus_keep_ghost)]
pub mod gone_unasked;
/// "Numbers used up", of a state dropped: a connection that its numbers closed had acts that `master::spent` says so of.
#[cfg(verus_keep_ghost)]
pub mod gone_pn;
#[cfg(verus_keep_ghost)]
pub mod quits_told;
#[cfg(verus_keep_ghost)]
pub mod gone_waited;
#[cfg(verus_keep_ghost)]
pub mod gone_moved;
// `Gone` of a client that moved: the timer's, the stop's and our close's arms
#[cfg(verus_keep_ghost)]
pub mod gone_road;
// no late move to an address never validated (`gone_closed::stays` of a held close)
#[cfg(verus_keep_ghost)]
pub mod stays_unproved;
#[cfg(verus_keep_ghost)]
pub mod open_until;
#[cfg(verus_keep_ghost)]
pub mod slept;
#[cfg(verus_keep_ghost)]
pub mod live_rx;
#[cfg(verus_keep_ghost)]
pub mod keys_live;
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
pub mod rest_credit;
#[cfg(verus_keep_ghost)]
pub mod still;
#[cfg(verus_keep_ghost)]
pub mod shut_silent;
#[cfg(verus_keep_ghost)]
pub mod uses_rest;
#[cfg(verus_keep_ghost)]
pub mod uses_close;
#[cfg(verus_keep_ghost)]
pub mod uses_held;
#[cfg(verus_keep_ghost)]
pub mod gone_free;
#[cfg(verus_keep_ghost)]
pub mod gone_left;
#[cfg(verus_keep_ghost)]
mod uses_initial;
#[cfg(verus_keep_ghost)]
mod ended_arms;
#[cfg(verus_keep_ghost)]
mod ended_h3;
#[cfg(verus_keep_ghost)]
mod uses_ended;
#[cfg(verus_keep_ghost)]
mod uses_took;
#[cfg(verus_keep_ghost)]
mod uses_tls;
#[cfg(verus_keep_ghost)]
mod then_rtt;
#[cfg(verus_keep_ghost)]
mod took_path;
#[cfg(verus_keep_ghost)]
mod took_run;
#[cfg(verus_keep_ghost)]
mod took_over;
#[cfg(verus_keep_ghost)]
mod took_read;
#[cfg(verus_keep_ghost)]
mod uses_silent;
#[cfg(verus_keep_ghost)]
mod took_case;
#[cfg(verus_keep_ghost)]
mod uses_drain;
#[cfg(verus_keep_ghost)]
mod drain_read;
#[cfg(verus_keep_ghost)]
mod ended_took;
#[cfg(verus_keep_ghost)]
pub mod pto_one;
#[cfg(verus_keep_ghost)]
pub mod uses_hs;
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
pub mod gen_held;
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
pub mod refusal;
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
pub mod heard_again;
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
pub mod later;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod later_room;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod early_home;
#[cfg(verus_keep_ghost)]
pub mod first_out;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod first_met;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod second_pass;
#[cfg(verus_keep_ghost)]
pub mod second_out;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod tokens_here;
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
pub mod own_reset;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod over_why;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod moved_over;
#[cfg(verus_keep_ghost)]
pub mod shut_ticks;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod opened_from;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod room_told;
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
#[cfg(verus_keep_ghost)]
pub mod refused_live;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod refused_when;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod blind_timely;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod close_said;
#[cfg(verus_keep_ghost)]
pub mod rested;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod client_reset;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod reset_drain;
pub mod goaway;
pub mod resets;
pub mod said;
pub mod server;
pub mod settled;
pub mod share;
pub mod sockaddr;
pub mod sys;
pub mod turns;
pub mod timers;
pub mod taken;
pub mod theorem;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod told_token;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod told_clean;
pub mod issued;
pub mod units;
pub mod units_g;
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
#[cfg(verus_keep_ghost)]
pub mod pathed_probe;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod roads;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod redue;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod new_ids;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod marks;
#[cfg(verus_keep_ghost)]
pub mod id_quiet;
#[cfg(verus_keep_ghost)]
pub mod moved_ids;
#[cfg(verus_keep_ghost)]
pub mod unreplied;
pub mod woven;
pub mod worn;
pub mod wrote;

use quic::route::MAX_CONNS;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api::qs_told;
use vstd::prelude::*;

verus! {

/// How long a stopping server serves the connections it has, in µs, before it ends them: under the ten seconds container
/// runtimes wait between SIGTERM and SIGKILL.
pub const DRAIN: u64 = 5_000_000;

/// Where a run is: serving; stopping, with slots below `c` told; waiting for its connections to end; at the deadline
/// `until`, with slots below `c` ended.
pub enum Phase {
    Serve,
    Tell { c: u64, until: u64 },
    Drain { until: u64 },
    End { c: u64 },
}

/// The stop's steps on the server so far (`fair::asides`): the stop itself and one on each slot, twice.
pub open spec fn phase_asides(p: Phase) -> nat {
    match p {
        Phase::Serve => 0,
        Phase::Tell { c, .. } => 1 + c as nat,
        Phase::Drain { .. } => 1 + MAX_CONNS as nat,
        Phase::End { c } => 1 + MAX_CONNS as nat + c as nat,
    }
}

/// What the phase says of the server.
pub open spec fn phase_ok(s: theorem::SpecServer, p: Phase) -> bool {
    match p {
        Phase::Serve => true,
        Phase::Tell { c, .. } => c <= MAX_CONNS && s.stop && told_below(s, c),
        Phase::Drain { .. } => s.stop && told_below(s, MAX_CONNS as u64),
        Phase::End { c } => c <= MAX_CONNS && s.stop && told_below(s, MAX_CONNS as u64) && ended_below(s, c),
    }
}

pub open spec fn told_below(s: theorem::SpecServer, c: u64) -> bool {
    forall|d: ConnId| d < c && #[trigger] s.slots.contains_key(d) ==> qs_told(s.slots[d].q)
}

pub open spec fn ended_below(s: theorem::SpecServer, c: u64) -> bool {
    forall|d: ConnId| d < c && #[trigger] s.slots.contains_key(d) ==> !theorem::conn_open(s.slots[d].q)
}

/// A turn keeps what the stop has come to.
proof fn lemma_phase_kept(a: theorem::SpecServer, b: theorem::SpecServer, p: Phase)
    requires
        phase_ok(a, p),
        theorem::told_kept(a, b),
    ensures
        phase_ok(b, p),
{
    reveal(theorem::told_kept);
}

/// The stop's step on slot `c` (`Server::part`) takes the phase one slot on.
#[verifier::spinoff_prover]
proof fn lemma_phase_part(a: theorem::SpecServer, b: theorem::SpecServer, c: u64, until: u64, end: bool)
    requires
        c < MAX_CONNS,
        phase_ok(a, if end { Phase::End { c } } else { Phase::Tell { c, until } }),
        theorem::told_kept(a, b) && b.stop,
        b.slots.contains_key(c) ==> qs_told(b.slots[c].q) && (end ==> !theorem::conn_open(b.slots[c].q)),
    ensures
        phase_ok(b, if end { Phase::End { c: (c + 1) as u64 } } else { Phase::Tell { c: (c + 1) as u64, until } }),
{
    reveal(theorem::told_kept);
}

/// After a turn no two asides are in a row, nor will be after one more.
proof fn lemma_turn_apart(r0: fair::Run, r1: fair::Run, due: bool)
    requires
        fair::run_step(r0, r1, due),
        fair::asides_apart(r0.ts),
    ensures
        fair::asides_apart(r1.ts),
        forall|r2: fair::Run| #[trigger] fair::run_aside(r1, r2) ==> fair::asides_apart(r2.ts),
{
    fair::lemma_asides_apart(r0, r1, r1, due);
    assert forall|r2: fair::Run| #[trigger] fair::run_aside(r1, r2) implies fair::asides_apart(r2.ts) by {
        fair::lemma_asides_apart(r0, r1, r2, due);
    }
}

/// The server's loop, verified (§5.2): a turn, then one step of the stop once the operator asked for it. Every client is
/// told (RFC 9114 §5.2), what it asked before that is served until `DRAIN` has passed, the connections left are ended with
/// H3_NO_ERROR, and the run ends: earlier when no connection is left. The caller closes the socket, so nothing answers
/// late packets and the closing states need not be waited out (RFC 9000 §10.2). A crate-root fn: E9 allows
/// `exec_allows_no_decreases_clause` on `shell::run` alone (ctmir::e9::attrs_ok).
#[verifier::exec_allows_no_decreases_clause]
pub fn run<'a, U: units::Units<'a>, I: io::Io>(s0: server::Server<'a, U>, io: &mut I) -> (r: server::Server<'a, U>)
    ensures
        io::kept(*old(io), *final(io)),
        r.cfg_spec() == s0.cfg_spec(),
        // the history lists every datagram that went through `io`, in order
        server::carried(s0, *old(io)) ==> server::carried(r, *final(io)),
        theorem::all_ended(r.view()),
        // the operator asked for the end
        final(io).asked(),
        theorem::server_ok(r.hist(), r.cfg_spec()),
        // clause E6 over every turn since boot, the stop's asides among them
        fair::run_at(r.sched(), r.view(), r.next_spec()),
        fair::sched_real(r.sched(), r.view()),
        fair::backlog_served(r.sched()),
        // clause E5: a connection that has ended is dropped
        dropped::ended_dropped(r.sched()),
        fair::socket_asked(r.sched()),
        fair::asides_apart(s0.sched().ts) ==> fair::asides_apart(r.sched().ts),
        fair::asides(s0.sched().ts) == 0 ==> fair::asides_few(r.sched().ts),
        // its schedule is the one of its account
        fair::woven(r.sched(), r.story().run, r.story().units),
        story::accounted_by(r.hist(), r.cfg_spec(), r.story()) && r.story().run.last() == r.view(),
        // the master statement of all it did since it booted, but for what `assembly::unproved` names
        fair::asides(s0.sched().ts) == 0 && assembly::unproved(r.sched(), r.hist(), r.cfg_spec(), r.story()) ==> master::master(
            r.hist(),
            r.cfg_spec(),
            r.story().whole(),
            r.res(),
        ),
{
    let mut s = s0;
    let mut p = Phase::Serve;
    loop
        invariant
            phase_ok(s.view(), p),
            io::kept(*old(io), *io),
            p is Serve || io.asked(),
            s.cfg_spec() == s0.cfg_spec(),
            server::carried(s0, *old(io)) ==> server::carried(s, *io),
            fair::asides_apart(s0.sched().ts) ==> fair::asides_apart(s.sched().ts),
            fair::asides(s.sched().ts) <= fair::asides(s0.sched().ts) + phase_asides(p),
    {
        let ghost v0 = s.view();
        let ghost r0 = s.sched();
        s = server::Server::turn(s, io);
        let ghost r1 = s.sched();
        proof {
            lemma_phase_kept(v0, s.view(), p);
            fair::lemma_asides_push(r0, r1, units::timer_due(v0, s.now_spec()));
            if fair::asides_apart(s0.sched().ts) {
                lemma_turn_apart(r0, r1, units::timer_due(v0, s.now_spec()));
            }
        }
        let ghost v1 = s.view();
        p = match p {
            Phase::Serve => if io.stopped() {
                let now = s.now();
                let until = if now < u64::MAX - DRAIN {
                    now + DRAIN
                } else {
                    now
                };
                s = server::Server::stop(s);
                proof {
                    fair::lemma_asides_push(r1, s.sched(), false);
                }
                io.wake_by(0);
                Phase::Tell { c: 0, until }
            } else {
                Phase::Serve
            },
            Phase::Tell { c, until } => if c < MAX_CONNS as u64 {
                s = server::Server::part(s, c, false, io);
                proof {
                    lemma_phase_part(v1, s.view(), c, until, false);
                    fair::lemma_asides_push(r1, s.sched(), false);
                }
                Phase::Tell { c: c + 1, until }
            } else if s.is_empty() {
                s.one_run();
                return s;
            } else {
                io.wake_by(until);
                Phase::Drain { until }
            },
            Phase::Drain { until } => if s.is_empty() {
                s.one_run();
                return s;
            } else if s.now() >= until {
                io.wake_by(0);
                Phase::End { c: 0 }
            } else {
                Phase::Drain { until }
            },
            Phase::End { c } => if c < MAX_CONNS as u64 {
                s = server::Server::part(s, c, true, io);
                proof {
                    lemma_phase_part(v1, s.view(), c, 0, true);
                    fair::lemma_asides_push(r1, s.sched(), false);
                }
                Phase::End { c: c + 1 }
            } else {
                s.one_run();
                return s;
            },
        };
    }
}

} // verus!
