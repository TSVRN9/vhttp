//! The critic of the server's statement (`critic`, `second_pass`), a crate of its own: nothing depends on it, so a change of a proof
//! elsewhere leaves it as it was, and a change here re-verifies only it.
#![cfg_attr(not(verus_keep_ghost), feature(register_tool))]
#![register_tool(ct)]
#![allow(unused_imports)]
pub mod critic;
/// Proof only.
#[cfg(verus_keep_ghost)]
pub mod second_pass;

#[cfg(verus_keep_ghost)]
use shell::asked_from;
use shell::assembly;
use shell::came;
#[cfg(verus_keep_ghost)]
use shell::client_reset;
use shell::compose;
use shell::draws;
use shell::dropped;
#[cfg(verus_keep_ghost)]
use shell::early_home;
use shell::exact;
#[cfg(verus_keep_ghost)]
use shell::excused;
#[cfg(verus_keep_ghost)]
use shell::excused_run;
use shell::fair;
use shell::fed;
#[cfg(verus_keep_ghost)]
use shell::first_met;
#[cfg(verus_keep_ghost)]
use shell::first_out;
#[cfg(verus_keep_ghost)]
use shell::gone_first;
#[cfg(verus_keep_ghost)]
use shell::gone_waited;
use shell::h3_run;
use shell::h3_told;
use shell::handler;
use shell::heard;
use shell::heard_fold;
#[cfg(verus_keep_ghost)]
use shell::heard_out;
use shell::heard_step;
#[cfg(verus_keep_ghost)]
use shell::home;
use shell::io;
use shell::lives;
use shell::master;
use shell::master_proof;
use shell::mem_ask;
#[cfg(verus_keep_ghost)]
use shell::met_run;
#[cfg(verus_keep_ghost)]
use shell::no_reply_lost;
#[cfg(verus_keep_ghost)]
use shell::opens_here;
use shell::outs;
use shell::owed;
#[cfg(verus_keep_ghost)]
use shell::packets_left;
use shell::parted;
use shell::pathed;
use shell::ran;
#[cfg(verus_keep_ghost)]
use shell::reason_ids;
#[cfg(verus_keep_ghost)]
use shell::received;
use shell::recovered;
use shell::recs;
use shell::requests;
#[cfg(verus_keep_ghost)]
use shell::reset_out;
#[cfg(verus_keep_ghost)]
use shell::rested;
#[cfg(verus_keep_ghost)]
use shell::roads;
use shell::sealed;
#[cfg(verus_keep_ghost)]
use shell::second_out;
use shell::settled;
use shell::spent;
use shell::story;
use shell::strip;
use shell::theorem;
use shell::tp_ids;
use shell::units;
#[cfg(verus_keep_ghost)]
use shell::used;
#[cfg(verus_keep_ghost)]
use shell::waited_lives;
use shell::wake;
#[cfg(verus_keep_ghost)]
use shell::whys;
use shell::woven;
use shell::wrote;
