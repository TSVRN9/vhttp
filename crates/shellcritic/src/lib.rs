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
use shellmodel::asked_from;
use shellmodel::assembly;
use shellmodel::came;
#[cfg(verus_keep_ghost)]
use shellmodel::client_reset;
use shellmodel::compose;
use shellmodel::draws;
use shellmodel::dropped;
#[cfg(verus_keep_ghost)]
use shellmodel::early_home;
use shellmodel::exact;
#[cfg(verus_keep_ghost)]
use shellmodel::excused;
#[cfg(verus_keep_ghost)]
use shellmodel::excused_run;
use shellmodel::fair;
use shellmodel::fed;
#[cfg(verus_keep_ghost)]
use shellmodel::first_met;
#[cfg(verus_keep_ghost)]
use shellmodel::first_out;
#[cfg(verus_keep_ghost)]
use shellmodel::gone_first;
#[cfg(verus_keep_ghost)]
use shellmodel::gone_waited;
use shellmodel::h3_run;
use shellmodel::h3_told;
use shellmodel::handler;
use shellmodel::heard;
use shellmodel::heard_fold;
#[cfg(verus_keep_ghost)]
use shellmodel::heard_out;
use shellmodel::heard_step;
#[cfg(verus_keep_ghost)]
use shellmodel::home;
use shellmodel::io;
use shellmodel::lives;
use shellmodel::master;
use shellmodel::master_proof;
use shellmodel::mem_ask;
#[cfg(verus_keep_ghost)]
use shellmodel::met_run;
#[cfg(verus_keep_ghost)]
use shellmodel::no_reply_lost;
#[cfg(verus_keep_ghost)]
use shellmodel::opens_here;
use shellmodel::outs;
use shellmodel::owed;
#[cfg(verus_keep_ghost)]
use shellmodel::packets_left;
use shellmodel::parted;
use shellmodel::pathed;
use shellmodel::ran;
#[cfg(verus_keep_ghost)]
use shellmodel::reason_ids;
#[cfg(verus_keep_ghost)]
use shellmodel::received;
use shellmodel::recovered;
use shellmodel::recs;
use shellmodel::requests;
#[cfg(verus_keep_ghost)]
use shellmodel::reset_out;
#[cfg(verus_keep_ghost)]
use shellmodel::rested;
#[cfg(verus_keep_ghost)]
use shellmodel::roads;
use shellmodel::sealed;
#[cfg(verus_keep_ghost)]
use shellmodel::second_out;
use shellmodel::settled;
use shellmodel::spent;
use shellmodel::story;
use shellmodel::strip;
use shellmodel::theorem;
use shellmodel::tp_ids;
use shellmodel::units;
#[cfg(verus_keep_ghost)]
use shellmodel::used;
#[cfg(verus_keep_ghost)]
use shellmodel::waited_lives;
use shellmodel::wake;
#[cfg(verus_keep_ghost)]
use shellmodel::whys;
use shellmodel::woven;
use shellmodel::wrote;
