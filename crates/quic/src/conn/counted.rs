//! The bridge for `count_record`. Written by hand: `bridge.rs` is generated (tools/sc_conn_view.py).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::*;
use crate::api_spec::conn_view::*;
use crate::api_spec::conn_vocab::*;
use crate::api_spec::conn_step::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_vocab::unfold::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api_spec::conn_vocab::{v_complete_close_ok, v_count_ch, v_crypto_drained, v_crypto_held_ok, v_crypto_read_bytes, v_crypto_read_len, v_drained_kept, v_n_path_frames, v_same_dcid, v_transmit_ok};


use super::bridge::*;
use crate::api_spec::conn_record::*;

verus! {

/// `count_record_b`'s ensures over the views is `conn_step_counted`.
pub(super) proof fn lemma_step_counted(old: Connection, new: Connection)
    requires
        new.crypto_td_total() == old.crypto_td_total(),
        new.crypto_kept(old),
        drained_kept(new, old),
        new.out_log() == old.out_log(),
        new.phase_spec() == old.phase_spec(),
        new.close_spec() == old.close_spec() && new.closes() == old.closes(),
        forall|k: PacketKind| #[trigger] new.crypto_end_spec(k) == old.crypto_end_spec(k),
        forall|k: PacketKind| #[trigger] new.crypto_held(k) == old.crypto_held(k),
        forall|k: PacketKind| #[trigger] new.crypto_contiguous_spec(k) == old.crypto_contiguous_spec(k),
        forall|k: PacketKind| #[trigger] new.crypto_base_spec(k) == old.crypto_base_spec(k),
        forall|k: PacketKind, p: nat| #[trigger] new.crypto_received(k, p) == old.crypto_received(k, p),
        forall|k: PacketKind| #[trigger] new.live(k) == old.live(k),
        new.peer_tp_known_spec() == old.peer_tp_known_spec(),
        new.peer_ids().zero_len_spec() == old.peer_ids().zero_len_spec(),
        new.rx_measure() <= old.rx_measure(),
        new.events == old.events,
        (new.view_spec().streams.streams is Some) == (old.view_spec().streams.streams is Some),
        forall|t: u64| #[trigger] old.view_spec().v_timers_later(t) ==> new.view_spec().v_timers_later(t),
        new.view_spec().v_pto_spec() == old.view_spec().v_pto_spec(),
        done_kept(old.done_state(), new.done_state()),
        old.rs_view() matches Some(v) ==> new.done_state() == done_report(old.done_state(), crate::api::recovery::pump_report(v)),
        old.rs_view() matches Some(v) ==> ids_report(old.peer_ids(), old.local_ids(), crate::api::recovery::pump_report(v), new.peer_ids(), new.local_ids()),
        frame_backlog_step(old.view_spec(), new.view_spec()),
        new.view_spec().now == old.view_spec().now,
        conn_peer_step(old.view_spec(), new.view_spec()),
        conn_hist_step(old.view_spec(), new.view_spec(), ISet::empty(), None),
        conn_turn(old.view_spec(), new.view_spec()),
        conn_judged(old.view_spec(), new.view_spec()),
        conn_told_report(old.view_spec(), new.view_spec()),
        new.rec_measure_spec() <= old.rec_measure_spec(),
        old.rec_pump_spec() ==> new.rec_measure_spec() < old.rec_measure_spec(),
        Connection::rs_kept(old, new),
        conn_ld_pumped(old.view_spec(), new.view_spec()),
        conn_rx_ended(old.view_spec(), new.view_spec()),
        crypto_step(old.view_spec(), new.view_spec()),
        crate::api_spec::conn_paths::v_armed_kept(old.view_spec(), new.view_spec()),
    ensures
        conn_step_counted(old.view_spec(), new.view_spec()),
{
    lemma_bridge_crypto_td_total();
    lemma_bridge_crypto_kept();
    lemma_bridge_drained_kept();
    lemma_bridge_out_log();
    lemma_bridge_phase_spec();
    lemma_bridge_close_spec();
    lemma_bridge_closes();
    lemma_bridge_crypto_end_spec();
    lemma_bridge_crypto_held();
    lemma_bridge_crypto_contiguous_spec();
    lemma_bridge_crypto_base_spec();
    lemma_bridge_crypto_received();
    lemma_bridge_live();
    lemma_bridge_peer_tp_known_spec();
    lemma_bridge_peer_ids();
    lemma_bridge_rx_measure();
    lemma_bridge_done_state();
    lemma_bridge_local_ids();
    old.lemma_rec_view();
    new.lemma_rec_view();
    old.lemma_has_records_view();
}

} // verus!
