//! `ConnApi::count_record`'s step relation. Written by hand: `conn_step.rs` is generated (tools/sc_conn_view.py).
use vstd::prelude::*;
use super::conn_view::*;
use super::conn_step::*;
#[allow(unused_imports)]
use super::conn_vocab::*;
#[allow(unused_imports)]
use super::conn_paths::*;
#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use super::conn_vocab::{v_complete_close_ok, v_count_ch, v_crypto_drained, v_crypto_held_ok, v_crypto_read_bytes, v_crypto_read_len, v_drained_kept, v_n_path_frames, v_same_dcid, v_transmit_ok};
#[allow(unused_imports)]
use crate::conn::*;
#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::conn::{ack_tells, acked_done, acked_largest, acked_ret, acks_left, acks_told, answered_in, c_dgfix, c_dgram, c_disc, c_disc_one, c_dsome, c_frame, c_frames, c_gate, c_home, c_issue_cids, c_new_cid, c_one_rtt_retire, c_owed, c_path_walk, c_pdrop, c_plain, c_plains, c_record, c_retire_cid, c_rs_ack, c_rs_fixed, c_rs_loss, c_rs_range, c_rs_ranges, c_rw_active, c_rw_path, c_rw_stale, c_unit, came, came_in, carries_also, carries_path_frame, chal_same, challenges_in, covers, crypto_chunks, crypto_frame_is, ctx_due, data_views, done_kept, done_moved, done_polled, done_rec, done_rec_to, done_report, done_sent, frame_drawn, frame_from, frame_in_datagram, frames_drawn, has_ack, has_eliciting_initial, ids_report, in_tail, initial_padded, known_path, later, mtu_failed_frames, no_close, one_if, one_rtt_last, only_acks, only_close, out_unanswered, owed_cap, packet_drawn, packet_refused, packets_pns, path_expanded, path_took, paths_took, plain_frames, pn_end, pns_built, pns_ok, polled_placed, polled_streams, pos_lt, pto_max, reason_cap, rec_ack_after, rec_ack_chain, rec_ack_step, rec_acked_batches, rec_gives, rec_left, rec_retires, recv_counted, removes_before_adds, responses_from, rets_acked, rx_burst_step, rx_ev_pos, rx_ev_recorded, rx_evs_in_order, rx_frame, rx_frame_has, rx_frames_len, rx_paths_ok, rx_rec_chain, rx_rec_complete, rx_rec_ev_ok, rx_rec_steps, spin_for, taken_crypto, taken_frames, tokens_changed, tokens_covered, took_hs, took_pn};
#[allow(unused_imports)]
use crate::mem::exact_copy;
#[allow(unused_imports)]
use crate::ack::*;
#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use crate::ask::{m_cid, node_bytes, slot_bytes};
#[allow(unused_imports)]
use crate::ack_track::*;
#[allow(unused_imports)]
use crate::cid::*;
#[allow(unused_imports)]
use crate::codes::*;
#[allow(unused_imports)]
use byteq::capvec::CapVec;
#[allow(unused_imports)]
use byteq::budget::{tick, Budget};
#[allow(unused_imports)]
use byteq::queue::MAX_QUEUE;
#[allow(unused_imports)]
use crate::crypto_stream::*;
#[allow(unused_imports)]
use crate::crypto_count::*;
#[allow(unused_imports)]
use crate::datagram::*;
#[allow(unused_imports)]
use crate::frame::*;
#[allow(unused_imports)]
use crate::handshake::*;
#[allow(unused_imports)]
use crate::lifecycle::*;
#[allow(unused_imports)]
use crate::path::*;
#[allow(unused_imports)]
use crate::payload::*;
#[allow(unused_imports)]
use crate::pn::*;
#[allow(unused_imports)]
use crate::recovery::*;
#[allow(unused_imports)]
use crate::recovery::spaces::RecSpaces;
#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api_spec::acks::{frames_retire, frames_timed, packet_says, retires_other, told_same};
#[allow(unused_imports)]
use crate::api_spec::crypto_log::*;
#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use crate::api_spec::ld_run::lemma_grew_refl;
#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_crypt::{conn_crypt, crypt, lemma_crypt_ack, lemma_crypt_did, lemma_crypt_none, lemma_crypt_on, lemma_crypt_ran, lemma_crypt_step, lemma_crypt_took, lemma_rec_piece, lemma_report_took, piece_heard, rec_heard};
#[allow(unused_imports)]
use crate::api_spec::evict::*;
#[allow(unused_imports)]
use crate::recv_stream::*;
#[allow(unused_imports)]
use crate::route::*;
#[allow(unused_imports)]
use crate::send_stream::*;
#[allow(unused_imports)]
use crate::sent::*;
#[allow(unused_imports)]
use crate::streams::*;
#[allow(unused_imports)]
use crate::idq::IDQ_CAP;
#[allow(unused_imports)]
use crate::ring::*;
#[allow(unused_imports)]
use crate::tp::*;
#[allow(unused_imports)]
use crate::amp::*;
#[allow(unused_imports)]
use wire::varint::*;
#[allow(unused_imports)]
use crate::datagram::SpecPlain;

verus! {

/// `count_record`: one record of loss recovery's queue, and nothing of what was received. `conn_step_backlog_step` less the
/// progress of the stream delivery and the teardown, and the clock's turn; it queues no event.
pub open spec fn conn_step_counted(old: SpecConn, new: SpecConn) -> bool {
    &&& new.v_crypto_td_total() <= old.v_crypto_td_total()
    &&& new.v_crypto_kept(old)
    &&& v_drained_kept(new, old)
    &&& new.v_out_log() == old.v_out_log()
    &&& new.v_phase_spec() == old.v_phase_spec()
    &&& new.v_close_spec() == old.v_close_spec() && new.v_closes() == old.v_closes()
    &&& forall|k: PacketKind| #[trigger] new.v_crypto_end_spec(k) == old.v_crypto_end_spec(k)
    &&& forall|k: PacketKind| #[trigger] new.v_crypto_held(k) == old.v_crypto_held(k)
    &&& forall|k: PacketKind| #[trigger] new.v_crypto_contiguous_spec(k) == old.v_crypto_contiguous_spec(k)
    &&& forall|k: PacketKind| #[trigger] new.v_crypto_base_spec(k) == old.v_crypto_base_spec(k)
    &&& forall|k: PacketKind, p: nat| #[trigger] new.v_crypto_received(k, p) == old.v_crypto_received(k, p)
    &&& forall|k: PacketKind| #[trigger] new.v_live(k) == old.v_live(k)
    &&& new.v_peer_tp_known_spec() == old.v_peer_tp_known_spec()
    &&& new.v_peer_ids().zero_len_spec() == old.v_peer_ids().zero_len_spec()
    &&& new.v_rx_measure() <= old.v_rx_measure()
    &&& new.streams.events == old.streams.events
    &&& (new.streams.streams is Some) == (old.streams.streams is Some)
    // RFC 9002 §6.2: a record processed arms no timer, and leaves the probe timeout.
    &&& forall|t: u64| #[trigger] old.v_timers_later(t) ==> new.v_timers_later(t)
    &&& new.v_pto_spec() == old.v_pto_spec()
    // RFC 9000 §13.3: the record's report, as `conn_step_backlog_step` has it.
    &&& done_kept(old.v_done_state(), new.v_done_state())
    &&& old.rs matches Some(v) ==> new.v_done_state() == done_report(old.v_done_state(), crate::api::recovery::pump_report(v))
    &&& old.rs matches Some(v) ==> ids_report(old.v_peer_ids(), old.v_local_ids(), crate::api::recovery::pump_report(v), new.v_peer_ids(), new.v_local_ids())
    &&& frame_backlog_step(old, new)
    &&& new.now == old.now
    &&& conn_peer_step(old, new)
    &&& conn_hist_step(old, new, ISet::empty(), None)
    &&& conn_turn(old, new)
    &&& conn_judged(old, new)
    &&& conn_told_report(old, new)
    // The recovery's weight never rises, and falls while its queue has work.
    &&& v_rec_measure(new) <= v_rec_measure(old)
    &&& v_has_records(old) ==> v_rec_measure(new) < v_rec_measure(old)
    &&& (new.rs is Some) == (old.rs is Some)
    &&& crate::api_spec::ld_run::ld_quiet(old.ld, new.ld)
    &&& conn_ld_pumped(old, new)
    // RFC 9000 §5.1.1: no ID is issued and no redraw dropped.
    &&& crate::api_spec::conn_paths::v_armed_kept(old, new)
    &&& conn_rx_ended(old, new)
    &&& crypto_step(old, new)
}

} // verus!
