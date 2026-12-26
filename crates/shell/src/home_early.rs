//! The handshake not complete, and a Handshake packet of the client's here: its address is validated (RFC 9000 §8.1), so nothing but the
//! congestion window holds the server back. At a wait it owes no probe then (`lemma_hs_probe_spent`; RFC 9002 §6.2.4).
#![allow(unused_imports)]
use tls::flight::{Level, SpecTlsEvent};
#[cfg(verus_keep_ghost)]
use tls::server::spec_on_crypto;
use vstd::prelude::*;

use crate::acked_run::lemma_acks_count;
use crate::exact::*;
use crate::fated::*;
use crate::heard::*;
use crate::came::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::outs::*;
use crate::wrote::*;
use crate::home::*;
use crate::home_ack::*;
use crate::home_log::*;
use crate::home_run::*;
use crate::home_unit::*;
use crate::decided::{agrees, all_judged, sent_by};
use crate::judged_run::*;
use crate::master::*;
use crate::recs::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use quic::api::recovery::AckTp;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{rtt_init, sp};
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::lemma_sents_grow;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_named::{acks, lemma_nameds_on, nameds};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_rtt::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{clamped, ld_ok, lemma_grew_refl, lemma_grew_trans, sents};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState, LdStep};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_after::*;
use quic::datagram::{PathId, SpecOutDatagram, SpecOutPacket, SpecPlain};
use quic::codes::KEY_UPDATE_ERROR;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::{acts_ok, got_from, got_ok, may_follow, may_take};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_ran::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_heard::{born_by, log_by};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_held::log_ext;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_tls::{answers, lemma_answered_at, ran_ok, tls_fold};
#[cfg(verus_keep_ghost)]
use quictls::qsg::went::*;
use quictls::glue::TlsCall;

#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::rec_at::rec_at;
use quic::route::{CidUpdate, ConnId, SpecRoute};
#[cfg(verus_keep_ghost)]
use quictls::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_heard::stashed;
use quic::h3s_event::AppEvent;
use quic::h3_server_api::SendError;
use quic::api_spec::conn_view::SpecConn;


use crate::home_rtt::*;
use crate::tally::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_gone::{given_up, lemma_calm_count, lemma_paired_count, paired, ptos, some_early, some_taken};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_last::timed;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::was_got;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_gone::{gone_by, gone_told, hs_got};

use quic::api::ld_timer::LdEnv;
use crate::amps::*;
use crate::credit::bare;
use crate::home_fired::*;
use crate::home_pto::{lemma_seen_all, lemma_view_in, seen_all};
use crate::home_probe::*;
use crate::home_tally::*;
use crate::numbers::{lemma_acts_nums, lemma_count_nums, lemma_log_nums};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::{answers as answers_to, backed};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::tr;
#[cfg(verus_keep_ghost)]
use quic::api_spec::road::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::{got_is, got_pkts};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_link::rx_pkts;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_credit::plain_frames;
#[cfg(verus_keep_ghost)]
use quictls::qsg::feds::rx_told;

use crate::decided::decided;
use crate::home_road::*;
use crate::home_used::*;
#[cfg(verus_keep_ghost)]
use crate::home_full::stands_met;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{bl_count, rec_has_backlog, rec_inv};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::ld_fit;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::{holds, lemma_flying_sent};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_thm::{in_order, lemma_flight};
#[cfg(verus_keep_ghost)]
use quic::rec_link::store_link;

use crate::acked_run::lemma_step_got;
use crate::home_fits::*;
use quic::sent::RecFrame;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_held::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_held::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::{carries, flying};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_thm::same_packet;
#[cfg(verus_keep_ghost)]
use quic::rec_frames::{desc_spec, descs};

use crate::home_held::*;
use crate::strip::*;

use crate::home_frames::*;
use quic::api_spec::conn_marks::*;
use quic::api_spec::ld_set::*;
use quic::rfc_cids::*;

use crate::cut_run::*;
use crate::h3_run::*;
#[cfg(verus_keep_ghost)]
use crate::outs::lives_told;
use crate::home_retires::lemma_out_kept;
use crate::resting::lemma_cut_home;
use crate::slept::*;
use crate::used::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_paths::tp_rest;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_rx::conn_rx_run;
#[cfg(verus_keep_ghost)]
use quic::h3s_credit::*;
#[cfg(verus_keep_ghost)]
use quic::rfc_close::{data_limit, got, stream_limit, used as counted_all};
#[cfg(verus_keep_ghost)]
use quic::streams::{chunks_in, frame_stream_id, rst_in};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_taken::{got_frames, streams_took_log};

use crate::home_streams::*;
use crate::home_retires::lemma_stays_kept;
#[cfg(verus_keep_ghost)]
use quic::h3s_sent::*;
#[cfg(verus_keep_ghost)]
use quic::h3_server_api::h3s_flush_due;
#[cfg(verus_keep_ghost)]
use quic::conn::sent_frames;
#[cfg(verus_keep_ghost)]
use quic::rfc_conn::log_frames;
#[cfg(verus_keep_ghost)]
use h3::conn::{ctrl_preamble, goaway_frames};
#[cfg(verus_keep_ghost)]
use h3::conn::spec_responses::response_wire;
use crate::owed::{known, lemma_life_on, lemma_slot_known, lemma_step_known};

use crate::home_sent::*;


use crate::home_road::*;
#[cfg(verus_keep_ghost)]
use quic::codes::AEAD_CONF_LIMIT;

verus! {

/// The slot's invariants, as the connection has them.
pub proof fn lemma_slot_hs(q: SpecQuicServer)
    requires
        crate::dropped::slot_sound(q),
        q.h3s.conn.v_phase_spec() is Open,
        hs_got(q.log),
        !(q.tls.hs.phase is Failed),
    ensures
        quic::api_spec::crypto_log::initial_ended(q.h3s.conn),
        quic::api_spec::crypto_log::spaces_kept(q.h3s.conn),
        q.h3s.conn.spaces.recv_h.received_pns() != Set::<u64>::empty(),
        q.h3s.conn.v_client_scid_spec().len() <= quic::codes::MAX_CID_LEN,
        q.h3s.conn.v_live(PacketKind::Handshake) == !(q.tls.hs.phase is Complete),
{
    lemma_slot_inv(q);
    reveal(crate::dropped::slot_sound);
    let c = q.h3s.conn;
    let pn = choose|pn: u64| #[trigger] was_got(q.log, PacketKind::Handshake, pn);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_recv(c, PacketKind::Handshake);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_live(c, PacketKind::Handshake);
    assert(c.v_recv(PacketKind::Handshake).received_pns().contains(pn)) by {
        reveal(quictls::api_spec::qs_link::taken_same);
    }
}

/// No alert stopped the TLS of a slot whose connection is open (RFC 9001 §4.8).
#[verifier::spinoff_prover]
proof fn lemma_not_failed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        !(run[k].slots[c].q.tls.hs.phase is Failed),
{
    hide(server_ok_run);
    crate::home_tally::lemma_tally_upto(h, cfg, led_of(run, units, k).0.ls, run, units, k);
    reveal(tally_at);
    reveal(tally_slot);
    reveal(gone_told);
}

/// The slot, by what the acts say: its log has a Handshake packet, and TLS is not done.
#[verifier::spinoff_prover]
pub proof fn lemma_view_early(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        !hs_complete(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
        discarded(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], PacketKind::Initial),
    ensures
        hs_got(run[k].slots[c].q.log),
        !(run[k].slots[c].q.tls.hs.phase is Complete) && !(run[k].slots[c].q.tls.hs.phase is Failed),
        !given_up(run[k].slots[c].q.h3s.conn.ld.now_state(), PacketKind::Handshake),
{
    hide(server_ok_run);
    let (w, q) = (led_of(run, units, k).0, run[k].slots[c].q);
    let j = w.who[c];
    let a = whole_of(run, units, k)[j];
    lemma_view_phase(h, cfg, ls, run, units, k, c, x);
    lemma_view_in(h, cfg, run, units, k);
    assert(run[k].slots.contains_key(c)) by {
        assert(w.who.dom().contains(c));
    }
    lemma_slot_known(h, cfg, run, units, k, c);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    assert(strip(a) == strip(w.ls[j].acts)) by {
        reveal(wholes);
    }
    assert(slot_told(run[k].hist, run[k].cfg, w.ls[j], q)) by {
        reveal(known);
    }
    crate::home_tally::lemma_hs_told(run[k].hist, run[k].cfg.chains, w.ls[j], q.log, a);
    lemma_home_tally(h, cfg, ls, run, units, k, c);
    assert(discarded(h, cfg, ls[j], a, PacketKind::Handshake) == given_up(q.h3s.conn.ld.now_state(), PacketKind::Handshake));
    assert(!(q.tls.hs.phase is Failed)) by {
        crate::home_early::lemma_not_failed(h, cfg, run, units, k, c);
    }
}

/// At a view whose slot has sent the probes it could.
#[verifier::spinoff_prover]
pub proof fn lemma_hs_probe_spent(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        slot_waits(run[k].slots[c].q),
        crate::dropped::slot_sound(run[k].slots[c].q),
        crate::slot_paths::slot_on_paths(run[k].slots[c]),
        under_way(
            h,
            cfg,
            ls[led_of(run, units, k).0.who[c]],
            whole_of(run, units, k)[led_of(run, units, k).0.who[c]],
            Duty::Probe(PacketKind::Handshake, 0),
        ),
    ensures
        !owes_probe(whole_of(run, units, k)[led_of(run, units, k).0.who[c]], PacketKind::Handshake),
{
    hide(server_ok_run);
    let (w, q) = (led_of(run, units, k).0, run[k].slots[c].q);
    let j = w.who[c];
    let a = whole_of(run, units, k)[j];
    let kd = PacketKind::Handshake;
    assert(quic::api_spec::p4d::conf_limit() == AEAD_CONF_LIMIT);
    if owes_probe(a, kd) {
        lemma_view_early(h, cfg, ls, run, units, k, c, x);
        lemma_slot_hs(q);
        lemma_got_road(h, cfg, ls, run, units, k, c, x);
        lemma_home_probe(h, cfg, run, units, k, c, kd);
        lemma_sent_count(h, cfg, run, units, k, c);
        lemma_hs_number_left(h, w.ls[j].acts, q);
        lemma_slot_inv(q);
        quic::api_spec::road::lemma_hs_probe_gone(q.h3s.conn);
    }
}

} // verus!
