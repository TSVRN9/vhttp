//! The frames of a life's acts, whole, are those its connection logged: received (`rx_log`) and sent (`out_log`).
#![allow(unused_imports)]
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
use quic::datagram::{PathId, SpecOutPacket, SpecPlain};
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
use crate::home_owed::*;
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

verus! {

proof fn lemma_amp_in(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, q: SpecQuicServer, m: Map<PathId, Addr>)
    requires
        amp_told(h, o, j, n, a, q, m),
    ensures
        crate::credit::bare(frames_in(h, a)) == quic::rfc_conn::frames_of(quic::rfc_conn::rx_of(q.h3s.conn.rx_log)),
{
    reveal(amp_told);
    quictls::api_spec::qs_credit::lemma_rx_plain(q.h3s.conn.rx_log);
}

proof fn lemma_amps_in(h: Seq<Ev>, s: SpecServer, w: World, c: ConnId)
    requires
        amps_told(h, s, w),
        w.who.contains_key(c),
    ensures
        crate::credit::bare(frames_in(h, w.ls[w.who[c]].acts)) == quic::rfc_conn::frames_of(quic::rfc_conn::rx_of(s.slots[c].q.h3s.conn.rx_log)),
{
    assert(crate::amps::slot_amp(h, s, w, c)) by {
        reveal(amps_told);
    }
    lemma_amp_in(h, w.owner, w.who[c], s.hist.len() as int, w.ls[w.who[c]].acts, s.slots[c].q, s.slots[c].addrs);
}

/// The frames received, over the acts `b` the ledger wrote.
#[verifier::spinoff_prover]
proof fn lemma_view_in_frames(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        ({
            let (j, v) = (led_of(run, units, k).0.who[c], run[k].slots[c].q.h3s.conn);
            crate::credit::bare(frames_in(h, led_of(run, units, k).0.ls[j].acts)) == quic::rfc_conn::frames_of(quic::rfc_conn::rx_of(v.rx_log))
        }),
{
    hide(server_ok_run);
    let (w, s) = (led_of(run, units, k).0, run[k]);
    lemma_amps_upto(h, cfg, run, units, k);
    lemma_amps_in(h, s, w, c);
}

/// The frames sent, likewise.
#[verifier::spinoff_prover]
proof fn lemma_view_out_frames(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        ({
            let (j, v) = (led_of(run, units, k).0.who[c], run[k].slots[c].q.h3s.conn);
            crate::credit::bare(frames_out(h, led_of(run, units, k).0.ls[j].acts)) == quic::rfc_conn::log_frames(v.out_log)
        }),
{
    hide(server_ok_run);
    let (w, s) = (led_of(run, units, k).0, run[k]);
    crate::begun::lemma_sends_at(h, cfg, run, units, k);
    let q = s.slots[c].q;
    assert(crate::outs::sents(w.ls[w.who[c]].acts) == crate::outs::sent_log(q));
    let out = q.h3s.conn.out_log;
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(q.h3s.conn);
    assert(crate::outs::sent_log(q) =~= out.map_values(|l: quic::datagram::SpecOutDatagram| l.packets));
    crate::credit::lemma_out_log(h, w.ls[w.who[c]].acts, q.h3s.conn.out_log);
}

/// Of slot `c` at view `k`, over its life's whole acts.
#[verifier::spinoff_prover]
pub proof fn lemma_view_frames(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        ({
            let (j, v) = (led_of(run, units, k).0.who[c], run[k].slots[c].q.h3s.conn);
            let a = whole_of(run, units, k)[j];
            &&& crate::credit::bare(frames_in(h, a)) == quic::rfc_conn::frames_of(quic::rfc_conn::rx_of(v.rx_log))
            &&& crate::credit::bare(frames_out(h, a)) == quic::rfc_conn::log_frames(v.out_log)
        }),
{
    hide(server_ok_run);
    let (w, fs) = (led_of(run, units, k).0, whole_of(run, units, k));
    let j = w.who[c];
    let (a, b) = (fs[j], w.ls[j].acts);
    lemma_view_in(h, cfg, run, units, k);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    assert(0 <= j < w.ls.len()) by {
        assert(world_ok(run[k], w));
    }
    assert(strip(a) == strip(b) && starts(a) && starts(b)) by {
        reveal(wholes);
        assert(crate::lives::ticks_ok(run[k].hist, w.ls[j]));
    }
    lemma_blind(h, a);
    lemma_blind(h, b);
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    lemma_view_in_frames(h, cfg, run, units, k, c);
    lemma_view_out_frames(h, cfg, run, units, k, c);
}

} // verus!
