//! Before the client's first Handshake packet (RFC 9000 §8.1): the slot of a client that stayed at one address may send it a full datagram while
//! three times what its life took up from there leaves room (`heard_room`): its path counted at least that (`amps_low`), and sent what the acts did
//! (`amps`). So it owes no probe that `early` speaks of, and `home_crypto` has the Handshake level's CRYPTO data.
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
use quic::rfc_close::{data_limit, got, stream_limit};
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

#[cfg(verus_keep_ghost)]
use crate::amps_low::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::road_early::*;

verus! {

// =====================================================================================================================
// Recovery's acts leave the bytes as they are
// =====================================================================================================================

proof fn lemma_taken_strip(a: Seq<Act>, e: int)
    ensures
        drawn_on(a, e) == drawn_on(strip(a), e),
    decreases a.len(),
{
    if a.len() > 0 {
        let (b, x) = (a.drop_last(), a.last());
        lemma_taken_strip(b, e);
        lemma_taken_last(a, e);
        if !is_rec(x) {
            assert(strip(a).drop_last() =~= strip(b));
            lemma_taken_last(strip(a), e);
        }
    }
}

proof fn lemma_taken_last(a: Seq<Act>, e: int)
    requires
        a.len() > 0,
    ensures
        drawn_on(a, e) == (drawn_on(a.drop_last(), e) || (a.last() matches Act::Opened { at, .. } && at == e) || (a.last() matches Act::Refused { at, .. }
            && at == e)),
{
    let b = a.drop_last();
    if drawn_on(b, e) {
        let i = choose|i: int| 0 <= i < b.len() && (((#[trigger] b[i]) matches Act::Opened { at, .. } && at == e) || (b[i] matches Act::Refused { at, .. } && at
            == e));
        assert(a[i] == b[i]);
    }
    if drawn_on(a, e) {
        let i = choose|i: int| 0 <= i < a.len() && (((#[trigger] a[i]) matches Act::Opened { at, .. } && at == e) || (a[i] matches Act::Refused { at, .. } && at
            == e));
        if i < b.len() {
            assert(b[i] == a[i]);
        }
    }
    assert(a[a.len() - 1] == a.last());
}

proof fn lemma_to_strip(h: Seq<Ev>, a: Seq<Act>, x: Addr)
    ensures
        bytes_to(h, a, x) == bytes_to(h, strip(a), x),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_to_strip(h, a.drop_last(), x);
        if !is_rec(a.last()) {
            assert(strip(a).drop_last() =~= strip(a.drop_last()));
        }
    }
}

/// What the acts `a` took up from `x` is among what the life `j`, whose acts they are but for recovery's, was given from there.
proof fn lemma_taken_by(h: Seq<Ev>, o: Map<int, int>, l: Life, a: Seq<Act>, j: int, n: nat, x: Addr)
    requires
        owns(h, o, l, j),
        strip(a) == strip(l.acts),
    ensures
        bytes_taken(h, a, n, x) <= recv_by(h, o, j, n as int, x),
    decreases n,
{
    if n > 0 && n <= h.len() {
        let e = n - 1;
        lemma_taken_by(h, o, l, a, j, e as nat, x);
        lemma_taken_strip(a, e);
        lemma_taken_strip(l.acts, e);
        if drawn_on(a, e) {
            let i = choose|i: int| 0 <= i < l.acts.len() && (((#[trigger] l.acts[i]) matches Act::Opened { at, .. } && at == e) || (l.acts[i] matches
                Act::Refused { at, .. } && at == e));
            assert(takes(l.acts[i], e));
        }
    }
}

// =====================================================================================================================
// At a view
// =====================================================================================================================

/// What the run up to there has of the slot and of its life.
#[verifier::spinoff_prover]
proof fn lemma_first_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].hist == h,
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let (w, s) = (led_of(run, units, k).0, run[k].slots[c]);
            let j = w.who[c];
            &&& 0 <= j < w.ls.len() && strip(whole_of(run, units, k)[j]) == strip(w.ls[j].acts)
            &&& owns(h, w.owner, w.ls[j], j)
            &&& amp_told(h, w.owner, j, h.len() as int, w.ls[j].acts, s.q, s.addrs)
            &&& recv_by(h, w.owner, j, h.len() as int, s.addrs[0]) <= home_recv(s.q)
        }),
{
    hide(server_ok_run);
    let w = led_of(run, units, k).0;
    let j = w.who[c];
    lemma_view_in(h, cfg, run, units, k);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    assert(0 <= j < w.ls.len());
    assert(strip(whole_of(run, units, k)[j]) == strip(w.ls[j].acts)) by {
        reveal(wholes);
    }
    assert(owns(run[k].hist, w.owner, w.ls[j], j));
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    lemma_amps_upto(h, cfg, run, units, k);
    lemma_lows_upto(h, cfg, run, units, k);
    reveal(amps_told);
    assert(slot_low(h, run[k], w, c)) by {
        reveal(lows_told);
    }
}

/// The path of a view whose client stayed is one, and the handshake's spaces are in use where the acts gave none up.
#[verifier::spinoff_prover]
proof fn lemma_first_seen(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, x: Addr)
    requires
        seen_all(h, cfg, l, a, r, m, x),
        !discarded(h, cfg, l, a, PacketKind::Initial) && !discarded(h, cfg, l, a, PacketKind::Handshake),
    ensures
        one_addr(m, 0, x),
        current_path(h, cfg, l, a) == x,
        !given_up(r.now_state(), PacketKind::Initial) && !given_up(r.now_state(), PacketKind::Handshake),
{
    reveal(seen_all);
    reveal(stands);
}

/// The slot is on a road for what is early, its handshake's spaces in use.
#[verifier::spinoff_prover]
pub proof fn lemma_first_view(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].hist == h,
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        crate::dropped::slot_sound(run[k].slots[c].q),
        crate::slot_paths::slot_on_paths(run[k].slots[c]),
        ({
            let j = led_of(run, units, k).0.who[c];
            let a = whole_of(run, units, k)[j];
            &&& !hs_complete(h, cfg, ls[j], a) && !discarded(h, cfg, ls[j], a, PacketKind::Initial)
            &&& heard_room(h, a, current_path(h, cfg, ls[j], a))
        }),
    ensures
        ({
            let v = run[k].slots[c].q.h3s.conn;
            &&& road_ok(v) && early_road(v) && v.paths.paths.active_spec() == 0
            &&& v.v_live(PacketKind::Initial) && v.v_live(PacketKind::Handshake)
            &&& !given_up(v.ld.now_state(), PacketKind::Initial) && !given_up(v.ld.now_state(), PacketKind::Handshake)
        }),
{
    hide(server_ok_run);
    let (w, s) = (led_of(run, units, k).0, run[k].slots[c]);
    let (j, q) = (w.who[c], s.q);
    let (l, a, b, v) = (ls[j], whole_of(run, units, k)[j], w.ls[j].acts, q.h3s.conn);
    lemma_first_told(h, cfg, run, units, k, c);
    lemma_seen_all(h, cfg, ls, run, units, k, c, x);
    assert(!discarded(h, cfg, l, a, PacketKind::Handshake));
    lemma_first_seen(h, cfg, l, a, v.ld, s.addrs, x);
    assert(homebody(h, b, x)) by {
        reveal(stayed);
    }
    lemma_first_room(h, w.owner, w.ls[j], a, j, q, s.addrs, x);
    lemma_first_slot(h, w.owner, j, b, s, x);
}

/// Of the slot alone.
#[verifier::spinoff_prover]
proof fn lemma_first_slot(h: Seq<Ev>, o: Map<int, int>, j: int, b: Seq<Act>, s: SpecSlot, x: Addr)
    requires
        crate::dropped::slot_sound(s.q),
        crate::slot_paths::slot_on_paths(s),
        s.q.h3s.conn.v_phase_spec() is Open,
        amp_told(h, o, j, h.len() as int, b, s.q, s.addrs),
        one_addr(s.addrs, 0, x),
        homebody(h, b, x),
        room_by(tr(s.q.h3s.conn.paths.paths, 0)),
        !given_up(s.q.h3s.conn.ld.now_state(), PacketKind::Initial) && !given_up(s.q.h3s.conn.ld.now_state(), PacketKind::Handshake),
    ensures
        ({
            let v = s.q.h3s.conn;
            &&& road_ok(v) && early_road(v) && v.paths.paths.active_spec() == 0
            &&& v.v_live(PacketKind::Initial) && v.v_live(PacketKind::Handshake)
        }),
{
    let v = s.q.h3s.conn;
    lemma_slot_inv(s.q);
    lemma_slot_unanswered(h, o, j, h.len() as int, b, s, x);
    assert(v.paths.paths.has(v.paths.paths.active_spec())) by {
        reveal(road_ok);
    }
    assert(quic::api::conn::conn_inv(v)) by {
        reveal(crate::dropped::slot_sound);
    }
    quictls::api_spec::qs_gone::lemma_live_told(s.q);
}

/// Its path has room, by what it counted.
proof fn lemma_first_room(h: Seq<Ev>, o: Map<int, int>, l: Life, a: Seq<Act>, j: int, q: SpecQuicServer, m: Map<PathId, Addr>, x: Addr)
    requires
        owns(h, o, l, j),
        strip(a) == strip(l.acts),
        amp_told(h, o, j, h.len() as int, l.acts, q, m),
        one_addr(m, 0, x),
        recv_by(h, o, j, h.len() as int, x) <= home_recv(q),
        heard_room(h, a, x),
    ensures
        room_by(tr(q.h3s.conn.paths.paths, 0)),
{
    lemma_taken_by(h, o, l, a, j, h.len(), x);
    lemma_to_strip(h, a, x);
    lemma_to_strip(h, l.acts, x);
    assert(path_counts(h, o, j, h.len() as int, l.acts, tr(q.h3s.conn.paths.paths, 0), m[0])) by {
        reveal(amp_told);
    }
}

/// CRYPTO data went in a Handshake packet: the connection has Handshake keys to send with.
proof fn lemma_keyed(h: Seq<Ev>, l: Life, a: Seq<Act>, q: SpecQuicServer)
    requires
        crate::dropped::slot_sound(q),
        q.h3s.conn.v_phase_spec() is Open,
        q.h3s.conn.v_live(PacketKind::Handshake),
        crate::outs::sents(l.acts) == sent_log(q),
        strip(a) == strip(l.acts),
        starts(a) && starts(l.acts),
        crypto_sent(h, a, PacketKind::Handshake, 0),
    ensures
        q.h3s.conn.v_hs_keyed(),
{
    let v = q.h3s.conn;
    lemma_blind(h, a);
    lemma_blind(h, l.acts);
    let fo = frames_out(h, l.acts);
    let i = choose|i: int| 0 <= i < fo.len() && (#[trigger] fo[i]).k == PacketKind::Handshake && (fo[i].f matches SpecFrame::Crypto { offset, data } && offset
        <= 0 < offset + data.len());
    let (n, m) = crate::home_crypto::lemma_frame_sent(h, l.acts, i);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(v);
    let d = v.out_log[n];
    assert(crate::outs::sents(l.acts)[n] == d.packets);
    assert(quic::api_spec::crypto_log::log_crypto(v.out_log, v.tls_out)) by {
        reveal(crate::dropped::slot_sound);
        assert(quic::api::conn::conn_inv(v));
    }
    assert(quic::api_spec::crypto_log::dgram_crypto(d, v.tls_out));
    let p = d.packets[m];
    assert(quic::api_spec::crypto_log::crypto_of(p.frames, p.kind, v.tls_out));
    let u = choose|u: int| 0 <= u < p.frames.len() && p.frames[u] == fo[i].f;
    assert(quic::api_spec::crypto_log::frame_of(p.frames[u], p.kind, v.tls_out));
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_live(v, PacketKind::Handshake);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_hs_keyed(v);
}

/// At a view whose slot has sent the probes it could: it owes none in a space `early` speaks of, and nothing keeps the probe timeout there from
/// being set.
#[verifier::spinoff_prover]
pub proof fn lemma_first_free(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, kd: PacketKind)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].hist == h,
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        slot_waits(run[k].slots[c].q),
        crate::dropped::slot_sound(run[k].slots[c].q),
        crate::slot_paths::slot_on_paths(run[k].slots[c]),
        early(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], Duty::Probe(kd, 0)),
    ensures
        ({
            let v = run[k].slots[c].q.h3s.conn;
            &&& road_ok(v) && early_road(v) && v.paths.paths.active_spec() == 0
            &&& v.v_live(PacketKind::Initial) && v.v_live(PacketKind::Handshake)
            &&& !given_up(v.ld.now_state(), PacketKind::Initial) && !given_up(v.ld.now_state(), PacketKind::Handshake)
            &&& may_seal(v, kd)
            &&& v.ld.now_state().v.probes_owed[sp(kd)] == 0
            &&& !v.v_pto_blocked_spec(kd)
        }),
{
    hide(server_ok_run);
    let (w, q) = (led_of(run, units, k).0, run[k].slots[c].q);
    let j = w.who[c];
    let a = whole_of(run, units, k)[j];
    assert(quic::api_spec::p4d::conf_limit() == AEAD_CONF_LIMIT);
    lemma_first_view(h, cfg, ls, run, units, k, c, x);
    lemma_sent_count(h, cfg, run, units, k, c);
    lemma_early_number_left(h, w.ls[j].acts, q, kd);
    if kd is Handshake {
        crate::home_crypto::lemma_acts_whole(h, cfg, run, units, k, c);
        lemma_keyed(h, w.ls[j], a, q);
    }
    lemma_early_probe_gone(q.h3s.conn, kd);
    lemma_early_pto_free(q.h3s.conn, kd);
}

/// So its life owes none.
#[verifier::spinoff_prover]
pub proof fn lemma_first_probe_spent(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, kd: PacketKind)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].hist == h,
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        slot_waits(run[k].slots[c].q),
        crate::dropped::slot_sound(run[k].slots[c].q),
        crate::slot_paths::slot_on_paths(run[k].slots[c]),
        early(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], Duty::Probe(kd, 0)),
    ensures
        !owes_probe(whole_of(run, units, k)[led_of(run, units, k).0.who[c]], kd),
{
    hide(server_ok_run);
    if owes_probe(whole_of(run, units, k)[led_of(run, units, k).0.who[c]], kd) {
        lemma_first_free(h, cfg, ls, run, units, k, c, x, kd);
        lemma_home_probe(h, cfg, run, units, k, c, kd);
    }
}

} // verus!
