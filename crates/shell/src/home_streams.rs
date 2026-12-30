//! RFC 9000 §13.3, §4.2: what a stream's client is owed goes out before the server waits: a STOP_SENDING not acknowledged (`lemma_stops_kept`),
//! and credit, for the connection and for a stream, once the client used up what it has (`lemma_data_kept`, `lemma_windows_kept`). quic
//! says it of its logs and what it counts as sent (`h3s_credit`); a packet not lost says what counts (`home_retires::lemma_out_kept`).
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

use crate::home_frames::*;
use quic::api_spec::conn_marks::*;
use quic::api_spec::ld_set::*;
use quic::rfc_cids::*;

use crate::cut_run::*;
use crate::h3_run::*;
#[cfg(verus_keep_ghost)]
use crate::outs::lives_told;
use crate::home_retires::lemma_out_kept;
use crate::owed::known;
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

verus! {

/// At the wait, of the connection `q`: it is idle, its transport parameters are the configuration's, and its streams took the frames
/// its log has.
#[verifier::opaque]
pub open spec fn fed(cfg: SpecConfig, q: SpecQuicServer) -> bool {
    &&& idle(q)
    &&& tp_rest(q.h3s.conn.hs.local_tp@, cfg.params@)
    &&& exists|c0: SpecConn| c0.streams.streams is None && #[trigger] conn_rx_run(c0, q.h3s.conn, logs(q.h3s.conn).1)
}

/// What credit asks of HTTP/3 of it, delivery queue or not: its events are taken, and the client's frames are the connection's.
pub open spec fn heard(cfg: SpecConfig, q: SpecQuicServer) -> bool {
    &&& crate::dropped::slot_sound(q)
    &&& quictls::rested::pumped(q.h3s)
    &&& tp_rest(q.h3s.conn.hs.local_tp@, cfg.params@)
    &&& exists|c0: SpecConn| c0.streams.streams is None && #[trigger] conn_rx_run(c0, q.h3s.conn, logs(q.h3s.conn).1)
}

pub proof fn lemma_fed_heard(cfg: SpecConfig, q: SpecQuicServer)
    requires
        fed(cfg, q),
    ensures
        heard(cfg, q),
{
    reveal(fed);
    reveal(idle);
}

/// The frames of the log are those of the acts.
#[verifier::spinoff_prover]
proof fn lemma_took(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, l: Life)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        l == led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]],
        known(run[k].hist, cfg, l, run[k].slots[c].q),
    ensures
        got_frames(run[k].slots[c].q.log, 0) == logs(run[k].slots[c].q.h3s.conn).1,
        streams_took_log(run[k].slots[c].q.h3s.conn, run[k].slots[c].q.log),
{
    hide(server_ok_run);
    let (g, w, q) = (run[k].hist, led_of(run, units, k).0, run[k].slots[c].q);
    let j = w.who[c];
    let (a, b) = (whole_of(run, units, k)[j], l.acts);
    let (r2, u2) = cut(run, units, k);
    lemma_cut_home(h, cfg, run, units, k, c, x);
    lemma_view_frames(g, cfg, r2, u2, k, c);
    lemma_view_in(h, cfg, run, units, k);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    assert(0 <= j < w.ls.len()) by {
        assert(world_ok(run[k], w));
    }
    assert(strip(a) == strip(b) && starts(a) && starts(b)) by {
        reveal(wholes);
        assert(crate::lives::ticks_ok(g, w.ls[j]));
    }
    lemma_blind(g, a);
    lemma_blind(g, b);
    assert(slot_told(g, cfg, l, q) && streams_took_log(q.h3s.conn, q.log)) by {
        reveal(known);
    }
    lemma_told_frames(g, cfg.chains, l, q.log);
}

/// Each life a slot leads is among those at the end.
proof fn lemma_life_in(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        0 <= led_of(run, units, k).0.who[c] < ls.len(),
{
    hide(server_ok_run);
    lemma_view_in(h, cfg, run, units, k);
    let w = led_of(run, units, k).0;
    assert(world_ok(run[k], w));
    assert(w.who.dom().contains(c));
}

/// The connection's transport parameters are the configuration's: `ts` are lives whose beginnings the history tells.
pub proof fn lemma_ours_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        lives_told(h, cfg, ts),
        0 <= k < units.len(),
        crate::dropped::slot_sound(run[k].slots[c].q),
        tps_as(led_of(run, units, k).0, ts),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
    ensures
        tp_rest(run[k].slots[c].q.h3s.conn.hs.local_tp@, cfg.params@),
{
    hide(server_ok_run);
    lemma_life_in(h, cfg, run, units, ls, k, c);
    lemma_read_tps(h, cfg, run, units, ts, ls, k, c, x);
    reveal(tps_seen);
}

/// The streams took the frames the log has.
pub proof fn lemma_took_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
    ensures
        exists|c0: SpecConn| c0.streams.streams is None && #[trigger] conn_rx_run(c0, run[k].slots[c].q.h3s.conn, logs(run[k].slots[c].q.h3s.conn).1),
{
    hide(server_ok_run);
    let (w, q) = (led_of(run, units, k).0, run[k].slots[c].q);
    crate::owed::lemma_slot_known(h, cfg, run, units, k, c);
    lemma_cfg_at(h, cfg, run, units, k);
    lemma_took(h, cfg, run, units, k, c, x, w.ls[w.who[c]]);
    reveal(streams_took_log);
    let c0 = choose|c0: SpecConn| c0.streams.streams is None && #[trigger] conn_rx_run(c0, q.h3s.conn, got_frames(q.log, 0));
    assert(conn_rx_run(c0, q.h3s.conn, logs(q.h3s.conn).1));
}

pub proof fn lemma_fed_of(cfg: SpecConfig, q: SpecQuicServer)
    requires
        idle(q),
        tp_rest(q.h3s.conn.hs.local_tp@, cfg.params@),
        exists|c0: SpecConn| c0.streams.streams is None && #[trigger] conn_rx_run(c0, q.h3s.conn, logs(q.h3s.conn).1),
    ensures
        fed(cfg, q),
{
    reveal(fed);
}

/// `fed` at the wait of unit `k`.
pub proof fn lemma_fed_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        lives_told(h, cfg, ts),
        0 <= k < units.len(),
        crate::settled::slot_flushed(run[k], c),
        tps_as(led_of(run, units, k).0, ts),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
    ensures
        fed(cfg, run[k].slots[c].q),
{
    hide(server_ok_run);
    let q = run[k].slots[c].q;
    assert(run[k].slots.contains_key(c) && crate::dropped::slot_sound(run[k].slots[c].q)) by {
        reveal(crate::settled::slot_flushed);
    }
    crate::used::lemma_all_pumped(h, cfg, run, units, k);
    crate::why_run::lemma_led_known(h, cfg, run, units, k);
    crate::used::lemma_flushed_idle(run[k], led_of(run, units, k).0, c);
    lemma_ours_at(h, cfg, run, units, ts, ls, k, c, x);
    lemma_took_at(h, cfg, run, units, k, c, x);
    lemma_fed_of(cfg, run[k].slots[c].q);
}

/// What quic asks of the connection for what it says, of the slot.
pub proof fn lemma_clear_sent(q: SpecQuicServer)
    requires
        crate::dropped::slot_sound(q),
        q.h3s.conn.v_phase_spec() is Open,
        q.h3s.conn.v_owed_clear(),
        q.tls.hs.phase is Complete,
    ensures
        clear(q.h3s.conn),
{
    lemma_slot_inv(q);
    assert(quic::api::conn::conn_inv(q.h3s.conn)) by {
        reveal(crate::dropped::slot_sound);
    }
}

/// What quic asks of the connection, of the slot.
pub proof fn lemma_clear_heard(cfg: SpecConfig, q: SpecQuicServer) -> (c0: SpecConn)
    requires
        heard(cfg, q),
        q.h3s.conn.v_phase_spec() is Open,
        q.h3s.conn.v_owed_clear(),
        q.tls.hs.phase is Complete,
    ensures
        clear(q.h3s.conn),
        c0.streams.streams is None,
        conn_rx_run(c0, q.h3s.conn, logs(q.h3s.conn).1),
        q.h3s.conn.streams.streams is Some ==> q.h3s.conn.v_events_spec().len() == 0,
        tp_rest(logs(q.h3s.conn).0, cfg.params@),
{
    lemma_slot_inv(q);
    assert(quic::api::conn::conn_inv(q.h3s.conn)) by {
        reveal(crate::dropped::slot_sound);
    }
    choose|c0: SpecConn| c0.streams.streams is None && #[trigger] conn_rx_run(c0, q.h3s.conn, logs(q.h3s.conn).1)
}

/// ... with nothing left to deliver either.
pub proof fn lemma_clear(cfg: SpecConfig, q: SpecQuicServer) -> (c0: SpecConn)
    requires
        fed(cfg, q),
        q.h3s.conn.v_phase_spec() is Open,
        q.h3s.conn.v_owed_clear(),
        q.tls.hs.phase is Complete,
    ensures
        clear(q.h3s.conn),
        c0.streams.streams is None,
        conn_rx_run(c0, q.h3s.conn, logs(q.h3s.conn).1),
        q.h3s.conn.streams.streams is Some ==> q.h3s.conn.v_events_spec().len() == 0,
        !q.h3s.conn.v_stream_backlog(),
        tp_rest(logs(q.h3s.conn).0, cfg.params@),
{
    lemma_fed_heard(cfg, q);
    let c0 = lemma_clear_heard(cfg, q);
    reveal(fed);
    reveal(idle);
    c0
}

// =====================================================================================================================
// The statement's counts and quic's
// =====================================================================================================================

/// A final size counted is no less than was sent.
proof fn lemma_size_counted(g: Seq<SpecFrame>, id: u64)
    ensures
        got(g, id).1 matches Some(n) ==> got(g, id).0 >= n,
    decreases g.len(),
{
    if g.len() > 0 {
        lemma_size_counted(g.drop_last(), id);
    }
}

/// Of a client that sent nothing past the end of a stream quic counts all it sent there.
proof fn lemma_all_counted(g: Seq<Fr>, id: u64)
    requires
        forall|k: u64, m: nat| #[trigger] final_size(g, k, m) ==> high(g, k) <= m,
    ensures
        got(bare(g), id).0 == high(g, id),
{
    crate::judged::lemma_got(g, id);
    lemma_size_counted(bare(g), id);
}

/// ... and in all.
proof fn lemma_sum_counted(g: Seq<Fr>)
    requires
        forall|k: u64, m: nat| #[trigger] final_size(g, k, m) ==> high(g, k) <= m,
    ensures
        quic::rfc_close::used(bare(g)) == high_all(g),
    decreases g.len(),
{
    if g.len() > 0 {
        let q = g.drop_last();
        assert(bare(g).drop_last() =~= bare(q));
        assert(bare(g).last() == g.last().f);
        assert forall|k: u64, m: nat| #[trigger] final_size(q, k, m) implies high(q, k) <= m by {
            crate::judged::lemma_final_more(q, g, k, m);
            assert(final_size(g, k, m));
        }
        lemma_sum_counted(q);
        if let Some(id) = frame_stream_id(g.last().f) {
            lemma_all_counted(q, id);
            lemma_all_counted(g, id);
        }
    }
}

/// A frame of `fs` gives no more than the largest limit in it, and the first limit is none larger.
proof fn lemma_most_data(fs: Seq<Fr>, m: u64, i: int)
    requires
        0 <= i < fs.len(),
    ensures
        fs[i].f matches SpecFrame::MaxData(v) ==> v <= max_data(fs, m),
    decreases fs.len(),
{
    if i < fs.len() - 1 {
        assert(fs.drop_last()[i] == fs[i]);
        lemma_most_data(fs.drop_last(), m, i);
    }
}

proof fn lemma_first_data(fs: Seq<Fr>, id: u64, m: u64)
    ensures
        max_data(fs, m) >= m,
        max_stream_data(fs, id, m) >= m,
    decreases fs.len(),
{
    if fs.len() > 0 {
        lemma_first_data(fs.drop_last(), id, m);
    }
}

proof fn lemma_most_window(fs: Seq<Fr>, id: u64, m: u64, i: int)
    requires
        0 <= i < fs.len(),
    ensures
        fs[i].f matches SpecFrame::MaxStreamData { stream_id, max } ==> (stream_id == id ==> max <= max_stream_data(fs, id, m)),
    decreases fs.len(),
{
    if i < fs.len() - 1 {
        assert(fs.drop_last()[i] == fs[i]);
        lemma_most_window(fs.drop_last(), id, m, i);
    }
}

/// A frame that a packet not lost says is among those `kept_out`.
pub proof fn lemma_kept_at(h: Seq<Ev>, a: Seq<Act>, g: RecFrame) -> (i: int)
    requires
        kept_in(h, a, g),
    ensures
        0 <= i < kept_out(h, a).len(),
        desc_spec(kept_out(h, a)[i].f) == Some(g),
{
    let (fo, ko) = (frames_out(h, a), kept_out(h, a));
    let n = choose|n: int| 0 <= n < fo.len() && (|x: Fr| desc_spec(x.f) == Some(g))(#[trigger] fo[n]) && !missing(h, a, fo[n].k, fo[n].pn);
    let p = |x: Fr| !missing(h, a, x.k, x.pn);
    fo.lemma_filter_contains(p, n);
    choose|i: int| 0 <= i < ko.len() && ko[i] == fo[n]
}

// =====================================================================================================================
// At a view whose slot has sent all it could
// =====================================================================================================================

/// The slot of `c` at view `k`, the last, of a client that stayed at `x`: open, its handshake complete, and with nothing
/// left to send of what it says it has to.
pub open spec fn sent_done(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr) -> bool {
    let w = led_of(run, units, k).0;
    let q = run[k].slots[c].q;
    &&& server_ok_run(h, cfg, run, units)
    &&& 0 <= k <= units.len()
    &&& tps_as(w, ls)
    &&& w.who.contains_key(c)
    &&& q.h3s.conn.v_phase_spec() is Open
    &&& stayed(h, w, w.who[c], x)
    &&& slot_done(q)
    &&& crate::dropped::slot_sound(q)
    &&& q.h3s.conn.v_owed_clear()
    &&& hs_complete(h, cfg, ls[w.who[c]], whole_of(run, units, k)[w.who[c]])
}

/// ... and with nothing left to read.
pub open spec fn sent_all(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr) -> bool {
    sent_done(h, cfg, ls, run, units, k, c, x) && fed(cfg, run[k].slots[c].q)
}

/// What a connection that sent all it could says, a packet not lost says.
pub proof fn lemma_told_out(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, g: RecFrame)
    requires
        sent_done(h, cfg, ls, run, units, k, c, x),
        says_told(run[k].slots[c].q.h3s.conn, g),
    ensures
        kept_in(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], g),
{
    hide(server_ok_run);
    lemma_out_kept(h, cfg, ls, run, units, k, c, x, g);
}

proof fn lemma_stop_carried(h: Seq<Ev>, a: Seq<Act>, id: u64, code: u64)
    requires
        kept_in(h, a, RecFrame::StopSending { id, code }),
    ensures
        carried_by(h, a, |y: Fr| y.f matches SpecFrame::StopSending { stream_id, .. } && stream_id == id),
{
    let s = frames_out(h, a);
    let f = RecFrame::StopSending { id, code };
    let n = choose|n: int| 0 <= n < s.len() && (|y: Fr| desc_spec(y.f) == Some(f))(#[trigger] s[n]) && !missing(h, a, s[n].k, s[n].pn);
    let p = |y: Fr| y.f matches SpecFrame::StopSending { stream_id, .. } && stream_id == id;
    assert(p(s[n]));
}

/// No STOP_SENDING is owed.
#[verifier::spinoff_prover]
pub proof fn lemma_stops_kept(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, id: u64)
    requires
        sent_done(h, cfg, ls, run, units, k, c, x),
    ensures
        !owes_stop(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id),
{
    hide(server_ok_run);
    let (a, q) = (whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c].q);
    let (g, s) = (frames_in(h, a), frames_out(h, a));
    if owes_stop(h, a, id) {
        lemma_view_frames(h, cfg, run, units, k, c);
        lemma_view_phase(h, cfg, ls, run, units, k, c, x);
        lemma_clear_sent(q);
        let i = choose|i: int| 0 <= i < s.len() && ((#[trigger] s[i]).f matches SpecFrame::StopSending { stream_id, .. } && stream_id == id);
        assert(bare(s)[i] == s[i].f);
        crate::judged::lemma_got(g, id);
        let code = lemma_stop_stands(q.h3s.conn, id, i);
        let f = RecFrame::StopSending { id, code };
        lemma_told_out(h, cfg, ls, run, units, k, c, x, f);
        lemma_stop_carried(h, a, id, code);
    }
}

/// The bytes of a stream that are here in order.
pub proof fn lemma_here_len(g: Seq<Fr>, id: u64)
    ensures
        bytes_in(g, id).len() == quic::h3s_credit::in_order(bare(g), id),
{
    let c = chunks_in(bare(g), id);
    assert(bare(g) =~= crate::h3_run::bare(g));
    lemma_bare_chunks(g, id);
    lemma_order_len(c);
    assert(in_order_of(c).len() == quic::reassembly::rfc_contiguous(quic::reassembly::rfc_received(c)));
    assert(bytes_in(g, id) == in_order_of(c));
}

/// quic of a client that used up all it may send, with no byte missing: `g` are the frames received.
proof fn lemma_data_said(cfg: SpecConfig, q: SpecQuicServer, g: Seq<Fr>)
    requires
        heard(cfg, q),
        q.h3s.conn.v_phase_spec() is Open,
        q.h3s.conn.v_owed_clear(),
        q.tls.hs.phase is Complete,
        params_ok(cfg),
        logs(q.h3s.conn).1 == bare(g),
        forall|k: u64| #[trigger] bytes_in(g, k).len() == high(g, k) || reset_by(g, k),
        forall|k: u64, m: nat| #[trigger] final_size(g, k, m) ==> high(g, k) <= m,
    ensures
        ({
            let m = data_limit(logs(q.h3s.conn).0, logs(q.h3s.conn).2);
            &&& high_all(g) < m || m == h3::frame::VARINT_MAX
            &&& m > cfg.params@.initial_max_data ==> says_told(q.h3s.conn, RecFrame::MaxData(m))
        }),
{
    let c = q.h3s.conn;
    let c0 = lemma_clear_heard(cfg, q);
    let fg = logs(c).1;
    assert forall|y: u64| rst_in(logs(c).1, y) || #[trigger] got(logs(c).1, y).0 <= quic::h3s_credit::in_order(logs(c).1, y) by {
        lemma_all_counted(g, y);
        assert(bare(g) =~= crate::h3_run::bare(g));
        lemma_here_len(g, y);
        lemma_bare_reset(g, y);
        assert(bytes_in(g, y).len() == high(g, y) || reset_by(g, y));
    }
    lemma_data_left(c0, c);
    lemma_sum_counted(g);
}

/// quic of a stream the client sent on and did not end.
proof fn lemma_window_said(cfg: SpecConfig, q: SpecQuicServer, g: Seq<Fr>, id: u64) -> (code: Option<u64>)
    requires
        heard(cfg, q),
        q.h3s.conn.v_phase_spec() is Open,
        q.h3s.conn.v_owed_clear(),
        q.tls.hs.phase is Complete,
        params_ok(cfg),
        logs(q.h3s.conn).1 == bare(g),
        id % 2 == 0 && high(g, id) > 0,
        !(exists|m: nat| #[trigger] final_size(g, id, m)),
    ensures
        ({
            let m = stream_limit(logs(q.h3s.conn).0, logs(q.h3s.conn).2, id);
            match code {
                Some(e) => says_told(q.h3s.conn, RecFrame::StopSending { id, code: e }),
                None => {
                    &&& bytes_in(g, id).len() < m || m >= h3::frame::VARINT_MAX
                    &&& m > first_window(cfg, id) ==> m <= u64::MAX && says_told(q.h3s.conn, RecFrame::MaxStreamData { id, max: m as u64 })
                },
            }
        }),
{
    let c = q.h3s.conn;
    let c0 = lemma_clear_heard(cfg, q);
    crate::judged::lemma_got(g, id);
    lemma_here_len(g, id);
    lemma_window_left(c0, c, id)
}

/// A limit on all data in a packet not lost is one the statement counts.
proof fn lemma_data_in(h: Seq<Ev>, a: Seq<Act>, first: u64, m: u64)
    requires
        m > first ==> kept_in(h, a, RecFrame::MaxData(m)),
    ensures
        m <= max_data(kept_out(h, a), first),
{
    lemma_first_data(kept_out(h, a), 0, first);
    if m > first {
        let i = lemma_kept_at(h, a, RecFrame::MaxData(m));
        lemma_most_data(kept_out(h, a), first, i);
    }
}

/// No byte is missing of what the client sent on a stream it did not reset, nor sent past an end.
#[verifier::opaque]
spec fn none_missing(g: Seq<Fr>) -> bool {
    &&& forall|y: u64| #[trigger] bytes_in(g, y).len() == high(g, y) || reset_by(g, y)
    &&& forall|y: u64, m: nat| #[trigger] final_size(g, y, m) ==> high(g, y) <= m
}

/// What the statement says of a credit owed.
proof fn lemma_data_owed(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>, n: u64)
    requires
        owes_data(h, cfg, a, n),
    ensures
        none_missing(frames_in(h, a)),
        n == max_data(kept_out(h, a), cfg.params@.initial_max_data) && n <= high_all(frames_in(h, a)) && n < h3::frame::VARINT_MAX,
{
    reveal(none_missing);
}

/// The limit on all data told at the view leaves the client room, when no byte it sent is missing.
#[verifier::spinoff_prover]
proof fn lemma_data_room(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        sent_done(h, cfg, ls, run, units, k, c, x),
        heard(cfg, run[k].slots[c].q),
        params_ok(cfg),
        none_missing(frames_in(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]])),
    ensures
        high_all(frames_in(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]])) < data_limit(logs(run[k].slots[c].q.h3s.conn).0, logs(run[k].slots[c].q.h3s.conn).2) || data_limit(logs(run[k].slots[c].q.h3s.conn).0, logs(run[k].slots[c].q.h3s.conn).2) == h3::frame::VARINT_MAX,
        data_limit(logs(run[k].slots[c].q.h3s.conn).0, logs(run[k].slots[c].q.h3s.conn).2) > cfg.params@.initial_max_data ==> says_told(run[k].slots[c].q.h3s.conn, RecFrame::MaxData(data_limit(logs(run[k].slots[c].q.h3s.conn).0, logs(run[k].slots[c].q.h3s.conn).2))),
{
    hide(server_ok_run);
    let q = run[k].slots[c].q;
    lemma_view_frames(h, cfg, run, units, k, c);
    lemma_view_phase(h, cfg, ls, run, units, k, c, x);
    reveal(none_missing);
    lemma_data_said(cfg, q, frames_in(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]]));
}

/// Nor credit for the connection.
pub proof fn lemma_data_kept(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, n: u64)
    requires
        sent_done(h, cfg, ls, run, units, k, c, x),
        heard(cfg, run[k].slots[c].q),
        params_ok(cfg),
    ensures
        !owes_data(h, cfg, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], n),
{
    hide(sent_done);
    hide(max_data);
    hide(kept_out);
    hide(high_all);
    hide(data_limit);
    hide(says_told);
    hide(owes_data);
    let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
    if owes_data(h, cfg, a, n) {
        lemma_data_owed(h, cfg, a, n);
        lemma_data_room(h, cfg, ls, run, units, k, c, x);
        let (m, first) = (data_limit(logs(run[k].slots[c].q.h3s.conn).0, logs(run[k].slots[c].q.h3s.conn).2), cfg.params@.initial_max_data);
        if m > first {
            lemma_told_out(h, cfg, ls, run, units, k, c, x, RecFrame::MaxData(m));
        }
        lemma_data_in(h, a, first, m);
    }
}

/// What a packet not lost says of the limit `m` of stream `id`, or that we stopped it, leaves no credit owed.
proof fn lemma_window_given(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>, id: u64, n: u64, code: Option<u64>, m: nat)
    requires
        match code {
            Some(e) => kept_in(h, a, RecFrame::StopSending { id, code: e }),
            None => {
                &&& bytes_in(frames_in(h, a), id).len() < m || m >= h3::frame::VARINT_MAX
                &&& m > first_window(cfg, id) ==> m <= u64::MAX && kept_in(h, a, RecFrame::MaxStreamData { id, max: m as u64 })
            },
        },
    ensures
        !owes_stream_data(h, cfg, a, id, n),
{
    let ko = kept_out(h, a);
    let first = first_window(cfg, id);
    match code {
        Some(e) => {
            let i = lemma_kept_at(h, a, RecFrame::StopSending { id, code: e });
            assert(stopped_by(ko, id));
        },
        None => {
            lemma_first_data(ko, id, first);
            if m > first {
                let i = lemma_kept_at(h, a, RecFrame::MaxStreamData { id, max: m as u64 });
                lemma_most_window(ko, id, first, i);
            }
        },
    }
}

/// Nor for a stream.
#[verifier::spinoff_prover]
pub proof fn lemma_windows_kept(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, id: u64, n: u64)
    requires
        sent_done(h, cfg, ls, run, units, k, c, x),
        heard(cfg, run[k].slots[c].q),
        params_ok(cfg),
    ensures
        !owes_stream_data(h, cfg, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id, n),
{
    hide(server_ok_run);
    let (a, q) = (whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c].q);
    let g = frames_in(h, a);
    if owes_stream_data(h, cfg, a, id, n) {
        lemma_view_frames(h, cfg, run, units, k, c);
        lemma_view_phase(h, cfg, ls, run, units, k, c, x);
        let m = stream_limit(logs(q.h3s.conn).0, logs(q.h3s.conn).2, id);
        let code = lemma_window_said(cfg, q, g, id);
        match code {
            Some(e) => lemma_told_out(h, cfg, ls, run, units, k, c, x, RecFrame::StopSending { id, code: e }),
            None => if m > first_window(cfg, id) {
                lemma_told_out(h, cfg, ls, run, units, k, c, x, RecFrame::MaxStreamData { id, max: m as u64 })
            },
        }
        lemma_window_given(h, cfg, a, id, n, code, m);
    }
}

/// Of the streams nothing is owed: no STOP_SENDING, and by a server whose configuration lets a client speak HTTP/3 no credit.
#[verifier::opaque]
pub open spec fn streams_quiet(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>) -> bool {
    &&& forall|id: u64| !#[trigger] owes_stop(h, a, id)
    &&& params_ok(cfg) ==> forall|n: u64| !#[trigger] owes_data(h, cfg, a, n)
    &&& params_ok(cfg) ==> forall|id: u64, n: u64| !#[trigger] owes_stream_data(h, cfg, a, id, n)
}

#[verifier::spinoff_prover]
pub proof fn lemma_streams_quiet(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
    ensures
        streams_quiet(h, cfg, whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
{
    hide(server_ok_run);
    let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
    reveal(streams_quiet);
    assert forall|id: u64| !#[trigger] owes_stop(h, a, id) by {
        lemma_stops_kept(h, cfg, ls, run, units, k, c, x, id);
    }
    if params_ok(cfg) {
        lemma_fed_heard(cfg, run[k].slots[c].q);
        assert forall|n: u64| !#[trigger] owes_data(h, cfg, a, n) by {
            lemma_data_kept(h, cfg, ls, run, units, k, c, x, n);
        }
        assert forall|id: u64, n: u64| !#[trigger] owes_stream_data(h, cfg, a, id, n) by {
            lemma_windows_kept(h, cfg, ls, run, units, k, c, x, id, n);
        }
    }
}

} // verus!
