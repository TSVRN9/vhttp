//! RFC 9114 §4.1, RFC 9000 §3.5, at a wait of a client that stayed at one address: every request read has its response, unless the stream was
//! stopped, or bytes sent before wait for the client (`lemma_replies_quiet`); and a request stream the client asked us to stop is stopped
//! (`lemma_stops_quiet`).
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
use quic::api_spec::h3s_view::SpecH3Server;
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
use crate::home_short::*;
#[cfg(verus_keep_ghost)]
use quic::h3s_new::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::grants::{end_on as end_of, rfc_high, rfc_high_all};
#[cfg(verus_keep_ghost)]
use quic::h3s_resets::{carries as dg_carries, most_sent, resets_sized};
#[cfg(verus_keep_ghost)]
use quic::streams::ends_at;
#[cfg(verus_keep_ghost)]
use quic::h3s_cuts::lemma_left_rejected;
#[cfg(verus_keep_ghost)]
use quic::h3_server_api::h3s_held_ok;
#[cfg(verus_keep_ghost)]
use crate::goaway::{past, past_answered};
#[cfg(verus_keep_ghost)]
use crate::never_out::never_excluded;
#[cfg(verus_keep_ghost)]
use quic::h3s_tops::{h3s_accepted, top_one, tops_ok};
#[cfg(verus_keep_ghost)]
use quic::h3s_quits::{h3s_quits_ok, not_left};
#[cfg(verus_keep_ghost)]
use crate::parted::{lemma_ctrl_varints, lemma_first_goaways, lemma_goaways_in};
#[cfg(verus_keep_ghost)]
use h3::api::h3_ctrl_ok;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_vocab::v_rejected_id;
#[cfg(verus_keep_ghost)]
use h3::conn::spec_control::nonincreasing;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::tp_told;
#[cfg(verus_keep_ghost)]
use quic::h3_server_api::h3s_bytes_ok;
use h3::frame::VARINT_MAX;
use tls::flight::SpecTlsEvent;
use crate::home_unit::seen_at;
use crate::credit::{lemma_high, lemma_high_all, lemma_limits};

use crate::home_new::*;
use crate::no_reply_lost::{cut_off, replies_at, replies_kept, reply_kept};
use crate::used::lemma_bare_reset;
use crate::owed::lemma_open_heard;
use tls::flight::Level;
#[cfg(verus_keep_ghost)]
use quic::h3s_rxall::h3s_read;
#[cfg(verus_keep_ghost)]
use quic::h3s_cuts::*;
#[cfg(verus_keep_ghost)]
use quic::h3s_queued::*;
#[cfg(verus_keep_ghost)]
use quic::streams::stop_asked;

verus! {

/// The client asked us to stop on stream `id` by the acts exactly if the log says so.
proof fn lemma_bare_stop(g: Seq<Fr>, id: u64)
    ensures
        stopped_by(g, id) == stop_asked(bare(g), id),
{
    let b = bare(g);
    assert forall|i: int| 0 <= i < g.len() implies (#[trigger] g[i]).f == b[i] by {}
    if stop_asked(b, id) {
        let i = choose|i: int| 0 <= i < b.len() && (#[trigger] b[i] matches SpecFrame::StopSending { stream_id, .. } && stream_id == id);
        assert(g[i].f == b[i]);
    }
}

/// The response owed on stream `id` is written, unless the stream was stopped or bytes sent before wait for the client.
pub open spec fn reply_there(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64) -> bool {
    owed_reply(h, cfg, a, id) is Some ==> stream_stopped(h, a, id) || answered(h, cfg, l, a, id) || clogged(h, l, a) || all_busy(h, cfg, l, a)
}

/// Request stream `id`, if the client asked us to stop there: we did, or had sent its end.
pub open spec fn stop_heeded(h: Seq<Ev>, a: Seq<Act>, id: u64) -> bool {
    id % 4 == 0 && stopped_by(frames_in(h, a), id) ==> reset_by(frames_out(h, a), id) || exists|n: nat| #[trigger] ended_at(frames_out(h, a), id, n)
}

/// Request stream `id`, nothing answered there, whose bytes read, or the FIN alone, end in a stream error: we reset it.
pub open spec fn error_heeded(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64) -> bool {
    id % 4 == 0 && (h3_read(a, id).0 > 0 || h3_read(a, id).1) && stream_error(h, a, id) ==> answered(h, cfg, l, a, id) || cut_out(h, a, id)
}

/// We reset stream `id`, or had sent its end.
pub open spec fn cut_out(h: Seq<Ev>, a: Seq<Act>, id: u64) -> bool {
    reset_by(frames_out(h, a), id) || exists|n: nat| #[trigger] ended_at(frames_out(h, a), id, n)
}

/// Or which the client reset: so too, unless bytes sent before wait for the client.
pub open spec fn drop_heeded(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64) -> bool {
    id % 4 == 0 && h3_read(a, id).0 > 0 && reset_by(frames_in(h, a), id) ==> answered(h, cfg, l, a, id) || cut_out(h, a, id) || stopped_by(
        frames_in(h, a),
        id,
    ) || clogged(h, l, a) || all_busy(h, cfg, l, a)
}

/// Or which a GOAWAY of ours that was sent turned away: so too.
#[verifier::opaque]
pub open spec fn turned_heeded(h: Seq<Ev>, l: Life, a: Seq<Act>, id: u64) -> bool {
    id % 4 == 0 && h3_read(a, id).0 > 0 && turned_away(h, l, a, id) ==> cut_out(h, a, id)
}

/// Or which a GOAWAY of ours excludes, sent or not, was to be answered still: so too (no GOAWAY excludes what HTTP/3 accepted).
#[verifier::opaque]
pub open spec fn kept_heeded(h: Seq<Ev>, l: Life, a: Seq<Act>, id: u64) -> bool {
    id % 4 == 0 && h3_read(a, id).0 > 0 && kept_out_by(l, id) ==> cut_out(h, a, id)
}

/// Of each stream.
#[verifier::opaque]
pub open spec fn replies_quiet(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    &&& forall|id: u64| #[trigger] reply_there(h, cfg, l, a, id)
    &&& forall|id: u64| #[trigger] stop_heeded(h, a, id)
    &&& forall|id: u64| #[trigger] error_heeded(h, cfg, l, a, id)
    &&& forall|id: u64| #[trigger] drop_heeded(h, cfg, l, a, id)
    &&& forall|id: u64| #[trigger] turned_heeded(h, l, a, id)
    &&& forall|id: u64| #[trigger] kept_heeded(h, l, a, id)
}

/// What the client was told of our reset, the acts have.
proof fn lemma_cut_out(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, id: u64)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        cut_told(run[k].slots[c].q.h3s.conn, id),
    ensures
        reset_by(frames_out(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]]), id),
{
    hide(server_ok_run);
    let (a, v) = (whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c].q.h3s.conn);
    let (code, final_size) = choose|code: u64, final_size: u64| #[trigger] says_told(v, RecFrame::ResetStream { id, code, final_size });
    lemma_told_out(h, cfg, ls, run, units, k, c, x, RecFrame::ResetStream { id, code, final_size });
    lemma_reset_kept(h, a, id, code, final_size);
}

/// A frame that says `g`, the end of stream `id`, ends it.
#[verifier::spinoff_prover]
proof fn lemma_end_at(s: Seq<Fr>, i: int, g: RecFrame, id: u64) -> (n: nat)
    requires
        0 <= i < s.len(),
        desc_spec(s[i].f) == Some(g),
        has_end(g, id),
    ensures
        ended_at(s, id, n),
{
    let n = end_of(s[i].f, id);
    assert(ended_at(s, id, n));
    n
}

/// ... and the end of a stream it acknowledged.
proof fn lemma_end_out(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, id: u64) -> (n: nat)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        end_heard(run[k].slots[c].q.h3s.conn, id),
    ensures
        ended_at(frames_out(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]]), id, n),
{
    hide(sent_done);
    let (a, v) = (whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c].q.h3s.conn);
    let g = choose|g: RecFrame| #[trigger] got_once(v, g) && has_end(g, id);
    let i = crate::home_reset::lemma_acked_told(h, cfg, ls, run, units, k, c, x, g);
    let s = frames_out(h, a);
    lemma_end_at(s, i, g, id)
}

/// The connection's part: what it did where the client asked it to stop, or where we reset the stream.
proof fn lemma_conn_stops(cfg: SpecConfig, q: SpecQuicServer, id: u64)
    requires
        fed(cfg, q),
        q.h3s.conn.v_phase_spec() is Open,
        q.h3s.conn.v_owed_clear(),
        q.tls.hs.phase is Complete,
        slot_done(q),
        crate::dropped::slot_sound(q),
        !given_up(q.h3s.conn.ld.now_state(), PacketKind::OneRtt),
        id % 4 == 0,
        q.h3s.conn.streams.streams is Some,
        stop_asked(logs(q.h3s.conn).1, id) || q.h3s.conn.streams.streams->0.send_reset(id),
    ensures
        cut_told(q.h3s.conn, id) || end_heard(q.h3s.conn, id),
{
    let _ = lemma_clear(cfg, q);
    if stop_asked(logs(q.h3s.conn).1, id) {
        lemma_stop_heard(q.h3s.conn, id);
    } else {
        lemma_cut_heard(q.h3s.conn, q.h3s.conn.streams.streams->0, id);
    }
}

/// The client asked us to stop on stream `id`, by the log.
proof fn lemma_stop_logged(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, id: u64)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        ({
            let (a, v) = (whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c].q.h3s.conn);
            &&& stopped_by(frames_in(h, a), id) == stop_asked(logs(v).1, id)
            &&& reset_by(frames_out(h, a), id) == rst_in(logs(v).2, id)
            &&& high(frames_out(h, a), id) == high_in(v, id)
        }),
{
    hide(server_ok_run);
    let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
    let v = run[k].slots[c].q.h3s.conn;
    lemma_view_frames(h, cfg, run, units, k, c);
    assert(bare(frames_in(h, a)) == logs(v).1 && bare(frames_out(h, a)) == logs(v).2);
    lemma_bare_stop(frames_in(h, a), id);
    assert(crate::h3_run::bare(frames_out(h, a)) =~= bare(frames_out(h, a)));
    lemma_bare_reset(frames_out(h, a), id);
    lemma_high(frames_out(h, a), id);
}

/// ... at the view.
#[verifier::spinoff_prover]
proof fn lemma_view_stops(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, id: u64)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        id % 4 == 0,
        run[k].slots[c].q.h3s.conn.streams.streams is Some,
        stop_asked(logs(run[k].slots[c].q.h3s.conn).1, id) || run[k].slots[c].q.h3s.conn.streams.streams->0.send_reset(id),
    ensures
        cut_told(run[k].slots[c].q.h3s.conn, id) || end_heard(run[k].slots[c].q.h3s.conn, id),
{
    hide(server_ok_run);
    lemma_view_phase(h, cfg, ls, run, units, k, c, x);
    lemma_conn_stops(cfg, run[k].slots[c].q, id);
}

/// The view is one of the run.
proof fn lemma_at_view(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
    ensures
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
{
    hide(server_ok_run);
}

proof fn lemma_stop_quiet(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, id: u64)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        run[k].slots[c].q.h3s.conn.streams.streams is Some,
    ensures
        stop_heeded(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id),
{
    hide(server_ok_run);
    lemma_at_view(h, cfg, ls, run, units, k, c, x);
    let (a, q) = (whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c].q);
    if id % 4 == 0 && stopped_by(frames_in(h, a), id) {
        lemma_stop_logged(h, cfg, run, units, k, c, id);
        lemma_view_stops(h, cfg, ls, run, units, k, c, x, id);
        if cut_told(q.h3s.conn, id) {
            lemma_cut_out(h, cfg, ls, run, units, k, c, x, id);
        } else {
            let _ = lemma_end_out(h, cfg, ls, run, units, k, c, x, id);
        }
    }
}

/// The acts `a` read and answered what `b` did, the same but for recovery's.
proof fn lemma_same_owed(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, id: u64)
    requires
        strip(a) == strip(m.acts),
        starts(a),
        starts(m.acts),
        id % 4 == 0 && m.out.contains_key(id) ==> l.out.contains_key(id) && l.out[id] == m.out[id],
    ensures
        owed_reply(h, cfg, a, id) == owed_reply(h, cfg, m.acts, id),
        id % 4 == 0 && answered(h, cfg, m, m.acts, id) ==> answered(h, cfg, l, a, id),
{
    crate::strip::lemma_blind(h, a);
    crate::strip::lemma_blind(h, m.acts);
    crate::blind::lemma_blind_owed(h, cfg, l, l, a, m.acts, id);
}

/// A connection that wrote on request stream `i` answered it.
proof fn lemma_wrote_replied(h: Seq<Ev>, cfg: SpecConfig, m: Life, q: SpecQuicServer, i: u64)
    requires
        known(h, cfg, m, q),
        q.h3s.conn.v_phase_spec() is Open,
        i % 4 == 0,
        q.h3s.v_emitted(i).len() > 0,
    ensures
        was_replied(m.acts, i),
        answered(h, cfg, m, m.acts, i),
        m.out.contains_key(i) && m.out[i] == q.h3s.v_emitted(i),
{
    reveal(known);
    lemma_out_of(q);
    crate::owed::lemma_open_owed(h, cfg, m, q, i);
}

/// The connection's part of why an answer waits.
proof fn lemma_queued(cfg: SpecConfig, q: SpecQuicServer, m: Life, l: Life, h: Seq<Ev>)
    requires
        fed(cfg, q),
        known(h, cfg, m, q),
        q.h3s.conn.v_phase_spec() is Open,
        q.h3s.conn.v_owed_clear(),
        q.tls.hs.phase is Complete,
        slot_done(q),
        crate::dropped::slot_sound(q),
        !given_up(q.h3s.conn.ld.now_state(), PacketKind::OneRtt),
        logged(q.h3s.conn),
        wrote_as(q, l),
        !h3s_flush_due(q.h3s),
        q.h3s.pending.len() > 0,
        q.h3s.conn.streams.streams is Some,
    ensures
        queued_why(q.h3s),
        q.h3s.conn.hs.peer_tp is Some,
{
    let v = q.h3s.conn;
    let _ = lemma_clear(cfg, q);
    quic::h3s_new::lemma_credit_is(v, v.streams.streams->0, 3);
    assert(v.ld.now_state().v.space_gen[2] == 0) by {
        reveal(given_up);
    }
    assert(q.h3s.v_emitted(3).len() < quic::ranges::FLOOR && forall|j: u64| j % 4 != 0 && j != 3 ==> (#[trigger] q.h3s.v_emitted(j)).len() == 0) by {
        reveal(known);
        reveal(crate::h3_run::held);
        reveal(conn_replied);
        reveal(quic::api_spec::h3s_ensures::h3s_own_at);
        h3::api::lemma_ctrl_short(q.h3s.h3);
        assert forall|j: u64| j % 4 != 0 && j != 3 implies (#[trigger] q.h3s.v_emitted(j)).len() == 0 by {
            assert((q.h3s.emitted)(j).len() == 0);
        }
    }
    lemma_queued_why(q.h3s);
}

/// An answer on stream `i` waits to be sent for the first time, on a stream neither side stopped.
#[verifier::spinoff_prover]
proof fn lemma_half_clogs(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, m: Life, i: u64)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        known(h, cfg, m, run[k].slots[c].q),
        strip(whole_of(run, units, k)[led_of(run, units, k).0.who[c]]) == strip(m.acts),
        all_wrote(run[k].slots[c].q, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
        logged(run[k].slots[c].q.h3s.conn),
        half_sent(run[k].slots[c].q.h3s, i),
    ensures
        clogged(h, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
{
    hide(server_ok_run);
    lemma_at_view(h, cfg, ls, run, units, k, c, x);
    let j = led_of(run, units, k).0.who[c];
    let (l, a, q) = (ls[j], whole_of(run, units, k)[j], run[k].slots[c].q);
    let v = q.h3s.conn;
    lemma_stop_logged(h, cfg, run, units, k, c, i);
    lemma_wrote_replied(h, cfg, m, q, i);
    crate::blind::lemma_blind_replied(m.acts, a, i);
    assert(all_from(out_of(q), sent_log(q)) && l.out[i] == q.h3s.v_emitted(i)) by {
        reveal(all_wrote);
    }
    if stopped_by(frames_in(h, a), i) {
        if cut_told(v, i) {
            lemma_cut_out(h, cfg, ls, run, units, k, c, x, i);
        } else {
            let g = choose|g: RecFrame| #[trigger] got_once(v, g) && has_end(g, i);
            assert(stays(v.ld, g));
            lemma_end_high(q, i, g);
        }
    }
    assert(was_replied(a, i) && !stream_stopped(h, a, i) && high(frames_out(h, a), i) < l.out[i].len());
}

/// An answer that waits, waits behind bytes the client has yet to take in.
#[verifier::spinoff_prover]
pub proof fn lemma_pending_clogs(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, m: Life)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        known(h, cfg, m, run[k].slots[c].q),
        strip(whole_of(run, units, k)[led_of(run, units, k).0.who[c]]) == strip(m.acts),
        all_wrote(run[k].slots[c].q, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
        logged(run[k].slots[c].q.h3s.conn),
        !h3s_flush_due(run[k].slots[c].q.h3s),
        run[k].slots[c].q.h3s.pending.len() > 0,
        run[k].slots[c].q.h3s.conn.streams.streams is Some,
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            let (l, a) = (ls[j], whole_of(run, units, k)[j]);
            clogged(h, l, a) || all_busy(h, cfg, l, a)
        }),
{
    hide(server_ok_run);
    let j = led_of(run, units, k).0.who[c];
    let (l, a, q) = (ls[j], whole_of(run, units, k)[j], run[k].slots[c].q);
    lemma_view_phase(h, cfg, ls, run, units, k, c, x);
    assert(wrote_as(q, l)) by {
        reveal(all_wrote);
    }
    lemma_queued(cfg, q, m, l, h);
    if exists|i: u64| #[trigger] half_sent(q.h3s, i) {
        let i = choose|i: u64| #[trigger] half_sent(q.h3s, i);
        lemma_half_clogs(h, cfg, ls, run, units, k, c, x, m, i);
    } else {
        let (js, i) = choose|js: Seq<u64>, i: u64| #[trigger] unpaid_all(q.h3s, js, i);
        assert forall|n: int| 0 <= n < js.len() implies busy(h, cfg, l, a, #[trigger] js[n]) by {
            lemma_busy(h, cfg, ls, run, units, k, c, x, js[n]);
        }
        assert(ten_busy(h, cfg, l, a, js, i));
        reveal(all_busy);
    }
}

/// A stream the connection was to reset, with nothing written there: it did.
proof fn lemma_was_cut(h: Seq<Ev>, cfg: SpecConfig, m: Life, q: SpecQuicServer, id: u64)
    requires
        known(h, cfg, m, q),
        q.h3s.conn.v_phase_spec() is Open,
        q.h3s.conn.streams.streams is Some,
        id % 4 == 0,
        h3_read(m.acts, id).0 > 0 || h3_read(m.acts, id).1,
        !answered(h, cfg, m, m.acts, id),
        stream_error(h, m.acts, id) || cut_due(q.h3s, id),
    ensures
        q.h3s.conn.streams.streams->0.send_reset(id),
{
    if q.h3s.v_emitted(id).len() > 0 {
        lemma_wrote_replied(h, cfg, m, q, id);
    }
    reveal(known);
    lemma_open_heard(h, cfg, m, q, id);
    assert(says_of(m.acts, q, id)) by {
        reveal(h3_at);
    }
    reveal(crate::h3_run::held);
    assert(quic::h3s_heard::heard_read(q.h3s, id)) by {
        reveal(quic::h3s_heard::h3s_heard_ok);
    }
    reveal(stream_error);
    lemma_left_cut(q.h3s, id);
}

/// What we sent on our control stream is no more than we wrote there: its STREAM frames are pieces of that, and a RESET_STREAM names the most they sent.
#[verifier::spinoff_prover]
proof fn lemma_ctrl_high(out: Map<u64, Seq<u8>>, log: Seq<SpecOutDatagram>)
    requires
        all_from(out, log.map_values(|l: SpecOutDatagram| l.packets)),
        resets_sized(log),
        out.contains_key(3),
    ensures
        rfc_high(log_frames(log), 3) <= out[3].len(),
{
    let fs = log_frames(log);
    let ps = log.map_values(|l: SpecOutDatagram| l.packets);
    assert forall|i: int| 0 <= i < fs.len() implies end_of(#[trigger] fs[i], 3) <= out[3].len() by {
        lemma_log_piece(out, log, i);
        if fs[i] is ResetStream && fs[i]->ResetStream_stream_id == 3 && fs[i]->ResetStream_final_size != 0 {
            let final_size = fs[i]->ResetStream_final_size;
            let m = lemma_frame_carried(log, i);
            assert(most_sent(log, 3, final_size)) by {
                reveal(resets_sized);
            }
            reveal(most_sent);
            let (n, f) = choose|n: int, f: SpecFrame| 0 <= n < log.len() && #[trigger] dg_carries(log[n], f) && ends_at(f, 3, final_size);
            let (x, y) = choose|x: int, y: int| 0 <= x < log[n].packets.len() && 0 <= y < log[n].packets[x].frames.len()
                && #[trigger] log[n].packets[x].frames[y] == f;
            assert(crate::wrote::packets_from(out, ps[n]));
            assert(frame_from(out, ps[n][x].frames[y]));
        }
    }
    quic::api_spec::grants::lemma_high_le(fs, 3, out[3].len());
}

/// A frame of the log is in one of its datagrams.
proof fn lemma_frame_carried(log: Seq<SpecOutDatagram>, i: int) -> (m: int)
    requires
        0 <= i < log_frames(log).len(),
    ensures
        0 <= m < log.len(),
        dg_carries(log[m], log_frames(log)[i]),
    decreases log.len(),
{
    let d = log.drop_last();
    if i < log_frames(d).len() {
        lemma_frame_carried(d, i)
    } else {
        let k = i - log_frames(d).len();
        lemma_in_packets(log.last().packets, k);
        log.len() - 1
    }
}

proof fn lemma_in_packets(ps: Seq<SpecOutPacket>, i: int)
    requires
        0 <= i < sent_frames(ps).len(),
    ensures
        exists|x: int, y: int| 0 <= x < ps.len() && 0 <= y < ps[x].frames.len() && #[trigger] ps[x].frames[y] == sent_frames(ps)[i],
    decreases ps.len(),
{
    let d = ps.drop_last();
    if i < sent_frames(d).len() {
        lemma_in_packets(d, i);
        let (x, y) = choose|x: int, y: int| 0 <= x < d.len() && 0 <= y < d[x].frames.len() && #[trigger] d[x].frames[y] == sent_frames(d)[i];
        assert(ps[x].frames[y] == sent_frames(ps)[i]);
    } else {
        assert(ps[ps.len() - 1].frames[i - sent_frames(d).len()] == sent_frames(ps)[i]);
    }
}

/// The GOAWAY that turns it away was among the bytes sent.
#[verifier::spinoff_prover]
proof fn lemma_turned_sent(h: Seq<Ev>, l: Life, a: Seq<Act>, id: u64) -> (gs: Seq<u64>)
    requires
        turned_away(h, l, a, id),
    ensures
        gs.len() > 0 && id >= gs.last(),
        l.out.contains_key(3),
        goaways_by(l.out[3], high(frames_out(h, a), 3), gs),
{
    hide(ctrl_preamble);
    let n = high(frames_out(h, a), 3);
    assert(l.out.contains_key(3));
    let gs = goaways_in(l.out[3], n);
    assert(h3_seen(h, l, a).goaways == gs);
    assert(goaways_by(l.out[3], n, Seq::empty()));
    lemma_goaways_in(l.out[3], n);
    gs
}

/// GOAWAYs sent are among those HTTP/3 has.
#[verifier::spinoff_prover]
proof fn lemma_sent_had(out: Seq<u8>, mine: Seq<u8>, gs: Seq<u64>, g: Seq<u64>)
    requires
        varints(gs),
        varints(g),
        mine == ctrl_preamble() + goaway_frames(g),
        mine.is_prefix_of(out),
        (ctrl_preamble() + goaway_frames(gs)).is_prefix_of(out),
        (ctrl_preamble() + goaway_frames(gs)).len() <= mine.len(),
    ensures
        gs.is_prefix_of(g),
{
    hide(ctrl_preamble);
    let (p, x, y) = (ctrl_preamble(), goaway_frames(gs), goaway_frames(g));
    assert(x =~= y.take(x.len() as int)) by {
        assert forall|i: int| 0 <= i < x.len() implies x[i] == y[i] by {
            assert((p + x)[p.len() + i] == out[p.len() + i]);
            assert((p + y)[p.len() + i] == out[p.len() + i]);
        }
    }
    lemma_first_goaways(gs, g);
}

/// A request that a GOAWAY we sent turns away is one HTTP/3 rejects.
#[verifier::spinoff_prover]
proof fn lemma_turned_rejected(h: Seq<Ev>, l: Life, a: Seq<Act>, v: SpecH3Server, id: u64)
    requires
        h3_ctrl_ok(v.h3),
        v.h3.v_ctrl_bytes().len() >= ctrl_preamble().len(),
        l.out.contains_key(3) && v.h3.v_ctrl_bytes().is_prefix_of(l.out[3]),
        high(frames_out(h, a), 3) <= v.h3.v_ctrl_bytes().len(),
        turned_away(h, l, a, id),
    ensures
        v_rejected_id(v.h3, id),
{
    hide(ctrl_preamble);
    let gs = lemma_turned_sent(h, l, a, id);
    lemma_ctrl_varints(v.h3);
    let g = v.h3.v_goaways();
    assert(v.h3.v_ctrl_bytes() == ctrl_preamble() + goaway_frames(g) && nonincreasing(g)) by {
        reveal(h3_ctrl_ok);
        assert(ctrl_preamble().len() > 0) by {
            reveal(ctrl_preamble);
        }
    }
    lemma_sent_had(l.out[3], v.h3.v_ctrl_bytes(), gs, g);
    assert(gs.last() == g[gs.len() - 1]);
    assert(g.last() <= g[gs.len() - 1]);
}

/// Our control stream as the slot has it: its life wrote the GOAWAYs HTTP/3 has, and sent no more of it than that.
pub open spec fn ctrl_as(m: Life, q: SpecQuicServer) -> bool {
    &&& h3_ctrl_ok(q.h3s.h3)
    &&& m.out.contains_key(3) && m.out[3] == q.h3s.h3.v_ctrl_bytes()
    &&& q.h3s.h3.v_ctrl_bytes().len() >= ctrl_preamble().len()
    &&& high_in(q.h3s.conn, 3) <= q.h3s.h3.v_ctrl_bytes().len()
}

#[verifier::spinoff_prover]
proof fn lemma_ctrl_as(h: Seq<Ev>, cfg: SpecConfig, m: Life, q: SpecQuicServer, l: Life, a: Seq<Act>)
    requires
        known(h, cfg, m, q),
        all_wrote(q, l, a),
        q.h3s.conn.v_phase_spec() is Open,
    ensures
        ctrl_as(m, q),
{
    let v = q.h3s;
    assert(h3s_held_ok(v) && m.out == out_of(q) && conn_replied(cfg, v)) by {
        reveal(known);
        reveal(crate::h3_run::held);
    }
    assert(v.v_emitted(3).len() >= ctrl_preamble().len() && all_from(out_of(q), sent_log(q))) by {
        reveal(all_wrote);
    }
    lemma_ctrl_wrote(cfg, q);
    lemma_ctrl_bound(q);
}

/// What was emitted on it.
#[verifier::spinoff_prover]
proof fn lemma_ctrl_wrote(cfg: SpecConfig, q: SpecQuicServer)
    requires
        conn_replied(cfg, q.h3s),
        q.h3s.conn.v_phase_spec() is Open,
        q.h3s.v_emitted(3).len() >= ctrl_preamble().len(),
    ensures
        out_of(q).contains_key(3),
        out_of(q)[3] == q.h3s.v_emitted(3),
        q.h3s.v_emitted(3) == q.h3s.h3.v_ctrl_bytes(),
{
    let v = q.h3s;
    assert(ctrl_preamble().len() > 0) by {
        reveal(ctrl_preamble);
    }
    assert((v.emitted)(3) == v.h3.v_ctrl_bytes()) by {
        reveal(conn_replied);
        reveal(quic::api_spec::h3s_ensures::h3s_own_at);
        assert(v.v_emitted(3) == (v.emitted)(3));
    }
    lemma_out_of(q);
}

#[verifier::spinoff_prover]
proof fn lemma_ctrl_bound(q: SpecQuicServer)
    requires
        h3s_held_ok(q.h3s),
        all_from(out_of(q), sent_log(q)),
        out_of(q).contains_key(3),
    ensures
        high_in(q.h3s.conn, 3) <= out_of(q)[3].len(),
{
    let v = q.h3s.conn;
    assert(resets_sized(v.v_out_log()) && v.v_out_log() == v.out_log) by {
        reveal(quic::h3s_resets::resets_ok);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(v);
    }
    lemma_ctrl_high(out_of(q), v.out_log);
}

/// A heard request that HTTP/3 rejects, and has not answered, is reset.
#[verifier::spinoff_prover]
proof fn lemma_rejected_cut(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, a: Seq<Act>, m: Life, id: u64)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < run.len(),
        run[k].slots.contains_key(c),
        known(h, cfg, m, run[k].slots[c].q),
        strip(a) == strip(m.acts),
        starts(a),
        starts(m.acts),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[k].slots[c].q.h3s.conn.streams.streams is Some,
        id % 4 == 0,
        h3_read(a, id).0 > 0,
        v_rejected_id(run[k].slots[c].q.h3s.h3, id),
    ensures
        run[k].slots[c].q.h3s.conn.streams.streams->0.send_reset(id),
{
    hide(server_ok_run);
    let q = run[k].slots[c].q;
    let v = q.h3s;
    assert(past_answered(v)) by {
        crate::parted::lemma_view(h, cfg, run, units, k);
    }
    assert(h3s_held_ok(v)) by {
        reveal(known);
        reveal(crate::h3_run::held);
    }
    lemma_same_read(h, a, m.acts, id);
    reveal(known);
    lemma_open_heard(h, cfg, m, q, id);
    assert(says_of(m.acts, q, id)) by {
        reveal(h3_at);
    }
    assert(quic::h3s_heard::heard_read(v, id)) by {
        reveal(quic::h3s_heard::h3s_heard_ok);
    }
    assert(v.v_heard(id).len() > 0);
    assert(v.v_emitted(id).len() == 0) by {
        if v.v_emitted(id).len() > 0 {
            assert(past(v, id));
            assert(id < v.h3.v_goaways()[v.h3.v_goaways().len() - 1]);
        }
    }
    lemma_left_rejected(v, id);
}

/// One such, at the view.
#[verifier::spinoff_prover]
proof fn lemma_turned_one(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, m: Life, id: u64)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        0 <= k < run.len(),
        run[k].slots.contains_key(c),
        turned_from(h, cfg, m, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c].q),
    ensures
        turned_heeded(h, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id),
{
    hide(server_ok_run);
    reveal(turned_heeded);
    let (l, a, q) = (ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c].q);
    if id % 4 == 0 && h3_read(a, id).0 > 0 && turned_away(h, l, a, id) {
        lemma_stop_logged(h, cfg, run, units, k, c, 3);
        lemma_turned_rejected(h, l, a, q.h3s, id);
        lemma_rejected_cut(h, cfg, run, units, k, c, a, m, id);
        lemma_cut_seen(h, cfg, ls, run, units, k, c, x, id);
    }
}

/// What `lemma_turned_one` goes from.
pub open spec fn turned_from(h: Seq<Ev>, cfg: SpecConfig, m: Life, l: Life, a: Seq<Act>, q: SpecQuicServer) -> bool {
    &&& leads(h, cfg, m, l, a, q)
    &&& ctrl_as(m, q)
    &&& m.out.contains_key(3) ==> l.out.contains_key(3) && m.out[3].is_prefix_of(l.out[3])
    &&& q.h3s.conn.v_phase_spec() is Open
    &&& q.h3s.conn.streams.streams is Some
}

#[verifier::spinoff_prover]
proof fn lemma_ctrl_prefix(w: World, ls: Seq<Life>, j: int)
    requires
        outs_as(w, ls),
        0 <= j < w.ls.len(),
    ensures
        w.ls[j].out.contains_key(3) ==> ls[j].out.contains_key(3) && w.ls[j].out[3].is_prefix_of(ls[j].out[3]),
{
}

#[verifier::spinoff_prover]
proof fn lemma_turned_ground(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr) -> (m: Life)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        run[k].hist == h,
        outs_as(led_of(run, units, k).0, ls),
    ensures
        0 <= k < run.len(),
        run[k].slots.contains_key(c),
        turned_from(h, cfg, m, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c].q),
{
    hide(server_ok_run);
    lemma_at_view(h, cfg, ls, run, units, k, c, x);
    assert(run.len() == units.len() + 1) by {
        reveal(server_ok_run);
    }
    let w = led_of(run, units, k).0;
    let j = w.who[c];
    let (l, a, m, q) = (ls[j], whole_of(run, units, k)[j], w.ls[j], run[k].slots[c].q);
    lemma_slot_wrote(h, cfg, ls, run, units, k, c, x);
    lemma_leads(h, cfg, ls, run, units, k, c, x);
    lemma_there(cfg, q, l, a);
    lemma_view_in(h, cfg, run, units, k);
    assert(run[k].slots.contains_key(c)) by {
        assert(w.who.dom().contains(c));
    }
    lemma_ctrl_as(h, cfg, m, q, l, a);
    assert(0 <= j < w.ls.len()) by {
        assert(w.who.contains_key(c));
    }
    lemma_ctrl_prefix(w, ls, j);
    m
}

/// So each request that a GOAWAY we sent turns away, we reset.
#[verifier::spinoff_prover]
proof fn lemma_turned_quiet(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        run[k].hist == h,
        outs_as(led_of(run, units, k).0, ls),
    ensures
        forall|id: u64| #[trigger] turned_heeded(h, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id),
{
    hide(server_ok_run);
    let m = lemma_turned_ground(h, cfg, ls, run, units, k, c, x);
    let (l, a) = (ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]);
    assert forall|id: u64| #[trigger] turned_heeded(h, l, a, id) by {
        lemma_turned_one(h, cfg, ls, run, units, k, c, x, m, id);
    }
}

/// A request read that HTTP/3 has not accepted: none, unless we reset it (`quic::h3s_quits` and `h3s_tops`).
#[verifier::spinoff_prover]
proof fn lemma_read_accepted(h: Seq<Ev>, cfg: SpecConfig, m: Life, q: SpecQuicServer, id: u64)
    requires
        known(h, cfg, m, q),
        q.h3s.conn.v_phase_spec() is Open,
        q.h3s.conn.streams.streams is Some,
        id % 4 == 0,
        h3_read(m.acts, id).0 > 0,
    ensures
        q.h3s.conn.streams.streams->0.send_reset(id) || q.h3s.started && h3s_accepted(q.h3s.h3, id),
{
    let v = q.h3s;
    reveal(known);
    lemma_open_heard(h, cfg, m, q, id);
    assert(says_of(m.acts, q, id)) by {
        reveal(h3_at);
    }
    assert(h3s_held_ok(v)) by {
        reveal(crate::h3_run::held);
    }
    assert(quic::h3s_heard::heard_read(v, id)) by {
        reveal(quic::h3s_heard::h3s_heard_ok);
    }
    assert(v.v_heard(id).len() > 0);
    let s = v.conn.streams.streams->0;
    assert(not_left(v, s, id)) by {
        reveal(h3s_quits_ok);
    }
    assert(top_one(v.h3, (v.emitted)(id), (v.heard)(id), id)) by {
        reveal(tops_ok);
    }
    assert(v.started && !v.h3.v_closed());
}

/// One such, at the view.
#[verifier::spinoff_prover]
proof fn lemma_kept_one(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, m: Life, id: u64)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        leads(h, cfg, m, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c].q),
        run[k].slots[c].q.h3s.conn.streams.streams is Some,
        never_excluded(run[k].slots[c].q, ls[led_of(run, units, k).0.who[c]]),
    ensures
        kept_heeded(h, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id),
{
    hide(server_ok_run);
    reveal(kept_heeded);
    let (l, a, q) = (ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c].q);
    if id % 4 == 0 && h3_read(a, id).0 > 0 && kept_out_by(l, id) {
        lemma_at_view(h, cfg, ls, run, units, k, c, x);
        lemma_same_read(h, a, m.acts, id);
        lemma_read_accepted(h, cfg, m, q, id);
        reveal(never_excluded);
        lemma_cut_seen(h, cfg, ls, run, units, k, c, x, id);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_kept_quiet(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        run[k].hist == h,
        outs_as(led_of(run, units, k).0, ls),
        never_excluded(run[k].slots[c].q, ls[led_of(run, units, k).0.who[c]]),
    ensures
        forall|id: u64| #[trigger] kept_heeded(h, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id),
{
    hide(server_ok_run);
    let (l, a, q) = (ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c].q);
    lemma_at_view(h, cfg, ls, run, units, k, c, x);
    let w = led_of(run, units, k).0;
    lemma_slot_wrote(h, cfg, ls, run, units, k, c, x);
    lemma_leads(h, cfg, ls, run, units, k, c, x);
    lemma_there(cfg, q, l, a);
    let m = w.ls[w.who[c]];
    assert forall|id: u64| #[trigger] kept_heeded(h, l, a, id) by {
        lemma_kept_one(h, cfg, ls, run, units, k, c, x, m, id);
    }
}

/// The client reset a stream, all of which HTTP/3 has read with no error: a request, then, that is owed its response.
proof fn lemma_whole_owed(h: Seq<Ev>, cfg: SpecConfig, m: Life, q: SpecQuicServer, id: u64)
    requires
        known(h, cfg, m, q),
        q.h3s.conn.v_phase_spec() is Open,
        id % 4 == 0,
        h3s_read(q.h3s, id).1,
        h3::conn::req_err(q.h3s.v_heard(id), true) is None,
    ensures
        owed_reply(h, cfg, m.acts, id) is Some,
{
    reveal(known);
    lemma_open_heard(h, cfg, m, q, id);
    h3::api_spec::h3_own::lemma_whole_asks(q.h3s.v_heard(id));
    lemma_reply_cases(cfg, q.h3s.v_heard(id));
}

/// So of the acts, once the connection did.
proof fn lemma_cut_seen(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, id: u64)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        run[k].slots[c].q.h3s.conn.streams.streams matches Some(s) && s.send_reset(id),
        id % 4 == 0,
    ensures
        cut_out(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id),
{
    hide(server_ok_run);
    lemma_view_stops(h, cfg, ls, run, units, k, c, x, id);
    if cut_told(run[k].slots[c].q.h3s.conn, id) {
        lemma_cut_out(h, cfg, ls, run, units, k, c, x, id);
    } else {
        let _ = lemma_end_out(h, cfg, ls, run, units, k, c, x, id);
    }
}

/// What HTTP/3 had read there, the acts `a` say as those of `m` do.
pub proof fn lemma_same_read(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, id: u64)
    requires
        strip(a) == strip(b),
        starts(a),
        starts(b),
    ensures
        h3_read(a, id) == h3_read(b, id),
        stream_error(h, a, id) == stream_error(h, b, id),
        frames_in(h, a) == frames_in(h, b),
{
    crate::strip::lemma_blind(h, a);
    crate::strip::lemma_blind(h, b);
    crate::blind::lemma_blind_reads(a, id, Level::Initial);
    crate::blind::lemma_blind_reads(b, id, Level::Initial);
    reveal(stream_error);
}

/// The client reset the stream: at rest HTTP/3 knows, or has read it to its end; so the connection reset it, or it is owed its response.
proof fn lemma_gone_cut(h: Seq<Ev>, cfg: SpecConfig, m: Life, q: SpecQuicServer, id: u64)
    requires
        known(h, cfg, m, q),
        fed(cfg, q),
        q.h3s.conn.v_phase_spec() is Open,
        q.h3s.conn.v_owed_clear(),
        q.tls.hs.phase is Complete,
        q.h3s.conn.streams.streams is Some,
        rst_in(logs(q.h3s.conn).1, id),
        id % 4 == 0,
        h3_read(m.acts, id).0 > 0,
        !answered(h, cfg, m, m.acts, id),
    ensures
        q.h3s.conn.streams.streams->0.send_reset(id) || owed_reply(h, cfg, m.acts, id) is Some,
{
    let _ = lemma_clear(cfg, q);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_events_spec(q.h3s.conn);
    lemma_reset_fed(q.h3s, id);
    lemma_gone_read(h, cfg, m, q, id);
}

proof fn lemma_gone_read(h: Seq<Ev>, cfg: SpecConfig, m: Life, q: SpecQuicServer, id: u64)
    requires
        known(h, cfg, m, q),
        q.h3s.conn.v_phase_spec() is Open,
        q.h3s.conn.streams.streams is Some,
        quic::h3s_rxall::rx_over(fed_of(q.h3s, id)),
        fed_of(q.h3s, id).last() is Reset || h3s_read(q.h3s, id).1,
        id % 4 == 0,
        h3_read(m.acts, id).0 > 0,
        !answered(h, cfg, m, m.acts, id),
    ensures
        q.h3s.conn.streams.streams->0.send_reset(id) || owed_reply(h, cfg, m.acts, id) is Some,
{
    hide(h3::request::rfc_request_stream);
    if cut_due(q.h3s, id) {
        lemma_was_cut(h, cfg, m, q, id);
    } else {
        lemma_whole_owed(h, cfg, m, q, id);
    }
}

/// ... at the view.
#[verifier::spinoff_prover]
proof fn lemma_view_gone(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, m: Life, id: u64)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        known(h, cfg, m, run[k].slots[c].q),
        run[k].slots[c].q.h3s.conn.streams.streams is Some,
        reset_by(frames_in(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]]), id),
        id % 4 == 0,
        h3_read(m.acts, id).0 > 0,
        !answered(h, cfg, m, m.acts, id),
    ensures
        cut_out(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id) || owed_reply(h, cfg, m.acts, id) is Some,
{
    hide(server_ok_run);
    let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
    lemma_view_phase(h, cfg, ls, run, units, k, c, x);
    lemma_view_frames(h, cfg, run, units, k, c);
    assert(crate::h3_run::bare(frames_in(h, a)) =~= bare(frames_in(h, a)));
    lemma_bare_reset(frames_in(h, a), id);
    lemma_gone_cut(h, cfg, m, run[k].slots[c].q, id);
    if !(owed_reply(h, cfg, m.acts, id) is Some) {
        lemma_cut_seen(h, cfg, ls, run, units, k, c, x, id);
    }
}

proof fn lemma_view_error(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, m: Life, id: u64)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        known(h, cfg, m, run[k].slots[c].q),
        run[k].slots[c].q.h3s.conn.streams.streams is Some,
        id % 4 == 0,
        h3_read(m.acts, id).0 > 0 || h3_read(m.acts, id).1,
        !answered(h, cfg, m, m.acts, id),
        stream_error(h, m.acts, id),
    ensures
        cut_out(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id),
{
    hide(server_ok_run);
    lemma_was_cut(h, cfg, m, run[k].slots[c].q, id);
    lemma_cut_seen(h, cfg, ls, run, units, k, c, x, id);
}

proof fn lemma_errors_quiet(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, m: Life, id: u64)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        leads(h, cfg, m, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c].q),
        run[k].slots[c].q.h3s.conn.streams.streams is Some,
        reply_there(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id),
    ensures
        error_heeded(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id),
        drop_heeded(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id),
{
    hide(server_ok_run);
    let j = led_of(run, units, k).0.who[c];
    let (l, a, q) = (ls[j], whole_of(run, units, k)[j], run[k].slots[c].q);
    let gone = reset_by(frames_in(h, a), id);
    if id % 4 == 0 && (h3_read(a, id).0 > 0 || h3_read(a, id).1) && !answered(h, cfg, l, a, id) && (stream_error(h, a, id) || gone && h3_read(a, id).0 > 0) {
        if m.out.contains_key(id) {
            assert(l.out[id] == m.out[id]);
        }
        lemma_same_owed(h, cfg, l, m, a, id);
        lemma_same_read(h, a, m.acts, id);
        if stream_error(h, a, id) {
            lemma_view_error(h, cfg, ls, run, units, k, c, x, m, id);
        } else {
            lemma_view_gone(h, cfg, ls, run, units, k, c, x, m, id);
        }
    }
}

/// We stopped a stream with nothing written: the acts have it; or the client had its end, so there was something.
proof fn lemma_cut_quiet(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, m: Life, id: u64)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        known(h, cfg, m, run[k].slots[c].q),
        logged(run[k].slots[c].q.h3s.conn),
        cut_off(run[k].slots[c].q, id),
        id % 4 == 0,
    ensures
        reset_by(frames_out(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]]), id) || answered(h, cfg, m, m.acts, id),
{
    hide(server_ok_run);
    let q = run[k].slots[c].q;
    let v = q.h3s.conn;
    lemma_view_stops(h, cfg, ls, run, units, k, c, x, id);
    if cut_told(v, id) {
        lemma_cut_out(h, cfg, ls, run, units, k, c, x, id);
    } else {
        lemma_end_wrote(h, cfg, m, q, id);
    }
}

/// The client had the end of a stream: it was written.
proof fn lemma_end_wrote(h: Seq<Ev>, cfg: SpecConfig, m: Life, q: SpecQuicServer, id: u64)
    requires
        known(h, cfg, m, q),
        logged(q.h3s.conn),
        q.h3s.conn.v_phase_spec() is Open,
        end_heard(q.h3s.conn, id),
        id % 4 == 0,
    ensures
        answered(h, cfg, m, m.acts, id),
{
    let v = q.h3s.conn;
    let g = choose|g: RecFrame| #[trigger] got_once(v, g) && has_end(g, id);
    reveal(logged);
    assert(stays(v.ld, g));
    let s = logs(v).2;
    let i = choose|i: int| 0 <= i < s.len() && desc_spec(#[trigger] s[i]) == Some(g);
    assert(v.v_out_log() == v.out_log) by {
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(v);
    }
    reveal(known);
    lemma_log_piece(out_of(q), v.out_log, i);
    lemma_out_of(q);
    lemma_wrote_replied(h, cfg, m, q, id);
}

#[verifier::spinoff_prover]
proof fn lemma_reply_there(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, m: Life, id: u64)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        known(h, cfg, m, run[k].slots[c].q),
        strip(whole_of(run, units, k)[led_of(run, units, k).0.who[c]]) == strip(m.acts),
        starts(whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
        starts(m.acts),
        id % 4 == 0 && m.out.contains_key(id) ==> ls[led_of(run, units, k).0.who[c]].out.contains_key(id) && ls[led_of(run, units, k).0.who[c]].out[id]
            == m.out[id],
        all_wrote(run[k].slots[c].q, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
        logged(run[k].slots[c].q.h3s.conn),
        !h3s_flush_due(run[k].slots[c].q.h3s),
        run[k].slots[c].q.h3s.conn.streams.streams is Some,
        reply_kept(h, cfg, m, run[k].slots[c].q, id),
    ensures
        reply_there(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id),
{
    hide(server_ok_run);
    let j = led_of(run, units, k).0.who[c];
    let (l, a, q) = (ls[j], whole_of(run, units, k)[j], run[k].slots[c].q);
    if owed_reply(h, cfg, a, id) is Some {
        lemma_same_owed(h, cfg, l, m, a, id);
        if answered(h, cfg, m, m.acts, id) {
        } else if q.h3s.pending.len() > 0 {
            lemma_pending_clogs(h, cfg, ls, run, units, k, c, x, m);
        } else {
            lemma_cut_quiet(h, cfg, ls, run, units, k, c, x, m, id);
        }
    }
}

/// `replies_at` of the run cut at unit `k`.
pub proof fn lemma_cut_replies(cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, r2: Seq<SpecServer>, u2: Seq<Unit>, k: int, c: ConnId)
    requires
        replies_at(cfg, run, units, k, c),
        r2[k] == run[k],
        led_of(r2, u2, k) == led_of(run, units, k),
    ensures
        replies_at(cfg, r2, u2, k, c),
{
    reveal(replies_at);
}

/// The life `m` that the slot leads at the view: its acts are the whole ones but for recovery's, and `l` has its answers.
pub open spec fn leads(h: Seq<Ev>, cfg: SpecConfig, m: Life, l: Life, a: Seq<Act>, q: SpecQuicServer) -> bool {
    &&& known(h, cfg, m, q)
    &&& strip(a) == strip(m.acts) && starts(a) && starts(m.acts)
    &&& forall|id: u64| id % 4 == 0 && #[trigger] m.out.contains_key(id) ==> l.out.contains_key(id) && l.out[id] == m.out[id]
}

#[verifier::spinoff_prover]
pub proof fn lemma_leads(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        run[k].hist == h,
        outs_as(led_of(run, units, k).0, ls),
    ensures
        ({
            let w = led_of(run, units, k).0;
            leads(h, cfg, w.ls[w.who[c]], ls[w.who[c]], whole_of(run, units, k)[w.who[c]], run[k].slots[c].q)
        }),
{
    hide(server_ok_run);
    let w = led_of(run, units, k).0;
    let j = w.who[c];
    let (l, a, m) = (ls[j], whole_of(run, units, k)[j], w.ls[j]);
    lemma_view_in(h, cfg, run, units, k);
    lemma_view_phase(h, cfg, ls, run, units, k, c, x);
    assert(run[k].cfg == cfg) by {
        reveal(view_good);
    }
    assert(run[k].slots.contains_key(c)) by {
        assert(w.who.dom().contains(c));
    }
    lemma_slot_known(h, cfg, run, units, k, c);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    assert(strip(a) == strip(m.acts) && starts(a) && starts(m.acts)) by {
        reveal(wholes);
        assert(ticks_ok(run[k].hist, m));
    }
    assert forall|id: u64| id % 4 == 0 && #[trigger] m.out.contains_key(id) implies l.out.contains_key(id) && l.out[id] == m.out[id] by {
        assert(w.ls[j].out.contains_key(id));
    }
}

pub proof fn lemma_replies_quiet(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        run[k].hist == h,
        outs_as(led_of(run, units, k).0, ls),
        replies_at(cfg, run, units, k, c),
        !h3s_flush_due(run[k].slots[c].q.h3s),
        never_excluded(run[k].slots[c].q, ls[led_of(run, units, k).0.who[c]]),
    ensures
        replies_quiet(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
{
    hide(server_ok_run);
    lemma_at_view(h, cfg, ls, run, units, k, c, x);
    let w = led_of(run, units, k).0;
    let j = w.who[c];
    let (l, a, m, q) = (ls[j], whole_of(run, units, k)[j], w.ls[j], run[k].slots[c].q);
    lemma_slot_wrote(h, cfg, ls, run, units, k, c, x);
    lemma_logged(h, cfg, ls, run, units, k, c, x);
    lemma_leads(h, cfg, ls, run, units, k, c, x);
    lemma_there(cfg, q, l, a);
    assert(replies_kept(h, cfg, m, q)) by {
        reveal(replies_at);
    }
    lemma_turned_quiet(h, cfg, ls, run, units, k, c, x);
    lemma_kept_quiet(h, cfg, ls, run, units, k, c, x);
    reveal(replies_quiet);
    assert forall|id: u64| #[trigger] stop_heeded(h, a, id) by {
        lemma_stop_quiet(h, cfg, ls, run, units, k, c, x, id);
    }
    assert forall|id: u64| #[trigger] reply_there(h, cfg, l, a, id) by {
        assert(reply_kept(h, cfg, m, q, id)) by {
            reveal(replies_kept);
        }
        lemma_reply_there(h, cfg, ls, run, units, k, c, x, m, id);
    }
    assert forall|id: u64| #[trigger] error_heeded(h, cfg, l, a, id) by {
        assert(reply_there(h, cfg, l, a, id));
        lemma_errors_quiet(h, cfg, ls, run, units, k, c, x, m, id);
    }
    assert forall|id: u64| #[trigger] drop_heeded(h, cfg, l, a, id) by {
        assert(reply_there(h, cfg, l, a, id));
        lemma_errors_quiet(h, cfg, ls, run, units, k, c, x, m, id);
    }
}

/// A connection with HTTP/3 begun has its streams.
pub proof fn lemma_there(cfg: SpecConfig, q: SpecQuicServer, l: Life, a: Seq<Act>)
    requires
        all_wrote(q, l, a),
        q.h3s.conn.v_phase_spec() is Open,
    ensures
        q.h3s.conn.streams.streams is Some,
{
    reveal(all_wrote);
    reveal(h3s_bytes_ok);
    assert(quic::h3_server_api::h3s_bytes_on(q.h3s, 3));
    assert(ctrl_preamble().len() > 0);
}

/// So no response is owed, and no reset the client asked for that is not one we sent.
pub proof fn lemma_reply_paid(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64)
    requires
        replies_quiet(h, cfg, l, a),
        !all_busy(h, cfg, l, a),
    ensures
        !owes(h, cfg, l, a, until, Duty::Reply(id)),
{
    reveal(replies_quiet);
    assert(reply_there(h, cfg, l, a, id));
}

pub proof fn lemma_stop_paid(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64)
    requires
        replies_quiet(h, cfg, l, a),
        crate::home_reset::cuts_quiet(h, a),
        reset_by(frames_out(h, a), id) || stopped_by(frames_in(h, a), id) || cut_ground(h, cfg, l, a, id) || (turned_away(h, l, a, id)
            || turns_away(h, l, a, id)) && h3_read(a, id).0 > 0,
    ensures
        !owes_reset(h, cfg, l, a, id),
{
    reveal(replies_quiet);
    assert(turned_heeded(h, l, a, id));
    reveal(turned_heeded);
    assert(kept_heeded(h, l, a, id));
    reveal(kept_heeded);
    reveal(turns_away);
    reveal(cut_ground);
    assert(stop_heeded(h, a, id));
    assert(reply_there(h, cfg, l, a, id));
    assert(error_heeded(h, cfg, l, a, id));
    assert(drop_heeded(h, cfg, l, a, id));
    if reset_by(frames_out(h, a), id) {
        crate::home_reset::lemma_cut_paid(h, cfg, l, a, id);
    }
}

} // verus!
