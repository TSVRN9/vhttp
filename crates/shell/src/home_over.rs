//! RFC 9000 §4.6, at a wait of a client that stayed at one address: it may open more request streams once fewer than half as many as at
//! first are not over (`lemma_opens_quiet`). A stream that is over by the statement (`stream_over`) has left the transport
//! (`lemma_over_left`), so its credit went back; and the limit told is no nearer than half a window to the streams that have not
//! (`quic::h3s_over::lemma_streams_left`).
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
use crate::home_short::*;
#[cfg(verus_keep_ghost)]
use quic::h3s_new::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::grants::{end_on as end_of, rfc_high, rfc_high_all};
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

use crate::home_replies::*;
#[cfg(verus_keep_ghost)]
use quic::h3s_over::*;
#[cfg(verus_keep_ghost)]
use quic::h3s_rest::lemma_all_read;
#[cfg(verus_keep_ghost)]
use quic::rfc_close::streams_limit;
#[cfg(verus_keep_ghost)]
use quic::streams::{fin_in, Streams};
#[cfg(verus_keep_ghost)]
use quic::h3_server_api::{h3s_asked, h3s_held_at, h3s_req_due};
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_ensures::h3s_answers;

verus! {

/// The view at a wait: of a client that stayed, everything sent, and the glue with nothing it could still do.
pub open spec fn waits_over(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, m: Life) -> bool {
    let j = led_of(run, units, k).0.who[c];
    let (l, a, q) = (ls[j], whole_of(run, units, k)[j], run[k].slots[c].q);
    &&& sent_all(h, cfg, ls, run, units, k, c, x)
    &&& known(h, cfg, m, q)
    &&& strip(a) == strip(m.acts)
    &&& all_wrote(q, l, a)
    &&& logged(q.h3s.conn)
    &&& !h3s_flush_due(q.h3s) && !h3s_req_due(q.h3s)
    &&& q.h3s.conn.streams.streams is Some
}

/// The connection's part, as `quic::h3s_over::lemma_req_gone` takes it.
#[verifier::spinoff_prover]
proof fn lemma_slot_over(h: Seq<Ev>, cfg: SpecConfig, m: Life, q: SpecQuicServer) -> (c0: SpecConn)
    requires
        fed(cfg, q),
        known(h, cfg, m, q),
        q.h3s.conn.v_phase_spec() is Open,
        q.h3s.conn.v_owed_clear(),
        q.tls.hs.phase is Complete,
        slot_done(q),
        crate::dropped::slot_sound(q),
        !given_up(q.h3s.conn.ld.now_state(), PacketKind::OneRtt),
        q.h3s.conn.streams.streams is Some,
    ensures
        told_all(q.h3s.conn, q.h3s.conn.streams.streams->0),
        c0.streams.streams is None,
        conn_rx_run(c0, q.h3s.conn, logs(q.h3s.conn).1),
        q.h3s.conn.streams.events.len() == 0,
        q.h3s.conn.v_events_spec().len() == 0,
        !q.h3s.conn.v_stream_backlog(),
        tp_rest(logs(q.h3s.conn).0, cfg.params@),
        quic::h3_server_api::h3s_held_ok(q.h3s) && h3s_asked(q.h3s),
        !q.h3s.h3.v_closed(),
        q.h3s.parts == Set::<u64>::empty(),
        conn_replied(cfg, q.h3s),
{
    let c0 = lemma_clear(cfg, q);
    assert(q.h3s.conn.ld.now_state().v.space_gen[2] == 0) by {
        reveal(given_up);
    }
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_events_spec(q.h3s.conn);
    reveal(known);
    reveal(crate::h3_run::held);
    reveal(conn_replied);
    assert(quictls::api::qs_inv(q)) by {
        reveal(crate::dropped::slot_sound);
    }
    c0
}

/// The client reset the stream, or all it sent there is here: it is read.
#[verifier::spinoff_prover]
proof fn lemma_read_there(c0: SpecConn, v: quic::api_spec::h3s_view::SpecH3Server, g: Seq<Fr>, id: u64)
    requires
        clear(v.conn),
        c0.streams.streams is None,
        conn_rx_run(c0, v.conn, logs(v.conn).1),
        v.conn.v_events_spec().len() == 0,
        !v.conn.v_stream_backlog(),
        logs(v.conn).1 == bare(g),
        reset_by(g, id) || exists|n: nat| #[trigger] ended_at(g, id, n) && bytes_in(g, id).len() == n,
    ensures
        read_over(v, id),
{
    lemma_bare_reset(g, id);
    assert(bare(g) =~= crate::h3_run::bare(g));
    if !reset_by(g, id) && !h3s_read(v, id).1 {
        let n = choose|n: nat| #[trigger] ended_at(g, id, n) && bytes_in(g, id).len() == n;
        assert(bare(g) =~= crate::h3_run::bare(g));
        lemma_bare_end(g, id, n);
        lemma_here_len(g, id);
        assert(!quic::streams::cut_off(quic::recv_stream::rfc_recv(id, 0, Seq::empty()), bare(g), id)) by {
            reveal(quic::streams::cut_off);
        }
        lemma_all_read(c0, v, logs(v.conn).1, id);
        assert(h3s_read(v, id).0 == n);
    }
}

/// The client acknowledged our reset of the stream.
#[verifier::spinoff_prover]
proof fn lemma_cut_reached(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, id: u64)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        reached_them(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], |y: Fr| y.f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id),
    ensures
        sent_over(run[k].slots[c].q.h3s.conn, id),
{
    hide(server_ok_run);
    let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
    let fo = frames_out(h, a);
    let p = |y: Fr| y.f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id;
    let i = choose|i: int| 0 <= i < fo.len() && p(#[trigger] fo[i]) && is_acked(a, fo[i].k, fo[i].pn);
    let g = lemma_reached_frame(h, cfg, ls, run, units, k, c, x, i);
    let (code, final_size) = (g->ResetStream_code, g->ResetStream_final_size);
    assert(g == (RecFrame::ResetStream { id, code, final_size }));
    assert(got_once(run[k].slots[c].q.h3s.conn, RecFrame::ResetStream { id, code, final_size }));
}

/// The client acknowledged byte `o` of the stream, or its end there.
#[verifier::spinoff_prover]
proof fn lemma_part_reached(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, id: u64, o: nat)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        all_from(out_of(run[k].slots[c].q), sent_log(run[k].slots[c].q)),
        byte_reached(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id, o),
    ensures
        o < run[k].slots[c].q.h3s.v_emitted(id).len() ==> byte_heard(run[k].slots[c].q.h3s.conn, id, o),
        o == run[k].slots[c].q.h3s.v_emitted(id).len() ==> exists|g: RecFrame| #[trigger] got_once(run[k].slots[c].q.h3s.conn, g) && has_end(g, id),
{
    hide(server_ok_run);
    let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
    let q = run[k].slots[c].q;
    let v = q.h3s.conn;
    let fo = frames_out(h, a);
    let i = choose|i: int| 0 <= i < fo.len() && (|y: Fr| covers(y, id, o))(#[trigger] fo[i]) && is_acked(a, fo[i].k, fo[i].pn);
    lemma_view_frames(h, cfg, run, units, k, c);
    assert(bare(fo)[i] == fo[i].f);
    assert(v.v_out_log() == v.out_log) by {
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(v);
    }
    lemma_log_piece(out_of(q), v.out_log, i);
    lemma_out_of(q);
    let g = lemma_reached_frame(h, cfg, ls, run, units, k, c, x, i);
    lemma_got_bytes(v, g, id);
    if o < q.h3s.v_emitted(id).len() {
        assert(has_byte(g, id, o));
    }
}

/// A frame that recovery holds or that was acknowledged is in a packet neither acknowledged nor lost, or was acknowledged.
#[verifier::spinoff_prover]
proof fn lemma_stays_flies(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, g: RecFrame)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        stays(run[k].slots[c].q.h3s.conn.ld, g),
    ensures
        got_once(run[k].slots[c].q.h3s.conn, g) || flies_with(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], |y: Fr| desc_spec(y.f) == Some(g)),
{
    hide(server_ok_run);
    let j = led_of(run, units, k).0.who[c];
    let r = run[k].slots[c].q.h3s.conn.ld;
    lemma_view_phase(h, cfg, ls, run, units, k, c, x);
    lemma_seen_all(h, cfg, ls, run, units, k, c, x);
    if carry(r.now_state(), Claim::Is(g)) {
        lemma_carry_kept(h, cfg, ls[j], whole_of(run, units, k)[j], r, run[k].slots[c].addrs, x, g);
    }
}

/// What a packet on its way carries by its descriptor, it carries.
proof fn lemma_flies_as(h: Seq<Ev>, a: Seq<Act>, g: RecFrame, p: spec_fn(Fr) -> bool)
    requires
        flies_with(h, a, |y: Fr| desc_spec(y.f) == Some(g)),
        forall|i: int| 0 <= i < frames_out(h, a).len() && desc_spec((#[trigger] frames_out(h, a)[i]).f) == Some(g) ==> p(frames_out(h, a)[i]),
    ensures
        flies_with(h, a, p),
{
    let fo = frames_out(h, a);
    let i = choose|i: int| 0 <= i < fo.len() && (|y: Fr| desc_spec(y.f) == Some(g))(#[trigger] fo[i]) && !is_acked(a, fo[i].k, fo[i].pn) && !is_lost(a, fo[i].k, fo[i].pn);
    assert(p(fo[i]));
}

proof fn lemma_cut_flies(h: Seq<Ev>, a: Seq<Act>, v: SpecConn, id: u64, g: RecFrame)
    requires
        got_once(v, g) || flies_with(h, a, |y: Fr| desc_spec(y.f) == Some(g)),
        g matches RecFrame::ResetStream { id: d, .. } && d == id,
        !flies_with(h, a, |y: Fr| y.f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id),
    ensures
        sent_over(v, id),
{
    if !got_once(v, g) {
        lemma_flies_as(h, a, g, |y: Fr| y.f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id);
    }
    assert(got_once(v, RecFrame::ResetStream { id, code: g->ResetStream_code, final_size: g->ResetStream_final_size }));
}

/// A frame with the end of stream `id` on its way carries the end of what was written.
proof fn lemma_end_flies(h: Seq<Ev>, a: Seq<Act>, q: SpecQuicServer, id: u64, g: RecFrame)
    requires
        flies_with(h, a, |y: Fr| desc_spec(y.f) == Some(g)),
        has_end(g, id),
        bare(frames_out(h, a)) == logs(q.h3s.conn).2,
        all_from(out_of(q), sent_log(q)),
        q.h3s.v_emitted(id).len() > 0,
    ensures
        flies_with(h, a, |y: Fr| covers(y, id, q.h3s.v_emitted(id).len())),
{
    let (fo, v) = (frames_out(h, a), q.h3s.conn);
    let p = |y: Fr| covers(y, id, q.h3s.v_emitted(id).len());
    assert(v.v_out_log() == v.out_log) by {
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(v);
    }
    lemma_out_of(q);
    assert forall|n: int| 0 <= n < fo.len() && desc_spec((#[trigger] fo[n]).f) == Some(g) implies p(fo[n]) by {
        assert(bare(fo)[n] == fo[n].f);
        lemma_log_piece(out_of(q), v.out_log, n);
    }
    lemma_flies_as(h, a, g, p);
}

/// The slot's connection owes nothing, and has not given up its packets.
#[verifier::spinoff_prover]
proof fn lemma_view_clear(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
    ensures
        clear(run[k].slots[c].q.h3s.conn),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[k].slots[c].q.h3s.conn.ld.now_state().v.space_gen[2] == 0,
{
    hide(server_ok_run);
    lemma_view_phase(h, cfg, ls, run, units, k, c, x);
    let _ = lemma_clear(cfg, run[k].slots[c].q);
    reveal(crate::dropped::slot_sound);
    reveal(given_up);
}

/// The client has our reset of the stream, by an acknowledgement in time or late.
#[verifier::spinoff_prover]
proof fn lemma_cut_there(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, id: u64)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        reset_by(frames_out(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]]), id),
        they_have(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], |y: Fr| y.f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id),
    ensures
        sent_over(run[k].slots[c].q.h3s.conn, id),
{
    hide(sent_all);
    let (a, q) = (whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c].q);
    let v = q.h3s.conn;
    let p = |y: Fr| y.f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id;
    if reached_them(h, a, p) {
        lemma_cut_reached(h, cfg, ls, run, units, k, c, x, id);
    } else if cut_told(v, id) {
        lemma_view_clear(h, cfg, ls, run, units, k, c, x);
        let g = lemma_cut_stays(v, id);
        lemma_stays_flies(h, cfg, ls, run, units, k, c, x, g);
        lemma_cut_flies(h, a, v, id, g);
    } else {
        assert(bare(frames_out(h, a)) == logs(v).2) by {
            reveal(sent_all);
            lemma_view_frames(h, cfg, run, units, k, c);
        }
        lemma_bare_reset(frames_out(h, a), id);
        assert(bare(frames_out(h, a)) =~= crate::h3_run::bare(frames_out(h, a)));
        assert(cut_past(v, id));
    }
}

/// ... and byte `o` of a stream we did not reset, whose `i`-th frame ends past it.
#[verifier::spinoff_prover]
proof fn lemma_byte_late(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, id: u64, o: nat, i: int)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        !reset_by(frames_out(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]]), id),
        !flies_with(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], |y: Fr| covers(y, id, o)),
        0 <= i < logs(run[k].slots[c].q.h3s.conn).2.len(),
        quic::api_spec::grants::stream_of(logs(run[k].slots[c].q.h3s.conn).2[i]) == Some(id),
        o < end_of(logs(run[k].slots[c].q.h3s.conn).2[i], id),
    ensures
        byte_heard(run[k].slots[c].q.h3s.conn, id, o),
{
    hide(sent_all);
    let (a, q) = (whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c].q);
    let v = q.h3s.conn;
    lemma_view_clear(h, cfg, ls, run, units, k, c, x);
    let g = lemma_byte_kept(v, id, i, o);
    lemma_never_cut(h, cfg, ls, run, units, k, c, x, id);
    lemma_stays_flies(h, cfg, ls, run, units, k, c, x, g);
    if !got_once(v, g) {
        lemma_flies_as(h, a, g, |y: Fr| covers(y, id, o));
    }
    lemma_got_bytes(v, g, id);
    assert(has_byte(g, id, o));
}

/// Of a stream none of whose frames resets it the client was told no reset.
#[verifier::spinoff_prover]
proof fn lemma_never_cut(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, id: u64)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        !reset_by(frames_out(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]]), id),
    ensures
        !cut_told(run[k].slots[c].q.h3s.conn, id),
{
    hide(server_ok_run);
    let (a, v) = (whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c].q.h3s.conn);
    if cut_told(v, id) {
        let (code, final_size) = choose|code: u64, final_size: u64| #[trigger] says_told(v, RecFrame::ResetStream { id, code, final_size });
        lemma_told_out(h, cfg, ls, run, units, k, c, x, RecFrame::ResetStream { id, code, final_size });
        lemma_reset_kept(h, a, id, code, final_size);
    }
}

/// ... and the end of one whose `i`-th frame ends where the response does.
#[verifier::spinoff_prover]
proof fn lemma_end_late(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, id: u64, i: int)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        !reset_by(frames_out(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]]), id),
        !flies_with(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], |y: Fr| covers(y, id, run[k].slots[c].q.h3s.v_emitted(id).len())),
        all_from(out_of(run[k].slots[c].q), sent_log(run[k].slots[c].q)),
        h3s_bytes_ok(run[k].slots[c].q.h3s),
        !h3s_flush_due(run[k].slots[c].q.h3s),
        id % 4 == 0,
        !run[k].slots[c].q.h3s.parts.contains(id),
        0 < run[k].slots[c].q.h3s.v_emitted(id).len() <= VARINT_MAX,
        0 <= i < logs(run[k].slots[c].q.h3s.conn).2.len(),
        quic::api_spec::grants::stream_of(logs(run[k].slots[c].q.h3s.conn).2[i]) == Some(id),
        end_of(logs(run[k].slots[c].q.h3s.conn).2[i], id) == run[k].slots[c].q.h3s.v_emitted(id).len(),
    ensures
        exists|g: RecFrame| #[trigger] got_once(run[k].slots[c].q.h3s.conn, g) && has_end(g, id),
{
    hide(sent_all);
    let (a, q) = (whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c].q);
    let v = q.h3s.conn;
    let o = q.h3s.v_emitted(id).len();
    lemma_view_clear(h, cfg, ls, run, units, k, c, x);
    let g = lemma_last_kept(q.h3s, id, i);
    lemma_never_cut(h, cfg, ls, run, units, k, c, x, id);
    lemma_stays_flies(h, cfg, ls, run, units, k, c, x, g);
    if !got_once(v, g) {
        assert(bare(frames_out(h, a)) == logs(v).2) by {
            reveal(sent_all);
            lemma_view_frames(h, cfg, run, units, k, c);
        }
        lemma_end_flies(h, a, q, id, g);
    }
}

/// The client has byte `o` of a stream we did not reset, or its end there; the stream's `i`-th frame ends with the response.
#[verifier::spinoff_prover]
proof fn lemma_part_there(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, id: u64, o: nat, i: int)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        !reset_by(frames_out(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]]), id),
        byte_there(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id, o),
        all_from(out_of(run[k].slots[c].q), sent_log(run[k].slots[c].q)),
        h3s_bytes_ok(run[k].slots[c].q.h3s),
        !h3s_flush_due(run[k].slots[c].q.h3s),
        id % 4 == 0,
        !run[k].slots[c].q.h3s.parts.contains(id),
        0 < run[k].slots[c].q.h3s.v_emitted(id).len() <= VARINT_MAX,
        o <= run[k].slots[c].q.h3s.v_emitted(id).len(),
        0 <= i < logs(run[k].slots[c].q.h3s.conn).2.len(),
        quic::api_spec::grants::stream_of(logs(run[k].slots[c].q.h3s.conn).2[i]) == Some(id),
        end_of(logs(run[k].slots[c].q.h3s.conn).2[i], id) == run[k].slots[c].q.h3s.v_emitted(id).len(),
    ensures
        o < run[k].slots[c].q.h3s.v_emitted(id).len() ==> byte_heard(run[k].slots[c].q.h3s.conn, id, o),
        o == run[k].slots[c].q.h3s.v_emitted(id).len() ==> exists|g: RecFrame| #[trigger] got_once(run[k].slots[c].q.h3s.conn, g) && has_end(g, id),
{
    hide(sent_all);
    let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
    if byte_reached(h, a, id, o) {
        lemma_part_reached(h, cfg, ls, run, units, k, c, x, id, o);
    } else if o < run[k].slots[c].q.h3s.v_emitted(id).len() {
        lemma_byte_late(h, cfg, ls, run, units, k, c, x, id, o, i);
    } else {
        lemma_end_late(h, cfg, ls, run, units, k, c, x, id, i);
    }
}

/// The client acknowledged all of a stream we did not reset.
#[verifier::spinoff_prover]
proof fn lemma_end_reached(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, m: Life, id: u64)
    requires
        waits_over(h, cfg, ls, run, units, k, c, x, m),
        id % 4 == 0,
        !reset_by(frames_out(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]]), id),
        exists|n: nat| #[trigger] ended_at(frames_out(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]]), id, n) && forall|o: nat|
            o <= n ==> #[trigger] byte_there(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id, o),
    ensures
        sent_over(run[k].slots[c].q.h3s.conn, id),
        out_done(run[k].slots[c].q.h3s, id),
        run[k].slots[c].q.h3s.v_emitted(id).len() > 0,
{
    hide(server_ok_run);
    let j = led_of(run, units, k).0.who[c];
    let (a, q) = (whole_of(run, units, k)[j], run[k].slots[c].q);
    let v = q.h3s.conn;
    let fo = frames_out(h, a);
    lemma_view_frames(h, cfg, run, units, k, c);
    lemma_view_phase(h, cfg, ls, run, units, k, c, x);
    let _ = lemma_slot_over(h, cfg, m, q);
    lemma_bare_reset(fo, id);
    let n = choose|n: nat| #[trigger] ended_at(fo, id, n) && forall|o: nat| o <= n ==> #[trigger] byte_there(h, a, id, o);
    let i = choose|i: int| 0 <= i < fo.len() && ((#[trigger] fo[i]).f matches SpecFrame::Stream { stream_id, offset, data, fin } && stream_id == id && fin && offset
        + data.len() == n);
    assert(v.v_out_log() == v.out_log) by {
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(v);
    }
    assert(all_from(out_of(q), sent_log(q))) by {
        reveal(all_wrote);
    }
    lemma_out_of(q);
    let s = logs(v).2;
    assert(s == bare(fo));
    assert(bare(fo)[i] == fo[i].f);
    lemma_log_piece(out_of(q), v.out_log, i);
    assert(n == q.h3s.v_emitted(id).len());
    assert forall|z: int| 0 <= z < s.len() implies end_of(#[trigger] s[z], id) <= n by {
        lemma_log_piece(out_of(q), v.out_log, z);
        assert(bare(fo)[z] == fo[z].f);
        if fo[z].f is ResetStream && fo[z].f->ResetStream_stream_id == id {
            assert(reset_by(fo, id));
        }
    }
    quic::api_spec::grants::lemma_high_le(s, id, n);
    crate::said::lemma_conn_fits(cfg, q.h3s);
    assert(byte_there(h, a, id, n));
    lemma_part_there(h, cfg, ls, run, units, k, c, x, id, n, i);
    assert forall|o: nat| o < high_in(v, id) implies #[trigger] byte_heard(v, id, o) by {
        assert(byte_there(h, a, id, o));
        lemma_part_there(h, cfg, ls, run, units, k, c, x, id, o, i);
    }
    assert(q.h3s.v_emitted(id).len() <= VARINT_MAX);
    assert(quic::api_spec::grants::stream_of(s[i]) == Some(id) && end_of(s[i], id) == n);
}

/// With no output waiting no request waits for an answer.
#[verifier::spinoff_prover]
proof fn lemma_none_asks(q: SpecQuicServer, id: u64)
    requires
        quic::h3_server_api::h3s_held_ok(q.h3s) && h3s_asked(q.h3s),
        !q.h3s.h3.v_closed(),
        q.h3s.conn.v_phase_spec() is Open,
        !h3s_req_due(q.h3s),
        q.h3s.pending.len() == 0 || q.h3s.v_emitted(id).len() > 0,
    ensures
        !q.h3s.h3.v_req_answerable(id),
{
    if q.h3s.h3.v_req_answerable(id) {
        reveal(h3s_held_at);
        assert(q.h3s.held.contains_key(id));
        assert(q.h3s.held.dom().contains(id));
        reveal(h3s_asked);
        assert(h3s_answers(q.h3s, id));
    }
}

/// The client has no reset of a stream none of whose frames resets it.
proof fn lemma_never_there(h: Seq<Ev>, a: Seq<Act>, id: u64)
    requires
        !reset_by(frames_out(h, a), id),
    ensures
        !they_have(h, a, |y: Fr| y.f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id),
{
    let (fo, p) = (frames_out(h, a), |y: Fr| y.f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id);
    assert forall|i: int| 0 <= i < fo.len() implies !p(#[trigger] fo[i]) by {}
}

/// A request stream that is over has left.
#[verifier::spinoff_prover]
proof fn lemma_over_left(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, m: Life, id: u64)
    requires
        waits_over(h, cfg, ls, run, units, k, c, x, m),
        id % 4 == 0,
        stream_over(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id),
    ensures
        run[k].slots[c].q.h3s.conn.streams.streams->0.is_removed(id),
{
    hide(server_ok_run);
    let j = led_of(run, units, k).0.who[c];
    let (l, a, q) = (ls[j], whole_of(run, units, k)[j], run[k].slots[c].q);
    lemma_view_frames(h, cfg, run, units, k, c);
    lemma_view_phase(h, cfg, ls, run, units, k, c, x);
    let c0 = lemma_slot_over(h, cfg, m, q);
    lemma_read_there(c0, q.h3s, frames_in(h, a), id);
    if reset_by(frames_out(h, a), id) {
        lemma_cut_there(h, cfg, ls, run, units, k, c, x, id);
        if q.h3s.pending.len() > 0 {
            lemma_pending_clogs(h, cfg, ls, run, units, k, c, x, m);
        }
    } else {
        lemma_never_there(h, a, id);
        lemma_end_reached(h, cfg, ls, run, units, k, c, x, m, id);
    }
    lemma_none_asks(q, id);
    lemma_req_gone(q.h3s, q.h3s.conn.streams.streams->0, id);
}

/// A frame of `fs` gives no more streams than the largest limit in it, and the first limit is none larger.
proof fn lemma_most_streams(fs: Seq<Fr>, m: u64, i: int)
    requires
        0 <= i < fs.len(),
    ensures
        fs[i].f matches SpecFrame::MaxStreams { bidi, max } ==> (bidi ==> max <= max_streams(fs, true, m)),
    decreases fs.len(),
{
    if i < fs.len() - 1 {
        assert(fs.drop_last()[i] == fs[i]);
        lemma_most_streams(fs.drop_last(), m, i);
    }
}

proof fn lemma_first_streams(fs: Seq<Fr>, m: u64)
    ensures
        max_streams(fs, true, m) >= m,
    decreases fs.len(),
{
    if fs.len() > 0 {
        lemma_first_streams(fs.drop_last(), m);
    }
}

/// The streams `e`, of request streams below `n` each not over, are no more than the statement counts.
#[verifier::spinoff_prover]
proof fn lemma_counted(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: u64, e: Set<u64>)
    requires
        forall|x: u64| #[trigger] e.contains(x) ==> x % 4 == 0 && x / 4 < n && !stream_over(h, cfg, l, a, x),
    ensures
        e.len() <= streams_open(h, cfg, l, a, n),
{
    let all = vstd::set_lib::set_int_range(0, n as int);
    vstd::set_lib::lemma_int_range(0, n as int);
    let open = all.filter(|k: int| !stream_over(h, cfg, l, a, (4 * k) as u64));
    let f = |x: u64| (x / 4) as int;
    let y = e.map(f);
    assert(e.injective_on(f)) by {
        assert forall|p: u64, q: u64| e.contains(p) && e.contains(q) && #[trigger] f(p) == #[trigger] f(q) implies p == q by {}
    }
    vstd::set_lib::lemma_map_size(e, y, f);
    assert(y.subset_of(open)) by {
        broadcast use vstd::set::Set::lemma_map_contains;
        assert forall|k: int| #[trigger] y.contains(k) implies open.contains(k) by {
            let x = choose|x: u64| e.contains(x) && f(x) == k;
            assert((4 * k) as u64 == x);
            assert(all.contains(k));
        }
    }
    vstd::set_lib::lemma_len_subset(y, open);
}

/// A limit in a packet not lost is one the statement counts.
#[verifier::spinoff_prover]
proof fn lemma_limit_in(h: Seq<Ev>, a: Seq<Act>, first: u64, lim: u64)
    requires
        lim > first ==> kept_in(h, a, RecFrame::MaxStreams { bidi: true, max: lim }),
    ensures
        lim <= max_streams(kept_out(h, a), true, first),
{
    let ko = kept_out(h, a);
    lemma_first_streams(ko, first);
    if lim > first {
        let i = lemma_kept_at(h, a, RecFrame::MaxStreams { bidi: true, max: lim });
        lemma_most_streams(ko, first, i);
    }
}

/// The limit told is one the statement counts.
#[verifier::spinoff_prover]
proof fn lemma_limit_out(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, lim: u64)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        lim > cfg.params@.initial_max_streams_bidi ==> says_told(run[k].slots[c].q.h3s.conn, RecFrame::MaxStreams { bidi: true, max: lim }),
    ensures
        lim <= max_streams(kept_out(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]]), true, cfg.params@.initial_max_streams_bidi),
{
    hide(server_ok_run);
    hide(max_streams);
    hide(kept_out);
    let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
    let first = cfg.params@.initial_max_streams_bidi;
    if lim > first {
        lemma_told_out(h, cfg, ls, run, units, k, c, x, RecFrame::MaxStreams { bidi: true, max: lim });
    }
    lemma_limit_in(h, a, first, lim);
}

/// Slot `q` of life `m` sent all it could, and `g` are the frames the client sent it.
#[verifier::opaque]
spec fn slot_view(h: Seq<Ev>, cfg: SpecConfig, m: Life, q: SpecQuicServer, g: Seq<Fr>) -> bool {
    &&& fed(cfg, q)
    &&& known(h, cfg, m, q)
    &&& q.h3s.conn.v_phase_spec() is Open
    &&& q.h3s.conn.v_owed_clear()
    &&& q.tls.hs.phase is Complete
    &&& slot_done(q)
    &&& crate::dropped::slot_sound(q)
    &&& !given_up(q.h3s.conn.ld.now_state(), PacketKind::OneRtt)
    &&& q.h3s.conn.streams.streams is Some
    &&& logs(q.h3s.conn).1 == bare(g)
}

#[verifier::spinoff_prover]
proof fn lemma_view_slot(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, m: Life)
    requires
        waits_over(h, cfg, ls, run, units, k, c, x, m),
    ensures
        slot_view(h, cfg, m, run[k].slots[c].q, frames_in(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]])),
{
    hide(server_ok_run);
    lemma_view_frames(h, cfg, run, units, k, c);
    lemma_view_phase(h, cfg, ls, run, units, k, c, x);
    reveal(slot_view);
}

/// A limit past the first was told.
#[verifier::spinoff_prover]
proof fn lemma_slot_limit(h: Seq<Ev>, cfg: SpecConfig, m: Life, q: SpecQuicServer, g: Seq<Fr>)
    requires
        slot_view(h, cfg, m, q, g),
    ensures
        ({
            let lim = streams_limit(logs(q.h3s.conn).0, logs(q.h3s.conn).2, true);
            lim > cfg.params@.initial_max_streams_bidi ==> says_told(q.h3s.conn, RecFrame::MaxStreams { bidi: true, max: lim })
        }),
{
    reveal(slot_view);
    let _ = lemma_slot_over(h, cfg, m, q);
    lemma_streams_left(q.h3s.conn, q.h3s.conn.streams.streams->0);
}

/// quic of a client that opened `n` request streams, as many as the limit let it: at least half as many as at first have not left.
#[verifier::spinoff_prover]
proof fn lemma_half_left(h: Seq<Ev>, cfg: SpecConfig, m: Life, q: SpecQuicServer, g: Seq<Fr>, n: u64)
    requires
        slot_view(h, cfg, m, q, g),
        0 < n < vstd::arithmetic::power2::pow2(60),
        streams_limit(logs(q.h3s.conn).0, logs(q.h3s.conn).2, true) <= n,
        opened_up_to(g, (4 * (n - 1)) as u64),
    ensures
        ({
            let e = q.h3s.conn.streams.streams->0.peer_open(true);
            &&& 2 * e.len() >= cfg.params@.initial_max_streams_bidi
            &&& forall|y: u64| #[trigger] e.contains(y) ==> y % 4 == 0 && y / 4 < n && !q.h3s.conn.streams.streams->0.is_removed(y)
        }),
{
    reveal(slot_view);
    let c0 = lemma_slot_over(h, cfg, m, q);
    let v = q.h3s.conn;
    let t = v.streams.streams->0;
    lemma_streams_left(v, t);
    assert(vstd::arithmetic::power2::pow2(60) == quic::codes::MAX_STREAMS_LIMIT) by {
        vstd::arithmetic::power2::lemma2_to64_rest();
        assert(quic::codes::MAX_STREAMS_LIMIT == 0x1000_0000_0000_0000) by (compute_only);
    }
    assert(quic::codes::MAX_STREAMS_LIMIT == 0x1000_0000_0000_0000) by (compute_only);
    let top = (4 * (n - 1)) as u64;
    assert(top == 4 * (n - 1));
    let i = choose|i: int| 0 <= i < g.len() && (stream_of((#[trigger] g[i]).f) matches Some(z) && z % 4 == 0 && z >= top);
    let z = stream_of(g[i].f)->0;
    assert(bare(g)[i] == g[i].f);
    lemma_req_opened(c0, v, t, i, z);
}

/// The streams `e` are of the first `n` request streams, and none is over.
#[verifier::opaque]
spec fn none_over(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: u64, e: Set<u64>) -> bool {
    forall|x: u64| #[trigger] e.contains(x) ==> x % 4 == 0 && x / 4 < n && !stream_over(h, cfg, l, a, x)
}

/// So the statement owes no credit while there are half as many as at first.
#[verifier::spinoff_prover]
proof fn lemma_enough_open(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: u64, e: Set<u64>)
    requires
        params_ok(cfg),
        none_over(h, cfg, l, a, n, e),
        2 * e.len() >= cfg.params@.initial_max_streams_bidi,
    ensures
        !owes_streams(h, cfg, l, a, n),
{
    hide(streams_open);
    hide(max_streams);
    hide(opened_up_to);
    reveal(none_over);
    lemma_counted(h, cfg, l, a, n, e);
}

/// A client that did not use up what we let it open is owed none either; `n` is more than none.
proof fn lemma_used_up(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: u64)
    requires
        params_ok(cfg),
        owes_streams(h, cfg, l, a, n),
    ensures
        n == max_streams(kept_out(h, a), true, cfg.params@.initial_max_streams_bidi),
        0 < n < vstd::arithmetic::power2::pow2(60),
        opened_up_to(frames_in(h, a), (4 * (n - 1)) as u64),
{
    hide(streams_open);
    lemma_first_streams(kept_out(h, a), cfg.params@.initial_max_streams_bidi);
}

/// The request streams quic still has, at the view of a client that stayed.
#[verifier::spinoff_prover]
proof fn lemma_still_open(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, m: Life, n: u64)
    requires
        waits_over(h, cfg, ls, run, units, k, c, x, m),
        forall|y: u64| #[trigger] run[k].slots[c].q.h3s.conn.streams.streams->0.peer_open(true).contains(y) ==> y % 4 == 0 && y / 4 < n
            && !run[k].slots[c].q.h3s.conn.streams.streams->0.is_removed(y),
    ensures
        none_over(
            h,
            cfg,
            ls[led_of(run, units, k).0.who[c]],
            whole_of(run, units, k)[led_of(run, units, k).0.who[c]],
            n,
            run[k].slots[c].q.h3s.conn.streams.streams->0.peer_open(true),
        ),
{
    hide(waits_over);
    hide(stream_over);
    let j = led_of(run, units, k).0.who[c];
    let (l, a) = (ls[j], whole_of(run, units, k)[j]);
    let e = run[k].slots[c].q.h3s.conn.streams.streams->0.peer_open(true);
    reveal(none_over);
    assert forall|y: u64| #[trigger] e.contains(y) implies y % 4 == 0 && y / 4 < n && !stream_over(h, cfg, l, a, y) by {
        if stream_over(h, cfg, l, a, y) {
            lemma_over_left(h, cfg, ls, run, units, k, c, x, m, y);
        }
    }
}

/// The view as `lemma_half_left` takes it.
#[verifier::spinoff_prover]
proof fn lemma_view_half(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, m: Life, n: u64)
    requires
        waits_over(h, cfg, ls, run, units, k, c, x, m),
        n == max_streams(kept_out(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]]), true, cfg.params@.initial_max_streams_bidi),
        0 < n < vstd::arithmetic::power2::pow2(60),
        opened_up_to(frames_in(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]]), (4 * (n - 1)) as u64),
    ensures
        ({
            let t = run[k].slots[c].q.h3s.conn.streams.streams->0;
            let e = t.peer_open(true);
            &&& 2 * e.len() >= cfg.params@.initial_max_streams_bidi
            &&& forall|y: u64| #[trigger] e.contains(y) ==> y % 4 == 0 && y / 4 < n && !t.is_removed(y)
        }),
{
    hide(waits_over);
    hide(sent_all);
    hide(max_streams);
    hide(kept_out);
    hide(opened_up_to);
    hide(streams_limit);
    hide(says_told);
    let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
    let q = run[k].slots[c].q;
    let g = frames_in(h, a);
    lemma_view_slot(h, cfg, ls, run, units, k, c, x, m);
    lemma_slot_limit(h, cfg, m, q, g);
    assert(sent_all(h, cfg, ls, run, units, k, c, x)) by {
        reveal(waits_over);
    }
    lemma_limit_out(h, cfg, ls, run, units, k, c, x, streams_limit(logs(q.h3s.conn).0, logs(q.h3s.conn).2, true));
    lemma_half_left(h, cfg, m, q, g, n);
}

/// No credit for request streams is owed.
#[verifier::spinoff_prover]
proof fn lemma_opens_kept(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, m: Life, n: u64)
    requires
        waits_over(h, cfg, ls, run, units, k, c, x, m),
        params_ok(cfg),
    ensures
        !owes_streams(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], n),
{
    hide(waits_over);
    hide(owes_streams);
    hide(max_streams);
    hide(opened_up_to);
    hide(kept_out);
    let j = led_of(run, units, k).0.who[c];
    let (l, a) = (ls[j], whole_of(run, units, k)[j]);
    if owes_streams(h, cfg, l, a, n) {
        lemma_used_up(h, cfg, l, a, n);
        lemma_view_half(h, cfg, ls, run, units, k, c, x, m, n);
        lemma_still_open(h, cfg, ls, run, units, k, c, x, m, n);
        lemma_enough_open(h, cfg, l, a, n, run[k].slots[c].q.h3s.conn.streams.streams->0.peer_open(true));
    }
}

/// Of a server whose configuration lets a client speak HTTP/3.
#[verifier::opaque]
pub open spec fn opens_quiet(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    params_ok(cfg) ==> forall|n: u64| !#[trigger] owes_streams(h, cfg, l, a, n)
}

#[verifier::spinoff_prover]
pub proof fn lemma_opens_quiet(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        run[k].hist == h,
        outs_as(led_of(run, units, k).0, ls),
        !h3s_flush_due(run[k].slots[c].q.h3s),
        !h3s_req_due(run[k].slots[c].q.h3s),
    ensures
        opens_quiet(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
{
    hide(server_ok_run);
    let w = led_of(run, units, k).0;
    let j = w.who[c];
    let (l, a, m, q) = (ls[j], whole_of(run, units, k)[j], w.ls[j], run[k].slots[c].q);
    lemma_slot_wrote(h, cfg, ls, run, units, k, c, x);
    lemma_logged(h, cfg, ls, run, units, k, c, x);
    crate::home_replies::lemma_leads(h, cfg, ls, run, units, k, c, x);
    lemma_there(cfg, q, l, a);
    reveal(opens_quiet);
    if params_ok(cfg) {
        assert forall|n: u64| !#[trigger] owes_streams(h, cfg, l, a, n) by {
            lemma_opens_kept(h, cfg, ls, run, units, k, c, x, m, n);
        }
    }
}

} // verus!
