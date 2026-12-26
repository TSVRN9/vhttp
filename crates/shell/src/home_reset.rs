//! RFC 9000 §13.3 of a stream we reset: at a wait of a client that stayed at one address, a RESET_STREAM once sent is in a packet not lost,
//! or the client acknowledged all of the stream (`all_through`).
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

verus! {

/// Our reset of stream `id` is in a packet not lost, or the stream is through.
pub open spec fn cut_kept(h: Seq<Ev>, a: Seq<Act>, id: u64) -> bool {
    reset_by(frames_out(h, a), id) ==> all_through(h, a, id) || carried_by(h, a, |x: Fr| x.f matches SpecFrame::ResetStream { stream_id, .. }
        && stream_id == id)
}

/// Of each stream.
#[verifier::opaque]
pub open spec fn cuts_quiet(h: Seq<Ev>, a: Seq<Act>) -> bool {
    forall|id: u64| #[trigger] cut_kept(h, a, id)
}

proof fn lemma_cut_carried(h: Seq<Ev>, a: Seq<Act>, id: u64, code: u64, final_size: u64)
    requires
        kept_in(h, a, RecFrame::ResetStream { id, code, final_size }),
    ensures
        cut_kept(h, a, id),
{
    let fo = frames_out(h, a);
    let g = RecFrame::ResetStream { id, code, final_size };
    let n = choose|n: int| 0 <= n < fo.len() && (|x: Fr| desc_spec(x.f) == Some(g))(#[trigger] fo[n]) && !missing(h, a, fo[n].k, fo[n].pn);
    let p = |x: Fr| x.f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id;
    assert(p(fo[n]));
}

/// What the client acknowledged once is in a packet acknowledged.
#[verifier::spinoff_prover]
pub proof fn lemma_acked_told(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, g: RecFrame) -> (i: int)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        got_once(run[k].slots[c].q.h3s.conn, g),
    ensures
        ({
            let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
            let fs = frames_out(h, a);
            0 <= i < fs.len() && desc_spec(fs[i].f) == Some(g) && is_acked(a, fs[i].k, fs[i].pn)
        }),
{
    hide(server_ok_run);
    let (w, q) = (led_of(run, units, k).0, run[k].slots[c].q);
    let r = q.h3s.conn.ld;
    let a = whole_of(run, units, k)[w.who[c]];
    let one = PacketKind::OneRtt;
    lemma_view_phase(h, cfg, ls, run, units, k, c, x);
    lemma_seen_all(h, cfg, ls, run, units, k, c, x);
    crate::home_lasting::lemma_lasting_upto(h, cfg, ls, run, units, k, w.who[c], x);
    assert(crate::home_lasting::linked(a, r, r.steps.len() as int)) by {
        reveal(crate::home_lasting::lasting_slot);
    }
    reveal(acked_once);
    let (t, y) = choose|t: int, y: int| 0 <= t < r.steps.len() && #[trigger] acks_rec(r, t, y) && bears(r.at(t).fl[2][y].frames, Claim::Is(g));
    assert(stands(h, a, r, r.steps.len() as int, run[k].slots[c].addrs, 0, x) && ld_ok(r)) by {
        reveal(seen_all);
        reveal(stands);
    }
    quic::api_spec::ld_thm::lemma_at(r, t);
    assert(is_acked(a, one, r.at(t).fl[2][y].pn)) by {
        reveal(crate::home_lasting::linked);
        quic::api_spec::ld_thm::lemma_shaped(r, t);
        assert(quic::api_spec::ld_fence::acks_at(r, t, one, y));
    }
    lemma_record_told(h, a, r, run[k].slots[c].addrs, x, one, t, y, g);
    reveal(told_in);
    let fs = frames_out(h, a);
    choose|i: int| 0 <= i < fs.len() && (#[trigger] fs[i]).k == one && fs[i].pn == r.at(t).fl[2][y].pn && desc_spec(fs[i].f) == Some(g)
}

/// A frame whose descriptor has the end of a stream ends it.
#[verifier::spinoff_prover]
pub proof fn lemma_end_at(s: Seq<Fr>, i: int, g: RecFrame, id: u64)
    requires
        0 <= i < s.len(),
        desc_spec(s[i].f) == Some(g),
        has_end(g, id),
    ensures
        ended_at(s, id, end_on(s[i].f, id)),
{
}

/// An acknowledged frame whose descriptor has byte `o` of a stream, or its end there, brought it.
#[verifier::spinoff_prover]
proof fn lemma_byte_at(h: Seq<Ev>, a: Seq<Act>, i: int, g: RecFrame, id: u64, o: nat)
    requires
        0 <= i < frames_out(h, a).len(),
        desc_spec(frames_out(h, a)[i].f) == Some(g),
        is_acked(a, frames_out(h, a)[i].k, frames_out(h, a)[i].pn),
        has_byte(g, id, o) || has_end(g, id) && o == end_on(frames_out(h, a)[i].f, id),
    ensures
        byte_reached(h, a, id, o),
{
    let p = |y: Fr| covers(y, id, o);
    assert(p(frames_out(h, a)[i]));
}

/// A byte of a stream that the client acknowledged, by the acts.
#[verifier::spinoff_prover]
proof fn lemma_byte_gone(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, id: u64, o: nat)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        byte_got(run[k].slots[c].q.h3s.conn, id, o),
    ensures
        byte_reached(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id, o),
{
    hide(server_ok_run);
    let g = choose|g: RecFrame| #[trigger] got_once(run[k].slots[c].q.h3s.conn, g) && has_byte(g, id, o);
    let i = lemma_acked_told(h, cfg, ls, run, units, k, c, x, g);
    lemma_byte_at(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], i, g, id, o);
}

/// Frame `i` of the acts, by the view's log.
#[verifier::spinoff_prover]
proof fn lemma_out_at(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, i: int)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        0 <= i < frames_out(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]]).len(),
    ensures
        i < logs(run[k].slots[c].q.h3s.conn).2.len(),
        logs(run[k].slots[c].q.h3s.conn).2[i] == frames_out(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]])[i].f,
{
    hide(server_ok_run);
    lemma_view_frames(h, cfg, run, units, k, c);
    assert(bare(frames_out(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]]))[i] == frames_out(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]])[i].f);
}

/// Frame `f`, the `i`th of the acts, acknowledged, with the end of a stream.
#[verifier::spinoff_prover]
proof fn lemma_ending(h: Seq<Ev>, a: Seq<Act>, f: SpecFrame, i: int, g: RecFrame, id: u64)
    requires
        0 <= i < frames_out(h, a).len(),
        frames_out(h, a)[i].f == f,
        desc_spec(f) == Some(g),
        has_end(g, id),
        is_acked(a, frames_out(h, a)[i].k, frames_out(h, a)[i].pn),
    ensures
        stream_of(f) == Some(id),
        ended_at(frames_out(h, a), id, end_on(f, id)),
        byte_reached(h, a, id, end_on(f, id)),
{
    lemma_end_at(frames_out(h, a), i, g, id);
    lemma_byte_at(h, a, i, g, id, end_on(f, id));
}

/// ... and its end, which frame `i` of the log carried.
#[verifier::spinoff_prover]
proof fn lemma_end_gone(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, id: u64) -> (i: int)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        exists|g: RecFrame| #[trigger] got_once(run[k].slots[c].q.h3s.conn, g) && has_end(g, id),
    ensures
        0 <= i < logs(run[k].slots[c].q.h3s.conn).2.len(),
        stream_of(logs(run[k].slots[c].q.h3s.conn).2[i]) == Some(id),
        ended_at(frames_out(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]]), id, end_on(logs(run[k].slots[c].q.h3s.conn).2[i], id)),
        byte_reached(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id, end_on(logs(run[k].slots[c].q.h3s.conn).2[i], id)),
{
    hide(server_ok_run);
    let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
    let g = choose|g: RecFrame| #[trigger] got_once(run[k].slots[c].q.h3s.conn, g) && has_end(g, id);
    let i = lemma_acked_told(h, cfg, ls, run, units, k, c, x, g);
    lemma_out_at(h, cfg, ls, run, units, k, c, x, i);
    lemma_ending(h, a, logs(run[k].slots[c].q.h3s.conn).2[i], i, g, id);
    i
}

/// The client acknowledged the end of a stream and each byte sent before it: it is through.
#[verifier::spinoff_prover]
pub proof fn lemma_whole_through(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, id: u64)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        whole_got(run[k].slots[c].q.h3s.conn, id),
    ensures
        all_through(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id),
{
    hide(server_ok_run);
    let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
    let v = run[k].slots[c].q.h3s.conn;
    let i = lemma_end_gone(h, cfg, ls, run, units, k, c, x, id);
    let n = end_on(logs(v).2[i], id);
    assert forall|o: nat| o <= n implies #[trigger] byte_reached(h, a, id, o) by {
        if o < n {
            assert(byte_got(v, id, o));
            lemma_byte_gone(h, cfg, ls, run, units, k, c, x, id, o);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_cut_at(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, id: u64)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
    ensures
        cut_kept(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id),
{
    hide(server_ok_run);
    let (a, q) = (whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c].q);
    let (s, v) = (frames_out(h, a), q.h3s.conn);
    if reset_by(s, id) {
        lemma_view_frames(h, cfg, run, units, k, c);
        lemma_view_phase(h, cfg, ls, run, units, k, c, x);
        let _ = lemma_clear(cfg, q);
        let i = choose|i: int| 0 <= i < s.len() && ((#[trigger] s[i]).f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id);
        assert(bare(s)[i] == s[i].f);
        lemma_cut_kept(v, id, i);
        if cut_told(v, id) {
            let (code, final_size) = choose|code: u64, final_size: u64| #[trigger] says_told(v, RecFrame::ResetStream { id, code, final_size });
            lemma_told_out(h, cfg, ls, run, units, k, c, x, RecFrame::ResetStream { id, code, final_size });
            lemma_cut_carried(h, a, id, code, final_size);
        } else {
            lemma_whole_through(h, cfg, ls, run, units, k, c, x, id);
        }
    }
}

pub proof fn lemma_cuts_quiet(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
    ensures
        cuts_quiet(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
{
    hide(server_ok_run);
    reveal(cuts_quiet);
    assert forall|id: u64| #[trigger] cut_kept(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id) by {
        lemma_cut_at(h, cfg, ls, run, units, k, c, x, id);
    }
}

/// So no reset is owed that was sent once.
#[verifier::spinoff_prover]
pub proof fn lemma_cut_paid(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64)
    requires
        cuts_quiet(h, a),
        reset_by(frames_out(h, a), id),
    ensures
        !owes_reset(h, cfg, l, a, id),
{
    assert(cut_kept(h, a, id)) by {
        reveal(cuts_quiet);
    }
    lemma_kept_paid(h, cfg, l, a, id);
}

/// ... whatever the reasons for one are.
proof fn lemma_kept_paid(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64)
    requires
        cut_kept(h, a, id),
        reset_by(frames_out(h, a), id),
    ensures
        !owes_reset(h, cfg, l, a, id),
{
    hide(owes_reset);
    if owes_reset(h, cfg, l, a, id) {
        lemma_owes_unkept(h, cfg, l, a, id);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_owes_unkept(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64)
    requires
        owes_reset(h, cfg, l, a, id),
    ensures
        !all_through(h, a, id),
        !carried_by(h, a, |x: Fr| x.f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id),
{
}

} // verus!
