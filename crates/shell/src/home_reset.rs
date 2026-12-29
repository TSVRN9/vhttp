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
        sent_done(h, cfg, ls, run, units, k, c, x),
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
        reveal(crate::home_lasting::known);
        quic::api_spec::ld_thm::lemma_shaped(r, t);
        assert(quic::api_spec::ld_fence::acks_at(r, t, one, y));
    }
    lemma_record_told(h, a, r, run[k].slots[c].addrs, x, one, t, y, g);
    reveal(told_in);
    let fs = frames_out(h, a);
    choose|i: int| 0 <= i < fs.len() && (#[trigger] fs[i]).k == one && fs[i].pn == r.at(t).fl[2][y].pn && desc_spec(fs[i].f) == Some(g)
}

/// A packet counted acknowledged carries byte `o`, or the end there.
pub proof fn lemma_covers_reached(h: Seq<Ev>, a: Seq<Act>, i: int, id: u64, o: nat)
    requires
        0 <= i < frames_out(h, a).len(),
        covers(frames_out(h, a)[i], id, o),
        is_acked(a, frames_out(h, a)[i].k, frames_out(h, a)[i].pn),
    ensures
        byte_reached(h, a, id, o),
{
    let p = |y: Fr| covers(y, id, o);
    assert(p(frames_out(h, a)[i]));
}

/// So does one whose descriptor has the byte.
pub proof fn lemma_desc_reached(h: Seq<Ev>, a: Seq<Act>, i: int, g: RecFrame, id: u64, o: nat)
    requires
        0 <= i < frames_out(h, a).len(),
        desc_spec(frames_out(h, a)[i].f) == Some(g),
        has_byte(g, id, o),
        is_acked(a, frames_out(h, a)[i].k, frames_out(h, a)[i].pn),
    ensures
        byte_reached(h, a, id, o),
{
    hide(frames_out);
    assert(covers(frames_out(h, a)[i], id, o));
    lemma_covers_reached(h, a, i, id, o);
}

proof fn lemma_got_frame(v: SpecConn, id: u64, o: nat) -> (g: RecFrame)
    requires
        byte_got(v, id, o),
    ensures
        got_once(v, g),
        has_byte(g, id, o),
{
    choose|g: RecFrame| #[trigger] got_once(v, g) && has_byte(g, id, o)
}

/// A byte that the client acknowledged was in a frame that it told of.
#[verifier::spinoff_prover]
proof fn lemma_byte_through(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, id: u64, o: nat)
    requires
        sent_done(h, cfg, ls, run, units, k, c, x),
        byte_got(run[k].slots[c].q.h3s.conn, id, o),
    ensures
        byte_reached(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id, o),
{
    hide(server_ok_run);
    let (a, v) = (whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c].q.h3s.conn);
    let g = lemma_got_frame(v, id, o);
    let m = lemma_acked_told(h, cfg, ls, run, units, k, c, x, g);
    lemma_desc_reached(h, a, m, g, id, o);
}

/// And the stream's end.
#[verifier::spinoff_prover]
proof fn lemma_end_through(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, id: u64) -> (n: nat)
    requires
        sent_done(h, cfg, ls, run, units, k, c, x),
        whole_got(run[k].slots[c].q.h3s.conn, id),
    ensures
        ended_at(frames_out(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]]), id, n),
        byte_reached(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id, n),
        forall|o: nat| o < n ==> #[trigger] byte_got(run[k].slots[c].q.h3s.conn, id, o),
{
    hide(sent_done);
    hide(led_of);
    hide(whole_of);
    hide(whole_got);
    hide(byte_got);
    let (a, v) = (whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c].q.h3s.conn);
    lemma_sent_frames(h, cfg, ls, run, units, k, c, x);
    let g = lemma_whole_end(v, id);
    let i = lemma_acked_told(h, cfg, ls, run, units, k, c, x, g);
    lemma_end_of(h, a, v, i, g, id)
}

#[verifier::spinoff_prover]
proof fn lemma_sent_frames(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        sent_done(h, cfg, ls, run, units, k, c, x),
    ensures
        crate::credit::bare(frames_out(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]])) == quic::rfc_conn::log_frames(
            run[k].slots[c].q.h3s.conn.out_log,
        ),
{
    lemma_view_frames(h, cfg, run, units, k, c);
}

proof fn lemma_whole_end(v: SpecConn, id: u64) -> (g: RecFrame)
    requires
        whole_got(v, id),
    ensures
        got_once(v, g),
        has_end(g, id),
{
    choose|g: RecFrame| #[trigger] got_once(v, g) && has_end(g, id)
}

/// The end is where the acknowledged frame that has it ends.
#[verifier::spinoff_prover]
proof fn lemma_end_of(h: Seq<Ev>, a: Seq<Act>, v: SpecConn, i: int, g: RecFrame, id: u64) -> (n: nat)
    requires
        crate::credit::bare(frames_out(h, a)) == quic::rfc_conn::log_frames(v.out_log),
        whole_got(v, id),
        has_end(g, id),
        0 <= i < frames_out(h, a).len(),
        desc_spec(frames_out(h, a)[i].f) == Some(g),
        is_acked(a, frames_out(h, a)[i].k, frames_out(h, a)[i].pn),
    ensures
        ended_at(frames_out(h, a), id, n),
        byte_reached(h, a, id, n),
        forall|o: nat| o < n ==> #[trigger] byte_got(v, id, o),
{
    hide(frames_out);
    hide(byte_got);
    let s = frames_out(h, a);
    assert(crate::credit::bare(s)[i] == s[i].f);
    let n = end_on(s[i].f, id);
    lemma_covers_reached(h, a, i, id, n);
    n
}

/// The client acknowledged the end of a stream and each byte sent before it: it is through.
#[verifier::spinoff_prover]
pub proof fn lemma_whole_through(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, id: u64)
    requires
        sent_done(h, cfg, ls, run, units, k, c, x),
        whole_got(run[k].slots[c].q.h3s.conn, id),
    ensures
        all_through(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id),
{
    hide(server_ok_run);
    hide(led_of);
    hide(whole_of);
    hide(byte_got);
    hide(byte_reached);
    hide(all_through);
    hide(sent_done);
    hide(whole_got);
    let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
    let n = lemma_end_through(h, cfg, ls, run, units, k, c, x, id);
    assert forall|o: nat| o < n implies #[trigger] byte_reached(h, a, id, o) by {
        assert(byte_got(run[k].slots[c].q.h3s.conn, id, o));
        lemma_byte_through(h, cfg, ls, run, units, k, c, x, id, o);
    }
    lemma_all_through(h, a, id, n);
}

#[verifier::spinoff_prover]
proof fn lemma_all_through(h: Seq<Ev>, a: Seq<Act>, id: u64, n: nat)
    requires
        ended_at(frames_out(h, a), id, n),
        byte_reached(h, a, id, n),
        forall|o: nat| o < n ==> #[trigger] byte_reached(h, a, id, o),
    ensures
        all_through(h, a, id),
{
    hide(byte_reached);
    hide(ended_at);
}

#[verifier::spinoff_prover]
proof fn lemma_cut_at(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, id: u64)
    requires
        sent_done(h, cfg, ls, run, units, k, c, x),
    ensures
        cut_kept(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id),
{
    hide(server_ok_run);
    let (a, q) = (whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c].q);
    let (s, v) = (frames_out(h, a), q.h3s.conn);
    if reset_by(s, id) {
        lemma_view_frames(h, cfg, run, units, k, c);
        lemma_view_phase(h, cfg, ls, run, units, k, c, x);
        lemma_clear_sent(q);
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
        sent_done(h, cfg, ls, run, units, k, c, x),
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

proof fn lemma_owes_unkept(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64)
    requires
        owes_reset(h, cfg, l, a, id),
    ensures
        !all_through(h, a, id),
        !carried_by(h, a, |x: Fr| x.f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id),
{
}

} // verus!
