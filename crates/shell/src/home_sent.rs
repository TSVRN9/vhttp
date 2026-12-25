//! RFC 9000 §13.3, of stream data: at a wait each byte that was sent, and the end of what was sent whole, is in a packet not lost, or we reset
//! the stream (`lemma_bytes_kept`). quic says it of its records (`h3s_sent`).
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
use quic::rfc_close::{data_limit, got, stream_limit, used as counted_all};
#[cfg(verus_keep_ghost)]
use quic::streams::{chunks_in, frame_stream_id, rst_in};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_taken::{got_frames, streams_took_log};

use crate::home_streams::*;
use crate::home_retires::lemma_stays_kept;
#[cfg(verus_keep_ghost)]
use quic::h3s_sent::*;

verus! {

/// The largest offset sent on a stream is that of a frame.
proof fn lemma_high_at(fs: Seq<Fr>, id: u64, o: nat) -> (i: int)
    requires
        o < high(fs, id),
    ensures
        0 <= i < fs.len(),
        end_on(fs[i].f, id) == high(fs, id),
        stream_of(fs[i].f) == Some(id),
    decreases fs.len(),
{
    let n = fs.len() - 1;
    if end_on(fs.last().f, id) > high(fs.drop_last(), id) {
        n
    } else {
        lemma_high_at(fs.drop_last(), id, o)
    }
}

/// A frame of ours that resets stream `id`, in a packet not lost.
proof fn lemma_reset_kept(h: Seq<Ev>, a: Seq<Act>, id: u64, code: u64, final_size: u64)
    requires
        kept_in(h, a, RecFrame::ResetStream { id, code, final_size }),
    ensures
        reset_by(frames_out(h, a), id),
{
    let fo = frames_out(h, a);
    let g = RecFrame::ResetStream { id, code, final_size };
    let n = choose|n: int| 0 <= n < fo.len() && (|x: Fr| desc_spec(x.f) == Some(g))(#[trigger] fo[n]) && !missing(h, a, fo[n].k, fo[n].pn);
    assert(fo[n].f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id);
}

/// A frame with byte `o`, or whose end is there, in a packet not lost.
proof fn lemma_covers_kept(h: Seq<Ev>, a: Seq<Act>, id: u64, o: nat, g: RecFrame)
    requires
        kept_in(h, a, g),
        has_byte(g, id, o),
    ensures
        carried_by(h, a, |x: Fr| covers(x, id, o)),
{
    let fo = frames_out(h, a);
    let n = choose|n: int| 0 <= n < fo.len() && (|x: Fr| desc_spec(x.f) == Some(g))(#[trigger] fo[n]) && !missing(h, a, fo[n].k, fo[n].pn);
    let p = |x: Fr| covers(x, id, o);
    assert(p(fo[n]));
}

/// Each byte sent on a stream that we did not reset is in a packet not lost.
#[verifier::spinoff_prover]
pub proof fn lemma_bytes_kept(
    h: Seq<Ev>,
    cfg: SpecConfig,
    ls: Seq<Life>,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    k: int,
    c: ConnId,
    x: Addr,
    id: u64,
    o: nat,
)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        o < high(frames_out(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]]), id),
    ensures
        ({
            let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
            reset_by(frames_out(h, a), id) || carried_by(h, a, |y: Fr| covers(y, id, o))
        }),
{
    hide(server_ok_run);
    let (a, q) = (whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c].q);
    let (s, v) = (frames_out(h, a), q.h3s.conn);
    lemma_view_frames(h, cfg, run, units, k, c);
    lemma_view_phase(h, cfg, ls, run, units, k, c, x);
    let _ = lemma_clear(cfg, q);
    let i = lemma_high_at(s, id, o);
    assert(bare(s)[i] == s[i].f);
    assert(v.ld.now_state().v.space_gen[2] == 0) by {
        reveal(crate::dropped::slot_sound);
        reveal(given_up);
    }
    let g = lemma_byte_kept(v, id, i, o);
    if cut_told(v, id) {
        let (code, final_size) = choose|code: u64, final_size: u64| #[trigger] told(v, RecFrame::ResetStream { id, code, final_size });
        lemma_told_out(h, cfg, ls, run, units, k, c, x, RecFrame::ResetStream { id, code, final_size });
        lemma_reset_kept(h, a, id, code, final_size);
    } else {
        lemma_stays_kept(h, cfg, ls, run, units, k, c, x, g);
        lemma_covers_kept(h, a, id, o, g);
    }
}

/// A packet not lost has byte `o` of stream `id`, or we reset the stream.
pub open spec fn byte_kept(h: Seq<Ev>, a: Seq<Act>, id: u64, o: nat) -> bool {
    reset_by(frames_out(h, a), id) || carried_by(h, a, |x: Fr| covers(x, id, o))
}

/// Of each byte sent.
#[verifier::opaque]
pub open spec fn bytes_quiet(h: Seq<Ev>, a: Seq<Act>) -> bool {
    forall|id: u64, o: nat| o < high(frames_out(h, a), id) ==> #[trigger] byte_kept(h, a, id, o)
}

pub proof fn lemma_bytes_quiet(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
    ensures
        bytes_quiet(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
{
    hide(server_ok_run);
    let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
    reveal(bytes_quiet);
    assert forall|id: u64, o: nat| o < high(frames_out(h, a), id) implies #[trigger] byte_kept(h, a, id, o) by {
        lemma_bytes_kept(h, cfg, ls, run, units, k, c, x, id, o);
    }
}

} // verus!
