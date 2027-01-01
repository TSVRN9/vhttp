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
use quic::h3_server_api::{h3s_flush_due, h3s_write_due};
#[cfg(verus_keep_ghost)]
use quic::h3_server_api::lemma_none_due;
#[cfg(verus_keep_ghost)]
use quic::conn::sent_frames;
#[cfg(verus_keep_ghost)]
use quic::rfc_conn::log_frames;
#[cfg(verus_keep_ghost)]
use h3::conn::{ctrl_preamble, goaway_frames};
#[cfg(verus_keep_ghost)]
use h3::conn::spec_responses::response_wire;
use crate::owed::{known, lemma_life_on, lemma_slot_known, lemma_step_known};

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
pub proof fn lemma_reset_kept(h: Seq<Ev>, a: Seq<Act>, id: u64, code: u64, final_size: u64)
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
        sent_done(h, cfg, ls, run, units, k, c, x),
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
    lemma_clear_sent(q);
    let i = lemma_high_at(s, id, o);
    assert(bare(s)[i] == s[i].f);
    assert(v.ld.now_state().v.space_gen[2] == 0) by {
        reveal(crate::dropped::slot_sound);
        reveal(given_up);
    }
    let g = lemma_byte_kept(v, id, i, o);
    if cut_told(v, id) {
        let (code, final_size) = choose|code: u64, final_size: u64| #[trigger] says_told(v, RecFrame::ResetStream { id, code, final_size });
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
        sent_done(h, cfg, ls, run, units, k, c, x),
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

// =====================================================================================================================
// The end of a response
// =====================================================================================================================

/// The responses of `w`'s lives are those `ls` have, and `ls` wrote no less on the control stream.
pub open spec fn outs_as(w: World, ls: Seq<Life>) -> bool {
    &&& forall|j: int| 0 <= j < w.ls.len() && (#[trigger] w.ls[j]).out.contains_key(3) ==> ls[j].out.contains_key(3) && w.ls[j].out[3].is_prefix_of(ls[j].out[3])
    &&& forall|j: int, id: u64| 0 <= j < w.ls.len() && id % 4 == 0 && #[trigger] w.ls[j].out.contains_key(id) ==> ls[j].out.contains_key(id)
        && ls[j].out[id] == w.ls[j].out[id]
}

/// What the lives had answered at a view stays.
pub proof fn lemma_outs_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= m <= units.len(),
        outs_as(led_of(run, units, m).0, ls),
    ensures
        outs_as(led_of(run, units, k).0, ls),
    decreases m - k,
{
    hide(server_ok_run);
    if k < m {
        let (w, g) = (led_of(run, units, m - 1).0, led_of(run, units, m).0);
        lemma_step_known(h, cfg, run, units, m - 1);
        assert forall|j: int, id: u64| 0 <= j < w.ls.len() && id % 4 == 0 && #[trigger] w.ls[j].out.contains_key(id) implies ls[j].out.contains_key(
            id) && ls[j].out[id] == w.ls[j].out[id] by {
            assert(life_grows(w.ls[j], g.ls[j]));
            lemma_life_on(run[m - 1], units[m - 1], run[m], w, g, j);
            assert(g.ls[j].out.contains_key(id));
        }
        assert forall|j: int| 0 <= j < w.ls.len() && (#[trigger] w.ls[j]).out.contains_key(3) implies ls[j].out.contains_key(3) && w.ls[j].out[3].is_prefix_of(
            ls[j].out[3]) by {
            assert(life_grows(w.ls[j], g.ls[j]));
            lemma_life_on(run[m - 1], units[m - 1], run[m], w, g, j);
            assert(g.ls[j].out.contains_key(3));
        }
        lemma_outs_at(h, cfg, run, units, ls, k, m - 1);
    }
}

proof fn lemma_packets_piece(out: Map<u64, Seq<u8>>, ps: Seq<SpecOutPacket>, i: int)
    requires
        crate::wrote::packets_from(out, ps),
        0 <= i < sent_frames(ps).len(),
    ensures
        frame_from(out, sent_frames(ps)[i]),
    decreases ps.len(),
{
    let d = ps.drop_last();
    if i < sent_frames(d).len() {
        assert(crate::wrote::packets_from(out, d)) by {
            assert forall|x: int, y: int| 0 <= x < d.len() && 0 <= y < d[x].frames.len() implies frame_from(out, #[trigger] d[x].frames[y]) by {
                assert(frame_from(out, ps[x].frames[y]));
            }
        }
        lemma_packets_piece(out, d, i);
    } else {
        assert(frame_from(out, ps[ps.len() - 1].frames[i - sent_frames(d).len()]));
    }
}

/// Every frame of a log whose packets hold pieces of `out` is one.
pub proof fn lemma_log_piece(out: Map<u64, Seq<u8>>, log: Seq<SpecOutDatagram>, i: int)
    requires
        all_from(out, log.map_values(|l: SpecOutDatagram| l.packets)),
        0 <= i < log_frames(log).len(),
    ensures
        frame_from(out, log_frames(log)[i]),
    decreases log.len(),
{
    let d = log.drop_last();
    let (x, y) = (log.map_values(|l: SpecOutDatagram| l.packets), d.map_values(|l: SpecOutDatagram| l.packets));
    if i < log_frames(d).len() {
        assert(all_from(out, y)) by {
            assert forall|n: int| 0 <= n < y.len() implies crate::wrote::packets_from(out, #[trigger] y[n]) by {
                assert(y[n] == x[n]);
            }
        }
        lemma_log_piece(out, d, i);
    } else {
        assert(crate::wrote::packets_from(out, x[log.len() - 1]));
        lemma_packets_piece(out, log.last().packets, i - log_frames(d).len());
    }
}

/// What connection `q` wrote on request stream `id`, by its life's acts `b`: something, whole, that fits, and what `l` has there.
pub proof fn lemma_replied_out(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, id: u64)
    requires
        known(h, cfg, l, q),
        q.h3s.conn.v_phase_spec() is Open,
        id % 4 == 0,
        was_replied(l.acts, id),
    ensures
        l.out.contains_key(id) && l.out[id] == q.h3s.v_emitted(id),
        0 < q.h3s.v_emitted(id).len() <= h3::frame::VARINT_MAX,
        !q.h3s.parts.contains(id),
        quic::h3_server_api::h3s_bytes_ok(q.h3s),
        l.out == out_of(q),
        all_from(out_of(q), sent_log(q)),
{
    reveal(known);
    lemma_out_of(q);
    assert(says_of(l.acts, q, id)) by {
        reveal(h3_at);
    }
    reveal(crate::h3_run::held);
    crate::said::lemma_conn_fits(cfg, q.h3s);
    reveal(conn_replied);
}

/// A response that was sent to its last byte: its end is in a packet not lost, or we reset the stream.
pub open spec fn end_kept(h: Seq<Ev>, l: Life, a: Seq<Act>, id: u64) -> bool {
    id % 4 == 0 && was_replied(a, id) && high(frames_out(h, a), id) == l.out[id].len() ==> byte_kept(h, a, id, l.out[id].len())
}

/// Of each stream.
#[verifier::opaque]
pub open spec fn ends_quiet(h: Seq<Ev>, l: Life, a: Seq<Act>) -> bool {
    forall|id: u64| #[trigger] end_kept(h, l, a, id)
}

/// A frame with the end of stream `id`, in a packet not lost: it is the end of what was written.
proof fn lemma_end_covers(h: Seq<Ev>, a: Seq<Act>, q: SpecQuicServer, id: u64, g: RecFrame)
    requires
        kept_in(h, a, g),
        has_end(g, id),
        bare(frames_out(h, a)) == log_frames(q.h3s.conn.out_log),
        all_from(out_of(q), sent_log(q)),
        q.h3s.v_emitted(id).len() > 0,
    ensures
        carried_by(h, a, |x: Fr| covers(x, id, q.h3s.v_emitted(id).len())),
{
    let fo = frames_out(h, a);
    let o = q.h3s.v_emitted(id).len();
    let n = choose|n: int| 0 <= n < fo.len() && (|x: Fr| desc_spec(x.f) == Some(g))(#[trigger] fo[n]) && !missing(h, a, fo[n].k, fo[n].pn);
    assert(bare(fo)[n] == fo[n].f);
    assert(q.h3s.conn.v_out_log() == q.h3s.conn.out_log) by {
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(q.h3s.conn);
    }
    lemma_log_piece(out_of(q), q.h3s.conn.out_log, n);
    lemma_out_of(q);
    let p = |x: Fr| covers(x, id, o);
    assert(p(fo[n]));
}

#[verifier::spinoff_prover]
pub proof fn lemma_end_quiet(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, id: u64)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        outs_as(led_of(run, units, k).0, ls),
        !h3s_write_due(run[k].slots[c].q.h3s, id),
    ensures
        end_kept(h, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id),
{
    hide(server_ok_run);
    let w = led_of(run, units, k).0;
    let j = w.who[c];
    let (l, a, q) = (ls[j], whole_of(run, units, k)[j], run[k].slots[c].q);
    let (s, v) = (frames_out(h, a), q.h3s.conn);
    if id % 4 == 0 && was_replied(a, id) && high(s, id) == l.out[id].len() {
        lemma_view_in(h, cfg, run, units, k);
        assert(run[k].slots.contains_key(c)) by {
            assert(w.who.dom().contains(c));
        }
        lemma_slot_known(h, cfg, run, units, k, c);
        lemma_wholes_upto(h, cfg, run, units, k, k);
        assert(strip(a) == strip(w.ls[j].acts)) by {
            reveal(wholes);
        }
        crate::blind::lemma_blind_replied(a, w.ls[j].acts, id);
        lemma_replied_out(run[k].hist, run[k].cfg, w.ls[j], q, id);
        assert(w.ls[j].out.contains_key(id));
        let o = l.out[id].len();
        lemma_view_frames(h, cfg, run, units, k, c);
        lemma_view_phase(h, cfg, ls, run, units, k, c, x);
        let _ = lemma_clear(cfg, q);
        let i = lemma_high_at(s, id, (o - 1) as nat);
        assert(bare(s)[i] == s[i].f);
        assert(v.ld.now_state().v.space_gen[2] == 0) by {
            reveal(crate::dropped::slot_sound);
            reveal(given_up);
        }
        let g = lemma_last_kept(q.h3s, id, i);
        if cut_told(v, id) {
            let (code, final_size) = choose|code: u64, final_size: u64| #[trigger] says_told(v, RecFrame::ResetStream { id, code, final_size });
            lemma_told_out(h, cfg, ls, run, units, k, c, x, RecFrame::ResetStream { id, code, final_size });
            lemma_reset_kept(h, a, id, code, final_size);
        } else {
            lemma_stays_kept(h, cfg, ls, run, units, k, c, x, g);
            lemma_end_covers(h, a, q, id, g);
        }
    }
}

pub proof fn lemma_ends_quiet(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        outs_as(led_of(run, units, k).0, ls),
        !h3s_flush_due(run[k].slots[c].q.h3s),
    ensures
        ends_quiet(h, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
{
    hide(server_ok_run);
    let j = led_of(run, units, k).0.who[c];
    reveal(ends_quiet);
    assert forall|id: u64| #[trigger] end_kept(h, ls[j], whole_of(run, units, k)[j], id) by {
        lemma_none_due(run[k].slots[c].q.h3s, id);
        lemma_end_quiet(h, cfg, ls, run, units, k, c, x, id);
    }
}

/// No byte of a stream is owed that was sent once.
#[verifier::spinoff_prover]
pub proof fn lemma_byte_paid(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, o: nat)
    requires
        bytes_quiet(h, a),
        o < high(frames_out(h, a), id),
    ensures
        !owes_stream(h, cfg, a, l, id, o),
{
    hide(ctrl_preamble);
    hide(goaway_frames);
    hide(owed_reply);
    hide(response_wire);
    hide(reset_by);
    hide(stopped_by);
    hide(high);
    hide(frames_out);
    hide(frames_in);
    hide(byte_kept);
    assert(byte_kept(h, a, id, o)) by {
        reveal(bytes_quiet);
    }
    if owes_stream(h, cfg, a, l, id, o) {
        reveal(owes_stream);
        reveal(byte_kept);
    }
}

/// So of a stream of which no byte waits to be sent for the first time, nothing is owed.
#[verifier::spinoff_prover]
pub proof fn lemma_old_paid(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, o: nat)
    requires
        bytes_quiet(h, a),
        ends_quiet(h, l, a),
        !is_new(h, l, a, id, o),
    ensures
        !owes_stream(h, cfg, a, l, id, o),
{
    reveal(ends_quiet);
    assert(end_kept(h, l, a, id));
    lemma_old_paid_of(h, cfg, l, a, id, o);
}

/// The same, of what is said of that stream's end alone.
#[verifier::spinoff_prover]
pub proof fn lemma_old_paid_of(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, o: nat)
    requires
        bytes_quiet(h, a),
        end_kept(h, l, a, id),
        !is_new(h, l, a, id, o),
    ensures
        !owes_stream(h, cfg, a, l, id, o),
{
    hide(ctrl_preamble);
    hide(goaway_frames);
    hide(owed_reply);
    hide(response_wire);
    hide(reset_by);
    hide(stopped_by);
    hide(high);
    hide(frames_out);
    hide(frames_in);
    reveal(owes_stream);
    if owes_stream(h, cfg, a, l, id, o) {
        reveal(bytes_quiet);
        if o < high(frames_out(h, a), id) {
            assert(byte_kept(h, a, id, o));
        }
    }
}

} // verus!
