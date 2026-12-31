//! What quic says of the packets of a stream, by the acts (`h3s_new`): a byte in flight that the client never acknowledged is `on_way`, a
//! piece sent in one frame is a frame sent, and so each count that keeps new bytes back is a `short_run` or a `gap_run` (`lemma_kept`).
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

#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_caught::{all_low, caught, sent_it};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sized::*;
#[cfg(verus_keep_ghost)]
use quic::ranges::{FLOOR, MAX_FLUSH};
#[cfg(verus_keep_ghost)]
use quic::rec_frames::frame_fits;
#[cfg(verus_keep_ghost)]
use quic::send_stream::MAX_SEND_RANGES;
#[cfg(verus_keep_ghost)]
use quic::h3s_new::flies;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::elic;
#[cfg(verus_keep_ghost)]
use quic::payload::ack_eliciting;
#[cfg(verus_keep_ghost)]
use quic::streams::byte;

verus! {

// =====================================================================================================================
// A frame and the packet that left with it
// =====================================================================================================================

/// The packet of frame `z` of a datagram's.
pub proof fn lemma_frames_from(now: u64, to: Addr, ps: Seq<SpecOutPacket>, z: int) -> (o: (int, int))
    requires
        0 <= z < frames_of(now, to, ps).len(),
    ensures
        0 <= o.0 < ps.len(),
        0 <= o.1 < ps[o.0].frames.len(),
        frames_of(now, to, ps)[z] == (Fr { k: ps[o.0].kind, pn: ps[o.0].pn, now, peer: to, f: ps[o.0].frames[o.1] }),
    decreases ps.len(),
{
    let qs = ps.drop_last();
    let n = frames_of(now, to, qs).len();
    if z < n {
        let (m, i) = lemma_frames_from(now, to, qs, z);
        assert(qs[m] == ps[m]);
        (m, i)
    } else {
        (ps.len() - 1, z - n)
    }
}

/// A STREAM or RESET_STREAM frame sent left in a packet in flight.
#[verifier::spinoff_prover]
pub proof fn lemma_frame_flown(h: Seq<Ev>, a: Seq<Act>, i: int) -> (o: (int, int))
    requires
        0 <= i < frames_out(h, a).len(),
        frames_out(h, a)[i].f is Stream || frames_out(h, a)[i].f is ResetStream,
    ensures
        0 <= o.0 < flights(h, a).len(),
        ({
            let p = flights(h, a)[o.0].p;
            &&& p.kind == frames_out(h, a)[i].k && p.pn == frames_out(h, a)[i].pn && elic(p)
            &&& 0 <= o.1 < p.frames.len() && p.frames[o.1] == frames_out(h, a)[i].f
        }),
    decreases a.len(),
{
    let b = a.drop_last();
    let (fo, fb) = (frames_out(h, a), frames_out(h, b));
    if i < fb.len() {
        assert(fo[i] == fb[i]);
        let (n, j) = lemma_frame_flown(h, b, i);
        assert(flights(h, a)[n] == flights(h, b)[n]);
        (n, j)
    } else {
        let (ps, at) = (a.last()->Sent_ps, a.last()->Sent_at);
        let (m, j) = lemma_frames_from(ev_now(h[at]), ev_peer(h[at]), ps, i - fb.len());
        assert(fo[i] == frames_of(ev_now(h[at]), ev_peer(h[at]), ps)[i - fb.len()]);
        assert(ack_eliciting(quic::frame::spec_frame_type(ps[m].frames[j]))) by {
            assert(8u64 | 0 | 2 | 0 == 10 && 8u64 | 4 | 2 | 0 == 14 && 8u64 | 0 | 2 | 1 == 11 && 8u64 | 4 | 2 | 1 == 15) by (bit_vector);
        }
        assert(elic(ps[m]));
        let n = crate::home_ack::lemma_flying_at(ps, m);
        assert(flights(h, a)[flights(h, b).len() + n] == flown(h[at], ps)[n]);
        (flights(h, b).len() + n, j)
    }
}

/// Two packets that left with one number are one.
#[verifier::spinoff_prover]
pub proof fn lemma_flown_one(h: Seq<Ev>, a: Seq<Act>, m: int, n: int)
    requires
        apart_all(pkts(h, a)),
        0 <= m < flights(h, a).len(),
        0 <= n < flights(h, a).len(),
        elic(flights(h, a)[m].p) && elic(flights(h, a)[n].p),
        flights(h, a)[m].p.kind == flights(h, a)[n].p.kind && flights(h, a)[m].p.pn == flights(h, a)[n].p.pn,
    ensures
        m == n,
{
    if m < n {
        let (u, v) = crate::home_lasting::lemma_flown_two(h, a, m, n);
        assert(pkts(h, a)[u].k == pkts(h, a)[v].k);
    } else if n < m {
        let (u, v) = crate::home_lasting::lemma_flown_two(h, a, n, m);
        assert(pkts(h, a)[u].k == pkts(h, a)[v].k);
    }
}

// =====================================================================================================================
// What recovery's history has of it
// =====================================================================================================================

/// Recovery's record of the packet that left `n`th has its frames' descriptors; each fits.
#[verifier::spinoff_prover]
pub proof fn lemma_record_of(h: Seq<Ev>, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, n: int)
    requires
        ld_ok(r),
        all_low(r),
        tied(sents(r.steps), flights(h, a), m),
        0 <= n < flights(h, a).len(),
    ensures
        n < sents(r.steps).len(),
        ({
            let (x, p) = (sents(r.steps)[n], flights(h, a)[n].p);
            &&& x.0 == p.kind && x.1.pn == p.pn && x.1.frames == descs(p.frames) && elic(p)
            &&& x.0 is OneRtt || low_ok(x.1)
            &&& forall|i: int| 0 <= i < p.frames.len() ==> frame_fits(#[trigger] p.frames[i])
        }),
{
    reveal(tied);
    assert(recorded(sents(r.steps)[n], flights(h, a)[n], m));
    lemma_sent_of(r, n);
    lemma_packet_fits(flights(h, a)[n].p);
}

/// A STREAM or RESET_STREAM frame in a packet that the acts have acknowledged was acknowledged in recovery's history.
#[verifier::spinoff_prover]
proof fn lemma_reached_is(h: Seq<Ev>, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, x: Addr, i: int) -> (g: RecFrame)
    requires
        stands(h, a, r, r.steps.len() as int, m, 0, x),
        crate::home_lasting::linked(a, r, r.steps.len() as int),
        all_low(r),
        0 <= i < frames_out(h, a).len(),
        frames_out(h, a)[i].f is Stream || frames_out(h, a)[i].f is ResetStream,
        is_acked(a, frames_out(h, a)[i].k, frames_out(h, a)[i].pn),
    ensures
        desc_spec(frames_out(h, a)[i].f) == Some(g),
        frame_fits(frames_out(h, a)[i].f),
        acked_once(r, r.steps.len() as int, Claim::Is(g)),
{
    let len = r.steps.len() as int;
    let f = frames_out(h, a)[i];
    assert(ld_ok(r) && tied(sents(r.steps), flights(h, a), m) && apart_all(pkts(h, a))) by {
        reveal(stands);
    }
    let (n, j) = lemma_frame_flown(h, a, i);
    let p = flights(h, a)[n].p;
    lemma_record_of(h, a, r, m, n);
    let g = desc_spec(f.f)->0;
    lemma_desc_in(p.frames, j, g);
    assert(frame_fits(p.frames[j]));
    assert(f.k is OneRtt) by {
        let fs = sents(r.steps)[n].1.frames;
        let y = choose|y: int| 0 <= y < fs.len() && fs[y] == g;
        assert(!(fs[y] is Crypto));
    }
    assert(quic::api_spec::ld_fence::acked(r, len, f.k).contains(f.pn)) by {
        reveal(crate::home_lasting::linked);
        reveal(crate::home_lasting::known);
    }
    let (t, y) = choose|t: int, y: int| 0 <= t < len && #[trigger] quic::api_spec::ld_fence::acks_at(r, t, f.k, y) && r.at(t).fl[sp(f.k)][y].pn == f.pn;
    let q = r.at(t).fl[sp(f.k)][y];
    assert(holds(r.at(t).fl[sp(f.k)], f.pn));
    let z = lemma_flying_sent(r, t, f.k, f.pn);
    assert(sents(r.steps).len() == flights(h, a).len()) by {
        reveal(tied);
    }
    lemma_record_of(h, a, r, m, z);
    lemma_flown_one(h, a, n, z);
    assert(same_packet(sents(r.steps)[z].1, q));
    assert(q.frames == quic::api_spec::ld_run::after_acked(q).frames);
    assert(sents(r.steps)[z].1.frames == quic::api_spec::ld_run::after_acked(sents(r.steps)[z].1).frames);
    assert(q.frames.contains(g));
    assert(bears(q.frames, Claim::Is(g)));
    assert(acks_rec(r, t, y));
    reveal(acked_once);
    g
}

/// So of a frame of a connection that sent all it could.
#[verifier::spinoff_prover]
pub proof fn lemma_reached_frame(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, i: int) -> (g: RecFrame)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        ({
            let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
            let fo = frames_out(h, a);
            0 <= i < fo.len() && (fo[i].f is Stream || fo[i].f is ResetStream) && is_acked(a, fo[i].k, fo[i].pn)
        }),
    ensures
        desc_spec(frames_out(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]])[i].f) == Some(g),
        frame_fits(frames_out(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]])[i].f),
        got_once(run[k].slots[c].q.h3s.conn, g),
{
    hide(server_ok_run);
    let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
    lemma_slot_hist(h, cfg, ls, run, units, k, c, x);
    lemma_reached_is(h, a, run[k].slots[c].q.h3s.conn.ld, run[k].slots[c].addrs, x, i)
}

/// Byte `o` of stream `id`, in a packet that the acts have acknowledged, was acknowledged in recovery's history.
#[verifier::spinoff_prover]
proof fn lemma_reached_got(h: Seq<Ev>, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, x: Addr, id: u64, o: nat, i: int)
    requires
        stands(h, a, r, r.steps.len() as int, m, 0, x),
        crate::home_lasting::linked(a, r, r.steps.len() as int),
        all_low(r),
        0 <= i < frames_out(h, a).len(),
        frames_out(h, a)[i].f matches SpecFrame::Stream { stream_id, offset, data, .. } && stream_id == id && offset <= o < offset + data.len(),
        is_acked(a, frames_out(h, a)[i].k, frames_out(h, a)[i].pn),
    ensures
        acked_once(r, r.steps.len() as int, byte(id, o)),
{
    let len = r.steps.len() as int;
    let g = lemma_reached_is(h, a, r, m, x, i);
    assert(has_byte(g, id, o));
    reveal(acked_once);
    let (t, y) = choose|t: int, y: int| 0 <= t < len && #[trigger] acks_rec(r, t, y) && bears(r.at(t).fl[2][y].frames, Claim::Is(g));
    let fs = r.at(t).fl[2][y].frames;
    let w = choose|w: int| 0 <= w < fs.len() && fs[w] == g;
    assert(bears(fs, byte(id, o)));
}

/// A frame that a step of the history sent, of the length it says.
pub open spec fn frame_is(f: SpecFrame, id: u64, p: (u64, u64)) -> bool {
    f matches SpecFrame::Stream { stream_id, offset, data, .. } && stream_id == id && offset == p.0 && data.len() == p.1 - p.0
}

#[verifier::spinoff_prover]
proof fn lemma_piece_out(h: Seq<Ev>, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, id: u64, p: (u64, u64), t: int, fin: bool) -> (i: int)
    requires
        ld_ok(r),
        all_low(r),
        tied(sents(r.steps), flights(h, a), m),
        0 <= t < r.steps.len(),
        0 < p.1 - p.0 < FLOOR,
        sent_it(r, t, Claim::Is(RecFrame::Stream { id, off: p.0, len: (p.1 - p.0) as u16, fin })),
    ensures
        0 <= i < frames_out(h, a).len(),
        frame_is(frames_out(h, a)[i].f, id, p),
{
    let g = RecFrame::Stream { id, off: p.0, len: (p.1 - p.0) as u16, fin };
    let n = lemma_sent_in(r, t);
    assert(sents(r.steps).len() == flights(h, a).len()) by {
        reveal(tied);
    }
    lemma_record_of(h, a, r, m, n);
    lemma_flown_told(h, a, n, g);
    let q = flights(h, a)[n].p;
    reveal(told_in);
    let fo = frames_out(h, a);
    let i = choose|i: int| 0 <= i < fo.len() && (#[trigger] fo[i]).k == q.kind && fo[i].pn == q.pn && desc_spec(fo[i].f) == Some(g);
    let (z, j) = lemma_frame_flown(h, a, i);
    lemma_record_of(h, a, r, m, z);
    assert(frame_fits(flights(h, a)[z].p.frames[j]));
    i
}

// =====================================================================================================================
// At a wait
// =====================================================================================================================

/// The history of the slot's connection, as the lemmas above take it.
#[verifier::spinoff_prover]
proof fn lemma_slot_hist(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
    ensures
        ({
            let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
            let (r, m) = (run[k].slots[c].q.h3s.conn.ld, run[k].slots[c].addrs);
            &&& stands(h, a, r, r.steps.len() as int, m, 0, x)
            &&& crate::home_lasting::linked(a, r, r.steps.len() as int)
            &&& all_low(r)
            &&& ld_ok(r) && tied(sents(r.steps), flights(h, a), m)
        }),
{
    hide(server_ok_run);
    let q = run[k].slots[c].q;
    let r = q.h3s.conn.ld;
    lemma_view_phase(h, cfg, ls, run, units, k, c, x);
    lemma_seen_all(h, cfg, ls, run, units, k, c, x);
    crate::home_lasting::lemma_lasting_upto(h, cfg, ls, run, units, k, led_of(run, units, k).0.who[c], x);
    reveal(crate::home_lasting::lasting_slot);
    reveal(seen_all);
    reveal(stands);
    lemma_slot_inv(q);
    reveal(caught);
}

/// A byte below the end of all that was written is acknowledged by the acts only if it is by recovery's history: no frame ends there.
#[verifier::spinoff_prover]
proof fn lemma_unreached(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, id: u64, o: nat)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        all_from(out_of(run[k].slots[c].q), sent_log(run[k].slots[c].q)),
        high_in(run[k].slots[c].q.h3s.conn, id) < run[k].slots[c].q.h3s.v_emitted(id).len(),
        byte_reached(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id, o),
    ensures
        byte_heard(run[k].slots[c].q.h3s.conn, id, o),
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
    if fo[i].f->Stream_fin {
        lemma_log_piece(out_of(q), v.out_log, i);
        lemma_out_of(q);
        lemma_high_ge(logs(v).2, id, i);
    }
    lemma_slot_hist(h, cfg, ls, run, units, k, c, x);
    lemma_reached_got(h, a, v.ld, run[k].slots[c].addrs, x, id, o, i);
}

/// ... and by the acts where it is by the history.
#[verifier::spinoff_prover]
proof fn lemma_reached(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, id: u64, o: nat)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        byte_heard(run[k].slots[c].q.h3s.conn, id, o),
    ensures
        byte_reached(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id, o),
{
    hide(server_ok_run);
    let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
    let v = run[k].slots[c].q.h3s.conn;
    let g = lemma_heard_frame(v, id, o);
    let i = crate::home_reset::lemma_acked_told(h, cfg, ls, run, units, k, c, x, g);
    crate::home_reset::lemma_desc_reached(h, a, i, g, id, o);
}

proof fn lemma_heard_frame(v: SpecConn, id: u64, o: nat) -> (g: RecFrame)
    requires
        byte_heard(v, id, o),
    ensures
        got_once(v, g),
        has_byte(g, id, o),
{
    reveal(acked_once);
    let r = v.ld;
    let (t, y) = choose|t: int, y: int| 0 <= t < r.steps.len() && #[trigger] acks_rec(r, t, y) && bears(r.at(t).fl[2][y].frames, byte(id, o));
    let fs = r.at(t).fl[2][y].frames;
    let i = choose|i: int| 0 <= i < fs.len() && ((#[trigger] fs[i]) matches RecFrame::Stream { id: d, off, len, .. } && d == id && off <= o < off + len);
    assert(bears(fs, Claim::Is(fs[i])));
    fs[i]
}

/// A frame kept whose descriptor has the byte carries it.
#[verifier::spinoff_prover]
proof fn lemma_kept_carries(h: Seq<Ev>, a: Seq<Act>, g: RecFrame, id: u64, o: nat)
    requires
        crate::home_held::kept_in(h, a, g),
        has_byte(g, id, o),
    ensures
        carried_by(h, a, |y: Fr| covers(y, id, o)),
{
    hide(frames_out);
    hide(missing);
    let fo = frames_out(h, a);
    let i = choose|i: int| 0 <= i < fo.len() && (|y: Fr| desc_spec(y.f) == Some(g))(#[trigger] fo[i]) && !missing(h, a, fo[i].k, fo[i].pn);
    let p = |y: Fr| covers(y, id, o);
    assert(p(fo[i]));
}

/// The frame that flies is one that the acts keep.
#[verifier::spinoff_prover]
proof fn lemma_flies_kept(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, id: u64, o: nat) -> (g: RecFrame)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        flies(run[k].slots[c].q.h3s.conn, id, o),
    ensures
        has_byte(g, id, o),
        crate::home_held::kept_in(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], g),
{
    hide(server_ok_run);
    let j = led_of(run, units, k).0.who[c];
    let r = run[k].slots[c].q.h3s.conn.ld;
    let g = choose|g: RecFrame| #[trigger] has_byte(g, id, o) && carry(r.now_state(), Claim::Is(g));
    lemma_view_phase(h, cfg, ls, run, units, k, c, x);
    lemma_seen_all(h, cfg, ls, run, units, k, c, x);
    lemma_carry_kept(h, cfg, ls[j], whole_of(run, units, k)[j], r, run[k].slots[c].addrs, x, g);
    g
}

/// What flies is on its way.
#[verifier::spinoff_prover]
pub proof fn lemma_flies_way(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, id: u64, o: nat)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        all_from(out_of(run[k].slots[c].q), sent_log(run[k].slots[c].q)),
        high_in(run[k].slots[c].q.h3s.conn, id) < run[k].slots[c].q.h3s.v_emitted(id).len(),
        flies(run[k].slots[c].q.h3s.conn, id, o),
    ensures
        on_way(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id, o),
{
    hide(server_ok_run);
    let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
    let g = lemma_flies_kept(h, cfg, ls, run, units, k, c, x, id, o);
    lemma_kept_carries(h, a, g, id, o);
    if byte_reached(h, a, id, o) {
        lemma_unreached(h, cfg, ls, run, units, k, c, x, id, o);
    }
}

/// The short pieces are frames sent, in their order.
#[verifier::spinoff_prover]
pub proof fn lemma_shorts_run(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, id: u64, ps: Seq<(u64, u64)>, o: nat) -> (s: Seq<int>)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        all_from(out_of(run[k].slots[c].q), sent_log(run[k].slots[c].q)),
        high_in(run[k].slots[c].q.h3s.conn, id) < run[k].slots[c].q.h3s.v_emitted(id).len(),
        shorts_on(run[k].slots[c].q.h3s.conn, id, ps, o),
    ensures
        short_run(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id, s, o),
{
    hide(server_ok_run);
    let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
    let v = run[k].slots[c].q.h3s.conn;
    let fo = frames_out(h, a);
    lemma_flies_way(h, cfg, ls, run, units, k, c, x, id, o);
    lemma_slot_hist(h, cfg, ls, run, units, k, c, x);
    let s = Seq::new(ps.len(), |n: int| choose|i: int| 0 <= i < fo.len() && frame_is((#[trigger] fo[i]).f, id, ps[n]));
    assert forall|n: int| 0 <= n < s.len() implies 0 <= #[trigger] s[n] < fo.len() && frame_is(fo[s[n]].f, id, ps[n]) by {
        let p = ps[n];
        assert(sent_piece(v, id, p));
        let (t, fin) = choose|t: int, fin: bool| 0 <= t < v.ld.steps.len() && #[trigger] sent_it(v.ld, t, Claim::Is(RecFrame::Stream { id, off: p.0, len: (p.1 - p.0) as u16, fin }));
        let i = lemma_piece_out(h, a, v.ld, run[k].slots[c].addrs, id, p, t, fin);
        assert(frame_is(fo[i].f, id, ps[n]));
    }
    s
}

/// The runs of bytes acknowledged are the acts'.
#[verifier::spinoff_prover]
pub proof fn lemma_gaps_run(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, id: u64, s: Seq<nat>, o: nat)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        all_from(out_of(run[k].slots[c].q), sent_log(run[k].slots[c].q)),
        high_in(run[k].slots[c].q.h3s.conn, id) < run[k].slots[c].q.h3s.v_emitted(id).len(),
        high(frames_out(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]]), id) == high_in(run[k].slots[c].q.h3s.conn, id),
        gaps_on(run[k].slots[c].q.h3s.conn, id, s, o),
    ensures
        gap_run(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id, s, o),
{
    hide(server_ok_run);
    let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
    lemma_flies_way(h, cfg, ls, run, units, k, c, x, id, o);
    assert forall|i: int| 0 <= i < s.len() implies o < #[trigger] s[i] < high(frames_out(h, a), id) && byte_reached(h, a, id, s[i]) && !byte_reached(
        h,
        a,
        id,
        (s[i] - 1) as nat,
    ) by {
        lemma_reached(h, cfg, ls, run, units, k, c, x, id, s[i]);
        if byte_reached(h, a, id, (s[i] - 1) as nat) {
            lemma_unreached(h, cfg, ls, run, units, k, c, x, id, (s[i] - 1) as nat);
        }
    }
}

} // verus!
