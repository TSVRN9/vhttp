//! RFC 9000 §13.3, of the handshake's CRYPTO data, from the client's first Handshake packet until the handshake is complete: at a wait with
//! nothing left to send, each byte already sent was acknowledged or is in a packet not lost, and with none of it out, so was each byte TLS wrote
//! (`lemma_hs_quiet`).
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
use quic::api::recovery::{bl_count, lost_pending, rec_has_backlog, rec_inv, N_DATA};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::SpecRecovery;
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


use crate::home_road::*;
#[cfg(verus_keep_ghost)]
use quic::codes::AEAD_CONF_LIMIT;

use crate::home_early::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::crypt_kept::*;

verus! {

/// A byte of the Handshake level's CRYPTO data that `under_way` or `early` speaks of.
pub open spec fn crypto_now(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, o: nat) -> bool {
    let k = PacketKind::Handshake;
    hs_open(h, cfg, l, a) && (!crypto_out(h, a, k) || crypto_sent(h, a, k, o) || crypto_unheld(h, cfg, l, a, k))
}

/// None of it is owed.
#[verifier::opaque]
pub open spec fn hs_crypto_quiet(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|o: nat| crypto_now(h, cfg, l, a, o) ==> !#[trigger] owes_crypto(h, cfg, l, a, PacketKind::Handshake, o)
}

/// A record in flight with CRYPTO data: the acts have its packet out.
proof fn lemma_flies_out(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, x: Addr, y: int)
    requires
        seen_all(h, cfg, l, a, r, m, x),
        !given_up(r.now_state(), PacketKind::Handshake),
        flies_crypto(r, y),
    ensures
        crypto_out(h, a, PacketKind::Handshake),
{
    let (k, n) = (PacketKind::Handshake, r.steps.len() as int);
    let f = r.now_state().fl[1];
    let g = choose|g: RecFrame| #[trigger] f[y].frames.contains(g) && says_crypto(g);
    assert(r.at(n) == r.now_state());
    assert(stands(h, a, r, n, m, 0, x)) by {
        reveal(seen_all);
    }
    lemma_record_told(h, a, r, m, x, k, n, y, g);
    let j = lemma_held_out(h, cfg, l, a, r, m, x, k, y);
    reveal(stays_out);
    reveal(told_in);
    let fo = frames_out(h, a);
    let i = choose|i: int| 0 <= i < fo.len() && (#[trigger] fo[i]).k == k && fo[i].pn == f[y].pn && desc_spec(fo[i].f) == Some(g);
    assert(fo[i].f is Crypto);
}

/// A record in flight with byte `o`: the acts have its packet out, not lost.
#[verifier::spinoff_prover]
proof fn lemma_flies_byte(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, x: Addr, y: int, g: RecFrame, o: nat)
    requires
        seen_all(h, cfg, l, a, r, m, x),
        !given_up(r.now_state(), PacketKind::Handshake),
        flies_low(r, y, g, o),
    ensures
        carried_by(h, a, |x: Fr| x.k == PacketKind::Handshake && (x.f matches SpecFrame::Crypto { offset, data } && offset <= o < offset + data.len())),
{
    let (k, n) = (PacketKind::Handshake, r.steps.len() as int);
    let f = r.now_state().fl[1];
    assert(r.at(n) == r.now_state());
    assert(stands(h, a, r, n, m, 0, x)) by {
        reveal(seen_all);
    }
    lemma_record_told(h, a, r, m, x, k, n, y, g);
    let j = lemma_held_out(h, cfg, l, a, r, m, x, k, y);
    reveal(stays_out);
    reveal(told_in);
    let fo = frames_out(h, a);
    let i = choose|i: int| 0 <= i < fo.len() && (#[trigger] fo[i]).k == k && fo[i].pn == f[y].pn && desc_spec(fo[i].f) == Some(g);
    let p = |x: Fr| x.k == PacketKind::Handshake && (x.f matches SpecFrame::Crypto { offset, data } && offset <= o < offset + data.len());
    assert(p(fo[i]));
    assert(!missing(h, a, fo[i].k, fo[i].pn));
}

/// A frame of `ps`'s is in one of its packets.
proof fn lemma_frame_of(now: u64, to: Addr, ps: Seq<SpecOutPacket>, i: int) -> (m: int)
    requires
        0 <= i < frames_of(now, to, ps).len(),
    ensures
        0 <= m < ps.len(),
        ps[m].kind == frames_of(now, to, ps)[i].k,
        ps[m].frames.contains(frames_of(now, to, ps)[i].f),
    decreases ps.len(),
{
    let front = frames_of(now, to, ps.drop_last());
    if i < front.len() {
        lemma_frame_of(now, to, ps.drop_last(), i)
    } else {
        let p = ps.last();
        assert(p.frames[i - front.len()] == frames_of(now, to, ps)[i].f);
        ps.len() - 1
    }
}

/// A frame the acts have out is in a packet of a datagram they sent.
pub proof fn lemma_frame_sent(h: Seq<Ev>, a: Seq<Act>, i: int) -> (r: (int, int))
    requires
        0 <= i < frames_out(h, a).len(),
    ensures
        0 <= r.0 < crate::outs::sents(a).len(),
        0 <= r.1 < crate::outs::sents(a)[r.0].len(),
        crate::outs::sents(a)[r.0][r.1].kind == frames_out(h, a)[i].k,
        crate::outs::sents(a)[r.0][r.1].frames.contains(frames_out(h, a)[i].f),
    decreases a.len(),
{
    let front = frames_out(h, a.drop_last());
    if i < front.len() {
        let (j, m) = lemma_frame_sent(h, a.drop_last(), i);
        assert(crate::outs::sents(a.drop_last()).is_prefix_of(crate::outs::sents(a)));
        (j, m)
    } else {
        match a.last() {
            Act::Sent { at, ps, .. } => {
                let m = lemma_frame_of(ev_now(h[at]), ev_peer(h[at]), ps, i - front.len());
                (crate::outs::sents(a).len() - 1, m)
            },
            _ => (0, 0),
        }
    }
}

/// RFC 9000 §19.6: a byte that the acts have sent is one the connection's context counts as sent.
#[verifier::spinoff_prover]
proof fn lemma_sent_low(h: Seq<Ev>, cfg: SpecConfig, m: Life, a: Seq<Act>, q: SpecQuicServer, o: nat)
    requires
        crate::outs::sents(m.acts) == sent_log(q),
        quic::api_spec::crypto_log::crypto_below(q.h3s.conn.out_log, q.h3s.conn.crypto.ctx_h.sent_end_spec() as nat),
        strip(a) == strip(m.acts),
        starts(a) && starts(m.acts),
        crypto_sent(h, a, PacketKind::Handshake, o),
    ensures
        o < q.h3s.conn.crypto.ctx_h.sent_end_spec(),
{
    let v = q.h3s.conn;
    crate::blind_rest::lemma_folds(h, cfg, m, m, a, m.acts);
    let fo = frames_out(h, m.acts);
    let i = choose|i: int| 0 <= i < fo.len() && (#[trigger] fo[i]).k == PacketKind::Handshake && (fo[i].f matches SpecFrame::Crypto { offset, data }
        && offset <= o < offset + data.len());
    let (j, n) = lemma_frame_sent(h, m.acts, i);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(v);
    assert(crate::outs::sents(m.acts) == sent_log(q));
    let d = v.out_log[j];
    assert(sent_log(q)[j] == d.packets);
    assert(quic::api_spec::crypto_log::dgram_below(d, v.crypto.ctx_h.sent_end_spec() as nat)) by {
        assert(quic::api_spec::crypto_log::crypto_below(v.out_log, v.crypto.ctx_h.sent_end_spec() as nat));
    }
    let p = d.packets[n];
    assert(p.kind is Handshake);
    assert(quic::api_spec::crypto_log::frames_below(p.frames, v.crypto.ctx_h.sent_end_spec() as nat));
    let w = choose|w: int| 0 <= w < p.frames.len() && p.frames[w] == fo[i].f;
    assert(p.frames[w] is Crypto);
}

/// What the client acknowledged of it is in a packet not missing.
#[verifier::spinoff_prover]
proof fn lemma_low_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, t: int, y: int,
    g: RecFrame, o: nat)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        seen_all(h, cfg, l, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c].q.h3s.conn.ld, run[k].slots[c].addrs, x),
        got_low(run[k].slots[c].q.h3s.conn.ld, t, y, g, o),
    ensures
        carried_by(
            h,
            whole_of(run, units, k)[led_of(run, units, k).0.who[c]],
            |x: Fr| x.k == PacketKind::Handshake && (x.f matches SpecFrame::Crypto { offset, data } && offset <= o < offset + data.len()),
        ),
{
    hide(server_ok_run);
    let r = run[k].slots[c].q.h3s.conn.ld;
    let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
    let kd = PacketKind::Handshake;
    assert(r.steps[t].act->Acked_k == kd);
    assert(stands(h, a, r, r.steps.len() as int, run[k].slots[c].addrs, 0, x) && ld_ok(r)) by {
        reveal(seen_all);
        reveal(stands);
    }
    quic::api_spec::ld_thm::lemma_at(r, t);
    lemma_step_got(h, cfg, run, units, k, c, t, y);
    lemma_record_told(h, a, r, run[k].slots[c].addrs, x, kd, t, y, g);
    reveal(told_in);
    let fo = frames_out(h, a);
    let i = choose|i: int| 0 <= i < fo.len() && (#[trigger] fo[i]).k == kd && fo[i].pn == r.at(t).fl[1][y].pn && desc_spec(fo[i].f) == Some(g);
    let p = |x: Fr| x.k == PacketKind::Handshake && (x.f matches SpecFrame::Crypto { offset, data } && offset <= o < offset + data.len());
    assert(p(fo[i]));
    assert(!missing(h, a, fo[i].k, fo[i].pn));
}

/// What TLS wrote by the acts of `m` is what it wrote by `a` of `l`.
proof fn lemma_written_life(s: SpecServer, l: Life, m: Life, a: Seq<Act>, q: SpecQuicServer)
    requires
        known(s.hist, s.cfg, m, q),
        crate::dropped::slot_sound(q),
        q.h3s.conn.v_phase_spec() is Open,
        q.h3s.conn.v_live(PacketKind::Handshake),
        l.tp == m.tp,
        strip(a) == strip(m.acts),
        starts(a) && starts(m.acts),
    ensures
        q.h3s.conn.v_crypto_written_spec(PacketKind::Handshake) == tls_messages(tls(s.hist, s.cfg, l, a).1, level_of(PacketKind::Handshake)),
{
    lemma_tls_queued(s, m, q);
    crate::sealed::lemma_tls_life(s.hist, s.cfg, m, l, a);
    crate::blind_rest::lemma_folds(s.hist, s.cfg, m, m, a, m.acts);
}

/// The whole acts are the life's, with recovery's.
#[verifier::spinoff_prover]
pub proof fn lemma_acts_whole(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            let (a, m) = (whole_of(run, units, k)[j], led_of(run, units, k).0.ls[j].acts);
            strip(a) == strip(m) && starts(a) && starts(m)
        }),
{
    hide(server_ok_run);
    let w = led_of(run, units, k).0;
    let j = w.who[c];
    lemma_view_in(h, cfg, run, units, k);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    reveal(wholes);
    assert(ticks_ok(run[k].hist, w.ls[j]));
}

/// What TLS wrote is what the connection has of the level.
#[verifier::spinoff_prover]
proof fn lemma_view_written(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].hist == h,
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        crate::dropped::slot_sound(run[k].slots[c].q),
        run[k].slots[c].q.h3s.conn.v_live(PacketKind::Handshake),
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            run[k].slots[c].q.h3s.conn.v_crypto_written_spec(PacketKind::Handshake) == tls_messages(tls(h, cfg, ls[j], whole_of(run, units, k)[j]).1, Level::Handshake)
        }),
{
    hide(server_ok_run);
    let (w, q) = (led_of(run, units, k).0, run[k].slots[c].q);
    let j = w.who[c];
    let a = whole_of(run, units, k)[j];
    lemma_view_in(h, cfg, run, units, k);
    lemma_slot_known(h, cfg, run, units, k, c);
    lemma_acts_whole(h, cfg, run, units, k, c);
    lemma_cfg_upto(h, cfg, run, units, k);
    lemma_written_life(run[k], ls[j], w.ls[j], a, q);
}

/// A byte the acts of a view sent, its connection counts as sent.
#[verifier::spinoff_prover]
proof fn lemma_sent_below(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, o: nat)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        crate::dropped::slot_sound(run[k].slots[c].q),
        crypto_sent(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], PacketKind::Handshake, o),
    ensures
        o < run[k].slots[c].q.h3s.conn.crypto.ctx_h.sent_end_spec(),
{
    hide(server_ok_run);
    let (w, q) = (led_of(run, units, k).0, run[k].slots[c].q);
    let j = w.who[c];
    let (a, v) = (whole_of(run, units, k)[j], q.h3s.conn);
    assert(crate::outs::sents(w.ls[j].acts) == sent_log(q)) by {
        lemma_view_in(h, cfg, run, units, k);
        lemma_slot_known(h, cfg, run, units, k, c);
        reveal(known);
    }
    lemma_acts_whole(h, cfg, run, units, k, c);
    assert(quic::api_spec::crypto_log::crypto_below(v.out_log, v.crypto.ctx_h.sent_end_spec() as nat)) by {
        assert(quic::api::conn::conn_inv(v)) by {
            reveal(crate::dropped::slot_sound);
        }
    }
    lemma_sent_low(h, cfg, w.ls[j], a, q, o);
}

/// A byte the acts sent is in a packet of theirs not lost.
#[verifier::spinoff_prover]
proof fn lemma_sent_carried(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, o: nat)
    requires
        crypto_rests(h, cfg, ls, run, units, k, c, x),
        hs_open(
            h,
            cfg,
            ls[led_of(run, units, k).0.who[c]],
            whole_of(run, units, k)[led_of(run, units, k).0.who[c]],
        ),
        crypto_sent(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], PacketKind::Handshake, o),
        discarded(
            h,
            cfg,
            ls[led_of(run, units, k).0.who[c]],
            whole_of(run, units, k)[led_of(run, units, k).0.who[c]],
            PacketKind::Initial,
        ) || !rec_has_backlog(run[k].slots[c].q.h3s.conn.ld.now_state().v),
    ensures
        carried_by(
            h,
            whole_of(run, units, k)[led_of(run, units, k).0.who[c]],
            |x: Fr| x.k == PacketKind::Handshake && (x.f matches SpecFrame::Crypto { offset, data } && offset <= o < offset + data.len()),
        ),
{
    hide(server_ok_run);
    let (w, q) = (led_of(run, units, k).0, run[k].slots[c].q);
    let j = w.who[c];
    let (l, a, v) = (ls[j], whole_of(run, units, k)[j], q.h3s.conn);
    lemma_hs_free(h, cfg, ls, run, units, k, c, x);
    lemma_seen_all(h, cfg, ls, run, units, k, c, x);
    lemma_sent_below(h, cfg, run, units, k, c, o);
    assert(quic::api::conn::conn_inv(v)) by {
        reveal(crate::dropped::slot_sound);
    }
    lemma_unlost(h, cfg, l, a, run[k].slots[c], x);
    let (t, y, g) = lemma_hs_sent(v, o);
    if flies_low(v.ld, y, g, o) {
        lemma_flies_byte(h, cfg, l, a, v.ld, run[k].slots[c].addrs, x, y, g, o);
    } else {
        lemma_low_kept(h, cfg, l, run, units, k, c, x, t, y, g, o);
    }
}

/// What the client acknowledged of it, an ACK frame that came names.
#[verifier::spinoff_prover]
proof fn lemma_low_named(h: Seq<Ev>, cfg: SpecConfig, l: Life, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, t: int, y: int,
    g: RecFrame, o: nat) -> (i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        seen_all(h, cfg, l, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c].q.h3s.conn.ld, run[k].slots[c].addrs, x),
        got_low(run[k].slots[c].q.h3s.conn.ld, t, y, g, o),
    ensures
        ({
            let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
            let fo = frames_out(h, a);
            &&& 0 <= i < fo.len() && fo[i].k == PacketKind::Handshake && ack_got(h, a, PacketKind::Handshake, fo[i].pn)
            &&& fo[i].f matches SpecFrame::Crypto { data, .. } && data.len() > 0
        }),
{
    hide(server_ok_run);
    let r = run[k].slots[c].q.h3s.conn.ld;
    let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
    let kd = PacketKind::Handshake;
    assert(r.steps[t].act->Acked_k == kd);
    assert(stands(h, a, r, r.steps.len() as int, run[k].slots[c].addrs, 0, x) && ld_ok(r)) by {
        reveal(seen_all);
        reveal(stands);
    }
    quic::api_spec::ld_thm::lemma_at(r, t);
    lemma_step_got(h, cfg, run, units, k, c, t, y);
    lemma_record_told(h, a, r, run[k].slots[c].addrs, x, kd, t, y, g);
    reveal(told_in);
    let fo = frames_out(h, a);
    let i = choose|i: int| 0 <= i < fo.len() && (#[trigger] fo[i]).k == kd && fo[i].pn == r.at(t).fl[1][y].pn && desc_spec(fo[i].f) == Some(g);
    assert(fo[i].f is Crypto);
    i
}

/// RFC 9000 §13: it has nothing that `crypto_unheld` speaks of. Each byte short of the sent mark was sent, so `FLOOR` bytes or more are
/// still to go, and with nothing due only a full record of acknowledged ranges holds them, so that a CRYPTO packet was acknowledged.
#[verifier::spinoff_prover]
proof fn lemma_byte_unheld(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        crypto_rests(h, cfg, ls, run, units, k, c, x),
        hs_open(
            h,
            cfg,
            ls[led_of(run, units, k).0.who[c]],
            whole_of(run, units, k)[led_of(run, units, k).0.who[c]],
        ),
        discarded(
            h,
            cfg,
            ls[led_of(run, units, k).0.who[c]],
            whole_of(run, units, k)[led_of(run, units, k).0.who[c]],
            PacketKind::Initial,
        ) || !rec_has_backlog(run[k].slots[c].q.h3s.conn.ld.now_state().v),
    ensures
        !crypto_unheld(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], PacketKind::Handshake),
{
    hide(server_ok_run);
    let (w, q) = (led_of(run, units, k).0, run[k].slots[c].q);
    let j = w.who[c];
    let (l, a, kd, v) = (ls[j], whole_of(run, units, k)[j], PacketKind::Handshake, q.h3s.conn);
    if crypto_unheld(h, cfg, l, a, kd) {
        lemma_hs_free(h, cfg, ls, run, units, k, c, x);
        lemma_view_written(h, cfg, ls, run, units, k, c);
        lemma_seen_all(h, cfg, ls, run, units, k, c, x);
        assert(quic::api::conn::conn_inv(v)) by {
            reveal(crate::dropped::slot_sound);
        }
        let n = v.v_crypto_written_spec(kd).len();
        let o = (n - quic::ranges::FLOOR) as nat;
        if o < v.crypto.ctx_h.sent_end_spec() {
            lemma_unlost(h, cfg, l, a, run[k].slots[c], x);
            let (t, y, g) = lemma_hs_sent(v, o);
            if flies_low(v.ld, y, g, o) {
                lemma_flies_byte(h, cfg, l, a, v.ld, run[k].slots[c].addrs, x, y, g, o);
            } else {
                lemma_low_kept(h, cfg, l, run, units, k, c, x, t, y, g, o);
            }
            assert(crypto_sent(h, a, kd, o));
        } else {
            let (t, y, g, o2) = lemma_hs_fresh(v);
            let i = lemma_low_named(h, cfg, l, run, units, k, c, x, t, y, g, o2);
        }
    }
}

/// Byte `o` may go though loss recovery's queue is not empty: it was sent, or nothing can hold it (`crypto_unheld`). One that never went while
/// none is out may wait behind short pieces whose acknowledgement is in the queue still.
pub open spec fn byte_lets(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, v: SpecRecovery, k: PacketKind, o: nat) -> bool {
    rec_has_backlog(v) ==> crypto_sent(h, a, k, o) || crypto_unheld(h, cfg, l, a, k)
}

/// At a view whose slot has sent all it could.
#[verifier::spinoff_prover]
pub proof fn lemma_byte_quiet(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, o: nat)
    requires
        crypto_rests(h, cfg, ls, run, units, k, c, x),
        crypto_now(
            h,
            cfg,
            ls[led_of(run, units, k).0.who[c]],
            whole_of(run, units, k)[led_of(run, units, k).0.who[c]],
            o,
        ),
        byte_lets(
            h,
            cfg,
            ls[led_of(run, units, k).0.who[c]],
            whole_of(run, units, k)[led_of(run, units, k).0.who[c]],
            run[k].slots[c].q.h3s.conn.ld.now_state().v,
            PacketKind::Handshake,
            o,
        ),
        // Before the first Handshake packet the queue is empty (`quic::api_spec::road_early`).
        discarded(
            h,
            cfg,
            ls[led_of(run, units, k).0.who[c]],
            whole_of(run, units, k)[led_of(run, units, k).0.who[c]],
            PacketKind::Initial,
        ) || !rec_has_backlog(run[k].slots[c].q.h3s.conn.ld.now_state().v),
    ensures
        !owes_crypto(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], PacketKind::Handshake, o),
{
    hide(server_ok_run);
    let (w, q) = (led_of(run, units, k).0, run[k].slots[c].q);
    let j = w.who[c];
    let (l, a, kd, v) = (ls[j], whole_of(run, units, k)[j], PacketKind::Handshake, q.h3s.conn);
    if owes_crypto(h, cfg, l, a, kd, o) {
        lemma_hs_free(h, cfg, ls, run, units, k, c, x);
        lemma_view_written(h, cfg, ls, run, units, k, c);
        lemma_seen_all(h, cfg, ls, run, units, k, c, x);
        assert(quic::api::conn::conn_inv(v)) by {
            reveal(crate::dropped::slot_sound);
        }
        lemma_byte_unheld(h, cfg, ls, run, units, k, c, x);
        if crypto_sent(h, a, kd, o) {
            lemma_sent_carried(h, cfg, ls, run, units, k, c, x, o);
        } else {
            // `under_way` has it while none are out, and then the queue is empty.
            let (t, y, g) = lemma_hs_got(v, o);
            if flies_crypto(v.ld, y) {
                lemma_flies_out(h, cfg, l, a, v.ld, run[k].slots[c].addrs, x, y);
            } else {
                lemma_low_kept(h, cfg, l, run, units, k, c, x, t, y, g, o);
            }
        }
    }
}

/// Loss recovery keeps no CRYPTO data back: its queue holds no packet lost that is yet to be declared (nothing goes until then: RFC 9002
/// §7.6.2, `quic::api::recovery::cwnd_gate`), and if it holds any its table of packets has room.
#[verifier::opaque]
pub open spec fn rec_free(v: SpecRecovery) -> bool {
    !lost_pending(v) && (rec_has_backlog(v) ==> v.records_total < N_DATA)
}

/// ... and it stands where its history does.
pub open spec fn rec_lets(q: SpecQuicServer) -> bool {
    let v = q.h3s.conn.ld.now_state().v;
    q.h3s.conn.rs == Some(v) && rec_free(v)
}

/// An empty queue keeps nothing back.
pub proof fn lemma_empty_free(v: SpecRecovery)
    requires
        !rec_has_backlog(v),
    ensures
        rec_free(v),
{
    reveal(rec_free);
}

/// No packet of the Handshake space that recovery found lost waits.
proof fn lemma_unlost(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: SpecSlot, x: Addr)
    requires
        rec_lets(s.q),
        seen_all(h, cfg, l, a, s.q.h3s.conn.ld, s.addrs, x),
        !given_up(s.q.h3s.conn.ld.now_state(), PacketKind::Handshake),
    ensures
        hs_unlost(s.q.h3s.conn.ld),
{
    reveal(rec_free);
    reveal(seen_all);
    reveal(stands);
}

/// What a view gives (`rest_held`): the polls are over, and the slot has nothing more it could send.
pub open spec fn crypto_rests(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr) -> bool {
    &&& server_ok_run(h, cfg, run, units)
    &&& crate::flushed::polls_end(run, units, 0, units.len() as int)
    &&& 0 <= k <= units.len()
    &&& run[k].hist == h
    &&& tps_as(led_of(run, units, k).0, ls)
    &&& led_of(run, units, k).0.who.contains_key(c)
    &&& run[k].slots[c].q.h3s.conn.v_phase_spec() is Open
    &&& stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x)
    &&& rec_lets(run[k].slots[c].q)
    &&& run[k].slots[c].q.h3s.conn.v_crypto_out()
    &&& run[k].slots[c].q.h3s.conn.v_probes_out()
    &&& crate::settled::hs_numbers_left(run[k].slots[c].q.h3s.conn)
    &&& crate::dropped::slot_sound(run[k].slots[c].q)
    &&& crate::slot_paths::slot_on_paths(run[k].slots[c])
    &&& may_go(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]])
}

/// Loss recovery holds nothing back.
#[verifier::spinoff_prover]
proof fn lemma_view_unheld(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        crypto_rests(h, cfg, ls, run, units, k, c, x),
    ensures
        hs_unheld(run[k].slots[c].q.h3s.conn.ld.now_state().v, 0),
        !rec_has_backlog(run[k].slots[c].q.h3s.conn.ld.now_state().v) ==> quic::api_spec::road::unheld(
            run[k].slots[c].q.h3s.conn.ld.now_state().v,
            0,
        ),
{
    hide(server_ok_run);
    let (w, s) = (led_of(run, units, k).0, run[k].slots[c]);
    let j = w.who[c];
    let (l, a, r) = (ls[j], whole_of(run, units, k)[j], s.q.h3s.conn.ld);
    lemma_view_phase(h, cfg, ls, run, units, k, c, x);
    lemma_view_weighs(h, cfg, ls, run, units, k, c, x);
    lemma_met_upto(h, cfg, ls, run, units, k, j, x);
    assert(r.now_state().v.burst_sent <= burst_most(h, a)) by {
        reveal(view_met);
        reveal(slot_met);
        reveal(stands_met);
    }
    lemma_seen_all(h, cfg, ls, run, units, k, c, x);
    assert(!given_up(r.now_state(), PacketKind::OneRtt)) by {
        reveal(seen_all);
        assert(!discarded(h, cfg, l, a, PacketKind::OneRtt));
    }
    reveal(rec_free);
    if !rec_has_backlog(r.now_state().v) {
        lemma_unheld(h, cfg, l, a, r, s.addrs, x);
    } else {
        assert(current_path(h, cfg, l, a) == x) by {
            reveal(seen_all);
        }
    }
}

/// Its Handshake space has no CRYPTO data to send.
#[verifier::spinoff_prover]
proof fn lemma_hs_free(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        crypto_rests(h, cfg, ls, run, units, k, c, x),
        hs_open(
            h,
            cfg,
            ls[led_of(run, units, k).0.who[c]],
            whole_of(run, units, k)[led_of(run, units, k).0.who[c]],
        ),
        // Before the first Handshake packet the queue is empty (`quic::api_spec::road_early`).
        discarded(
            h,
            cfg,
            ls[led_of(run, units, k).0.who[c]],
            whole_of(run, units, k)[led_of(run, units, k).0.who[c]],
            PacketKind::Initial,
        ) || !rec_has_backlog(run[k].slots[c].q.h3s.conn.ld.now_state().v),
    ensures
        !run[k].slots[c].q.h3s.conn.v_crypto_due(PacketKind::Handshake),
        run[k].slots[c].q.h3s.conn.live.live_h,
        run[k].slots[c].q.h3s.conn.v_live(PacketKind::Handshake),
        !given_up(run[k].slots[c].q.h3s.conn.ld.now_state(), PacketKind::Handshake),
{
    hide(server_ok_run);
    lemma_view_unheld(h, cfg, ls, run, units, k, c, x);
    let (w, s) = (led_of(run, units, k).0, run[k].slots[c]);
    let j = w.who[c];
    let (l, a, q, r) = (ls[j], whole_of(run, units, k)[j], s.q, s.q.h3s.conn.ld);
    assert(quic::api_spec::p4d::conf_limit() == AEAD_CONF_LIMIT);
    if discarded(h, cfg, l, a, PacketKind::Initial) {
        lemma_view_early(h, cfg, ls, run, units, k, c, x);
        lemma_slot_hs(q);
        lemma_got_road(h, cfg, ls, run, units, k, c, x);
        lemma_sent_count(h, cfg, run, units, k, c);
        lemma_hs_number_left(h, w.ls[j].acts, q);
        lemma_slot_inv(q);
        lemma_slot_zero();
        assert(quic::api::conn::conn_inv(q.h3s.conn)) by {
            reveal(crate::dropped::slot_sound);
        }
        lemma_hs_kept_of(q.h3s.conn);
        lemma_hs_crypto_gone(q.h3s.conn);
    } else {
        crate::home_first::lemma_first_view(h, cfg, ls, run, units, k, c, x);
        lemma_slot_zero();
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_live(q.h3s.conn, PacketKind::Handshake);
        // the drained connection is open, so its Initial space has a packet number left
        assert(q.h3s.conn.v_sent(PacketKind::Initial).next_pn_spec() < AEAD_CONF_LIMIT) by {
            reveal(crate::settled::hs_numbers_left);
        }
        assert(quic::api::conn::conn_inv(q.h3s.conn)) by {
            reveal(crate::dropped::slot_sound);
        }
        lemma_hs_kept_of(q.h3s.conn);
        quic::api_spec::road_early::lemma_early_crypto_gone(q.h3s.conn, PacketKind::Handshake);
    }
}

/// Its loss recovery is the one its logs tell, and has not given the Handshake space up.
#[verifier::spinoff_prover]
proof fn lemma_hs_kept_of(v: SpecConn)
    requires
        quic::api::conn::conn_inv(v),
        v.v_phase_spec() is Open,
        !given_up(v.ld.now_state(), PacketKind::Handshake),
    ensures
        quic::conn::conn_ld_ok(v),
        v.rs == Some(v.ld.now_state().v),
        v.rs->0.space_gen[1] == 0,
{
    reveal(quic::conn::conn_ld_ok);
}

pub proof fn lemma_hs_quiet(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        crypto_rests(h, cfg, ls, run, units, k, c, x),
        !rec_has_backlog(run[k].slots[c].q.h3s.conn.ld.now_state().v),
    ensures
        hs_crypto_quiet(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
{
    hide(server_ok_run);
    let j = led_of(run, units, k).0.who[c];
    let (l, a) = (ls[j], whole_of(run, units, k)[j]);
    reveal(hs_crypto_quiet);
    assert forall|o: nat| crypto_now(h, cfg, l, a, o) implies !#[trigger] owes_crypto(h, cfg, l, a, PacketKind::Handshake, o) by {
        lemma_byte_quiet(h, cfg, ls, run, units, k, c, x, o);
    }
}

/// The Initial level's CRYPTO data is gone with its keys.
#[verifier::spinoff_prover]
proof fn lemma_only_hs(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, o: nat)
    requires
        under_way(h, cfg, l, a, Duty::Crypto(k, o)),
        owes_crypto(h, cfg, l, a, k, o),
    ensures
        k is Handshake,
{
    hide(hs_complete);
    hide(tls);
    hide(tls_messages);
    hide(frames_out);
    hide(carried_by);
    hide(crypto_out);
}

proof fn lemma_crypto_owed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, k: PacketKind, o: nat)
    requires
        owes(h, cfg, l, a, until, Duty::Crypto(k, o)),
    ensures
        owes_crypto(h, cfg, l, a, k, o),
        may_go(h, cfg, l, a),
{
    hide(spent);
}

/// ... of one byte.
pub proof fn lemma_byte_paid(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, k: PacketKind, o: nat)
    requires
        may_go(h, cfg, l, a) && k is Handshake ==> !owes_crypto(h, cfg, l, a, PacketKind::Handshake, o),
        under_way(h, cfg, l, a, Duty::Crypto(k, o)),
    ensures
        !owes(h, cfg, l, a, until, Duty::Crypto(k, o)),
{
    hide(owes);
    hide(may_go);
    hide(under_way);
    hide(owes_crypto);
    if owes(h, cfg, l, a, until, Duty::Crypto(k, o)) {
        lemma_crypto_owed(h, cfg, l, a, until, k, o);
        lemma_only_hs(h, cfg, l, a, k, o);
    }
}

/// So it is of the Handshake level, whichever of the two speaks of it.
#[verifier::spinoff_prover]
proof fn lemma_now(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, o: nat)
    requires
        under_way(h, cfg, l, a, Duty::Crypto(k, o)) || early(h, cfg, l, a, Duty::Crypto(k, o)),
        owes_crypto(h, cfg, l, a, k, o),
    ensures
        k is Handshake,
        crypto_now(h, cfg, l, a, o),
{
    hide(hs_complete);
    hide(tls);
    hide(owes_crypto);
    hide(crypto_out);
    hide(crypto_sent);
    hide(crypto_unheld);
    hide(heard_room);
    if under_way(h, cfg, l, a, Duty::Crypto(k, o)) {
        lemma_only_hs(h, cfg, l, a, k, o);
    }
}

/// So the duty is not owed.
#[verifier::spinoff_prover]
pub proof fn lemma_hs_paid(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, k: PacketKind, o: nat)
    requires
        may_go(h, cfg, l, a) ==> hs_crypto_quiet(h, cfg, l, a),
        under_way(h, cfg, l, a, Duty::Crypto(k, o)) || early(h, cfg, l, a, Duty::Crypto(k, o)),
    ensures
        !owes(h, cfg, l, a, until, Duty::Crypto(k, o)),
{
    hide(owes);
    hide(may_go);
    hide(under_way);
    hide(early);
    hide(crypto_now);
    hide(owes_crypto);
    if owes(h, cfg, l, a, until, Duty::Crypto(k, o)) {
        lemma_crypto_owed(h, cfg, l, a, until, k, o);
        lemma_now(h, cfg, l, a, k, o);
        reveal(hs_crypto_quiet);
    }
}

} // verus!
