//! RFC 9000 §4.1, §13.3, of stream data never sent: at a wait the client's credit lets none of it go, or it is `held_up` (`lemma_news_quiet`).
//! quic says why (`h3s_new`).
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

verus! {

/// The client's transport parameters are those the events `ev` tell.
#[verifier::opaque]
pub open spec fn theirs(v: SpecConn, ev: Seq<SpecTlsEvent>) -> bool {
    v.hs.peer_tp matches Some(t) ==> t@ == their_tp(ev)
}

/// The client's transport parameters are those TLS was told.
proof fn lemma_their_tp(q: SpecQuicServer)
    requires
        tp_told(q.h3s.conn, q.tls),
        quictls::api_spec::qs_tls::params_ok(q.log, q.tls),
    ensures
        theirs(q.h3s.conn, answers(q.log)),
{
    hide(quic::tp::rfc_transport_params);
    reveal(theirs);
    crate::credit::lemma_params_same(answers(q.log));
}

/// ... and those the acts of the life tell.
proof fn lemma_slot_theirs(h: Seq<Ev>, cfg: SpecConfig, s: SpecServer, w: World, fs: Seq<Seq<Act>>, l: Life, c: ConnId, x: Addr)
    requires
        seen_at(h, cfg, s, w, fs),
        world_ok(s, w),
        s.hist.is_prefix_of(h),
        w.who.contains_key(c),
        0 <= w.who[c] < w.ls.len(),
        l.tp == w.ls[w.who[c]].tp,
        crate::dropped::slot_sound(s.slots[c].q),
        s.slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, w, w.who[c], x),
    ensures
        theirs(s.slots[c].q.h3s.conn, tls(h, cfg, l, fs[w.who[c]]).1),
{
    let j = w.who[c];
    let q = s.slots[c].q;
    assert(homebody(h, w.ls[j].acts, x)) by {
        reveal(stayed);
    }
    lemma_before_unit(h, cfg, l, s, w, fs, c, x);
    assert(slot_told(s.hist, s.cfg, w.ls[j], q)) by {
        reveal(heard_ok);
    }
    assert(tls(h, cfg, l, fs[j]).1 == answers(q.log) && quictls::api_spec::qs_tls::params_ok(q.log, q.tls)) by {
        reveal(quictls::api_spec::qs_tls::ran_ok);
    }
    lemma_sound_told(q);
    lemma_their_tp(q);
}

#[verifier::spinoff_prover]
pub(crate) proof fn lemma_view_theirs(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        sent_done(h, cfg, ls, run, units, k, c, x),
    ensures
        theirs(run[k].slots[c].q.h3s.conn, tls(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]).1),
{
    hide(server_ok_run);
    let w = led_of(run, units, k).0;
    let j = w.who[c];
    lemma_read_seen(h, cfg, run, units, k);
    lemma_view_phase(h, cfg, ls, run, units, k, c, x);
    assert(ls[j].tp == w.ls[j].tp);
    lemma_slot_theirs(h, cfg, run[k], w, whole_of(run, units, k), ls[j], c, x);
}

/// Every frame recovery holds or that was acknowledged is in the log.
#[verifier::spinoff_prover]
pub proof fn lemma_logged(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
    ensures
        logged(run[k].slots[c].q.h3s.conn),
{
    hide(server_ok_run);
    let (a, v) = (whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c].q.h3s.conn);
    let fo = frames_out(h, a);
    lemma_view_frames(h, cfg, run, units, k, c);
    reveal(logged);
    assert forall|g: RecFrame| #[trigger] stays(v.ld, g) implies in_log(v, g) by {
        lemma_stays_kept(h, cfg, ls, run, units, k, c, x, g);
        let n = choose|n: int| 0 <= n < fo.len() && (|y: Fr| desc_spec(y.f) == Some(g))(#[trigger] fo[n]) && !missing(h, a, fo[n].k, fo[n].pn);
        assert(bare(fo)[n] == fo[n].f);
        assert(logs(v).2[n] == fo[n].f);
    }
}

/// Data that recovery holds is in a packet neither acknowledged nor lost.
proof fn lemma_lofted_air(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, x: Addr, id: u64, g: RecFrame, o: nat)
    requires
        seen_all(h, cfg, l, a, r, m, x),
        !given_up(r.now_state(), PacketKind::OneRtt),
        !rec_has_backlog(r.now_state().v),
        carry(r.now_state(), Claim::Is(g)),
        has_byte(g, id, o),
    ensures
        airborne(h, a, id),
{
    let (k, n) = (PacketKind::OneRtt, r.steps.len() as int);
    let f = r.now_state().fl[2];
    assert(quic::api_spec::ld_held::aloft(r.now_state(), Claim::Is(g))) by {
        reveal(waits);
    }
    reveal(quic::api_spec::ld_held::aloft);
    let y = choose|y: int| 0 <= y < f.len() && bears((#[trigger] f[y]).frames, Claim::Is(g));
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
    assert(!is_acked(a, fo[i].k, fo[i].pn) && !is_lost(a, fo[i].k, fo[i].pn));
}

#[verifier::spinoff_prover]
proof fn lemma_air(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, id: u64)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        lofted(run[k].slots[c].q.h3s.conn, id),
    ensures
        airborne(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id),
{
    hide(server_ok_run);
    let j = led_of(run, units, k).0.who[c];
    let r = run[k].slots[c].q.h3s.conn.ld;
    lemma_view_phase(h, cfg, ls, run, units, k, c, x);
    lemma_seen_all(h, cfg, ls, run, units, k, c, x);
    let (g, o) = choose|g: RecFrame, o: nat| #[trigger] has_byte(g, id, o) && carry(r.now_state(), Claim::Is(g));
    lemma_lofted_air(h, cfg, ls[j], whole_of(run, units, k)[j], r, run[k].slots[c].addrs, x, id, g, o);
}

/// What the connection `q` wrote, as the life `m` has it and `l` has it after.
pub open spec fn wrote_as(q: SpecQuicServer, l: Life) -> bool {
    &&& h3s_bytes_ok(q.h3s)
    &&& all_from(out_of(q), sent_log(q))
    &&& forall|id: u64| #[trigger] q.h3s.v_emitted(id).len() <= VARINT_MAX
    &&& forall|id: u64| #[trigger] q.h3s.v_emitted(id).len() > 0 ==> l.out.contains_key(id) && q.h3s.v_emitted(id).len() <= l.out[id].len()
    &&& q.h3s.started ==> q.h3s.v_emitted(3).len() >= ctrl_preamble().len()
    &&& forall|j: u64| j % 4 != 0 && j != 3 ==> (#[trigger] q.h3s.v_emitted(j)).len() == 0
}

proof fn lemma_wrote_as(h: Seq<Ev>, cfg: SpecConfig, m: Life, l: Life, q: SpecQuicServer)
    requires
        known(h, cfg, m, q),
        q.h3s.conn.v_phase_spec() is Open,
        forall|id: u64| id % 4 == 0 && #[trigger] m.out.contains_key(id) ==> l.out.contains_key(id) && l.out[id] == m.out[id],
        m.out.contains_key(3) ==> l.out.contains_key(3) && m.out[3].is_prefix_of(l.out[3]),
    ensures
        wrote_as(q, l),
{
    hide(goaway_frames);
    reveal(known);
    lemma_out_of(q);
    reveal(crate::h3_run::held);
    crate::said::lemma_conn_fits(cfg, q.h3s);
    lemma_conn_own(cfg, q.h3s);
    reveal(conn_own_ok);
    assert forall|id: u64| #[trigger] q.h3s.v_emitted(id).len() > 0 implies l.out.contains_key(id) && q.h3s.v_emitted(id).len() <= l.out[id].len() by {
        assert(out_of(q).contains_key(id));
    }
    reveal(conn_replied);
    reveal(quic::api_spec::h3s_ensures::h3s_own_at);
    assert forall|j: u64| j % 4 != 0 && j != 3 implies (#[trigger] q.h3s.v_emitted(j)).len() == 0 by {
        assert((q.h3s.emitted)(j).len() == 0);
    }
}

/// A frame with the end of stream `id` ends where what was written does: every byte of it was sent.
pub proof fn lemma_end_high(q: SpecQuicServer, id: u64, g: RecFrame)
    requires
        logged(q.h3s.conn),
        stays(q.h3s.conn.ld, g),
        has_end(g, id),
        all_from(out_of(q), sent_log(q)),
    ensures
        q.h3s.v_emitted(id).len() <= high_in(q.h3s.conn, id),
{
    let v = q.h3s.conn;
    reveal(logged);
    let s = logs(v).2;
    let i = choose|i: int| 0 <= i < s.len() && desc_spec(#[trigger] s[i]) == Some(g);
    assert(v.v_out_log() == v.out_log) by {
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(v);
    }
    lemma_log_piece(out_of(q), v.out_log, i);
    lemma_out_of(q);
    lemma_high_ge(s, id, i);
}

/// The client's credit has room for the first byte of stream `id` never sent, and it is there.
#[verifier::opaque]
pub open spec fn new_fits(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64) -> bool {
    let (ev, g, s) = (tls(h, cfg, l, a).1, frames_in(h, a), frames_out(h, a));
    &&& id == 3 && high(s, id) < ctrl_preamble().len() || id % 4 == 0 && was_replied(a, id) && high(s, id) < l.out[id].len()
    &&& high(s, id) < may_send(ev, g, id)
    &&& high_all(s) < may_send_all(ev, g)
}

/// Then it is `held_up`, or we reset the stream.
pub open spec fn new_held(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64) -> bool {
    new_fits(h, cfg, l, a, id) ==> reset_by(frames_out(h, a), id) || held_up(h, cfg, l, a, id)
}

/// Of each stream.
#[verifier::opaque]
pub open spec fn news_quiet(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|id: u64| #[trigger] new_held(h, cfg, l, a, id)
}

/// The counts of the statement are quic's, of stream `id`.
#[verifier::opaque]
pub open spec fn counts_as(ev: Seq<SpecTlsEvent>, g: Seq<Fr>, s: Seq<Fr>, v: SpecConn, id: u64) -> bool {
    &&& high(s, id) == high_in(v, id)
    &&& high_all(s) == rfc_high_all(logs(v).2)
    &&& may_send(ev, g, id) == credit_on(v, id)
    &&& may_send_all(ev, g) == credit_all(v)
}

proof fn lemma_counts_as(ev: Seq<SpecTlsEvent>, g: Seq<Fr>, s: Seq<Fr>, v: SpecConn, id: u64)
    requires
        v.hs.peer_tp is Some,
        theirs(v, ev),
        bare(g) == logs(v).1,
        bare(s) == logs(v).2,
        id % 4 == 0 || id % 4 == 3,
    ensures
        counts_as(ev, g, s, v, id),
{
    reveal(theirs);
    reveal(counts_as);
    let t = their_tp(ev);
    lemma_high(s, id);
    lemma_high_all(s);
    lemma_limits(g, id, false, t.initial_max_data);
    lemma_limits(g, id, false, t.initial_max_stream_data_bidi_local);
    lemma_limits(g, id, false, t.initial_max_stream_data_uni);
}

/// ... at the view.
proof fn lemma_counts(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, id: u64)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        run[k].slots[c].q.h3s.conn.hs.peer_tp is Some,
        id % 4 == 0 || id % 4 == 3,
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            let a = whole_of(run, units, k)[j];
            counts_as(tls(h, cfg, ls[j], a).1, frames_in(h, a), frames_out(h, a), run[k].slots[c].q.h3s.conn, id)
        }),
{
    hide(server_ok_run);
    let j = led_of(run, units, k).0.who[c];
    let a = whole_of(run, units, k)[j];
    lemma_view_frames(h, cfg, run, units, k, c);
    lemma_view_theirs(h, cfg, ls, run, units, k, c, x);
    lemma_counts_as(tls(h, cfg, ls[j], a).1, frames_in(h, a), frames_out(h, a), run[k].slots[c].q.h3s.conn, id);
}

#[verifier::spinoff_prover]
pub proof fn lemma_busy(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, id: u64)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        wrote_as(run[k].slots[c].q, ls[led_of(run, units, k).0.who[c]]),
        run[k].slots[c].q.h3s.conn.hs.peer_tp is Some,
        unpaid(run[k].slots[c].q.h3s, id),
    ensures
        busy(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id),
{
    hide(server_ok_run);
    let (a, q) = (whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c].q);
    if lofted(q.h3s.conn, id) {
        lemma_air(h, cfg, ls, run, units, k, c, x, id);
    } else {
        assert(id % 4 == 0 || id == 3);
        if quic::h3s_new::uncredited(q.h3s.conn, id) {
            lemma_unsent_busy(h, cfg, ls, run, units, k, c, x, id);
        } else {
            lemma_pinched_busy(h, cfg, ls, run, units, k, c, x, id);
        }
    }
}

/// One with bytes written and not sent, out of the client's credit.
#[verifier::spinoff_prover]
proof fn lemma_unsent_busy(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, id: u64)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        run[k].slots[c].q.h3s.conn.hs.peer_tp is Some,
        id % 4 == 0 || id == 3,
        ls[led_of(run, units, k).0.who[c]].out.contains_key(id),
        high_in(run[k].slots[c].q.h3s.conn, id) < ls[led_of(run, units, k).0.who[c]].out[id].len(),
        quic::h3s_new::uncredited(run[k].slots[c].q.h3s.conn, id),
    ensures
        busy(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id),
{
    hide(sent_all);
    let j = led_of(run, units, k).0.who[c];
    let (l, a, v) = (ls[j], whole_of(run, units, k)[j], run[k].slots[c].q.h3s.conn);
    lemma_counts(h, cfg, ls, run, units, k, c, x, id);
    lemma_unfunded_busy(h, cfg, l, a, v, id);
}

/// ... so its stream is `busy`: by itself, since with the run's facts beside it the query goes past the cap.
#[verifier::spinoff_prover]
proof fn lemma_unfunded_busy(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, v: SpecConn, id: u64)
    requires
        counts_as(tls(h, cfg, l, a).1, frames_in(h, a), frames_out(h, a), v, id),
        quic::h3s_new::uncredited(v, id),
        id % 4 == 0 || id == 3,
        l.out.contains_key(id),
        high_in(v, id) < l.out[id].len(),
    ensures
        busy(h, cfg, l, a, id),
{
    lemma_unfunded(h, cfg, l, a, v, id);
}

/// One with bytes written and not sent, behind the short pieces of a stream while the connection's credit has no full piece left.
#[verifier::spinoff_prover]
proof fn lemma_pinched_busy(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, id: u64)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        run[k].slots[c].q.h3s.conn.hs.peer_tp is Some,
        id % 4 == 0 || id == 3,
        ls[led_of(run, units, k).0.who[c]].out.contains_key(id),
        high_in(run[k].slots[c].q.h3s.conn, id) < ls[led_of(run, units, k).0.who[c]].out[id].len(),
        wrote_as(run[k].slots[c].q, ls[led_of(run, units, k).0.who[c]]),
        exists|i: u64| #[trigger] pinched_by(run[k].slots[c].q.h3s, i),
    ensures
        busy(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id),
{
    let j = led_of(run, units, k).0.who[c];
    let (l, a) = (ls[j], whole_of(run, units, k)[j]);
    lemma_pinched_unfunded(h, cfg, ls, run, units, k, c, x, id);
    lemma_busy_unsent(h, cfg, l, a, id);
}

proof fn lemma_busy_unsent(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64)
    requires
        l.out.contains_key(id),
        high(frames_out(h, a), id) < l.out[id].len(),
        unfunded(h, cfg, l, a, id),
    ensures
        busy(h, cfg, l, a, id),
{
}

#[verifier::spinoff_prover]
proof fn lemma_pinched_unfunded(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, id: u64)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        run[k].slots[c].q.h3s.conn.hs.peer_tp is Some,
        id % 4 == 0 || id == 3,
        wrote_as(run[k].slots[c].q, ls[led_of(run, units, k).0.who[c]]),
        exists|i: u64| #[trigger] pinched_by(run[k].slots[c].q.h3s, i),
    ensures
        unfunded(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id),
        high(frames_out(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]]), id) == high_in(run[k].slots[c].q.h3s.conn, id),
{
    hide(server_ok_run);
    let j = led_of(run, units, k).0.who[c];
    let (l, a, q) = (ls[j], whole_of(run, units, k)[j], run[k].slots[c].q);
    let v = q.h3s.conn;
    lemma_counts(h, cfg, ls, run, units, k, c, x, id);
    lemma_high_is(h, cfg, l, a, v, id);
    let i = choose|i: u64| #[trigger] pinched_by(q.h3s, i);
    lemma_pinched(h, cfg, ls, run, units, k, c, x, i);
    lemma_pinched_short(q.h3s, i);
    lemma_unfunded_pinched(h, cfg, l, a, v, id);
}

proof fn lemma_high_is(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, v: SpecConn, id: u64)
    requires
        counts_as(tls(h, cfg, l, a).1, frames_in(h, a), frames_out(h, a), v, id),
    ensures
        high(frames_out(h, a), id) == high_in(v, id),
{
    hide(tls);
    reveal(counts_as);
}

proof fn lemma_pinched_short(v: quic::api_spec::h3s_view::SpecH3Server, i: u64)
    requires
        pinched_by(v, i),
    ensures
        credit_all(v.conn) - rfc_high_all(logs(v.conn).2) < quic::ranges::FLOOR,
{
}

/// A stream that quic has behind its short pieces while the connection's credit has no full piece left is `stuck` by the acts.
#[verifier::spinoff_prover]
proof fn lemma_pinched(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, i: u64)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        wrote_as(run[k].slots[c].q, ls[led_of(run, units, k).0.who[c]]),
        pinched_by(run[k].slots[c].q.h3s, i),
    ensures
        stuck(h, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], i),
{
    hide(server_ok_run);
    let j = led_of(run, units, k).0.who[c];
    let (l, a, q) = (ls[j], whole_of(run, units, k)[j], run[k].slots[c].q);
    let v = q.h3s.conn;
    let (ps, o) = choose|ps: Seq<(u64, u64)>, o: nat| #[trigger] shorts_on(v, i, ps, o);
    let s = lemma_shorts_run(h, cfg, ls, run, units, k, c, x, i, ps, o);
    assert(short_run(h, a, i, s, o));
    lemma_view_frames(h, cfg, run, units, k, c);
    lemma_high(frames_out(h, a), i);
    assert(stuck(h, l, a, i));
}

/// ... and then bytes of another stream wait for the credit too.
proof fn lemma_unfunded_pinched(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, v: SpecConn, id: u64)
    requires
        counts_as(tls(h, cfg, l, a).1, frames_in(h, a), frames_out(h, a), v, id),
        credit_all(v) - rfc_high_all(logs(v).2) < quic::ranges::FLOOR,
        exists|i: u64| #[trigger] stuck(h, l, a, i),
    ensures
        unfunded(h, cfg, l, a, id),
{
    hide(tls);
    reveal(counts_as);
}

/// What the history says of the credit is what quic does.
proof fn lemma_unfunded(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, v: SpecConn, id: u64)
    requires
        counts_as(tls(h, cfg, l, a).1, frames_in(h, a), frames_out(h, a), v, id),
        quic::h3s_new::uncredited(v, id),
    ensures
        high(frames_out(h, a), id) == high_in(v, id),
        unfunded(h, cfg, l, a, id),
{
    hide(tls);
    reveal(counts_as);
}

/// What quic says of why it waits, by the history.
#[verifier::spinoff_prover]
proof fn lemma_why_held(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, id: u64)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        wrote_as(run[k].slots[c].q, ls[led_of(run, units, k).0.who[c]]),
        logged(run[k].slots[c].q.h3s.conn),
        run[k].slots[c].q.h3s.conn.hs.peer_tp is Some,
        id % 4 == 0 || id % 4 == 3,
        id == 3 || ls[led_of(run, units, k).0.who[c]].out[id].len() == run[k].slots[c].q.h3s.v_emitted(id).len(),
        high_in(run[k].slots[c].q.h3s.conn, id) < run[k].slots[c].q.h3s.v_emitted(id).len(),
        new_why(run[k].slots[c].q.h3s, id),
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            let a = whole_of(run, units, k)[j];
            reset_by(frames_out(h, a), id) || held_up(h, cfg, ls[j], a, id)
        }),
{
    hide(server_ok_run);
    let j = led_of(run, units, k).0.who[c];
    let (l, a, q) = (ls[j], whole_of(run, units, k)[j], run[k].slots[c].q);
    let v = q.h3s.conn;
    reveal(held_up);
    lemma_counts(h, cfg, ls, run, units, k, c, x, id);
    reveal(counts_as);
    if cut_told(v, id) {
        let (code, final_size) = choose|code: u64, final_size: u64| #[trigger] says_told(v, RecFrame::ResetStream { id, code, final_size });
        lemma_told_out(h, cfg, ls, run, units, k, c, x, RecFrame::ResetStream { id, code, final_size });
        lemma_reset_kept(h, a, id, code, final_size);
    } else if exists|g: RecFrame| #[trigger] got_once(v, g) && has_end(g, id) {
        let g = choose|g: RecFrame| #[trigger] got_once(v, g) && has_end(g, id);
        lemma_end_high(q, id, g);
    } else if left_in(q.h3s, id) < quic::ranges::FLOOR && exists|ps: Seq<(u64, u64)>, o: nat| #[trigger] shorts_on(v, id, ps, o) {
        let (ps, o) = choose|ps: Seq<(u64, u64)>, o: nat| #[trigger] shorts_on(v, id, ps, o);
        let s = lemma_shorts_run(h, cfg, ls, run, units, k, c, x, id, ps, o);
        assert(short_run(h, a, id, s, o));
        if id != 3 {
            assert(new_left(h, cfg, l, a, id) == left_in(q.h3s, id));
            reveal(kept_back);
        }
    } else if exists|s: Seq<nat>, o: nat| #[trigger] gaps_on(v, id, s, o) {
        let (s, o) = choose|s: Seq<nat>, o: nat| #[trigger] gaps_on(v, id, s, o);
        lemma_gaps_run(h, cfg, ls, run, units, k, c, x, id, s, o);
        reveal(kept_back);
    } else if exists|o: nat| #[trigger] full_on(v, id, o) {
        let o = choose|o: nat| #[trigger] full_on(v, id, o);
        lemma_flies_way(h, cfg, ls, run, units, k, c, x, id, o);
        assert(queue_out(h, a, id, o));
    } else if exists|i: u64| #[trigger] pinched_by(q.h3s, i) {
        let i = choose|i: u64| #[trigger] pinched_by(q.h3s, i);
        let (ps, o) = choose|ps: Seq<(u64, u64)>, o: nat| #[trigger] shorts_on(v, i, ps, o);
        let s = lemma_shorts_run(h, cfg, ls, run, units, k, c, x, i, ps, o);
        assert(short_run(h, a, i, s, o));
        lemma_view_frames(h, cfg, run, units, k, c);
        lemma_high(frames_out(h, a), i);
        assert(stuck(h, l, a, i));
    } else {
        let js = choose|js: Seq<u64>| #[trigger] unpaid_all(q.h3s, js, id);
        assert forall|i: int| 0 <= i < js.len() implies busy(h, cfg, l, a, #[trigger] js[i]) by {
            lemma_busy(h, cfg, ls, run, units, k, c, x, js[i]);
        }
        assert(ten_busy(h, cfg, l, a, js, id));
    }
}

/// `wrote_as`, with HTTP/3 begun, and the responses whole.
#[verifier::opaque]
pub open spec fn all_wrote(q: SpecQuicServer, l: Life, a: Seq<Act>) -> bool {
    &&& wrote_as(q, l)
    &&& q.h3s.started
    &&& forall|i: u64| #[trigger] was_replied(a, i) && i % 4 == 0 ==> l.out[i] == q.h3s.v_emitted(i)
}

/// The connection's part.
proof fn lemma_new_conn(cfg: SpecConfig, q: SpecQuicServer, l: Life, id: u64)
    requires
        fed(cfg, q),
        q.h3s.conn.v_phase_spec() is Open,
        q.h3s.conn.v_owed_clear(),
        q.tls.hs.phase is Complete,
        slot_done(q),
        crate::dropped::slot_sound(q),
        !given_up(q.h3s.conn.ld.now_state(), PacketKind::OneRtt),
        logged(q.h3s.conn),
        wrote_as(q, l),
        !h3s_write_due(q.h3s, id),
        id % 4 == 0 || id % 4 == 3,
        q.h3s.v_emitted(id).len() > 0,
    ensures
        q.h3s.conn.hs.peer_tp is Some,
        high_in(q.h3s.conn, id) < q.h3s.v_emitted(id).len() && high_in(q.h3s.conn, id) < credit_on(q.h3s.conn, id) && rfc_high_all(logs(q.h3s.conn).2) < credit_all(q.h3s.conn)
            ==> new_why(q.h3s, id),
{
    let v = q.h3s.conn;
    let _ = lemma_clear(cfg, q);
    lemma_tied(v);
    lemma_new_tp(q.h3s, id);
    assert(v.ld.now_state().v.space_gen[2] == 0) by {
        reveal(given_up);
    }
    if high_in(v, id) < q.h3s.v_emitted(id).len() && high_in(v, id) < credit_on(v, id) && rfc_high_all(logs(v).2) < credit_all(v) {
        lemma_new_why(q.h3s, id);
    }
}

/// `new_fits`, by the connection.
#[verifier::spinoff_prover]
proof fn lemma_fits_conn(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, q: SpecQuicServer, id: u64)
    requires
        new_fits(h, cfg, l, a, id),
        all_wrote(q, l, a),
    ensures
        id % 4 == 0 || id % 4 == 3,
        id == 3 || l.out[id].len() == q.h3s.v_emitted(id).len(),
        q.h3s.v_emitted(id).len() > 0,
        wrote_as(q, l),
        counts_as(tls(h, cfg, l, a).1, frames_in(h, a), frames_out(h, a), q.h3s.conn, id) ==> high_in(q.h3s.conn, id) < q.h3s.v_emitted(id).len() && high_in(q.h3s.conn, id)
            < credit_on(q.h3s.conn, id) && rfc_high_all(logs(q.h3s.conn).2) < credit_all(q.h3s.conn),
{
    reveal(new_fits);
    reveal(all_wrote);
    reveal(counts_as);
}

#[verifier::spinoff_prover]
proof fn lemma_new_quiet(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, id: u64)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        all_wrote(run[k].slots[c].q, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
        logged(run[k].slots[c].q.h3s.conn),
        !h3s_write_due(run[k].slots[c].q.h3s, id),
    ensures
        new_held(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id),
{
    hide(server_ok_run);
    let j = led_of(run, units, k).0.who[c];
    let (l, a, q) = (ls[j], whole_of(run, units, k)[j], run[k].slots[c].q);
    if new_fits(h, cfg, l, a, id) {
        lemma_view_phase(h, cfg, ls, run, units, k, c, x);
        lemma_fits_conn(h, cfg, l, a, q, id);
        lemma_new_conn(cfg, q, l, id);
        lemma_counts(h, cfg, ls, run, units, k, c, x, id);
        lemma_why_held(h, cfg, ls, run, units, k, c, x, id);
    }
}

/// The facts of the slot, of the life it leads.
#[verifier::spinoff_prover]
pub proof fn lemma_slot_wrote(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        outs_as(led_of(run, units, k).0, ls),
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            let (l, a, q) = (ls[j], whole_of(run, units, k)[j], run[k].slots[c].q);
            all_wrote(q, l, a)
        }),
{
    hide(server_ok_run);
    let w = led_of(run, units, k).0;
    let j = w.who[c];
    let (l, a, q) = (ls[j], whole_of(run, units, k)[j], run[k].slots[c].q);
    lemma_view_in(h, cfg, run, units, k);
    assert(run[k].slots.contains_key(c)) by {
        assert(w.who.dom().contains(c));
    }
    lemma_slot_known(h, cfg, run, units, k, c);
    lemma_view_phase(h, cfg, ls, run, units, k, c, x);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    assert(strip(a) == strip(w.ls[j].acts)) by {
        reveal(wholes);
    }
    assert(q.h3s.started) by {
        reveal(fed);
        reveal(idle);
        reveal(crate::dropped::slot_sound);
        quictls::rested::lemma_runs(q);
    }
    reveal(all_wrote);
    let m = w.ls[j];
    assert forall|id: u64| id % 4 == 0 && #[trigger] m.out.contains_key(id) implies l.out.contains_key(id) && l.out[id] == m.out[id] by {
        assert(w.ls[j].out.contains_key(id));
    }
    lemma_wrote_as(run[k].hist, run[k].cfg, m, l, q);
    assert forall|i: u64| #[trigger] was_replied(a, i) && i % 4 == 0 implies l.out[i] == q.h3s.v_emitted(i) by {
        crate::blind::lemma_blind_replied(a, m.acts, i);
        lemma_replied_out(run[k].hist, run[k].cfg, m, q, i);
        assert(w.ls[j].out.contains_key(i));
    }
}

pub proof fn lemma_news_quiet(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        outs_as(led_of(run, units, k).0, ls),
        !h3s_flush_due(run[k].slots[c].q.h3s),
    ensures
        news_quiet(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
{
    hide(server_ok_run);
    let j = led_of(run, units, k).0.who[c];
    lemma_slot_wrote(h, cfg, ls, run, units, k, c, x);
    lemma_logged(h, cfg, ls, run, units, k, c, x);
    reveal(news_quiet);
    assert forall|id: u64| #[trigger] new_held(h, cfg, ls[j], whole_of(run, units, k)[j], id) by {
        lemma_none_due(run[k].slots[c].q.h3s, id);
        lemma_new_quiet(h, cfg, ls, run, units, k, c, x, id);
    }
}

/// The same of one stream, whatever waits of the others.
#[verifier::spinoff_prover]
pub proof fn lemma_news_quiet_of(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, id: u64)
    requires
        sent_all(h, cfg, ls, run, units, k, c, x),
        outs_as(led_of(run, units, k).0, ls),
        !h3s_write_due(run[k].slots[c].q.h3s, id),
    ensures
        new_held(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], id),
{
    hide(server_ok_run);
    lemma_slot_wrote(h, cfg, ls, run, units, k, c, x);
    lemma_logged(h, cfg, ls, run, units, k, c, x);
    lemma_new_quiet(h, cfg, ls, run, units, k, c, x, id);
}

/// So a byte never sent, or an end behind one, is owed only where it is `held_up`.
pub proof fn lemma_new_paid(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, o: nat)
    requires
        news_quiet(h, cfg, l, a),
        is_new(h, l, a, id, o),
        !held_up(h, cfg, l, a, id),
    ensures
        !(owes_stream(h, cfg, a, l, id, o) && has_credit(h, cfg, l, a, id, o)),
{
    reveal(news_quiet);
    assert(new_held(h, cfg, l, a, id));
    lemma_new_paid_of(h, cfg, l, a, id, o);
}

/// The same, of what is said of that stream alone.
pub proof fn lemma_new_paid_of(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, o: nat)
    requires
        new_held(h, cfg, l, a, id),
        is_new(h, l, a, id, o),
        !held_up(h, cfg, l, a, id),
    ensures
        !(owes_stream(h, cfg, a, l, id, o) && has_credit(h, cfg, l, a, id, o)),
{
    reveal(owes_stream);
    reveal(new_fits);
}

} // verus!
