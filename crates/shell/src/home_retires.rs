//! RFC 9000 §13.3 and §19.15: a RETIRE_CONNECTION_ID owed goes out before the server waits. quic's records say which of the client's
//! IDs we were told to retire (`q_tied`), and which of those a packet not lost says (`conn_held::held`).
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

verus! {

/// A frame in a packet that recovery holds, or in one acknowledged: a packet not lost says it.
#[verifier::spinoff_prover]
pub proof fn lemma_stays_kept(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, g: RecFrame)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        slot_done(run[k].slots[c].q),
        crate::dropped::slot_sound(run[k].slots[c].q),
        quic::h3s_sent::stays(run[k].slots[c].q.h3s.conn.ld, g),
    ensures
        kept_in(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], g),
{
    hide(server_ok_run);
    let (w, fs, s) = (led_of(run, units, k).0, whole_of(run, units, k), run[k]);
    let j = w.who[c];
    let (l, a, q) = (ls[j], fs[j], s.slots[c].q);
    let r = q.h3s.conn.ld;
    lemma_view_phase(h, cfg, ls, run, units, k, c, x);
    lemma_seen_all(h, cfg, ls, run, units, k, c, x);
    if carry(r.now_state(), Claim::Is(g)) {
        lemma_carry_kept(h, cfg, l, a, r, s.slots[c].addrs, x, g);
    } else {
        lemma_acked_kept(h, cfg, l, run, units, k, c, x, g);
    }
}

/// What counts as sent, or as acknowledged, by the connection's records: a packet not lost says it.
#[verifier::spinoff_prover]
pub proof fn lemma_out_kept(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, g: RecFrame)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        slot_done(run[k].slots[c].q),
        crate::dropped::slot_sound(run[k].slots[c].q),
        conn_out(run[k].slots[c].q.h3s.conn)(Claim::Is(g)) || conn_got(run[k].slots[c].q.h3s.conn)(Claim::Is(g)),
    ensures
        kept_in(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], g),
{
    hide(server_ok_run);
    let v = run[k].slots[c].q.h3s.conn;
    lemma_slot_inv(run[k].slots[c].q);
    lemma_view_phase(h, cfg, ls, run, units, k, c, x);
    assert(quic::h3s_sent::stays(v.ld, g)) by {
        reveal(set_held);
        assert(set_held(v.ld, conn_out(v), conn_got(v)));
    }
    lemma_stays_kept(h, cfg, ls, run, units, k, c, x, g);
}

/// The largest Retire Prior To received bounds each.
proof fn lemma_prior_top(g: Seq<SpecFrame>, i: int, seq: u64)
    requires
        0 <= i < g.len(),
        g[i] matches SpecFrame::NewConnectionId { retire_prior_to, .. } && seq < retire_prior_to,
    ensures
        seq < told_prior(g),
    decreases g.len(),
{
    if i < g.len() - 1 {
        assert(g.drop_last()[i] == g[i]);
        lemma_prior_top(g.drop_last(), i, seq);
    }
}

/// And it is of one of them.
proof fn lemma_prior_from(g: Seq<SpecFrame>, seq: u64) -> (i: int)
    requires
        seq < told_prior(g),
    ensures
        0 <= i < g.len(),
        g[i] matches SpecFrame::NewConnectionId { retire_prior_to, .. } && seq < retire_prior_to,
    decreases g.len(),
{
    if seq < told_prior(g.drop_last()) {
        let i = lemma_prior_from(g.drop_last(), seq);
        assert(g.drop_last()[i] == g[i]);
        i
    } else {
        g.len() - 1
    }
}

/// The server holds one back only while twice the limit it gave are on their way.
#[verifier::spinoff_prover]
proof fn lemma_many_out(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        slot_done(run[k].slots[c].q),
        crate::dropped::slot_sound(run[k].slots[c].q),
        quic::api_spec::conn_paths::tp_rest(run[k].slots[c].q.h3s.conn.hs.local_tp@, cfg.params@),
        run[k].slots[c].q.h3s.conn.cids.peer_cids.retire_unacked_spec().len() >= quic::cid::RETIRE_SLOTS,
    ensures
        retires_out(h, cfg, whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
{
    hide(server_ok_run);
    let (w, fs, s) = (led_of(run, units, k).0, whole_of(run, units, k), run[k]);
    let j = w.who[c];
    let (l, a, q) = (ls[j], fs[j], s.slots[c].q);
    let (v, r) = (q.h3s.conn, q.h3s.conn.ld);
    let (p, g) = (v.cids.peer_cids, frames_in(h, a));
    lemma_slot_inv(q);
    lemma_view_phase(h, cfg, ls, run, units, k, c, x);
    lemma_seen_all(h, cfg, ls, run, units, k, c, x);
    lemma_view_frames(h, cfg, run, units, k, c);
    assert(p.wf() && p.largest_rpt_spec() == told_prior(crate::credit::bare(g)) && cfg.params@.active_connection_id_limit <= quic::cid::PEER_CID_CAP) by {
        reveal(quic::rfc_conn::q_tied);
        reveal(peer_tied);
        assert(quic::conn::rxq_of(v).peer_cids == p);
    }
    let u = p.retire_unacked_spec();
    quic::api_spec::ld_rets::lemma_unacked_flying(r, p);
    let us = Seq::new(u.len(), |i: int| u[i] as int);
    let y = told_seqs(g).filter(|q: int| in_air(h, a, SpecFrame::RetireConnectionId(q as u64)));
    assert(us.no_duplicates());
    us.unique_seq_to_set();
    assert forall|n: int| us.to_set().contains(n) implies y.contains(n) by {
        let i = choose|i: int| 0 <= i < us.len() && us[i] == n;
        let seq = u[i];
        let e = lemma_prior_from(crate::credit::bare(g), seq);
        assert(crate::credit::bare(g)[e] == g[e].f);
        assert(told_to_retire(g, seq));
        let z = lemma_carry_out(h, cfg, l, a, r, s.slots[c].addrs, x, RecFrame::RetireConnectionId(seq));
        assert(frames_out(h, a)[z].f == SpecFrame::RetireConnectionId(seq));
        assert(in_air(h, a, SpecFrame::RetireConnectionId(seq)));
    }
    vstd::set_lib::lemma_len_subset(us.to_set(), y);
    reveal(retires_out);
}

proof fn lemma_retire_carried(h: Seq<Ev>, a: Seq<Act>, seq: u64)
    requires
        kept_in(h, a, RecFrame::RetireConnectionId(seq)),
    ensures
        carried_by(h, a, |x: Fr| x.f == SpecFrame::RetireConnectionId(seq)),
{
    let fo = frames_out(h, a);
    let g = RecFrame::RetireConnectionId(seq);
    let i = choose|i: int| 0 <= i < fo.len() && (|x: Fr| desc_spec(x.f) == Some(g))(#[trigger] fo[i]) && !missing(h, a, fo[i].k, fo[i].pn);
    let p = |x: Fr| x.f == SpecFrame::RetireConnectionId(seq);
    assert(p(fo[i]));
}

/// A connection with nothing it owes to send, and none held back: the client's ID `seq` counts as retired once the client asked for it.
#[verifier::spinoff_prover]
proof fn lemma_retire_out(q: SpecQuicServer, seq: u64)
    requires
        crate::dropped::slot_sound(q),
        q.h3s.conn.v_phase_spec() is Open,
        q.h3s.conn.v_owed_clear(),
        q.tls.hs.phase is Complete,
        q.h3s.conn.cids.peer_cids.retire_unacked_spec().len() < quic::cid::RETIRE_SLOTS,
        seq < told_prior(quic::rfc_conn::frames_of(quic::rfc_conn::rx_of(q.h3s.conn.rx_log))),
    ensures
        conn_out(q.h3s.conn)(Claim::Is(RecFrame::RetireConnectionId(seq))),
{
    let v = q.h3s.conn;
    lemma_slot_inv(q);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_owed_clear(v);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_live(v, PacketKind::OneRtt);
    reveal(quic::rfc_conn::q_tied);
    reveal(peer_tied);
    reveal(quic::cid::cids_clear);
    let p = v.cids.peer_cids;
    assert(quic::conn::rxq_of(v).peer_cids == p);
    assert(v.live.complete);
    assert(p.retire_pending_spec().len() == 0);
    assert(p.largest_rpt_spec() == told_prior(quic::rfc_conn::frames_of(quic::rfc_conn::rx_of(v.rx_log))));
    assert(retire_out(p, seq));
}

/// At a view whose slot has sent all it could: no RETIRE_CONNECTION_ID is owed.
#[verifier::spinoff_prover]
pub proof fn lemma_retires_kept(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, seq: u64)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        slot_done(run[k].slots[c].q),
        crate::dropped::slot_sound(run[k].slots[c].q),
        run[k].slots[c].q.h3s.conn.v_owed_clear(),
        hs_complete(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
        quic::api_spec::conn_paths::tp_rest(run[k].slots[c].q.h3s.conn.hs.local_tp@, cfg.params@),
    ensures
        !owes_retire(h, cfg, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], seq),
{
    hide(server_ok_run);
    let j = led_of(run, units, k).0.who[c];
    let (a, q) = (whole_of(run, units, k)[j], run[k].slots[c].q);
    if owes_retire(h, cfg, a, seq) {
        if q.h3s.conn.cids.peer_cids.retire_unacked_spec().len() >= quic::cid::RETIRE_SLOTS {
            lemma_many_out(h, cfg, ls, run, units, k, c, x);
        }
        let g = frames_in(h, a);
        let i = choose|i: int| 0 <= i < g.len() && ((#[trigger] g[i]).f matches SpecFrame::NewConnectionId { retire_prior_to, .. } && seq < retire_prior_to);
        lemma_view_frames(h, cfg, run, units, k, c);
        assert(crate::credit::bare(g)[i] == g[i].f);
        lemma_prior_top(crate::credit::bare(g), i, seq);
        lemma_view_phase(h, cfg, ls, run, units, k, c, x);
        lemma_retire_out(q, seq);
        lemma_out_kept(h, cfg, ls, run, units, k, c, x, RecFrame::RetireConnectionId(seq));
        lemma_retire_carried(h, a, seq);
    }
}

} // verus!
