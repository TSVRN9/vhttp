//! RFC 9000 §13.3, master clause E: a frame that quic counts as sent is, by the acts, in a packet that is not missing. quic says so by its
//! records (`quic::api_spec::ld_held`): one in flight carries it, or the client acknowledged one that did. A record is a packet the acts
//! sent, with that packet's frames; one in flight the acts do not have as lost, and one acknowledged an ACK frame received names.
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

verus! {

// =====================================================================================================================
// A packet's frames
// =====================================================================================================================

/// The acts `a` sent, in packet `pn` of `k`, a frame of descriptor `g`.
#[verifier::opaque]
pub open spec fn told_in(h: Seq<Ev>, a: Seq<Act>, k: PacketKind, pn: u64, g: RecFrame) -> bool {
    exists|i: int| 0 <= i < frames_out(h, a).len() && (#[trigger] frames_out(h, a)[i]).k == k && frames_out(h, a)[i].pn == pn && desc_spec(frames_out(h, a)[i].f) == Some(g)
}

/// A descriptor of a packet's record is of one of its frames.
proof fn lemma_desc_from(fs: Seq<SpecFrame>, g: RecFrame) -> (i: int)
    requires
        descs(fs).contains(g),
    ensures
        0 <= i < fs.len(),
        desc_spec(fs[i]) == Some(g),
    decreases fs.len(),
{
    let (d, e) = (descs(fs), descs(fs.drop_last()));
    let j = choose|j: int| 0 <= j < d.len() && d[j] == g;
    if fs.len() == 0 {
        assert(false);
        0
    } else if j < e.len() {
        assert(e[j] == g);
        let i = lemma_desc_from(fs.drop_last(), g);
        assert(fs.drop_last()[i] == fs[i]);
        i
    } else {
        fs.len() - 1
    }
}

proof fn lemma_frames_at(now: u64, to: Addr, ps: Seq<SpecOutPacket>, m: int, i: int) -> (z: int)
    requires
        0 <= m < ps.len(),
        0 <= i < ps[m].frames.len(),
    ensures
        0 <= z < frames_of(now, to, ps).len(),
        frames_of(now, to, ps)[z] == (Fr { k: ps[m].kind, pn: ps[m].pn, now, peer: to, f: ps[m].frames[i] }),
    decreases ps.len(),
{
    let qs = ps.drop_last();
    if m < qs.len() {
        assert(qs[m] == ps[m]);
        lemma_frames_at(now, to, qs, m, i)
    } else {
        frames_of(now, to, qs).len() + i
    }
}

/// The frames of the packet that left `n`th are among those sent.
pub proof fn lemma_flown_told(h: Seq<Ev>, a: Seq<Act>, n: int, g: RecFrame)
    requires
        0 <= n < flights(h, a).len(),
        descs(flights(h, a)[n].p.frames).contains(g),
    ensures
        told_in(h, a, flights(h, a)[n].p.kind, flights(h, a)[n].p.pn, g),
    decreases a.len(),
{
    reveal(told_in);
    let b = a.drop_last();
    let (fs, es) = (frames_out(h, a), frames_out(h, b));
    if n < flights(h, b).len() {
        assert(flights(h, a)[n] == flights(h, b)[n]);
        lemma_flown_told(h, b, n, g);
        let p = flights(h, b)[n].p;
        let i = choose|i: int| 0 <= i < es.len() && (#[trigger] es[i]).k == p.kind && es[i].pn == p.pn && desc_spec(es[i].f) == Some(g);
        assert(fs[i] == es[i]);
    } else {
        let (ps, at) = (a.last()->Sent_ps, a.last()->Sent_at);
        let m = lemma_flying_from(ps, n - flights(h, b).len());
        let i = lemma_desc_from(ps[m].frames, g);
        let z = lemma_frames_at(ev_now(h[at]), ev_peer(h[at]), ps, m, i);
        assert(fs[es.len() + z] == frames_of(ev_now(h[at]), ev_peer(h[at]), ps)[z]);
    }
}

/// What record `y` in flight at step `m` carries, the acts sent in its packet.
#[verifier::spinoff_prover]
pub proof fn lemma_record_told(h: Seq<Ev>, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, x: Addr, k: PacketKind, i: int, y: int, g: RecFrame)
    requires
        stands(h, a, r, r.steps.len() as int, m, 0, x),
        0 <= i <= r.steps.len(),
        0 <= y < r.at(i).fl[sp(k)].len(),
        r.at(i).fl[sp(k)][y].frames.contains(g),
    ensures
        told_in(h, a, k, r.at(i).fl[sp(k)][y].pn, g),
{
    let p = r.at(i).fl[sp(k)][y];
    assert(ld_ok(r) && tied(sents(r.steps), flights(h, a), m)) by {
        reveal(stands);
    }
    assert(holds(r.at(i).fl[sp(k)], p.pn));
    let n = lemma_flying_sent(r, i, k, p.pn);
    let s = sents(r.steps)[n];
    assert(after_same(s.1, p));
    reveal(tied);
    assert(recorded(s, flights(h, a)[n], m));
    lemma_flown_told(h, a, n, g);
}

spec fn after_same(p: quic::api_spec::conn_api::SpecRecord, q: quic::api_spec::conn_api::SpecRecord) -> bool {
    same_packet(p, q) && p.frames == quic::api_spec::ld_run::after_acked(p).frames && q.frames == quic::api_spec::ld_run::after_acked(q).frames
}

// =====================================================================================================================
// A frame that counts as sent
// =====================================================================================================================

/// A frame of descriptor `g` is in a 1-RTT packet that the acts sent and do not miss.
pub open spec fn kept_in(h: Seq<Ev>, a: Seq<Act>, g: RecFrame) -> bool {
    carried_by(h, a, |x: Fr| desc_spec(x.f) == Some(g))
}

pub proof fn lemma_told_kept(h: Seq<Ev>, a: Seq<Act>, k: PacketKind, pn: u64, g: RecFrame)
    requires
        told_in(h, a, k, pn, g),
        !missing(h, a, k, pn),
    ensures
        kept_in(h, a, g),
{
    reveal(told_in);
    let fs = frames_out(h, a);
    let i = choose|i: int| 0 <= i < fs.len() && (#[trigger] fs[i]).k == k && fs[i].pn == pn && desc_spec(fs[i].f) == Some(g);
    let p = |x: Fr| desc_spec(x.f) == Some(g);
    assert(p(fs[i]));
}

/// With nothing in recovery's queue, what a record waits to report is in flight.
#[verifier::spinoff_prover]
pub proof fn lemma_carry_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, x: Addr, g: RecFrame)
    requires
        seen_all(h, cfg, l, a, r, m, x),
        !given_up(r.now_state(), PacketKind::OneRtt),
        !rec_has_backlog(r.now_state().v),
        carry(r.now_state(), Claim::Is(g)),
    ensures
        kept_in(h, a, g),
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
    assert(!missing(h, a, k, f[y].pn)) by {
        reveal(stays_out);
    }
    lemma_told_kept(h, a, k, f[y].pn, g);
}

/// ... in a packet neither acknowledged nor lost.
#[verifier::spinoff_prover]
pub proof fn lemma_carry_out(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, x: Addr, g: RecFrame) -> (i: int)
    requires
        seen_all(h, cfg, l, a, r, m, x),
        !given_up(r.now_state(), PacketKind::OneRtt),
        !rec_has_backlog(r.now_state().v),
        carry(r.now_state(), Claim::Is(g)),
    ensures
        0 <= i < frames_out(h, a).len(),
        desc_spec(frames_out(h, a)[i].f) == Some(g),
        !is_acked(a, frames_out(h, a)[i].k, frames_out(h, a)[i].pn) && !is_lost(a, frames_out(h, a)[i].k, frames_out(h, a)[i].pn),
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
    assert(!is_acked(a, k, f[y].pn) && !is_lost(a, k, f[y].pn)) by {
        reveal(stays_out);
    }
    reveal(told_in);
    let fs = frames_out(h, a);
    choose|i: int| 0 <= i < fs.len() && (#[trigger] fs[i]).k == k && fs[i].pn == f[y].pn && desc_spec(fs[i].f) == Some(g)
}

/// What the client acknowledged once is not missing.
#[verifier::spinoff_prover]
pub proof fn lemma_acked_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, g: RecFrame)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        seen_all(h, cfg, l, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c].q.h3s.conn.ld, run[k].slots[c].addrs, x),
        acked_once(run[k].slots[c].q.h3s.conn.ld, run[k].slots[c].q.h3s.conn.ld.steps.len() as int, Claim::Is(g)),
    ensures
        kept_in(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], g),
{
    hide(server_ok_run);
    let r = run[k].slots[c].q.h3s.conn.ld;
    let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
    reveal(acked_once);
    let (t, y) = choose|t: int, y: int| 0 <= t < r.steps.len() && #[trigger] acks_rec(r, t, y) && bears(r.at(t).fl[2][y].frames, Claim::Is(g));
    assert(stands(h, a, r, r.steps.len() as int, run[k].slots[c].addrs, 0, x) && ld_ok(r)) by {
        reveal(seen_all);
        reveal(stands);
    }
    quic::api_spec::ld_thm::lemma_at(r, t);
    lemma_step_got(h, cfg, run, units, k, c, t, y);
    lemma_record_told(h, a, r, run[k].slots[c].addrs, x, PacketKind::OneRtt, t, y, g);
    lemma_told_kept(h, a, PacketKind::OneRtt, r.at(t).fl[2][y].pn, g);
}

/// A connection with nothing it owes to send has a HANDSHAKE_DONE in flight or waiting for its report, or one was acknowledged.
#[verifier::spinoff_prover]
proof fn lemma_done_begun(q: SpecQuicServer)
    requires
        crate::dropped::slot_sound(q),
        q.h3s.conn.v_phase_spec() is Open,
        q.h3s.conn.v_owed_clear(),
        q.tls.hs.phase is Complete,
        !given_up(q.h3s.conn.ld.now_state(), PacketKind::OneRtt),
    ensures
        ({
            let r = q.h3s.conn.ld;
            carry(r.now_state(), Claim::Is(RecFrame::HandshakeDone)) || acked_once(r, r.steps.len() as int, Claim::Is(RecFrame::HandshakeDone))
        }),
{
    let v = q.h3s.conn;
    lemma_slot_inv(q);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_owed_clear(v);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_live(v, PacketKind::OneRtt);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(v);
    reveal(told_held);
}

proof fn lemma_done_carried(h: Seq<Ev>, a: Seq<Act>)
    requires
        kept_in(h, a, RecFrame::HandshakeDone),
    ensures
        carried_by(h, a, |x: Fr| x.f is HandshakeDone),
{
    let fo = frames_out(h, a);
    let g = RecFrame::HandshakeDone;
    let i = choose|i: int| 0 <= i < fo.len() && (|x: Fr| desc_spec(x.f) == Some(g))(#[trigger] fo[i]) && !missing(h, a, fo[i].k, fo[i].pn);
    let p = |x: Fr| x.f is HandshakeDone;
    assert(p(fo[i]));
}

/// At a view whose slot has sent all it could: HANDSHAKE_DONE is not owed.
#[verifier::spinoff_prover]
pub proof fn lemma_done_kept(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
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
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            !owes_done(h, cfg, ls[j], whole_of(run, units, k)[j])
        }),
{
    hide(server_ok_run);
    let (w, fs, s) = (led_of(run, units, k).0, whole_of(run, units, k), run[k]);
    let j = w.who[c];
    let (l, a, q, g) = (ls[j], fs[j], s.slots[c].q, RecFrame::HandshakeDone);
    let (v, r) = (q.h3s.conn, q.h3s.conn.ld);
    lemma_view_phase(h, cfg, ls, run, units, k, c, x);
    lemma_slot_inv(q);
    lemma_seen_all(h, cfg, ls, run, units, k, c, x);
    lemma_done_begun(q);
    if carry(r.now_state(), Claim::Is(g)) {
        lemma_carry_kept(h, cfg, l, a, r, s.slots[c].addrs, x, g);
    } else {
        lemma_acked_kept(h, cfg, l, run, units, k, c, x, g);
    }
    lemma_done_carried(h, a);
}

} // verus!
