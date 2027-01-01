//! The room (`lemma_home_owed`; master clause E, the duties that go in a 1-RTT packet): where the statement says that a full datagram may go
//! (`master::may_go`), quic has room for one, and so a poll that found nothing more to send left no frame owed (`v_owed_clear`). The window
//! and the burst limit are the acts' (`home_used`); the record table holds no packet but those the acts have outstanding (`lemma_tracked`);
//! the path is open (`home_road`).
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
#[cfg(verus_keep_ghost)]
use crate::home_tally::lemma_tally_upto;
#[cfg(verus_keep_ghost)]
use crate::late::given_too;
#[cfg(verus_keep_ghost)]
use crate::home_run::*;
use crate::home_unit::*;
use crate::decided::{agrees, all_judged, sent_by};
use crate::judged_run::*;
use crate::master::*;
use crate::recs::*;
#[cfg(verus_keep_ghost)]
use crate::recs::acts_in;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use quic::api::recovery::MAX_RECORDS;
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
use quic::api_spec::ld_rtt::lemma_sents_eliciting;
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

verus! {

// =====================================================================================================================
// The record table
// =====================================================================================================================

/// The places of `xs` in `t` are no more than what passes `p`.
proof fn lemma_picked(xs: Seq<Pkt>, p: spec_fn(Pkt) -> bool, t: Set<int>)
    requires
        t.finite(),
        forall|j: int| #[trigger] t.contains(j) ==> 0 <= j < xs.len() && p(xs[j]),
    ensures
        t.len() <= xs.filter(p).len(),
    decreases xs.len(),
{
    reveal(Seq::filter);
    if xs.len() == 0 {
        assert(t =~= Set::<int>::empty());
    } else {
        let (ys, n) = (xs.drop_last(), xs.len() - 1);
        let u = t.remove(n);
        assert forall|j: int| #[trigger] u.contains(j) implies 0 <= j < ys.len() && p(ys[j]) by {
            assert(t.contains(j));
            assert(ys[j] == xs[j]);
        }
        lemma_picked(ys, p, u);
        if t.contains(n) {
            assert(p(xs.last()));
        } else {
            assert(u =~= t);
        }
    }
}

/// The acts have packet `pkts(h, a)[j]` outstanding, of kind `k`.
#[verifier::opaque]
pub open spec fn stays_out(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, j: int) -> bool {
    0 <= j < pkts(h, a).len() && pkts(h, a)[j].k == k && pkts(h, a)[j].counts && outstanding(h, cfg, l, a, pkts(h, a)[j])
}

/// What the bound on the record table (`lemma_tracked_tied`) reads of the tie between loss recovery's history `r` and the acts:
/// loss recovery's packets are the acts' packets in flight, one for one, on the paths `m`; what the acts decided it holds no more;
/// and no space is discarded by the acts that it has not given up. No path need be the only one, nor the queue of one address.
/// Proved of every life at every view (`table_at::lemma_tracked_chain`).
pub open spec fn held_tied(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>) -> bool {
    &&& ld_ok(r)
    &&& tied(sents(r.steps), flights(h, a), m)
    &&& forall|k: PacketKind, pn: u64| #[trigger] decided(a, k, pn) ==> !holds(r.now_state().fl[sp(k)], pn)
    &&& forall|k: PacketKind| #[trigger] discarded(h, cfg, l, a, k) ==> given_up(r.now_state(), k)
}

/// The `y`th packet in flight of space `k` is one of them.
#[verifier::spinoff_prover]
pub proof fn lemma_held_out_tied(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, k: PacketKind, y: int) -> (j: int)
    requires
        held_tied(h, cfg, l, a, r, m),
        !given_up(r.now_state(), k),
        0 <= y < r.now_state().fl[sp(k)].len(),
    ensures
        stays_out(h, cfg, l, a, k, j),
        pkts(h, a)[j].pn == r.now_state().fl[sp(k)][y].pn,
{
    hide(discarded);
    let i = r.steps.len() as int;
    let pn = r.now_state().fl[sp(k)][y].pn;
    assert(r.at(i) == r.now_state());
    assert(holds(r.at(i).fl[sp(k)], pn));
    let n = lemma_flying_sent(r, i, k, pn);
    assert(r.steps.take(i) =~= r.steps);
    reveal(tied);
    assert(recorded(sents(r.steps)[n], flights(h, a)[n], m));
    lemma_sents_eliciting(r, i);
    assert(sents(r.steps.take(i))[n].1.ack_eliciting);
    let j = lemma_flown_pkt(h, a, n);
    assert(!decided(a, k, pn));
    reveal(stays_out);
    j
}

/// The same of a client at one address.
pub proof fn lemma_held_out(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, x: Addr, k: PacketKind, y: int) -> (j: int)
    requires
        seen_all(h, cfg, l, a, r, m, x),
        !given_up(r.now_state(), k),
        0 <= y < r.now_state().fl[sp(k)].len(),
    ensures
        stays_out(h, cfg, l, a, k, j),
        pkts(h, a)[j].pn == r.now_state().fl[sp(k)][y].pn,
{
    lemma_seen_tied(h, cfg, l, a, r, m, x);
    lemma_held_out_tied(h, cfg, l, a, r, m, k, y)
}

/// A client at one address has the tie.
proof fn lemma_seen_tied(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, x: Addr)
    requires
        seen_all(h, cfg, l, a, r, m, x),
    ensures
        held_tied(h, cfg, l, a, r, m),
{
    reveal(seen_all);
    reveal(stands);
    reveal(agrees);
    assert(r.at(r.steps.len() as int) == r.now_state());
}

/// The places of the first `n` of them.
proof fn lemma_held_places(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, k: PacketKind, n: int) -> (t: Set<int>)
    requires
        held_tied(h, cfg, l, a, r, m),
        !given_up(r.now_state(), k),
        in_order(r.now_state().fl[sp(k)]),
        0 <= n <= r.now_state().fl[sp(k)].len(),
    ensures
        t.finite(),
        t.len() == n,
        forall|j: int| #[trigger] t.contains(j) ==> stays_out(h, cfg, l, a, k, j) && exists|y: int| 0 <= y < n && pkts(h, a)[j].pn == (#[trigger] r.now_state().fl[sp(k)][y]).pn,
    decreases n,
{
    if n == 0 {
        Set::empty()
    } else {
        let u = lemma_held_places(h, cfg, l, a, r, m, k, n - 1);
        let j = lemma_held_out_tied(h, cfg, l, a, r, m, k, n - 1);
        let f = r.now_state().fl[sp(k)];
        assert(!u.contains(j)) by {
            if u.contains(j) {
                let y = choose|y: int| 0 <= y < n - 1 && pkts(h, a)[j].pn == (#[trigger] f[y]).pn;
                assert(f[y].pn < f[n - 1].pn);
            }
        }
        let t = u.insert(j);
        assert forall|i: int| #[trigger] t.contains(i) implies stays_out(h, cfg, l, a, k, i) && exists|y: int| 0 <= y < n && pkts(h, a)[i].pn == (#[trigger] f[y]).pn by {
            if i == j {
                assert(pkts(h, a)[i].pn == f[n - 1].pn);
            } else {
                assert(u.contains(i));
                let y = choose|y: int| 0 <= y < n - 1 && pkts(h, a)[i].pn == (#[trigger] f[y]).pn;
                assert(pkts(h, a)[i].pn == f[y].pn);
            }
        }
        t
    }
}

/// The records of space `k`, once the queue is empty, by the places of their packets.
#[verifier::spinoff_prover]
proof fn lemma_space_places(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, k: PacketKind) -> (t: Set<int>)
    requires
        held_tied(h, cfg, l, a, r, m),
        !rec_has_backlog(r.now_state().v),
    ensures
        t.finite(),
        t.len() == r.now_state().v.space_count[sp(k)],
        forall|j: int| #[trigger] t.contains(j) ==> stays_out(h, cfg, l, a, k, j),
{
    let (s, i) = (r.now_state(), r.steps.len() as int);
    assert(ld_fit(s)) by {
        if i > 0 {
            reveal(quic::api_spec::ld_run::ld_ok);
            assert(ld_fit(r.steps[i - 1].to));
        } else {
            quic::api_spec::ld_run::lemma_ld_init_fit(r.first);
        }
    }
    assert(rec_inv(s.v) && store_link(s.v, k, s.fl[sp(k)])) by {
        reveal(ld_fit);
    }
    assert(s.v.backlog =~= Seq::empty());
    assert(bl_count(s.v, k) == 0);
    if given_up(s, k) {
        Set::empty()
    } else {
        lemma_flight(r, i, k);
        assert(r.at(i) == s);
        lemma_held_places(h, cfg, l, a, r, m, k, s.fl[sp(k)].len() as int)
    }
}

/// The table holds no more than the acts have outstanding, however many paths the connection has had.
#[verifier::spinoff_prover]
pub proof fn lemma_tracked_tied(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>)
    requires
        held_tied(h, cfg, l, a, r, m),
        !rec_has_backlog(r.now_state().v),
    ensures
        r.now_state().v.space_count[0] + r.now_state().v.space_count[1] + r.now_state().v.space_count[2] <= tracked(h, cfg, l, a),
{
    let t0 = lemma_space_places(h, cfg, l, a, r, m, PacketKind::Initial);
    let t1 = lemma_space_places(h, cfg, l, a, r, m, PacketKind::Handshake);
    let t2 = lemma_space_places(h, cfg, l, a, r, m, PacketKind::OneRtt);
    assert(t0.disjoint(t1) && t0.union(t1).disjoint(t2)) by {
        reveal(stays_out);
        assert forall|j: int| !(t0.contains(j) && t1.contains(j)) && !(t0.union(t1).contains(j) && t2.contains(j)) by {}
    }
    vstd::set_lib::lemma_set_disjoint_lens(t0, t1);
    vstd::set_lib::lemma_set_disjoint_lens(t0.union(t1), t2);
    let p = |y: Pkt| y.counts && outstanding(h, cfg, l, a, y);
    let t = t0.union(t1).union(t2);
    assert forall|j: int| #[trigger] t.contains(j) implies 0 <= j < pkts(h, a).len() && p(pkts(h, a)[j]) by {
        assert(t0.contains(j) || t1.contains(j) || t2.contains(j));
        reveal(stays_out);
    }
    lemma_picked(pkts(h, a), p, t);
    reveal(tracked);
}

/// So it is of a client at one address.
pub proof fn lemma_tracked(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, x: Addr)
    requires
        seen_all(h, cfg, l, a, r, m, x),
        !rec_has_backlog(r.now_state().v),
    ensures
        r.now_state().v.space_count[0] + r.now_state().v.space_count[1] + r.now_state().v.space_count[2] <= tracked(h, cfg, l, a),
{
    lemma_seen_tied(h, cfg, l, a, r, m, x);
    lemma_tracked_tied(h, cfg, l, a, r, m);
}

/// Of every client, wherever it went: at any view of a run, an open connection's recovery and its life's acts are tied.
#[verifier::spinoff_prover]
pub proof fn lemma_tied_any(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let (j, s) = (led_of(run, units, k).0.who[c], run[k].slots[c]);
            &&& 0 <= j < ls.len()
            &&& held_tied(h, cfg, ls[j], whole_of(run, units, k)[j], s.q.h3s.conn.ld, s.addrs)
        }),
{
    hide(server_ok_run);
    let (w, fs, s) = (led_of(run, units, k).0, whole_of(run, units, k), run[k]);
    let j = w.who[c];
    let (q, a) = (s.slots[c].q, fs[j]);
    lemma_cfg_upto(h, cfg, run, units, k);
    lemma_seen_at(h, cfg, run, units, k);
    lemma_view_in(h, cfg, run, units, k);
    lemma_tally_upto(h, cfg, ls, run, units, k);
    assert(0 <= j < w.ls.len() && j < ls.len() && ls[j].tp == w.ls[j].tp) by {
        assert(w.ls[j].tp == ls[j].tp);
    }
    lemma_tally_use(h, cfg, ls, s, w, fs, c);
    assert(agrees(a, q.h3s.conn.ld, q.h3s.conn.ld.steps.len() as int)) by {
        reveal(judged_at);
    }
    let b = w.ls[j].acts;
    assert(conn_rec(s.hist, b, q.h3s.conn, s.slots[c].addrs, s.last_now));
    assert(rec_told(s.hist, b, q.h3s.conn.ld, s.slots[c].addrs, b.len() as int)) by {
        reveal(conn_rec);
    }
    assert(b.take(b.len() as int) =~= b);
    assert(acts_in(s.hist, b)) by {
        assert forall|i: int, at: int| 0 <= i < b.len() && #[trigger] takes(b[i], at) implies 0 <= at < s.hist.len() by {
            lemma_owned_in(s, w, j);
        }
    }
    lemma_flights_on(s.hist, h, b, b);
    lemma_whole_flights(h, w.ls, fs, j);
    reveal(given_too);
    let r = q.h3s.conn.ld;
    assert forall|k: PacketKind, pn: u64| #[trigger] decided(a, k, pn) implies !holds(r.now_state().fl[sp(k)], pn) by {
        reveal(crate::decided::agrees);
        assert(r.at(r.steps.len() as int) == r.now_state());
    }
    assert(held_tied(h, cfg, ls[j], a, r, s.slots[c].addrs));
}

/// ... so one with its queue of losses and acknowledgements empty holds no more records than its acts have outstanding. So a
/// server whose table is full has `tracked` at `MAX_RECORDS` by the acts.
#[verifier::spinoff_prover]
pub proof fn lemma_tracked_any(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !rec_has_backlog(run[k].slots[c].q.h3s.conn.ld.now_state().v),
    ensures
        ({
            let (j, v) = (led_of(run, units, k).0.who[c], run[k].slots[c].q.h3s.conn.ld.now_state().v);
            &&& 0 <= j < ls.len()
            &&& v.space_count[0] + v.space_count[1] + v.space_count[2] <= tracked(h, cfg, ls[j], whole_of(run, units, k)[j])
        }),
{
    lemma_tied_any(h, cfg, ls, run, units, k, c);
    let j = led_of(run, units, k).0.who[c];
    let s = run[k].slots[c];
    lemma_tracked_tied(h, cfg, ls[j], whole_of(run, units, k)[j], s.q.h3s.conn.ld, s.addrs);
}

// =====================================================================================================================
// At a wait
// =====================================================================================================================

/// What a wait finds of a slot whose polls are done.
pub open spec fn slot_done(q: SpecQuicServer) -> bool {
    &&& q.h3s.conn.v_streams_out()
    &&& q.h3s.conn.rs == Some(q.h3s.conn.ld.now_state().v)
    &&& !rec_has_backlog(q.h3s.conn.ld.now_state().v)
}

/// What the acts' room gives loss recovery: a place in the table is enough for what takes of the probes' reserve
/// (`unheld_places`), and one below `N_DATA` for the rest (`unheld`).
#[verifier::spinoff_prover]
pub proof fn lemma_unheld(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, x: Addr)
    requires
        seen_all(h, cfg, l, a, r, m, x),
        !rec_has_backlog(r.now_state().v),
        may_fly(h, cfg, l, a),
        // a place in the table, by the acts or by loss recovery's own count
        tracked(h, cfg, l, a) < MAX_RECORDS || r.now_state().v.space_count[0] + r.now_state().v.space_count[1] + r.now_state().v.space_count[2]
            < MAX_RECORDS,
        crate::home_full::weighs(h, cfg, l, a, r, x),
        !given_up(r.now_state(), PacketKind::OneRtt),
    ensures
        unheld_places(r.now_state().v, 0),
        may_go(h, cfg, l, a) ==> unheld(r.now_state().v, 0),
{
    lemma_tracked(h, cfg, l, a, r, m, x);
    assert(current_path(h, cfg, l, a) == x) by {
        reveal(seen_all);
    }
}

/// No probe is owed in the handshake's spaces once it is complete.
#[verifier::spinoff_prover]
proof fn lemma_slot_unowed(q: SpecQuicServer)
    requires
        crate::dropped::slot_sound(q),
        q.h3s.conn.v_phase_spec() is Open,
        q.tls.hs.phase is Complete,
    ensures
        shakes_unowed(q.h3s.conn),
{
    crate::slept::lemma_sound_told(q);
    assert(quic::api::conn::conn_inv(q.h3s.conn)) by {
        reveal(crate::dropped::slot_sound);
    }
    lemma_done_unowed(q.h3s.conn);
}

/// At a view whose slot has sent all it could, by a run whose polls all ended: where the path lets a full datagram go and the
/// table holds a place, no HANDSHAKE_DONE is owed; and where `may_go` has it go, no frame at all.
#[verifier::spinoff_prover]
pub proof fn lemma_home_owed(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        crate::flushed::polls_end(run, units, 0, units.len() as int),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        slot_done(run[k].slots[c].q),
        crate::dropped::slot_sound(run[k].slots[c].q),
        crate::slot_paths::slot_on_paths(run[k].slots[c]),
        ({
            let j = led_of(run, units, k).0.who[c];
            let a = whole_of(run, units, k)[j];
            hs_complete(h, cfg, ls[j], a) && may_fly(h, cfg, ls[j], a) && tracked(h, cfg, ls[j], a) < MAX_RECORDS && !spent(h, cfg, ls[j], a)
        }),
    ensures
        !(run[k].slots[c].q.h3s.conn.v_done_state() is Pending),
        ({
            let j = led_of(run, units, k).0.who[c];
            may_go(h, cfg, ls[j], whole_of(run, units, k)[j]) ==> run[k].slots[c].q.h3s.conn.v_owed_clear()
        }),
{
    hide(server_ok_run);
    let (w, fs, s) = (led_of(run, units, k).0, whole_of(run, units, k), run[k].slots[c]);
    let j = w.who[c];
    let (l, a, q, r) = (ls[j], fs[j], s.q, s.q.h3s.conn.ld);
    lemma_view_phase(h, cfg, ls, run, units, k, c, x);
    lemma_view_road(h, cfg, ls, run, units, k, c, x);
    lemma_slot_inv(q);
    lemma_view_weighs(h, cfg, ls, run, units, k, c, x);
    lemma_met_upto(h, cfg, ls, run, units, k, j, x);
    assert(r.now_state().v.burst_sent <= burst_most(h, a)) by {
        reveal(view_met);
        reveal(slot_met);
        reveal(stands_met);
    }
    lemma_seen_all(h, cfg, ls, run, units, k, c, x);
    lemma_unheld(h, cfg, l, a, r, s.addrs, x);
    lemma_sent_count(h, cfg, run, units, k, c);
    lemma_number_left(h, w.ls[j].acts, q);
    lemma_slot_zero();
    lemma_slot_unowed(q);
    lemma_done_gone(q.h3s.conn);
    if may_go(h, cfg, l, a) {
        lemma_owed_gone(q.h3s.conn);
    }
}

/// ... and of a HANDSHAKE_DONE however full the acts have the table: the path to the client is free (`road::lemma_road_free`), so with
/// every record of loss recovery in use and the frame owed the connection was stuck, and the glue closed (`conn_table_stuck`).
#[verifier::spinoff_prover]
pub proof fn lemma_home_done(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        crate::flushed::polls_end(run, units, 0, units.len() as int),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        slot_done(run[k].slots[c].q),
        crate::dropped::slot_sound(run[k].slots[c].q),
        crate::slot_paths::slot_on_paths(run[k].slots[c]),
        !quic::conn::conn_table_stuck(run[k].slots[c].q.h3s.conn),
        !run[k].slots[c].q.h3s.conn.v_pn_dry(),
        ({
            let j = led_of(run, units, k).0.who[c];
            let a = whole_of(run, units, k)[j];
            hs_complete(h, cfg, ls[j], a) && may_fly(h, cfg, ls[j], a) && !spent(h, cfg, ls[j], a)
        }),
    ensures
        !(run[k].slots[c].q.h3s.conn.v_done_state() is Pending),
{
    hide(server_ok_run);
    if run[k].slots[c].q.h3s.conn.v_done_state() is Pending {
        let (w, fs, s) = (led_of(run, units, k).0, whole_of(run, units, k), run[k].slots[c]);
        let j = w.who[c];
        let (l, a, q, r) = (ls[j], fs[j], s.q, s.q.h3s.conn.ld);
        lemma_view_phase(h, cfg, ls, run, units, k, c, x);
        lemma_view_road(h, cfg, ls, run, units, k, c, x);
        lemma_slot_inv(q);
        lemma_view_weighs(h, cfg, ls, run, units, k, c, x);
        lemma_met_upto(h, cfg, ls, run, units, k, j, x);
        assert(r.now_state().v.burst_sent <= burst_most(h, a)) by {
            reveal(view_met);
            reveal(slot_met);
            reveal(stands_met);
        }
        lemma_seen_all(h, cfg, ls, run, units, k, c, x);
        crate::slept::lemma_sound_told(q);
        assert(r.now_state().v.space_count[0] + r.now_state().v.space_count[1] + r.now_state().v.space_count[2] < MAX_RECORDS) by {
            quic::api_spec::conn_vocab::unfold::lemma_unfold_v_live(q.h3s.conn, PacketKind::OneRtt);
        lemma_done_records(q.h3s.conn);
        }
        lemma_unheld(h, cfg, l, a, r, s.addrs, x);
        lemma_sent_count(h, cfg, run, units, k, c);
        lemma_number_left(h, w.ls[j].acts, q);
        lemma_slot_zero();
        lemma_slot_unowed(q);
        lemma_done_gone(q.h3s.conn);
    }
}

/// A connection on an open road that owes HANDSHAKE_DONE and is not stuck by it has a record of loss recovery free.
proof fn lemma_done_records(v: SpecConn)
    requires
        road_ok(v),
        on_open_road(v),
        v.v_phase_spec() is Open,
        v.v_done_state() is Pending,
        v.live.complete,
        v.rs == Some(v.ld.now_state().v),
        !rec_has_backlog(v.ld.now_state().v),
        !quic::conn::conn_table_stuck(v),
        !v.v_pn_dry(),
    ensures
        ({
            let r = v.ld.now_state().v;
            r.space_count[0] + r.space_count[1] + r.space_count[2] < MAX_RECORDS
        }),
{
    lemma_road_free(v);
    reveal(road_ok);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_done_state(v);
    quic::api_spec::conn_vocab::trans::lemma_pn_dry_out(v);
    assert(quic::conn::done_owed(v));
    assert(quic::conn::table_counted(v));
    assert(!quic::conn::view_full(v));
}

} // verus!
