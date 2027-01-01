//! A datagram delivered to a slot that was there, of a connection that may have several paths (row mm-rec-paths,
//! docs/areas/cl-recpaths.md): what `paths_unit::lemma_dg_views` asks of the history, the table, the log and of what holds where the
//! entries begin (`Dg::unit_runs`, `Dg::begun`), from the run. Of the packets themselves it asks `Dg::all_held`.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::order_done::done;
use crate::paths_pumped::opens_done;
use crate::paths_q_ack::queued;
use crate::decided::{agrees, all_judged};
use crate::exact::*;
use crate::fits_run::lemma_open_any;
use crate::heard_step::{act_of, lemma_receive_rx, lemma_told_idle, rx_stepped};
use crate::home_ack::{apart_all, lemma_flown_pkt, lemma_pkt_flown};
use crate::home_rtt::{lemma_cfg_upto, lemma_drew_in, lemma_seen_at, tps_as};
use crate::home_unit::seen_at;
use crate::home_tally::lemma_home_tally;
use crate::home_unit::{acts_as, hears, lemma_more_heard};
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::paths_packet::{ledger, view_all};
use crate::paths_unit::*;
use crate::paths_pumped::{lemma_pg_of, lemma_pg_queued, pg_case, pg_of};
use crate::paths_q::queue_ok;
use crate::paths_fresh::new_of;
#[cfg(verus_keep_ghost)]
use crate::paths_fresh::lemma_known_no_start;
#[cfg(verus_keep_ghost)]
use crate::paths_fresh::{lemma_new_agree, lemma_split_tables, split_facts};
#[cfg(verus_keep_ghost)]
use crate::paths_valid::lemma_paths_same;
#[cfg(verus_keep_ghost)]
use crate::paths_agree::near_agree;
#[cfg(verus_keep_ghost)]
use crate::paths_resp::frame_agree;
#[cfg(verus_keep_ghost)]
use crate::paths_fresh::lemma_new_half;
#[cfg(verus_keep_ghost)]
use crate::paths_rtt::lemma_paths_flights;
#[cfg(verus_keep_ghost)]
use crate::home_lasting::all_lasting;
#[cfg(verus_keep_ghost)]
use crate::paths_home::path_unmet;
use crate::home_unit::lemma_pumped_is;
use crate::amps::{amps_told, lemma_amps_upto, no_drop, slot_amp};
use crate::home_early::{lemma_not_failed, lemma_slot_hs};
use crate::judged_run::{lemma_unit_at, unit_at};
use quictls::api_spec::qs_link::pkts_told;
#[cfg(verus_keep_ghost)]
use quictls::one_short::short_at_end;
use crate::paths_agree::{lemma_view_agree, lemma_view_near, shook};
use crate::roads::open_slot;
use quic::route::SpecRoute;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
use quictls::api_spec::qs_view::SpecQuicServer;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::{acts_ok, done_at, got_is, got_ok, may_follow, may_take, was_got};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_fed::lemma_done_got;
use crate::master::acts::ev_peer;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::ld_idle;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_resp::{lemma_end_has, pkt_end};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_paths::lemma_conn_paths;
use quic::h3s_event::AppEvent;
use quic::path::Paths;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_ran::{ack_tp_in, entry_moved, entry_ran, lemma_moved_states, may_gap};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::receive_step;
#[cfg(verus_keep_ghost)]
use quictls::qsg::rans::lemma_moved_receive;
#[cfg(verus_keep_ghost)]
use crate::paths_walk::no_path;
use crate::recs::{conn_rec, flights, recs_told, tied};
use crate::slot_paths::{addrs_apart, lemma_slots_on_paths, slots_on_paths};
use crate::strip::{lemma_blind, lemma_blind_tls, starts, strip};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_ran::log_ran;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_heard::ld_on;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_paths::conn_paths;
use crate::theorem::*;
use crate::when_came::{all_timed, lemma_come_upto, lemma_hist_at};
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::sp;
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::lemma_sents_grow;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_named::nameds;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{clamped, ld_ok, sents};
use quic::api_spec::ld_run::LdRun;
use quic::datagram::PathId;
use quic::payload::PacketKind;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_held::log_ext;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_tls::{answers, lemma_answered_at, ran_ok, tls_fold};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_heard::log_by;
#[cfg(verus_keep_ghost)]
use quictls::qsg::rans::{lemma_ran_receive, lemma_read_receive, lemma_read_young, ran, read_on};
#[cfg(verus_keep_ghost)]
use quictls::qsg::worn::kept_of;
use crate::slot_paths::slot_on_paths;
use crate::worn::{lemma_worn_upto, spared, spared_at};
use quictls::glue::TlsCall;

verus! {

/// The path that the slot's server received the datagram `u` on (`theorem::delivered`).
pub open spec fn dg_path(old: SpecServer, u: Unit, new: SpecServer, c: ConnId) -> PathId {
    choose|path: PathId| #[trigger] dg_on(old, u, new, c, path)
}

pub open spec fn dg_on(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, path: PathId) -> bool {
    exists|ev: Seq<AppEvent>| path_of(old.slots[c], u->Datagram_from, path, new.slots[c]) && #[trigger] receive_step(old.slots[c].q, u->Datagram_d, path, u->Datagram_now,
        u->Datagram_rnd, new.slots[c].q, ev)
}

/// The states that the entries passed through (`qs_ran::lemma_moved_states`).
pub open spec fn chain_of(ts: Seq<(LdRun, Paths)>, o: LdRun, n: LdRun, a: Paths, t: Paths, b: Seq<TlsCall>, i: nat, now: u64, hs: PathId, path: PathId) -> bool {
    &&& ts.len() == b.len() - i + 1
    &&& ts[0] == (o, a)
    &&& may_gap(ts.last().0, n, ts.last().1, t, hs, path)
    &&& forall|k: int| 0 <= k < b.len() - i ==> entry_moved(ts[k].0, (#[trigger] ts[k + 1]).0, ts[k].1, ts[k + 1].1, b.take(i + k), b[i + k], now, hs, path)
    &&& forall|k: int| 0 <= k < b.len() - i ==> entry_ran(ts[k].0, (#[trigger] ts[k + 1]).0, b.take(i + k), b[i + k], now)
}

pub open spec fn dg_states(old: SpecServer, u: Unit, new: SpecServer, c: ConnId) -> Seq<(LdRun, Paths)> {
    let (p, q) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
    choose|ts: Seq<(LdRun, Paths)>| chain_of(ts, p.ld, q.ld, p.paths.paths, q.paths.paths, new.slots[c].q.log, old.slots[c].q.log.len(), old.last_now, p.hs.hs_path,
        dg_path(old, u, new, c))
}

/// The history, the table and the log of the datagram `u` that slot `c` of `old` hears, its life's acts `b` before it, `n` of them
/// written.
pub open spec fn dg_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, b: Seq<Act>, n: nat) -> Dg {
    Dg {
        h,
        cfg,
        l,
        r: new.slots[c].q.h3s.conn.ld,
        m: new.slots[c].addrs,
        o: old.slots[c].q.h3s.conn.ld.steps.len() as int,
        b,
        c: old.slots[c].q.h3s.conn.ld,
        log: new.slots[c].q.log,
        n0: old.slots[c].q.log.len(),
        at: old.hist.len() as int,
        rd: draw_ix(old.hist),
        cnt: n,
        now: old.last_now,
        w: path_slot(old.slots[c].q.h3s.conn.paths.paths.active_spec()),
        ts: dg_states(old, u, new, c),
        hs: old.slots[c].q.h3s.conn.hs.hs_path,
        path: dg_path(old, u, new, c),
    }
}

/// ... of the unit `i` of a run.
pub open spec fn dg_of(cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, h: Seq<Ev>, i: int, c: ConnId) -> Dg {
    let w = led_of(run, units, i).0;
    let j = w.who[c];
    if units[i] is Pump {
        pg_of(cfg, ls, run, units, h, i, c)
    } else {
        let g = dg_at(h, cfg, ls[j], run[i], units[i], run[i + 1], c, whole_of(run, units, i)[j], w.ls[j].acts.len());
        if new_case(run, units, i, c) {
            new_of(g, run[i].slots[c].q.h3s.conn.paths.paths, run[i + 1].slots[c].q.h3s.conn.paths.paths)
        } else {
            g
        }
    }
}

/// What the pump of a kept datagram needs of the view before, too: the controller's queue is the acts' there.
pub open spec fn pg_queue(h: Seq<Ev>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId) -> bool {
    units[i] is Pump ==> queue_ok(h, whole_of(run, units, i)[led_of(run, units, i).0.who[c]], run[i].slots[c].q.h3s.conn.ld.now_state(), run[i].slots[c].addrs)
}

/// `dg_at` has its call's facts, and begins (RFC 9002 §6).
#[verifier::spinoff_prover]
proof fn lemma_dg_half(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, b: Seq<Act>, n: nat)
    requires
        unit_turn(old, u),
        old.hist.is_prefix_of(h),
        old.hist.len() > 0 && old.hist[0] is Start,
        old.hist.len() < h.len() && ev_peer(h[old.hist.len() as int]) == u->Datagram_from,
        u is Datagram,
        hears(old, u, new, c),
        slot_table_ok(old.slots[c].q),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        new.slots[c].addrs == old.slots[c].addrs,
        no_path(old.slots[c].q.h3s.conn.ld, new.slots[c].q.h3s.conn.ld),
        new.slots[c].addrs.contains_key(path_slot(old.slots[c].q.h3s.conn.paths.paths.active_spec())),
        addrs_apart(old.slots[c].addrs),
        quic::api_spec::rec_at::rec_at(old.slots[c].q.h3s.conn, old.last_now),
        new.slots[c].q.h3s.conn.ld.now_state().v.space_gen[sp(PacketKind::OneRtt)] == 0,
        ld_ok(new.slots[c].q.h3s.conn.ld),
        b.len() > 0,
        view_all(h, cfg, l, b, old.slots[c].q.h3s.conn.ld.now_state(), old.slots[c].addrs),
        ledger(h, b, new.slots[c].q.h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int, new.slots[c].addrs),
        time_of(h, b) == old.last_now,
        tls(h, cfg, l, b) == tls_fold(cfg.chains, l.tp, old.slots[c].q.log),
        old.slots[c].q.tls.cfg == cfg.chains && old.slots[c].q.tls.tp == l.tp,
        apart_all(pkts(h, b)),
        forall|i: int| 0 <= i < pkts(h, b).len() && (#[trigger] pkts(h, b)[i]).counts ==> pkts(h, b)[i].eliciting,
    ensures
        ({
            let g = dg_at(h, cfg, l, old, u, new, c, b, n);
            &&& g.unit_runs()
            &&& g.begun()
            &&& g.state(g.n0 as int).1 == old.slots[c].q.h3s.conn.paths.paths
        }),
{
    lemma_dg_call(h, cfg, old, u, new, c);
    let g = dg_at(h, cfg, l, old, u, new, c, b, n);
    lemma_chain_path(h, old, u, new, c, g);
    lemma_runs_make(g, new.slots[c].q.h3s.conn.paths.paths);
    assert(g.time() == clamped(g.now, g.c.now_state().clock));
    lemma_begun_make(g);
}

/// The slot's path table is well formed, and its 1-RTT keys, if it has none, were never given up.
pub open spec fn slot_table_ok(s: SpecQuicServer) -> bool {
    s.h3s.conn.paths.paths.wf() && kept_of(s)
}

/// ... of every slot heard of a run at a delivery.
#[verifier::spinoff_prover]
proof fn lemma_dg_table(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots.contains_key(c),
        units[i] is Datagram,
    ensures
        slot_table_ok(run[i].slots[c].q),
{
    hide(server_ok_run);
    let a = run[i].slots[c];
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    lemma_at_unit(h, cfg, run, units, i);
    assert(run[i].slots.dom().contains(c));
    assert(crate::dropped::slot_sound(a.q)) by {
        reveal(crate::dropped::slots_sound);
    }
    assert(a.q.h3s.conn.paths.paths.wf()) by {
        assert(quic::api::conn::conn_inv(a.q.h3s.conn)) by {
            reveal(crate::dropped::slot_sound);
        }
        reveal(quic::api::conn::conn_inv);
    }
    lemma_worn_upto(h, cfg, run, units, i);
    let w = led_of(run, units, i).0;
    assert(kept_of(a.q)) by {
        reveal(spared_at);
        assert(spared(w.ls[w.who[c]].acts, a.q));
        reveal(spared);
    }
}

/// Unit `i` delivers a datagram to the slot `c` on a path it has, or pumps one it keeps (`paths_pumped::pg_case`): none starts, and the
/// table stays.
pub open spec fn dg_case(run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId) -> bool {
    pg_case(run, units, i, c) || heard_case(run, units, i, c) || new_case(run, units, i, c)
}

/// ... a delivered one on a path that the slot did not have, which its table has now (RFC 9000 §9.3).
pub open spec fn new_case(run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId) -> bool {
    let (old, new) = (run[i], run[i + 1]);
    let path = dg_path(old, units[i], new, c);
    &&& units[i] is Datagram
    &&& hears(old, units[i], new, c)
    &&& !old.slots[c].addrs.contains_key(path)
    &&& new.slots[c].addrs.contains_key(path)
    &&& new.slots[c].addrs.contains_key(path_slot(old.slots[c].q.h3s.conn.paths.paths.active_spec()))
}

/// What the view before must say besides of a datagram on a new path: that the acts of the life count no persistent congestion that
/// did not last (`home_lasting::all_lasting`), for the new path to be unmet (`paths_rtt::lemma_paths_flights`).
pub open spec fn lasting_new(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId) -> bool {
    let j = led_of(run, units, i).0.who[c];
    new_case(run, units, i, c) ==> all_lasting(h, cfg, ls[j], whole_of(run, units, i)[j])
}

/// ... a delivered one.
pub open spec fn heard_case(run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId) -> bool {
    let (old, new) = (run[i], run[i + 1]);
    &&& units[i] is Datagram
    &&& hears(old, units[i], new, c)
    &&& new.slots[c].addrs == old.slots[c].addrs
    &&& new.slots[c].addrs.contains_key(path_slot(old.slots[c].q.h3s.conn.paths.paths.active_spec()))
}

/// What the life's acts `a` at a view say that no act of recovery changes.
pub proof fn lemma_acts_say(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecServer, w: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        seen_at(h, cfg, s, w, fs),
        world_ok(s, w),
        s.hist.is_prefix_of(h),
        w.who.contains_key(c),
        0 <= w.who[c] < w.ls.len(),
        l.tp == w.ls[w.who[c]].tp,
    ensures
        ({
            let a = fs[w.who[c]];
            &&& apart_all(pkts(h, a))
            &&& time_of(h, a) == time_of(h, w.ls[w.who[c]].acts)
            &&& tls(h, cfg, l, a) == tls_fold(cfg.chains, l.tp, s.slots[c].q.log)
            &&& s.slots[c].q.tls.cfg == cfg.chains && s.slots[c].q.tls.tp == l.tp
        }),
{
    hide(tls::server::spec_on_crypto);
    let j = w.who[c];
    let (a, m, q) = (fs[j], w.ls[j], s.slots[c].q);
    assert(strip(a) == strip(m.acts) && starts(a)) by {
        reveal(wholes);
    }
    assert(starts(m.acts)) by {
        assert(crate::lives::ticks_ok(s.hist, m));
    }
    lemma_blind(h, a);
    lemma_blind(h, m.acts);
    crate::numbers::lemma_numbers_rise(h, m);
    assert(crate::heard_step::slot_told(s.hist, s.cfg, m, q)) by {
        reveal(crate::heard_step::heard_ok);
    }
    assert(m.acts.is_prefix_of(m.acts)) by {
        assert(m.acts.take(m.acts.len() as int) =~= m.acts);
    }
    lemma_told_idle(s.hist, h, cfg.chains, m, m, q.log);
    crate::ran::lemma_tls_told(h, cfg, m, q.log);
    lemma_blind_tls(h, cfg, l, m, a);
    lemma_blind_tls(h, cfg, m, m, m.acts);
}

/// Every packet of the acts that counts was sent in flight, and asks for an ACK.
pub proof fn lemma_counted_elic(h: Seq<Ev>, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>)
    requires
        ld_ok(r),
        tied(sents(r.steps), flights(h, a), m),
    ensures
        forall|i: int| 0 <= i < pkts(h, a).len() && (#[trigger] pkts(h, a)[i]).counts ==> pkts(h, a)[i].eliciting,
{
    let n = r.steps.len() as int;
    quic::api_spec::ld_rtt::lemma_sents_eliciting(r, n);
    assert(r.steps.take(n) =~= r.steps);
    assert forall|i: int| 0 <= i < pkts(h, a).len() && (#[trigger] pkts(h, a)[i]).counts implies pkts(h, a)[i].eliciting by {
        let f = lemma_pkt_flown(h, a, i);
        reveal(tied);
        assert(crate::recs::recorded(sents(r.steps)[f], flights(h, a)[f], m));
        assert(sents(r.steps)[f].1.ack_eliciting);
    }
}

/// The path `dg_path` chooses is one the datagram was received on.
proof fn lemma_dg_on(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        u is Datagram,
        delivered(old, c, u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd, new),
    ensures
        dg_on(old, u, new, c, dg_path(old, u, new, c)),
{
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    let (x, y) = choose|x: PathId, y: Seq<AppEvent>| path_of(old.slots[c], from, x, new.slots[c]) && #[trigger] receive_step(old.slots[c].q, d, x, now, rnd, new.slots[c].q, y);
    assert(path_of(old.slots[c], from, x, new.slots[c]) && receive_step(old.slots[c].q, d, x, now, rnd, new.slots[c].q, y));
    assert(dg_on(old, u, new, c, x));
}

/// What the call that took the datagram says of the connection's history and log (RFC 9002 §6.1.2).
#[verifier::spinoff_prover]
pub proof fn lemma_dg_call(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_turn(old, u),
        old.hist.is_prefix_of(h),
        old.hist.len() > 0 && old.hist[0] is Start,
        u is Datagram,
        hears(old, u, new, c),
        slot_table_ok(old.slots[c].q),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        ld_ok(new.slots[c].q.h3s.conn.ld),
        quic::api_spec::rec_at::rec_at(old.slots[c].q.h3s.conn, old.last_now),
    ensures
        ({
            let (p, q) = (old.slots[c].q, new.slots[c].q);
            let (e, r) = (p.h3s.conn.ld, q.h3s.conn.ld);
            &&& old.slots.contains_key(c) && new.slots.contains_key(c)
            &&& log_ran(e, r, q.log, p.log.len(), old.last_now)
            &&& r.grew(e)
            &&& q.log.len() >= p.log.len() && q.log.take(p.log.len() as int) == p.log
            &&& ld_on(e, r, path_slot(p.h3s.conn.paths.paths.active_spec()))
            &&& q.tls.cfg == p.tls.cfg && q.tls.tp == p.tls.tp
            &&& quictls::api_spec::qs_acts::acts_ok(q.tls.cfg, q.tls.tp, q.log)
            &&& forall|k: int| 0 <= k <= q.log.len() ==> tls_fold(q.tls.cfg, q.tls.tp, #[trigger] q.log.take(k)).1 == answers(q.log.take(k))
            &&& forall|k: int| p.log.len() <= k < q.log.len() && (#[trigger] q.log[k]) is Fed ==> q.log[k]->Fed_rand == tls_rand(h, draw_ix(old.hist))
            &&& path_of(old.slots[c], u->Datagram_from, dg_path(old, u, new, c), new.slots[c])
            &&& chain_of(dg_states(old, u, new, c), e, r, p.h3s.conn.paths.paths, q.h3s.conn.paths.paths, q.log, p.log.len(), old.last_now, p.h3s.conn.hs.hs_path,
                dg_path(old, u, new, c))
        }),
{
    hide(tls::server::spec_on_crypto);
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    let t = old.last_now;
    assert(delivered(old, c, d, from, now, rnd, new) && now == t) by {
        reveal(hears);
    }
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let path = dg_path(old, u, new, c);
    lemma_dg_on(old, u, new, c);
    let ev = choose|ev: Seq<AppEvent>| path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
    lemma_receive_rx(p, d, path, now, rnd, q, ev);
    lemma_ran_receive(p, d, path, now, rnd, q, ev);
    if p.v_conn_spec().v_live(PacketKind::OneRtt) {
        lemma_read_receive(p, d, path, now, rnd, q, ev);
    } else {
        lemma_read_young(p, d, path, now, rnd, q, ev);
    }
    lemma_drew_in(h, old, u, rnd);
    assert(clamped(t, p.h3s.conn.now) == t);
    assert(q.log.take(p.log.len() as int) =~= p.log && p.log.len() <= q.log.len()) by {
        reveal(log_ext);
    }
    lemma_moved_receive(p, d, path, now, rnd, q, ev);
    let ts = lemma_moved_states(p.h3s.conn.ld, q.h3s.conn.ld, p.h3s.conn.paths.paths, q.h3s.conn.paths.paths, q.log, p.log.len(), clamped(now, p.h3s.conn.now),
        p.h3s.conn.hs.hs_path, path);
    assert(chain_of(ts, p.h3s.conn.ld, q.h3s.conn.ld, p.h3s.conn.paths.paths, q.h3s.conn.paths.paths, q.log, p.log.len(), t, p.h3s.conn.hs.hs_path, path));
    assert(log_ext(p.log, q.log));
    assert(q.log.take(p.log.len() as int) =~= p.log && p.log.len() <= q.log.len()) by {
        reveal(log_ext);
    }
    assert forall|k: int| 0 <= k <= q.log.len() implies tls_fold(q.tls.cfg, q.tls.tp, #[trigger] q.log.take(k)).1 == answers(q.log.take(k)) by {
        lemma_answered_at(q.log, q.tls, k);
    }
    assert forall|k: int| p.log.len() <= k < q.log.len() && (#[trigger] q.log[k]) is Fed implies q.log[k]->Fed_rand == tls_rand(h, draw_ix(old.hist)) by {
        reveal(log_by);
    }
}

/// A packet processed left the datagram's path in the table, which no later one forgets.
#[verifier::spinoff_prover]
pub proof fn lemma_chain_has(ts: Seq<(LdRun, Paths)>, t: Paths, b: Seq<TlsCall>, i: nat, now: u64, hs: PathId, path: PathId, k: int, j: int)
    requires
        ts.len() == b.len() - i + 1,
        forall|x: int| 0 <= x < b.len() - i ==> entry_moved(ts[x].0, (#[trigger] ts[x + 1]).0, ts[x].1, ts[x + 1].1, b.take(i + x), b[i + x], now, hs, path),
        0 <= k < j <= b.len() - i,
        b[i + k] is Got,
    ensures
        ts[j].1.has(path),
    decreases j - k,
{
    let x = j - 1;
    assert(entry_moved(ts[x].0, ts[x + 1].0, ts[x].1, ts[x + 1].1, b.take(i + x), b[i + x], now, hs, path));
    if x == k {
        reveal(pkt_end);
    } else {
        lemma_chain_has(ts, t, b, i, now, hs, path, k, x);
        match b[i + x] {
            TlsCall::Got { p, seen, .. } => {
                lemma_end_has(ts[x].0, ts[j].0, ts[x].1, ts[j].1, hs, path, p, true, now, ack_tp_in(b.take(i + x).take(seen as int)), path);
            },
            _ => {},
        }
    }
}

/// So the slot's addresses, which did not change, have the datagram's path, to the address it came from.
#[verifier::spinoff_prover]
proof fn lemma_chain_path(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, g: Dg)
    requires
        u is Datagram,
        new.slots[c].addrs == old.slots[c].addrs,
        g.m == new.slots[c].addrs,
        g.path == dg_path(old, u, new, c),
        g.log == new.slots[c].q.log,
        g.n0 == old.slots[c].q.log.len(),
        g.n0 <= g.log.len(),
        g.ts == dg_states(old, u, new, c),
        g.hs == old.slots[c].q.h3s.conn.hs.hs_path,
        g.now == old.last_now,
        path_of(old.slots[c], u->Datagram_from, g.path, new.slots[c]),
        chain_of(g.ts, old.slots[c].q.h3s.conn.ld, new.slots[c].q.h3s.conn.ld, old.slots[c].q.h3s.conn.paths.paths, new.slots[c].q.h3s.conn.paths.paths, g.log, g.n0,
            g.now, g.hs, g.path),
    ensures
        forall|k: int| g.n0 <= k < g.log.len() && (#[trigger] g.log[k]) is Got ==> g.m.contains_key(g.path) && g.m[g.path] == u->Datagram_from,
{
    let t = new.slots[c].q.h3s.conn.paths.paths;
    assert forall|k: int| g.n0 <= k < g.log.len() && (#[trigger] g.log[k]) is Got implies g.m.contains_key(g.path) && g.m[g.path] == u->Datagram_from by {
        let n = g.log.len() - g.n0;
        lemma_chain_has(g.ts, t, g.log, g.n0, g.now, g.hs, g.path, k - g.n0, n);
        assert(t.has(g.path)) by {
            assert(may_gap(g.ts.last().0, new.slots[c].q.h3s.conn.ld, g.ts[n].1, t, g.hs, g.path));
        }
        lemma_conn_paths(new.slots[c].q.v_conn_spec());
        assert(quic::api_spec::conn_paths::conn_paths(new.slots[c].q.v_conn_spec()).contains(g.path));
        assert(new.slots[c].addrs == old.slots[c].addrs.insert(g.path, u->Datagram_from));
        assert(old.slots[c].addrs.insert(g.path, u->Datagram_from).contains_key(g.path));
    }
}

/// `Dg::unit_runs` from its parts.
pub proof fn lemma_runs_make(g: Dg, t: Paths)
    requires
        ld_ok(g.r),
        0 <= g.o <= g.c.steps.len(),
        g.r.grew(g.c),
        no_path(g.c, g.r),
        addrs_apart(g.m),
        g.m.contains_key(g.w),
        ld_on(g.c, g.r, g.w),
        g.r.now_state().v.space_gen[sp(PacketKind::OneRtt)] == 0,
        g.n0 <= g.log.len(),
        quictls::api_spec::qs_acts::acts_ok(g.cfg.chains, g.l.tp, g.log),
        forall|k: int| 0 <= k <= g.log.len() ==> tls_fold(g.cfg.chains, g.l.tp, #[trigger] g.log.take(k)).1 == answers(g.log.take(k)),
        forall|k: int| g.n0 <= k < g.log.len() && (#[trigger] g.log[k]) is Fed ==> g.log[k]->Fed_rand == tls_rand(g.h, g.rd),
        chain_of(g.ts, g.c, g.r, g.ts[0].1, t, g.log, g.n0, g.now, g.hs, g.path),
        forall|k: int| g.n0 <= k < g.log.len() && (#[trigger] g.log[k]) is Got ==> g.m.contains_key(g.path) && g.m[g.path] == ev_peer(g.h[g.at]),
    ensures
        g.unit_runs(),
{
    assert forall|k: int| g.n0 <= k < g.log.len() implies entry_moved(g.state(k).0, g.state(k + 1).0, g.state(k).1, g.state(k + 1).1, g.log.take(k),
        #[trigger] g.log[k], g.now, g.hs, g.path) && entry_ran(g.state(k).0, g.state(k + 1).0, g.log.take(k), g.log[k], g.now) by {
        let x = k - g.n0;
        assert(entry_moved(g.ts[x].0, g.ts[x + 1].0, g.ts[x].1, g.ts[x + 1].1, g.log.take(g.n0 + x), g.log[g.n0 + x], g.now, g.hs, g.path));
        assert(entry_ran(g.ts[x].0, g.ts[x + 1].0, g.log.take(g.n0 + x), g.log[g.n0 + x], g.now));
    }
    assert(ld_idle(g.ts.last().0, g.r)) by {
        if !(t == g.ts.last().1 && ld_idle(g.ts.last().0, g.r)) {
            assert(quic::api_spec::ld_resp::gap(g.ts.last().0, g.r, g.ts.last().1, t, g.hs, g.path));
        }
    }
    reveal(Dg::unit_runs);
}

/// `Dg::begun` from the view before the unit.
proof fn lemma_begun_make(g: Dg)
    requires
        g.o == g.c.steps.len(),
        g.b.len() > 0,
        view_all(g.h, g.cfg, g.l, g.b, g.c.now_state(), g.m),
        ledger(g.h, g.b, g.r, g.o, g.m),
        time_of(g.h, g.b) == g.time(),
        tls(g.h, g.cfg, g.l, g.b) == tls_fold(g.cfg.chains, g.l.tp, g.log.take(g.n0 as int)),
        apart_all(pkts(g.h, g.b)),
        forall|i: int| 0 <= i < pkts(g.h, g.b).len() && (#[trigger] pkts(g.h, g.b)[i]).counts ==> pkts(g.h, g.b)[i].eliciting,
    ensures
        g.begun(),
{
    assert(run_acts(g.r, g.m, g.o, g.o) =~= Seq::<Act>::empty());
    assert(g.opening() =~= g.b);
    reveal(Dg::begun);
}

/// The time of the life's acts is the server's.
#[verifier::spinoff_prover]
pub proof fn lemma_time_view(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
    ensures
        time_of(h, led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts) == run[i].last_now,
{
    hide(server_ok_run);
    hide(led_of);
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    lemma_come_upto(h, cfg, run, units, i);
    reveal(all_timed);
}

/// What the view before the unit says of the life's acts, and of TLS.
#[verifier::spinoff_prover]
pub proof fn lemma_say_view(h: Seq<Ev>, cfg: SpecConfig, l: Life, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        0 <= led_of(run, units, i).0.who[c] < led_of(run, units, i).0.ls.len(),
        l.tp == led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].tp,
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let (old, w) = (run[i], led_of(run, units, i).0);
            let b = whole_of(run, units, i)[w.who[c]];
            &&& apart_all(pkts(h, b))
            &&& time_of(h, b) == time_of(h, w.ls[w.who[c]].acts)
            &&& tls(h, cfg, l, b) == tls_fold(cfg.chains, l.tp, old.slots[c].q.log)
            &&& old.slots[c].q.tls.cfg == cfg.chains && old.slots[c].q.tls.tp == l.tp
        }),
{
    hide(server_ok_run);
    hide(led_of);
    hide(whole_of);
    lemma_at_hist(h, cfg, run, units, i);
    lemma_at_unit(h, cfg, run, units, i);
    lemma_cfg_upto(h, cfg, run, units, i);
    lemma_seen_at(h, cfg, run, units, i);
    lemma_acts_say(h, cfg, l, run[i], led_of(run, units, i).0, whole_of(run, units, i), c);
}

/// What the lives' histories say of an open connection's clock.
pub proof fn lemma_rec_clock(s: SpecServer, w: World, c: ConnId)
    requires
        recs_told(s, w),
        w.who.contains_key(c),
        s.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        quic::api_spec::rec_at::rec_at(s.slots[c].q.h3s.conn, s.last_now),
{
    assert(conn_rec(s.hist, w.ls[w.who[c]].acts, s.slots[c].q.h3s.conn, s.slots[c].addrs, s.last_now));
    reveal(conn_rec);
}

/// ... and of what was sent.
#[verifier::spinoff_prover]
pub proof fn lemma_sent_view(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        0 <= led_of(run, units, i).0.who[c] < led_of(run, units, i).0.ls.len(),
        wholes(led_of(run, units, i).0.ls, whole_of(run, units, i)),
    ensures
        sents(run[i].slots[c].q.h3s.conn.ld.steps).len() == flights(h, whole_of(run, units, i)[led_of(run, units, i).0.who[c]]).len(),
{
    hide(server_ok_run);
    hide(led_of);
    hide(whole_of);
    lemma_at_hist(h, cfg, run, units, i);
    lemma_at_unit(h, cfg, run, units, i);
    let (old, w, fs) = (run[i], led_of(run, units, i).0, whole_of(run, units, i));
    lemma_told_last(h, old, w, c);
    lemma_whole_flights(h, w.ls, fs, w.who[c]);
}

/// ... and of the table's addresses.
#[verifier::spinoff_prover]
pub proof fn lemma_apart_view(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
    ensures
        addrs_apart(run[i].slots[c].addrs),
{
    hide(server_ok_run);
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    lemma_slots_on_paths(h, cfg, run, units, i);
    assert(run[i].slots.dom().contains(c));
    reveal(slots_on_paths);
}

/// A slot that a datagram is heard by is there before and after.
proof fn lemma_heard_slot(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        u is Datagram,
        hears(old, u, new, c),
    ensures
        old.slots.contains_key(c) && new.slots.contains_key(c),
{
    reveal(hears);
}

/// ... and still has its life.
#[verifier::spinoff_prover]
pub proof fn lemma_dg_who(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        run[i + 1].slots.contains_key(c),
    ensures
        led_of(run, units, i + 1).0.who.contains_key(c),
{
    hide(server_ok_run);
    hide(unit_ok);
    hide(unit_turn);
    hide(world_ok);
    hide(recs_told);
    hide(led_of);
    lemma_at_unit(h, cfg, run, units, i);
    let w2 = led_of(run, units, i + 1).0;
    assert(run[i + 1].slots.dom().contains(c));
    assert(w2.who.contains_key(c)) by {
        reveal(world_ok);
    }
}

/// 1-RTT keys are never given up (RFC 9001 §4.9).
#[verifier::spinoff_prover]
pub proof fn lemma_dg_keys(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        run[k].slots[c].q.h3s.conn.ld.now_state().v.space_gen[sp(PacketKind::OneRtt)] == 0,
{
    hide(server_ok_run);
    lemma_home_tally(h, cfg, ls, run, units, k, c);
    let j = led_of(run, units, k).0.who[c];
    assert(!discarded(h, cfg, ls[j], whole_of(run, units, k)[j], PacketKind::OneRtt));
}

/// The history, the table and the log of the unit, and what holds where its entries begin (RFC 9002 §6): from the run, and from `view_all`
/// of the view before.
#[verifier::spinoff_prover]
pub proof fn lemma_dg_of(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i).0, ls),
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        dg_case(run, units, i, c),
        ({
            let j = led_of(run, units, i).0.who[c];
            view_all(h, cfg, ls[j], whole_of(run, units, i)[j], run[i].slots[c].q.h3s.conn.ld.now_state(), run[i].slots[c].addrs)
        }),
        pg_queue(h, run, units, i, c),
        lasting_new(h, cfg, ls, run, units, i, c),
    ensures
        !new_case(run, units, i, c) ==> run[i + 1].slots[c].addrs == run[i].slots[c].addrs,
        dg_of(cfg, ls, run, units, h, i, c).unit_runs(),
        new_case(run, units, i, c) ==> split_facts(h, cfg, ls[led_of(run, units, i).0.who[c]], run[i], units[i], run[i + 1], c, dg_of(cfg, ls, run, units, h, i, c).b,
            dg_of(cfg, ls, run, units, h, i, c)),
        units[i] is Datagram ==> dg_of(cfg, ls, run, units, h, i, c).b == whole_of(run, units, i)[led_of(run, units, i).0.who[c]],
        dg_of(cfg, ls, run, units, h, i, c).begun(),
        !new_case(run, units, i, c) ==> dg_of(cfg, ls, run, units, h, i, c).state(run[i].slots[c].q.log.len() as int).1 == run[i].slots[c].q.h3s.conn.paths.paths,
        units[i] is Datagram ==> dg_of(cfg, ls, run, units, h, i, c).opening() == dg_of(cfg, ls, run, units, h, i, c).b,
        ({
            let g = dg_of(cfg, ls, run, units, h, i, c);
            let (e, m0) = (run[i].slots[c].q.h3s.conn.ld, run[i].slots[c].addrs);
            new_case(run, units, i, c) ==> (queued(h, g.b, e.now_state(), m0) ==> queued(h, g.b, g.r.at(g.c.steps.len() as int), g.m))
        }),
        ({
            let g = dg_of(cfg, ls, run, units, h, i, c);
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            &&& w2.who.contains_key(c) && w2.who[c] == j && 0 <= j < w2.ls.len()
            &&& exists|ss: Seq<Act>| (forall|v: int| 0 <= v < ss.len() ==> crate::h3_told::is_said(#[trigger] ss[v]))
                && whole_of(run, units, i + 1)[j] == crate::fits_run::roaded(run[i], run[i + 1], c, woven(g.r, g.m, false, g.o, g.b, #[trigger] (g.all() + ss)), g.b.len() as int)
            &&& g.b == whole_of(run, units, i)[j] && g.l == ls[j] && g.h == h && g.cfg == cfg
            &&& opens_done(g)
        }),
{
    hide(server_ok_run);
    reveal(opens_done);
    if units[i] is Pump {
        assert(pg_case(run, units, i, c));
        lemma_pg_of(h, cfg, ls, run, units, i, c);
        return;
    }
    if new_case(run, units, i, c) {
        lemma_dg_new(h, cfg, ls, run, units, i, c);
        return;
    }
    assert(heard_case(run, units, i, c));
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    lemma_at_hist(h, cfg, run, units, i);
    lemma_at_unit(h, cfg, run, units, i);
    lemma_at_acts(h, cfg, run, units, i);
    assert(old.hist.len() > 0 && old.hist[0] is Start) by {
        lemma_cfg_upto(h, cfg, run, units, i);
        lemma_seen_at(h, cfg, run, units, i);
    }
    lemma_heard_slot(old, u, new, c);
    lemma_dg_who(h, cfg, run, units, i, c);
    lemma_open_any(h, cfg, run, units, i, c);
    let j = w.who[c];
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let (e, r, m) = (p.h3s.conn.ld, q.h3s.conn.ld, new.slots[c].addrs);
    let o = e.steps.len() as int;
    let t = old.last_now;
    let b = fs[j];
    assert(0 <= j < w.ls.len() && ls[j].tp == w.ls[j].tp) by {
        assert(w.ls.len() <= ls.len()) by {
            reveal(tps_as);
        }
    }
    lemma_say_view(h, cfg, ls[j], run, units, i, c);
    lemma_time_view(h, cfg, run, units, i, c);
    lemma_rec_clock(old, w, c);
    assert(wholes(w.ls, fs)) by {
        lemma_cfg_upto(h, cfg, run, units, i);
        lemma_seen_at(h, cfg, run, units, i);
        reveal(seen_at);
    }
    lemma_sent_view(h, cfg, run, units, i, c);
    lemma_apart_view(h, cfg, run, units, i, c);
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    assert(starts_at(h, r, false, o, b, xs, m));
    assert(ledger(h, b, r, o, m) && ld_ok(r)) by {
        lemma_begun_ledger(h, e, r, b, xs, m);
    }
    lemma_dg_no_path(h, cfg, run, units, i, c);
    lemma_counted_elic(h, b, r, m);
    lemma_dg_keys(h, cfg, ls, run, units, i + 1, c);
    lemma_dg_from(h, cfg, run, units, i, c);
    lemma_dg_table(h, cfg, run, units, i, c);
    lemma_dg_half(h, cfg, ls[j], old, u, new, c, b, w.ls[j].acts.len());
    let g = dg_of(cfg, ls, run, units, h, i, c);
    assert(g == dg_at(h, cfg, ls[j], old, u, new, c, b, w.ls[j].acts.len()));
    let ss = lemma_more_heard(old, u, new, w, w2, c);
    assert(xs == g.all() + ss);
    lemma_dg_heard_first(g);
}

/// The address that a datagram on a new path came from is unmet by the life's acts (`paths_rtt::lemma_paths_flights`).
#[verifier::spinoff_prover]
proof fn lemma_dg_unmet(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        new_case(run, units, i, c),
        ({
            let j = led_of(run, units, i).0.who[c];
            view_all(h, cfg, ls[j], whole_of(run, units, i)[j], run[i].slots[c].q.h3s.conn.ld.now_state(), run[i].slots[c].addrs)
        }),
        lasting_new(h, cfg, ls, run, units, i, c),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            path_unmet(h, cfg, ls[j], whole_of(run, units, i)[j], units[i]->Datagram_from)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    assert(!old.slots[c].addrs.contains_value(u->Datagram_from)) by {
        let path = dg_path(old, u, new, c);
        assert(delivered(old, c, u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd, new)) by {
            reveal(hears);
        }
        lemma_dg_on(old, u, new, c);
    }
    lemma_paths_flights(h, cfg, ls, run, units, i, c);
}

/// What `paths_fresh::lemma_new_half` asks of the life's acts and of recovery at a datagram (`lemma_dg_of` of a known path asks
/// the same).
#[verifier::spinoff_prover]
proof fn lemma_dg_new_heard(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i).0, ls),
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        new_case(run, units, i, c),
        ({
            let j = led_of(run, units, i).0.who[c];
            view_all(h, cfg, ls[j], whole_of(run, units, i)[j], run[i].slots[c].q.h3s.conn.ld.now_state(), run[i].slots[c].addrs)
        }),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            let (old, new) = (run[i], run[i + 1]);
            let b = whole_of(run, units, i)[j];
            let (e, r, m) = (old.slots[c].q.h3s.conn.ld, new.slots[c].q.h3s.conn.ld, new.slots[c].addrs);
            &&& quic::api_spec::rec_at::rec_at(old.slots[c].q.h3s.conn, old.last_now)
            &&& r.now_state().v.space_gen[sp(PacketKind::OneRtt)] == 0
            &&& ld_ok(r)
            &&& ledger(h, b, r, e.steps.len() as int, m)
            &&& time_of(h, b) == old.last_now
            &&& tls(h, cfg, ls[j], b) == tls_fold(cfg.chains, ls[j].tp, old.slots[c].q.log)
            &&& old.slots[c].q.tls.cfg == cfg.chains && old.slots[c].q.tls.tp == ls[j].tp
            &&& apart_all(pkts(h, b))
            &&& forall|k: int| 0 <= k < pkts(h, b).len() && (#[trigger] pkts(h, b)[k]).counts ==> pkts(h, b)[k].eliciting
        }),
{
    hide(server_ok_run);
    let (old, new) = (run[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    lemma_at_hist(h, cfg, run, units, i);
    lemma_at_unit(h, cfg, run, units, i);
    lemma_at_acts(h, cfg, run, units, i);
    assert(old.hist.len() > 0 && old.hist[0] is Start) by {
        lemma_cfg_upto(h, cfg, run, units, i);
        lemma_seen_at(h, cfg, run, units, i);
    }
    lemma_heard_slot(old, units[i], new, c);
    lemma_dg_who(h, cfg, run, units, i, c);
    lemma_open_any(h, cfg, run, units, i, c);
    let j = w.who[c];
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let (e, r, m) = (p.h3s.conn.ld, q.h3s.conn.ld, new.slots[c].addrs);
    let o = e.steps.len() as int;
    let b = fs[j];
    assert(0 <= j < w.ls.len() && ls[j].tp == w.ls[j].tp) by {
        assert(w.ls.len() <= ls.len()) by {
            reveal(tps_as);
        }
    }
    lemma_say_view(h, cfg, ls[j], run, units, i, c);
    lemma_time_view(h, cfg, run, units, i, c);
    lemma_rec_clock(old, w, c);
    assert(wholes(w.ls, fs)) by {
        lemma_cfg_upto(h, cfg, run, units, i);
        lemma_seen_at(h, cfg, run, units, i);
        reveal(seen_at);
    }
    lemma_sent_view(h, cfg, run, units, i, c);
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    assert(starts_at(h, r, false, o, b, xs, m));
    assert(ledger(h, b, r, o, m) && ld_ok(r)) by {
        lemma_begun_ledger(h, e, r, b, xs, m);
    }
    lemma_counted_elic(h, b, r, m);
    lemma_dg_keys(h, cfg, ls, run, units, i + 1, c);
    lemma_dg_from(h, cfg, run, units, i, c);
}

/// ... and of the slot and its table, before the datagram and after it.
#[verifier::spinoff_prover]
proof fn lemma_dg_new_slot(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        new_case(run, units, i, c),
    ensures
        slot_table_ok(run[i].slots[c].q),
        slot_on_paths(run[i].slots[c]),
        slot_on_paths(run[i + 1].slots[c]),
        addrs_apart(run[i + 1].slots[c].addrs),
        quic::api::conn::conn_inv(run[i].slots[c].q.h3s.conn),
        quic::api::conn::conn_inv(run[i + 1].slots[c].q.h3s.conn),
{
    hide(server_ok_run);
    lemma_dg_table(h, cfg, run, units, i, c);
    assert(run.len() == units.len() + 1) by {
        reveal(server_ok_run);
    }
    lemma_slot_apart(h, cfg, run, units, i, c);
    lemma_slot_apart(h, cfg, run, units, i + 1, c);
    lemma_slot_inv(h, cfg, run, units, i, c);
}

/// A delivery that leaves the slot's addresses starts no path in recovery (`paths_fresh::lemma_known_no_start`).
#[verifier::spinoff_prover]
proof fn lemma_dg_no_path(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        heard_case(run, units, i, c),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        ld_ok(run[i + 1].slots[c].q.h3s.conn.ld),
        run[i + 1].slots[c].q.h3s.conn.ld.grew(run[i].slots[c].q.h3s.conn.ld),
    ensures
        no_path(run[i].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].q.h3s.conn.ld),
{
    hide(server_ok_run);
    assert(run.len() == units.len() + 1) by {
        reveal(server_ok_run);
    }
    lemma_slot_apart(h, cfg, run, units, i, c);
    lemma_slot_apart(h, cfg, run, units, i + 1, c);
    lemma_slot_inv(h, cfg, run, units, i, c);
    let (old, new) = (run[i].slots[c], run[i + 1].slots[c]);
    lemma_conn_paths(old.q.v_conn_spec());
    lemma_conn_paths(new.q.v_conn_spec());
    assert forall|x: PathId| #[trigger] new.q.h3s.conn.paths.paths.has(x) implies old.q.h3s.conn.paths.paths.has(x) by {
        assert(new.addrs.contains_key(x));
        assert(old.addrs.contains_key(x));
    }
    lemma_known_no_start(old.q.h3s.conn, new.q.h3s.conn);
}

/// `lemma_dg_of` of a datagram on a path that the slot did not have (`paths_fresh::lemma_new_half`).
#[verifier::spinoff_prover]
proof fn lemma_dg_new(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i).0, ls),
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        new_case(run, units, i, c),
        ({
            let j = led_of(run, units, i).0.who[c];
            view_all(h, cfg, ls[j], whole_of(run, units, i)[j], run[i].slots[c].q.h3s.conn.ld.now_state(), run[i].slots[c].addrs)
        }),
        lasting_new(h, cfg, ls, run, units, i, c),
    ensures
        dg_of(cfg, ls, run, units, h, i, c).unit_runs(),
        split_facts(h, cfg, ls[led_of(run, units, i).0.who[c]], run[i], units[i], run[i + 1], c, dg_of(cfg, ls, run, units, h, i, c).b, dg_of(cfg, ls, run, units, h, i, c)),
        dg_of(cfg, ls, run, units, h, i, c).b == whole_of(run, units, i)[led_of(run, units, i).0.who[c]],
        dg_of(cfg, ls, run, units, h, i, c).begun(),
        dg_of(cfg, ls, run, units, h, i, c).opening() == dg_of(cfg, ls, run, units, h, i, c).b,
        ({
            let g = dg_of(cfg, ls, run, units, h, i, c);
            let (e, m0) = (run[i].slots[c].q.h3s.conn.ld, run[i].slots[c].addrs);
            queued(h, g.b, e.now_state(), m0) ==> queued(h, g.b, g.r.at(g.c.steps.len() as int), g.m)
        }),
        ({
            let g = dg_of(cfg, ls, run, units, h, i, c);
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            &&& w2.who.contains_key(c) && w2.who[c] == j && 0 <= j < w2.ls.len()
            &&& exists|ss: Seq<Act>| (forall|v: int| 0 <= v < ss.len() ==> crate::h3_told::is_said(#[trigger] ss[v]))
                && whole_of(run, units, i + 1)[j] == crate::fits_run::roaded(run[i], run[i + 1], c, woven(g.r, g.m, false, g.o, g.b, #[trigger] (g.all() + ss)), g.b.len() as int)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    lemma_at_hist(h, cfg, run, units, i);
    lemma_at_unit(h, cfg, run, units, i);
    lemma_at_acts(h, cfg, run, units, i);
    assert(old.hist.len() > 0 && old.hist[0] is Start) by {
        lemma_cfg_upto(h, cfg, run, units, i);
        lemma_seen_at(h, cfg, run, units, i);
    }
    lemma_heard_slot(old, u, new, c);
    lemma_dg_who(h, cfg, run, units, i, c);
    lemma_open_any(h, cfg, run, units, i, c);
    let j = w.who[c];
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let (e, r, m) = (p.h3s.conn.ld, q.h3s.conn.ld, new.slots[c].addrs);
    let o = e.steps.len() as int;
    let b = fs[j];
    assert(0 <= j < w.ls.len() && ls[j].tp == w.ls[j].tp) by {
        assert(w.ls.len() <= ls.len()) by {
            reveal(tps_as);
        }
    }
    lemma_dg_new_heard(h, cfg, ls, run, units, i, c);
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    lemma_dg_from(h, cfg, run, units, i, c);
    lemma_dg_new_slot(h, cfg, run, units, i, c);
    lemma_dg_unmet(h, cfg, ls, run, units, i, c);
    let g = lemma_new_half(h, cfg, ls[j], old, u, new, c, b, w.ls[j].acts.len());
    assert(g == dg_of(cfg, ls, run, units, h, i, c));
    let ss = lemma_more_heard(old, u, new, w, w2, c);
    assert(xs == g.all() + ss);
}

/// A slot's addresses are those of its paths, no two the same, at every view.
#[verifier::spinoff_prover]
pub proof fn lemma_slot_apart(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < run.len(),
        run[k].slots.contains_key(c),
    ensures
        slot_on_paths(run[k].slots[c]),
        addrs_apart(run[k].slots[c].addrs),
{
    hide(server_ok_run);
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    lemma_slots_on_paths(h, cfg, run, units, k);
    assert(run[k].slots.dom().contains(c));
    reveal(slots_on_paths);
}

/// The connection's invariant holds of the slot before a delivery, and after it too if it is open before and after
/// (`qs_step::receive_step`).
#[verifier::spinoff_prover]
proof fn lemma_slot_inv(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Datagram,
        hears(run[i], units[i], run[i + 1], c),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        quic::api::conn::conn_inv(run[i].slots[c].q.h3s.conn),
        quic::api::conn::conn_inv(run[i + 1].slots[c].q.h3s.conn),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    assert(delivered(old, c, u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd, new)) by {
        reveal(hears);
    }
    let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
        path_of(old.slots[c], u->Datagram_from, path, new.slots[c]) && #[trigger] receive_step(
            old.slots[c].q, u->Datagram_d, path, u->Datagram_now, u->Datagram_rnd, new.slots[c].q, ev);
    assert(quictls::api_spec::qs_step::both_kept(old.slots[c].q.v_conn_spec(), new.slots[c].q.v_conn_spec())) by {
        reveal(receive_step);
    }
    reveal(quictls::api_spec::qs_step::both_kept);
}

/// The datagram's event is the history's at the unit, from the address it came from.
#[verifier::spinoff_prover]
proof fn lemma_dg_from(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Datagram,
        hears(run[i], units[i], run[i + 1], c),
    ensures
        run[i].hist.len() < h.len() && ev_peer(h[run[i].hist.len() as int]) == units[i]->Datagram_from,
{
    hide(server_ok_run);
    hide(unit_ok);
    hide(unit_turn);
    hide(world_ok);
    lemma_unit_at(h, cfg, run, units, i);
    assert(unit_ok(run[i], units[i], run[i + 1]) && run[i + 1].hist.is_prefix_of(h)) by {
        reveal(unit_at);
    }
    lemma_from_unit(h, run[i], units[i], run[i + 1], c);
}

#[verifier::spinoff_prover]
proof fn lemma_from_unit(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        u is Datagram,
        hears(old, u, new, c),
        new.hist.is_prefix_of(h),
    ensures
        old.hist.len() < h.len() && ev_peer(h[old.hist.len() as int]) == u->Datagram_from,
{
    hide(delivered);
    hide(initial_ok);
    hide(admitted_ok);
    hide(dispatch_ok);
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    assert(dispatch_ok(old, d, from, now, rnd, new));
    assert(route_spec(old.route, d) == SpecRoute::Existing(c) && delivered(old, c, d, from, now, rnd, new)) by {
        reveal(hears);
        reveal(dispatch_ok);
    }
    assert(shell_route(old, d, from) == SpecRoute::Existing(c));
    assert(old.slots.contains_key(c)) by {
        reveal(delivered);
    }
    assert(new.hist == old.hist.push(Ev::Recv { now, from, bytes: d })) by {
        reveal(dispatch_ok);
    }
    assert(h.take(new.hist.len() as int) == new.hist);
    assert(h[old.hist.len() as int] == new.hist[old.hist.len() as int]);
}

/// Where the datagram brings no 1-RTT packet before the server processed a Handshake one of it, the table agrees with the acts before
/// it: a 1-RTT packet is taken only once the handshake is complete (RFC 9001 §5.7), which takes a Handshake packet.
#[verifier::spinoff_prover]
proof fn lemma_dg_shook(g: Dg, k: int, q: SpecQuicServer)
    requires
        g.unit_runs(),
        g.n0 <= k < g.log.len(),
        g.log[k] matches TlsCall::Got { p, .. } && p.kind is OneRtt,
        g.log.take(g.n0 as int) == q.log,
        !quictls::api_spec::qs_gone::hs_got(q.log),
    ensures
        shook(g.log, g.n0 as int, k - g.n0),
{
    hide(tls::server::spec_on_crypto);
    let a = g.log.take(k);
    assert(acts_ok(g.cfg.chains, g.l.tp, g.log)) by {
        reveal(Dg::unit_runs);
    }
    assert(may_follow(g.cfg.chains, g.l.tp, a, g.log[k])) by {
        reveal(acts_ok);
    }
    assert(done_at(g.cfg.chains, g.l.tp, a)) by {
        reveal(got_ok);
        reveal(may_take);
    }
    lemma_done_got(g.cfg.chains, g.l.tp, g.log, k);
    reveal(was_got);
    let pn = choose|pn: u64| #[trigger] was_got(a, PacketKind::Handshake, pn);
    let v = choose|v: int| 0 <= v < a.len() && got_is(#[trigger] a[v], PacketKind::Handshake, pn);
    assert(a[v] == g.log[v]);
    if v < g.n0 {
        assert(q.log[v] == g.log[v]);
        assert(got_is(q.log[v], PacketKind::Handshake, pn));
        assert(was_got(q.log, PacketKind::Handshake, pn));
    }
    assert(g.log[g.n0 + (v - g.n0)] == g.log[v]);
}

/// The packets of a delivered datagram are `all_held` of the road hypothesis and of no answer lost (`paths_unit::roads_kept`,
/// `answers_kept`).
#[verifier::spinoff_prover]
pub proof fn lemma_dg_held(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i).0, ls),
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        dg_case(run, units, i, c),
        ({
            let j = led_of(run, units, i).0.who[c];
            view_all(h, cfg, ls[j], whole_of(run, units, i)[j], run[i].slots[c].q.h3s.conn.ld.now_state(), run[i].slots[c].addrs)
        }),
        roads_kept(dg_of(cfg, ls, run, units, h, i, c)),
        lasting_new(h, cfg, ls, run, units, i, c),
        pg_queue(h, run, units, i, c),
    ensures
        dg_of(cfg, ls, run, units, h, i, c).all_held(),
{
    hide(server_ok_run);
    lemma_dg_of(h, cfg, ls, run, units, i, c);
    let g = dg_of(cfg, ls, run, units, h, i, c);
    let (old, u) = (run[i], units[i]);
    lemma_dg_opened(h, cfg, run, units, i, c);
    lemma_view_near(h, cfg, run, units, i, c);
    let w = led_of(run, units, i).0;
    let j = w.who[c];
    let b = whole_of(run, units, i)[j];
    if new_case(run, units, i, c) {
        lemma_split_tables(h, cfg, ls[j], old, u, run[i + 1], c, b, g);
    }
    assert(g.b == b && g.hs == old.slots[c].q.h3s.conn.hs.hs_path && g.n0 == old.slots[c].q.log.len());
    assert(!new_case(run, units, i, c) ==> g.m == old.slots[c].addrs);
    lemma_dg_no_drop(h, cfg, run, units, i, c);
    assert(g.log.take(g.n0 as int) == old.slots[c].q.log) by {
        if u is Pump {
            crate::paths_pumped::lemma_pg_prefix(h, cfg, run, units, i, c);
        } else {
            lemma_dg_log(h, cfg, run, units, i, c);
        }
    }
    let q = old.slots[c].q;
    if quictls::api_spec::qs_gone::hs_got(q.log) {
        assert(crate::dropped::slot_sound(q)) by {
            if u is Datagram {
                lemma_at_unit(h, cfg, run, units, i);
                reveal(crate::dropped::slots_sound);
            }
        }
        lemma_not_failed(h, cfg, run, units, i, c);
        lemma_slot_hs(q);
        lemma_view_agree(h, cfg, run, units, i, c);
    } else {
        assert forall|k: int| g.n0 <= k < g.log.len() && ((#[trigger] g.log[k]) matches TlsCall::Got { p, .. } && p.kind is OneRtt) implies shook(g.log, g.n0 as int, k - g.n0) by {
            lemma_dg_shook(g, k, q);
        }
    }
    if new_case(run, units, i, c) {
        lemma_dg_new_agree(h, cfg, ls, run, units, i, c);
    }
    assert(g.state(g.n0 as int).1.wf());
    lemma_all_held(g);
}

/// The connection of a delivered datagram was open before the unit (apart for the rlimit).
proof fn lemma_dg_opened(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        dg_case(run, units, i, c),
    ensures
        run[i].slots.contains_key(c),
        open_slot(run[i], c),
{
    hide(server_ok_run);
    let (old, u) = (run[i], units[i]);
    if u is Pump {
        lemma_unit_at(h, cfg, run, units, i);
        assert(unit_ok(old, u, run[i + 1])) by {
            reveal(unit_at);
        }
        lemma_pumped_is(old, u, run[i + 1]);
        assert(crate::exact::pumped(old, u, run[i + 1]).0 == c) by {
            reveal(hears);
        }
    } else {
        lemma_heard_slot(old, u, run[i + 1], c);
    }
    assert(open_slot(old, c)) by {
        reveal(open_slot);
    }
}

/// The table at the split of a datagram on a new path agrees with the acts before it as the old one did: nobody had validated the
/// address it came from (`paths_valid::lemma_paths_same`).
#[verifier::spinoff_prover]
proof fn lemma_dg_new_agree(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        new_case(run, units, i, c),
        open_slot(run[i], c),
        split_facts(h, cfg, ls[led_of(run, units, i).0.who[c]], run[i], units[i], run[i + 1], c, whole_of(run, units, i)[led_of(run, units, i).0.who[c]],
            dg_of(cfg, ls, run, units, h, i, c)),
    ensures
        ({
            let g = dg_of(cfg, ls, run, units, h, i, c);
            let (s, b) = (run[i].slots[c], whole_of(run, units, i)[led_of(run, units, i).0.who[c]]);
            let (p, hs) = (s.q.h3s.conn.paths.paths, s.q.h3s.conn.hs.hs_path);
            &&& near_agree(h, b, p, hs, s.addrs) ==> near_agree(g.h, g.b, g.state(g.n0 as int).1, g.hs, g.m)
            &&& frame_agree(h, b, p, hs, s.addrs) ==> frame_agree(g.h, g.b, g.state(g.n0 as int).1, g.hs, g.m)
        }),
{
    hide(server_ok_run);
    let g = dg_of(cfg, ls, run, units, h, i, c);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let j = led_of(run, units, i).0.who[c];
    let b = whole_of(run, units, i)[j];
    lemma_split_tables(h, cfg, ls[j], old, u, new, c, b, g);
    let (p, hs) = (old.slots[c].q.h3s.conn.paths.paths, old.slots[c].q.h3s.conn.hs.hs_path);
    let q = g.state(g.n0 as int).1;
    let path = dg_path(old, u, new, c);
    let from = u->Datagram_from;
    lemma_open_any(h, cfg, run, units, i, c);
    lemma_heard_slot(old, u, new, c);
    assert(run.len() == units.len() + 1) by {
        reveal(server_ok_run);
    }
    lemma_slot_apart(h, cfg, run, units, i, c);
    lemma_slot_inv(h, cfg, run, units, i, c);
    assert(p.has(hs)) by {
        reveal(quic::api::conn::conn_inv);
    }
    assert(path_of(old.slots[c], from, path, new.slots[c])) by {
        assert(delivered(old, c, u->Datagram_d, from, u->Datagram_now, u->Datagram_rnd, new)) by {
            reveal(hears);
        }
        lemma_dg_on(old, u, new, c);
    }
    assert(!validated(h, b, from)) by {
        assert(!old.slots[c].addrs.contains_value(from));
        lemma_paths_same(h, cfg, run, units, i, c);
    }
    lemma_new_agree(h, b, old.slots[c].q.h3s.conn.ld, g.c, p, q, hs, path, old.slots[c].addrs, from);
}

/// No life's acts forget a path.
#[verifier::spinoff_prover]
proof fn lemma_dg_no_drop(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
    ensures
        no_drop(whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
{
    hide(server_ok_run);
    hide(led_of);
    hide(whole_of);
    let (w, fs) = (led_of(run, units, i).0, whole_of(run, units, i));
    let j = w.who[c];
    lemma_dg_lived(h, cfg, run, units, i, c);
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    lemma_wholes_upto(h, cfg, run, units, i, i);
    assert(strip(fs[j]) == strip(w.ls[j].acts)) by {
        reveal(wholes);
    }
    crate::paths_load::lemma_no_drop(fs[j], w.ls[j].acts);
}

#[verifier::spinoff_prover]
proof fn lemma_dg_lived(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
    ensures
        0 <= led_of(run, units, i).0.who[c] < led_of(run, units, i).0.ls.len(),
        no_drop(led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts),
{
    hide(server_ok_run);
    let w = led_of(run, units, i).0;
    if i == 0 {
        assert(w.who =~= Map::<ConnId, int>::empty()) by {
            reveal_with_fuel(led_of, 1);
        }
    }
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    lemma_amps_upto(h, cfg, run, units, i);
    assert(slot_amp(h, run[i], w, c)) by {
        reveal(amps_told);
    }
    assert(no_drop(w.ls[w.who[c]].acts)) by {
        reveal(crate::amps::amp_told);
    }
    lemma_unit_at(h, cfg, run, units, i - 1);
    assert(world_ok(run[i], w)) by {
        reveal(unit_at);
    }
    assert(0 <= w.who[c] < w.ls.len()) by {
        reveal(world_ok);
    }
}

/// The log only went on.
#[verifier::spinoff_prover]
proof fn lemma_dg_log(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Datagram,
        hears(run[i], units[i], run[i + 1], c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        run[i + 1].slots[c].q.log.len() >= run[i].slots[c].q.log.len(),
        run[i + 1].slots[c].q.log.take(run[i].slots[c].q.log.len() as int) == run[i].slots[c].q.log,
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    assert(delivered(old, c, d, from, now, rnd, new)) by {
        reveal(hears);
    }
    let path = dg_path(old, u, new, c);
    lemma_dg_on(old, u, new, c);
    let ev = choose|ev: Seq<AppEvent>| path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
    lemma_receive_rx(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
    lemma_ran_receive(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
    assert(log_ext(old.slots[c].q.log, new.slots[c].q.log));
    reveal(log_ext);
}

/// The unit's life had acts, and of the entries its datagram added to the log only the last can be a 1-RTT packet
/// (`quictls::pkts_run::lemma_receive_short`).
#[verifier::spinoff_prover]
pub proof fn lemma_dg_short(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        units[i] is Datagram,
        hears(run[i], units[i], run[i + 1], c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        short_at_end(run[i + 1].slots[c].q.log, run[i].slots[c].q.log.len() as int),
        whole_of(run, units, i)[led_of(run, units, i).0.who[c]].len() > 0,
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    assert(delivered(old, c, d, from, now, rnd, new)) by {
        reveal(hears);
    }
    let path = dg_path(old, u, new, c);
    lemma_dg_on(old, u, new, c);
    let ev = choose|ev: Seq<AppEvent>| path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
    lemma_receive_rx(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
    lemma_ran_receive(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
    assert(log_ext(old.slots[c].q.log, new.slots[c].q.log));
    crate::client_reset::lemma_view_told(h, cfg, run, units, i, c);
    assert(pkts_told(old.slots[c].q)) by {
        reveal(crate::client_reset::life_like);
    }
    quictls::pkts_run::lemma_receive_short(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
    lemma_whole_begun(h, cfg, run, units, i, c);
}

/// ... and of the pump of a kept one.
#[verifier::spinoff_prover]
pub proof fn lemma_pg_short(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        units[i] is Pump,
        hears(run[i], units[i], run[i + 1], c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        short_at_end(run[i + 1].slots[c].q.log, run[i].slots[c].q.log.len() as int),
        whole_of(run, units, i)[led_of(run, units, i).0.who[c]].len() > 0,
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (now, rnd) = (u->Pump_now, u->Pump_rnd);
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    crate::home_unit::lemma_pumped_is(old, u, new);
    let (e, ev, prog) = crate::exact::pumped(old, u, new);
    assert(e == c) by {
        reveal(hears);
    }
    let _ = quictls::qsg::rans::lemma_ran_pump(old.slots[c].q, now, rnd, new.slots[c].q, ev, prog);
    assert(log_ext(old.slots[c].q.log, new.slots[c].q.log));
    crate::client_reset::lemma_view_told(h, cfg, run, units, i, c);
    assert(pkts_told(old.slots[c].q)) by {
        reveal(crate::client_reset::life_like);
    }
    quictls::pkts_run::lemma_pump_short(old.slots[c].q, now, rnd, new.slots[c].q, ev, prog);
    lemma_whole_begun(h, cfg, run, units, i, c);
}

/// A connection the slot holds has acted before unit `i`.
#[verifier::spinoff_prover]
proof fn lemma_whole_begun(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
    ensures
        whole_of(run, units, i)[led_of(run, units, i).0.who[c]].len() > 0,
{
    hide(server_ok_run);
    let old = run[i];
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    let (w, fs) = (led_of(run, units, i).0, whole_of(run, units, i));
    let j = w.who[c];
    lemma_unit_at(h, cfg, run, units, i);
    crate::woven::lemma_wholes_upto(h, cfg, run, units, i, i);
    assert(world_ok(old, w)) by {
        reveal(unit_at);
    }
    crate::fits_run::lemma_begun(h, old, w, c);
    assert(starts(w.ls[j].acts)) by {
        assert(crate::lives::ticks_ok(old.hist, w.ls[j]));
    }
    assert(fs[j].len() > 0) by {
        reveal(wholes);
        crate::strip::lemma_strip_len(w.ls[j].acts);
        crate::strip::lemma_strip_len(fs[j]);
    }
}

/// The history at view `i` is where the history was.
#[verifier::spinoff_prover]
pub proof fn lemma_at_hist(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        run[i].hist.is_prefix_of(h),
{
    hide(server_ok_run);
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    lemma_hist_at(h, cfg, run, units, i + 1);
    let (e, f) = (run[i].hist, run[i + 1].hist);
    assert(h.take(e.len() as int) =~= f.take(e.len() as int));
}

/// Acts with no mark after those that took every step stand as they are.
proof fn lemma_weave_said(r: LdRun, m: Map<PathId, Addr>, o: int, b: Seq<Act>, xs: Seq<Act>, ss: Seq<Act>, n: int)
    requires
        0 <= n <= xs.len(),
    ensures
        marks_in(xs + ss, false, n) == marks_in(xs, false, n),
        weave(r, m, false, o, b, xs + ss, n) == weave(r, m, false, o, b, xs, n),
    decreases n,
{
    if n > 0 {
        lemma_weave_said(r, m, o, b, xs, ss, n - 1);
        assert((xs + ss)[n - 1] == xs[n - 1]);
    }
}

/// ... each in its turn.
#[verifier::spinoff_prover]
proof fn lemma_weave_tail(r: LdRun, m: Map<PathId, Addr>, o: int, b: Seq<Act>, xs: Seq<Act>, ss: Seq<Act>, v: int)
    requires
        forall|n: int| 0 <= n < ss.len() ==> crate::h3_told::is_said(#[trigger] ss[n]),
        0 <= v <= ss.len(),
        stop(r, false, o, xs, xs.len() as int) == r.steps.len(),
        weave(r, m, false, o, b, xs, xs.len() as int).len() > 0,
    ensures
        marks_in(xs + ss, false, xs.len() + v) == marks_in(xs, false, xs.len() as int),
        weave(r, m, false, o, b, xs + ss, xs.len() + v) == weave(r, m, false, o, b, xs, xs.len() as int) + ss.take(v),
    decreases v,
{
    let (n, len) = (xs.len() as int, r.steps.len() as int);
    let w = weave(r, m, false, o, b, xs, n);
    if v == 0 {
        lemma_weave_said(r, m, o, b, xs, ss, n);
        assert(w + ss.take(0) =~= w);
    } else {
        lemma_weave_tail(r, m, o, b, xs, ss, v - 1);
        let x = ss[v - 1];
        assert((xs + ss)[n + v - 1] == x);
        assert(crate::h3_told::is_said(x));
        assert(marks_of(x, false) == 0);
        assert(marks_in(xs + ss, false, n + v) == marks_in(xs, false, n));
        assert(stop(r, false, o, xs + ss, n + v - 1) == len);
        assert(stop(r, false, o, xs + ss, n + v) == len);
        assert(run_acts(r, m, len, len) =~= Seq::<Act>::empty());
        let p = w + ss.take(v - 1);
        assert(put(p, x) == p.push(x));
        assert(p.push(x) =~= w + ss.take(v));
        assert(p.push(x) + Seq::<Act>::empty() =~= p.push(x));
    }
}

/// So the whole of them is what was woven, and they.
proof fn lemma_woven_said(r: LdRun, m: Map<PathId, Addr>, o: int, b: Seq<Act>, xs: Seq<Act>, ss: Seq<Act>)
    requires
        forall|n: int| 0 <= n < ss.len() ==> crate::h3_told::is_said(#[trigger] ss[n]),
        stop(r, false, o, xs, xs.len() as int) == r.steps.len(),
        woven(r, m, false, o, b, xs).len() > 0,
    ensures
        woven(r, m, false, o, b, xs + ss) == woven(r, m, false, o, b, xs) + ss,
{
    let (n, len, v) = (xs.len() as int, r.steps.len() as int, ss.len() as int);
    let w = weave(r, m, false, o, b, xs, n);
    assert(run_acts(r, m, len, len) =~= Seq::<Act>::empty());
    assert(w + Seq::<Act>::empty() =~= w);
    assert(woven(r, m, false, o, b, xs) == w);
    lemma_weave_tail(r, m, o, b, xs, ss, v);
    assert(ss.take(v) =~= ss);
    assert((xs + ss).len() == n + v);
    let y = w + ss;
    assert(y + Seq::<Act>::empty() =~= y);
}

/// The datagram's unit keeps what the views say (RFC 9002 §5, §6, A.7): from `view_all` of the view before and `all_held`, `view_all` of the acts
/// that it wove. The unit's acts are those, with the path act where the connection is not where they say (`fits_run::roaded`).
#[verifier::spinoff_prover]
pub proof fn lemma_dg_next(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId) -> (a: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i).0, ls),
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        dg_case(run, units, i, c),
        ({
            let j = led_of(run, units, i).0.who[c];
            view_all(h, cfg, ls[j], whole_of(run, units, i)[j], run[i].slots[c].q.h3s.conn.ld.now_state(), run[i].slots[c].addrs)
        }),
        dg_of(cfg, ls, run, units, h, i, c).all_held(),
        lasting_new(h, cfg, ls, run, units, i, c),
        pg_queue(h, run, units, i, c),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            let (r, m) = (run[i + 1].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].addrs);
            let n = whole_of(run, units, i)[j].len() as int;
            &&& w2.who.contains_key(c) && w2.who[c] == j
            &&& whole_of(run, units, i + 1)[j] == crate::fits_run::roaded(run[i], run[i + 1], c, a, n)
            &&& view_all(h, cfg, ls[j], a, r.now_state(), m)
            &&& ledger(h, a, r, r.steps.len() as int, m)
            &&& queued(h, whole_of(run, units, i)[j], run[i].slots[c].q.h3s.conn.ld.now_state(), run[i].slots[c].addrs) ==> queued(h, a, r.now_state(), m)
            &&& done(h, cfg, ls[j], whole_of(run, units, i)[j]) ==> done(h, cfg, ls[j], a)
        }),
{
    hide(server_ok_run);
    lemma_dg_of(h, cfg, ls, run, units, i, c);
    reveal(opens_done);
    let g = dg_of(cfg, ls, run, units, h, i, c);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let ss = choose|ss: Seq<Act>| (forall|v: int| 0 <= v < ss.len() ==> crate::h3_told::is_said(#[trigger] ss[v]))
        && whole_of(run, units, i + 1)[j] == crate::fits_run::roaded(run[i], run[i + 1], c, woven(g.r, g.m, false, g.o, g.b, #[trigger] (g.all() + ss)), g.b.len() as int);
    lemma_dg_said(g, ss);
    lemma_dg_at_c(g);
    if units[i] is Pump {
        lemma_pg_queued(h, cfg, ls, run, units, i, c);
        assert(g == pg_of(cfg, ls, run, units, h, i, c));
    }
    let a = woven(g.r, g.m, false, g.o, g.b, g.all() + ss);
    assert(whole_of(run, units, i + 1)[j] == crate::fits_run::roaded(run[i], run[i + 1], c, a, g.b.len() as int));
    a
}

proof fn lemma_dg_at_c(g: Dg)
    requires
        g.unit_runs(),
    ensures
        g.r.at(g.c.steps.len() as int) == g.c.now_state(),
{
    assert(g.r.grew(g.c) && ld_ok(g.r)) by {
        reveal(Dg::unit_runs);
    }
    quic::api_spec::ld_run::lemma_grew_refl(g.c);
    quic::api_spec::ld_after::lemma_before(g.c, g.c, g.r);
}

/// A delivered datagram's entries begin with the life's acts.
proof fn lemma_dg_heard_first(g: Dg)
    requires
        g.c.steps.len() == g.o,
    ensures
        g.opening() == g.b,
{
    assert(run_acts(g.r, g.m, g.o, g.o) =~= Seq::<Act>::empty());
    assert(g.opening() =~= g.b);
}

/// `lemma_dg_views`, with the said acts after the entries'.
#[verifier::spinoff_prover]
proof fn lemma_dg_said(g: Dg, ss: Seq<Act>)
    requires
        g.unit_runs(),
        g.begun(),
        g.all_held(),
        forall|n: int| 0 <= n < ss.len() ==> crate::h3_told::is_said(#[trigger] ss[n]),
    ensures
        ({
            let a = woven(g.r, g.m, false, g.o, g.b, g.all() + ss);
            &&& view_all(g.h, g.cfg, g.l, a, g.r.now_state(), g.m)
            &&& ledger(g.h, a, g.r, g.r.steps.len() as int, g.m)
            &&& queued(g.h, g.opening(), g.r.at(g.c.steps.len() as int), g.m) ==> queued(g.h, a, g.r.now_state(), g.m)
            &&& done(g.h, g.cfg, g.l, g.opening()) ==> done(g.h, g.cfg, g.l, a)
        }),
{
    hide(tls::server::spec_on_crypto);
    lemma_dg_views(g);
    let a = woven(g.r, g.m, false, g.o, g.b, g.all());
    lemma_woven_said(g.r, g.m, g.o, g.b, g.all(), ss);
    assert forall|n: int| 0 <= n < ss.len() implies flat_act(#[trigger] ss[n]) by {
        assert(crate::h3_told::is_said(ss[n]));
    }
    lemma_push_flats(g.h, g.cfg, g.l, a, ss, g.r.now_state(), g.r, g.r.steps.len() as int, g.m);
}

/// What the run says of view `i` and unit `i`.
#[verifier::spinoff_prover]
pub proof fn lemma_at_unit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        unit_ok(run[i], units[i], run[i + 1]) && unit_turn(run[i], units[i]),
        world_ok(run[i], led_of(run, units, i).0) && recs_told(run[i], led_of(run, units, i).0),
        world_ok(run[i + 1], led_of(run, units, i + 1).0),
{
    hide(server_ok_run);
    hide(led_of);
    hide(unit_ok);
    hide(unit_turn);
    hide(world_ok);
    hide(recs_told);
    lemma_unit_at(h, cfg, run, units, i);
    reveal(unit_at);
}

/// The lives after unit `i` are those that it leads to.
#[verifier::spinoff_prover]
pub proof fn lemma_at_acts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        acts_as(led_of(run, units, i + 1).0, acts_next(run[i], units[i], run[i + 1], led_of(run, units, i).0)),
{
    hide(server_ok_run);
    lemma_unit_at(h, cfg, run, units, i);
    assert(led_of(run, units, i + 1) == led_next(run[i], units[i], run[i + 1], place_of(run, units, i), led_of(run, units, i)));
    reveal(led_next);
}

/// Nothing that the unit sent is missing before it: it sent nothing.
pub proof fn lemma_begun_ledger(h: Seq<Ev>, e: LdRun, r: LdRun, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>)
    requires
        starts_at(h, r, false, e.steps.len() as int, b, xs, m),
        r.grew(e),
        sents(e.steps).len() == flights(h, b).len(),
    ensures
        all_judged(h, b),
        agrees(b, r, e.steps.len() as int),
        tied(sents(r.steps), flights(h, b), m),
        sents(r.steps.take(e.steps.len() as int)) == sents(r.steps),
        ld_ok(r),
        ledger(h, b, r, e.steps.len() as int, m),
{
    reveal(starts_at);
    let n = r.steps.len() as int;
    let o = e.steps.len() as int;
    assert(flights(h, b) + flights(h, xs) =~= flights(h, b));
    assert(sents(r.steps).len() == flights(h, b).len()) by {
        reveal(tied);
    }
    assert(r.steps.take(o) =~= e.steps) by {
        reveal(LdRun::grew);
    }
    lemma_sents_grow(r.steps, o, n);
    assert(r.steps.take(n) =~= r.steps);
    assert(sents(e.steps) =~= sents(r.steps)) by {
        let c = sents(e.steps);
        assert(c.take(c.len() as int) =~= c);
        assert(sents(r.steps).take(c.len() as int) =~= sents(r.steps));
    }
}

} // verus!
