//! A datagram delivered to a slot that was there, of a connection that may have several paths (row mm-rec-paths,
//! docs/areas/cl-recpaths.md): what `paths_unit::lemma_dg_views` asks of the history, the table, the log and of what holds where the
//! entries begin (`Dg::runs`, `Dg::begun`), from the run. Of the packets themselves it asks `Dg::all_held`.
#![allow(unused_imports)]
use vstd::prelude::*;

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
use quic::api_spec::ld_after::lemma_step_at;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::{homed, lemma_homed};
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
use quictls::qsg::rans::{lemma_ran_receive, lemma_read_receive, ran, read_on};
use quictls::glue::TlsCall;

verus! {

/// The history, the table and the log of a unit that slot `c` of `old` hears, its life's acts `b` before it, `n` of them written.
pub open spec fn dg_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, new: SpecServer, c: ConnId, b: Seq<Act>, n: nat) -> Dg {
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
    }
}

/// ... of the unit `i` of a run.
pub open spec fn dg_of(cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, h: Seq<Ev>, i: int, c: ConnId) -> Dg {
    let w = led_of(run, units, i).0;
    let j = w.who[c];
    dg_at(h, cfg, ls[j], run[i], run[i + 1], c, whole_of(run, units, i)[j], w.ls[j].acts.len())
}

/// `dg_at` has its call's facts, and begins (RFC 9002 §6).
#[verifier::spinoff_prover]
proof fn lemma_dg_half(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, b: Seq<Act>, n: nat)
    requires
        unit_turn(old, u),
        old.hist.is_prefix_of(h),
        old.hist.len() > 0 && old.hist[0] is Start,
        u is Datagram,
        hears(old, u, new, c),
        old.slots[c].q.v_conn_spec().v_live(PacketKind::OneRtt) || one_slot(old, new, c),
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
            let g = dg_at(h, cfg, l, old, new, c, b, n);
            &&& g.runs()
            &&& g.begun()
            &&& log_ran(g.c, g.r, g.log, g.n0, g.now)
        }),
{
    lemma_dg_call(h, cfg, old, u, new, c);
    let g = dg_at(h, cfg, l, old, new, c, b, n);
    lemma_runs_make(g);
    assert(g.time() == clamped(g.now, g.c.now_state().clock));
    lemma_begun_make(g);
}

/// The connection's loss recovery has, after the unit, only the estimator of the path it was on before it: it never had another.
pub open spec fn one_slot(old: SpecServer, new: SpecServer, c: ConnId) -> bool {
    homed(new.slots[c].q.h3s.conn.ld, path_slot(old.slots[c].q.h3s.conn.paths.paths.active_spec()))
}

/// Every loss pass of such a history is by its one path's time threshold (RFC 9002 §6.1.2): there is no other.
#[verifier::spinoff_prover]
proof fn lemma_homed_on(e: LdRun, r: LdRun, w: PathId)
    requires
        homed(r, w),
        ld_ok(r),
    ensures
        ld_on(e, r, w),
{
    assert forall|x: int| e.steps.len() <= x < r.steps.len() implies quic::api_spec::ld_heard::act_on((#[trigger] r.steps[x]).act, w) by {
        lemma_homed(r, w, x);
        lemma_step_at(r, x);
        assert(r.at(x).v.rtt.dom() == set![w]);
        match r.steps[x].act {
            quic::api_spec::ld_run::LdAct::Lost { q, .. } => {
                assert(r.at(x).v.rtt.dom().contains(q));
            },
            quic::api_spec::ld_run::LdAct::LossTime { q, .. } => {
                assert(r.at(x).v.rtt.dom().contains(q));
            },
            _ => {},
        }
    }
}

/// Unit `i` delivers a datagram to the slot `c`, whose connection has its 1-RTT keys (RFC 9001 §4.1.4) or has had one path only, on a path
/// it has: none starts, and the table stays.
pub open spec fn dg_case(run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId) -> bool {
    let (old, new) = (run[i], run[i + 1]);
    &&& units[i] is Datagram
    &&& hears(old, units[i], new, c)
    &&& old.slots[c].q.v_conn_spec().v_live(PacketKind::OneRtt) || one_slot(old, new, c)
    &&& new.slots[c].addrs == old.slots[c].addrs
    &&& no_path(old.slots[c].q.h3s.conn.ld, new.slots[c].q.h3s.conn.ld)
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
proof fn lemma_counted_elic(h: Seq<Ev>, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>)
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

/// What the call that took the datagram says of the connection's history and log (RFC 9002 §6.1.2).
#[verifier::spinoff_prover]
proof fn lemma_dg_call(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_turn(old, u),
        old.hist.is_prefix_of(h),
        old.hist.len() > 0 && old.hist[0] is Start,
        u is Datagram,
        hears(old, u, new, c),
        old.slots[c].q.v_conn_spec().v_live(PacketKind::OneRtt) || one_slot(old, new, c),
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
        }),
{
    hide(tls::server::spec_on_crypto);
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    let t = old.last_now;
    assert(delivered(old, c, d, from, now, rnd, new) && now == t) by {
        reveal(hears);
    }
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let (path, ev) = choose|path: PathId, ev: Seq<quic::h3s_event::AppEvent>|
        path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] quictls::api_spec::qs_step::receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
    lemma_receive_rx(p, d, path, now, rnd, q, ev);
    lemma_ran_receive(p, d, path, now, rnd, q, ev);
    if p.v_conn_spec().v_live(PacketKind::OneRtt) {
        lemma_read_receive(p, d, path, now, rnd, q, ev);
    } else {
        quictls::api_spec::qs_ran::lemma_ran_grew(p.h3s.conn.ld, q.h3s.conn.ld, q.log, p.log.len(), clamped(now, p.h3s.conn.now));
        lemma_homed_on(p.h3s.conn.ld, q.h3s.conn.ld, path_slot(p.h3s.conn.paths.paths.active_spec()));
    }
    lemma_drew_in(h, old, u, rnd);
    assert(clamped(t, p.h3s.conn.now) == t);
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

/// `Dg::runs` from its parts.
proof fn lemma_runs_make(g: Dg)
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
    ensures
        g.runs(),
{
    reveal(Dg::runs);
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
    assert(g.first() =~= g.b);
    reveal(Dg::begun);
}

/// The time of the life's acts is the server's.
#[verifier::spinoff_prover]
proof fn lemma_time_view(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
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
proof fn lemma_say_view(h: Seq<Ev>, cfg: SpecConfig, l: Life, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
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
proof fn lemma_rec_clock(s: SpecServer, w: World, c: ConnId)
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
proof fn lemma_sent_view(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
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
proof fn lemma_apart_view(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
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
proof fn lemma_dg_who(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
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
proof fn lemma_dg_keys(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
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
    ensures
        dg_of(cfg, ls, run, units, h, i, c).runs(),
        dg_of(cfg, ls, run, units, h, i, c).begun(),
        ({
            let g = dg_of(cfg, ls, run, units, h, i, c);
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            &&& log_ran(g.c, g.r, g.log, g.n0, g.now)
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
    lemma_counted_elic(h, b, r, m);
    lemma_dg_keys(h, cfg, ls, run, units, i + 1, c);
    lemma_dg_half(h, cfg, ls[j], old, u, new, c, b, w.ls[j].acts.len());
    let g = dg_of(cfg, ls, run, units, h, i, c);
    assert(g == dg_at(h, cfg, ls[j], old, new, c, b, w.ls[j].acts.len()));
    let ss = lemma_more_heard(old, u, new, w, w2, c);
    assert(xs == g.all() + ss);
}

/// The history at view `i` is where the history was.
#[verifier::spinoff_prover]
proof fn lemma_at_hist(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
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
        }),
{
    hide(server_ok_run);
    lemma_dg_of(h, cfg, ls, run, units, i, c);
    let g = dg_of(cfg, ls, run, units, h, i, c);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let ss = choose|ss: Seq<Act>| (forall|v: int| 0 <= v < ss.len() ==> crate::h3_told::is_said(#[trigger] ss[v]))
        && whole_of(run, units, i + 1)[j] == crate::fits_run::roaded(run[i], run[i + 1], c, woven(g.r, g.m, false, g.o, g.b, #[trigger] (g.all() + ss)), g.b.len() as int);
    lemma_dg_said(g, ss);
    let a = woven(g.r, g.m, false, g.o, g.b, g.all() + ss);
    assert(whole_of(run, units, i + 1)[j] == crate::fits_run::roaded(run[i], run[i + 1], c, a, g.b.len() as int));
    a
}

/// `lemma_dg_views`, with the said acts after the entries'.
#[verifier::spinoff_prover]
proof fn lemma_dg_said(g: Dg, ss: Seq<Act>)
    requires
        g.runs(),
        g.begun(),
        g.all_held(),
        log_ran(g.c, g.r, g.log, g.n0, g.now),
        forall|n: int| 0 <= n < ss.len() ==> crate::h3_told::is_said(#[trigger] ss[n]),
    ensures
        ({
            let a = woven(g.r, g.m, false, g.o, g.b, g.all() + ss);
            &&& view_all(g.h, g.cfg, g.l, a, g.r.now_state(), g.m)
            &&& ledger(g.h, a, g.r, g.r.steps.len() as int, g.m)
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
proof fn lemma_at_acts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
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
proof fn lemma_begun_ledger(h: Seq<Ev>, e: LdRun, r: LdRun, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>)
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
