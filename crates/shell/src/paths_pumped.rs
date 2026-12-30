//! The pump of the one datagram a connection kept, on a path the slot has (row mm-rec-paths, docs/areas/cl-recpaths.md): recovery takes
//! its own step, then the datagram's packets are entered as a delivered one's are, so it is a `paths_unit::Dg` that begins after that step.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::home_rtt::lemma_drew_in;
use crate::home_unit::{hears, lemma_pumped_is};
use crate::master::*;
use crate::paths_heard::chain_of;
use crate::theorem::*;
use crate::amps::{amps_told, no_drop};
use crate::home_rtt::{lemma_cfg_upto, lemma_seen_at, tps_as};
use crate::home_unit::{acts_as, lemma_more_heard};
use crate::judged_run::*;
use crate::master::*;
use crate::paths_carry::lemma_ledger_at;
use crate::paths_heard::{lemma_apart_view, lemma_at_acts, lemma_at_unit, lemma_at_hist, lemma_counted_elic, lemma_dg_keys, lemma_dg_who, lemma_rec_clock, lemma_say_view, lemma_sent_view, lemma_time_view};
use crate::paths_q_ack::queued;
use crate::paths_quiet::lemma_flying_view;
use crate::fits_run::lemma_open_any;
use crate::woven::{whole_of, wholes};
use crate::home_unit::seen_at;
use crate::judged_run::unit_at;
use crate::paths_walk::no_path;
use crate::decided::{agrees, all_judged};
use crate::home_ack::apart_all;
use quic::api_spec::ld_named::nameds;
use crate::judged_run::starts_at;
use crate::paths_heard::{lemma_begun_ledger, lemma_runs_make};
use crate::paths_packet::{ledger, view_all};
use crate::paths_q::queue_ok;
use crate::paths_q_quiet::lemma_quiet_run;
use crate::paths_quiet::{mild, quiet_from, still_shut};
use crate::paths_run::quiet_at;
use crate::paths_unit::lemma_ledger_agrees;
use crate::recs::{flights, tied};
use crate::woven::{persist_acts, run_acts, step_acts, stop, woven};
use quic::api_spec::conn_api::{SpecRecBatch, SpecRecovery};
use quic::api_spec::ld_run::{act_sent, ld_step, sents};
use crate::lives::*;
use crate::paths_unit::Dg;
use crate::home_unit::lemma_calm_hushed;
use quic::api_spec::ld_heard::{did_one, pumped};
use quic::api_spec::ld_path::{calm, lemma_calm_pumped, lemma_calm_refl};
use quic::api_spec::ld_run::LdAct;
use crate::exact::*;
use quic::route::ConnId;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
use quic::h3s_event::AppEvent;
use quic::api_spec::ld_run::{clamped, ld_ok};
use quic::api_spec::ld_run::LdRun;
use quic::api_spec::ld_heard::ld_on;
use quic::api_spec::evict::path_slot;
use quic::conn::conn_ld_pumped;
use quic::datagram::PathId;
use quic::payload::PacketKind;
use quic::api::recovery::sp;
use quic::path::Paths;
use quictls::api_spec::qs_acts::acts_ok;
use quictls::api_spec::qs_heard::{log_by, stashed};
use quictls::api_spec::qs_held::log_ext;
use quictls::api_spec::qs_ran::{lemma_moved_states, log_moved};
use quictls::api_spec::qs_step::pump_step;
use quictls::api_spec::qs_tls::{answers, lemma_answered_at, ran_ok, tls_fold};
use quictls::qsg::rans::{lemma_moved_pump, lemma_ran_pump};

verus! {

/// The path of the datagram that the slot keeps.
pub open spec fn kept_path(old: SpecServer, c: ConnId) -> PathId {
    old.slots[c].q.stash.unwrap().1
}

/// The connection `v` between recovery's own step of the pump and the entries of the kept datagram (`quictls::qsg::rans::lemma_moved_pump`).
pub open spec fn pump_mid_at(old: SpecServer, new: SpecServer, c: ConnId, v: SpecQuicServer) -> bool {
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    &&& v.log == p.log
    &&& conn_ld_pumped(p.h3s.conn, v.h3s.conn)
    &&& v.h3s.conn.paths.paths == p.h3s.conn.paths.paths
    &&& v.h3s.conn.hs.hs_path == p.h3s.conn.hs.hs_path
    &&& log_moved(v.h3s.conn.ld, q.h3s.conn.ld, v.h3s.conn.paths.paths, q.h3s.conn.paths.paths, q.log, p.log.len(), old.last_now, p.h3s.conn.hs.hs_path,
        kept_path(old, c))
    &&& q.h3s.conn.ld.grew(v.h3s.conn.ld)
    &&& ld_on(v.h3s.conn.ld, q.h3s.conn.ld, path_slot(p.h3s.conn.paths.paths.active_spec()))
}

pub open spec fn pump_mid_of(old: SpecServer, new: SpecServer, c: ConnId) -> SpecQuicServer {
    choose|v: SpecQuicServer| pump_mid_at(old, new, c, v)
}

/// The call's step between recovery's and the entries (`pump_mid_at`).
#[verifier::spinoff_prover]
proof fn lemma_pg_mid(old: SpecServer, new: SpecServer, c: ConnId, now: u64, rnd: SpecRand, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        pump_step(old.slots[c].q, now, rnd, new.slots[c].q, ev, prog),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        old.slots[c].q.h3s.conn.rs is Some,
        clamped(now, old.slots[c].q.h3s.conn.now) == old.last_now,
        old.slots[c].q.stash is Some,
    ensures
        pump_mid_at(old, new, c, pump_mid_of(old, new, c)),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let v = lemma_moved_pump(p, now, rnd, q, ev, prog, kept_path(old, c));
    assert(v.h3s.conn.paths.paths == p.h3s.conn.paths.paths && v.h3s.conn.hs.hs_path == p.h3s.conn.hs.hs_path && v.h3s.conn.rs is Some) by {
        reveal(conn_ld_pumped);
    }
    assert(pump_mid_at(old, new, c, v));
}

/// What the call did to the log.
#[verifier::spinoff_prover]
proof fn lemma_pg_log(p: SpecQuicServer, now: u64, rnd: SpecRand, q: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        pump_step(p, now, rnd, q, ev, prog),
        p.h3s.conn.v_phase_spec() is Open,
        q.h3s.conn.v_phase_spec() is Open,
    ensures
        q.log.len() >= p.log.len() && q.log.take(p.log.len() as int) == p.log,
        q.tls.cfg == p.tls.cfg && q.tls.tp == p.tls.tp,
        acts_ok(q.tls.cfg, q.tls.tp, q.log),
        forall|k: int| 0 <= k <= q.log.len() ==> tls_fold(q.tls.cfg, q.tls.tp, #[trigger] q.log.take(k)).1 == answers(q.log.take(k)),
        forall|k: int| p.log.len() <= k < q.log.len() && (#[trigger] q.log[k]) is Fed ==> q.log[k]->Fed_rand == rnd.tls,
{
    hide(tls::server::spec_on_crypto);
    let w = lemma_ran_pump(p, now, rnd, q, ev, prog);
    assert(log_ext(p.log, q.log));
    assert(q.log.take(p.log.len() as int) =~= p.log && p.log.len() <= q.log.len()) by {
        reveal(log_ext);
    }
    crate::heard_step::lemma_pump_rx(p, now, rnd, q, ev, prog);
    assert(q.tls.cfg == p.tls.cfg && q.tls.tp == p.tls.tp && acts_ok(q.tls.cfg, q.tls.tp, q.log) && ran_ok(q.log, q.tls) && log_by(p.log, q.log, stashed(p), rnd.tls)) by {
        reveal(crate::heard_step::rx_stepped);
    }
    assert forall|k: int| 0 <= k <= q.log.len() implies tls_fold(q.tls.cfg, q.tls.tp, #[trigger] q.log.take(k)).1 == answers(q.log.take(k)) by {
        lemma_answered_at(q.log, q.tls, k);
    }
    assert forall|k: int| p.log.len() <= k < q.log.len() && (#[trigger] q.log[k]) is Fed implies q.log[k]->Fed_rand == rnd.tls by {
        reveal(log_by);
    }
}

/// What the pump's call did, of the connection that keeps a datagram and stays open.
#[verifier::spinoff_prover]
pub proof fn lemma_pg_call(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_turn(old, u),
        unit_ok(old, u, new),
        old.hist.is_prefix_of(h),
        old.hist.len() > 0 && old.hist[0] is Start,
        u is Pump,
        hears(old, u, new, c),
        old.slots[c].q.stash is Some,
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        old.slots[c].q.h3s.conn.rs is Some,
        quic::api_spec::rec_at::rec_at(old.slots[c].q.h3s.conn, old.last_now),
    ensures
        ({
            let (p, q) = (old.slots[c].q, new.slots[c].q);
            &&& old.slots.contains_key(c) && new.slots.contains_key(c)
            &&& new.slots[c].addrs == old.slots[c].addrs
            &&& pump_mid_at(old, new, c, pump_mid_of(old, new, c))
            &&& q.log.len() >= p.log.len() && q.log.take(p.log.len() as int) == p.log
            &&& q.tls.cfg == p.tls.cfg && q.tls.tp == p.tls.tp
            &&& acts_ok(q.tls.cfg, q.tls.tp, q.log)
            &&& forall|k: int| 0 <= k <= q.log.len() ==> tls_fold(q.tls.cfg, q.tls.tp, #[trigger] q.log.take(k)).1 == answers(q.log.take(k))
            &&& forall|k: int| p.log.len() <= k < q.log.len() && (#[trigger] q.log[k]) is Fed ==> q.log[k]->Fed_rand == tls_rand(h, draw_ix(old.hist))
        }),
{
    hide(tls::server::spec_on_crypto);
    let (now, rnd) = (u->Pump_now, u->Pump_rnd);
    lemma_pumped_is(old, u, new);
    let (e, ev, prog) = crate::exact::pumped(old, u, new);
    assert(e == c) by {
        reveal(hears);
    }
    let p = old.slots[c].q;
    assert(clamped(now, p.h3s.conn.now) == old.last_now);
    lemma_pg_mid(old, new, c, now, rnd, ev, prog);
    lemma_pg_log(p, now, rnd, new.slots[c].q, ev, prog);
    lemma_drew_in(h, old, u, rnd);
}

/// The states that the entries passed through, from where recovery's own step left the connection.
pub open spec fn pg_states(old: SpecServer, new: SpecServer, c: ConnId) -> Seq<(LdRun, Paths)> {
    let (p, q, v) = (old.slots[c].q, new.slots[c].q, pump_mid_of(old, new, c).h3s.conn);
    choose|ts: Seq<(LdRun, Paths)>| chain_of(ts, v.ld, q.h3s.conn.ld, v.paths.paths, q.h3s.conn.paths.paths, q.log, p.log.len(), old.last_now, p.h3s.conn.hs.hs_path,
        kept_path(old, c))
}

/// The history, the table and the log of the pump of a kept datagram that came in at `h[at]`, its life's acts `b` before it, `n` of
/// them written.
pub open spec fn pg_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, new: SpecServer, c: ConnId, b: Seq<Act>, n: nat, at: int) -> Dg {
    Dg {
        h,
        cfg,
        l,
        r: new.slots[c].q.h3s.conn.ld,
        m: new.slots[c].addrs,
        o: old.slots[c].q.h3s.conn.ld.steps.len() as int,
        b,
        c: pump_mid_of(old, new, c).h3s.conn.ld,
        log: new.slots[c].q.log,
        n0: old.slots[c].q.log.len(),
        at,
        rd: draw_ix(old.hist),
        cnt: n,
        now: old.last_now,
        w: path_slot(old.slots[c].q.h3s.conn.paths.paths.active_spec()),
        ts: pg_states(old, new, c),
        hs: old.slots[c].q.h3s.conn.hs.hs_path,
        path: kept_path(old, c),
    }
}

/// Recovery's own step of the pump: at most the one step, which sends and names nothing.
#[verifier::spinoff_prover]
pub proof fn lemma_pg_step(old: SpecServer, new: SpecServer, c: ConnId)
    requires
        pump_mid_at(old, new, c, pump_mid_of(old, new, c)),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        ld_ok(new.slots[c].q.h3s.conn.ld),
    ensures
        ({
            let (e, x) = (old.slots[c].q.h3s.conn.ld, pump_mid_of(old, new, c).h3s.conn.ld);
            &&& calm(e, x)
            &&& x.grew(e)
            &&& ld_ok(x)
            &&& x.steps == e.steps || x.steps.len() == e.steps.len() + 1 && x.steps.drop_last() == e.steps && x.steps.last().act is Pump
        }),
{
    let v = pump_mid_of(old, new, c);
    let (e, x) = (old.slots[c].q.h3s.conn.ld, v.h3s.conn.ld);
    let mad = old.slots[c].q.h3s.conn.v_peer_mad_spec();
    assert(x == e || pumped(e, x, mad, false)) by {
        reveal(conn_ld_pumped);
    }
    if x == e {
        lemma_calm_refl(e);
    } else {
        lemma_calm_pumped(e, x, mad);
        let act = LdAct::Pump { mad, now: e.now_state().clock };
        assert(did_one(e, x, act));
        assert(x.steps.drop_last() =~= e.steps);
        quic::api_spec::ld_heard::lemma_heard_one_grew(e, x, act);
    }
    lemma_calm_hushed(e, x);
    quic::api_spec::ld_run::lemma_grew_refl(x);
    quic::api_spec::ld_after::lemma_before(x, x, new.slots[c].q.h3s.conn.ld);
}

/// Acts that only count packets for the controller, or find congestion persistent, send and hear nothing.
pub open spec fn counted_only(t: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < t.len() ==> (#[trigger] t[i]) is Counted || t[i] is Persist
}

proof fn lemma_persists(v: SpecRecovery, b: SpecRecBatch, mad: u64, addrs: Map<PathId, Addr>, n: int)
    ensures
        counted_only(persist_acts(v, b, mad, addrs, n)),
    decreases n,
{
    if n > 0 {
        lemma_persists(v, b, mad, addrs, n - 1);
    }
}

/// So the packets, TLS and the clock are as they were.
#[verifier::spinoff_prover]
proof fn lemma_pg_bare(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, t: Seq<Act>)
    requires
        counted_only(t),
        b.len() > 0,
    ensures
        pkts(h, b + t) == pkts(h, b),
        time_of(h, b + t) == time_of(h, b),
        tls(h, cfg, l, b + t) == tls(h, cfg, l, b),
    decreases t.len(),
{
    hide(tls::server::spec_on_crypto);
    if t.len() == 0 {
        assert(b + t =~= b);
    } else {
        let u = t.drop_last();
        assert(counted_only(u)) by {
            assert forall|i: int| 0 <= i < u.len() implies (#[trigger] u[i]) is Counted || u[i] is Persist by {
                assert(u[i] == t[i]);
            }
        }
        lemma_pg_bare(h, cfg, l, b, u);
        assert((b + t).drop_last() =~= b + u);
        assert((b + t).last() == t[t.len() - 1]);
        assert(pkts(h, b + t) =~= pkts(h, b + u));
    }
}

/// What recovery's own step decided: counts, and persistent congestion.
#[verifier::spinoff_prover]
proof fn lemma_pg_decided(e: LdRun, x: LdRun, r: LdRun, m: Map<PathId, Addr>)
    requires
        x.steps == e.steps || x.steps.len() == e.steps.len() + 1 && x.steps.drop_last() == e.steps && x.steps.last().act is Pump,
        x.grew(e),
        r.grew(x),
    ensures
        counted_only(run_acts(x, m, e.steps.len() as int, x.steps.len() as int)),
        run_acts(r, m, e.steps.len() as int, x.steps.len() as int) == run_acts(x, m, e.steps.len() as int, x.steps.len() as int),
{
    let (o, n) = (e.steps.len() as int, x.steps.len() as int);
    assert(run_acts(x, m, o, o) =~= Seq::<Act>::empty());
    assert(run_acts(r, m, o, o) =~= Seq::<Act>::empty());
    if x.steps != e.steps {
        assert(n == o + 1);
        assert(r.steps.take(n) =~= x.steps && n <= r.steps.len()) by {
            reveal(LdRun::grew);
        }
        assert(r.steps[o] == x.steps[o] && r.at(o) == x.at(o)) by {
            assert(r.steps.take(n)[o] == r.steps[o]);
            if o > 0 {
                assert(r.steps.take(n)[o - 1] == r.steps[o - 1]);
            }
            reveal(LdRun::grew);
        }
        let s = x.steps[o];
        assert(x.steps.last() == s);
        let ys = step_acts(x.at(o), s.act, s.to, m);
        assert(run_acts(x, m, o, n) =~= ys);
        assert(run_acts(r, m, o, n) =~= ys);
        let (v, w, mad) = (x.at(o).v, s.to.v, s.act->Pump_mad);
        if !(v.teardown > 0 || v.backlog.len() == 0 || v.backlog[0].gen != v.space_gen[v.backlog[0].space as int]) {
            let bt = v.backlog[0];
            lemma_persists(w, bt, mad, m, bt.records.len() as int);
            let ps = persist_acts(w, bt, mad, m, bt.records.len() as int);
            assert forall|i: int| 0 <= i < ys.len() implies (#[trigger] ys[i]) is Counted || ys[i] is Persist by {
                if i > 0 {
                    assert(ys[i] == ps[i - 1]);
                }
            }
        }
    }
}

/// Where the entries of the kept datagram begin (RFC 9002 §6): after recovery's own step, the life's acts have what it decided.
#[verifier::spinoff_prover]
pub proof fn lemma_pg_begun(cfg: SpecConfig, g: Dg, e: LdRun)
    requires
        g.o == e.steps.len(),
        g.c.steps == e.steps || g.c.steps.len() == e.steps.len() + 1 && g.c.steps.drop_last() == e.steps && g.c.steps.last().act is Pump,
        calm(e, g.c),
        g.c.grew(e),
        ld_ok(g.c),
        ld_ok(g.r),
        g.r.grew(g.c),
        g.cfg == cfg,
        g.b.len() > 0,
        crate::slot_paths::addrs_apart(g.m),
        view_all(g.h, cfg, g.l, g.b, e.now_state(), g.m),
        queue_ok(g.h, g.b, e.now_state(), g.m),
        ledger(g.h, g.b, e, g.o, g.m),
        ledger(g.h, g.b, g.r, g.o, g.m),
        e.now_state().clock <= g.now,
        time_of(g.h, g.b) == g.now,
        tls(g.h, cfg, g.l, g.b) == tls_fold(cfg.chains, g.l.tp, g.log.take(g.n0 as int)),
        apart_all(pkts(g.h, g.b)),
        forall|i: int| 0 <= i < pkts(g.h, g.b).len() && (#[trigger] pkts(g.h, g.b)[i]).counts ==> pkts(g.h, g.b)[i].eliciting,
    ensures
        g.begun(),
        queued(g.h, g.first(), g.c.now_state(), g.m),
{
    hide(view_all);
    hide(queue_ok);
    let (h, l, x, r, m, b, o) = (g.h, g.l, g.c, g.r, g.m, g.b, g.o);
    let n = x.steps.len() as int;
    let t = run_acts(x, m, o, n);
    let a = b + t;
    lemma_pg_decided(e, x, r, m);
    assert(g.first() == a);
    lemma_pg_bare(h, cfg, l, b, t);
    lemma_pg_quiet(h, cfg, l, e, x, m, b);
    assert(x.now_state().clock == e.now_state().clock) by {
        if x.steps != e.steps {
            lemma_pg_clock(e, x);
        }
    }
    assert(ledger(h, a, r, n, m)) by {
        lemma_pg_ledger(h, b, x, r, o, m);
    }
    assert(nameds(r.steps.take(n)) == nameds(r.steps.take(o))) by {
        assert(r.steps.take(n) =~= x.steps && r.steps.take(o) =~= e.steps) by {
            reveal(LdRun::grew);
        }
        if x.steps != e.steps {
            assert(x.steps.drop_last() == e.steps);
        }
    }
    reveal(Dg::begun);
}

/// Recovery's step moves no clock.
proof fn lemma_pg_clock(e: LdRun, x: LdRun)
    requires
        ld_ok(x),
        x.grew(e),
        x.steps.len() == e.steps.len() + 1,
        x.steps.last().act is Pump,
    ensures
        x.now_state().clock == e.now_state().clock,
{
    let o = e.steps.len() as int;
    assert(x.at(o) == e.now_state()) by {
        reveal(LdRun::grew);
        if o > 0 {
            assert(x.steps.take(o)[o - 1] == x.steps[o - 1]);
        }
    }
    assert(ld_step(x.at(o), x.steps[o].act, x.steps[o].to)) by {
        reveal(ld_ok);
    }
}

/// The ledger after what recovery's step decided, at any history that goes on from it and sends nothing.
#[verifier::spinoff_prover]
proof fn lemma_pg_ledger(h: Seq<Ev>, b: Seq<Act>, x: LdRun, r: LdRun, o: int, m: Map<PathId, Addr>)
    requires
        b.len() > 0,
        ledger(h, b, r, o, m),
        r.grew(x),
        o <= x.steps.len(),
    ensures
        ledger(h, b + run_acts(r, m, o, x.steps.len() as int), r, x.steps.len() as int, m),
{
    let n = x.steps.len() as int;
    let t = run_acts(r, m, o, n);
    let len = r.steps.len() as int;
    assert(n <= len) by {
        reveal(LdRun::grew);
    }
    lemma_ledger_agrees(h, b, r, o, n, m);
    quic::api_spec::ld_fate::lemma_sents_grow(r.steps, o, n);
    quic::api_spec::ld_fate::lemma_sents_grow(r.steps, n, len);
    assert(r.steps.take(len) =~= r.steps);
    assert(sents(r.steps.take(n)) =~= sents(r.steps)) by {
        let c = sents(r.steps.take(n));
        assert(c.take(c.len() as int) =~= c);
        assert(sents(r.steps).take(c.len() as int) =~= sents(r.steps));
    }
}

/// The view after recovery's own step: it sends nothing, and hears nothing.
#[verifier::spinoff_prover]
proof fn lemma_pg_quiet(h: Seq<Ev>, cfg: SpecConfig, l: Life, e: LdRun, x: LdRun, m: Map<PathId, Addr>, b: Seq<Act>)
    requires
        x.steps == e.steps || x.steps.len() == e.steps.len() + 1 && x.steps.drop_last() == e.steps && x.steps.last().act is Pump,
        calm(e, x),
        x.grew(e),
        ld_ok(x),
        b.len() > 0,
        crate::slot_paths::addrs_apart(m),
        view_all(h, cfg, l, b, e.now_state(), m),
        queue_ok(h, b, e.now_state(), m),
        ledger(h, b, e, e.steps.len() as int, m),
        apart_all(pkts(h, b)),
    ensures
        view_all(h, cfg, l, b + run_acts(x, m, e.steps.len() as int, x.steps.len() as int), x.now_state(), m),
        queued(h, b + run_acts(x, m, e.steps.len() as int, x.steps.len() as int), x.now_state(), m),
{
    hide(view_all);
    hide(queue_ok);
    let (o, n) = (e.steps.len() as int, x.steps.len() as int);
    let t = run_acts(x, m, o, n);
    let xs = Seq::<Act>::empty();
    lemma_pg_starts(h, e, x, m, b);
    quic::api_spec::ld_run::lemma_grew_refl(x);
    lemma_pg_decided(e, x, x, m);
    lemma_pg_bare(h, cfg, l, b, t);
    assert(ledger(h, b, x, o, m)) by {
        lemma_begun_ledger(h, e, x, b, xs, m);
    }
    lemma_pg_ledger(h, b, x, x, o, m);
    lemma_pg_at(h, e, x, m, b);
    lemma_pg_from(h, b, t, e, x, m);
    assert(woven(x, m, false, o, b, xs) == b + t) by {
        let z = stop(x, false, o, xs, 0);
        crate::judged_run::lemma_far(h, x, false, o, b, xs, m, 0);
        crate::home_ack::lemma_run_split(x, m, o, z, n);
        assert((b + run_acts(x, m, o, z)) + run_acts(x, m, z, n) =~= b + t);
    }
    lemma_quiet_run(h, cfg, l, e, x, m, b, t, xs);
    lemma_flying_view(h, cfg, l, b + t, x, m);
}

#[verifier::spinoff_prover]
proof fn lemma_pg_at(h: Seq<Ev>, e: LdRun, x: LdRun, m: Map<PathId, Addr>, b: Seq<Act>)
    requires
        calm(e, x),
        b.len() > 0,
        crate::slot_paths::addrs_apart(m),
        starts_at(h, x, false, e.steps.len() as int, b, Seq::empty(), m),
        x.at(e.steps.len() as int) == e.now_state(),
    ensures
        quiet_at(h, e, x, m, false, b, Seq::empty()),
{
    lemma_calm_hushed(e, x);
    lemma_pg_calm_steps(e, x);
    reveal(crate::home_run::hushed);
    reveal(quiet_at);
}

#[verifier::spinoff_prover]
proof fn lemma_pg_from(h: Seq<Ev>, b: Seq<Act>, t: Seq<Act>, e: LdRun, x: LdRun, m: Map<PathId, Addr>)
    requires
        calm(e, x),
        ld_ok(x),
        counted_only(t),
        crate::slot_paths::addrs_apart(m),
        e.steps.len() <= x.steps.len(),
        x.steps.take(e.steps.len() as int) == e.steps,
        sents(e.steps).len() == flights(h, b).len(),
        ledger(h, b + t, x, x.steps.len() as int, m),
        apart_all(pkts(h, b + t)),
    ensures
        quiet_from(h, b, t, x, e.steps.len() as int, m),
{
    lemma_calm_hushed(e, x);
    lemma_pg_calm_steps(e, x);
    assert(still_shut(t));
}

/// Recovery's own step hears nothing.
proof fn lemma_pg_calm_steps(e: LdRun, x: LdRun)
    requires
        calm(e, x),
    ensures
        forall|v: int| e.steps.len() <= v < x.steps.len() ==> mild((#[trigger] x.steps[v]).act) && !(x.steps[v].act is Acked),
{
    reveal(calm);
}

#[verifier::spinoff_prover]
proof fn lemma_pg_starts(h: Seq<Ev>, e: LdRun, x: LdRun, m: Map<PathId, Addr>, b: Seq<Act>)
    requires
        x.steps == e.steps || x.steps.len() == e.steps.len() + 1 && x.steps.drop_last() == e.steps && x.steps.last().act is Pump,
        x.grew(e),
        ld_ok(x),
        ledger(h, b, e, e.steps.len() as int, m),
    ensures
        starts_at(h, x, false, e.steps.len() as int, b, Seq::empty(), m),
        x.at(e.steps.len() as int) == e.now_state(),
        x.steps.take(e.steps.len() as int) == e.steps,
        sents(e.steps).len() == flights(h, b).len(),
{
    let o = e.steps.len() as int;
    assert(x.steps.take(o) =~= e.steps && o <= x.steps.len()) by {
        reveal(LdRun::grew);
    }
    assert(e.steps.take(o) =~= e.steps);
    assert(x.at(o) == e.now_state()) by {
        if o > 0 {
            assert(x.steps.take(o)[o - 1] == x.steps[o - 1]);
        }
        reveal(LdRun::grew);
    }
    crate::judged_run::lemma_agrees_grew(b, e, x);
    assert(sents(x.steps) =~= sents(e.steps)) by {
        reveal(sents);
        if x.steps != e.steps {
            assert(x.steps.drop_last() == e.steps);
            assert(act_sent(x.steps.last().act) =~= Seq::<(PacketKind, quic::api_spec::conn_api::SpecRecord)>::empty());
        } else {
            assert(x.steps =~= e.steps);
        }
    }
    assert(flights(h, b) + flights(h, Seq::<Act>::empty()) =~= flights(h, b));
    assert(sents(e.steps).len() == flights(h, b).len()) by {
        reveal(tied);
    }
    reveal(starts_at);
}

/// The kept datagram's entries have their states, from where recovery's step left the connection.
#[verifier::spinoff_prover]
proof fn lemma_pg_chain(old: SpecServer, new: SpecServer, c: ConnId)
    requires
        pump_mid_at(old, new, c, pump_mid_of(old, new, c)),
        old.slots[c].q.log.len() <= new.slots[c].q.log.len(),
    ensures
        ({
            let (p, q, v) = (old.slots[c].q, new.slots[c].q, pump_mid_of(old, new, c).h3s.conn);
            chain_of(pg_states(old, new, c), v.ld, q.h3s.conn.ld, v.paths.paths, q.h3s.conn.paths.paths, q.log, p.log.len(), old.last_now, p.h3s.conn.hs.hs_path,
                kept_path(old, c))
        }),
{
    let (p, q, v) = (old.slots[c].q, new.slots[c].q, pump_mid_of(old, new, c).h3s.conn);
    let ts = lemma_moved_states(v.ld, q.h3s.conn.ld, v.paths.paths, q.h3s.conn.paths.paths, q.log, p.log.len(), old.last_now, p.h3s.conn.hs.hs_path,
        kept_path(old, c));
    assert(chain_of(ts, v.ld, q.h3s.conn.ld, v.paths.paths, q.h3s.conn.paths.paths, q.log, p.log.len(), old.last_now, p.h3s.conn.hs.hs_path, kept_path(old, c)));
}

/// Its `runs`.
#[verifier::spinoff_prover]
pub proof fn lemma_pg_runs(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, new: SpecServer, c: ConnId, b: Seq<Act>, n: nat, at: int)
    requires
        pump_mid_at(old, new, c, pump_mid_of(old, new, c)),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        ld_ok(new.slots[c].q.h3s.conn.ld),
        no_path(old.slots[c].q.h3s.conn.ld, new.slots[c].q.h3s.conn.ld),
        new.slots[c].addrs == old.slots[c].addrs,
        crate::slot_paths::addrs_apart(old.slots[c].addrs),
        new.slots[c].addrs.contains_key(path_slot(old.slots[c].q.h3s.conn.paths.paths.active_spec())),
        new.slots[c].q.h3s.conn.ld.now_state().v.space_gen[sp(PacketKind::OneRtt)] == 0,
        new.slots[c].q.log.len() >= old.slots[c].q.log.len(),
        new.slots[c].q.log.take(old.slots[c].q.log.len() as int) == old.slots[c].q.log,
        acts_ok(cfg.chains, l.tp, new.slots[c].q.log),
        forall|k: int| 0 <= k <= new.slots[c].q.log.len() ==> tls_fold(cfg.chains, l.tp, #[trigger] new.slots[c].q.log.take(k)).1 == answers(new.slots[c].q.log.take(k)),
        forall|k: int| old.slots[c].q.log.len() <= k < new.slots[c].q.log.len() && (#[trigger] new.slots[c].q.log[k]) is Fed ==> new.slots[c].q.log[k]->Fed_rand == tls_rand(h,
            draw_ix(old.hist)),
        new.slots[c].addrs.contains_key(kept_path(old, c)),
        new.slots[c].addrs[kept_path(old, c)] == ev_peer(h[at]),
        tls(h, cfg, l, b) == tls_fold(cfg.chains, l.tp, old.slots[c].q.log),
    ensures
        ({
            let g = pg_at(h, cfg, l, old, new, c, b, n, at);
            &&& g.runs()
            &&& g.state(g.n0 as int).1 == old.slots[c].q.h3s.conn.paths.paths
        }),
{
    hide(tls::server::spec_on_crypto);
    let g = pg_at(h, cfg, l, old, new, c, b, n, at);
    let (p, q, v) = (old.slots[c].q, new.slots[c].q, pump_mid_of(old, new, c).h3s.conn);
    let (e, r) = (p.h3s.conn.ld, q.h3s.conn.ld);
    lemma_pg_step(old, new, c);
    lemma_pg_chain(old, new, c);
    assert(r.grew(v.ld) && ld_on(v.ld, r, g.w) && v.paths.paths == p.h3s.conn.paths.paths);
    assert(no_path(v.ld, r)) by {
        lemma_pg_no_path(e, v.ld, r);
    }
    assert(g.o <= v.ld.steps.len());
    lemma_runs_make(g, q.h3s.conn.paths.paths);
}

/// A part of a stretch that starts no path starts none.
proof fn lemma_pg_no_path(e: LdRun, x: LdRun, r: LdRun)
    requires
        no_path(e, r),
        x.grew(e),
        r.grew(x),
    ensures
        no_path(x, r),
{
    reveal(LdRun::grew);
    reveal(crate::paths_walk::no_path);
}

/// Unit `i` pumps the datagram that slot `c` keeps, on a path it has: none starts, and the table stays.
pub open spec fn pg_case(run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId) -> bool {
    let (old, new) = (run[i], run[i + 1]);
    &&& units[i] is Pump
    &&& hears(old, units[i], new, c)
    &&& old.slots[c].q.stash is Some
    // (row mm-rec-paths) a datagram's unit says it of every slot (`theorem::unit_turn`), a pump's does not
    &&& crate::dropped::slot_sound(old.slots[c].q)
    &&& new.slots[c].addrs == old.slots[c].addrs
    &&& no_path(old.slots[c].q.h3s.conn.ld, new.slots[c].q.h3s.conn.ld)
    &&& new.slots[c].addrs.contains_key(path_slot(old.slots[c].q.h3s.conn.paths.paths.active_spec()))
}

/// ... its `Dg`.
pub open spec fn pg_of(cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, h: Seq<Ev>, i: int, c: ConnId) -> Dg {
    let w = led_of(run, units, i).0;
    let j = w.who[c];
    pg_at(h, cfg, ls[j], run[i], run[i + 1], c, whole_of(run, units, i)[j], w.ls[j].acts.len(), stash_ix(run[i].hist, w.owner, j, run[i].slots[c]))
}

/// The pump's slot is there, and the datagram it keeps came from the address of its path.
#[verifier::spinoff_prover]
proof fn lemma_pg_kept(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        units[i] is Pump,
        hears(run[i], units[i], run[i + 1], c),
        run[i].slots[c].q.stash is Some,
        run[i].hist.is_prefix_of(h),
    ensures
        ({
            let (old, w) = (run[i], led_of(run, units, i).0);
            let at = stash_ix(old.hist, w.owner, w.who[c], old.slots[c]);
            &&& unit_turn(old, units[i]) && unit_ok(old, units[i], run[i + 1])
            &&& old.slots[c].addrs.contains_key(kept_path(old, c))
            &&& old.slots[c].addrs[kept_path(old, c)] == ev_peer(h[at])
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let w = led_of(run, units, i).0;
    lemma_unit_at(h, cfg, run, units, i);
    assert(unit_turn(old, u) && unit_ok(old, u, new)) by {
        reveal(unit_at);
    }
    lemma_pumped_is(old, u, new);
    assert(old.hist == new.hist) by {
        reveal(hears);
    }
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    crate::amps::lemma_amps_upto(h, cfg, run, units, i);
    let v = crate::amps::lemma_moved_at(h, cfg, run, units, i);
    crate::amps::lemma_stash_from(h, cfg, old, u, new, w, v, c);
}

/// What `lemma_pg_runs` and `lemma_pg_begun` ask of the life's acts and of recovery at the pump.
#[verifier::spinoff_prover]
proof fn lemma_pg_heard(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i).0, ls),
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        pg_case(run, units, i, c),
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
            &&& e.now_state().clock <= old.last_now
            &&& r.now_state().v.space_gen[sp(PacketKind::OneRtt)] == 0
            &&& ld_ok(r)
            &&& r.grew(e)
            &&& b.len() > 0
            &&& ledger(h, b, r, e.steps.len() as int, m)
            &&& ledger(h, b, e, e.steps.len() as int, old.slots[c].addrs)
            &&& crate::slot_paths::addrs_apart(old.slots[c].addrs)
            &&& time_of(h, b) == old.last_now
            &&& tls(h, cfg, ls[j], b) == tls_fold(cfg.chains, ls[j].tp, old.slots[c].q.log)
            &&& old.slots[c].q.tls.cfg == cfg.chains && old.slots[c].q.tls.tp == ls[j].tp
            &&& apart_all(pkts(h, b))
            &&& forall|k: int| 0 <= k < pkts(h, b).len() && (#[trigger] pkts(h, b)[k]).counts ==> pkts(h, b)[k].eliciting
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
    lemma_pg_kept(h, cfg, run, units, i, c);
    lemma_pumped_is(old, u, new);
    assert(crate::exact::pumped(old, u, new).0 == c) by {
        reveal(hears);
    }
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
    lemma_apart_view(h, cfg, run, units, i, c);
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    assert(starts_at(h, r, false, o, b, xs, m));
    assert(ledger(h, b, r, o, m) && ld_ok(r)) by {
        lemma_begun_ledger(h, e, r, b, xs, m);
    }
    lemma_counted_elic(h, b, r, m);
    lemma_dg_keys(h, cfg, ls, run, units, i + 1, c);
    lemma_ledger_at(h, cfg, run, units, i, c);
}

/// The entries of a pump have `Dg::runs` and `Dg::begun`, from what held of the slot and the life before it.
#[verifier::spinoff_prover]
proof fn lemma_pg_made(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, b: Seq<Act>, n: nat, at: int)
    requires
        unit_turn(old, u),
        unit_ok(old, u, new),
        old.hist.is_prefix_of(h),
        old.hist.len() > 0 && old.hist[0] is Start,
        u is Pump,
        hears(old, u, new, c),
        old.slots[c].q.stash is Some,
        crate::dropped::slot_sound(old.slots[c].q),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        new.slots[c].addrs == old.slots[c].addrs,
        no_path(old.slots[c].q.h3s.conn.ld, new.slots[c].q.h3s.conn.ld),
        new.slots[c].addrs.contains_key(path_slot(old.slots[c].q.h3s.conn.paths.paths.active_spec())),
        old.slots[c].addrs.contains_key(kept_path(old, c)),
        old.slots[c].addrs[kept_path(old, c)] == ev_peer(h[at]),
        quic::api_spec::rec_at::rec_at(old.slots[c].q.h3s.conn, old.last_now),
        old.slots[c].q.h3s.conn.ld.now_state().clock <= old.last_now,
        new.slots[c].q.h3s.conn.ld.now_state().v.space_gen[sp(PacketKind::OneRtt)] == 0,
        ld_ok(new.slots[c].q.h3s.conn.ld),
        new.slots[c].q.h3s.conn.ld.grew(old.slots[c].q.h3s.conn.ld),
        b.len() > 0,
        view_all(h, cfg, l, b, old.slots[c].q.h3s.conn.ld.now_state(), old.slots[c].addrs),
        queue_ok(h, b, old.slots[c].q.h3s.conn.ld.now_state(), old.slots[c].addrs),
        ledger(h, b, new.slots[c].q.h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int, new.slots[c].addrs),
        ledger(h, b, old.slots[c].q.h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int, old.slots[c].addrs),
        crate::slot_paths::addrs_apart(old.slots[c].addrs),
        time_of(h, b) == old.last_now,
        tls(h, cfg, l, b) == tls_fold(cfg.chains, l.tp, old.slots[c].q.log),
        old.slots[c].q.tls.cfg == cfg.chains && old.slots[c].q.tls.tp == l.tp,
        apart_all(pkts(h, b)),
        forall|i: int| 0 <= i < pkts(h, b).len() && (#[trigger] pkts(h, b)[i]).counts ==> pkts(h, b)[i].eliciting,
    ensures
        ({
            let g = pg_at(h, cfg, l, old, new, c, b, n, at);
            &&& g.runs()
            &&& g.begun()
            &&& g.state(old.slots[c].q.log.len() as int).1 == old.slots[c].q.h3s.conn.paths.paths
            &&& queued(h, g.first(), g.c.now_state(), g.m)
        }),
{
    let e = old.slots[c].q.h3s.conn.ld;
    let g = pg_at(h, cfg, l, old, new, c, b, n, at);
    lemma_pg_call(h, cfg, old, u, new, c);
    lemma_pg_step(old, new, c);
    lemma_pg_runs(h, cfg, l, old, new, c, b, n, at);
    lemma_pg_begun(cfg, g, e);
}

/// `home_unit::lemma_more_heard` of the pump.
#[verifier::spinoff_prover]
proof fn lemma_pg_more(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId) -> (ss: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who[c] == led_of(run, units, i).0.who[c],
        run[i].slots.contains_key(c) && run[i + 1].slots.contains_key(c),
        units[i] is Pump,
        hears(run[i], units[i], run[i + 1], c),
    ensures
        ({
            let (old, new, w, w2) = (run[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            let at = stash_ix(old.hist, w.owner, j, old.slots[c]);
            w2.ls[j].acts.skip(w.ls[j].acts.len() as int) == heard_more(w.ls[j], old.slots[c].q.log, new.slots[c].q.log, at, draw_ix(old.hist)) + ss
        }),
        forall|v: int| 0 <= v < ss.len() ==> crate::h3_told::is_said(#[trigger] ss[v]),
{
    hide(server_ok_run);
    lemma_at_unit(h, cfg, run, units, i);
    lemma_at_acts(h, cfg, run, units, i);
    lemma_more_heard(run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0, c)
}

/// What `lemma_pg_of` says of the road the pump takes, without what the unit said after it.
#[verifier::spinoff_prover]
proof fn lemma_pg_road(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i).0, ls),
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        pg_case(run, units, i, c),
        ({
            let j = led_of(run, units, i).0.who[c];
            let (b, e, m) = (whole_of(run, units, i)[j], run[i].slots[c].q.h3s.conn.ld.now_state(), run[i].slots[c].addrs);
            view_all(h, cfg, ls[j], b, e, m) && queue_ok(h, b, e, m)
        }),
    ensures
        run[i + 1].slots[c].addrs == run[i].slots[c].addrs,
        pg_of(cfg, ls, run, units, h, i, c).runs(),
        pg_of(cfg, ls, run, units, h, i, c).begun(),
        pg_of(cfg, ls, run, units, h, i, c).state(run[i].slots[c].q.log.len() as int).1 == run[i].slots[c].q.h3s.conn.paths.paths,
        ({
            let g = pg_of(cfg, ls, run, units, h, i, c);
            queued(h, g.first(), g.c.now_state(), g.m)
        }),
        units[i] is Pump,
        hears(run[i], units[i], run[i + 1], c),
        run[i].slots.contains_key(c) && run[i + 1].slots.contains_key(c),
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            &&& w2.who.contains_key(c) && w2.who[c] == j && 0 <= j < w.ls.len() && j < w2.ls.len()
            &&& pg_of(cfg, ls, run, units, h, i, c) == pg_at(h, cfg, ls[j], run[i], run[i + 1], c, whole_of(run, units, i)[j], w.ls[j].acts.len(),
                stash_ix(run[i].hist, w.owner, j, run[i].slots[c]))
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    lemma_at_hist(h, cfg, run, units, i);
    assert(old.hist.len() > 0 && old.hist[0] is Start) by {
        lemma_cfg_upto(h, cfg, run, units, i);
        lemma_seen_at(h, cfg, run, units, i);
    }
    lemma_pg_kept(h, cfg, run, units, i, c);
    lemma_pumped_is(old, u, new);
    assert(crate::exact::pumped(old, u, new).0 == c) by {
        reveal(hears);
    }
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
    lemma_pg_heard(h, cfg, ls, run, units, i, c);
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    let at = stash_ix(old.hist, w.owner, j, old.slots[c]);
    let n = w.ls[j].acts.len();
    let g = pg_of(cfg, ls, run, units, h, i, c);
    assert(g == pg_at(h, cfg, ls[j], old, new, c, b, n, at));
    lemma_pg_made(h, cfg, ls[j], old, u, new, c, b, n, at);
}

/// `lemma_dg_of` of the pump of a kept datagram (RFC 9002 §6): from the run, and from the view before.
#[verifier::spinoff_prover]
pub proof fn lemma_pg_of(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i).0, ls),
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        pg_case(run, units, i, c),
        ({
            let j = led_of(run, units, i).0.who[c];
            let (b, e, m) = (whole_of(run, units, i)[j], run[i].slots[c].q.h3s.conn.ld.now_state(), run[i].slots[c].addrs);
            view_all(h, cfg, ls[j], b, e, m) && queue_ok(h, b, e, m)
        }),
    ensures
        run[i + 1].slots[c].addrs == run[i].slots[c].addrs,
        pg_of(cfg, ls, run, units, h, i, c).runs(),
        pg_of(cfg, ls, run, units, h, i, c).begun(),
        pg_of(cfg, ls, run, units, h, i, c).state(run[i].slots[c].q.log.len() as int).1 == run[i].slots[c].q.h3s.conn.paths.paths,
        ({
            let g = pg_of(cfg, ls, run, units, h, i, c);
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            &&& w2.who.contains_key(c) && w2.who[c] == j && 0 <= j < w2.ls.len()
            &&& exists|ss: Seq<Act>| (forall|v: int| 0 <= v < ss.len() ==> crate::h3_told::is_said(#[trigger] ss[v]))
                && whole_of(run, units, i + 1)[j] == crate::fits_run::roaded(run[i], run[i + 1], c, woven(g.r, g.m, false, g.o, g.b, #[trigger] (g.all() + ss)), g.b.len() as int)
            &&& queued(h, g.first(), g.c.now_state(), g.m)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    lemma_pg_road(h, cfg, ls, run, units, i, c);
    lemma_dg_who(h, cfg, run, units, i, c);
    lemma_open_any(h, cfg, run, units, i, c);
    let j = w.who[c];
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    let g = pg_of(cfg, ls, run, units, h, i, c);
    let ss = lemma_pg_more(h, cfg, run, units, i, c);
    assert(xs == g.all() + ss);
}

/// The queue of the view before is that of the acts where the pump's entries begin.
#[verifier::spinoff_prover]
pub proof fn lemma_pg_queued(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i).0, ls),
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        pg_case(run, units, i, c),
        ({
            let j = led_of(run, units, i).0.who[c];
            let (b, e, m) = (whole_of(run, units, i)[j], run[i].slots[c].q.h3s.conn.ld.now_state(), run[i].slots[c].addrs);
            view_all(h, cfg, ls[j], b, e, m) && queue_ok(h, b, e, m)
        }),
    ensures
        ({
            let g = pg_of(cfg, ls, run, units, h, i, c);
            queued(h, g.first(), g.c.now_state(), g.m)
        }),
{
    hide(server_ok_run);
    hide(queued);
    hide(view_all);
    hide(queue_ok);
    lemma_pg_of(h, cfg, ls, run, units, i, c);
}

/// The log only went on.
#[verifier::spinoff_prover]
pub proof fn lemma_pg_prefix(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Pump,
        hears(run[i], units[i], run[i + 1], c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        run[i + 1].slots[c].q.log.len() >= run[i].slots[c].q.log.len(),
        run[i + 1].slots[c].q.log.take(run[i].slots[c].q.log.len() as int) == run[i].slots[c].q.log,
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    lemma_unit_at(h, cfg, run, units, i);
    assert(unit_ok(old, u, new)) by {
        reveal(unit_at);
    }
    lemma_pumped_is(old, u, new);
    let (e, ev, prog) = crate::exact::pumped(old, u, new);
    assert(e == c) by {
        reveal(hears);
    }
    lemma_pg_log(old.slots[c].q, u->Pump_now, u->Pump_rnd, new.slots[c].q, ev, prog);
}

} // verus!
