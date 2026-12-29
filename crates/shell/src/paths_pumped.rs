//! The pump of the one datagram a connection kept, on a path the slot has (row mm-rec-paths, docs/areas/cl-recpaths.md): recovery takes
//! its own step, then the datagram's packets are entered as a delivered one's are, so it is a `paths_unit::Dg` that begins after that step.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::home_rtt::lemma_drew_in;
use crate::home_unit::{hears, lemma_pumped_is};
use crate::master::*;
use crate::paths_heard::chain_of;
use crate::theorem::*;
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
    let (e, ev, prog) = pumped(old, u, new);
    assert(e == c) by {
        reveal(hears);
    }
    let p = old.slots[c].q;
    assert(clamped(now, p.h3s.conn.now) == old.last_now);
    lemma_pg_mid(old, new, c, now, rnd, ev, prog);
    lemma_pg_log(p, now, rnd, new.slots[c].q, ev, prog);
    lemma_drew_in(h, old, u, rnd);
}

} // verus!
