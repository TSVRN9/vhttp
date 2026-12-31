//! `chal_wait::chal_told` over every unit that sends nothing on a connection (row mm-rec-paths, a path's failure): no path
//! history of the connection gains a challenge (only a send does, `conn_fed`), each path keeps its address, and the acts only
//! grow.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::chal_wait::{chal_told, lemma_chal_kept};
use crate::lives::*;
use crate::master::*;
use crate::recs::addrs_grew;
use crate::theorem::*;
use crate::woven::*;
use crate::slept::*;
use quic::api_spec::conn_api::route_spec;
use quic::route::SpecRoute;
use quic::h3s_event::AppEvent;
use crate::exact::led_of;
use crate::ConnId;
use quic::datagram::PathId;
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::{conn_fed, lemma_fed_kept};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::{tr, tr_grew};

verus! {

/// A step of a connection that sends nothing keeps it.
#[verifier::spinoff_prover]
pub proof fn lemma_chal_fed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, a2: Seq<Act>, c: SpecConn, c2: SpecConn, path: Option<PathId>,
    len: nat, m: Map<PathId, Addr>, m2: Map<PathId, Addr>)
    requires
        chal_told(h, cfg, l, a, c.paths.paths, m),
        a.is_prefix_of(a2),
        conn_fed(c, c2, path, len),
        addrs_grew(m, m2),
    ensures
        chal_told(h, cfg, l, a2, c2.paths.paths, m2),
{
    reveal(conn_fed);
    let (ps, ps2) = (c.paths.paths, c2.paths.paths);
    assert forall|q: PathId, s: int| ps2.ever(q) && 0 <= s < tr(ps2, q).len() && (#[trigger] tr(ps2, q)[s]) is Asked implies ps.ever(q)
        && s < tr(ps, q).len() && tr(ps, q)[s] == tr(ps2, q)[s] by {
        assert(tr_grew(tr(ps, q), tr(ps2, q)));
        if s >= tr(ps, q).len() {
            assert(!quic::api_spec::conn_on::of_send(tr(ps2, q)[s]));
        }
        assert(tr(ps2, q)[s] == tr(ps, q)[s]);
    }
    assert forall|q: PathId| #[trigger] m.contains_key(q) && ps2.ever(q) implies m2.contains_key(q) && m2[q] == m[q] by {}
    lemma_chal_kept(h, cfg, l, a, a2, ps, ps2, m, m2);
}

/// A unit that is no transmit of `c`'s leaves an open connection a step that sends nothing, and its addresses.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_fed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> (r: (Option<PathId>, nat))
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].slots.contains_key(c) && run[k + 1].slots.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(units[k] matches Unit::Transmit { slot, now } && slot == c),
    ensures
        conn_fed(run[k].slots[c].q.h3s.conn, run[k + 1].slots[c].q.h3s.conn, r.0, r.1),
        addrs_grew(run[k].slots[c].addrs, run[k + 1].slots[c].addrs),
{
    hide(server_ok_run);
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    crate::credit::lemma_step_of(h, cfg, run, units, k);
    assert(unit_ok(old, u, new)) by {
        reveal(crate::credit::step_of);
    }
    crate::amps::lemma_amps_upto(h, cfg, run, units, k);
    let w = led_of(run, units, k).0;
    let a = old.slots[c].q.h3s.conn;
    if u is Pump {
        let (now, rnd) = (u->Pump_now, u->Pump_rnd);
        let (e, ev, prog) = choose|e: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
            old.backlog.contains(e) && old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] quictls::api_spec::qs_step::pump_step(
                old.slots[e].q, now, rnd, new.slots[e].q, ev, prog) && units_frame(old, new, Some(e)) && new.hist == old.hist
                && new.slots[e].addrs == old.slots[e].addrs;
        if e == c {
            crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, k);
            assert(quictls::api_spec::qs_view::stash_on_path(old.slots[c].q)) by {
                reveal(crate::slot_paths::slots_on_paths);
            }
            quictls::qsg::feds::lemma_feds_pump(old.slots[c].q, now, rnd, new.slots[c].q, ev, prog);
            (quictls::api_spec::qs_step::stash_path(old.slots[c].q), 0)
        } else {
            lemma_fed_kept(a, new.slots[c].q.h3s.conn, None, 0);
            (None, 0)
        }
    } else if let Unit::Transmit { slot, now } = u {
        assert(new.slots[c] == old.slots[c]);
        lemma_fed_kept(a, new.slots[c].q.h3s.conn, None, 0);
        (None, 0)
    } else if u matches Unit::Datagram { d, from, now, rnd } && exists|e: ConnId| route_spec(old.route, u->Datagram_d) == SpecRoute::Existing(e)
        && old.slots.contains_key(e) && delivered(old, e, u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd, new) {
        let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
        let e = choose|e: ConnId| route_spec(old.route, d) == SpecRoute::Existing(e) && old.slots.contains_key(e) && delivered(old, e, d, from, now, rnd, new);
        if e == c {
            let (p, ev) = choose|p: PathId, ev: Seq<AppEvent>|
                path_of(old.slots[c], from, p, new.slots[c]) && #[trigger] quictls::api_spec::qs_step::receive_step(old.slots[c].q, d, p, now, rnd,
                    new.slots[c].q, ev);
            assert(w.who.contains_key(c) && crate::amps::slot_amp(h, old, w, c)) by {
                crate::wrote::lemma_led_heard(h, cfg, run, units, k);
                reveal(crate::amps::amps_told);
                assert(old.slots.dom().contains(c));
                assert(w.who.dom().contains(c));
            }
            assert(a.rs is Some && crate::amps::addrs_apart(old.slots[c].addrs)) by {
                reveal(crate::amps::amp_told);
            }
            quictls::qsg::feds::lemma_feds_receive(old.slots[c].q, d, p, now, rnd, new.slots[c].q, ev);
            crate::amps::lemma_path_apart(old.slots[c], from, p, new.slots[c]);
            (Some(p), d.len())
        } else {
            assert(new.slots[c] == old.slots[c]);
            lemma_fed_kept(a, new.slots[c].q.h3s.conn, None, 0);
            (None, 0)
        }
    } else {
        crate::amps::lemma_unit_still(old, u, new, c);
        (None, 0)
    }
}

} // verus!
