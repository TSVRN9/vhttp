//! `served_paths` over a run: a unit that is no transmit and no timer keeps a connection sendable (`may_send`), one a
//! datagram opens starting so. So a connection whose due timer was served is sent nothing where a validation is over
//! (RFC 9000 §9.3.2, §8.2.4).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::served_paths::{lemma_born_served, lemma_served_fed, may_send, paths_served};
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::route::ConnId;
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]
use quic::api::conn::conn_inv;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::trs_lawful;
#[cfg(verus_keep_ghost)]
use quic::route::SpecRoute;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::{accepted_ok, both_kept, pump_step, receive_step};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// A unit a turn's work may make: no timer's, and a transmit only for a connection that is no more open (a reset, told).
pub open spec fn dry_at(old: SpecServer, u: Unit) -> bool {
    &&& !(u is Timer)
    &&& u matches Unit::Transmit { slot, .. } ==> old.slots.contains_key(slot) && !conn_open(old.slots[slot].q)
}

/// Run `run` with units `b` adds only such units to `a`.
#[verifier::opaque]
pub open spec fn dry(run: Seq<SpecServer>, a: Seq<Unit>, b: Seq<Unit>) -> bool {
    &&& a.len() <= b.len()
    &&& b.take(a.len() as int) == a
    &&& forall|k: int| a.len() <= k < b.len() ==> dry_at(run[k], #[trigger] b[k])
}

pub proof fn lemma_dry_refl(run: Seq<SpecServer>, a: Seq<Unit>)
    ensures
        dry(run, a, a),
{
    reveal(dry);
    assert(a.take(a.len() as int) =~= a);
}

pub proof fn lemma_dry_push(run: Seq<SpecServer>, w: SpecServer, a: Seq<Unit>, b: Seq<Unit>, u: Unit)
    requires
        dry(run, a, b),
        run.len() == b.len() + 1,
        dry_at(run.last(), u),
    ensures
        dry(run.push(w), a, b.push(u)),
{
    reveal(dry);
    let c = b.push(u);
    assert(c.take(a.len() as int) =~= b.take(a.len() as int));
    assert forall|k: int| a.len() <= k < c.len() implies dry_at(run.push(w)[k], #[trigger] c[k]) by {
        assert(run.push(w)[k] == run[k]);
        if k < b.len() {
            assert(c[k] == b[k]);
        }
    }
}

pub proof fn lemma_dry_trans(r1: Seq<SpecServer>, a: Seq<Unit>, b: Seq<Unit>, r2: Seq<SpecServer>, c: Seq<Unit>)
    requires
        dry(r1, a, b),
        dry(r2, b, c),
        r1.len() == b.len() + 1,
        r1.len() <= r2.len(),
        r2.take(r1.len() as int) == r1,
    ensures
        dry(r2, a, c),
{
    reveal(dry);
    assert(c.take(a.len() as int) =~= c.take(b.len() as int).take(a.len() as int));
    assert forall|k: int| a.len() <= k < c.len() implies dry_at(r2[k], #[trigger] c[k]) by {
        if k < b.len() {
            assert(c.take(b.len() as int)[k] == c[k]);
            assert(r2.take(r1.len() as int)[k] == r2[k]);
        }
    }
}

/// ... the shell's own calls on a connection are such.
pub proof fn lemma_dry_slots(r1: Seq<SpecServer>, a: Seq<Unit>, b: Seq<Unit>, r2: Seq<SpecServer>, c: Seq<Unit>)
    requires
        dry(r1, a, b),
        r1.len() == b.len() + 1,
        r1.len() <= r2.len(),
        r2.take(r1.len() as int) == r1,
        b.len() <= c.len(),
        c.take(b.len() as int) == b,
        forall|k: int| b.len() <= k < c.len() ==> #[trigger] c[k] is Slot,
    ensures
        dry(r2, a, c),
{
    reveal(dry);
    assert(c.take(a.len() as int) =~= b.take(a.len() as int));
    assert forall|k: int| a.len() <= k < c.len() implies dry_at(r2[k], #[trigger] c[k]) by {
        if k < b.len() {
            assert(c.take(b.len() as int)[k] == c[k]);
            assert(r2.take(r1.len() as int)[k] == r2[k]);
        }
    }
}

/// A send from a connection that is not open leaves it so.
pub proof fn lemma_sent_shut(old: SpecServer, slot: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, slot, now, new),
        !conn_open(old.slots[slot].q),
    ensures
        !conn_open(new.slots[slot].q),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, slot, now, new, chain, paths);
    let k = new.hist.len() - old.hist.len();
    lemma_chain_shut(old, slot, now, new, chain, paths, k);
    let (p, q) = (chain[k], chain[k + 1]);
    if !(k > 0 && chain[k + 1] == chain[k]) {
        quictls::qsg::recs::lemma_rec_transmit(p, now, q, None, Seq::empty());
    }
}

pub(crate) proof fn lemma_chain_shut(
    old: SpecServer,
    slot: ConnId,
    now: u64,
    new: SpecServer,
    chain: Seq<SpecQuicServer>,
    paths: Seq<PathId>,
    i: int,
)
    requires
        sends_chain(old, slot, now, new, chain, paths),
        !conn_open(old.slots[slot].q),
        0 <= i <= new.hist.len() - old.hist.len(),
    ensures
        !conn_open(chain[i]),
    decreases i,
{
    if i > 0 {
        lemma_chain_shut(old, slot, now, new, chain, paths, i - 1);
        assert(sent_at(new.hist, old.hist.len() as int, old.slots[slot], now, paths, chain, i - 1));
        let e = new.hist[old.hist.len() + i - 1];
        quictls::qsg::recs::lemma_rec_transmit(chain[i - 1], now, chain[i], Some(paths[i - 1]), e->Sent_bytes);
    }
}

/// Slot `c`, if view `v` has it, may be sent from.
pub open spec fn slot_may(v: SpecServer, c: ConnId, now: u64) -> bool {
    v.slots.contains_key(c) ==> may_send(v.slots[c].q, now)
}

/// One such unit.
#[verifier::spinoff_prover]
pub proof fn lemma_may_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, now: u64)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        dry_at(run[k], units[k]),
        slot_may(run[k], c, now),
    ensures
        slot_may(run[k + 1], c, now),
{
    hide(server_ok_run);
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    assert(run.len() == units.len() + 1);
    assert(unit_ok(old, u, new));
    if !new.slots.contains_key(c) || !conn_open(new.slots[c].q) {
    } else if !old.slots.contains_key(c) {
        lemma_may_born(old, u, new, c, now);
    } else if new.slots[c] == old.slots[c] {
    } else if u is Transmit {
        assert(unit_step(old, u, new));
        assert(sent_ok(old, u->Transmit_slot, u->Transmit_now, new));
        if u->Transmit_slot == c {
            lemma_sent_shut(old, c, u->Transmit_now, new);
        }
    } else {
        // it was open before, so what was sent from then could be
        crate::wrote::lemma_led_heard(h, cfg, run, units, k);
        let w = crate::exact::led_of(run, units, k).0;
        assert(w.who.contains_key(c)) by {
            reveal(crate::lives::world_ok);
            assert(old.slots.dom().contains(c));
        }
        crate::wrote::lemma_led_heard(h, cfg, run, units, k + 1);
        let g = crate::exact::led_of(run, units, k + 1).0;
        assert(g.who.contains_key(c)) by {
            reveal(crate::lives::world_ok);
            assert(new.slots.dom().contains(c));
        }
        assert(crate::paths_run::open_led(run, units, k + 1, c));
        crate::paths_run::lemma_was_open(h, cfg, run, units, k, c);
        assert(paths_served(old.slots[c].q, now));
        if u is Pump {
            crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, k);
            assert(quictls::api_spec::qs_view::stash_on_path(old.slots[c].q)) by {
                reveal(crate::slot_paths::slots_on_paths);
            }
            lemma_may_pumped(old, u, new, c, now);
        } else {
            lemma_may_kept(old, u, new, c, now);
        }
    }
}

/// A slot the unit opened: a datagram's accept, whose connection has no wait yet.
#[verifier::spinoff_prover]
proof fn lemma_may_born(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, now: u64)
    requires
        unit_ok(old, u, new),
        dry_at(old, u),
        !old.slots.contains_key(c),
        new.slots.contains_key(c),
    ensures
        paths_served(new.slots[c].q, now),
{
    assert(unit_step(old, u, new));
    match u {
        Unit::Datagram { d, from, now: at, rnd } => {
            assert(dispatch_ok(old, d, from, at, rnd, new));
            assert(shell_route(old, d, from) == SpecRoute::NewInitial);
            assert(initial_ok(old, d, from, at, rnd, new));
            assert(accepted(old, d, from, at, rnd, new));
            let r = rand_keyed(rnd, old.cfg.reset_key);
            let (e, tp, ev) = choose|e: ConnId, tp: quic::tp::TransportParams, ev: Seq<AppEvent>|
                new.slots.contains_key(e) && !old.slots.contains_key(e) && quic::api_spec::p10a::tp_for(tp, old.cfg.params, token_od(old, d, from, at))
                    && #[trigger] accepted_ok(d, 0, at, r, tp, Some(new.slots[e].q), ev)
                    && new.slots[e].q.tls.cfg == old.cfg.chains && new.slots[e].addrs == Map::empty().insert(0, from) && new.slots[e].started == at
                    && units_frame(old, new, Some(e));
            assert(c == e);
            lemma_born_served(d, 0, at, r, tp, new.slots[c].q, ev, now);
        },
        _ => {},
    }
}

/// A backlog step: the stash's datagram, fed on its path.
#[verifier::spinoff_prover]
proof fn lemma_may_pumped(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, now: u64)
    requires
        unit_ok(old, u, new),
        u is Pump,
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        new.slots[c] != old.slots[c],
        quictls::api_spec::qs_view::stash_on_path(old.slots[c].q),
        paths_served(old.slots[c].q, now),
    ensures
        paths_served(new.slots[c].q, now),
{
    assert(unit_step(old, u, new));
    let (at, rnd) = (u->Pump_now, u->Pump_rnd);
    let (e, ev, prog) = choose|e: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
        old.backlog.contains(e) && old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] pump_step(
            old.slots[e].q, at, rnd, new.slots[e].q, ev, prog) && units_frame(old, new, Some(e)) && new.hist == old.hist;
    assert(e == c);
    quictls::qsg::feds::lemma_feds_pump(old.slots[c].q, at, rnd, new.slots[c].q, ev, prog);
    assert(new.slots[c].q.h3s.conn.paths.paths.wf()) by {
        reveal(pump_step);
        reveal(trs_lawful);
    }
    lemma_served_fed(old.slots[c].q, new.slots[c].q, quictls::api_spec::qs_step::stash_path(old.slots[c].q), 0, now);
}

/// Every other such unit on an open slot: a datagram is fed on its path, the rest leave the paths as they were.
#[verifier::spinoff_prover]
proof fn lemma_may_kept(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, now: u64)
    requires
        unit_ok(old, u, new),
        dry_at(old, u),
        !(u is Pump),
        !(u is Transmit),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        new.slots[c] != old.slots[c],
        conn_open(old.slots[c].q),
        conn_open(new.slots[c].q),
        paths_served(old.slots[c].q, now),
    ensures
        paths_served(new.slots[c].q, now),
{
    assert(unit_step(old, u, new));
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    match u {
        Unit::Datagram { d, from, now: at, rnd } => {
            assert(dispatch_ok(old, d, from, at, rnd, new));
            match shell_route(old, d, from) {
                SpecRoute::Existing(e) => {
                    assert(delivered(old, e, d, from, at, rnd, new));
                    assert(e == c);
                    let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                        path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(a, d, path, at, rnd, b, ev);
                    assert(conn_inv(a.v_conn_spec()) && conn_inv(b.v_conn_spec())) by {
                        reveal(receive_step);
                        reveal(both_kept);
                    }
                    assert(a.h3s.conn.rs is Some && b.h3s.conn.paths.paths.wf()) by {
                        reveal(trs_lawful);
                    }
                    quictls::qsg::feds::lemma_feds_receive(a, d, path, at, rnd, b, ev);
                    lemma_served_fed(a, b, Some(path), d.len(), now);
                },
                SpecRoute::Reset(e) => {
                    assert(e == c);
                    let tail = d.subrange(d.len() - 16, d.len() as int);
                    let ev = choose|ev: Seq<AppEvent>| #[trigger] quictls::api::qs_reset_step(a, tail, at, b, ev);
                    quictls::qsg::feds::lemma_feds_reset(a, tail, at, b, ev);
                },
                _ => {},
            }
        },
        Unit::Told { c: e, d, from, now: at } => {
            assert(crate::told_token::told_step(old, e, d, from, at, new));
            assert(e == c);
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] quictls::api::qs_reset_step(a, tail, at, b, ev);
            quictls::qsg::feds::lemma_feds_reset(a, tail, at, b, ev);
        },
        Unit::Slot { c: e } => {
            assert(slot_step(old, e, new));
            assert(e == c);
            assert(shell_moved(a, b));
            lemma_moved_paths(a, b);
        },
        Unit::Part { c: e, end, now: at } => {
            assert(e == c);
            assert(part_step(a, end, at, b));
        },
        _ => {},
    }
}

/// The shell's own calls keep the path table.
#[verifier::spinoff_prover]
proof fn lemma_moved_paths(a: quictls::api_spec::qs_view::SpecQuicServer, b: quictls::api_spec::qs_view::SpecQuicServer)
    requires
        shell_moved(a, b),
    ensures
        b.h3s.conn.paths.paths == a.h3s.conn.paths.paths,
{
    if exists|out: Seq<quic::route::CidUpdate>| #[trigger] quictls::api::qs_poll_cids_step(a, b, out) {
        let out = choose|out: Seq<quic::route::CidUpdate>| #[trigger] quictls::api::qs_poll_cids_step(a, b, out);
        quictls::qsg::feds::lemma_feds_shell(a, b, out, arbitrary(), arbitrary(), arbitrary(), arbitrary(), arbitrary(), arbitrary(), arbitrary(), 0);
    } else if shell_answered(a, b) {
        let (id, resp, fin, ev, rr) = choose|id: u64, resp: h3::message::SpecResponse, fin: bool, ev: Seq<AppEvent>,
            rr: Result<(), quic::h3_server_api::SendError>| #[trigger] quictls::api_spec::qs_step::respond_step(a, id, resp, fin, b, ev, rr)
                && quic::h3_server_api::h3s_next_req(a.h3s, id) && rr != Err::<(), quic::h3_server_api::SendError>(quic::h3_server_api::SendError::Busy);
        quictls::qsg::feds::lemma_feds_shell(a, b, arbitrary(), id, resp, arbitrary(), fin, ev, rr, arbitrary(), 0);
    } else {
        quictls::qsg::feds::lemma_feds_shell(a, b, arbitrary(), arbitrary(), arbitrary(), arbitrary(), arbitrary(), arbitrary(), arbitrary(), arbitrary(), 0);
    }
}

/// ... and a stretch of such units.
pub proof fn lemma_may_over(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, c: ConnId, now: u64)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i <= j <= units.len(),
        forall|k: int| i <= k < j ==> dry_at(run[k], #[trigger] units[k]),
        slot_may(run[i], c, now),
    ensures
        slot_may(run[j], c, now),
    decreases j - i,
{
    hide(server_ok_run);
    if i < j {
        lemma_may_over(h, cfg, run, units, i, j - 1, c, now);
        assert(dry_at(run[j - 1], units[j - 1]));
        lemma_may_step(h, cfg, run, units, j - 1, c, now);
    }
}

/// ... from a view to a later one of its run, by dry units.
pub proof fn lemma_may_after(
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    v: SpecServer,
    run2: Seq<SpecServer>,
    units2: Seq<Unit>,
    c: ConnId,
    now: u64,
)
    requires
        run.len() == units.len() + 1,
        run.len() <= run2.len(),
        run2.take(run.len() as int) == run,
        crate::compose::explained(v, run2, units2),
        dry(run2, units, units2),
        slot_may(run.last(), c, now),
    ensures
        slot_may(v, c, now),
{
    hide(server_ok_run);
    reveal(crate::compose::explained);
    reveal(dry);
    assert(run_ok(v.hist, v.cfg, run2, units2)) by {
        reveal(server_ok_run);
    }
    assert(run2.len() == units2.len() + 1) by {
        reveal(server_ok_run);
    }
    assert(run2.take(run.len() as int)[units.len() as int] == run2[units.len() as int]);
    lemma_may_over(v.hist, v.cfg, run2, units2, units.len() as int, units2.len() as int, c, now);
}

} // verus!
