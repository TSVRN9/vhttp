//! Every unit that gives a slot a datagram to read is one of `paths_heard::dg_case`, so `paths_all::open_carried` holds of every
//! run (row mm-rec-paths; docs/areas/cl-recpaths.md): a delivered one is on a path the slot had or on one its table has now, and a
//! pumped one starts no path.
use vstd::prelude::*;

use crate::dropped::{slot_sound, slots_sound};
use crate::exact::*;
use crate::home_unit::{hears, lemma_pumped_is};
use crate::lives::*;
use crate::master::*;
use crate::paths_agree::lemma_view_keys;
use crate::paths_all::{open_carried, quiet_unit};
use crate::paths_heard::{dg_case, dg_on, dg_path, heard_case, lemma_at_unit, new_case};
use crate::paths_pumped::pg_case;
use crate::paths_run::{idle_pump, lemma_was_open, open_led};
use crate::recs::lemma_slot_on;
use quic::api_spec::ld_run::ld_ok;
use vstd::set::*;
use crate::road_held::{all_hold, holds_active, lemma_hold_upto};
use crate::theorem::*;
use quic::api_spec::evict::path_slot;
use quic::datagram::PathId;
use quic::route::ConnId;
use quictls::api_spec::qs_step::{pump_step, receive_step};
use quic::h3s_event::AppEvent;

verus! {

/// The path the server is on has an address in the slot's table, at every view (`road_held`).
proof fn lemma_active_known(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        0 <= i < run.len(),
        run[i].slots.contains_key(c),
    ensures
        run[i].slots[c].addrs.contains_key(path_slot(run[i].slots[c].q.h3s.conn.paths.paths.active_spec())),
{
    lemma_hold_upto(h, cfg, run, units, i);
    assert(holds_active(run[i].slots[c].q));
    lemma_view_keys(h, cfg, run, units, i, c);
    let ps = run[i].slots[c].q.h3s.conn.paths.paths;
    let q = ps.active_spec();
    assert(run[i].slots[c].addrs.contains_key(q));
    quic::api_spec::conn_paths::lemma_conn_paths(run[i].slots[c].q.v_conn_spec());
    assert(path_slot(q) == q) by {
        reveal(crate::slot_paths::addrs_apart);
        assert(q < 16u64);
        assert(q % 16u64 == q) by (bit_vector)
            requires
                q < 16u64,
        ;
    }
}

/// A delivered datagram is on a path the slot had, or on one its table has now (RFC 9000 §9.3).
#[verifier::spinoff_prover]
proof fn lemma_dg_is(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Datagram,
        hears(run[i], units[i], run[i + 1], c),
    ensures
        dg_case(run, units, i, c),
{
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let from = u->Datagram_from;
    assert(delivered(old, c, u->Datagram_d, from, u->Datagram_now, u->Datagram_rnd, new)) by {
        reveal(hears);
    }
    lemma_active_known(h, cfg, run, units, i, c);
    let active = path_slot(old.slots[c].q.h3s.conn.paths.paths.active_spec());
    let (w, ev) = choose|w: PathId, ev: Seq<AppEvent>|
        path_of(old.slots[c], from, w, new.slots[c]) && #[trigger] receive_step(old.slots[c].q, u->Datagram_d, w, u->Datagram_now,
            u->Datagram_rnd, new.slots[c].q, ev);
    assert(new.slots[c].addrs.contains_key(active));
    if new.slots[c].addrs == old.slots[c].addrs {
        assert(heard_case(run, units, i, c));
    } else {
        assert(dg_on(old, u, new, c, w));
        let p = dg_path(old, u, new, c);
        assert(dg_on(old, u, new, c, p));
        assert(path_of(old.slots[c], from, p, new.slots[c]));
        if old.slots[c].addrs.contains_key(p) {
            assert(old.slots[c].addrs.insert(p, from) =~= old.slots[c].addrs);
        }
        assert(new_case(run, units, i, c));
    }
}

/// A pump of a kept datagram, of a connection open before and after it, starts no path (RFC 9002 §6).
#[verifier::spinoff_prover]
proof fn lemma_pg_is(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Pump,
        hears(run[i], units[i], run[i + 1], c),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.stash is Some,
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        pg_case(run, units, i, c),
{
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    assert(unit_ok(old, u, new) && unit_turn(old, u));
    lemma_pumped_is(old, u, new);
    assert(crate::exact::pumped(old, u, new).0 == c) by {
        reveal(hears);
    }
    assert(slot_sound(old.slots[c].q)) by {
        reveal(slots_sound);
    }
    lemma_active_known(h, cfg, run, units, i, c);
    let (e, ev, prog) = choose|e: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
        old.backlog.contains(e) && old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] pump_step(
            old.slots[e].q, u->Pump_now, u->Pump_rnd, new.slots[e].q, ev, prog) && units_frame(old, new, Some(e)) && new.hist == old.hist
            && new.route == old.route;
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let (a, b) = (p.h3s.conn, q.h3s.conn);
    assert(quic::api::conn::conn_inv(a)) by {
        reveal(slot_sound);
    }
    // of the pump's own slot it is `pump_step`; any other is as it was
    assert(quic::api::conn::conn_inv(b)) by {
        if e == c {
            reveal(pump_step);
        } else {
            assert(new.slots[c] == old.slots[c]);
        }
    }
    assert(a.rs is Some && ld_ok(b.ld)) by {
        reveal(quic::api::conn::conn_inv);
        reveal(quic::conn::conn_ld_ok);
    }
    lemma_slot_on(old, u, new, c);
    assert(b.ld.grew(a.ld)) by {
        if p == q {
            quic::api_spec::ld_run::lemma_by_refl(a.ld, arbitrary());
            reveal(quic::api_spec::ld_run::ld_by);
        } else {
            quictls::qsg::recs::lemma_on_grew(a, b);
        }
    }
    assert(new.slots[c].addrs == old.slots[c].addrs);
    assert(i + 1 < run.len());
    lemma_view_keys(h, cfg, run, units, i + 1, c);
    lemma_view_keys(h, cfg, run, units, i, c);
    assert forall|x: PathId| #[trigger] b.paths.paths.has(x) implies a.paths.paths.has(x) by {
        assert(new.slots[c].addrs.contains_key(x));
    }
    crate::paths_fresh::lemma_known_no_start(a, b);
}

/// No unit that gives a slot a datagram to read is outside `dg_case`.
#[verifier::spinoff_prover]
pub proof fn lemma_open_carried(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
    ensures
        open_carried(h, cfg, ls, run, units),
{
    hide(server_ok_run);
    reveal(open_carried);
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    assert forall|i: int, c: ConnId|
        0 <= i < units.len() && led_of(run, units, i).0.who.contains_key(c) && open_led(run, units, i + 1, c) && !quiet_unit(run, units, i, c)
            implies #[trigger] dg_case(run, units, i, c) by {
        lemma_heard_is_dg(h, cfg, run, units, i, c);
    }
}

/// A unit that reads a datagram for a slot that was there and stays open is a `dg_case`.
#[verifier::spinoff_prover]
pub proof fn lemma_heard_is_dg(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        open_led(run, units, i + 1, c),
        !quiet_unit(run, units, i, c),
    ensures
        dg_case(run, units, i, c),
{
    hide(server_ok_run);
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    lemma_was_open(h, cfg, run, units, i, c);
    assert(hears(run[i], units[i], run[i + 1], c));
    if units[i] is Datagram {
        lemma_dg_is(h, cfg, run, units, i, c);
    } else {
        assert(units[i] is Pump) by {
            reveal(hears);
        }
        assert(run[i].slots.contains_key(c)) by {
            lemma_at_unit(h, cfg, run, units, i);
        }
        assert(run[i].slots[c].q.stash is Some);
        lemma_pg_is(h, cfg, run, units, i, c);
    }
}

} // verus!
