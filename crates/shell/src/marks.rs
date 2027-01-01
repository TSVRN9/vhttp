//! RFC 9000 §5.1.1 from turn to turn: at every view between turns, an open connection short of a connection ID whose redraw
//! is not due was refused a draw and has not been heard from since (`redue::marked`, `lemma_marked_turn`), while every timer's
//! part of its draw was fresh. A due redraw needs no ground: the turn after may serve it (the work's connection is served
//! ahead of the work, not after it).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::compose::{explained, is_work, stretch, works_as};
use crate::exact::led_of;
#[cfg(verus_keep_ghost)]
use crate::master::packets_opened;
use crate::redue::*;
use crate::theorem::*;
use crate::io::RAND_POOL;
use crate::fair::Turn;

use quic::api_spec::conn_paths::{v_due, v_wants_id};
use quic::api_spec::conn_vocab::unfold::{lemma_unfold_v_redraw_term, lemma_unfold_v_timers_cover, lemma_unfold_v_timers_later};
use quic::route::ConnId;
use quictls::api_spec::qs_kp::qs_next_timeout_kp;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::redraw::*;
use crate::wake::served_calm;

verus! {

/// The timer of an open connection whose redraw's wait is over is due.
pub proof fn lemma_redraw_armed(q: SpecQuicServer, r: Option<u64>, now: u64)
    requires
        qs_next_timeout_kp(q, r),
        q.h3s.conn.v_phase_spec() is Open,
        q.h3s.conn.redraw_at < u64::MAX,
        q.h3s.conn.redraw_at <= now,
    ensures
        r matches Some(m) && m <= now,
{
    let c = q.h3s.conn;
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(c);
    lemma_unfold_v_timers_cover(c, r);
    lemma_unfold_v_redraw_term(c);
}


/// A unit that receives nothing leaves a connection's TLS where it was.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_tls(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        !(u is Datagram) && !(u is Pump),
    ensures
        new.slots[c].q.tls == old.slots[c].q.tls,
{
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    match u {
        Unit::Timer { now, rnd } => {
            let (e, ev) = choose|e: ConnId, ev: Seq<quic::h3s_event::AppEvent>|
                old.timers.contains_key(e) && old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] quictls::api_spec::qs_step::timeout_step(
                    old.slots[e].q, now, rnd.conn, new.slots[e].q, ev) && units_frame(old, new, Some(e));
            if e == c {
                reveal(quictls::api_spec::qs_step::timeout_step);
            }
        },
        Unit::Transmit { slot, now } => if slot == c {
            let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<quic::datagram::PathId>| #[trigger] sends_chain(old, slot, now, new, chain, paths);
            lemma_chain_tls(old, c, now, new, chain, paths, chain.len() - 1);
        },
        Unit::Slot { c: e } => if e == c {
            lemma_call_tls(a, b);
        },
        Unit::Part { c: e, end, now } => if e == c {
            assert(part_step(a, end, now, b));
        },
        Unit::Told { c: e, d, from, now } => if e == c {
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<quic::h3s_event::AppEvent>| #[trigger] quictls::api::qs_reset_step(a, tail, now, b, ev);
            reveal(quictls::api::qs_reset_step);
        },
        _ => {},
    }
}

proof fn lemma_call_tls(a: SpecQuicServer, b: SpecQuicServer)
    requires
        shell_moved(a, b),
    ensures
        b.tls == a.tls,
{
    reveal(quictls::api_spec::qs_step::respond_step);
}

/// A transmit unit and its poll open no connection again.
pub proof fn lemma_sent_shut(old: SpecServer, c: ConnId, now: u64, m: SpecServer, new: SpecServer)
    requires
        crate::theorem::sent_ok(old, c, now, m),
        crate::units::polled_on(m, c, new),
        !crate::theorem::conn_open(old.slots[c].q),
    ensures
        new.slots.contains_key(c) && !crate::theorem::conn_open(new.slots[c].q),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<quic::datagram::PathId>| #[trigger] sends_chain(old, c, now, m, chain, paths);
    lemma_chain_tls(old, c, now, m, chain, paths, chain.len() - 1);
    let out = choose|out: Seq<quic::route::CidUpdate>| #[trigger] quictls::api::qs_poll_cids_step(m.slots[c].q, new.slots[c].q, out);
    lemma_armed_poll(m.slots[c].q, new.slots[c].q, out);
}

proof fn lemma_chain_tls(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<quic::datagram::PathId>, m: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        new.hist.len() >= old.hist.len(),
        0 <= m < chain.len(),
    ensures
        chain[m].tls == chain[0].tls,
        chain[m].h3s.conn.redraw_at == chain[0].h3s.conn.redraw_at,
        chain[m].h3s.conn.v_phase_spec() is Open ==> chain[0].h3s.conn.v_phase_spec() is Open,
    decreases m,
{
    if m > 0 {
        lemma_chain_tls(old, c, now, new, chain, paths, m - 1);
        let k = new.hist.len() - old.hist.len();
        let n0 = old.hist.len() as int;
        if m - 1 < k {
            assert(sent_at(new.hist, n0, old.slots[c], now, paths, chain, m - 1));
            let e = new.hist[n0 + m - 1];
            lemma_armed_transmit(chain[m - 1], now, chain[m], Some(paths[m - 1]), e->Sent_bytes);
        } else if chain[m] != chain[m - 1] {
            assert(m == k + 1);
            lemma_armed_transmit(chain[k], now, chain[k + 1], None, Seq::empty());
        }
    }
}

/// A slot opened from view `a` to view `b`, with one unit of work between them at most, has not completed its handshake
/// at `b`: TLS has not, and only the datagram that opened it was taken in.
proof fn lemma_born_young(run: Seq<SpecServer>, units: Seq<Unit>, a: int, b: int, c: ConnId) -> (m: int)
    requires
        0 <= a <= b <= units.len(),
        run.len() == units.len() + 1,
        forall|i: int| a <= i < b ==> unit_ok(run[i], #[trigger] units[i], run[i + 1]),
        forall|i: int, j: int| a <= i < b && a <= j < b && is_work(#[trigger] units[i]) && is_work(#[trigger] units[j]) ==> i == j,
        !run[a].slots.contains_key(c),
        run[b].slots.contains_key(c),
    ensures
        a <= m < b,
        units[m] is Datagram,
        !(run[b].slots[c].q.tls.hs.phase is Complete),
    decreases b - a,
{
    let (old, u, new) = (run[b - 1], units[b - 1], run[b]);
    assert(unit_ok(old, u, new));
    if !old.slots.contains_key(c) {
        let (d, now, r, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
        quictls::qsg::born_unkeyed::lemma_born_incomplete(d, 0, now, r, tp, new.slots[c].q, ev);
        b - 1
    } else {
        let m = lemma_born_young(run, units, a, b - 1, c);
        assert(is_work(units[m]) && (u is Datagram || u is Pump ==> is_work(units[b - 1])));
        lemma_unit_tls(old, u, new, c);
        m
    }
}

/// From view `m` to view `k`, where the connection's log did not grow, no packet of it was logged.
#[verifier::spinoff_prover]
proof fn lemma_unheard(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, a: int, b: int, c: ConnId, i: int)
    requires
        run.len() == units.len() + 1,
        server_ok_run(h, cfg, run, units),
        0 <= a <= i < b < run.len(),
        present(run, a, b, c),
        run[b].slots[c].q.h3s.conn.rx_log.len() == run[a].slots[c].q.h3s.conn.rx_log.len(),
    ensures
        !heard(run[i], run[i + 1], c),
{
    hide(server_ok_run);
    lemma_present_part(run, a, b, a, i, c);
    lemma_present_part(run, a, b, i + 1, b, c);
    lemma_log_grows(h, cfg, run, units, a, i, c);
    lemma_log_grows(h, cfg, run, units, i + 1, b, c);
    reveal(heard);
}

proof fn lemma_present_join(run: Seq<SpecServer>, a: int, m: int, b: int, c: ConnId)
    requires
        present(run, a, m, c),
        present(run, m, b, c),
    ensures
        present(run, a, b, c),
{
    reveal(present);
}

proof fn lemma_present_part(run: Seq<SpecServer>, a: int, b: int, x: int, y: int, c: ConnId)
    requires
        present(run, a, b, c),
        a <= x <= y <= b,
    ensures
        present(run, x, y, c),
        run[x].slots.contains_key(c) && run[y].slots.contains_key(c),
{
    reveal(present);
}

/// The packets the life of slot `c` had taken by view `k`.
#[verifier::opaque]
spec fn opened_of(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> nat {
    let w = led_of(run, units, k).0;
    packets_opened(w.ls[w.who[c]].acts)
}

#[verifier::spinoff_prover]
proof fn lemma_rx_is(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        opened_of(run, units, k, c) == run[k].slots[c].q.h3s.conn.rx_log.len(),
{
    hide(server_ok_run);
    reveal(opened_of);
    crate::moves::lemma_run_len(h, cfg, run, units);
    crate::new_ids::lemma_opened_rx(h, cfg, run, units, k, c);
}

#[verifier::spinoff_prover]
proof fn lemma_opened_along(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, a: int, b: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= a <= b <= units.len(),
        present(run, a, b, c),
    ensures
        led_of(run, units, a).0.who.contains_key(c) && led_of(run, units, b).0.who.contains_key(c),
        opened_of(run, units, a, c) <= opened_of(run, units, b, c),
{
    hide(server_ok_run);
    reveal(opened_of);
    reveal(present);
    crate::new_ids::lemma_life_along(h, cfg, run, units, a, b, c);
    let (x, y) = (led_of(run, units, a).0, led_of(run, units, b).0);
    crate::new_ids::lemma_opened_grows(x.ls[x.who[c]].acts, y.ls[y.who[c]].acts);
}

/// The log of a slot that is there all along only grows.
#[verifier::spinoff_prover]
proof fn lemma_log_grows(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, a: int, b: int, c: ConnId)
    requires
        run.len() == units.len() + 1,
        server_ok_run(h, cfg, run, units),
        0 <= a <= b < run.len(),
        present(run, a, b, c),
    ensures
        run[a].slots[c].q.h3s.conn.rx_log.len() <= run[b].slots[c].q.h3s.conn.rx_log.len(),
{
    hide(server_ok_run);
    lemma_opened_along(h, cfg, run, units, a, b, c);
    lemma_rx_is(h, cfg, run, units, a, c);
    lemma_rx_is(h, cfg, run, units, b, c);
}

/// A record that stood at view `k - 1` stands at view `k`, where the connection is still there and no packet of it was logged.
#[verifier::spinoff_prover]
proof fn lemma_grounded_step(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        0 < k,
        grounded(run, units, k - 1, c),
        run[k].slots.contains_key(c),
        !heard(run[k - 1], run[k], c),
    ensures
        grounded(run, units, k, c),
{
    let j = choose|j: int| #[trigger] unheard_since(run, units, j, k - 1, c);
    reveal(unheard_since);
    assert(unheard_since(run, units, j, k, c));
}

/// Over the units of a turn whose timers all had fresh parts: a slot short and not due has its record.
#[verifier::spinoff_prover]
proof fn lemma_due_turn(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i0: int, k: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        0 <= i0 <= k < run.len(),
        marked(run, units, i0),
        fresh_timers(run, units, k),
        present(run, i0, k, c),
        run[k].slots.contains_key(c),
        short(run[k].slots[c].q),
        !v_due(run[k].slots[c].q.h3s.conn),
    ensures
        grounded(run, units, k, c),
    decreases k - i0,
{
    reveal(fresh_timers);
    if k == i0 {
        reveal(marked);
        assert(fresh_timers(run, units, i0));
    } else {
        let (old, u, new) = (run[k - 1], units[k - 1], run[k]);
        assert(unit_ok(old, u, new)) by {
            reveal(run_ok);
        }
        assert(run[i0].slots.contains_key(c) && present(run, i0, k - 1, c) && old.slots.contains_key(c)) by {
            reveal(present);
            assert(run[i0].slots.contains_key(c) && run[k - 1].slots.contains_key(c));
        }
        lemma_unit_due(old, u, new, c);
        assert(!heard(old, new, c));
        if refused(old, u, new, c) {
            assert(unheard_since(run, units, k - 1, k, c)) by {
                reveal(unheard_since);
            }
        } else {
            assert(short(old.slots[c].q) && !v_due(old.slots[c].q.h3s.conn)) by {
                reveal(v_due);
            }
            lemma_due_turn(h, cfg, run, units, i0, k - 1, c);
            lemma_grounded_step(run, units, k, c);
        }
    }
}

/// **One turn keeps the records.** The turn from view `i0` to view `i1` at clock `now`.
#[verifier::spinoff_prover]
pub proof fn lemma_marked_turn(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i0: int, i1: int, t: Turn)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i0 <= i1 < run.len(),
        marked(run, units, i0),
        stretch(run, units, i0, i1, Some(t)),
        // the connections of the view after have their own invariants
        forall|c: ConnId| #[trigger] run[i1].slots.contains_key(c) ==> crate::dropped::slot_sound(run[i1].slots[c].q),
    ensures
        marked(run, units, i1),
{
    reveal(fresh_timers);
    reveal(marked);
    assert forall|i: int| i0 <= i < i1 implies unit_ok(run[i], #[trigger] units[i], run[i + 1]) by {
        reveal(server_ok_run);
    }
    if fresh_timers(run, units, i1) {
        assert forall|c: ConnId| #[trigger] run[i1].slots.contains_key(c) && short(run[i1].slots[c].q) && !v_due(run[i1].slots[c].q.h3s.conn)
            implies grounded(run, units, i1, c) by {
            lemma_short_complete(run[i1].slots[c].q);
            if !run[i0].slots.contains_key(c) {
                assert forall|a: int, b: int| i0 <= a < i1 && i0 <= b < i1 && is_work(#[trigger] units[a]) && is_work(#[trigger] units[b]) implies a == b by {}
                let m = lemma_born_young(run, units, i0, i1, c);
            }
            lemma_there_all(run, units, i0, i1, c, t);
            lemma_due_turn(h, cfg, run, units, i0, i1, c);
        }
    }
}

/// A slot of the view before a turn, short of an ID after it, was there all along: one opened in the turn has not completed
/// its handshake.
#[verifier::spinoff_prover]
proof fn lemma_there_all(run: Seq<SpecServer>, units: Seq<Unit>, i0: int, i1: int, c: ConnId, t: Turn)
    requires
        run.len() == units.len() + 1,
        0 <= i0 <= i1 < run.len(),
        forall|i: int| i0 <= i < i1 ==> unit_ok(run[i], #[trigger] units[i], run[i + 1]),
        stretch(run, units, i0, i1, Some(t)),
        run[i0].slots.contains_key(c) && run[i1].slots.contains_key(c),
        run[i1].slots[c].q.tls.hs.phase is Complete,
    ensures
        present(run, i0, i1, c),
{
    reveal(present);
    assert forall|x: int| i0 <= x <= i1 implies (#[trigger] run[x]).slots.contains_key(c) by {
        if !run[x].slots.contains_key(c) {
            assert forall|a: int, b: int| x <= a < i1 && x <= b < i1 && is_work(#[trigger] units[a]) && is_work(#[trigger] units[b]) implies a == b by {}
            let m = lemma_born_young(run, units, x, i1, c);
        }
    }
}

/// An open connection short of an ID has completed its handshake.
proof fn lemma_short_complete(q: SpecQuicServer)
    requires
        short(q),
        crate::dropped::slot_sound(q),
    ensures
        q.tls.hs.phase is Complete,
{
    reveal(crate::dropped::slot_sound);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_live(q.h3s.conn, quic::payload::PacketKind::OneRtt);
}

proof fn lemma_hist_prefix(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, a: int, b: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= a <= b < run.len(),
    ensures
        run[a].hist.len() <= run[b].hist.len(),
        run[b].hist.take(run[a].hist.len() as int) == run[a].hist,
    decreases b - a,
{
    if a < b {
        lemma_hist_prefix(h, cfg, run, units, a, b - 1);
        assert(run[(b - 1) + 1].hist.take(run[b - 1].hist.len() as int) == run[b - 1].hist);
        assert(run[b - 1].hist.len() <= run[(b - 1) + 1].hist.len());
        assert(run[b].hist.take(run[a].hist.len() as int) =~= run[b - 1].hist.take(run[a].hist.len() as int));
    } else {
        assert(run[a].hist.take(run[a].hist.len() as int) =~= run[a].hist);
    }
}

/// The sends of a transmit unit move no redraw.
pub proof fn lemma_sent_redraw(old: SpecServer, c: ConnId, now: u64, m: SpecServer, new: SpecServer)
    requires
        sent_ok(old, c, now, m),
        crate::units::polled_on(m, c, new),
    ensures
        new.slots[c].q.h3s.conn.redraw_at == old.slots[c].q.h3s.conn.redraw_at,
        new.slots[c].q.h3s.conn.v_phase_spec() is Open ==> old.slots[c].q.h3s.conn.v_phase_spec() is Open,
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<quic::datagram::PathId>| #[trigger] sends_chain(old, c, now, m, chain, paths);
    lemma_chain_tls(old, c, now, m, chain, paths, chain.len() - 1);
    let (a, b) = (m.slots[c].q, new.slots[c].q);
    let out = choose|out: Seq<quic::route::CidUpdate>| #[trigger] quictls::api::qs_poll_cids_step(a, b, out);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(a.h3s.conn);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(b.h3s.conn);
}

/// A run that goes on from another starts with it.
pub proof fn lemma_ran_prefix(run0: Seq<SpecServer>, units0: Seq<Unit>, run: Seq<SpecServer>, units: Seq<Unit>, t: Option<Turn>)
    requires
        crate::compose::ran(run0, units0, run, units, t),
    ensures
        run0.len() == units0.len() + 1 && run.len() == units.len() + 1 && run0.len() <= run.len(),
        run.take(run0.len() as int) == run0,
        units.take(units0.len() as int) == units0,
{
    reveal(crate::compose::ran);
    reveal(crate::compose::ran_part);
}

/// The run `server::halves` was given: it ends with its turn's two observations, of the view before them (`run[k0]`).
pub open spec fn turn_start(run: Seq<SpecServer>, units: Seq<Unit>, v0: SpecServer) -> bool {
    let k0 = run.len() - 3;
    &&& 0 <= k0 && run.len() == units.len() + 1
    &&& run[k0] == v0 && run[k0 + 1].slots == v0.slots
    &&& units[k0] is Observe && units[k0 + 1] is Observe
}

// =====================================================================================================================
// Over a longer run, and the two kinds of step of the schedule (`fair::woven_at`)
// =====================================================================================================================
/// `run`, `units` go on from `run0`, `units0`.
pub open spec fn goes(run0: Seq<SpecServer>, units0: Seq<Unit>, run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    &&& run0.len() == units0.len() + 1 && run.len() == units.len() + 1 && run0.len() <= run.len()
    &&& run.take(run0.len() as int) == run0 && units.take(units0.len() as int) == units0
}

proof fn lemma_goes_at(run0: Seq<SpecServer>, units0: Seq<Unit>, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        goes(run0, units0, run, units),
    ensures
        forall|i: int| 0 <= i < run0.len() ==> #[trigger] run[i] == run0[i],
        forall|i: int| 0 <= i < units0.len() ==> #[trigger] units[i] == units0[i],
{
    assert forall|i: int| 0 <= i < run0.len() implies #[trigger] run[i] == run0[i] by {
        assert(run.take(run0.len() as int)[i] == run[i]);
    }
    assert forall|i: int| 0 <= i < units0.len() implies #[trigger] units[i] == units0[i] by {
        assert(units.take(units0.len() as int)[i] == units[i]);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_unheard_longer(run0: Seq<SpecServer>, units0: Seq<Unit>, run: Seq<SpecServer>, units: Seq<Unit>, j: int, k: int, c: ConnId)
    requires
        goes(run0, units0, run, units),
        0 <= k < run0.len(),
        unheard_since(run0, units0, j, k, c),
    ensures
        unheard_since(run, units, j, k, c),
{
    lemma_goes_at(run0, units0, run, units);
    reveal(unheard_since);
    assert forall|i: int| j < i < k implies !#[trigger] heard(run[i], run[i + 1], c) by {
        assert(run[i] == run0[i] && run[i + 1] == run0[i + 1]);
    }
    assert forall|i: int| j < i <= k implies (#[trigger] run[i]).slots.contains_key(c) by {
        assert(run[i] == run0[i]);
    }
}

/// The grounds at a view stand in a longer run.
#[verifier::spinoff_prover]
pub proof fn lemma_marked_longer(run0: Seq<SpecServer>, units0: Seq<Unit>, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        goes(run0, units0, run, units),
        0 <= k < run0.len(),
        marked(run0, units0, k),
    ensures
        marked(run, units, k),
{
    reveal(fresh_timers);
    lemma_goes_at(run0, units0, run, units);
    reveal(marked);
    if fresh_timers(run, units, k) {
        assert(fresh_timers(run0, units0, k)) by {
            assert forall|i: int| 0 <= i < k implies (#[trigger] units0[i] matches Unit::Timer { now, rnd } ==> crate::theorem::conn_fresh(
                run0[i].route, rnd.conn)) by {
                assert(units[i] == units0[i] && run[i] == run0[i]);
            }
        }
        assert forall|c: ConnId| #[trigger] run[k].slots.contains_key(c) && short(run[k].slots[c].q) && !v_due(run[k].slots[c].q.h3s.conn)
            implies grounded(run, units, k, c) by {
            assert(run[k] == run0[k]);
            assert(grounded(run0, units0, k, c));
            let j = choose|j: int| #[trigger] unheard_since(run0, units0, j, k, c);
            lemma_unheard_longer(run0, units0, run, units, j, k, c);
        }
    }
}

/// An open connection's clock is not past the server's.
#[verifier::spinoff_prover]
proof fn lemma_conn_now(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 < k <= units.len(),
        run[k].slots.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        run[k].slots[c].q.h3s.conn.now <= run[k].last_now,
{
    hide(server_ok_run);
    crate::moves::lemma_run_len(h, cfg, run, units);
    assert(present(run, k, k, c)) by {
        reveal(present);
    }
    lemma_opened_along(h, cfg, run, units, k, k, c);
    crate::wrote::lemma_led_recs(h, cfg, run, units, k - 1);
    let w = led_of(run, units, k).0;
    assert(crate::recs::recs_told(run[k], w));
    assert(crate::recs::conn_rec(run[k].hist, w.ls[w.who[c]].acts, run[k].slots[c].q.h3s.conn, run[k].slots[c].addrs, run[k].last_now));
    reveal(crate::recs::conn_rec);
}

/// **A turn keeps the grounds**, from the run `run0` it began with to the one it left.
#[verifier::spinoff_prover]
pub proof fn lemma_turn_marked(
    run0: Seq<SpecServer>,
    units0: Seq<Unit>,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    v0: SpecServer,
    v2: SpecServer,
    v: SpecServer,
    k2: int,
    e1: Ev,
    e2: Ev,
    t: Turn,
)
    requires
        goes(run0, units0, run, units),
        run0.last() == v0,
        explained(v, run, units),
        crate::fair::view_sound(v),
        stretch(run, units, run0.len() - 1, run.len() - 1, Some(t)),
        v2.hist == v0.hist.push(e1).push(e2),
        0 <= k2 < run.len() && run[k2] == v2,
        turn_events_ok(v0.hist, v.hist, v0.last_now),
        e1 matches Ev::Clock { now, .. } && now == v.last_now,
        e2 matches Ev::Rand { bytes } && bytes.len() == crate::io::RAND_DRAW,
        marked(run0, units0, run0.len() - 1),
    ensures
        marked(run, units, run.len() - 1),
{
    lemma_goes_at(run0, units0, run, units);
    assert(run.last() == v && server_ok_run(v.hist, v.cfg, run, units)) by {
        reveal(crate::compose::explained);
    }
    assert(run_ok(v.hist, v.cfg, run, units)) by {
        reveal(server_ok_run);
    }
    assert(v.hist.len() >= v2.hist.len() && v.hist.take(v2.hist.len() as int) == v2.hist) by {
        lemma_hist_prefix(v.hist, v.cfg, run, units, k2, run.len() - 1);
    }
    assert(v0.last_now <= v.last_now) by {
        let n = v0.hist.len() as int;
        assert(v.hist.take(v2.hist.len() as int)[n] == v.hist[n] && v2.hist[n] == e1);
    }
    let (i0, i1, now) = (run0.len() - 1, run.len() - 1, v.last_now);
    lemma_marked_longer(run0, units0, run, units, i0);
    assert(run[i0] == v0);
    assert forall|c: ConnId| #[trigger] run[i1].slots.contains_key(c) implies crate::dropped::slot_sound(run[i1].slots[c].q) by {
        assert(run[i1] == v);
        assert(v.slots.contains_key(c));
        reveal(crate::dropped::slots_sound);
    }
    lemma_marked_turn(v.hist, v.cfg, run, units, i0, i1, t);
}

/// **A step between turns keeps the grounds** (`Server::part`, `Server::stop`): the turn's argument, over its units.
#[verifier::spinoff_prover]
pub proof fn lemma_asided_marked(run0: Seq<SpecServer>, units0: Seq<Unit>, run: Seq<SpecServer>, units: Seq<Unit>, v0: SpecServer, v: SpecServer)
    requires
        goes(run0, units0, run, units),
        run0.last() == v0,
        explained(v, run, units),
        crate::dropped::slots_sound(v),
        stretch(run, units, run0.len() - 1, run.len() - 1, Some(crate::fair::aside())),
        marked(run0, units0, run0.len() - 1),
    ensures
        marked(run, units, run.len() - 1),
{
    let (i0, i1) = (run0.len() - 1, run.len() - 1);
    lemma_marked_longer(run0, units0, run, units, i0);
    assert(run.last() == v && server_ok_run(v.hist, v.cfg, run, units)) by {
        reveal(crate::compose::explained);
    }
    assert(run_ok(v.hist, v.cfg, run, units)) by {
        reveal(server_ok_run);
    }
    assert forall|c: ConnId| #[trigger] run[i1].slots.contains_key(c) implies crate::dropped::slot_sound(run[i1].slots[c].q) by {
        assert(run[i1] == v);
        assert(v.slots.contains_key(c));
        reveal(crate::dropped::slots_sound);
    }
    lemma_marked_turn(v.hist, v.cfg, run, units, i0, i1, crate::fair::aside());
}

/// The boot has no connection.
pub proof fn lemma_marked_boot(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        run.len() > 0 && run.last() == v,
        v.slots == Map::<ConnId, SpecSlot>::empty(),
    ensures
        marked(run, units, run.len() - 1),
{
    reveal(marked);
}

} // verus!
