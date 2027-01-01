//! RFC 9000 §5.1.1 from turn to turn: at every view between turns, an open connection short of a connection ID whose redraw
//! is due has a record of the draw that left it so (`redue::marked`), from what each turn leaves (`redue::turn_left`,
//! `lemma_marked_turn`). The one that is not due was refused a draw and has not been heard from since (`lemma_due_turn`), or the turn
//! recorded why a timer's part of its draw was not fresh (`redue::stales_noted`).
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
    if exists|j: int| #[trigger] unheard_since(run, units, j, k - 1, c) {
        let j = choose|j: int| #[trigger] unheard_since(run, units, j, k - 1, c);
        reveal(unheard_since);
        assert(unheard_since(run, units, j, k, c));
    } else {
        let (k0, j) = choose|k0: int, j: int| #[trigger] left_by(run, units, k0, j, k - 1, c);
        let q = run[k0].hist.len() + 1int;
        lemma_left_parts(run, units, k0, j, k - 1, c);
        lemma_noted_later(run, units, k0, j, k - 1, k);
        assert(present(run, k0, k, c)) by {
            reveal(present);
            assert forall|x: int| k0 <= x <= k implies (#[trigger] run[x]).slots.contains_key(c) by {
                if x < k {
                    assert(run[x].slots.contains_key(c));
                }
            }
        }
        assert forall|i: int| j < i < k implies #[trigger] heard(run[i], run[i + 1], c) ==> turn_draw(run[i + 1].hist, q) by {
            if i == k - 1 {
                assert((k - 1) + 1 == k);
            }
        }
        lemma_left_intro(run, units, k0, j, k, c);
    }
}

/// Over the units of a turn whose timers all had fresh parts: a slot short and not due has its record.
#[verifier::spinoff_prover]
proof fn lemma_due_turn(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i0: int, k: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        0 <= i0 <= k < run.len(),
        marked(run, units, i0),
        forall|j: int| i0 <= j < k ==> !#[trigger] stale_at(run, units, j),
        run[k].slots.contains_key(c),
        short(run[k].slots[c].q),
        !v_due(run[k].slots[c].q.h3s.conn),
    ensures
        grounded(run, units, k, c),
    decreases k - i0,
{
    if k == i0 {
        reveal(marked);
    } else {
        let (old, u, new) = (run[k - 1], units[k - 1], run[k]);
        assert(unit_ok(old, u, new)) by {
            reveal(run_ok);
        }
        assert(!stale_at(run, units, k - 1));
        if !old.slots.contains_key(c) {
            let (d, now, r, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
            lemma_armed_accept(d, 0, now, r, tp, new.slots[c].q, ev);
        } else {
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
}

/// The slot of `lemma_marked_turn` that is not due at the turn's end.
#[verifier::spinoff_prover]
proof fn lemma_marked_undue(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i0: int, i1: int, t: Turn, c: ConnId)
    requires
        run.len() == units.len() + 1,
        turn_draw(run[i1].hist, run[i0].hist.len() + 1int),
        run_ok(h, cfg, run, units),
        0 <= i0 <= i1 < run.len(),
        marked(run, units, i0),
        stales_noted(run, units, i0, i1),
        stretch(run, units, i0, i1, Some(t)),
        run[i1].slots.contains_key(c),
        crate::dropped::slot_sound(run[i1].slots[c].q),
        short(run[i1].slots[c].q),
        !v_due(run[i1].slots[c].q.h3s.conn),
    ensures
        grounded(run, units, i1, c),
{
    if exists|j: int| i0 <= j < i1 && #[trigger] stale_at(run, units, j) {
        reveal(stales_noted);
        assert(forall|i: int| i0 <= i < i1 ==> unit_ok(run[i], #[trigger] units[i], run[i + 1])) by {
            reveal(run_ok);
        }
        lemma_short_complete(run[i1].slots[c].q);
        if !run[i0].slots.contains_key(c) {
            assert forall|a: int, b: int| i0 <= a < i1 && i0 <= b < i1 && is_work(#[trigger] units[a]) && is_work(#[trigger] units[b]) implies a == b by {}
            let m = lemma_born_young(run, units, i0, i1, c);
        }
        lemma_there_all(run, units, i0, i1, c, t);
        lemma_close_new(h, cfg, run, units, i0, i1, c);
    } else {
        lemma_due_turn(h, cfg, run, units, i0, i1, c);
    }
}

/// **One turn keeps the records.** The turn from view `i0` to view `i1` at clock `now`.
#[verifier::spinoff_prover]
pub proof fn lemma_marked_turn(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i0: int, i1: int, now: u64, t: Turn)
    requires
        turn_draw(run[i1].hist, run[i0].hist.len() + 1int),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i0 <= i1 < run.len(),
        marked(run, units, i0),
        turn_left(run, units, i0, i1, now),
        stales_noted(run, units, i0, i1),
        stretch(run, units, i0, i1, Some(t)),
        // the connections of the view after have their own invariants, and clocks no later than the turn's
        forall|c: ConnId| #[trigger] run[i1].slots.contains_key(c) ==> crate::dropped::slot_sound(run[i1].slots[c].q)
            && (run[i1].slots[c].q.h3s.conn.v_phase_spec() is Open ==> run[i1].slots[c].q.h3s.conn.now <= now),
    ensures
        marked(run, units, i1),
{
    reveal(marked);
    assert forall|c: ConnId| #[trigger] run[i1].slots.contains_key(c) && short(run[i1].slots[c].q) implies grounded(run, units, i1, c) by {
        if v_due(run[i1].slots[c].q.h3s.conn) {
            lemma_marked_slot(h, cfg, run, units, i0, i1, now, t, c);
        } else {
            lemma_marked_undue(h, cfg, run, units, i0, i1, t, c);
        }
    }
}

/// The slot of `lemma_marked_slot`: there all along, and carried over the turn or recorded in it.
#[verifier::spinoff_prover]
proof fn lemma_marked_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i0: int, i1: int, now: u64, t: Turn, c: ConnId)
    requires
        run.len() == units.len() + 1,
        run_ok(h, cfg, run, units),
        0 <= i0 <= i1 < run.len(),
        turn_left(run, units, i0, i1, now),
        stretch(run, units, i0, i1, Some(t)),
        run[i1].slots.contains_key(c),
        crate::dropped::slot_sound(run[i1].slots[c].q),
        short(run[i1].slots[c].q),
        v_due(run[i1].slots[c].q.h3s.conn),
        run[i1].slots[c].q.h3s.conn.now <= now,
    ensures
        run[i0].slots.contains_key(c),
        present(run, i0, i1, c),
        carried(run[i0], run[i1], c) || exists|j: int| #[trigger] noted(run, units, i0, j, i1),
{
    let q1 = run[i1].slots[c].q;
    assert(q1.tls.hs.phase is Complete && wait_over(run[i1], c, now)) by {
        reveal(v_due);
        lemma_short_complete(q1);
    }
    assert(forall|i: int| i0 <= i < i1 ==> unit_ok(run[i], #[trigger] units[i], run[i + 1])) by {
        reveal(run_ok);
    }
    if !run[i0].slots.contains_key(c) {
        assert forall|a: int, b: int| i0 <= a < i1 && i0 <= b < i1 && is_work(#[trigger] units[a]) && is_work(#[trigger] units[b]) implies a == b by {}
        let m = lemma_born_young(run, units, i0, i1, c);
    }
    lemma_there_all(run, units, i0, i1, c, t);
    reveal(turn_left);
}

/// A slot carried over a turn was short and due before it, and its log is as it was.
proof fn lemma_carried(a: SpecServer, b: SpecServer, c: ConnId)
    requires
        carried(a, b, c),
        short(b.slots[c].q),
        v_due(b.slots[c].q.h3s.conn),
    ensures
        a.slots.contains_key(c),
        short(a.slots[c].q) && v_due(a.slots[c].q.h3s.conn),
        b.slots[c].q.h3s.conn.rx_log.len() == a.slots[c].q.h3s.conn.rx_log.len(),
{
}

/// What was carried over the turn had its record, and what was recorded in it has one.
#[verifier::spinoff_prover]
proof fn lemma_close_old(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i0: int, i1: int, c: ConnId)
    requires
        run.len() == units.len() + 1,
        server_ok_run(h, cfg, run, units),
        0 <= i0 <= i1 < run.len(),
        marked(run, units, i0),
        run[i0].slots.contains_key(c),
        short(run[i0].slots[c].q),
        present(run, i0, i1, c),
        run[i1].slots[c].q.h3s.conn.rx_log.len() == run[i0].slots[c].q.h3s.conn.rx_log.len(),
    ensures
        grounded(run, units, i1, c),
{
    hide(server_ok_run);
    assert(grounded(run, units, i0, c)) by {
        reveal(marked);
    }
    if exists|j: int| #[trigger] unheard_since(run, units, j, i0, c) {
        let j = choose|j: int| #[trigger] unheard_since(run, units, j, i0, c);
        lemma_unheard_on(h, cfg, run, units, j, i0, i1, c);
    } else {
        let (k0, j) = choose|k0: int, j: int| #[trigger] left_by(run, units, k0, j, i0, c);
        lemma_left_on(h, cfg, run, units, k0, j, i0, i1, c);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_close_new(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i0: int, i1: int, c: ConnId)
    requires
        run.len() == units.len() + 1,
        turn_draw(run[i1].hist, run[i0].hist.len() + 1int),
        run_ok(h, cfg, run, units),
        0 <= i0 <= i1 < run.len(),
        present(run, i0, i1, c),
        exists|j: int| #[trigger] noted(run, units, i0, j, i1),
    ensures
        exists|k0: int, j: int| #[trigger] left_by(run, units, k0, j, i1, c),
{
    let j = choose|j: int| #[trigger] noted(run, units, i0, j, i1);
    lemma_left_new(h, cfg, run, units, i0, j, i1, c);
}

#[verifier::spinoff_prover]
proof fn lemma_marked_slot(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i0: int, i1: int, now: u64, t: Turn, c: ConnId)
    requires
        run.len() == units.len() + 1,
        turn_draw(run[i1].hist, run[i0].hist.len() + 1int),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i0 <= i1 < run.len(),
        marked(run, units, i0),
        turn_left(run, units, i0, i1, now),
        stretch(run, units, i0, i1, Some(t)),
        run[i1].slots.contains_key(c),
        crate::dropped::slot_sound(run[i1].slots[c].q),
        run[i1].slots[c].q.h3s.conn.now <= now,
        short(run[i1].slots[c].q),
        v_due(run[i1].slots[c].q.h3s.conn),
    ensures
        grounded(run, units, i1, c),
{
    lemma_marked_there(h, cfg, run, units, i0, i1, now, t, c);
    if exists|j: int| #[trigger] noted(run, units, i0, j, i1) {
        lemma_close_new(h, cfg, run, units, i0, i1, c);
    } else {
        lemma_carried(run[i0], run[i1], c);
        lemma_close_old(h, cfg, run, units, i0, i1, c);
    }
}

/// A refused draw unheard since stands over a stretch in which the connection was not heard from.
#[verifier::spinoff_prover]
proof fn lemma_unheard_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, j: int, i0: int, i1: int, c: ConnId)
    requires
        run.len() == units.len() + 1,
        server_ok_run(h, cfg, run, units),
        0 <= i0 <= i1 < run.len(),
        unheard_since(run, units, j, i0, c),
        present(run, i0, i1, c),
        run[i1].slots[c].q.h3s.conn.rx_log.len() == run[i0].slots[c].q.h3s.conn.rx_log.len(),
    ensures
        unheard_since(run, units, j, i1, c),
{
    hide(server_ok_run);
    lemma_unheard_all(h, cfg, run, units, i0, i1, c);
    reveal(unheard_since);
    reveal(present);
}

/// A unit of a stopping server's step on a connection takes no slot in, and leaves a connection that is short of an ID short
/// before it, with the log it had.
#[verifier::spinoff_prover]
proof fn lemma_aside_unit(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        u is Observe || u is Part || u is Transmit || u is Slot || u is Deferred || u is Told,
        new.slots.contains_key(c),
    ensures
        old.slots.contains_key(c),
        short(new.slots[c].q) ==> short(old.slots[c].q) && new.slots[c].q.h3s.conn.rx_log == old.slots[c].q.h3s.conn.rx_log,
{
    match u {
        Unit::Told { c: e, d, from, now } => {
            assert(old.slots.contains_key(c)) by {
                if e != c {
                    assert(new.slots.contains_key(c) <==> old.slots.contains_key(c));
                }
            }
            if e == c {
                let (a, b) = (old.slots[c].q, new.slots[c].q);
                let tail = d.subrange(d.len() - 16, d.len() as int);
                let ev = choose|ev: Seq<quic::h3s_event::AppEvent>| #[trigger] quictls::api::qs_reset_step(a, tail, now, b, ev);
                lemma_armed_reset(a, tail, now, b, ev);
                reveal(quictls::resets::quiet);
                assert(!(b.h3s.conn.v_phase_spec() is Open));
            } else {
                assert(new.slots[c] == old.slots[c]);
            }
        },
        Unit::Part { c: e, end, now } => {
            assert(old.slots.contains_key(c)) by {
                if e != c {
                    assert(new.slots.contains_key(c) <==> old.slots.contains_key(c));
                }
            }
            if e == c {
                let (a, b) = (old.slots[c].q, new.slots[c].q);
                assert(part_step(a, end, now, b));
                lemma_part_short(a, end, now, b);
            }
        },
        Unit::Slot { c: e } => {
            lemma_slot_keys(old, e, new);
            if e == c {
                lemma_call_short(old.slots[c].q, new.slots[c].q);
            } else {
                assert(new.slots[c] == old.slots[c]) by {
                    assert(slot_step(old, e, new));
                }
            }
        },
        Unit::Transmit { slot, now } => {
            assert(old.slots.contains_key(c)) by {
                if slot != c {
                    assert(new.slots.contains_key(c) <==> old.slots.contains_key(c));
                }
            }
            if slot == c {
                let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<quic::datagram::PathId>| #[trigger] sends_chain(old, slot, now, new, chain, paths);
                lemma_chain_short(old, c, now, new, chain, paths, chain.len() - 1);
            }
        },
        _ => {},
    }
}

/// The shell's own calls receive nothing and leave no ID wanted that was not.
proof fn lemma_call_short(a: SpecQuicServer, b: SpecQuicServer)
    requires
        shell_moved(a, b),
    ensures
        short(b) ==> short(a) && b.h3s.conn.rx_log == a.h3s.conn.rx_log,
{
    if exists|out: Seq<quic::route::CidUpdate>| #[trigger] quictls::api::qs_poll_cids_step(a, b, out) {
        let out = choose|out: Seq<quic::route::CidUpdate>| #[trigger] quictls::api::qs_poll_cids_step(a, b, out);
        lemma_armed_poll(a, b, out);
    } else if quictls::api::qs_retire_step(a, b) {
        lemma_armed_retire(a, b);
    } else if quictls::api::qs_count_step(a, b) {
        lemma_armed_count(a, b);
    } else {
        let (id, resp, fin, ev, r) = choose|id: u64, resp: h3::message::SpecResponse, fin: bool, ev: Seq<quic::h3s_event::AppEvent>, r: Result<(), quic::h3_server_api::SendError>|
            #[trigger] quictls::api_spec::qs_step::respond_step(a, id, resp, fin, b, ev, r);
        lemma_armed_respond(a, id, resp, fin, b, ev, r);
    }
}

proof fn lemma_part_short(a: SpecQuicServer, end: bool, now: u64, b: SpecQuicServer)
    requires
        part_step(a, end, now, b),
    ensures
        short(b) ==> short(a) && b.h3s.conn.rx_log == a.h3s.conn.rx_log,
{
    if !end && a.h3s.started && conn_open(a) && exists|ev: Seq<quic::h3s_event::AppEvent>| #[trigger] quictls::api::qs_goaway_step(a, b, ev) {
        let ev = choose|ev: Seq<quic::h3s_event::AppEvent>| #[trigger] quictls::api::qs_goaway_step(a, b, ev);
        lemma_armed_goaway(a, b, ev);
    }
}

proof fn lemma_chain_short(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<quic::datagram::PathId>, m: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        new.hist.len() >= old.hist.len(),
        0 <= m < chain.len(),
    ensures
        short(chain[m]) ==> short(chain[0]) && chain[m].h3s.conn.rx_log == chain[0].h3s.conn.rx_log,
        chain[m].h3s.conn.rx_log == chain[0].h3s.conn.rx_log,
    decreases m,
{
    if m > 0 {
        lemma_chain_short(old, c, now, new, chain, paths, m - 1);
        let k = new.hist.len() - old.hist.len();
        let n0 = old.hist.len() as int;
        if m - 1 < k {
            assert(sent_at(new.hist, n0, old.slots[c], now, paths, chain, m - 1));
            let e = new.hist[n0 + m - 1];
            lemma_sent_wants(chain[m - 1], now, chain[m], Some(paths[m - 1]), e->Sent_bytes);
            lemma_armed_transmit(chain[m - 1], now, chain[m], Some(paths[m - 1]), e->Sent_bytes);
        } else if chain[m] != chain[m - 1] {
            assert(m == k + 1);
            lemma_sent_wants(chain[k], now, chain[k + 1], None, Seq::empty());
            lemma_armed_transmit(chain[k], now, chain[k + 1], None, Seq::empty());
        }
    }
}

/// Such units from view `a` to view `b`: a connection short of an ID at `b` was there all along, and at `a` short with the
/// same log.
#[verifier::spinoff_prover]
proof fn lemma_aside_stretch(run: Seq<SpecServer>, units: Seq<Unit>, a: int, b: int, c: ConnId)
    requires
        run.len() == units.len() + 1,
        0 <= a <= b < run.len(),
        forall|i: int| a <= i < b ==> unit_ok(run[i], #[trigger] units[i], run[i + 1]) && (units[i] is Observe || units[i] is Part || units[i] is Transmit || units[i] is Slot || units[i] is Deferred
            || units[i] is Told),
        run[b].slots.contains_key(c),
        short(run[b].slots[c].q),
    ensures
        present(run, a, b, c),
        short(run[a].slots[c].q),
        run[b].slots[c].q.h3s.conn.rx_log.len() == run[a].slots[c].q.h3s.conn.rx_log.len(),
    decreases b - a,
{
    reveal(present);
    if a < b {
        assert(unit_ok(run[b - 1], units[b - 1], run[b]));
        lemma_aside_unit(run[b - 1], units[b - 1], run[b], c);
        lemma_aside_stretch(run, units, a, b - 1, c);
    }
}

/// **A stopping server's step keeps the grounds** (`redue::marked`): it takes no slot in, logs no packet and leaves no ID
/// wanted that was not.
#[verifier::spinoff_prover]
pub proof fn lemma_marked_aside(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i0: int, i1: int)
    requires
        run.len() == units.len() + 1,
        server_ok_run(h, cfg, run, units),
        0 <= i0 <= i1 < run.len(),
        forall|i: int| i0 <= i < i1 ==> unit_ok(run[i], #[trigger] units[i], run[i + 1]) && (units[i] is Observe || units[i] is Part || units[i] is Transmit || units[i] is Slot || units[i] is Deferred
            || units[i] is Told),
        marked(run, units, i0),
    ensures
        marked(run, units, i1),
{
    hide(server_ok_run);
    reveal(marked);
    assert forall|c: ConnId| #[trigger] run[i1].slots.contains_key(c) && short(run[i1].slots[c].q) implies grounded(run, units, i1, c) by {
        lemma_aside_stretch(run, units, i0, i1, c);
        assert(run[i0].slots.contains_key(c)) by {
            reveal(present);
        }
        lemma_close_old(h, cfg, run, units, i0, i1, c);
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

/// `left_by` from its parts.
proof fn lemma_left_intro(run: Seq<SpecServer>, units: Seq<Unit>, k0: int, j: int, k: int, c: ConnId)
    requires
        noted(run, units, k0, j, k),
        present(run, k0, k, c),
        forall|i: int| j < i < k ==> #[trigger] heard(run[i], run[i + 1], c) ==> turn_draw(run[i + 1].hist, run[k0].hist.len() + 1int),
    ensures
        left_by(run, units, k0, j, k, c),
{
    hide(noted);
    hide(turn_draw);
    reveal(left_by);
}

/// And its parts.
proof fn lemma_left_parts(run: Seq<SpecServer>, units: Seq<Unit>, k0: int, j: int, k: int, c: ConnId)
    requires
        left_by(run, units, k0, j, k, c),
    ensures
        noted(run, units, k0, j, k),
        present(run, k0, k, c),
        forall|i: int| j < i < k ==> #[trigger] heard(run[i], run[i + 1], c) ==> turn_draw(run[i + 1].hist, run[k0].hist.len() + 1int),
{
    hide(noted);
    hide(turn_draw);
    reveal(left_by);
}

/// A turn's record stands at every later view.
proof fn lemma_noted_later(run: Seq<SpecServer>, units: Seq<Unit>, k0: int, j: int, a: int, b: int)
    requires
        noted(run, units, k0, j, a),
        a <= b,
    ensures
        noted(run, units, k0, j, b),
        0 <= k0 && k0 + 2 <= j < a,
        j < units.len(),
        turn_draw(run[j].hist, run[k0].hist.len() + 1int),
{
    reveal(noted);
    reveal(turn_draw);
}

/// Over a stretch in which its log did not grow, a connection was not heard from.
#[verifier::spinoff_prover]
proof fn lemma_unheard_all(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, a: int, b: int, c: ConnId)
    requires
        run.len() == units.len() + 1,
        server_ok_run(h, cfg, run, units),
        0 <= a <= b < run.len(),
        present(run, a, b, c),
        run[b].slots[c].q.h3s.conn.rx_log.len() == run[a].slots[c].q.h3s.conn.rx_log.len(),
    ensures
        forall|i: int| a <= i < b ==> !#[trigger] heard(run[i], run[i + 1], c),
{
    hide(server_ok_run);
    assert forall|i: int| a <= i < b implies !#[trigger] heard(run[i], run[i + 1], c) by {
        lemma_unheard(h, cfg, run, units, a, b, c, i);
    }
}

/// A record stands over a stretch in which the connection was not heard from.
#[verifier::spinoff_prover]
proof fn lemma_left_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k0: int, j: int, i0: int, i1: int, c: ConnId)
    requires
        run.len() == units.len() + 1,
        server_ok_run(h, cfg, run, units),
                0 <= i0 <= i1 < run.len(),
        left_by(run, units, k0, j, i0, c),
        present(run, i0, i1, c),
        run[i1].slots[c].q.h3s.conn.rx_log.len() == run[i0].slots[c].q.h3s.conn.rx_log.len(),
    ensures
        left_by(run, units, k0, j, i1, c),
{
    hide(turn_draw);
    hide(server_ok_run);
    let q = run[k0].hist.len() + 1int;
    lemma_left_parts(run, units, k0, j, i0, c);
    lemma_noted_later(run, units, k0, j, i0, i1);
    lemma_unheard_all(h, cfg, run, units, i0, i1, c);
    lemma_present_join(run, k0, i0, i1, c);
    lemma_left_intro(run, units, k0, j, i1, c);
}

/// What the turn itself recorded is a record of each of its slots.
proof fn lemma_left_new(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i0: int, j: int, i1: int, c: ConnId)
    requires
        run.len() == units.len() + 1,
        run_ok(h, cfg, run, units),
        0 <= i0 <= i1 < run.len(),
        noted(run, units, i0, j, i1),
        turn_draw(run[i1].hist, run[i0].hist.len() + 1int),
        present(run, i0, i1, c),
    ensures
        left_by(run, units, i0, j, i1, c),
{
    hide(run_ok);
    lemma_noted_later(run, units, i0, j, i1, i1);
    let q = run[i0].hist.len() + 1int;
    assert forall|i: int| j < i < i1 implies #[trigger] heard(run[i], run[i + 1], c) ==> turn_draw(run[i + 1].hist, q) by {
        lemma_draw_latest(h, cfg, run, units, j, i + 1, i1, q);
    }
    lemma_left_intro(run, units, i0, j, i1, c);
}

/// A draw that is still the latest at view `b` was so at every view from the one that had it.
proof fn lemma_draw_latest(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, a: int, x: int, b: int, q: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= a <= x <= b < run.len(),
        turn_draw(run[a].hist, q),
        turn_draw(run[b].hist, q),
    ensures
        turn_draw(run[x].hist, q),
{
    lemma_hist_prefix(h, cfg, run, units, a, x);
    lemma_hist_prefix(h, cfg, run, units, x, b);
    let (ha, hx, hb) = (run[a].hist, run[x].hist, run[b].hist);
    assert(hx.take(ha.len() as int)[q] == hx[q] && hx.take(ha.len() as int)[q - 1] == hx[q - 1]);
    assert forall|i: int| q < i < hx.len() implies !(#[trigger] hx[i] is Rand) && !(hx[i] is Clock) by {
        assert(hb.take(hx.len() as int)[i] == hb[i]);
    }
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

/// An armed timer of a slot whose wait is over is due.
pub proof fn lemma_wait_due(v: SpecServer, c: ConnId, now: u64)
    requires
        crate::wake::timers_armed(v),
        wait_over(v, c, now),
    ensures
        crate::units::slot_due(v, c, now),
{
    assert(crate::wake::armed(v, c));
    lemma_redraw_armed(v.slots[c].q, crate::wake::timer_of(v, c), now);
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

/// A `Unit::Slot` of `c`'s takes no slot and drops at most `c`.
proof fn lemma_slot_keys(a: SpecServer, c: ConnId, b: SpecServer)
    requires
        unit_ok(a, Unit::Slot { c }, b),
    ensures
        a.slots.contains_key(c),
        forall|e: ConnId| #[trigger] b.slots.contains_key(e) ==> a.slots.contains_key(e),
        forall|e: ConnId| e != c && #[trigger] a.slots.contains_key(e) ==> b.slots.contains_key(e),
{
    assert(slot_step(a, c, b));
    assert forall|e: ConnId| #[trigger] b.slots.contains_key(e) implies a.slots.contains_key(e) by {
        if e != c {
            assert(b.slots.contains_key(e) <==> a.slots.contains_key(e));
        }
    }
    assert forall|e: ConnId| e != c && #[trigger] a.slots.contains_key(e) implies b.slots.contains_key(e) by {
        assert(b.slots.contains_key(e) <==> a.slots.contains_key(e));
    }
}

proof fn lemma_tail_keys(c: ConnId, vs: Seq<SpecServer>, i: int, e: ConnId)
    requires
        crate::compose::slot_tail(c, vs),
        0 <= i < vs.len(),
        e != c,
        vs[i].slots.contains_key(e),
    ensures
        vs.last().slots.contains_key(e),
    decreases vs.len() - i,
{
    if i < vs.len() - 1 {
        assert(unit_ok(vs[i], Unit::Slot { c }, vs[i + 1]));
        lemma_slot_keys(vs[i], c, vs[i + 1]);
        lemma_tail_keys(c, vs, i + 1, e);
    }
}

/// A turn's work on a slot the server had issues by no timer and takes no slot: its unit `u`, then the shell's own calls.
pub proof fn lemma_work_no_issue(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, c: ConnId, vs: Seq<SpecServer>, r0: Seq<SpecServer>,
    r1: Seq<Unit>)
    requires
        run.len() == units.len() + 1,
        run.last() == v,
        v.slots.contains_key(c),
        crate::compose::slot_tail(c, vs),
        crate::flushed::others_kept(v, Some(c), vs.last()),
        r0.len() == run.len() + vs.len(),
        r0.take(run.len() as int) == run,
        r0.skip(run.len() as int) == vs,
        r1.len() == units.len() + vs.len(),
        !(r1[units.len() as int] is Timer),
        forall|k: int| units.len() < k < r1.len() ==> #[trigger] r1[k] == (Unit::Slot { c }),
    ensures
        no_issue(r0, r1, units.len() as int, r1.len() as int),
{
    reveal(no_issue);
    reveal(crate::flushed::others_kept);
    let m = units.len() as int;
    assert forall|i: int| m <= i < r1.len() implies !(#[trigger] r1[i] is Timer) && forall|d: ConnId|
        #[trigger] r0[i + 1].slots.contains_key(d) ==> r0[i].slots.contains_key(d) by {
        let k = i - m;
        assert(r0[i + 1] == r0.skip(run.len() as int)[k]);
        assert(r0[i] == if k > 0 { vs[k - 1] } else { v }) by {
            if k > 0 {
                assert(r0[i] == r0.skip(run.len() as int)[k - 1]);
            } else {
                assert(r0[i] == r0.take(run.len() as int)[i]);
            }
        }
        if k > 0 {
            assert(unit_ok(vs[k - 1], Unit::Slot { c }, vs[(k - 1) + 1]));
            lemma_slot_keys(vs[k - 1], c, vs[k]);
        } else {
            assert forall|d: ConnId| #[trigger] vs[0].slots.contains_key(d) implies v.slots.contains_key(d) by {
                if d != c {
                    lemma_tail_keys(c, vs, 0, d);
                }
            }
        }
    }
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

/// `lemma_work_no_issue`, of the run that `compose::lemma_unit_preserves_tail` makes from unit `u`.
pub proof fn lemma_tail_no_issue(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, u: Unit, c: ConnId, vs: Seq<SpecServer>, r0: Seq<SpecServer>,
    r1: Seq<Unit>)
    requires
        run.len() == units.len() + 1,
        run.last() == v,
        v.slots.contains_key(c),
        !(u is Timer),
        crate::compose::slot_tail(c, vs),
        crate::flushed::others_kept(v, Some(c), vs.last()),
        crate::compose::ran(run.push(vs[0]), units.push(u), r0, r1, None),
        r0.skip(run.len() as int) == vs,
        forall|k: int| units.len() + 1 <= k < r1.len() ==> #[trigger] r1[k] == (Unit::Slot { c }),
    ensures
        no_issue(r0, r1, units.len() as int, r1.len() as int),
{
    lemma_ran_prefix(run.push(vs[0]), units.push(u), r0, r1, None);
    assert(r0.take(run.len() as int) =~= r0.take(run.len() + 1int).take(run.len() as int));
    assert(run.push(vs[0]).take(run.len() as int) =~= run);
    assert(r1[units.len() as int] == r1.take(units.len() + 1int)[units.len() as int]);
    lemma_work_no_issue(v, run, units, c, vs, r0, r1);
}

/// What `server::work_rest` leaves (`redue::work_noted`): `serve_again` (view `v3`, result `again`), then the transmit to `v4`.
pub proof fn lemma_work_noted(vt: SpecServer, v3: SpecServer, vm: SpecServer, vd: SpecServer, v4: SpecServer, now: u64, due: bool,
    served: Option<ConnId>, touched: Option<ConnId>, p: Seq<u8>, run: Seq<SpecServer>, units: Seq<Unit>, again: bool, runm: Seq<SpecServer>,
    unitsm: Seq<Unit>, r0: Seq<SpecServer>, r1: Seq<Unit>)
    requires
        run.len() == units.len() + 1,
        run.last() == v3,
        crate::wake::timers_armed(v3),
        p.len() == RAND_POOL,
        touched matches Some(c) ==> v3.slots.contains_key(c),
        !again ==> vm == v3 && (touched is Some && crate::units::slot_due(v3, touched->Some_0, now) ==> {
            &&& !due ==> runm == run.push(v3) && unitsm == units.push(Unit::Deferred { pool: p })
            &&& served is Some ==> !vt.slots.contains_key(touched->Some_0)
            &&& !due ==> crate::theorem::spare_bad(p, v3.route)
        }),
        again ==> touched is Some && served_calm(touched, vm, now),
        touched matches Some(c) ==> crate::units_g::transmit::drain_ok(vm, c, vd) && crate::units::sent_polled(vd, c, now, v4),
        crate::compose::ran(runm, unitsm, r0, r1, None),
    ensures
        work_noted(vt, v4, now, due, served, touched, p, run, units, r0, r1),
{
    reveal(served_calm);
    reveal(work_noted);
    if touched is Some && vt.slots.contains_key(touched->Some_0) && wait_over(v4, touched->Some_0, now) && (due ==> served is Some) {
        let c = touched->Some_0;
        let m = crate::units::lemma_sent_polled(vd, c, now, v4);
        lemma_sent_redraw(vd, c, now, m, v4);
        reveal(crate::units_g::transmit::drain_ok);
        reveal(crate::units_g::transmit::ready_kept);
        let (a, b) = (vm.slots[c].q.h3s.conn, vd.slots[c].q.h3s.conn);
        assert(b.redraw_at == a.redraw_at && (b.v_phase_spec() is Open ==> a.v_phase_spec() is Open));
        if again {
            assert(false);
        } else {
            lemma_wait_due(v3, c, now);
            lemma_ran_prefix(runm, unitsm, r0, r1, None);
            assert(r0[units.len() as int] == r0.take(runm.len() as int)[units.len() as int]);
            assert(r1[units.len() as int] == r1.take(unitsm.len() as int)[units.len() as int]);
        }
    }
}

/// What a turn's second half leaves (`redue::half_noted`): from view `vt` of the run `run0`, the work's unit, to view `v3` of
/// `run3`, then `work_rest`, to view `v4` of `run4`.
pub proof fn lemma_half_noted(vt: SpecServer, v3: SpecServer, v4: SpecServer, now: u64, due: bool, served: Option<ConnId>,
    touched: Option<ConnId>, p: Seq<u8>, run0: Seq<SpecServer>, units0: Seq<Unit>, run3: Seq<SpecServer>, units3: Seq<Unit>,
    run4: Seq<SpecServer>, units4: Seq<Unit>, t: Turn)
    requires
        crate::compose::ran(run0, units0, run3, units3, Some(t)),
        crate::compose::ran(run3, units3, run4, units4, None),
        run3.last() == v3,
        // a connection the turn changed and left open is the work's
        forall|c: ConnId| #[trigger] v4.slots.contains_key(c) && vt.slots.contains_key(c) && v4.slots[c] != vt.slots[c]
            && crate::theorem::conn_open(v4.slots[c].q) ==> touched == Some(c),
        work_noted(vt, v4, now, due, served, touched, p, run3, units3, run4, units4),
        !due ==> crate::draws::turn_on(vt.hist, v3.hist),
        touched is Some && vt.slots.contains_key(touched->Some_0) ==> no_issue(run3, units3, units0.len() as int, units3.len() as int),
    ensures
        half_noted(vt, v4, now, due, served, p, units0.len() as int, run4, units4),
{
    reveal(half_noted);
    reveal(work_noted);
    assert forall|c: ConnId| #[trigger] vt.slots.contains_key(c) && wait_over(v4, c, now) && (due ==> served is Some) && v4.slots[c]
        != vt.slots[c] implies !due && exists|j: int| #[trigger] work_record(vt, p, units0.len() as int, run4, units4, j) by {
        assert(touched == Some(c));
        lemma_ran_prefix(run0, units0, run3, units3, Some(t));
        lemma_ran_prefix(run3, units3, run4, units4, None);
        let j = units3.len() as int;
        assert(no_issue(run4, units4, units0.len() as int, j)) by {
            reveal(no_issue);
            assert forall|i: int| units0.len() <= i < j implies !(#[trigger] units4[i] is Timer) && forall|d: ConnId|
                #[trigger] run4[i + 1].slots.contains_key(d) ==> run4[i].slots.contains_key(d) by {
                assert(units4[i] == units4.take(units3.len() as int)[i]);
                assert(run4[i] == run4.take(run3.len() as int)[i]);
                assert(run4[i + 1] == run4.take(run3.len() as int)[i + 1]);
                assert(!(units3[i] is Timer));
            }
        }
        assert(work_record(vt, p, units0.len() as int, run4, units4, j));
    }
}

/// The record of the turn that began at view `k0`, from its parts.
proof fn lemma_noted_intro(run: Seq<SpecServer>, units: Seq<Unit>, k0: int, j: int, p: Seq<u8>, m: Seq<u8>)
    requires
        0 <= k0 && k0 + 2 <= j < units.len() && run.len() == units.len() + 1,
        units[k0] is Observe && units[k0 + 1] is Observe,
        run[k0 + 2].hist.len() == run[k0].hist.len() + 2,
        turn_draw(run[j].hist, run[k0].hist.len() + 1int),
        run[j].hist[run[k0].hist.len() + 1int]->Rand_bytes == p + m,
        p.len() == RAND_POOL,
        units[j] == (Unit::Deferred { pool: p }),
        exists|x: int| 0 <= x < n_cands() && #[trigger] bad_cand(p, run[j].route, None, x),
        run[k0 + 1].slots == run[k0].slots && run[k0 + 2].slots == run[k0].slots,
        no_issue(run, units, k0 + 2, j),
    ensures
        noted(run, units, k0, j, units.len() as int),
{
    reveal(noted);
    let q = run[k0].hist.len() + 1int;
    assert(crate::io::first_of(p + m) =~= p);
    assert(no_issue(run, units, k0, j)) by {
        reveal(no_issue);
        assert forall|i: int| k0 <= i < j implies !(#[trigger] units[i] is Timer) && forall|d: ConnId|
            #[trigger] run[i + 1].slots.contains_key(d) ==> run[i].slots.contains_key(d) by {
            if i == k0 + 1 {
                assert(run[i + 1] == run[k0 + 2]);
            }
        }
    }
}

/// Later events of the same turn draw nothing: its draw stays the latest.
proof fn lemma_draw_on_turn(h: Seq<Ev>, h2: Seq<Ev>, q: int)
    requires
        crate::draws::turn_on(h, h2),
        turn_draw(h, q),
    ensures
        turn_draw(h2, q),
        h2[q] == h[q],
{
    assert(h2[q] == h2.take(h.len() as int)[q]);
    assert(h2[q - 1] == h2.take(h.len() as int)[q - 1]);
    assert forall|i: int| q < i < h2.len() implies !(#[trigger] h2[i] is Rand) && !(h2[i] is Clock) by {
        if i < h.len() {
            assert(h2[i] == h2.take(h.len() as int)[i]);
        }
    }
}

/// The run `server::halves` was given: it ends with its turn's two observations, of the view before them (`run[k0]`).
pub open spec fn turn_start(run: Seq<SpecServer>, units: Seq<Unit>, v0: SpecServer) -> bool {
    let k0 = run.len() - 3;
    &&& 0 <= k0 && run.len() == units.len() + 1
    &&& run[k0] == v0 && run[k0 + 1].slots == v0.slots
    &&& units[k0] is Observe && units[k0 + 1] is Observe
}

/// **A turn leaves a record** (`redue::turn_left`), from what its two halves leave: the observed view `v2`, then the timer's part to
/// view `vt` of `rt`, then the work to the end of `r`.
pub proof fn lemma_turn_left(v0: SpecServer, v2: SpecServer, vt: SpecServer, now: u64, e1: Ev, p: Seq<u8>, m: Seq<u8>, due: bool,
    served: Option<ConnId>, late: bool, run: Seq<SpecServer>, units: Seq<Unit>, rt: Seq<SpecServer>, ut: Seq<Unit>, r: Seq<SpecServer>,
    u: Seq<Unit>, t: Turn, pw: Seq<u8>)
    requires
        turn_start(run, units, v0),
        run.last() == v2,
        v2.slots == v0.slots && v2.route == v0.route,
        v2.hist == v0.hist.push(e1).push(Ev::Rand { bytes: p + m }),
        e1 is Clock,
        p.len() == RAND_POOL && m.len() == RAND_POOL,
        crate::compose::ran(run, units, rt, ut, None),
        crate::compose::ran(rt, ut, r, u, Some(t)),
        !due ==> rt == run && ut == units && vt == v2,
        late == (due && served is None),
        served is Some ==> due,
        late ==> crate::theorem::starved(p, v0.route, None),
        late ==> units.len() < ut.len() && units.len() < rt.len() && rt[units.len() as int] == v2 && ut[units.len() as int]
            == (Unit::Deferred { pool: p }),
        served is Some ==> units_frame(v2, vt, served),
        served is Some ==> vt.slots.contains_key(served->Some_0),
        served_calm(served, vt, now),
        !due ==> pw == p,
        half_noted(vt, r.last(), now, due, served, pw, ut.len() as int, r, u),
    ensures
        turn_left(r, u, run.len() - 3, u.len() as int, now),
{
    reveal(served_calm);
    reveal(turn_left);
    let k0 = run.len() - 3;
    lemma_ran_prefix(run, units, rt, ut, None);
    lemma_ran_prefix(rt, ut, r, u, Some(t));
    assert forall|i: int| k0 <= i <= k0 + 2 implies #[trigger] r[i] == run[i] by {
        assert(r[i] == r.take(rt.len() as int)[i]);
        assert(rt[i] == rt.take(run.len() as int)[i]);
    }
    assert forall|i: int| k0 <= i < k0 + 2 implies #[trigger] u[i] == units[i] by {
        assert(u[i] == u.take(ut.len() as int)[i]);
        assert(ut[i] == ut.take(units.len() as int)[i]);
    }
    assert(r[k0] == v0 && r[k0 + 1].slots == v0.slots && r[k0 + 2] == v2);
    assert(u[k0] is Observe && u[k0 + 1] is Observe);
    let q = v0.hist.len() + 1int;
    let v4 = r.last();
    assert(r[u.len() as int] == v4);
    assert forall|c: ConnId| #[trigger] r[u.len() as int].slots.contains_key(c) && r[k0].slots.contains_key(c) && short(r[u.len() as int].slots[c].q)
        && wait_over(r[u.len() as int], c, now) implies carried(r[k0], r[u.len() as int], c) || exists|j: int| #[trigger] noted(r, u, k0, j,
        u.len() as int) by {
        assert(turn_draw(v2.hist, q) && v2.hist[q]->Rand_bytes == p + m) by {
            assert(v2.hist[q] == (Ev::Rand { bytes: p + m }) && v2.hist[q - 1] == e1);
        }
        if late {
            let j = units.len() as int;
            assert(r[j] == r.take(rt.len() as int)[j]);
            assert(u[j] == u.take(ut.len() as int)[j]);
            let bad = vstd::set_lib::set_int_range(0, n_cands()).filter(|x: int| bad_cand(p, v0.route, None, x));
            assert(bad.len() > 0);
            let x = bad.choose();
            assert(bad.contains(x));
            assert(bad_cand(p, r[j].route, None, x));
            assert(no_issue(r, u, k0 + 2, j)) by {
                reveal(no_issue);
            }
            lemma_noted_intro(r, u, k0, j, p, m);
        } else if due {
            assert(served is Some);
            assert(vt.slots.contains_key(c)) by {
                if served != Some(c) {
                    assert(vt.slots.contains_key(c) <==> v2.slots.contains_key(c));
                }
            }
            assert(v4.slots[c] == vt.slots[c]) by {
                reveal(half_noted);
            }
            if served == Some(c) {
                assert(false);
            } else {
                assert(vt.slots[c] == v2.slots[c]);
                assert(carried(r[k0], v4, c));
            }
        } else {
            if v4.slots[c] != v0.slots[c] {
                reveal(half_noted);
                assert(vt.slots.contains_key(c));
                let j = choose|j: int| #[trigger] work_record(vt, p, ut.len() as int, r, u, j);
                lemma_draw_on_turn(v2.hist, r[j].hist, q);
                let x = choose|x: int| 4 <= x < 8 && #[trigger] bad_cand(p, r[j].route, None, x);
                assert(bad_cand(p, r[j].route, None, x));
                lemma_noted_intro(r, u, k0, j, p, m);
            } else {
                assert(carried(r[k0], v4, c));
            }
        }
    }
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

#[verifier::spinoff_prover]
proof fn lemma_noted_longer(run0: Seq<SpecServer>, units0: Seq<Unit>, run: Seq<SpecServer>, units: Seq<Unit>, k0: int, j: int, k: int)
    requires
        goes(run0, units0, run, units),
        0 <= k < run0.len(),
        noted(run0, units0, k0, j, k),
    ensures
        noted(run, units, k0, j, k),
{
    lemma_goes_at(run0, units0, run, units);
    reveal(noted);
    reveal(no_issue);
    assert(run[k0] == run0[k0] && run[k0 + 2] == run0[k0 + 2] && run[j] == run0[j]);
    assert(units[k0] == units0[k0] && units[k0 + 1] == units0[k0 + 1] && units[j] == units0[j]);
    assert forall|i: int| k0 <= i < j implies !(#[trigger] units[i] is Timer) && forall|d: ConnId|
        #[trigger] run[i + 1].slots.contains_key(d) ==> run[i].slots.contains_key(d) by {
        assert(units[i] == units0[i] && run[i] == run0[i] && run[i + 1] == run0[i + 1]);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_left_longer(run0: Seq<SpecServer>, units0: Seq<Unit>, run: Seq<SpecServer>, units: Seq<Unit>, k0: int, j: int, k: int, c: ConnId)
    requires
        goes(run0, units0, run, units),
        0 <= k < run0.len(),
        left_by(run0, units0, k0, j, k, c),
    ensures
        left_by(run, units, k0, j, k, c),
{
    lemma_goes_at(run0, units0, run, units);
    lemma_left_parts(run0, units0, k0, j, k, c);
    lemma_noted_later(run0, units0, k0, j, k, k);
    lemma_noted_longer(run0, units0, run, units, k0, j, k);
    assert(present(run, k0, k, c)) by {
        reveal(present);
        assert forall|x: int| k0 <= x <= k implies (#[trigger] run[x]).slots.contains_key(c) by {
            assert(run[x] == run0[x]);
        }
    }
    assert(run[k0] == run0[k0]);
    assert forall|i: int| j < i < k implies #[trigger] heard(run[i], run[i + 1], c) ==> turn_draw(run[i + 1].hist, run[k0].hist.len() + 1int) by {
        assert(run[i] == run0[i] && run[i + 1] == run0[i + 1]);
    }
    lemma_left_intro(run, units, k0, j, k, c);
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
    lemma_goes_at(run0, units0, run, units);
    reveal(marked);
    assert forall|c: ConnId| #[trigger] run[k].slots.contains_key(c) && short(run[k].slots[c].q) implies grounded(run, units, k, c) by {
        assert(run[k] == run0[k]);
        assert(grounded(run0, units0, k, c));
        if exists|j: int| #[trigger] unheard_since(run0, units0, j, k, c) {
            let j = choose|j: int| #[trigger] unheard_since(run0, units0, j, k, c);
            lemma_unheard_longer(run0, units0, run, units, j, k, c);
        } else {
            let (k0, j) = choose|k0: int, j: int| #[trigger] left_by(run0, units0, k0, j, k, c);
            lemma_left_longer(run0, units0, run, units, k0, j, k, c);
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
        turn_left(run, units, run0.len() - 1, run.len() - 1, v.last_now),
        stales_noted(run, units, run0.len() - 1, run.len() - 1),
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
    let q = v0.hist.len() + 1int;
    assert(turn_draw(v.hist, q)) by {
        assert(v.hist.take(v2.hist.len() as int)[q] == v.hist[q] && v.hist.take(v2.hist.len() as int)[q - 1] == v.hist[q - 1]);
        assert(v2.hist[q] == e2 && v2.hist[q - 1] == e1);
        assert forall|i: int| q < i < v.hist.len() implies !(#[trigger] v.hist[i] is Rand) && !(v.hist[i] is Clock) by {
            assert(v.hist.take(v2.hist.len() as int)[q] == v2.hist[q]);
            assert(v.hist[q] == e2);
        }
    }
    assert forall|c: ConnId| #[trigger] run[i1].slots.contains_key(c) implies crate::dropped::slot_sound(run[i1].slots[c].q)
        && (run[i1].slots[c].q.h3s.conn.v_phase_spec() is Open ==> run[i1].slots[c].q.h3s.conn.now <= now) by {
        assert(run[i1] == v);
        assert(v.slots.contains_key(c));
        assert(crate::dropped::slot_sound(v.slots[c].q)) by {
            reveal(crate::dropped::slots_sound);
        }
        if v.slots[c].q.h3s.conn.v_phase_spec() is Open {
            if i1 > 0 {
                lemma_conn_now(v.hist, v.cfg, run, units, i1, c);
            } else {
                assert(run[0].slots =~= Map::empty()) by {
                    reveal(server_ok_run);
                }
            }
        }
    }
    lemma_marked_turn(v.hist, v.cfg, run, units, i0, i1, now, t);
}

/// Units that are no timer's, no datagram's and no backlog step's, from view `a` of an explained run on, issue nothing and
/// open no slot (`redue::no_issue`).
#[verifier::spinoff_prover]
pub proof fn lemma_quiet_no_issue(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, a: int)
    requires
        explained(v, run, units),
        0 <= a,
        forall|i: int| a <= i < units.len() ==> (#[trigger] units[i] is Observe || units[i] is Part || units[i] is Transmit || units[i] is Slot
            || units[i] is Deferred
            || units[i] is Told),
    ensures
        no_issue(run, units, a, units.len() as int),
{
    reveal(no_issue);
    assert forall|i: int| a <= i < units.len() implies !(#[trigger] units[i] is Timer) && forall|d: ConnId|
        #[trigger] run[i + 1].slots.contains_key(d) ==> run[i].slots.contains_key(d) by {
        assert(run.len() == units.len() + 1 && unit_ok(run[i], units[i], run[i + 1])) by {
            reveal(explained);
            reveal(server_ok_run);
        }
        assert forall|d: ConnId| #[trigger] run[i + 1].slots.contains_key(d) implies run[i].slots.contains_key(d) by {
            lemma_aside_unit(run[i], units[i], run[i + 1], d);
        }
    }
}

/// Nothing issued in one stretch or in the next is nothing issued in both.
pub proof fn lemma_no_issue_join(run0: Seq<SpecServer>, units0: Seq<Unit>, run1: Seq<SpecServer>, units1: Seq<Unit>, run: Seq<SpecServer>,
    units: Seq<Unit>)
    requires
        goes(run0, units0, run1, units1),
        goes(run1, units1, run, units),
        no_issue(run1, units1, units0.len() as int, units1.len() as int),
        no_issue(run, units, units1.len() as int, units.len() as int),
    ensures
        no_issue(run, units, units0.len() as int, units.len() as int),
{
    lemma_goes_at(run1, units1, run, units);
    reveal(no_issue);
    assert forall|i: int| units0.len() <= i < units.len() implies !(#[trigger] units[i] is Timer) && forall|d: ConnId|
        #[trigger] run[i + 1].slots.contains_key(d) ==> run[i].slots.contains_key(d) by {
        if i < units1.len() {
            assert(units[i] == units1[i] && run[i] == run1[i] && run[i + 1] == run1[i + 1]);
        }
    }
}

/// **A stopping server's steps keep the grounds**, from the run `run0` to the one they left.
#[verifier::spinoff_prover]
pub proof fn lemma_asided_marked(run0: Seq<SpecServer>, units0: Seq<Unit>, run: Seq<SpecServer>, units: Seq<Unit>, v0: SpecServer, v: SpecServer)
    requires
        goes(run0, units0, run, units),
        run0.last() == v0,
        explained(v, run, units),
        stretch(run, units, run0.len() - 1, run.len() - 1, Some(crate::fair::aside())),
        no_issue(run, units, units0.len() as int, units.len() as int),
        marked(run0, units0, run0.len() - 1),
        v0.last_now <= v.last_now,
    ensures
        marked(run, units, run.len() - 1),
{
    let (i0, i1) = (run0.len() - 1, run.len() - 1);
    lemma_marked_longer(run0, units0, run, units, i0);
    assert(server_ok_run(v.hist, v.cfg, run, units)) by {
        reveal(crate::compose::explained);
    }
    assert forall|i: int| i0 <= i < i1 implies unit_ok(run[i], #[trigger] units[i], run[i + 1]) && (units[i] is Observe || units[i] is Part
        || units[i] is Transmit || units[i] is Slot || units[i] is Deferred || units[i] is Told) by {
        assert(unit_ok(run[i], units[i], run[i + 1])) by {
            reveal(server_ok_run);
        }
        assert(!(units[i] is Timer)) by {
            reveal(no_issue);
        }
        if is_work(units[i]) {
            assert(works_as(run[i], units[i], run[i + 1], crate::fair::aside()));
        }
    }
    lemma_marked_aside(v.hist, v.cfg, run, units, i0, i1);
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
