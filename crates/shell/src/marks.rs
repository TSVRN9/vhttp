//! RFC 9000 §5.1.1 from turn to turn: at every view between turns, an open connection short of a connection ID whose redraw
//! is due has a record of the draw that left it so (`redue::marked`), from what each turn leaves (`redue::turn_left`,
//! `lemma_marked_turn`). The one that is not due was refused a draw and has not been heard from since (`redue::lemma_due`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::compose::{is_work, stretch, works_as};
use crate::exact::led_of;
#[cfg(verus_keep_ghost)]
use crate::master::packets_opened;
use crate::redue::*;
use crate::theorem::*;
use crate::fair::Turn;

use quic::api_spec::conn_paths::{v_due, v_wants_id};
use quic::api_spec::conn_vocab::unfold::{lemma_unfold_v_redraw_term, lemma_unfold_v_timers_cover, lemma_unfold_v_timers_later};
use quic::route::ConnId;
use quictls::api_spec::qs_kp::qs_next_timeout_kp;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::redraw::*;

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

/// And after the timers ran, the wait is not over.
pub proof fn lemma_redraw_later(q: SpecQuicServer, now: u64)
    requires
        crate::wake::ready(q, now),
        q.h3s.conn.v_phase_spec() is Open,
        q.h3s.conn.redraw_at < u64::MAX,
    ensures
        now < q.h3s.conn.redraw_at,
{
    let c = q.h3s.conn;
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(c);
    lemma_unfold_v_timers_later(c, now);
    lemma_unfold_v_redraw_term(c);
}

/// A unit that receives nothing leaves a connection's TLS where it was.
#[verifier::spinoff_prover]
proof fn lemma_unit_tls(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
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
        stretch(run, units, i0, i1, Some(t)),
        // the connections of the view after have their own invariants, and clocks no later than the turn's
        forall|c: ConnId| #[trigger] run[i1].slots.contains_key(c) ==> crate::dropped::slot_sound(run[i1].slots[c].q)
            && (run[i1].slots[c].q.h3s.conn.v_phase_spec() is Open ==> run[i1].slots[c].q.h3s.conn.now <= now),
    ensures
        marked(run, units, i1),
{
    reveal(marked);
    assert forall|c: ConnId| #[trigger] run[i1].slots.contains_key(c) && short(run[i1].slots[c].q) && v_due(run[i1].slots[c].q.h3s.conn)
        implies exists|k0: int, j: int| #[trigger] left_by(run, units, k0, j, i1, c) by {
        lemma_marked_slot(h, cfg, run, units, i0, i1, now, t, c);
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
    assert(q1.tls.hs.phase is Complete && q1.h3s.conn.redraw_at <= now) by {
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
        v_due(run[i0].slots[c].q.h3s.conn),
        present(run, i0, i1, c),
        run[i1].slots[c].q.h3s.conn.rx_log.len() == run[i0].slots[c].q.h3s.conn.rx_log.len(),
    ensures
        exists|k0: int, j: int| #[trigger] left_by(run, units, k0, j, i1, c),
{
    hide(server_ok_run);
    assert(exists|k0: int, j: int| #[trigger] left_by(run, units, k0, j, i0, c)) by {
        reveal(marked);
    }
    let (k0, j) = choose|k0: int, j: int| #[trigger] left_by(run, units, k0, j, i0, c);
    lemma_left_on(h, cfg, run, units, k0, j, i0, i1, c);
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
        exists|k0: int, j: int| #[trigger] left_by(run, units, k0, j, i1, c),
{
    lemma_marked_there(h, cfg, run, units, i0, i1, now, t, c);
    if exists|j: int| #[trigger] noted(run, units, i0, j, i1) {
        lemma_close_new(h, cfg, run, units, i0, i1, c);
    } else {
        lemma_carried(run[i0], run[i1], c);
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

} // verus!
