//! That what a connection received is used after a few pumps, whatever else it receives meanwhile (`moves::done_in`): the half of clause E6
//! that no wait shows, since a busy connection never waits.
//! - A byte or an end that HTTP/3 has not read is a number of deliveries away from it (quic's `turns_left`): at most 1007, since a stream's
//!   turn comes once a round of the queue and nine turns empty its window. No call raises that number, and every pump lowers it
//!   (`quictls::qsg::turned`). So while it stays unread, `fell` counts the pumps, and there are no more of them than that.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind::lemma_until_value;
use crate::blind_rest::lemma_strip_reads;
use crate::compose::{is_work, served_at, stretch, works_as};
use crate::dropped::{slot_fit, slot_sound, slots_sound};
use crate::exact::*;
use crate::fair::*;
use crate::h3_run::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::*;
use crate::moves::*;
use crate::shut_owes::end_shown;
use crate::named::{lemma_later, later};
use crate::owed::*;
use crate::strip::*;
use crate::theorem::*;
use crate::tp_ids::params_wide;
use crate::turn_lives::*;
use crate::used::*;
use crate::why_run::{all_led, lemma_led_known, lemma_run_moved};
use h3::message::SpecResponse;
use quic::api::conn::conn_inv;
use quic::api_spec::conn_api::route_spec;
use quic::api_spec::conn_rx::*;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::h3s_view::SpecH3Server;
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
use quic::h3s_once::{h3s_once, lemma_once_same, lemma_once_trans};
use quic::h3s_rxall::h3s_read;
use quic::route::{CidUpdate, ConnId, SpecRoute};
use quic::streams::{chunks_in, fin_in, part_up, to_read, was_read, TURNS_MOST};
use quictls::api::{qs_end_step, qs_goaway_step, qs_inv, qs_poll_cids_step, qs_reset_step, qs_retire_step};
use quictls::api_spec::qs_acts::*;
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_taken::*;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
use quictls::api_spec::qs_ate::{all_waits, waits_ok};
use quictls::api_spec::qs_held::{lemma_ext_refl, lemma_ext_trans, log_ext};
use quictls::api_spec::qs_tls::read_of;
use quic::conn::B_PUMP;
use quictls::qsg::given::*;
use quictls::qsg::given_pump::*;
use quictls::qsg::turned::*;
use quictls::rested::{lemma_pumped_fed, lemma_unread, pumped, read_all};
use quictls::why_known::{app_call, lemma_call_ext};
use tls::flight::Level;

verus! {

// =====================================================================================================================
// One connection, unit by unit
// =====================================================================================================================

/// Byte `n` of stream `x`, or its end there, is nearer to HTTP/3 by `m` deliveries, if it still waits.
pub open spec fn fell_one(o: SpecConn, c: SpecConn, x: u64, n: nat, m: nat) -> bool {
    to_read(conn_rx(o, x), n) && !was_read(conn_rx(c, x), n) ==> to_read(conn_rx(c, x), n) && conn_turns(c, x, n) + m <= conn_turns(o, x, n)
}

/// Byte `n` of level `l`, if TLS was not given it, is `m` pumps' worth nearer.
pub open spec fn given_one(a: SpecQuicServer, b: SpecQuicServer, l: Level, n: nat, m: nat) -> bool {
    got_to(a.log, l, n) && read_of(b.log, l).len() <= n ==> read_of(b.log, l).len() >= read_of(a.log, l).len() + m * B_PUMP
}

/// From `a` to `b`, if the connection is still open: all that waits for TLS is nearer to it by `m` pumps, and, once HTTP/3 has started, all
/// that waits for HTTP/3 by `m` deliveries.
#[verifier::opaque]
pub open spec fn fell(a: SpecQuicServer, b: SpecQuicServer, m: nat) -> bool {
    let (o, c) = (a.h3s.conn, b.h3s.conn);
    c.v_phase_spec() is Open ==> {
        &&& o.v_phase_spec() is Open
        &&& h3s_once(a.h3s, b.h3s)
        &&& log_ext(a.log, b.log)
        &&& forall|l: Level, n: nat| #[trigger] given_one(a, b, l, n, m)
        &&& a.h3s.started ==> {
            &&& b.h3s.started
            &&& forall|x: u64| #[trigger] conn_dropped(o, x) ==> conn_dropped(c, x)
            &&& forall|x: u64| part_up(conn_rx(o, x), #[trigger] conn_rx(c, x))
            &&& forall|x: u64, n: nat| #[trigger] fell_one(o, c, x, n, m)
        }
    }
}

pub proof fn lemma_fell_refl(a: SpecQuicServer)
    ensures
        fell(a, a, 0),
{
    reveal(fell);
    lemma_ext_refl(a.log);
    lemma_once_same(a.h3s, a.h3s);
}

pub proof fn lemma_fell_trans(a: SpecQuicServer, b: SpecQuicServer, c: SpecQuicServer, m: nat, k: nat)
    requires
        fell(a, b, m),
        fell(b, c, k),
    ensures
        fell(a, c, m + k),
{
    reveal(fell);
    let (x, y, z) = (a.h3s.conn, b.h3s.conn, c.h3s.conn);
    if z.v_phase_spec() is Open {
        lemma_ext_trans(a.log, b.log, c.log);
        lemma_once_trans(a.h3s, b.h3s, c.h3s);
        assert forall|l: Level, n: nat| #[trigger] given_one(a, c, l, n, m + k) by {
            lemma_log_reads(a.log, b.log, l);
            lemma_log_reads(b.log, c.log, l);
            assert(given_one(a, b, l, n, m) && given_one(b, c, l, n, k));
            assert(got_to(a.log, l, n) ==> got_to(b.log, l, n));
            assert((m + k) * B_PUMP == m * B_PUMP + k * B_PUMP) by (nonlinear_arith);
        }
    }
    if z.v_phase_spec() is Open && a.h3s.started {
        assert forall|i: u64| part_up(conn_rx(x, i), #[trigger] conn_rx(z, i)) by {
            assert(part_up(conn_rx(x, i), conn_rx(y, i)));
        }
        assert forall|i: u64, n: nat| #[trigger] fell_one(x, z, i, n, m + k) by {
            assert(fell_one(x, y, i, n, m) && fell_one(y, z, i, n, k));
            assert(part_up(conn_rx(y, i), conn_rx(z, i)));
        }
    }
}

/// A call that serves no stream.
proof fn lemma_fell_turned(a: SpecQuicServer, b: SpecQuicServer)
    requires
        conn_turned(a.h3s.conn, b.h3s.conn),
        h3s_once(a.h3s, b.h3s),
        a.h3s.started ==> b.h3s.started,
        log_ext(a.log, b.log),
    ensures
        fell(a, b, 0),
{
    reveal(fell);
    assert forall|l: Level, n: nat| #[trigger] given_one(a, b, l, n, 0) by { lemma_log_reads(a.log, b.log, l) }
    reveal(conn_turned);
    if b.h3s.conn.v_phase_spec() is Open {
        assert forall|x: u64, n: nat| #[trigger] fell_one(a.h3s.conn, b.h3s.conn, x, n, 0) by {
            assert(turned_one(a.h3s.conn, b.h3s.conn, x, n));
        }
    }
}

/// A pump.
#[verifier::spinoff_prover]
proof fn lemma_fell_pump(a: SpecQuicServer, now: u64, r: SpecRand, b: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        pump_step(a, now, r, b, ev, prog),
        slot_sound(a) && slot_fit(b),
        pumped(a.h3s),
        log_ext(a.log, b.log),
    ensures
        fell(a, b, 1),
{
    let (o, c) = (a.h3s.conn, b.h3s.conn);
    assert(conn_inv(o)) by { reveal(slot_sound) }
    quictls::told::lemma_told(a, b);
    reveal(fell);
    if c.v_phase_spec() is Open {
        assert(all_waits(a) && all_waits(b)) by {
            reveal(slot_sound);
            reveal(slot_fit);
        }
        assert forall|l: Level, n: nat| #[trigger] given_one(a, b, l, n, 1) by {
            if got_to(a.log, l, n) && read_of(b.log, l).len() <= n {
                lemma_given_pump(a, now, r, b, ev, prog, l, n);
            }
        }
    }
    if c.v_phase_spec() is Open && a.h3s.started {
        lemma_pumped_fed(a.h3s);
        lemma_served_pump(a, now, r, b, ev, prog);
        assert forall|x: u64| part_up(conn_rx(o, x), #[trigger] conn_rx(c, x)) by { reveal(conn_served) }
        assert forall|x: u64| #[trigger] conn_dropped(o, x) implies conn_dropped(c, x) by { reveal(conn_served) }
        assert forall|x: u64, n: nat| #[trigger] fell_one(o, c, x, n, 1) by {
            reveal(conn_served);
            assert(served_one(o, c, x, n));
        }
    }
}

/// Unit `i` pumps connection `c`.
pub open spec fn pumps(run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId) -> bool {
    units[i] matches Unit::Pump { now, rnd } && head_pumped(run[i], now, rnd, c, run[i + 1])
}

/// How many of the units `a` to `b` do.
pub open spec fn pumps_in(run: Seq<SpecServer>, units: Seq<Unit>, a: int, b: int, c: ConnId) -> nat
    decreases b - a,
{
    if a >= b {
        0
    } else {
        pumps_in(run, units, a, b - 1, c) + if pumps(run, units, b - 1, c) { 1nat } else { 0nat }
    }
}

pub proof fn lemma_pumps_split(run: Seq<SpecServer>, units: Seq<Unit>, a: int, m: int, b: int, c: ConnId)
    requires
        a <= m <= b,
    ensures
        pumps_in(run, units, a, b, c) == pumps_in(run, units, a, m, c) + pumps_in(run, units, m, b, c),
    decreases b - m,
{
    if m < b {
        lemma_pumps_split(run, units, a, m, b - 1, c);
    }
}

proof fn lemma_pumps_some(run: Seq<SpecServer>, units: Seq<Unit>, a: int, i: int, b: int, c: ConnId)
    requires
        a <= i < b,
        pumps(run, units, i, c),
    ensures
        pumps_in(run, units, a, b, c) >= 1,
    decreases b - a,
{
    if i < b - 1 {
        lemma_pumps_some(run, units, a, i, b - 1, c);
    }
}

/// A unit's step of a connection: none of it but a pump serves a stream.
#[verifier::spinoff_prover]
proof fn lemma_unit_fell(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        old.slots[c].q != new.slots[c].q,
        !(u is Pump),
    ensures
        conn_turned(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn),
{
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    match u {
        Unit::Datagram { d, from, now, rnd } => lemma_dgram_fell(old, d, from, now, rnd, new, c),
        Unit::Told { c: c1, d, from, now } => {
            assert(c1 == c);
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(a, tail, now, b, ev);
            lemma_turned_reset(a, tail, now, b, ev);
        },
        Unit::Timer { now, rnd } => {
            let (c1, ev) = choose|c1: ConnId, ev: Seq<AppEvent>|
                old.timers.contains_key(c1) && old.slots.contains_key(c1) && new.slots.contains_key(c1) && #[trigger] timeout_step(
                    old.slots[c1].q, now, rnd.conn, new.slots[c1].q, ev) && units_frame(old, new, Some(c1));
            lemma_turned_timeout(a, now, rnd.conn, b, ev);
        },
        Unit::Transmit { slot, now } => lemma_sent_fell(old, slot, now, new),
        Unit::Slot { c: c1 } => {
            assert(app_call(a, b));
            lemma_turned_app(a, b);
        },
        Unit::Part { c: c1, end, now } => {
            assert(app_call(a, b));
            lemma_turned_app(a, b);
        },
        _ => {},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_dgram_fell(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, c: ConnId)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        old.slots[c].q != new.slots[c].q,
    ensures
        conn_turned(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn),
{
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    match shell_route(old, d, from) {
        SpecRoute::Existing(c1) => {
            assert(old.slots.contains_key(c1) && delivered(old, c1, d, from, now, rnd, new));
            let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                path_of(old.slots[c1], from, path, new.slots[c1]) && #[trigger] receive_step(
                    old.slots[c1].q, d, path, now, rnd, new.slots[c1].q, ev);
            assert(c1 == c);
            lemma_turned_receive(a, d, path, now, rnd, b, ev);
        },
        SpecRoute::Reset(c1) => {
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(old.slots[c1].q, tail, now, new.slots[c1].q, ev);
            assert(c1 == c);
            lemma_turned_reset(a, tail, now, b, ev);
        },
        _ => {
            assert(false);
        },
    }
}

/// A transmit's sends, one after another.
proof fn lemma_chain_fell(h: Seq<Ev>, n0: int, s0: SpecSlot, now: u64, paths: Seq<PathId>, chain: Seq<SpecQuicServer>, k: int, m: int)
    requires
        0 <= m <= k < chain.len(),
        forall|i: int| 0 <= i < k ==> #[trigger] sent_at(h, n0, s0, now, paths, chain, i),
    ensures
        conn_turned(chain[0].h3s.conn, chain[m].h3s.conn),
    decreases m,
{
    if m == 0 {
        lemma_turned_refl(chain[0].h3s.conn);
    } else {
        lemma_chain_fell(h, n0, s0, now, paths, chain, k, m - 1);
        assert(sent_at(h, n0, s0, now, paths, chain, m - 1));
        lemma_turned_transmit(chain[m - 1], now, chain[m], Some(paths[m - 1]), h[n0 + m - 1]->Sent_bytes);
        lemma_turned_trans(chain[0].h3s.conn, chain[m - 1].h3s.conn, chain[m].h3s.conn);
    }
}

proof fn lemma_sent_fell(old: SpecServer, c: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, c, now, new),
    ensures
        conn_turned(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    let k = new.hist.len() - old.hist.len();
    lemma_chain_fell(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, k, k);
    if transmit_step(chain[k], now, chain[k + 1], None, Seq::empty()) {
        lemma_turned_transmit(chain[k], now, chain[k + 1], None, Seq::empty());
        lemma_turned_trans(chain[0].h3s.conn, chain[k].h3s.conn, chain[k + 1].h3s.conn);
    }
}

// =====================================================================================================================
// Over the run
// =====================================================================================================================

/// The pumps among the units `a` to `b` are each the work of a step (`stretch`), so of the head of the queue.
#[verifier::opaque]
pub open spec fn pumps_named(run: Seq<SpecServer>, units: Seq<Unit>, a: int, b: int) -> bool {
    forall|i: int| a <= i < b ==> (#[trigger] units[i] matches Unit::Pump { now, rnd } ==> exists|c: ConnId| #[trigger]
        head_pumped(run[i], now, rnd, c, run[i + 1]))
}

/// One unit of the run.
#[verifier::spinoff_prover]
proof fn lemma_run_fell(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        units[i] matches Unit::Pump { now, rnd } ==> exists|x: ConnId| #[trigger] head_pumped(run[i], now, rnd, x, run[i + 1]),
    ensures
        fell(run[i].slots[c].q, run[i + 1].slots[c].q, if pumps(run, units, i, c) { 1 } else { 0 }),
{
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    lemma_all_pumped(h, cfg, run, units, i);
    lemma_run_moved(h, cfg, run, units, i);
    assert(log_ext(a.log, b.log)) by {
        assert(conn_moved(cert_names(old.cfg), a, b));
        if a == b {
            lemma_ext_refl(a.log);
        } else {
            lemma_call_ext(a, b);
        }
    }
    assert((a.h3s.started ==> b.h3s.started) && h3s_once(a.h3s, b.h3s)) by {
        lemma_once_same(a.h3s, a.h3s);
        quictls::told::lemma_told(a, b);
        assert(conn_moved(cert_names(old.cfg), a, b));
        assert(a != b ==> quictls::why_known::one_call(a, b));
    }
    if let Unit::Pump { now, rnd } = u {
        let x = choose|x: ConnId| #[trigger] head_pumped(old, now, rnd, x, new);
        reveal(head_pumped);
        if x == c {
            let (ev, prog) = choose|ev: Seq<AppEvent>, prog: (nat, nat, nat)| #[trigger] pump_step(a, now, rnd, b, ev, prog);
            assert(pumped(a.h3s)) by { reveal(all_pumped) }
            lemma_fell_pump(a, now, rnd, b, ev, prog);
            assert(pumps(run, units, i, c));
        } else {
            assert(a == b);
            assert(!pumps(run, units, i, c)) by {
                if pumps(run, units, i, c) {
                    assert(old.backlog[0] == c && old.backlog[0] == x);
                }
            }
            lemma_fell_refl(a);
        }
    } else if a == b {
        lemma_fell_refl(a);
    } else {
        assert(unit_ok(old, u, new));
        lemma_unit_fell(old, u, new, c);
        lemma_fell_turned(a, b);
    }
}

/// While life `j` is in slot `c`.
#[verifier::spinoff_prover]
pub proof fn lemma_span_fell(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, a: int, b: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        pumps_named(run, units, a, b),
        0 <= a <= b <= units.len(),
        leads(run, units, a, c, j),
        leads(run, units, b, c, j),
    ensures
        fell(run[a].slots[c].q, run[b].slots[c].q, pumps_in(run, units, a, b, c)),
    decreases b - a,
{
    hide(server_ok_run);
    if a == b {
        lemma_fell_refl(run[a].slots[c].q);
    } else {
        lemma_leads_between(h, cfg, run, units, a, b - 1, b, c, j);
        assert(pumps_named(run, units, a, b - 1)) by { reveal(pumps_named) }
        lemma_span_fell(h, cfg, run, units, a, b - 1, c, j);
        lemma_last_fell(h, cfg, run, units, a, b, c, j);
        lemma_fell_trans(run[a].slots[c].q, run[b - 1].slots[c].q, run[b].slots[c].q, pumps_in(run, units, a, b - 1, c), if pumps(
            run,
            units,
            b - 1,
            c,
        ) { 1 } else { 0 });
    }
}

/// Its last unit.
proof fn lemma_last_fell(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, a: int, b: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        pumps_named(run, units, a, b),
        0 <= a < b <= units.len(),
        leads(run, units, b - 1, c, j),
        leads(run, units, b, c, j),
    ensures
        fell(run[b - 1].slots[c].q, run[b].slots[c].q, if pumps(run, units, b - 1, c) { 1 } else { 0 }),
{
    hide(server_ok_run);
    lemma_named_at(run, units, a, b, b - 1);
    lemma_leads_slot(run, units, b - 1, c, j);
    lemma_leads_slot(run, units, b, c, j);
    lemma_run_fell(h, cfg, run, units, b - 1, c);
}

/// A slot that leads a life is in use.
proof fn lemma_leads_slot(run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, j: int)
    requires
        leads(run, units, i, c, j),
    ensures
        run[i].slots.contains_key(c),
{
}

/// A pump among the units `a` to `b` serves a slot.
proof fn lemma_named_at(run: Seq<SpecServer>, units: Seq<Unit>, a: int, b: int, i: int)
    requires
        pumps_named(run, units, a, b),
        a <= i < b,
    ensures
        units[i] matches Unit::Pump { now, rnd } ==> exists|x: ConnId| #[trigger] head_pumped(run[i], now, rnd, x, run[i + 1]),
{
    reveal(pumps_named);
}

/// Every unit is in some step of the schedule.
proof fn lemma_in_step(at: Seq<int>, i: int, k: int) -> (s: int)
    requires
        0 <= k < at.len(),
        at[0] <= i < at[k],
    ensures
        0 <= s < k,
        at[s] <= i < at[s + 1],
    decreases k,
{
    if at[k - 1] <= i {
        k - 1
    } else {
        lemma_in_step(at, i, k - 1)
    }
}

/// The pumps between two steps of the schedule are named.
proof fn lemma_named_in(t: Told, x: int, y: int, i: int)
    requires
        woven_at_ok(t),
        0 <= x <= y < t.at.len(),
        t.r.ts.len() + 1 == t.r.views.len(),
        t.at[x] <= i < t.at[y],
    ensures
        t.units[i] matches Unit::Pump { now, rnd } ==> exists|c: ConnId| #[trigger] head_pumped(t.run[i], now, rnd, c, t.run[i + 1]),
{
    reveal(woven_at_ok);
    assert(t.at[0] <= t.at[x]);
    let s = lemma_in_step(t.at, i, y);
    assert(stretch(t.run, t.units, t.at[s], t.at[s + 1], Some(t.r.ts[s])));
    if t.units[i] is Pump {
        assert(is_work(t.units[i]));
        assert(works_as(t.run[i], t.units[i], t.run[i + 1], t.r.ts[s]));
    }
}

pub proof fn lemma_all_named(t: Told, x: int, y: int)
    requires
        woven_at_ok(t),
        0 <= x <= y < t.at.len(),
        t.r.ts.len() + 1 == t.r.views.len(),
    ensures
        pumps_named(t.run, t.units, t.at[x], t.at[y]),
        0 <= t.at[x] <= t.at[y] < t.run.len(),
{
    assert(0 <= t.at[x] <= t.at[y] < t.run.len()) by { reveal(woven_at_ok) }
    let (run, units, a, b) = (t.run, t.units, t.at[x], t.at[y]);
    assert(pumps_named(run, units, a, b)) by {
        reveal(pumps_named);
        assert forall|i: int| a <= i < b implies (#[trigger] units[i] matches Unit::Pump { now, rnd } ==> exists|c: ConnId| #[trigger]
            head_pumped(run[i], now, rnd, c, run[i + 1])) by {
            lemma_named_in(t, x, y, i);
        }
    }
}

/// A step labelled with a pump of `c` has one.
pub proof fn lemma_step_pumps(t: Told, k: int, c: ConnId)
    requires
        woven_at_ok(t),
        0 <= k < t.r.ts.len(),
        t.r.ts.len() + 1 == t.r.views.len(),
        t.r.ts[k].pumped == Some(c),
    ensures
        pumps_in(t.run, t.units, t.at[k], t.at[k + 1], c) >= 1,
{
    reveal(woven_at_ok);
    let (run, units, m, n) = (t.run, t.units, t.at[k], t.at[k + 1]);
    assert(stretch(run, units, m, n, Some(t.r.ts[k])));
    let (i, e) = choose|i: int, e: int| #[trigger] served_at(run, units, m, n, c, i, e);
    assert(is_work(units[i]));
    assert(works_as(run[i], units[i], run[i + 1], t.r.ts[k]));
    lemma_pumps_some(run, units, m, i, n, c);
}

/// The master's tries are pumps.
proof fn lemma_tries_pumps(t: Told, h: Seq<Ev>, cfg: SpecConfig, l: Life, c: ConnId, d: Duty, x: int, y: int, w: bool)
    requires
        woven_at_ok(t),
        t.r.ts.len() + 1 == t.r.views.len(),
        0 <= x <= y <= t.r.ts.len(),
    ensures
        tries(t.r, h, cfg, l, c, d, x, y, w) <= pumps_in(t.run, t.units, t.at[x], t.at[y], c),
    decreases y - x,
{
    if x < y {
        assert(t.at[x] <= t.at[x + 1] <= t.at[y]) by { reveal(woven_at_ok) }
        lemma_pumps_split(t.run, t.units, t.at[x], t.at[x + 1], t.at[y], c);
        let w2 = w || owed_at(t.r, h, cfg, l, d, x);
        lemma_tries_pumps(t, h, cfg, l, c, d, x + 1, y, false);
        lemma_tries_pumps(t, h, cfg, l, c, d, x + 1, y, w2);
        if t.r.ts[x].pumped == Some(c) {
            lemma_step_pumps(t, x, c);
        }
    }
}

// =====================================================================================================================
// What is owed is waiting
// =====================================================================================================================

/// Byte `n` of stream `id`, or its end there, came to connection `q` and HTTP/3 has not read it: it is a bounded number of pumps away.
#[verifier::opaque]
pub open spec fn stuck(q: SpecQuicServer, id: u64, n: nat) -> bool {
    let c = q.h3s.conn;
    &&& c.v_phase_spec() is Open && q.h3s.started
    &&& to_read(conn_rx(c, id), n)
    &&& conn_turns(c, id, n) <= TURNS_MOST
}

/// What the acts `a` say of stream `id` that HTTP/3 has not read: not dropped by a reset, byte `n` came in order, or the end is at `n`.
pub open spec fn unread(h: Seq<Ev>, a: Seq<Act>, id: u64, n: nat) -> bool {
    let (g, r) = (frames_in(h, a), h3_read(a, id));
    id % 2 == 0 && !dropped(g, id) && !r.1 && r.0 <= n && (n < bytes_in(g, id).len() || r.0 == n && ended_at(g, id, n))
}

/// Both duties say so.
proof fn lemma_debt_unread(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, d: Duty)
    requires
        debt(h, cfg, l, a, until, d),
    ensures
        d matches Duty::Read(id, n) ==> unread(h, a, id, n),
        d matches Duty::Fin(id) ==> unread(h, a, id, h3_read(a, id).0) && ended_at(frames_in(h, a), id, h3_read(a, id).0),
{
}

/// The last frame that ended the stream ends it where every other does.
pub open spec fn one_end(q: SpecQuicServer, g: Seq<Fr>, id: u64) -> bool {
    forall|m: nat| #[trigger] ended_at(g, id, m) ==> conn_rx(q.h3s.conn, id).final_size == Some(m)
}

proof fn lemma_unread_stuck(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, id: u64, n: nat)
    requires
        known(h, cfg, l, q),
        slot_sound(q),
        pumped(q.h3s),
        quictls::api_spec::tls_broke::unbroken(q),
        q.h3s.conn.v_phase_spec() is Open,
        unread(h, l.acts, id, n),
    ensures
        stuck(q, id, n),
        one_end(q, frames_in(h, l.acts), id),
{
    let g = frames_in(h, l.acts);
    let fs = got_frames(q.log, 0);
    assert(slot_told(h, cfg, l, q) && h3_at(l.acts, q) && streams_took_log(q.h3s.conn, q.log)) by { reveal(known) }
    assert(qs_inv(q) && conn_inv(q.h3s.conn)) by { reveal(slot_sound) }
    lemma_told_frames(h, cfg.chains, l, q.log);
    lemma_bare_chunks(g, id);
    if quic::streams::cut_off(quic::recv_stream::rfc_recv(id, 0, Seq::empty()), bare(g), id) {
        crate::used::lemma_cut_dropped(g, id);
    }
    assert forall|m: nat| #[trigger] ended_at(g, id, m) == fin_in(fs, id, m) by {
        lemma_bare_end(g, id, m);
    }
    lemma_order_len(chunks_in(fs, id));
    assert(says_of(l.acts, q, id)) by { reveal(h3_at) }
    assert(!read_all(q, id));
    lemma_unread(q, id);
    let c0 = choose|c0: SpecConn| c0.streams.streams is None && #[trigger] conn_rx_run(c0, q.h3s.conn, fs);
    assert(c0.streams.streams is None && conn_rx_run(c0, q.h3s.conn, fs)) by { reveal(streams_took_log) }
    quic::h3s_rest::lemma_waiting(c0, q.h3s, fs, id, n);
    reveal(stuck);
}

/// A frame that ended a stream is there for the acts that follow, in whichever history they are read.
proof fn lemma_end_stays(h: Seq<Ev>, a: Seq<Act>, h2: Seq<Ev>, b: Seq<Act>, id: u64, n: nat)
    requires
        a.is_prefix_of(b),
        ended_at(frames_in(h, a), id, n),
    ensures
        ended_at(frames_in(h2, b), id, n),
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
        lemma_bare_frames(h, a);
        lemma_bare_frames(h2, a);
        lemma_raw_frames(h, h2, a);
        lemma_bare_end(frames_in(h, a), id, n);
        lemma_bare_end(frames_in(h2, a), id, n);
    } else {
        let p = b.drop_last();
        assert(a.is_prefix_of(p));
        lemma_end_stays(h, a, h2, p, id, n);
        let g = frames_in(h2, p);
        let i = choose|i: int| 0 <= i < g.len() && ((#[trigger] g[i]).f matches quic::frame::SpecFrame::Stream { stream_id, offset, data, fin }
            && stream_id == id && fin && offset + data.len() == n);
        assert(frames_in(h2, b)[i] == g[i]);
    }
}

/// The acts of life `j` when step `k` read the clock.
pub open spec fn acts_at(t: Told, j: int, k: int) -> Seq<Act> {
    led_of(t.run, t.units, t.at[k]).0.ls[j].acts
}

/// Acts that differ in loss recovery's alone read the same.
pub proof fn lemma_unread_same(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, id: u64)
    requires
        strip(a) == strip(b),
        starts(a) && starts(b),
    ensures
        frames_in(h, a) == frames_in(h, b),
        h3_read(a, id) == h3_read(b, id),
{
    lemma_blind(h, a);
    lemma_blind(h, b);
    lemma_strip_reads(a, id, tls::flight::Level::Initial);
    lemma_strip_reads(b, id, tls::flight::Level::Initial);
}

/// What is said of the connection of a slot at a step that reads the clock, whatever it owes.
#[verifier::spinoff_prover]
pub proof fn lemma_view_at(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int)
    requires
        told_ok(t, h, cfg, ls, ms),
        reads_at(t.r, k),
        leads(t.run, t.units, t.at[k], c, j),
    ensures
        0 <= j < ms.len(),
        ({
            let (q, l, n) = (t.r.views[k].slots[c].q, led_of(t.run, t.units, t.at[k]).0.ls[j], pos(t.r, k));
            &&& t.run[t.at[k]] == t.r.views[k] && 0 <= t.at[k] < t.units.len()
            &&& t.r.views[k].hist == h.take(n)
            &&& known(h.take(n), cfg, l, q) && slot_sound(q) && pumped(q.h3s) && quictls::api_spec::tls_broke::unbroken(q)
            &&& until_tick(ms[j], n) matches Some(a) && strip(a) == strip(l.acts) && starts(a) && starts(l.acts)
            &&& crate::units::work_due(q) ==> t.r.views[k].backlog.contains(c)
        }),
{
    hide(server_ok_run);
    let (run, units, i, n) = (t.run, t.units, t.at[k], pos(t.r, k));
    let v = t.r.views[k];
    reveal(told_ok);
    lemma_step_in(t.r, h, k);
    lemma_run_len(h, cfg, run, units);
    assert(run[i] == v && 0 <= i < run.len() && clock_next(run, units, i)) by {
        reveal(woven_at_ok);
        reveal(over_all);
        assert(clock_first(t.r.ts[k], units, t.at[k], t.at[k + 1]) && t.at[k + 1] < run.len());
        lemma_clock_unit(t, h, cfg, k);
    }
    assert(v.hist =~= h.take(n) && slots_sound(v) && crate::units::units_inv(v)) by {
        reveal(over_all);
        reveal(run_in);
        assert(prefix_of(v.hist, h) && view_sound(v));
    }
    lemma_slot_ticks(h, cfg, run, units, ls, i, c);
    lemma_slot_known(h, cfg, run, units, i, c);
    lemma_cfg_at(h, cfg, run, units, i);
    lemma_all_pumped(h, cfg, run, units, i);
    lemma_led_known(h, cfg, run, units, i);
    let q = v.slots[c].q;
    let w = led_of(run, units, i).0;
    assert(slot_sound(q)) by { reveal(slots_sound) }
    assert(pumped(q.h3s)) by { reveal(all_pumped) }
    assert(crate::why_run::led_ok(w.ls[w.who[c]], q)) by { reveal(all_led) }
    assert(j == w.who[c] && 0 <= j < ls.len() && ls.len() == ms.len() && until_tick(ls[j], n) == Some(w.ls[j].acts)) by { reveal(same_lives) }
    assert(same_life(ls[j], ms[j]) && life_timed(h, ls[j]) && life_timed(h, ms[j])) by { reveal(same_lives) }
    let _ = crate::shut_owes::lemma_same_until(h, cfg, ls[j], ms[j], w.ls[j].acts, n);
    lemma_until_value(h, ls[j], ms[j], n);
}

/// The connection that owes at step `k` is open, and what is said of it then.
#[verifier::spinoff_prover]
pub proof fn lemma_view_known(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int, d: Duty)
    requires
        told_ok(t, h, cfg, ls, ms),
        lives_asleep(t, h, cfg, ms),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        in_debt(h, cfg, ms[j], pos(t.r, k), d),
        d is Read || d is Fin || d is Tls || uses(d) && owed_at(t.r, h, cfg, ms[j], d, k),
    ensures
        ({
            let (q, l, n) = (t.r.views[k].slots[c].q, led_of(t.run, t.units, t.at[k]).0.ls[j], pos(t.r, k));
            &&& t.run[t.at[k]] == t.r.views[k] && 0 <= t.at[k] < t.units.len()
            &&& t.r.views[k].hist == h.take(n)
            &&& known(h.take(n), cfg, l, q) && slot_sound(q) && pumped(q.h3s) && quictls::api_spec::tls_broke::unbroken(q)
            &&& q.h3s.conn.v_phase_spec() is Open
            &&& until_tick(ms[j], n) matches Some(a) && debt(h.take(n), cfg, ms[j], a, Some(ev_now(h[n])), d) && strip(a) == strip(l.acts)
                && starts(a) && starts(l.acts)
        }),
{
    lemma_view_at(t, h, cfg, ls, ms, j, c, k);
    lemma_owes_open(t, h, cfg, ls, ms, j, c, k, d);
}

/// The clock's unit at the head of a step that read it.
#[verifier::spinoff_prover]
pub proof fn lemma_clock_unit(t: Told, h: Seq<Ev>, cfg: SpecConfig, k: int)
    requires
        server_ok_run(h, cfg, t.run, t.units),
        woven_at_ok(t),
        t.r.ts.len() + 1 == t.r.views.len(),
        reads_at(t.r, k),
    ensures
        clock_next(t.run, t.units, t.at[k]),
{
    hide(server_ok_run);
    reveal(woven_at_ok);
    let (i, i2) = (t.at[k], t.at[k + 1]);
    assert(clock_first(t.r.ts[k], t.units, i, i2) && i2 < t.run.len());
    lemma_run_len(h, cfg, t.run, t.units);
    let (v0, v1) = (t.r.views[k], t.r.views[k + 1]);
    assert(t.run[i] == v0 && t.run[i2] == v1);
    if t.units[i] matches Unit::Observe { e } && e is Stop {
        crate::wrote::lemma_led_step(h, cfg, t.run, t.units, i);
        assert(unit_ok(t.run[i], t.units[i], t.run[i + 1]));
        lemma_later(h, cfg, t.run, t.units, i + 1, i2);
        assert(t.run[i + 1].hist == v0.hist.push(t.units[i]->Observe_e));
        lemma_hist_kept(h, cfg, t.run, t.units, i + 1, i2);
        assert(v1.hist[v0.hist.len() as int] == t.run[i + 1].hist[v0.hist.len() as int]);
    }
}

/// What the run has recorded stays.
pub proof fn lemma_hist_kept(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, a: int, b: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= a <= b <= units.len(),
        run[a].hist.len() > 0,
    ensures
        run[a].hist.is_prefix_of(run[b].hist),
    decreases b - a,
{
    hide(server_ok_run);
    if a < b {
        lemma_hist_kept(h, cfg, run, units, a, b - 1);
        crate::wrote::lemma_run_unit(h, cfg, run, units, b - 1);
    }
}

/// What is no longer open owes nothing of what it received: by its close (`shut_owes`), or else by `lives_asleep`.
#[verifier::spinoff_prover]
proof fn lemma_owes_open(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int, d: Duty)
    requires
        told_ok(t, h, cfg, ls, ms),
        lives_asleep(t, h, cfg, ms),
        0 <= j < ms.len(),
        reads_at(t.r, k),
        leads(t.run, t.units, t.at[k], c, j),
        in_debt(h, cfg, ms[j], pos(t.r, k), d),
        d is Read || d is Fin || d is Tls || uses(d) && owed_at(t.r, h, cfg, ms[j], d, k),
    ensures
        t.r.views[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
{
    let (v, l, n) = (t.r.views[k], ms[j], pos(t.r, k));
    lemma_debt_until(h.take(n), cfg, l, until_tick(l, n)->0, Some(ev_now(h[n])), crate::wake::timer_of(v, c), d);
    assert(owing(h, cfg, l, n, crate::wake::timer_of(v, c), d)) by {
        reveal(owing);
        reveal(owed_at);
    }
    if end_shown(v.slots[c].q.h3s.conn) && !(v.slots[c].q.h3s.conn.v_phase_spec() is Open) {
        assert(over_all(t.r, h) && woven_at_ok(t) && server_ok_run(h, cfg, t.run, t.units)) by {
            reveal(told_ok);
        }
        assert(t.r.views.len() == t.r.ts.len() + 1) by {
            reveal(over_all);
        }
        lemma_step_in(t.r, h, k);
        lemma_clock_unit(t, h, cfg, k);
        assert(t.run[t.at[k]] == v) by {
            reveal(woven_at_ok);
        }
        assert(lives_are(t.run, t.units, ls) && same_lives(ls, ms) && ticks_all(h, ls) && life_timed(h, ms[j])) by {
            reveal(told_ok);
        }
        crate::shut_owes::lemma_shut_ending(h, cfg, t.run, t.units, ls, ms, t.at[k], c, j);
        assert(false) by {
            reveal(owing);
        }
    }
    reveal(lives_asleep);
    assert(asleep_ok_in(h.take(n), cfg, ms, l, until_tick(l, n)->0, crate::wake::timer_of(v, c)) ==> false) by { reveal(owing) }
}

/// **`done_in` of what a stream brought.** The server's parameters let a stream's bytes come in (`params_wide`), so `rounds` are enough.
#[verifier::spinoff_prover]
pub proof fn lemma_read_soon(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, x: int, y: int, d: Duty)
    requires
        told_ok(t, h, cfg, ls, ms),
        lives_asleep(t, h, cfg, ms),
        params_wide(cfg),
        0 <= j < ms.len(),
        d is Read || d is Fin,
        reads_at(t.r, x) && reads_at(t.r, y) && x <= y,
        leads(t.run, t.units, t.at[x], c, j),
        debt_all(t.r, h, cfg, ms[j], d, x, y),
    ensures
        tries(t.r, h, cfg, ms[j], c, d, x, y, false) + 2 <= 5 * rounds(cfg, d),
{
    hide(server_ok_run);
    let e = lemma_slot_there(t, h, cfg, ls, ms, j, x, y, d);
    assert(leads(t.run, t.units, t.at[x], e, j) && leads(t.run, t.units, t.at[y], e, j));
    assert(0 <= t.at[x] <= t.units.len()) by {
        reveal(told_ok);
        reveal(woven_at_ok);
        reveal(over_all);
        lemma_run_len(h, cfg, t.run, t.units);
    }
    lemma_slot_stays(t, h, cfg, ls, ms, j, x, x, c, e);
    assert(in_debt(h, cfg, ms[j], pos(t.r, x), d) && in_debt(h, cfg, ms[j], pos(t.r, y), d)) by { reveal(debt_all) }
    lemma_view_known(t, h, cfg, ls, ms, j, c, x, d);
    lemma_view_known(t, h, cfg, ls, ms, j, c, y, d);
    let (q0, q1) = (t.r.views[x].slots[c].q, t.r.views[y].slots[c].q);
    let (n0, n1) = (pos(t.r, x), pos(t.r, y));
    let (l0, l1) = (led_of(t.run, t.units, t.at[x]).0.ls[j], led_of(t.run, t.units, t.at[y]).0.ls[j]);
    let (a0, a1) = (until_tick(ms[j], n0)->0, until_tick(ms[j], n1)->0);
    lemma_debt_unread(h.take(n0), cfg, ms[j], a0, Some(ev_now(h[n0])), d);
    lemma_debt_unread(h.take(n1), cfg, ms[j], a1, Some(ev_now(h[n1])), d);
    let id = match d {
        Duty::Read(id, _) => id,
        Duty::Fin(id) => id,
        _ => 0,
    };
    lemma_unread_same(h.take(n0), a0, l0.acts, id);
    lemma_unread_same(h.take(n1), a1, l1.acts, id);
    let (m0, m1) = match d {
        Duty::Read(_, n) => (n, n),
        _ => (h3_read(l0.acts, id).0, h3_read(l1.acts, id).0),
    };
    lemma_unread_stuck(h.take(n0), cfg, l0, q0, id, m0);
    lemma_unread_stuck(h.take(n1), cfg, l1, q1, id, m1);
    assert(server_ok_run(h, cfg, t.run, t.units) && woven_at_ok(t) && over_all(t.r, h)) by { reveal(told_ok) }
    assert(t.at[x] <= t.at[y] && t.r.ts.len() + 1 == t.r.views.len()) by {
        reveal(woven_at_ok);
        reveal(over_all);
    }
    assert(m0 == m1) by {
        if d is Fin {
            lemma_later(h, cfg, t.run, t.units, t.at[x], t.at[y]);
            assert(l0.acts.is_prefix_of(l1.acts)) by { reveal(later) }
            lemma_end_stays(h.take(n0), l0.acts, h.take(n1), l1.acts, id, m0);
            assert(ended_at(frames_in(h.take(n1), l1.acts), id, m0) && ended_at(frames_in(h.take(n1), l1.acts), id, m1));
        }
    }
    lemma_pumps_fell(t, h, cfg, x, y, c, j);
    lemma_stuck_fell(q0, q1, id, m0, pumps_in(t.run, t.units, t.at[x], t.at[y], c));
    lemma_tries_pumps(t, h, cfg, ms[j], c, d, x, y, false);
    assert(cfg.params@.initial_max_data as nat / 4096 >= 256);
}

/// Byte `n` of TLS's level `lv` waits: TLS was given no more than a buffer less than that.
#[verifier::opaque]
pub open spec fn held_back(q: SpecQuicServer, lv: Level, n: nat) -> bool {
    &&& q.h3s.conn.v_phase_spec() is Open
    &&& read_of(q.log, lv).len() <= n < read_of(q.log, lv).len() + 2 * B_PUMP
    &&& got_to(q.log, lv, n)
}

proof fn lemma_debt_held(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, l0: Life, q: SpecQuicServer, lv: Level, n: nat)
    requires
        debt(h, cfg, l, a, until, Duty::Tls(lv, n)),
        known(h, cfg, l0, q),
        strip(a) == strip(l0.acts),
        starts(a) && starts(l0.acts),
        slot_sound(q),
        q.h3s.conn.v_phase_spec() is Open,
    ensures
        held_back(q, lv, n),
{
    lemma_blind(h, a);
    lemma_blind(h, l0.acts);
    lemma_strip_reads(a, 0, lv);
    lemma_strip_reads(l0.acts, 0, lv);
    assert(slot_told(h, cfg, l0, q)) by { reveal(known) }
    lemma_tls_told(h, cfg, l0, q, lv);
    assert(all_waits(q)) by { reveal(slot_sound) }
    lemma_given_few(q, lv, n);
    reveal(held_back);
}

/// **`done_in` of what arrived for TLS**: two pumps, whatever the configuration.
#[verifier::spinoff_prover]
pub proof fn lemma_tls_soon(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, x: int, y: int, d: Duty)
    requires
        told_ok(t, h, cfg, ls, ms),
        lives_asleep(t, h, cfg, ms),
        0 <= j < ms.len(),
        d is Tls,
        reads_at(t.r, x) && reads_at(t.r, y) && x <= y,
        leads(t.run, t.units, t.at[x], c, j),
        debt_all(t.r, h, cfg, ms[j], d, x, y),
    ensures
        tries(t.r, h, cfg, ms[j], c, d, x, y, false) + 2 <= 5 * rounds(cfg, d),
{
    hide(server_ok_run);
    let e = lemma_slot_there(t, h, cfg, ls, ms, j, x, y, d);
    assert(0 <= t.at[x] <= t.units.len()) by {
        reveal(told_ok);
        reveal(woven_at_ok);
        reveal(over_all);
        lemma_run_len(h, cfg, t.run, t.units);
    }
    lemma_slot_stays(t, h, cfg, ls, ms, j, x, x, c, e);
    assert(in_debt(h, cfg, ms[j], pos(t.r, x), d) && in_debt(h, cfg, ms[j], pos(t.r, y), d)) by { reveal(debt_all) }
    lemma_view_known(t, h, cfg, ls, ms, j, c, x, d);
    lemma_view_known(t, h, cfg, ls, ms, j, c, y, d);
    let (q0, q1) = (t.r.views[x].slots[c].q, t.r.views[y].slots[c].q);
    let (n0, n1) = (pos(t.r, x), pos(t.r, y));
    let (l0, l1) = (led_of(t.run, t.units, t.at[x]).0.ls[j], led_of(t.run, t.units, t.at[y]).0.ls[j]);
    let (lv, n) = (d->Tls_0, d->Tls_1);
    lemma_debt_held(h.take(n0), cfg, ms[j], until_tick(ms[j], n0)->0, Some(ev_now(h[n0])), l0, q0, lv, n);
    lemma_debt_held(h.take(n1), cfg, ms[j], until_tick(ms[j], n1)->0, Some(ev_now(h[n1])), l1, q1, lv, n);
    assert(server_ok_run(h, cfg, t.run, t.units) && woven_at_ok(t) && over_all(t.r, h)) by { reveal(told_ok) }
    assert(t.at[x] <= t.at[y] && t.r.ts.len() + 1 == t.r.views.len()) by {
        reveal(woven_at_ok);
        reveal(over_all);
    }
    lemma_pumps_fell(t, h, cfg, x, y, c, j);
    lemma_held_fell(q0, q1, lv, n, pumps_in(t.run, t.units, t.at[x], t.at[y], c));
    lemma_tries_pumps(t, h, cfg, ms[j], c, d, x, y, false);
}

proof fn lemma_held_fell(a: SpecQuicServer, b: SpecQuicServer, lv: Level, n: nat, m: nat)
    requires
        held_back(a, lv, n),
        held_back(b, lv, n),
        fell(a, b, m),
    ensures
        m <= 1,
{
    reveal(held_back);
    reveal(fell);
    assert(given_one(a, b, lv, n, m));
    assert(m >= 2 ==> m * B_PUMP >= 2 * B_PUMP) by (nonlinear_arith);
}

/// The slot from step `x` to step `y`, its pumps counted.
proof fn lemma_pumps_fell(t: Told, h: Seq<Ev>, cfg: SpecConfig, x: int, y: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, t.run, t.units),
        woven_at_ok(t),
        t.r.ts.len() + 1 == t.r.views.len(),
        0 <= x <= y < t.r.ts.len(),
        leads(t.run, t.units, t.at[x], c, j),
        leads(t.run, t.units, t.at[y], c, j),
    ensures
        fell(t.run[t.at[x]].slots[c].q, t.run[t.at[y]].slots[c].q, pumps_in(t.run, t.units, t.at[x], t.at[y], c)),
{
    hide(server_ok_run);
    lemma_run_len(h, cfg, t.run, t.units);
    assert(t.at.len() == t.r.views.len()) by { reveal(woven_at_ok) }
    lemma_all_named(t, x, y);
    lemma_span_fell(h, cfg, t.run, t.units, t.at[x], t.at[y], c, j);
}

proof fn lemma_stuck_fell(a: SpecQuicServer, b: SpecQuicServer, id: u64, n: nat, m: nat)
    requires
        stuck(a, id, n),
        stuck(b, id, n),
        fell(a, b, m),
    ensures
        m <= TURNS_MOST,
{
    reveal(stuck);
    reveal(fell);
    assert(fell_one(a.h3s.conn, b.h3s.conn, id, n, m));
}

/// **`moves::done_soon`**.
pub proof fn lemma_done_soon(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>)
    requires
        told_ok(t, h, cfg, ls, ms),
        lives_asleep(t, h, cfg, ms),
        params_ok(cfg) && params_wide(cfg),
    ensures
        done_soon(t, h, cfg, ms),
{
    reveal(done_soon);
    assert forall|j: int, c: ConnId, x: int, y: int, d: Duty| 0 <= j < ms.len() && uses(d) implies #[trigger] done_in(
        t,
        h,
        cfg,
        ms,
        j,
        c,
        x,
        y,
        d,
    ) by {
        reveal(done_in);
        if x <= y && reads_at(t.r, x) && reads_at(t.r, y) && leads(t.run, t.units, t.at[x], c, j) && debt_all(t.r, h, cfg, ms[j], d, x, y) {
            match d {
                Duty::Reply(id) => crate::replies::lemma_reply_soon(t, h, cfg, ls, ms, j, c, x, y, id),
                Duty::Tls(..) => lemma_tls_soon(t, h, cfg, ls, ms, j, c, x, y, d),
                _ => lemma_read_soon(t, h, cfg, ls, ms, j, c, x, y, d),
            }
        }
    }
}

} // verus!
