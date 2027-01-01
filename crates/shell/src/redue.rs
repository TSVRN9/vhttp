//! RFC 9000 §5.1.1 over the run: at every view an open connection short of a connection ID has its redraw due now, or a timer unit
//! refused its draw and no datagram with a packet has reached it since (`lemma_due`). No unit but the timer's leaves a due redraw
//! not due (`quic::api_spec::conn_paths::v_due_kept`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::theorem::*;

use quic::api_spec::conn_paths::{v_due, v_due_kept, v_wants_id};
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::p4d_pipe::rx_of_kp;
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
use quic::route::{CidUpdate, ConnId};
use quic::route::SpecRoute;
use quictls::api::*;
use quictls::api_spec::qs_kp::qs_nn;
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
use quictls::redraw::*;

verus! {

/// Open and short of a connection ID.
pub open spec fn short(q: SpecQuicServer) -> bool {
    q.h3s.conn.v_phase_spec() is Open && v_wants_id(q.h3s.conn)
}

/// The unit logged a packet of slot `c`'s connection.
#[verifier::opaque]
pub open spec fn heard(old: SpecServer, new: SpecServer, c: ConnId) -> bool {
    new.slots[c].q.h3s.conn.rx_log.len() > old.slots[c].q.h3s.conn.rx_log.len()
}

/// Unit `u`, a timer's, left slot `c` short: its part was fresh, and a draw of its randomness held a real repeat.
#[verifier::opaque]
pub open spec fn refused(old: SpecServer, u: Unit, new: SpecServer, c: ConnId) -> bool {
    u matches Unit::Timer { now, rnd } && short(new.slots[c].q) && crate::theorem::conn_fresh(old.route, rnd.conn) && quic::cid::draw_repeated(
        new.slots[c].q.h3s.conn.cids.local_cids, old.slots[c].q.h3s.conn.cids.local_cids.ever_spec().len() as int, rnd.conn)
}

/// Unit `j` refused `c` a draw, the slot has been there since, and no datagram with a packet reached it.
#[verifier::opaque]
pub open spec fn unheard_since(run: Seq<SpecServer>, units: Seq<Unit>, j: int, k: int, c: ConnId) -> bool {
    &&& 0 <= j < k
    &&& refused(run[j], units[j], run[j + 1], c)
    &&& forall|i: int| j < i < k ==> !#[trigger] heard(run[i], run[i + 1], c)
    &&& forall|i: int| j < i <= k ==> (#[trigger] run[i]).slots.contains_key(c)
}

/// Due now, or refused and unheard since.
pub open spec fn accounted(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> bool {
    v_due(run[k].slots[c].q.h3s.conn) || exists|j: int| #[trigger] unheard_since(run, units, j, k, c)
}

/// Views `k` and `k + 2` are a turn's before and after it read the clock and drew: the draw is `h[q]` of view `j`'s history, the latest.
pub open spec fn turn_from(run: Seq<SpecServer>, units: Seq<Unit>, k: int, q: int) -> bool {
    &&& 0 <= k && k + 2 < units.len()
    &&& units[k] is Observe && units[k + 1] is Observe
    &&& q == run[k].hist.len() + 1
    &&& run[k + 2].hist.len() == q + 1
}

/// No timer's unit issued from view `a` to view `b`, and no slot was opened.
#[verifier::opaque]
pub open spec fn no_issue(run: Seq<SpecServer>, units: Seq<Unit>, a: int, b: int) -> bool {
    forall|i: int|
        a <= i < b ==> !(#[trigger] units[i] is Timer) && forall|d: ConnId| #[trigger] run[i + 1].slots.contains_key(d) ==> run[i].slots.contains_key(d)
}

/// The turn that began at view `k0` recorded, by unit `j` before view `k`, its first pool, which holds a bad candidate for
/// the table as it is, no ID having been issued in the turn before.
#[verifier::opaque]
pub open spec fn noted(run: Seq<SpecServer>, units: Seq<Unit>, k0: int, j: int, k: int) -> bool {
    let q = run[k0].hist.len() + 1int;
    &&& turn_from(run, units, k0, q)
    &&& k0 + 2 <= j < k && j < units.len()
    &&& turn_draw(run[j].hist, q)
    &&& units[j] == (Unit::Deferred { pool: crate::io::first_of(run[j].hist[q]->Rand_bytes) })
    &&& exists|x: int| 0 <= x < n_cands() && #[trigger] bad_cand(crate::io::first_of(run[j].hist[q]->Rand_bytes), run[j].route, None, x)
    &&& no_issue(run, units, k0, j)
}

/// Slot `c` is there at every view from `a` to `b`.
#[verifier::opaque]
pub open spec fn present(run: Seq<SpecServer>, a: int, b: int, c: ConnId) -> bool {
    forall|x: int| a <= x <= b ==> (#[trigger] run[x]).slots.contains_key(c)
}

/// The redraw of slot `c` was left due in that turn (`noted`), and no packet of `c`'s has been logged in a later turn.
#[verifier::opaque]
pub open spec fn left_by(run: Seq<SpecServer>, units: Seq<Unit>, k0: int, j: int, k: int, c: ConnId) -> bool {
    let q = run[k0].hist.len() + 1int;
    &&& noted(run, units, k0, j, k)
    &&& present(run, k0, k, c)
    &&& forall|i: int| j < i < k ==> #[trigger] heard(run[i], run[i + 1], c) ==> turn_draw(run[i + 1].hist, q)
}

/// The redraw of slot `c` has its ground at view `i`: the draw was refused and no packet of `c`'s logged since, or a turn
/// recorded why it was left.
pub open spec fn grounded(run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId) -> bool {
    ||| exists|j: int| #[trigger] unheard_since(run, units, j, i, c)
    ||| exists|k0: int, j: int| #[trigger] left_by(run, units, k0, j, i, c)
}

/// At view `i`, every open slot short of an ID has its ground.
#[verifier::opaque]
pub open spec fn marked(run: Seq<SpecServer>, units: Seq<Unit>, i: int) -> bool {
    forall|c: ConnId| #[trigger] run[i].slots.contains_key(c) && short(run[i].slots[c].q) ==> grounded(run, units, i, c)
}

/// Slot `c` of view `b` waits for a redraw at `now`, and view `a` had it in other words: it was due already, and no packet
/// of its connection has been logged since.
pub open spec fn carried(a: SpecServer, b: SpecServer, c: ConnId) -> bool {
    &&& a.slots.contains_key(c)
    &&& ({
        ||| b.slots[c] == a.slots[c]
        ||| short(a.slots[c].q) && v_due(a.slots[c].q.h3s.conn) && b.slots[c].q.h3s.conn.rx_log.len() == a.slots[c].q.h3s.conn.rx_log.len()
    })
}

/// What a turn from view `i0` to view `i1`, at clock `now`, leaves of the redraws whose wait is over: of a slot it had, one it
/// left as it was, or one it recorded.
#[verifier::opaque]
pub open spec fn turn_left(run: Seq<SpecServer>, units: Seq<Unit>, i0: int, i1: int, now: u64) -> bool {
    forall|c: ConnId| #[trigger] run[i1].slots.contains_key(c) && run[i0].slots.contains_key(c) && short(run[i1].slots[c].q)
        && wait_over(run[i1], c, now) ==> carried(run[i0], run[i1], c) || exists|j: int| #[trigger] noted(run, units, i0, j, i1)
}

/// Slot `c` is open and a redraw of its is armed and due at `now` (`conn_paths::v_due`).
pub open spec fn wait_over(v: SpecServer, c: ConnId, now: u64) -> bool {
    &&& v.slots.contains_key(c)
    &&& v.slots[c].q.h3s.conn.v_phase_spec() is Open
    &&& v.slots[c].q.h3s.conn.redraw_at <= now
    &&& v.slots[c].q.h3s.conn.redraw_at < u64::MAX
}

/// What a turn's second half leaves, from view `vt` to view `v3` (before the transmit) and `v4`: the work's slot, if its wait is
/// over at the end and no timer was due at the turn's start or one was served, is recorded just after the run the timer's part
/// was given (no timer was due, and the pool `p` as drawn says why).
#[verifier::opaque]
pub open spec fn work_noted(vt: SpecServer, v4: SpecServer, now: u64, due: bool, served: Option<ConnId>, touched: Option<ConnId>, p: Seq<u8>,
    run: Seq<SpecServer>, units: Seq<Unit>, r0: Seq<SpecServer>, r1: Seq<Unit>) -> bool {
    touched is Some && vt.slots.contains_key(touched->Some_0) && wait_over(v4, touched->Some_0, now) && (due ==> served is Some) ==> {
        &&& !due
        &&& units.len() < r1.len() && units.len() < r0.len()
        &&& r0[units.len() as int] == run.last()
        &&& r1[units.len() as int] == (Unit::Deferred { pool: p })
        &&& crate::theorem::spare_bad(p, run.last().route)
    }
}

/// Unit `j`, at or after unit `m`, records pool `p` in the turn's state `vt` or after its datagram, no ID having been issued
/// since unit `m`.
pub open spec fn work_record(vt: SpecServer, p: Seq<u8>, m: int, run: Seq<SpecServer>, units: Seq<Unit>, j: int) -> bool {
    &&& m <= j < units.len()
    &&& units[j] == (Unit::Deferred { pool: p })
    &&& crate::theorem::spare_bad(p, run[j].route)
    &&& crate::draws::turn_on(vt.hist, run[j].hist)
    &&& no_issue(run, units, m, j)
}

/// What a turn's second half, from view `vt` to view `v4`, leaves of the redraws whose wait is over (`work_noted`, over its
/// units: those from `m` on).
#[verifier::opaque]
pub open spec fn half_noted(vt: SpecServer, v4: SpecServer, now: u64, due: bool, served: Option<ConnId>, p: Seq<u8>, m: int,
    run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    forall|c: ConnId| #[trigger] vt.slots.contains_key(c) && wait_over(v4, c, now) && (due ==> served is Some) && v4.slots[c] != vt.slots[c]
        ==> !due && exists|j: int| #[trigger] work_record(vt, p, m, run, units, j)
}

proof fn lemma_dgram_due(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, c: ConnId)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
    ensures
        v_due_kept(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn),
{
    match shell_route(old, d, from) {
        SpecRoute::Existing(e) if e == c && delivered(old, c, d, from, now, rnd, new) => {
            let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
            lemma_armed_receive(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
        },
        SpecRoute::Reset(e) if e == c => {
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(old.slots[c].q, tail, now, new.slots[c].q, ev);
            lemma_armed_reset(old.slots[c].q, tail, now, new.slots[c].q, ev);
        },
        SpecRoute::NewInitial => {
            assert(initial_ok(old, d, from, now, rnd, new));
            assert(new.slots[c] == old.slots[c]);
        },
        _ => {
            assert(new.slots[c] == old.slots[c]);
        },
    }
}

proof fn lemma_call_due(a: SpecQuicServer, b: SpecQuicServer)
    requires
        shell_moved(a, b),
    ensures
        v_due_kept(a.h3s.conn, b.h3s.conn),
{
    if exists|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(a, b, out) {
        let out = choose|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(a, b, out);
        lemma_armed_poll(a, b, out);
    } else if qs_retire_step(a, b) {
        lemma_armed_retire(a, b);
    } else if qs_count_step(a, b) {
        lemma_armed_count(a, b);
    } else {
        let (id, resp, fin, ev, r) = choose|id: u64, resp: h3::message::SpecResponse, fin: bool, ev: Seq<AppEvent>, r: Result<(), quic::h3_server_api::SendError>|
            #[trigger] respond_step(a, id, resp, fin, b, ev, r);
        lemma_armed_respond(a, id, resp, fin, b, ev, r);
    }
}

proof fn lemma_part_due(a: SpecQuicServer, end: bool, now: u64, b: SpecQuicServer)
    requires
        part_step(a, end, now, b),
    ensures
        v_due_kept(a.h3s.conn, b.h3s.conn),
{
    if !end && a.h3s.started && conn_open(a) && exists|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(a, b, ev) {
        let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(a, b, ev);
        lemma_armed_goaway(a, b, ev);
    } else {
        lemma_armed_end(a, b, now);
    }
}

proof fn lemma_chain_due(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, m: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        new.hist.len() >= old.hist.len(),
        0 <= m < chain.len(),
    ensures
        v_due_kept(chain[0].h3s.conn, chain[m].h3s.conn),
    decreases m,
{
    if m > 0 {
        lemma_chain_due(old, c, now, new, chain, paths, m - 1);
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

/// One unit on a slot there was: a due redraw stays due, or the unit refused a draw, or the slot was short, not due, and stays so.
proof fn lemma_unit_due(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        short(new.slots[c].q),
    ensures
        heard(old, new, c) ==> v_due(new.slots[c].q.h3s.conn),
        v_due_kept(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn) || refused(old, u, new, c)
            || short(old.slots[c].q) && !v_due(old.slots[c].q.h3s.conn),
{
    reveal(heard);
    reveal(refused);
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    match u {
        Unit::Datagram { d, from, now, rnd } => lemma_dgram_due(old, d, from, now, rnd, new, c),
        Unit::Timer { now, rnd } => {
            let (e, ev) = choose|e: ConnId, ev: Seq<AppEvent>|
                old.timers.contains_key(e) && old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] timeout_step(
                    old.slots[e].q, now, rnd.conn, new.slots[e].q, ev) && units_frame(old, new, Some(e))
                    && (crate::theorem::conn_fresh(old.route, rnd.conn) && new.slots[e].q.h3s.conn.v_phase_spec() is Open
                    ==> quic::api_spec::conn_paths::v_short_refused(old.slots[e].q.h3s.conn, new.slots[e].q.h3s.conn, rnd.conn));
            if e == c {
                lemma_short_timeout(a, now, rnd.conn, b, ev);
                reveal(v_due);
            }
        },
        Unit::Pump { now, rnd } => {
            let (e, ev, prog) = choose|e: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
                old.backlog.contains(e) && old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] pump_step(
                    old.slots[e].q, now, rnd, new.slots[e].q, ev, prog) && units_frame(old, new, Some(e));
            if e == c {
                lemma_armed_pump(a, now, rnd, b, ev, prog);
            }
        },
        Unit::Transmit { slot, now } => if slot == c {
            let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, slot, now, new, chain, paths);
            lemma_chain_due(old, c, now, new, chain, paths, chain.len() - 1);
        },
        Unit::Slot { c: e } => if e == c {
            lemma_call_due(a, b);
        },
        Unit::Part { c: e, end, now } => if e == c {
            lemma_part_due(a, end, now, b);
        },
        Unit::Told { c: e, d, from, now } => if e == c {
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(a, tail, now, b, ev);
            lemma_armed_reset(a, tail, now, b, ev);
        },
        _ => {},
    }
}

/// RFC 9000 §5.1.1: only a timer's unit issues a connection ID, and each it issues is one its random input drew.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_issued(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
    ensures
        match u {
            Unit::Timer { rnd, .. } => quic::conn::issued_from(old.slots[c].q.h3s.conn.cids.issued_g, new.slots[c].q.h3s.conn.cids.issued_g,
                quic::conn::rand_cids(rnd.conn)),
            _ => new.slots[c].q.h3s.conn.cids.issued_g == old.slots[c].q.h3s.conn.cids.issued_g,
        },
{
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    match u {
        Unit::Datagram { d, from, now, rnd } => lemma_dgram_due(old, d, from, now, rnd, new, c),
        Unit::Timer { now, rnd } => {
            let (e, ev) = choose|e: ConnId, ev: Seq<AppEvent>|
                old.timers.contains_key(e) && old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] timeout_step(
                    old.slots[e].q, now, rnd.conn, new.slots[e].q, ev) && units_frame(old, new, Some(e));
            if e == c {
                quictls::drawn::lemma_drew(a, b, Seq::empty(), 0, now, rnd, rnd.conn, ev, (0, 0, 0));
            }
        },
        Unit::Pump { now, rnd } => {
            let (e, ev, prog) = choose|e: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
                old.backlog.contains(e) && old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] pump_step(
                    old.slots[e].q, now, rnd, new.slots[e].q, ev, prog) && units_frame(old, new, Some(e));
            if e == c {
                lemma_armed_pump(a, now, rnd, b, ev, prog);
            }
        },
        Unit::Transmit { slot, now } => if slot == c {
            let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, slot, now, new, chain, paths);
            lemma_chain_due(old, c, now, new, chain, paths, chain.len() - 1);
        },
        Unit::Slot { c: e } => if e == c {
            lemma_call_due(a, b);
        },
        Unit::Part { c: e, end, now } => if e == c {
            lemma_part_due(a, end, now, b);
        },
        Unit::Told { c: e, d, from, now } => if e == c {
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(old.slots[c].q, tail, now, new.slots[c].q, ev);
            lemma_armed_reset(old.slots[c].q, tail, now, new.slots[c].q, ev);
            reveal(v_due);
        },
        _ => {},
    }
}

/// One step of the induction (split from `lemma_due` for the rlimit): a slot not due after unit `k - 1`.
proof fn lemma_due_step(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        0 < k < run.len(),
        run[k - 1].slots.contains_key(c),
        run[k].slots.contains_key(c),
        !v_due(run[k].slots[c].q.h3s.conn),
        refused(run[k - 1], units[k - 1], run[k], c) || !heard(run[k - 1], run[k], c) && accounted(run, units, k - 1, c)
            && !v_due(run[k - 1].slots[c].q.h3s.conn),
    ensures
        accounted(run, units, k, c),
{
    reveal(unheard_since);
    if refused(run[k - 1], units[k - 1], run[k], c) {
        assert(unheard_since(run, units, k - 1, k, c));
    } else {
        let j = choose|j: int| #[trigger] unheard_since(run, units, j, k - 1, c);
        assert(unheard_since(run, units, j, k, c));
    }
}

/// At every view, an open slot short of an ID is due, or was refused a draw and not heard from since.
pub proof fn lemma_due(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        0 <= k < run.len(),
        run[k].slots.contains_key(c),
        short(run[k].slots[c].q),
    ensures
        accounted(run, units, k, c),
    decreases k,
{
    if k == 0 {
        assert(run[0].slots =~= Map::empty());
    } else {
        let (old, u, new) = (run[k - 1], units[k - 1], run[k]);
        assert(unit_ok(old, u, new) && unit_turn(old, u));
        if !old.slots.contains_key(c) {
            let (d, now, r, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
            lemma_armed_accept(d, 0, now, r, tp, new.slots[c].q, ev);
        } else {
            lemma_unit_due(old, u, new, c);
            let (a, b) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
            if !v_due(b) {
                assert(!heard(old, new, c));
                if !refused(old, u, new, c) {
                    assert(short(old.slots[c].q) && !v_due(a)) by {
                        reveal(v_due);
                    }
                    lemma_due(h, cfg, run, units, k - 1, c);
                }
                lemma_due_step(run, units, k, c);
            }
        }
    }
}

} // verus!
