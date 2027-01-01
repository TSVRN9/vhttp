//! RFC 9000 §5.1.1 over the run: an open connection short of a connection ID has its redraw due, which its timer's unit comes for, or
//! a ground: a timer unit refused its draw and no datagram with a packet has reached it since, or a turn recorded why it was left
//! (`grounded`, kept from turn to turn by `marks`). No unit but the timer's leaves a due redraw not due
//! (`quic::api_spec::conn_paths::v_due_kept`).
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

/// Unit `j` is a timer's whose part of the draw was not fresh (it issues nothing, and arms the redraw all the same), on a slot
/// that view `i0` had.
pub open spec fn stale_at(run: Seq<SpecServer>, units: Seq<Unit>, i0: int, j: int) -> bool {
    &&& units[j] matches Unit::Timer { now, rnd } && !crate::theorem::conn_fresh(run[j].route, rnd.conn)
    &&& exists|c: ConnId| #[trigger] run[i0].slots.contains_key(c) && run[j + 1].slots[c] != run[j].slots[c]
}

/// A turn from view `i0` to view `i1` with such a unit recorded why.
#[verifier::opaque]
pub open spec fn stales_noted(run: Seq<SpecServer>, units: Seq<Unit>, i0: int, i1: int) -> bool {
    (exists|j: int| i0 <= j < i1 && #[trigger] stale_at(run, units, i0, j)) ==> exists|j: int| #[trigger] noted(run, units, i0, j, i1)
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

/// At view `i`, every open slot short of an ID whose redraw is not due has its ground: a due one the timer's unit comes for.
#[verifier::opaque]
pub open spec fn marked(run: Seq<SpecServer>, units: Seq<Unit>, i: int) -> bool {
    forall|c: ConnId| #[trigger] run[i].slots.contains_key(c) && short(run[i].slots[c].q) && !v_due(run[i].slots[c].q.h3s.conn)
        ==> grounded(run, units, i, c)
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

/// One unit on a slot there was, its part of the draw fresh if a timer's: a due redraw stays due, or the unit refused a draw, or the slot was short, not due, and stays so.
pub(crate) proof fn lemma_unit_due(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        u matches Unit::Timer { now, rnd } ==> crate::theorem::conn_fresh(old.route, rnd.conn),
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

} // verus!
