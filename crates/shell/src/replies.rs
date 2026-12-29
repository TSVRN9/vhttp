//! That a request that came is answered after a few pumps, whatever else comes meanwhile (`moves::done_in` of `Duty::Reply`): the half of
//! clause E6 that no wait shows, since a busy connection never waits.
//! - The server answers the request of the least stream ID first, one at a time, and none while an earlier answer waits for room to be
//!   sent. So what a request waits for is the requests of smaller IDs: at most as many as a client may have streams open
//!   (`quic::h3s_once::h3s_ahead`), and one answered never comes back (`h3s_once`).
//! - Every unit that moves a connection answers its next request, or leaves output waiting (`flushed::work_ends`). So from one turn to a
//!   later one, if no output waits at the later and some did at the earlier, or the connection was pumped in between, then a request
//!   of a smaller ID was answered (`nearer`). At a clock read where the response is owed and could go out no output waits
//!   (`held_back::lemma_none_ahead`), and the stream was not cut off (`not_cut::lemma_not_cut`). So there are at most two pumps to each request ahead of it, and one more.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::compose::is_work;
use crate::dropped::{slot_sound, slots_sound};
use crate::exact::*;
use crate::fair::*;
use crate::flushed::*;
use crate::lives::*;
use crate::master::*;
use crate::moves::*;
use crate::no_reply_lost::lemma_reply_or_ask;
use crate::owed::*;
use crate::soon::*;
use crate::strip::*;
use crate::theorem::*;
use crate::turn_lives::*;
use crate::units::{request_met, tail_served, unit_served};
use crate::waited_lives::lemma_life_kept;
use quic::api::conn::conn_inv;
use quic::api_spec::conn_rx::conn_dropped;
use quic::api_spec::h3s_compose::h3s_step_send_response;
use quic::api_spec::h3s_view::SpecH3Server;
use quic::datagram::PathId;
use quic::h3_server_api::{h3s_held_ok, h3s_next_req, h3s_req_due, h3s_shut_ok, SendError};
use quic::h3s_event::AppEvent;
use quic::h3s_once::*;
use quic::route::{CidUpdate, ConnId};
use quictls::api::{qs_inv, qs_poll_cids_step, qs_retire_step};
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};

verus! {

// =====================================================================================================================
// One connection
// =====================================================================================================================

/// Request `id` waits for its answer: the open connection holds it.
#[verifier::opaque]
pub open spec fn waits(q: SpecQuicServer, id: u64) -> bool {
    &&& q.h3s.conn.v_phase_spec() is Open
    &&& h3s_held_ok(q.h3s)
    &&& q.h3s.held.contains_key(id)
}

/// Output waits to be sent, so no request is answered.
pub open spec fn blocked(q: SpecQuicServer) -> bool {
    !q.h3s.v_idle_spec()
}

/// From `a` to `b`, with or without a pump between them: if none is blocked now, and it was or was pumped, then a request before `id` was
/// answered.
#[verifier::opaque]
pub open spec fn nearer(a: SpecQuicServer, b: SpecQuicServer, id: u64, m: nat) -> bool {
    !blocked(b) && (blocked(a) || m > 0) ==> exists|y: u64| #[trigger] h3s_passed(a.h3s, b.h3s, id, y)
}

proof fn lemma_nearer_still(a: SpecQuicServer, b: SpecQuicServer, id: u64)
    requires
        blocked(a) ==> blocked(b),
    ensures
        nearer(a, b, id, 0),
{
    reveal(nearer);
}

/// A request that waits at `a` and at `b` waits at `m`, between them.
proof fn lemma_waits_between(a: SpecQuicServer, m: SpecQuicServer, b: SpecQuicServer, id: u64, i: nat, k: nat)
    requires
        waits(a, id) && waits(b, id),
        fell(a, m, i) && fell(m, b, k),
        h3s_held_ok(m.h3s),
    ensures
        waits(m, id),
{
    reveal(waits);
    reveal(fell);
    lemma_held_waits(a.h3s, id);
    lemma_held_waits(b.h3s, id);
    assert(h3s_asks(m.h3s, id) && !h3s_gone(m.h3s, id)) by { reveal(h3s_once) }
    lemma_waits_held(m.h3s, id);
}

/// A request passed between `p` and `q` was between `a` and `b` around them.
proof fn lemma_passed_wider(a: SpecQuicServer, p: SpecQuicServer, q: SpecQuicServer, b: SpecQuicServer, id: u64, i: nat, k: nat)
    requires
        waits(a, id) && waits(b, id),
        fell(a, p, i) && fell(q, b, k),
        p.h3s.conn.v_phase_spec() is Open,
        exists|y: u64| #[trigger] h3s_passed(p.h3s, q.h3s, id, y),
    ensures
        exists|y: u64| #[trigger] h3s_passed(a.h3s, b.h3s, id, y),
{
    reveal(waits);
    reveal(fell);
    lemma_held_waits(a.h3s, id);
    reveal(h3s_once);
    let y = choose|y: u64| #[trigger] h3s_passed(p.h3s, q.h3s, id, y);
    assert(h3s_gone(b.h3s, y));
    assert(!h3s_gone(a.h3s, y)) by {
        if h3s_gone(a.h3s, y) {
            assert(h3s_gone(p.h3s, y));
        }
    }
    assert(!conn_dropped(a.h3s.conn, y)) by {
        if conn_dropped(a.h3s.conn, y) {
            assert(conn_dropped(p.h3s.conn, y));
        }
    }
    assert(h3s_passed(a.h3s, b.h3s, id, y));
}

proof fn lemma_nearer_trans(a: SpecQuicServer, m: SpecQuicServer, b: SpecQuicServer, id: u64, i: nat, k: nat)
    requires
        waits(a, id) && waits(m, id) && waits(b, id),
        fell(a, m, i) && fell(m, b, k),
        nearer(a, m, id, i) && nearer(m, b, id, k),
    ensures
        nearer(a, b, id, i + k),
{
    reveal(nearer);
    if !blocked(b) && (blocked(a) || i + k > 0) {
        assert(m.h3s.conn.v_phase_spec() is Open && a.h3s.conn.v_phase_spec() is Open) by { reveal(waits) }
        lemma_fell_refl(a);
        lemma_fell_refl(b);
        if blocked(m) || k > 0 {
            lemma_passed_wider(a, m, b, b, id, i, 0);
        } else {
            lemma_passed_wider(a, a, m, b, id, 0, k);
        }
    }
}

/// The shell's answer is to a request before `id`, for `id` still waits.
proof fn lemma_answer_passed(a: SpecQuicServer, b: SpecQuicServer, id: u64)
    requires
        shell_answered(a, b),
        waits(a, id) && waits(b, id),
    ensures
        exists|y: u64| #[trigger] h3s_passed(a.h3s, b.h3s, id, y),
{
    reveal(waits);
    let (y, resp, fin, ev, r) = choose|y: u64, resp: h3::message::SpecResponse, fin: bool, ev: Seq<AppEvent>, r: Result<(), SendError>|
        #[trigger] respond_step(a, y, resp, fin, b, ev, r) && h3s_next_req(a.h3s, y) && r != Err::<(), SendError>(
            SendError::Busy,
        );
    reveal(respond_step);
    reveal(h3s_step_send_response);
    lemma_held_waits(a.h3s, y);
    lemma_held_waits(b.h3s, id);
    assert(h3s_asks(b.h3s, y));
    assert(y != id);
    assert(h3s_passed(a.h3s, b.h3s, id, y));
}

/// The shell's own call on a blocked connection leaves it blocked.
proof fn lemma_shell_blocked(a: SpecQuicServer, b: SpecQuicServer, id: u64)
    requires
        shell_moved(a, b),
        waits(a, id),
        blocked(a),
    ensures
        blocked(b),
{
    reveal(waits);
    if exists|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(a, b, out) {
        reveal(qs_poll_cids_step);
    } else if qs_retire_step(a, b) {
        reveal(qs_retire_step);
    } else if quictls::api::qs_count_step(a, b) {
        // h3 stays as it was, what waits to be sent with it
    } else {
        assert(shell_answered(a, b));
        assert(false);
    }
}

// =====================================================================================================================
// Over the run
// =====================================================================================================================

/// A transmit's sends leave it blocked.
proof fn lemma_chain_blocked(h: Seq<Ev>, n0: int, s0: SpecSlot, now: u64, paths: Seq<PathId>, chain: Seq<SpecQuicServer>, k: int, m: int)
    requires
        0 <= m <= k < chain.len(),
        forall|i: int| 0 <= i < k ==> #[trigger] sent_at(h, n0, s0, now, paths, chain, i),
    ensures
        chain[m].h3s.pending == chain[0].h3s.pending,
    decreases m,
{
    if m > 0 {
        lemma_chain_blocked(h, n0, s0, now, paths, chain, k, m - 1);
        assert(sent_at(h, n0, s0, now, paths, chain, m - 1));
        quictls::told::lemma_transmit_rests(chain[m - 1], now, chain[m], Some(paths[m - 1]), h[n0 + m - 1]->Sent_bytes);
    }
}

/// A unit that is not the server's work on a connection leaves it blocked, if it was.
#[verifier::spinoff_prover]
proof fn lemma_unit_blocked(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, id: u64)
    requires
        unit_ok(old, u, new),
        !moves_one(u),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        waits(old.slots[c].q, id),
        blocked(old.slots[c].q),
    ensures
        blocked(new.slots[c].q),
{
    match u {
        Unit::Transmit { slot, now } => {
            assert(sent_ok(old, slot, now, new));
            if slot == c {
                let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
                let k = new.hist.len() - old.hist.len();
                lemma_chain_blocked(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, k, k);
                if transmit_step(chain[k], now, chain[k + 1], None, Seq::empty()) {
                    quictls::told::lemma_transmit_rests(chain[k], now, chain[k + 1], None, Seq::empty());
                }
            }
        },
        Unit::Slot { c: d } => {
            assert(slot_step(old, d, new));
            if d == c {
                lemma_shell_blocked(old.slots[c].q, new.slots[c].q, id);
            }
        },
        _ => {
            assert(new.slots[c] == old.slots[c]);
        },
    }
}

/// What the lemmas below say of the views `a` to `b` of a run: life `j` is in slot `c` at both, and its request `id` waits there.
#[verifier::opaque]
pub open spec fn spans(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, a: int, b: int, c: ConnId, j: int, id: u64) -> bool {
    &&& server_ok_run(h, cfg, run, units)
    &&& pumps_named(run, units, a, b)
    &&& 0 <= a <= b <= units.len()
    &&& leads(run, units, a, c, j) && leads(run, units, b, c, j)
    &&& waits(run[a].slots[c].q, id) && waits(run[b].slots[c].q, id)
}

/// So it is of all the views between them.
#[verifier::spinoff_prover]
proof fn lemma_spans_in(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, a: int, p: int, b: int, c: ConnId, j: int, id: u64)
    requires
        spans(h, cfg, run, units, a, b, c, j, id),
        a <= p <= b,
    ensures
        spans(h, cfg, run, units, a, p, c, j, id) && spans(h, cfg, run, units, p, b, c, j, id),
        run[p].slots.contains_key(c) && waits(run[p].slots[c].q, id),
        fell(run[a].slots[c].q, run[p].slots[c].q, pumps_in(run, units, a, p, c)),
        fell(run[p].slots[c].q, run[b].slots[c].q, pumps_in(run, units, p, b, c)),
{
    hide(server_ok_run);
    reveal(spans);
    assert(run.len() == units.len() + 1 && slots_held(run[p])) by {
        reveal(server_ok_run);
        reveal(requests_ok);
    }
    lemma_leads_between(h, cfg, run, units, a, p, b, c, j);
    assert(pumps_named(run, units, a, p) && pumps_named(run, units, p, b)) by { reveal(pumps_named) }
    lemma_span_fell(h, cfg, run, units, a, p, c, j);
    lemma_span_fell(h, cfg, run, units, p, b, c, j);
    lemma_waits_between(run[a].slots[c].q, run[p].slots[c].q, run[b].slots[c].q, id, pumps_in(run, units, a, p, c), pumps_in(run, units, p, b, c));
}

/// The shell's own calls on `c`, from view `p` to view `b`, leave it blocked.
proof fn lemma_calls_blocked(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, p: int, b: int, c: ConnId, j: int, id: u64)
    requires
        spans(h, cfg, run, units, p, b, c, j, id),
        forall|k: int| p <= k < b ==> #[trigger] units[k] == (Unit::Slot { c }),
        blocked(run[p].slots[c].q),
    ensures
        blocked(run[b].slots[c].q),
    decreases b - p,
{
    assert(p <= b) by { reveal(spans) }
    if p < b {
        lemma_spans_in(h, cfg, run, units, p, b - 1, b, c, j, id);
        lemma_calls_blocked(h, cfg, run, units, p, b - 1, c, j, id);
        lemma_step_blocked(h, cfg, run, units, b - 1, c, j, id);
    }
}

proof fn lemma_step_blocked(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, j: int, id: u64)
    requires
        spans(h, cfg, run, units, i, i + 1, c, j, id),
        !moves_one(units[i]),
        blocked(run[i].slots[c].q),
    ensures
        blocked(run[i + 1].slots[c].q),
{
    reveal(spans);
    assert(unit_ok(run[i], units[i], run[i + 1]));
    lemma_unit_blocked(run[i], units[i], run[i + 1], c, id);
}

/// None of the units `a` to `b` pumps `c`.
proof fn lemma_pumps_none(run: Seq<SpecServer>, units: Seq<Unit>, a: int, b: int, c: ConnId)
    requires
        forall|i: int| a <= i < b ==> !#[trigger] pumps(run, units, i, c),
    ensures
        pumps_in(run, units, a, b, c) == 0,
    decreases b - a,
{
    if a < b {
        lemma_pumps_none(run, units, a, b - 1, c);
        assert(!pumps(run, units, b - 1, c));
    }
}

/// `lemma_work_nearer` where the unit's work is on this slot and its request was met.
#[verifier::spinoff_prover]
proof fn lemma_nearer_met(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, k: int, n: int, d: ConnId, c: ConnId, j: int, id: u64)
    requires
        spans(h, cfg, run, units, i, k, c, j, id),
        work_served(run, units, i, n, d, k + 1),
        moves_one(units[i]),
        k < run.len(),
        d == c,
        exists|m: int| 0 <= m < run.subrange(i + 1, k + 1).len() && #[trigger] request_met(d, run.subrange(i + 1, k + 1), m),
    ensures
        nearer(run[i].slots[c].q, run[k].slots[c].q, id, pumps_in(run, units, i, k, c)),
{
    let vs = run.subrange(i + 1, k + 1);
    let (a, b) = (run[i].slots[c].q, run[k].slots[c].q);
    assert(0 <= i <= k && run[i].slots.contains_key(c) && run[k].slots.contains_key(c)) by { reveal(spans) }
    assert(vs.last() == run[k]);
    let m = choose|m: int| 0 <= m < vs.len() && #[trigger] request_met(d, vs, m);
    let p = i + 1 + m;
    assert(vs[m] == run[p]);
    lemma_spans_in(h, cfg, run, units, i, p, k, c, j, id);
    let q = run[p].slots[c].q;
    if !h3s_req_due(q.h3s) {
        assert(blocked(q)) by {
            reveal(waits);
            lemma_held_waits(q.h3s, id);
            assert(q.h3s.held.dom().contains(id));
            if q.h3s.held.dom().len() == 0 {
                assert(q.h3s.held.dom() =~= Set::<u64>::empty());
            }
        }
        lemma_calls_blocked(h, cfg, run, units, p, k, c, j, id);
    } else {
        assert(vs[m + 1] == run[p + 1]);
        let q2 = run[p + 1].slots[c].q;
        lemma_spans_in(h, cfg, run, units, p, p + 1, k, c, j, id);
        lemma_answer_passed(q, q2, id);
        assert(q.h3s.conn.v_phase_spec() is Open) by { reveal(waits) }
        assert(waits(a, id) && waits(b, id)) by { reveal(spans) }
        lemma_passed_wider(a, q, q2, b, id, pumps_in(run, units, i, p, c), pumps_in(run, units, p + 1, k, c));
    }
    reveal(nearer);
}

/// `lemma_work_nearer` where the work was on another slot, or no request was met.
#[verifier::spinoff_prover]
proof fn lemma_nearer_unmet(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, k: int, n: int, d: ConnId, c: ConnId, j: int, id: u64)
    requires
        spans(h, cfg, run, units, i, k, c, j, id),
        work_served(run, units, i, n, d, k + 1),
        moves_one(units[i]),
        k < run.len(),
        !(d == c && exists|m: int| 0 <= m < run.subrange(i + 1, k + 1).len() && #[trigger] request_met(d, run.subrange(i + 1, k + 1), m)),
    ensures
        nearer(run[i].slots[c].q, run[k].slots[c].q, id, pumps_in(run, units, i, k, c)),
{
    let vs = run.subrange(i + 1, k + 1);
    let (a, b) = (run[i].slots[c].q, run[k].slots[c].q);
    assert(0 <= i <= k && run[i].slots.contains_key(c) && run[k].slots.contains_key(c)) by { reveal(spans) }
    assert(vs.last() == run[k]);
    let met = exists|m: int| 0 <= m < vs.len() && #[trigger] request_met(d, vs, m);
    assert(met || vs.len() == 1 && vs[0].slots == run[i].slots) by { reveal(unit_served) }
    assert(units[i] is Pump ==> met) by { reveal(tail_served) }
    assert(a == b) by {
        if d != c {
            reveal(unit_served);
            reveal(others_kept);
        }
    }
    assert forall|x: int| i <= x < k implies !#[trigger] pumps(run, units, x, c) by {
        if x > i {
            assert(units[x] == Unit::Slot { c: d });
        } else if pumps(run, units, x, c) {
            reveal(head_pumped);
        }
    }
    lemma_pumps_none(run, units, i, k, c);
    lemma_nearer_still(a, b, id);
}

/// The server's work at step `i`, on slot `d`, with the shell's calls after it, up to view `k`.
#[verifier::spinoff_prover]
proof fn lemma_work_nearer(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, k: int, n: int, d: ConnId, c: ConnId, j: int, id: u64)
    requires
        spans(h, cfg, run, units, i, k, c, j, id),
        work_served(run, units, i, n, d, k + 1),
        moves_one(units[i]),
        k < run.len(),
    ensures
        nearer(run[i].slots[c].q, run[k].slots[c].q, id, pumps_in(run, units, i, k, c)),
{
    let vs = run.subrange(i + 1, k + 1);
    if d == c && exists|m: int| 0 <= m < vs.len() && #[trigger] request_met(d, vs, m) {
        lemma_nearer_met(h, cfg, run, units, i, k, n, d, c, j, id);
    } else {
        lemma_nearer_unmet(h, cfg, run, units, i, k, n, d, c, j, id);
    }
}

/// From view `a`, where a unit begins, to view `n`.
#[verifier::spinoff_prover]
proof fn lemma_walk(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, a: int, n: int, c: ConnId, j: int, id: u64)
    requires
        spans(h, cfg, run, units, a, n, c, j, id),
        polls_end(run, units, 0, n),
    ensures
        nearer(run[a].slots[c].q, run[n].slots[c].q, id, pumps_in(run, units, a, n, c)),
    decreases n - a,
{
    assert(0 <= a <= n <= units.len() && run.len() == units.len() + 1) by { reveal(spans) }
    if a == n {
        lemma_nearer_still(run[a].slots[c].q, run[a].slots[c].q, id);
    } else {
        assert(work_ends(run, units, a, n)) by { reveal(polls_end) }
        let k = if moves_one(units[a]) {
            let (d, e) = choose|d: ConnId, e: int| #[trigger] work_served(run, units, a, n, d, e);
            lemma_spans_in(h, cfg, run, units, a, e - 1, n, c, j, id);
            lemma_work_nearer(h, cfg, run, units, a, e - 1, n, d, c, j, id);
            e - 1
        } else {
            lemma_spans_in(h, cfg, run, units, a, a + 1, n, c, j, id);
            if blocked(run[a].slots[c].q) {
                lemma_step_blocked(h, cfg, run, units, a, c, j, id);
            }
            assert(!pumps(run, units, a, c));
            lemma_pumps_none(run, units, a, a + 1, c);
            lemma_nearer_still(run[a].slots[c].q, run[a + 1].slots[c].q, id);
            a + 1
        };
        lemma_walk(h, cfg, run, units, k, n, c, j, id);
        assert(waits(run[a].slots[c].q, id) && waits(run[n].slots[c].q, id)) by { reveal(spans) }
        lemma_nearer_trans(
            run[a].slots[c].q,
            run[k].slots[c].q,
            run[n].slots[c].q,
            id,
            pumps_in(run, units, a, k, c),
            pumps_in(run, units, k, n, c),
        );
        lemma_pumps_split(run, units, a, k, n, c);
    }
}

// =====================================================================================================================
// The pumps counted
// =====================================================================================================================

/// How many requests may be answered before `id`.
pub open spec fn ahead(q: SpecQuicServer, id: u64) -> nat {
    h3s_ahead(q.h3s, id).len()
}

/// Each of them takes two tries at most, and the first may already be one.
pub open spec fn tries_left(q: SpecQuicServer, id: u64) -> nat {
    2 * ahead(q, id) + if blocked(q) {
        0nat
    } else {
        1nat
    }
}

/// From one view between turns to the next.
proof fn lemma_ahead_step(a: SpecQuicServer, b: SpecQuicServer, id: u64, m: nat)
    requires
        waits(a, id) && waits(b, id),
        slot_sound(a) && slot_sound(b),
        fell(a, b, m),
        nearer(a, b, id, m),
    ensures
        ahead(b, id) <= ahead(a, id),
        !blocked(b) && (blocked(a) || m > 0) ==> ahead(b, id) < ahead(a, id),
{
    reveal(waits);
    reveal(fell);
    reveal(nearer);
    lemma_held_waits(a.h3s, id);
    assert(conn_inv(a.h3s.conn) && conn_inv(b.h3s.conn)) by { reveal(slot_sound) }
    lemma_ahead_fell(a.h3s, b.h3s, id);
}

/// At each clock read from step `x` to `y` where the response is owed and could go out, no output waits before it.
#[verifier::opaque]
pub open spec fn none_ahead(t: Told, h: Seq<Ev>, cfg: SpecConfig, l: Life, c: ConnId, id: u64, x: int, y: int) -> bool {
    forall|k: int| x <= k < y && #[trigger] owed_at(t.r, h, cfg, l, Duty::Reply(id), k) ==> !blocked(t.r.views[k].slots[c].q)
}

#[verifier::spinoff_prover]
proof fn lemma_tries_ahead(t: Told, h: Seq<Ev>, cfg: SpecConfig, l: Life, c: ConnId, j: int, x: int, z: int, w: bool, id: u64)
    requires
        woven_at_ok(t) && over_all(t.r, h),
        0 <= x <= z < t.r.ts.len(),
        spans(h, cfg, t.run, t.units, t.at[x], t.at[z], c, j, id),
        none_ahead(t, h, cfg, l, c, id, x, z),
    ensures
        tries(t.r, h, cfg, l, c, Duty::Reply(id), x, z, w) <= tries_left(t.run[t.at[x]].slots[c].q, id) + if w && blocked(
            t.run[t.at[x]].slots[c].q,
        ) {
            1nat
        } else {
            0nat
        },
    decreases z - x,
{
    if x < z {
        let (run, units, p, q) = (t.run, t.units, t.at[x], t.at[x + 1]);
        assert(t.r.ts.len() + 1 == t.r.views.len()) by { reveal(over_all) }
        assert(p <= q <= t.at[z] && run[p] == t.r.views[x] && run[q] == t.r.views[x + 1] && polls_end(run, units, 0, q)) by { reveal(woven_at_ok) }
        assert(slots_sound(run[p]) && slots_sound(run[q])) by {
            reveal(over_all);
            assert(view_sound(t.r.views[x]) && view_sound(t.r.views[x + 1]));
        }
        let (a, b, m) = (run[p].slots[c].q, run[q].slots[c].q, pumps_in(run, units, p, q, c));
        lemma_spans_in(h, cfg, run, units, p, q, t.at[z], c, j, id);
        lemma_spans_in(h, cfg, run, units, p, p, t.at[z], c, j, id);
        lemma_walk(h, cfg, run, units, p, q, c, j, id);
        assert(slot_sound(a) && slot_sound(b)) by { reveal(slots_sound) }
        lemma_ahead_step(a, b, id, m);
        let d = Duty::Reply(id);
        let o = owed_at(t.r, h, cfg, l, d, x);
        assert(o ==> !blocked(a)) by { reveal(none_ahead) }
        assert(none_ahead(t, h, cfg, l, c, id, x + 1, z)) by { reveal(none_ahead) }
        if t.r.ts[x].pumped == Some(c) {
            lemma_step_pumps(t, x, c);
        }
        lemma_tries_ahead(t, h, cfg, l, c, j, x + 1, z, false, id);
        lemma_tries_ahead(t, h, cfg, l, c, j, x + 1, z, w || o, id);
    }
}

/// At a clock read where the response is owed and could go out, the open connection holds the request.
#[verifier::spinoff_prover]
proof fn lemma_owed_waits(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int, id: u64)
    requires
        told_ok(t, h, cfg, ls, ms),
        lives_asleep(t, h, cfg, ms),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
        owed_at(t.r, h, cfg, ms[j], Duty::Reply(id), k),
    ensures
        waits(t.r.views[k].slots[c].q, id) && slot_sound(t.r.views[k].slots[c].q),
{
    let d = Duty::Reply(id);
    let n = pos(t.r, k);
    assert(reads_at(t.r, k) && in_debt(h, cfg, ms[j], n, d)) by { reveal(owed_at) }
    lemma_view_known(t, h, cfg, ls, ms, j, c, k, d);
    let (q, l) = (t.r.views[k].slots[c].q, led_of(t.run, t.units, t.at[k]).0.ls[j]);
    let a = until_tick(ms[j], n)->0;
    lemma_unread_same(h.take(n), a, l.acts, id);
    crate::blind::lemma_blind_owed(h.take(n), cfg, ms[j], ms[j], a, l.acts, id);
    crate::not_cut::lemma_not_cut(t, h, cfg, ls, ms, j, c, k, id);
    lemma_reply_or_ask(h.take(n), cfg, l, q, id);
    lemma_held_on(t, h, cfg, ls, ms, j, c, k);
    assert(!answered(h.take(n), cfg, l, l.acts, id));
    assert(h3s_held_ok(q.h3s)) by { reveal(slot_sound) }
    lemma_ask_held(q, id);
    reveal(waits);
}

/// What HTTP/3 wants an answer to, the open connection holds.
proof fn lemma_ask_held(q: SpecQuicServer, id: u64)
    requires
        h3s_held_ok(q.h3s),
        q.h3s.conn.v_phase_spec() is Open,
        q.h3s.h3.v_req_answerable(id),
    ensures
        q.h3s.held.contains_key(id),
{
    reveal(quic::h3_server_api::h3s_held_at);
}

/// The responses that life `j` had written at step `k` are the last life's too.
#[verifier::spinoff_prover]
pub proof fn lemma_held_on(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, k: int)
    requires
        told_ok(t, h, cfg, ls, ms),
        reads_at(t.r, k),
        0 <= j < ms.len(),
        leads(t.run, t.units, t.at[k], c, j),
    ensures
        ({
            let l = led_of(t.run, t.units, t.at[k]).0.ls[j];
            forall|x: u64| x % 4 == 0 && #[trigger] l.out.contains_key(x) ==> ms[j].out.contains_key(x) && ms[j].out[x] == l.out[x]
        }),
{
    hide(server_ok_run);
    hide(led_of);
    let i = t.at[k];
    assert(server_ok_run(h, cfg, t.run, t.units) && woven_at_ok(t) && over_all(t.r, h)) by { reveal(told_ok) }
    lemma_run_len(h, cfg, t.run, t.units);
    assert(0 <= i <= t.units.len()) by {
        reveal(woven_at_ok);
        reveal(over_all);
    }
    lemma_life_kept(h, cfg, t.run, t.units, i, t.units.len() as int, j);
    assert(ls == led_of(t.run, t.units, t.units.len() as int).0.ls) by {
        reveal(told_ok);
        reveal(lives_are);
    }
    assert(same_life(ls[j], ms[j])) by {
        reveal(told_ok);
        reveal(same_lives);
    }
    assert(ms[j].out == ls[j].out) by { reveal(same_life) }
}

/// Up to the first clock read where the response is owed, no pump is a try.
proof fn lemma_tries_from(t: Told, h: Seq<Ev>, cfg: SpecConfig, l: Life, c: ConnId, d: Duty, x: int, y: int) -> (f: int)
    requires
        x <= y,
    ensures
        x <= f <= y,
        tries(t.r, h, cfg, l, c, d, x, y, false) == tries(t.r, h, cfg, l, c, d, f, y, false),
        f < y ==> owed_at(t.r, h, cfg, l, d, f),
    decreases y - x,
{
    if x == y || owed_at(t.r, h, cfg, l, d, x) {
        x
    } else {
        lemma_tries_from(t, h, cfg, l, c, d, x + 1, y)
    }
}

/// The last clock read before `y` where the response is owed; past it one pump at most is a try.
proof fn lemma_last_owed(t: Told, h: Seq<Ev>, cfg: SpecConfig, l: Life, d: Duty, f: int, y: int) -> (e: int)
    requires
        f < y,
        owed_at(t.r, h, cfg, l, d, f),
    ensures
        f <= e < y,
        owed_at(t.r, h, cfg, l, d, e),
        forall|k: int| e < k < y ==> !#[trigger] owed_at(t.r, h, cfg, l, d, k),
    decreases y - f,
{
    if owed_at(t.r, h, cfg, l, d, y - 1) {
        y - 1
    } else {
        lemma_last_owed(t, h, cfg, l, d, f, y - 1)
    }
}

proof fn lemma_tries_to(t: Told, h: Seq<Ev>, cfg: SpecConfig, l: Life, c: ConnId, d: Duty, x: int, e: int, y: int, w: bool)
    requires
        x <= e <= y,
        forall|k: int| e < k < y ==> !#[trigger] owed_at(t.r, h, cfg, l, d, k),
    ensures
        tries(t.r, h, cfg, l, c, d, x, y, w) <= tries(t.r, h, cfg, l, c, d, x, e, w) + 1,
    decreases e - x,
{
    if x < e {
        lemma_tries_to(t, h, cfg, l, c, d, x + 1, e, y, false);
        lemma_tries_to(t, h, cfg, l, c, d, x + 1, e, y, w || owed_at(t.r, h, cfg, l, d, x));
    } else {
        lemma_tries_past(t, h, cfg, l, c, d, x, y, w);
    }
}

proof fn lemma_tries_past(t: Told, h: Seq<Ev>, cfg: SpecConfig, l: Life, c: ConnId, d: Duty, x: int, y: int, w: bool)
    requires
        forall|k: int| x < k < y ==> !#[trigger] owed_at(t.r, h, cfg, l, d, k),
    ensures
        tries(t.r, h, cfg, l, c, d, x, y, w) <= 1,
        !w && !owed_at(t.r, h, cfg, l, d, x) ==> tries(t.r, h, cfg, l, c, d, x, y, w) == 0,
    decreases y - x,
{
    if x < y {
        lemma_tries_past(t, h, cfg, l, c, d, x + 1, y, false);
        lemma_tries_past(t, h, cfg, l, c, d, x + 1, y, w || owed_at(t.r, h, cfg, l, d, x));
    }
}

/// **`done_in` of a response.** The requests that go first are at most the streams a client may have open, which are no fewer than the server
/// permits it at a time (`params_ok`).
#[verifier::spinoff_prover]
pub proof fn lemma_reply_soon(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, x: int, y: int, id: u64)
    requires
        told_ok(t, h, cfg, ls, ms),
        lives_asleep(t, h, cfg, ms),
        params_ok(cfg),
        0 <= j < ms.len(),
        reads_at(t.r, x) && reads_at(t.r, y) && x <= y,
        leads(t.run, t.units, t.at[x], c, j),
        debt_all(t.r, h, cfg, ms[j], Duty::Reply(id), x, y),
    ensures
        tries(t.r, h, cfg, ms[j], c, Duty::Reply(id), x, y, false) + 2 <= 5 * rounds(cfg, Duty::Reply(id)),
{
    hide(server_ok_run);
    let (d, l) = (Duty::Reply(id), ms[j]);
    let e = lemma_slot_there(t, h, cfg, ls, ms, j, x, y, d);
    assert(leads(t.run, t.units, t.at[x], e, j) && leads(t.run, t.units, t.at[y], e, j));
    assert(woven_at_ok(t) && over_all(t.r, h)) by { reveal(told_ok) }
    assert(0 <= t.at[x] <= t.units.len() && t.r.ts.len() + 1 == t.r.views.len()) by {
        reveal(told_ok);
        reveal(woven_at_ok);
        reveal(over_all);
        lemma_run_len(h, cfg, t.run, t.units);
    }
    lemma_slot_stays(t, h, cfg, ls, ms, j, x, x, c, e);
    assert(cfg.params@.initial_max_streams_bidi >= 100);
    let f = lemma_tries_from(t, h, cfg, l, c, d, x, y);
    if f < y {
        let g = lemma_last_owed(t, h, cfg, l, d, f, y);
        lemma_tries_to(t, h, cfg, l, c, d, f, g, y, false);
        assert(reads_at(t.r, f) && reads_at(t.r, g)) by { reveal(owed_at) }
        assert(leads(t.run, t.units, t.at[f], c, j) && leads(t.run, t.units, t.at[g], c, j));
        lemma_owed_waits(t, h, cfg, ls, ms, j, c, f, id);
        lemma_owed_waits(t, h, cfg, ls, ms, j, c, g, id);
        assert(none_ahead(t, h, cfg, l, c, id, f, g)) by {
            reveal(none_ahead);
            assert forall|k: int| f <= k < g && #[trigger] owed_at(t.r, h, cfg, l, d, k) implies !blocked(t.r.views[k].slots[c].q) by {
                assert(reads_at(t.r, k)) by { reveal(owed_at) }
                assert(leads(t.run, t.units, t.at[k], c, j));
                crate::held_back::lemma_none_ahead(t, h, cfg, ls, ms, j, c, k, id);
            }
        }
        lemma_owed_tries(t, h, cfg, ls, ms, j, c, f, g, id);
    }
}

/// Between two clock reads where the response is owed.
#[verifier::spinoff_prover]
proof fn lemma_owed_tries(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>, j: int, c: ConnId, x: int, y: int, id: u64)
    requires
        told_ok(t, h, cfg, ls, ms),
        x <= y && reads_at(t.r, x) && reads_at(t.r, y),
        leads(t.run, t.units, t.at[x], c, j) && leads(t.run, t.units, t.at[y], c, j),
        waits(t.r.views[y].slots[c].q, id) && waits(t.r.views[x].slots[c].q, id),
        slot_sound(t.r.views[x].slots[c].q),
        none_ahead(t, h, cfg, ms[j], c, id, x, y),
    ensures
        tries(t.r, h, cfg, ms[j], c, Duty::Reply(id), x, y, false) <= 201,
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, t.run, t.units) && woven_at_ok(t) && over_all(t.r, h)) by { reveal(told_ok) }
    lemma_run_len(h, cfg, t.run, t.units);
    assert(t.r.ts.len() + 1 == t.r.views.len()) by { reveal(over_all) }
    assert(t.at.len() == t.r.views.len()) by { reveal(woven_at_ok) }
    lemma_all_named(t, x, y);
    assert(t.run[t.at[x]] == t.r.views[x] && t.run[t.at[y]] == t.r.views[y] && 0 <= t.at[x] <= t.at[y] < t.run.len()) by { reveal(woven_at_ok) }
    assert(spans(h, cfg, t.run, t.units, t.at[x], t.at[y], c, j, id)) by { reveal(spans) }
    lemma_tries_ahead(t, h, cfg, ms[j], c, j, x, y, false, id);
    let q = t.run[t.at[x]].slots[c].q;
    assert(ahead(q, id) <= 100) by {
        reveal(slot_sound);
        lemma_ahead_max(q.h3s, id);
    }
}

} // verus!
