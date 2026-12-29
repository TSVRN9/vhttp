//! A close of choice that is first sent after the connection ended (the amplification limit of §8.1 held it back): the closing period restarts at
//! the `transmit` that sends it (`lifecycle::restart_at`), so the connection is kept three PTOs from then (RFC 9000 §10.2, "at least").
//! docs/rca/2026-12-29-late-held-close-deadline.md.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::gone::*;
use crate::gone_kept::{ends_unit, lemma_ends_unit, lemma_kept_on, lemma_more_else, since_to};
use crate::gone_stop::lemma_still_shut;
use crate::outs::{lemma_told_moved, logs_same, sent_log};
use crate::exact::led_of;
use crate::lives::World;
use crate::lives::*;
use crate::theorem::*;
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use quic::lifecycle::{spec_sat3, spec_sat_add, Phase};
use quic::datagram::PathId;
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::lifecycle::by_choice;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_close_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p9c::close_frame_spec;
use quic::route::ConnId;
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::qsg::sends::{lemma_sent_accept, lemma_sent_transmit};
use quictls::closing::lemma_close_dgram;
use quictls::shut::{lemma_sent_close_framed, call_at, close_logged, closes_it, conn_shut, lemma_open_sends_no_close, lemma_sent_restarts, lemma_shut};

verus! {

/// A connection not yet past closing, whose first close, if one is sent, was sent at `now` or later: then the period of a close of choice ends
/// three PTOs after `now`, at least.
pub open spec fn sent_late(c: SpecConn, now: u64) -> bool {
    &&& close_logged(c)
    &&& c.v_phase_spec() is Open || c.v_phase_spec() is Closing
    &&& closed_sent(c) ==> c.v_closes() > 0
    &&& c.v_closes() > 0 ==> c.v_phase_spec() is Closing && (c.lc.lc.choice_spec() ==> (c.lc.lc.deadline_spec() matches Some(x)
        && x >= spec_sat_add(now, spec_sat3(c.v_pto_spec()))))
}

/// One `transmit` that does not leave closing behind keeps it so.
#[verifier::spinoff_prover]
proof fn lemma_step_late(p: SpecQuicServer, now: u64, q: SpecQuicServer, to: Option<PathId>, b: Seq<u8>)
    requires
        transmit_step(p, now, q, to, b),
        sent_late(p.h3s.conn, now),
        q.h3s.conn.v_phase_spec() is Open || q.h3s.conn.v_phase_spec() is Closing,
    ensures
        sent_late(q.h3s.conn, now),
{
    let (a, c) = (p.h3s.conn, q.h3s.conn);
    assert(call_at(p, q, now));
    lemma_shut(p, q, now);
    reveal(conn_shut);
    assert(close_logged(c));
    if c.v_phase_spec() is Open {
        lemma_open_sends_no_close(p, now, q, to, b);
        if closed_sent(c) {
            let n = choose|n: int| 0 <= n < c.v_out_log().len() && closes_it(#[trigger] c.v_out_log()[n]);
            if c.v_out_log() != a.v_out_log() {
                assert(n != c.v_out_log().len() - 1);
                assert(a.v_out_log()[n] == c.v_out_log()[n]);
            }
            assert(closed_sent(a));
        }
    } else if closed_sent(c) && !closed_sent(a) {
        lemma_sent_restarts(p, now, q, to, b);
    }
}

// =====================================================================================================================
// The unit that sends it
// =====================================================================================================================

/// Every CONNECTION_CLOSE the connection has sent is one that no RFC makes us send (`lifecycle::by_choice`).
pub open spec fn all_choice(c: SpecConn) -> bool {
    forall|n: int, i: int, j: int| 0 <= n < c.v_out_log().len() && 0 <= i < c.v_out_log()[n].packets.len() && 0 <= j
        < c.v_out_log()[n].packets[i].frames.len() ==> (#[trigger] c.v_out_log()[n].packets[i].frames[j] matches SpecFrame::ConnectionClose {
        app,
        error_code,
        ..
    } ==> by_choice(app, error_code))
}

/// The states a `transmit` unit passes through keep what was sent before.
proof fn lemma_chain_sent(chain: Seq<SpecQuicServer>, now: u64, i: int)
    requires
        0 <= i < chain.len(),
        forall|t: int| 0 <= t < chain.len() - 1 ==> #[trigger] chain[t + 1] == chain[t] || exists|to: Option<PathId>, b: Seq<u8>| #[trigger]
            transmit_step(chain[t], now, chain[t + 1], to, b),
    ensures
        chain[i].h3s.conn.v_out_log().is_prefix_of(chain.last().h3s.conn.v_out_log()),
    decreases chain.len() - i,
{
    if i < chain.len() - 1 {
        lemma_chain_sent(chain, now, i + 1);
        let (p, q) = (chain[i], chain[i + 1]);
        if q != p {
            let (to, b) = choose|to: Option<PathId>, b: Seq<u8>| #[trigger] transmit_step(p, now, q, to, b);
            lemma_sent_transmit(p, now, q, to, b);
        }
    }
}

/// The step of the chain at which the first close went.
proof fn lemma_chain_first(chain: Seq<SpecQuicServer>, i: int) -> (t: int)
    requires
        0 <= i < chain.len(),
        !closed_sent(chain[0].h3s.conn),
        closed_sent(chain[i].h3s.conn),
    ensures
        0 <= t < i,
        !closed_sent(chain[t].h3s.conn),
        closed_sent(chain[t + 1].h3s.conn),
    decreases i,
{
    if closed_sent(chain[i - 1].h3s.conn) {
        lemma_chain_first(chain, i - 1)
    } else {
        i - 1
    }
}

/// That step, from `p` to `q`: a connection that was open or closing is closing, and is kept three PTOs from the call.
#[verifier::spinoff_prover]
proof fn lemma_first_close(p: SpecQuicServer, now: u64, q: SpecQuicServer, to: Option<PathId>, b: Seq<u8>)
    requires
        transmit_step(p, now, q, to, b),
        close_logged(p.h3s.conn),
        !closed_sent(p.h3s.conn),
        closed_sent(q.h3s.conn),
        all_choice(q.h3s.conn),
    ensures
        q.h3s.conn.v_phase_spec() is Closing,
        q.h3s.conn.lc.lc.deadline_spec() matches Some(x) && x >= spec_sat_add(now, spec_sat3(q.h3s.conn.v_pto_spec())),
{
    let (a, c) = (p.h3s.conn, q.h3s.conn);
    lemma_sent_transmit(p, now, q, to, b);
    let m = choose|m: int| 0 <= m < c.v_out_log().len() && closes_it(#[trigger] c.v_out_log()[m]);
    if to is None {
        assert(closed_sent(a));
    }
    let n = c.v_out_log().len() - 1;
    if m < n {
        assert(a.v_out_log()[m] == c.v_out_log()[m]);
        assert(closed_sent(a));
    }
    lemma_sent_close_framed(p, now, q, to, b);
    let x = c.v_close_spec()->Some_0;
    let d = c.v_out_log()[n];
    assert(d.packets[0].frames[0] == close_frame_spec(x.0, x.1, x.2, d.packets[0].kind));
    assert(c.lc.lc.choice_spec()) by {
        lemma_unfold_v_close_spec(c);
    }
    assert(a.v_phase_spec() is Open || a.v_phase_spec() is Closing) by {
        lemma_close_dgram(p, now, q, to, b);
    }
    assert(a.v_closes() == 0);
    lemma_step_late(p, now, q, to, b);
    assert(c.v_closes() > 0) by {
        assert(sent_late(c, now));
    }
}

/// The send unit's chain, from the step that first sent the close: the period of `d` is kept.
proof fn lemma_chain_kept(h: Seq<Ev>, x: Else, now: u64, chain: Seq<SpecQuicServer>, i: int, t: int)
    requires
        0 <= t <= i < chain.len(),
        state_told(h, now, x, chain[t].h3s.conn),
        forall|v: int| 0 <= v < chain.len() - 1 ==> #[trigger] chain[v + 1] == chain[v] || exists|to: Option<PathId>, b: Seq<u8>| #[trigger]
            transmit_step(chain[v], now, chain[v + 1], to, b),
    ensures
        state_told(h, now, x, chain[i].h3s.conn),
    decreases i,
{
    if t < i {
        lemma_chain_kept(h, x, now, chain, i - 1, t);
        let (p, q) = (chain[i - 1], chain[i]);
        assert(chain[i - 1 + 1] == q);
        if q != p {
            let (to, b) = choose|to: Option<PathId>, b: Seq<u8>| #[trigger] transmit_step(p, now, q, to, b);
            lemma_state_send(h, x, p, now, q, to, b);
        }
    }
}

/// Unit `k` is the `transmit` that first sends a close of choice of slot `c`'s connection: from then on it is kept until three of the PTOs of
/// the state `s` that sent it, after the call.
pub open spec fn late_end(run: Seq<SpecServer>, k: int, s: SpecQuicServer) -> int {
    run[k].last_now + 3 * s.h3s.conn.v_pto_spec()
}

/// At the view after that unit.
#[verifier::spinoff_prover]
proof fn lemma_late_unit(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> (s: SpecQuicServer)
    requires
        0 <= k < units.len(),
        unit_ok(run[k], units[k], run[k + 1]) && unit_turn(run[k], units[k]),
        units[k] is Transmit && units[k]->slot == c,
        run[k].slots.contains_key(c) && run[k + 1].slots.contains_key(c),
        over_ok(run, units, k, c),
        over_ok(run, units, k + 1, c),
        !closed_sent(run[k].slots[c].q.h3s.conn),
        closed_sent(run[k + 1].slots[c].q.h3s.conn),
        all_choice(run[k + 1].slots[c].q.h3s.conn),
    ensures
        state_told(run[k + 1].hist, run[k + 1].last_now, since_to(run, units, k + 1, c, Some(late_end(run, k, s)), None), run[k + 1].slots[c].q.h3s.conn),
{
    let (old, new) = (run[k], run[k + 1]);
    let now = units[k]->Transmit_now;
    assert(now == old.last_now);
    assert(new.last_now == old.last_now);
    assert(sent_ok(old, c, now, new));
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    assert forall|t: int| 0 <= t < chain.len() - 1 implies #[trigger] chain[t + 1] == chain[t] || exists|to: Option<PathId>, b: Seq<u8>| #[trigger]
        transmit_step(chain[t], now, chain[t + 1], to, b) by {
        let n = new.hist.len() - old.hist.len();
        if t < n {
            assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, t));
            let e = new.hist[old.hist.len() + t];
            assert(transmit_step(chain[t], now, chain[t + 1], Some(paths[t]), e->Sent_bytes));
        }
    }
    let o = old.slots[c].q.h3s.conn;
    let f = new.slots[c].q.h3s.conn;
    assert(chain[0].h3s.conn == o && chain.last().h3s.conn == f);
    let t = lemma_chain_first(chain, chain.len() - 1);
    let (p, q) = (chain[t], chain[t + 1]);
    assert(chain[t + 1] == q);
    let x = since(run, units, k, c);
    assert(state_told(new.hist, now, x, o)) by {
        assert(old.hist.is_prefix_of(new.hist)) by {
            assert(new.hist.take(old.hist.len() as int) == old.hist);
        }
        lemma_state_later(old.hist, now, x, new.hist, now, x, o);
    }
    lemma_chain_kept(new.hist, x, now, chain, t + 1, 0);
    assert(q != p);
    let (to, b) = choose|to: Option<PathId>, b: Seq<u8>| #[trigger] transmit_step(p, now, q, to, b);
    lemma_chain_kept(new.hist, x, now, chain, t, 0);
    assert(close_logged(p.h3s.conn)) by {
        reveal(state_told);
    }
    assert(all_choice(q.h3s.conn)) by {
        lemma_chain_sent(chain, now, t + 1);
        let (u, v) = (q.h3s.conn.v_out_log(), f.v_out_log());
        assert forall|n: int| 0 <= n < u.len() implies #[trigger] u[n] == v[n] by {
            assert(v.take(u.len() as int)[n] == v[n]);
        }
    }
    lemma_first_close(p, now, q, to, b);
    let d = late_end(run, k, q);
    let y = since_to(run, units, k + 1, c, Some(d), None);
    let z = Else { till: Some(d), ..x };
    assert(kept_till(new.hist, now, z, q.h3s.conn, d));
    assert(state_told(new.hist, now, z, q.h3s.conn)) by {
        reveal(state_told);
    }
    lemma_chain_kept(new.hist, z, now, chain, chain.len() - 1, t + 1);
    lemma_since_next(run, units, k, c);
    assert(state_told(new.hist, now, y, f)) by {
        reveal(state_told);
        lemma_more_else(new.hist, now, z, y, f);
    }
    q
}

/// ... and at any later view.
#[verifier::spinoff_prover]
pub proof fn lemma_late_kept(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, i: int, c: ConnId) -> (s: SpecQuicServer)
    requires
        run_ok(h, cfg, run, units),
        0 <= k < i <= units.len(),
        units[k] is Transmit && units[k]->slot == c,
        stays(run, c, k, i),
        !closed_sent(run[k].slots[c].q.h3s.conn),
        closed_sent(run[k + 1].slots[c].q.h3s.conn),
        all_choice(run[k + 1].slots[c].q.h3s.conn),
    ensures
        state_told(run[i].hist, run[i].last_now, since_to(run, units, i, c, Some(late_end(run, k, s)), None), run[i].slots[c].q.h3s.conn),
{
    lemma_unit_of(h, cfg, run, units, k);
    assert(run[k].slots.contains_key(c) && run[k + 1].slots.contains_key(c));
    lemma_over(h, cfg, run, units, k, c);
    lemma_over(h, cfg, run, units, k + 1, c);
    let s = lemma_late_unit(run, units, k, c);
    lemma_kept_on(h, cfg, run, units, k + 1, i, c, Some(late_end(run, k, s)), None);
    s
}

/// Only a `transmit` of its own slot adds to what a connection has sent.
#[verifier::spinoff_prover]
proof fn lemma_quiet_sent(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].slots.contains_key(c) && run[k + 1].slots.contains_key(c),
        !(units[k] is Transmit && units[k]->slot == c),
    ensures
        sent_log(run[k + 1].slots[c].q) == sent_log(run[k].slots[c].q),
{
    hide(server_ok_run);
    hide(unit_ok);
    hide(unit_turn);
    lemma_unit_of(h, cfg, run, units, k);
    lemma_told_at(h, cfg, run, units, k, c);
    lemma_unit_sent(run[k], units[k], run[k + 1], led_of(run, units, k).0, c);
}

/// What the lives say was sent, at view `k`.
#[verifier::spinoff_prover]
proof fn lemma_told_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].slots.contains_key(c),
    ensures
        run[k].hist.len() > 0 && run[k].hist[0] is Start && crate::outs::sends_told(run[k], led_of(run, units, k).0),
{
    hide(server_ok_run);
    assert(k > 0 && run[0].slots =~= Map::empty()) by {
        reveal(server_ok_run);
    }
    crate::wrote::lemma_led_grown(h, cfg, run, units, k - 1);
    crate::wrote::lemma_led_heard(h, cfg, run, units, k);
}

/// ... of one unit.
#[verifier::spinoff_prover]
proof fn lemma_unit_sent(old: SpecServer, u: Unit, new: SpecServer, w: World, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.hist.len() > 0 && old.hist[0] is Start,
        crate::outs::sends_told(old, w),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        !(u is Transmit && u->slot == c),
    ensures
        sent_log(new.slots[c].q) == sent_log(old.slots[c].q),
{
    if u is Transmit {
        lemma_other_sent(old, u, new, c);
    } else {
        let w2 = lemma_told_moved(old, u, new, w);
        assert(logs_same(old, new));
    }
}

/// Another slot's `transmit`.
proof fn lemma_other_sent(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        u is Transmit && u->slot != c,
        old.slots.contains_key(c) && new.slots.contains_key(c),
    ensures
        new.slots[c] == old.slots[c],
{
    assert(sent_ok(old, u->slot, u->Transmit_now, new));
}

/// The same datagrams, the same closes.
proof fn lemma_same_sent(a: SpecQuicServer, b: SpecQuicServer)
    requires
        sent_log(a) == sent_log(b),
    ensures
        closed_sent(a.h3s.conn) ==> closed_sent(b.h3s.conn),
{
    if closed_sent(a.h3s.conn) {
        let n = choose|n: int| 0 <= n < a.h3s.conn.v_out_log().len() && closes_it(#[trigger] a.h3s.conn.v_out_log()[n]);
        assert(sent_log(a).len() == a.h3s.conn.v_out_log().len() && sent_log(b).len() == b.h3s.conn.v_out_log().len());
        assert(sent_log(a)[n] == a.h3s.conn.v_out_log()[n].packets);
        assert(sent_log(b)[n] == b.h3s.conn.v_out_log()[n].packets);
        assert(closes_it(b.h3s.conn.v_out_log()[n]));
    }
}

/// The unit that first sent a close of the connection that slot `c` holds from view `m` to view `i`: a `transmit` of the slot.
pub proof fn lemma_send_unit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId) -> (k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m <= i <= units.len(),
        stays(run, c, m, i),
        !closed_sent(run[m].slots[c].q.h3s.conn),
        closed_sent(run[i].slots[c].q.h3s.conn),
    ensures
        m <= k < i,
        units[k] is Transmit && units[k]->slot == c,
        !closed_sent(run[k].slots[c].q.h3s.conn),
        closed_sent(run[k + 1].slots[c].q.h3s.conn),
    decreases i - m,
{
    assert(run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c));
    if closed_sent(run[m + 1].slots[c].q.h3s.conn) {
        if !(units[m] is Transmit && units[m]->slot == c) {
            lemma_quiet_sent(h, cfg, run, units, m, c);
            lemma_same_sent(run[m + 1].slots[c].q, run[m].slots[c].q);
        }
        m
    } else {
        assert(stays(run, c, m + 1, i));
        lemma_send_unit(h, cfg, run, units, m + 1, i, c)
    }
}

// =====================================================================================================================
// While it is open it has sent no close
// =====================================================================================================================

/// A `transmit` unit that leaves the connection open sent no close.
proof fn lemma_chain_open(chain: Seq<SpecQuicServer>, now: u64, i: int)
    requires
        0 <= i < chain.len(),
        !closed_sent(chain[0].h3s.conn),
        chain.last().h3s.conn.v_phase_spec() is Open,
        forall|t: int| 0 <= t < chain.len() - 1 ==> #[trigger] chain[t + 1] == chain[t] || exists|to: Option<PathId>, b: Seq<u8>| #[trigger]
            transmit_step(chain[t], now, chain[t + 1], to, b),
    ensures
        !closed_sent(chain[i].h3s.conn),
    decreases i,
{
    if i > 0 {
        lemma_chain_open(chain, now, i - 1);
        lemma_chain_phases(chain, now, i);
        let (p, q) = (chain[i - 1], chain[i]);
        assert(chain[i - 1 + 1] == q);
        if q != p {
            let (to, b) = choose|to: Option<PathId>, b: Seq<u8>| #[trigger] transmit_step(p, now, q, to, b);
            assert(q.h3s.conn.v_phase_spec() is Open);
            lemma_open_sends_no_close(p, now, q, to, b);
            if closed_sent(q.h3s.conn) {
                let n = choose|n: int| 0 <= n < q.h3s.conn.v_out_log().len() && closes_it(#[trigger] q.h3s.conn.v_out_log()[n]);
                if q.h3s.conn.v_out_log() != p.h3s.conn.v_out_log() {
                    assert(n != q.h3s.conn.v_out_log().len() - 1);
                    assert(p.h3s.conn.v_out_log()[n] == q.h3s.conn.v_out_log()[n]);
                }
            }
        }
    }
}

/// No phase of a `transmit` unit's chain is past the last one's.
proof fn lemma_chain_phases(chain: Seq<SpecQuicServer>, now: u64, i: int)
    requires
        0 <= i < chain.len(),
        forall|t: int| 0 <= t < chain.len() - 1 ==> #[trigger] chain[t + 1] == chain[t] || exists|to: Option<PathId>, b: Seq<u8>| #[trigger]
            transmit_step(chain[t], now, chain[t + 1], to, b),
    ensures
        quic::lifecycle::phase_le(chain[i].h3s.conn.v_phase_spec(), chain.last().h3s.conn.v_phase_spec()),
    decreases chain.len() - i,
{
    if i < chain.len() - 1 {
        lemma_chain_phases(chain, now, i + 1);
        let (p, q) = (chain[i], chain[i + 1]);
        if q != p {
            let (to, b) = choose|to: Option<PathId>, b: Seq<u8>| #[trigger] transmit_step(p, now, q, to, b);
            assert(call_at(p, q, now));
            lemma_shut(p, q, now);
            reveal(conn_shut);
        }
    }
}

/// The `transmit` unit of an open connection that is open after it.
#[verifier::spinoff_prover]
proof fn lemma_unit_open(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        u is Transmit && u->slot == c,
        old.slots.contains_key(c) && new.slots.contains_key(c),
        !closed_sent(old.slots[c].q.h3s.conn),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        !closed_sent(new.slots[c].q.h3s.conn),
{
    let now = u->Transmit_now;
    assert(sent_ok(old, c, now, new));
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    assert forall|t: int| 0 <= t < chain.len() - 1 implies #[trigger] chain[t + 1] == chain[t] || exists|to: Option<PathId>, b: Seq<u8>| #[trigger]
        transmit_step(chain[t], now, chain[t + 1], to, b) by {
        let n = new.hist.len() - old.hist.len();
        if t < n {
            assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, t));
            let e = new.hist[old.hist.len() + t];
            assert(transmit_step(chain[t], now, chain[t + 1], Some(paths[t]), e->Sent_bytes));
        }
    }
    assert(chain[0].h3s.conn == old.slots[c].q.h3s.conn && chain.last().h3s.conn == new.slots[c].q.h3s.conn);
    lemma_chain_open(chain, now, chain.len() - 1);
}

/// A slot that the unit made has sent nothing.
proof fn lemma_born_unsent(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        !old.slots.contains_key(c),
        new.slots.contains_key(c),
    ensures
        !closed_sent(new.slots[c].q.h3s.conn),
{
    let (d, now, r, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    lemma_sent_accept(d, 0, now, r, tp, new.slots[c].q, ev);
}

/// One unit into an open connection.
#[verifier::spinoff_prover]
proof fn lemma_open_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        run[i + 1].slots.contains_key(c),
        run[i].slots.contains_key(c) ==> !closed_sent(run[i].slots[c].q.h3s.conn),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        !closed_sent(run[i + 1].slots[c].q.h3s.conn),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(unit_ok);
    hide(unit_turn);
    lemma_unit_of(h, cfg, run, units, i);
    if !run[i].slots.contains_key(c) {
        lemma_born_unsent(run[i], units[i], run[i + 1], c);
    } else if units[i] is Transmit && units[i]->slot == c {
        lemma_unit_open(run[i], units[i], run[i + 1], c);
    } else {
        lemma_quiet_sent(h, cfg, run, units, i, c);
        lemma_same_sent(run[i + 1].slots[c].q, run[i].slots[c].q);
    }
}

/// No slot is there before the first unit.
proof fn lemma_none_at_first(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
    ensures
        !run[0].slots.contains_key(c),
{
    reveal(server_ok_run);
    assert(run[0].slots =~= Map::empty());
}

/// A slot open after a unit was open before it.
#[verifier::spinoff_prover]
proof fn lemma_was_open(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c) && run[i + 1].slots.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
{
    hide(server_ok_run);
    if !(run[i].slots[c].q.h3s.conn.v_phase_spec() is Open) {
        let m = lemma_ends_unit(h, cfg, run, units, i, c);
        assert(ends_unit(run, m, i + 1, c)) by {
            assert(stays(run, c, m + 1, i + 1));
        }
        lemma_still_shut(h, cfg, run, units, m, i + 1, i + 1, c);
    }
}

/// At view `k`, slot `c`'s connection has sent no close while it is open.
#[verifier::opaque]
pub open spec fn open_unsent(run: Seq<SpecServer>, k: int, c: ConnId) -> bool {
    run[k].slots.contains_key(c) && run[k].slots[c].q.h3s.conn.v_phase_spec() is Open ==> !closed_sent(run[k].slots[c].q.h3s.conn)
}

#[verifier::spinoff_prover]
proof fn lemma_open_next(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        open_unsent(run, i, c),
    ensures
        open_unsent(run, i + 1, c),
{
    hide(run_ok);
    hide(server_ok_run);
    reveal(open_unsent);
    if run[i + 1].slots.contains_key(c) && run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open {
        if run[i].slots.contains_key(c) {
            lemma_was_open(h, cfg, run, units, i, c);
        }
        lemma_open_step(h, cfg, run, units, i, c);
    }
}

/// A connection that is open has sent no close.
pub proof fn lemma_open_unsent(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        open_unsent(run, k, c),
    decreases k,
{
    hide(run_ok);
    hide(server_ok_run);
    if k == 0 {
        lemma_none_at_first(h, cfg, run, units, c);
        reveal(open_unsent);
    } else {
        lemma_open_unsent(h, cfg, run, units, k - 1, c);
        lemma_open_next(h, cfg, run, units, k - 1, c);
    }
}

} // verus!
