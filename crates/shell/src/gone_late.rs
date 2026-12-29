//! A close of choice that is first sent after the connection ended (the amplification limit of §8.1 held it back): the closing period restarts at
//! the `transmit` that sends it (`lifecycle::restart_at`), so the connection is kept three PTOs from then (RFC 9000 §10.2, "at least").
//! docs/rca/2026-12-29-late-held-close-deadline.md.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::gone::*;
use crate::gone_kept::{end_of, lemma_kept_on, since_to};
use crate::lives::*;
use crate::theorem::*;
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use quic::lifecycle::{spec_sat3, spec_sat_add, Phase};
use quic::datagram::PathId;
use quic::route::ConnId;
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::shut::{call_at, close_logged, closes_it, conn_shut, lemma_open_sends_no_close, lemma_sent_restarts, lemma_shut};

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

/// The states a `transmit` unit passes through, from one with no close sent to one that is closing.
proof fn lemma_chain_late(chain: Seq<SpecQuicServer>, now: u64, i: int)
    requires
        0 <= i < chain.len(),
        sent_late(chain[0].h3s.conn, now),
        chain.last().h3s.conn.v_phase_spec() is Closing,
        forall|t: int| 0 <= t < chain.len() - 1 ==> #[trigger] chain[t + 1] == chain[t] || exists|to: Option<PathId>, b: Seq<u8>| #[trigger]
            transmit_step(chain[t], now, chain[t + 1], to, b),
    ensures
        sent_late(chain[i].h3s.conn, now),
    decreases i,
{
    if i > 0 {
        lemma_chain_late(chain, now, i - 1);
        lemma_chain_phases(chain, now, i);
        let (p, q) = (chain[i - 1], chain[i]);
        assert(chain[i - 1 + 1] == q);
        if q != p {
            let (to, b) = choose|to: Option<PathId>, b: Seq<u8>| #[trigger] transmit_step(p, now, q, to, b);
            lemma_step_late(p, now, q, to, b);
        }
    }
}

/// Unit `k` is the `transmit` that first sends a close of choice of slot `c`'s connection: from then on it is kept until three PTOs after it.
#[verifier::spinoff_prover]
pub proof fn lemma_late_kept(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, i: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        0 <= k < i <= units.len(),
        units[k] is Transmit && units[k]->slot == c,
        stays(run, c, k, i),
        !closed_sent(run[k].slots[c].q.h3s.conn),
        run[k + 1].slots[c].q.h3s.conn.v_phase_spec() is Closing,
        run[k + 1].slots[c].q.h3s.conn.lc.lc.choice_spec(),
        closed_sent(run[k + 1].slots[c].q.h3s.conn),
    ensures
        state_told(run[i].hist, run[i].last_now, since_to(run, units, i, c, Some(end_of(run, k, c)), None), run[i].slots[c].q.h3s.conn),
{
    assert(unit_ok(run[k], units[k], run[k + 1]) && unit_turn(run[k], units[k]));
    assert(run[k].slots.contains_key(c) && run[k + 1].slots.contains_key(c));
    lemma_over(h, cfg, run, units, k, c);
    lemma_over(h, cfg, run, units, k + 1, c);
    lemma_late_unit(run, units, k, c);
    lemma_kept_on(h, cfg, run, units, k + 1, i, c, Some(end_of(run, k, c)), None);
}

/// At the view after that unit.
#[verifier::spinoff_prover]
proof fn lemma_late_unit(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        0 <= k < units.len(),
        unit_ok(run[k], units[k], run[k + 1]) && unit_turn(run[k], units[k]),
        units[k] is Transmit && units[k]->slot == c,
        run[k].slots.contains_key(c) && run[k + 1].slots.contains_key(c),
        over_ok(run, units, k, c),
        over_ok(run, units, k + 1, c),
        !closed_sent(run[k].slots[c].q.h3s.conn),
        run[k + 1].slots[c].q.h3s.conn.v_phase_spec() is Closing,
        run[k + 1].slots[c].q.h3s.conn.lc.lc.choice_spec(),
        closed_sent(run[k + 1].slots[c].q.h3s.conn),
    ensures
        state_told(run[k + 1].hist, run[k + 1].last_now, since_to(run, units, k + 1, c, Some(end_of(run, k, c)), None), run[k + 1].slots[c].q.h3s.conn),
{
    let (old, new) = (run[k], run[k + 1]);
    let now = units[k]->Transmit_now;
    assert(now == old.last_now);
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
    let q = new.slots[c].q.h3s.conn;
    lemma_since_next(run, units, k, c);
    let o = old.slots[c].q.h3s.conn;
    assert(sent_late(chain[0].h3s.conn, now)) by {
        assert(close_logged(o)) by {
            reveal(state_told);
        }
        assert(chain[0].h3s.conn == o);
        lemma_chain_phases(chain, now, 0);
        assert(quic::lifecycle::phase_le(o.v_phase_spec(), q.v_phase_spec()));
        assert(o.v_closes() > 0 ==> o.v_phase_spec() is Closing) by {
            assert(o.v_phase_spec() is Open ==> o.v_closes() == 0);
        }
    }
    lemma_chain_late(chain, now, chain.len() - 1);
    reveal(state_told);
    assert(q.v_closes() > 0);
    assert(kept_till(new.hist, new.last_now, since_to(run, units, k + 1, c, Some(end_of(run, k, c)), None), q, end_of(run, k, c)));
}

} // verus!
