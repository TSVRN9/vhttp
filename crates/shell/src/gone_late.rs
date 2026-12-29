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
use quictls::shut::{call_at, close_logged, closes_it, conn_shut, lemma_sent_restarts, lemma_shut};

verus! {

/// A close of ours is in the connection's log.
pub open spec fn said_close(c: SpecConn) -> bool {
    exists|n: int| 0 <= n < c.v_out_log().len() && closes_it(#[trigger] c.v_out_log()[n])
}

/// The period of a closing connection whose first close was sent at `now` or later: it ends three PTOs after `now`, at least.
pub open spec fn sent_late(c: SpecConn, now: u64) -> bool {
    &&& close_logged(c)
    &&& c.v_phase_spec() is Closing
    &&& c.lc.lc.choice_spec()
    &&& said_close(c) ==> c.v_closes() > 0
    &&& c.v_closes() > 0 ==> (c.lc.lc.deadline_spec() matches Some(x) && x >= spec_sat_add(now, spec_sat3(c.v_pto_spec())))
}

/// One `transmit` of a closing connection keeps it so.
#[verifier::spinoff_prover]
proof fn lemma_step_late(p: SpecQuicServer, now: u64, q: SpecQuicServer, to: Option<PathId>, b: Seq<u8>)
    requires
        transmit_step(p, now, q, to, b),
        sent_late(p.h3s.conn, now),
        q.h3s.conn.v_phase_spec() is Closing,
    ensures
        sent_late(q.h3s.conn, now),
{
    let (a, c) = (p.h3s.conn, q.h3s.conn);
    assert(call_at(p, q, now));
    lemma_shut(p, q, now);
    reveal(conn_shut);
    assert(close_logged(c));
    assert(c.lc.lc.choice_spec());
    if said_close(c) && !said_close(a) {
        lemma_sent_restarts(p, now, q, to, b);
    }
}

/// The states a `transmit` unit passes through, from one that is closing to one that still is.
proof fn lemma_chain_late(chain: Seq<SpecQuicServer>, now: u64, i: int)
    requires
        0 <= i < chain.len(),
        sent_late(chain[0].h3s.conn, now),
        forall|t: int| 0 <= t < chain.len() ==> (#[trigger] chain[t]).h3s.conn.v_phase_spec() is Closing,
        forall|t: int| 0 <= t < chain.len() - 1 ==> #[trigger] chain[t + 1] == chain[t] || exists|to: Option<PathId>, b: Seq<u8>| #[trigger]
            transmit_step(chain[t], now, chain[t + 1], to, b),
    ensures
        sent_late(chain[i].h3s.conn, now),
    decreases i,
{
    if i > 0 {
        lemma_chain_late(chain, now, i - 1);
        let (p, q) = (chain[i - 1], chain[i]);
        assert(chain[i].h3s.conn.v_phase_spec() is Closing);
        if q != p {
            let t = i - 1;
            assert(chain[t + 1] == q);
            let (to, b) = choose|to: Option<PathId>, b: Seq<u8>| #[trigger] transmit_step(p, now, q, to, b);
            lemma_step_late(p, now, q, to, b);
        }
    }
}

/// The chain of a `transmit` that began and ended closing was closing all along: no phase is left and come back to.
proof fn lemma_chain_closing(chain: Seq<SpecQuicServer>, now: u64)
    requires
        chain.len() > 0,
        chain[0].h3s.conn.v_phase_spec() is Closing,
        chain.last().h3s.conn.v_phase_spec() is Closing,
        forall|t: int| 0 <= t < chain.len() - 1 ==> #[trigger] chain[t + 1] == chain[t] || exists|to: Option<PathId>, b: Seq<u8>| #[trigger]
            transmit_step(chain[t], now, chain[t + 1], to, b),
    ensures
        forall|t: int| 0 <= t < chain.len() ==> (#[trigger] chain[t]).h3s.conn.v_phase_spec() is Closing,
    decreases chain.len(),
{
    let n = chain.len() - 1;
    if n > 0 {
        let q = chain[n - 1];
        assert(chain[n - 1 + 1] == chain.last());
        lemma_chain_on(chain, now, n - 1);
        if chain.last() != q {
            let (to, b) = choose|to: Option<PathId>, b: Seq<u8>| #[trigger] transmit_step(q, now, chain.last(), to, b);
            lemma_step_phase(q, now, chain.last(), to, b);
        }
        let f = chain.drop_last();
        assert forall|t: int| 0 <= t < f.len() - 1 implies #[trigger] f[t + 1] == f[t] || exists|to: Option<PathId>, b: Seq<u8>| #[trigger]
            transmit_step(f[t], now, f[t + 1], to, b) by {
            assert(f[t + 1] == chain[t + 1] && f[t] == chain[t]);
        }
        lemma_chain_closing(f, now);
        assert forall|t: int| 0 <= t < chain.len() implies (#[trigger] chain[t]).h3s.conn.v_phase_spec() is Closing by {
            if t < n {
                assert(f[t] == chain[t]);
            }
        }
    }
}

proof fn lemma_step_phase(p: SpecQuicServer, now: u64, q: SpecQuicServer, to: Option<PathId>, b: Seq<u8>)
    requires
        transmit_step(p, now, q, to, b),
    ensures
        quic::lifecycle::phase_le(p.h3s.conn.v_phase_spec(), q.h3s.conn.v_phase_spec()),
{
    assert(call_at(p, q, now));
    lemma_shut(p, q, now);
    reveal(conn_shut);
}

/// ... and none of them is open again.
proof fn lemma_chain_on(chain: Seq<SpecQuicServer>, now: u64, i: int)
    requires
        0 <= i < chain.len(),
        chain[0].h3s.conn.v_phase_spec() is Closing,
        forall|t: int| 0 <= t < chain.len() - 1 ==> #[trigger] chain[t + 1] == chain[t] || exists|to: Option<PathId>, b: Seq<u8>| #[trigger]
            transmit_step(chain[t], now, chain[t + 1], to, b),
    ensures
        !(chain[i].h3s.conn.v_phase_spec() is Open),
    decreases i,
{
    if i > 0 {
        lemma_chain_on(chain, now, i - 1);
        let (p, q) = (chain[i - 1], chain[i]);
        assert(chain[i - 1 + 1] == q);
        if q != p {
            let (to, b) = choose|to: Option<PathId>, b: Seq<u8>| #[trigger] transmit_step(p, now, q, to, b);
            lemma_step_phase(p, now, q, to, b);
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
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Closing,
        run[k].slots[c].q.h3s.conn.lc.lc.choice_spec(),
        !said_close(run[k].slots[c].q.h3s.conn),
        run[k + 1].slots[c].q.h3s.conn.v_phase_spec() is Closing,
        said_close(run[k + 1].slots[c].q.h3s.conn),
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
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Closing,
        run[k].slots[c].q.h3s.conn.lc.lc.choice_spec(),
        !said_close(run[k].slots[c].q.h3s.conn),
        run[k + 1].slots[c].q.h3s.conn.v_phase_spec() is Closing,
        said_close(run[k + 1].slots[c].q.h3s.conn),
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
    assert(sent_late(old.slots[c].q.h3s.conn, now)) by {
        reveal(state_told);
    }
    lemma_chain_closing(chain, now);
    lemma_chain_late(chain, now, chain.len() - 1);
    reveal(state_told);
    assert(q.v_closes() > 0);
    assert(kept_till(new.hist, new.last_now, since_to(run, units, k + 1, c, Some(end_of(run, k, c)), None), q, end_of(run, k, c)));
}

} // verus!
