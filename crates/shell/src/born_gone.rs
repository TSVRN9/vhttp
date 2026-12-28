//! `gone_kept`'s end lemmas for a connection that was born not open: the unit that made its slot gave the closing or draining period its end,
//! three of the connection's probe timeouts from then on (RFC 9000 §10.2), and every view since keeps it there.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::gone::*;
use crate::gone_kept::*;
use crate::home::*;
use crate::lives::*;
use crate::master::*;
use crate::theorem::*;
use quic::route::ConnId;
use quictls::api_spec::qs_step::*;
use quictls::ends::*;

verus! {

/// The connection of a slot born not open, and not over, gave its period an end three probe timeouts after the datagram that made it.
pub proof fn lemma_born_period(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        new.slots.contains_key(c),
        !old.slots.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Closing || new.slots[c].q.h3s.conn.v_phase_spec() is Draining,
    ensures
        new.slots[c].q.h3s.conn.lc.lc.deadline_spec() matches Some(t) && t >= quic::lifecycle::spec_sat_add(
            old.last_now, quic::lifecycle::spec_sat3(new.slots[c].q.h3s.conn.v_pto_spec())),
{
    let (d, now, r, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    let c0 = lemma_over_accept(d, 0, now, r, tp, new.slots[c].q, ev);
    lemma_ended_call(c0, new.slots[c].q.h3s.conn, now, None, false);
    reveal(ended_in);
}

/// `gone_kept::lemma_kept_first` of such a slot: at the view after unit `m` it is kept until `end_of`.
#[verifier::spinoff_prover]
pub proof fn lemma_born_kept_first(run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        0 <= m < units.len(),
        unit_ok(run[m], units[m], run[m + 1]) && unit_turn(run[m], units[m]),
        !run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Closing || run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Draining,
        over_ok(run, units, m + 1, c),
    ensures
        state_told(run[m + 1].hist, run[m + 1].last_now, since_to(run, units, m + 1, c, Some(end_of(run, m, c)), None), run[m + 1].slots[c].q.h3s.conn),
        run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Draining ==> state_told(run[m + 1].hist, run[m + 1].last_now,
            drained(since_to(run, units, m + 1, c, Some(end_of(run, m, c)), None)), run[m + 1].slots[c].q.h3s.conn),
{
    lemma_born_period(run[m], units[m], run[m + 1], c);
    reveal(state_told);
}

/// ... and at every view since, `gone_kept::lemma_kept_view` of such a slot.
pub proof fn lemma_born_kept_view(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        m < i <= units.len(),
        !run[m].slots.contains_key(c),
        stays(run, c, m + 1, i),
        run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Closing || run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Draining,
    ensures
        state_told(run[i].hist, run[i].last_now, since_to(run, units, i, c, Some(end_of(run, m, c)), None), run[i].slots[c].q.h3s.conn),
        run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Draining ==> state_told(run[i].hist, run[i].last_now,
            drained(since_to(run, units, i, c, Some(end_of(run, m, c)), None)), run[i].slots[c].q.h3s.conn),
{
    assert(run[m + 1].slots.contains_key(c)) by {
        assert(stays(run, c, m + 1, i));
    }
    crate::gone::lemma_over(h, cfg, run, units, m + 1, c);
    assert(unit_ok(run[m], units[m], run[m + 1]) && unit_turn(run[m], units[m]));
    lemma_born_kept_first(run, units, m, c);
    lemma_kept_on(h, cfg, run, units, m + 1, i, c, Some(end_of(run, m, c)), None);
}

} // verus!
