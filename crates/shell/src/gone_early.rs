//! The upper side of `gone_kept::lemma_end_late`: a connection that a unit ended without hearing anything has, with the one path, a
//! closing period that is over three of the acts' probe timeouts after the unit, no later (RFC 9000 §10.2; `master::due_at` of an ending
//! connection asks that the server wakes by then).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::gone::*;
use crate::gone_kept::*;
use crate::gone_waited::*;
use crate::home::*;
use crate::home_rtt::*;
use crate::lives::*;
use crate::master::*;
use crate::theorem::*;
use crate::woven::*;
use quic::datagram::PathId;
use quic::route::ConnId;
use quictls::ends::ended_in;

verus! {

/// The acts `f` and `g` keep a connection as long and are of one time: what the unit that ended one added to `f` changes neither.
#[verifier::opaque]
pub open spec fn same_end(h: Seq<Ev>, cfg: SpecConfig, l: Life, f: Seq<Act>, g: Seq<Act>) -> bool {
    kept_for(h, cfg, l, f, false) == kept_for(h, cfg, l, g, false) && time_of(h, f) == time_of(h, g)
}

/// The end of the period, as the slot has it: three of the probe timeout that unit `m` left, after its time or the connection's, the
/// later. And with the one path three of that are what the whole acts `g` of the unit say.
#[verifier::spinoff_prover]
pub proof fn lemma_end_exact(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, i: int, c: ConnId, v: int, x: Addr, j: int, g: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        i <= units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        led_of(run, units, i).0.who[c] == j,
        last_word(led_of(run, units, i).0.ls[j].acts, v, led_of(run, units, m).0.ls[j].acts.len()),
        g == whole_of(run, units, m + 1)[j],
        tps_as(led_of(run, units, m).0, ls),
        stayed(h, led_of(run, units, m).0, j, x),
        homebody(h, led_of(run, units, m + 1).0.ls[j].acts, x),
        forall|q: PathId| #[trigger] run[m + 1].slots[c].addrs.contains_key(q) <==> q == 0,
    ensures
        ({
            let (a, b) = (run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn);
            &&& 3 * b.v_pto_spec() == kept_for(h, cfg, ls[j], g, false)
            &&& time_of(h, g) == run[m].last_now
            &&& same_end(h, cfg, ls[j], whole_of(run, units, m)[j], g)
            &&& b.v_phase_spec() is Closing || b.v_phase_spec() is Draining ==> b.lc.lc.deadline_spec() == Some(quic::lifecycle::spec_sat_add(
                quic::api_spec::ld_run::clamped(run[m].last_now, a.now), quic::lifecycle::spec_sat3(b.v_pto_spec())))
        }),
{
    let f = whole_of(run, units, m)[j];
    let s = run[m].slots[c];
    let timed = times_out(run[m], units[m], run[m + 1], c);
    lemma_ender_who(h, cfg, run, units, m, i, c, v, j);
    lemma_ender_read(h, cfg, run, units, ls, m, c, x, j, f);
    lemma_counts_told(h, cfg, ls[j], f, s, run[m].last_now, x);
    lemma_ender_like(h, cfg, run, units, ls[j], m, i, c, v, x, j, f, g);
    lemma_ender_pto(h, cfg, run, units, ls[j], f, m, c, timed, x);
    assert(kept_for(h, cfg, ls[j], g, false) == kept_for(h, cfg, ls[j], f, false) && time_of(h, g) == run[m].last_now) by {
        reveal(said_like);
    }
    assert(same_end(h, cfg, ls[j], f, g)) by {
        reveal(same_end);
    }
    assert(ended_in(s.q.h3s.conn, run[m + 1].slots[c].q.h3s.conn, run[m].last_now, timed)) by {
        reveal(unit_ended);
    }
    lemma_end_deadline(s.q.h3s.conn, run[m + 1].slots[c].q.h3s.conn, run[m].last_now, timed);
}

/// The period of a connection that a unit ended, as `ended_in` has it.
pub(crate) proof fn lemma_end_deadline(a: quic::api_spec::conn_view::SpecConn, b: quic::api_spec::conn_view::SpecConn, now: u64, timed: bool)
    requires
        ended_in(a, b, now, timed),
    ensures
        b.v_phase_spec() is Closing || b.v_phase_spec() is Draining ==> b.lc.lc.deadline_spec() == Some(quic::lifecycle::spec_sat_add(
            quic::api_spec::ld_run::clamped(now, a.now), quic::lifecycle::spec_sat3(b.v_pto_spec()))),
{
    reveal(ended_in);
}

} // verus!
