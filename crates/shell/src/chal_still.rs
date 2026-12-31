//! Every sent challenge that a path still times has a send among the acts that is live (`chal_live::live_at`; row
//! mm-rec-paths, the failing timer's road step), and a step that opens nothing and sends nothing keeps it so.

#[allow(unused_imports)]
use vstd::prelude::*;

use crate::chal_dgram::{acts_of, heard_before, lemma_live_unit};
use crate::chal_kept::lemma_unit_fed;
use crate::chal_live::{lemma_live_failed, lemma_live_grown, live_at, meets};
use crate::exact::led_of;
use crate::idled::{idled_at, lemma_idled};
use crate::judged_run::{lemma_unit_at, unit_at};
use crate::strip::{lemma_blind, starts, strip};
use crate::woven::{lemma_wholes_upto, wholes};
use crate::chal_time::{lemma_heard_early, lemma_new_times, lemma_observed_mute};
use crate::lives::*;
use crate::master::*;
use crate::roads::{lemma_new_from, open_slot};
use crate::recs::addrs_grew;
use crate::theorem::*;
use quic::api_spec::conn_api::route_spec;
use quic::api_spec::conn_fed::conn_fed;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::path_heard::{tr, tr_grew};
use quic::api_spec::path_run::{lemma_timed_before, path_ran};
use quic::datagram::PathId;
use quic::path::{expiry, timed, Paths};
use quic::route::ConnId;
use quictls::api_spec::qs_view::SpecRand;

verus! {

/// The acts `a` have a live send for the challenge that path `q`, at `x`, times.
#[verifier::opaque]
pub open spec fn send_live(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ps: Paths, q: PathId, x: Addr) -> bool {
    exists|n: int, t: int| #[trigger] live_at(h, cfg, l, a, n, x, (ps.path(q).challenge->0).0@, t) && expiry(ps.path(q)) == clock(t)
}

/// The time `t` on the server's clock, which stops at its largest value.
pub open spec fn clock(t: int) -> int {
    if t <= u64::MAX {
        t
    } else {
        u64::MAX as int
    }
}

/// The acts `b` past `a` opened a packet.
#[verifier::opaque]
pub open spec fn heard_some(a: Seq<Act>, b: Seq<Act>) -> bool {
    exists|k: int| a.len() <= k < b.len() && (#[trigger] b[k]) is Opened
}

/// Of every path of `ps` that times a challenge.
#[verifier::opaque]
pub open spec fn live_told(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ps: Paths, m: Map<PathId, Addr>) -> bool {
    forall|q: PathId| #[trigger] ps.has(q) && m.contains_key(q) && timed(ps.path(q)) ==> send_live(h, cfg, l, a, ps, q, m[q])
}

/// A path that times a challenge after a step that sent nothing timed it before the step.
proof fn lemma_path_before(c: SpecConn, c2: SpecConn, path: Option<PathId>, len: nat, q: PathId)
    requires
        conn_fed(c, c2, path, len),
        c.paths.paths.wf(),
        c2.paths.paths.wf(),
        c2.paths.paths.has(q),
        timed(c2.paths.paths.path(q)),
    ensures
        c.paths.paths.has(q),
        timed(c.paths.paths.path(q)),
        c.paths.paths.path(q).challenge == c2.paths.paths.path(q).challenge,
{
    reveal(conn_fed);
    let (ps, ps2) = (c.paths.paths, c2.paths.paths);
    ps.lemma_wf();
    ps2.lemma_wf();
    ps2.lemma_val(q);
    let p2 = ps2.path(q);
    assert(ps2.ever(q));
    let (t, t2) = (tr(ps, q), tr(ps2, q));
    assert(tr_grew(t, t2));
    assert forall|m: int| t.len() <= m < t2.len() implies !(#[trigger] t2[m] is Asked) by {
        assert(!quic::api_spec::conn_on::of_send(t2[m]));
    }
    assert(t2 == p2.amp_trace);
    reveal(path_ran);
    lemma_timed_before(t, t2);
    assert(ps.ever(q)) by {
        if !ps.ever(q) {
            reveal_with_fuel(quic::api_spec::path_run::val_run, 1);
        }
    }
    assert(ps.has(q));
    ps.lemma_val(q);
}

/// The step: the acts go on with nothing sent and nothing opened, and the connection is fed.
#[verifier::spinoff_prover]
pub proof fn lemma_told_quiet(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, c: SpecConn, c2: SpecConn, path: Option<PathId>,
    len: nat, m: Map<PathId, Addr>, m2: Map<PathId, Addr>)
    requires
        live_told(h, cfg, l, a, c.paths.paths, m),
        a.is_prefix_of(b),
        forall|i: int| a.len() <= i < b.len() ==> !((#[trigger] b[i]) is Sent) && !(b[i] is Opened),
        conn_fed(c, c2, path, len),
        c.paths.paths.wf(),
        c2.paths.paths.wf(),
        addrs_grew(m, m2),
        forall|q: PathId| #[trigger] c.paths.paths.has(q) ==> m.contains_key(q),
    ensures
        live_told(h, cfg, l, b, c2.paths.paths, m2),
{
    reveal(live_told);
    let (ps, ps2) = (c.paths.paths, c2.paths.paths);
    assert forall|q: PathId| #[trigger] ps2.has(q) && m2.contains_key(q) && timed(ps2.path(q)) implies send_live(h, cfg, l, b, ps2, q, m2[q]) by {
        lemma_path_before(c, c2, path, len, q);
        assert(m.contains_key(q) && m2[q] == m[q]);
        assert(send_live(h, cfg, l, a, ps, q, m[q]));
        reveal(send_live);
        let d = (ps.path(q).challenge->0).0@;
        let (n, t) = choose|n: int, t: int| #[trigger] live_at(h, cfg, l, a, n, m[q], d, t) && expiry(ps.path(q)) == clock(t);
        assert forall|i: int| a.len() <= i < b.len() implies !#[trigger] meets(h, b, i, m[q], d, t) by {
            assert(!(b[i] is Sent) && !(b[i] is Opened));
        }
        lemma_live_grown(h, cfg, l, a, b, n, m[q], d, t);
        assert(live_at(h, cfg, l, b, n, m2[q], (ps2.path(q).challenge->0).0@, t) && expiry(ps2.path(q)) == clock(t));
    }
}

/// The acts and the table of slot `c` at view `k`, as `live_told` reads them.
#[verifier::opaque]
pub open spec fn told_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, k: int) -> bool {
    live_told(h, cfg, l, acts_of(run, units, i, c, k), run[k].slots[c].q.h3s.conn.paths.paths, run[k].slots[c].addrs)
}

/// A unit that is no transmit keeps it, of an open connection that had its due timers served where the unit opened a
/// packet of it.
#[verifier::spinoff_prover]
pub proof fn lemma_told_unit(h: Seq<Ev>, cfg: SpecConfig, l: Life, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        !(units[i] is Transmit),
        heard_some(acts_of(run, units, i, c, i), acts_of(run, units, i, c, i + 1)) ==> crate::wake::timers_run(run[i], c, run[i].last_now),
        run[i].last_now < u64::MAX,
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        open_slot(run[i + 1], c),
        open_slot(run[i], c),
        run[i].slots[c].q.h3s.conn.paths.paths.wf(),
        run[i + 1].slots[c].q.h3s.conn.paths.paths.wf(),
        told_at(h, cfg, l, run, units, i, c, i),
    ensures
        told_at(h, cfg, l, run, units, i, c, i + 1),
{
    let (a, b) = (acts_of(run, units, i, c, i), acts_of(run, units, i, c, i + 1));
    assert(a.is_prefix_of(b)) by {
        lemma_grown(h, cfg, run, units, i, c);
    }
    lemma_table_keys(h, cfg, run, units, i, c);
    let (path, len) = lemma_fed_so(h, cfg, run, units, i, c);
    reveal(told_at);
    let (s, s2) = (run[i].slots[c], run[i + 1].slots[c]);
    if units[i] is Observe {
        assert(!heard_some(a, b)) by {
            lemma_observed_mute(h, cfg, run, units, i, c);
            reveal(heard_some);
        }
    }
    if heard_some(a, b) {
        lemma_told_heard(h, cfg, l, run, units, i, c, path, len);
    } else {
        lemma_unit_silent(h, cfg, run, units, i, c);
        lemma_told_quiet(h, cfg, l, a, b, s.q.h3s.conn, s2.q.h3s.conn, path, len, s.addrs, s2.addrs);
    }
}

/// A unit that opened nothing sent nothing either.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_unit_silent(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        !(units[i] is Transmit),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        open_slot(run[i + 1], c),
        !heard_some(acts_of(run, units, i, c, i), acts_of(run, units, i, c, i + 1)),
    ensures
        forall|k: int| acts_of(run, units, i, c, i).len() <= k < acts_of(run, units, i, c, i + 1).len() ==> !((#[trigger] acts_of(run, units, i, c,
            i + 1)[k]) is Sent) && !(acts_of(run, units, i, c, i + 1)[k] is Opened),
{
    let (a, b) = (acts_of(run, units, i, c, i), acts_of(run, units, i, c, i + 1));
    reveal(heard_some);
    if units[i] is Observe {
        lemma_observed_mute(h, cfg, run, units, i, c);
    } else {
        assert forall|k: int| a.len() <= k < b.len() implies !((#[trigger] b[k]) is Sent) && !(b[k] is Opened) by {
            lemma_new_times(h, cfg, run, units, i, c, k);
        }
    }
}

/// ... and one that opened a packet keeps each path's.
#[verifier::spinoff_prover]
proof fn lemma_told_heard(h: Seq<Ev>, cfg: SpecConfig, l: Life, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, path: Option<PathId>,
    len: nat)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        !(units[i] is Transmit) && !(units[i] is Observe),
        crate::wake::timers_run(run[i], c, run[i].last_now),
        run[i].last_now < u64::MAX,
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        open_slot(run[i + 1], c),
        open_slot(run[i], c),
        heard_some(acts_of(run, units, i, c, i), acts_of(run, units, i, c, i + 1)),
        conn_fed(run[i].slots[c].q.h3s.conn, run[i + 1].slots[c].q.h3s.conn, path, len),
        addrs_grew(run[i].slots[c].addrs, run[i + 1].slots[c].addrs),
        run[i].slots[c].q.h3s.conn.paths.paths.wf(),
        run[i + 1].slots[c].q.h3s.conn.paths.paths.wf(),
        forall|q: PathId| #[trigger] run[i].slots[c].q.h3s.conn.paths.paths.has(q) <==> run[i].slots[c].addrs.contains_key(q),
        live_told(h, cfg, l, acts_of(run, units, i, c, i), run[i].slots[c].q.h3s.conn.paths.paths, run[i].slots[c].addrs),
    ensures
        live_told(h, cfg, l, acts_of(run, units, i, c, i + 1), run[i + 1].slots[c].q.h3s.conn.paths.paths, run[i + 1].slots[c].addrs),
{
    let (a, b) = (acts_of(run, units, i, c, i), acts_of(run, units, i, c, i + 1));
    let (s, s2) = (run[i].slots[c], run[i + 1].slots[c]);
    reveal(live_told);
    let (ps, ps2) = (s.q.h3s.conn.paths.paths, s2.q.h3s.conn.paths.paths);
    assert forall|q: PathId| #[trigger] ps2.has(q) && s2.addrs.contains_key(q) && timed(ps2.path(q)) implies send_live(h, cfg, l, b, ps2, q,
        s2.addrs[q]) by {
        lemma_path_before(s.q.h3s.conn, s2.q.h3s.conn, path, len, q);
        assert(s.addrs.contains_key(q) && s2.addrs[q] == s.addrs[q]);
        assert(send_live(h, cfg, l, a, ps, q, s.addrs[q]));
        lemma_path_heard(h, cfg, l, run, units, i, c, q);
    }
}

/// One path of a unit that opened a packet.
#[verifier::spinoff_prover]
proof fn lemma_path_heard(h: Seq<Ev>, cfg: SpecConfig, l: Life, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, q: PathId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        !(units[i] is Transmit) && !(units[i] is Observe),
        crate::wake::timers_run(run[i], c, run[i].last_now),
        run[i].last_now < u64::MAX,
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        open_slot(run[i + 1], c),
        open_slot(run[i], c),
        heard_some(acts_of(run, units, i, c, i), acts_of(run, units, i, c, i + 1)),
        run[i].slots[c].addrs.contains_key(q),
        run[i].slots[c].q.h3s.conn.paths.paths.has(q),
        run[i + 1].slots[c].q.h3s.conn.paths.paths.has(q),
        timed(run[i].slots[c].q.h3s.conn.paths.paths.path(q)),
        timed(run[i + 1].slots[c].q.h3s.conn.paths.paths.path(q)),
        run[i].slots[c].q.h3s.conn.paths.paths.path(q).challenge == run[i + 1].slots[c].q.h3s.conn.paths.paths.path(q).challenge,
        send_live(h, cfg, l, acts_of(run, units, i, c, i), run[i].slots[c].q.h3s.conn.paths.paths, q, run[i].slots[c].addrs[q]),
    ensures
        send_live(h, cfg, l, acts_of(run, units, i, c, i + 1), run[i + 1].slots[c].q.h3s.conn.paths.paths, q, run[i].slots[c].addrs[q]),
{
    reveal(send_live);
    let (a, b) = (acts_of(run, units, i, c, i), acts_of(run, units, i, c, i + 1));
    let x = run[i].slots[c].addrs[q];
    let (ps, ps2) = (run[i].slots[c].q.h3s.conn.paths.paths, run[i + 1].slots[c].q.h3s.conn.paths.paths);
    let e = (ps.path(q).challenge->0).0;
    let (n, t) = choose|n: int, t: int| #[trigger] live_at(h, cfg, l, a, n, x, e@, t) && expiry(ps.path(q)) == clock(t);
    assert(run[i].slots[c].q.h3s.conn.v_phase_spec() is Open) by {
        reveal(open_slot);
    }
    let due = expiry(ps.path(q)) as int;
    lemma_heard_early(h, cfg, run, units, i, c, q, x, due);
    // A packet from `x` at the challenge's own time or later is one at the clock's reading of it or later.
    assert forall|k: int| a.len() <= k < b.len() implies !#[trigger] came_from(h, b, k, x, t) by {
        assert(!came_from(h, b, k, x, due));
    }
    assert(heard_before(h, a, b, x, t)) by {
        reveal(heard_some);
        reveal(heard_before);
    }
    assert(quic::path::answers(ps2.path(q), e));
    lemma_live_unit(h, cfg, l, run, units, i, c, q, n, x, e, t);
    assert(live_at(h, cfg, l, b, n, x, (ps2.path(q).challenge->0).0@, t) && expiry(ps2.path(q)) == clock(t));
}

/// The acts go on.
#[verifier::spinoff_prover]
proof fn lemma_grown(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        open_slot(run[i + 1], c),
    ensures
        acts_of(run, units, i, c, i).is_prefix_of(acts_of(run, units, i, c, i + 1)),
{
    hide(server_ok_run);
    lemma_new_from(h, cfg, run, units, i, c);
    reveal(acts_of);
}

/// A unit that is no transmit feeds the connection, and keeps its paths' addresses.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_fed_so(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId) -> (r: (Option<PathId>, nat))
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        !(units[i] is Transmit),
        run[i].slots.contains_key(c) && run[i + 1].slots.contains_key(c),
        open_slot(run[i], c),
    ensures
        conn_fed(run[i].slots[c].q.h3s.conn, run[i + 1].slots[c].q.h3s.conn, r.0, r.1),
        addrs_grew(run[i].slots[c].addrs, run[i + 1].slots[c].addrs),
{
    reveal(open_slot);
    lemma_unit_fed(h, cfg, run, units, i, c)
}

/// The connection's table is of the slot's addresses.
#[verifier::spinoff_prover]
proof fn lemma_table_keys(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
    ensures
        forall|q: PathId| #[trigger] run[i].slots[c].q.h3s.conn.paths.paths.has(q) <==> run[i].slots[c].addrs.contains_key(q),
{
    hide(server_ok_run);
    assert(run.len() == units.len() + 1) by {
        reveal(server_ok_run);
    }
    crate::paths_agree::lemma_view_keys(h, cfg, run, units, i, c);
}

/// A datagram's unit served the due timers of the connection its route names, at the server's clock.
#[verifier::spinoff_prover]
pub proof fn lemma_served_datagram(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, d: Seq<u8>, from: Addr,
    now: u64, rnd: SpecRand)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] == (Unit::Datagram { d, from, now, rnd }),
        route_spec(run[i].route, d) == quic::route::SpecRoute::Existing(c),
    ensures
        crate::wake::timers_run(run[i], c, run[i].last_now),
{
    assert(crate::wake::worked_run(run[i], units[i], run[i + 1])) by {
        reveal(server_ok_run);
    }
    assert(crate::wake::timers_run(run[i], c, now)) by {
        reveal(crate::wake::routed_run);
    }
    crate::gone::lemma_unit_of(h, cfg, run, units, i);
}

/// ... and a backlog's unit those of the connection it moved.
#[verifier::spinoff_prover]
pub proof fn lemma_served_pump(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Pump,
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        run[i + 1].slots[c] != run[i].slots[c],
    ensures
        crate::wake::timers_run(run[i], c, run[i].last_now),
{
    assert(crate::wake::worked_run(run[i], units[i], run[i + 1])) by {
        reveal(server_ok_run);
    }
    crate::gone::lemma_unit_of(h, cfg, run, units, i);
    let now = units[i]->Pump_now;
    assert(crate::wake::timers_run(run[i], c, now)) by {
        reveal(crate::wake::moved_run);
    }
}

/// At a view, a challenge that a path times past the server's clock, to an address the server has not validated: the acts
/// say that the address has failed (RFC 9000 §8.2.4).
#[verifier::spinoff_prover]
pub proof fn lemma_told_failed(h: Seq<Ev>, cfg: SpecConfig, l: Life, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, q: PathId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].slots.contains_key(c),
        open_slot(run[k], c),
        led_of(run, units, k).0.who.contains_key(c),
        told_at(h, cfg, l, run, units, k, c, k),
        run[k].slots[c].q.h3s.conn.paths.paths.has(q),
        run[k].slots[c].addrs.contains_key(q),
        timed(run[k].slots[c].q.h3s.conn.paths.paths.path(q)),
        expiry(run[k].slots[c].q.h3s.conn.paths.paths.path(q)) <= run[k].last_now,
        run[k].last_now < u64::MAX,
        !crate::paths_valid::path_told(run[k], c, run[k].slots[c].addrs[q]),
    ensures
        path_failed(h, cfg, l, acts_of(run, units, k, c, k), run[k].slots[c].addrs[q]),
{
    let a = acts_of(run, units, k, c, k);
    let x = run[k].slots[c].addrs[q];
    let ps = run[k].slots[c].q.h3s.conn.paths.paths;
    lemma_view_time(h, cfg, run, units, k, c);
    assert(!validated(h, a, x)) by {
        crate::paths_valid::lemma_paths_same(h, cfg, run, units, k, c);
        reveal(acts_of);
    }
    assert(send_live(h, cfg, l, a, ps, q, x)) by {
        reveal(told_at);
        reveal(live_told);
    }
    reveal(send_live);
    let d = (ps.path(q).challenge->0).0@;
    let (n, t) = choose|n: int, t: int| #[trigger] live_at(h, cfg, l, a, n, x, d, t) && expiry(ps.path(q)) == clock(t);
    lemma_live_failed(h, cfg, l, a, n, x, d, t);
}

/// The acts of a view say the server's clock.
#[verifier::spinoff_prover]
proof fn lemma_view_time(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        time_of(h, acts_of(run, units, k, c, k)) == run[k].last_now,
{
    lemma_unit_at(h, cfg, run, units, k);
    lemma_idled(h, cfg, run, units, k);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    let w = led_of(run, units, k).0;
    let j = w.who[c];
    assert(world_ok(run[k], w)) by {
        reveal(unit_at);
    }
    assert(0 <= j < w.ls.len() && w.ls[j].acts.len() > 0 && ticks_ok(run[k].hist, w.ls[j])) by {
        reveal(world_ok);
    }
    let x = w.ls[j].acts;
    assert(time_of(h, x) == run[k].last_now) by {
        reveal(idled_at);
        assert(w.who.contains_key(c));
    }
    let a = acts_of(run, units, k, c, k);
    assert(strip(a) == strip(x) && starts(a)) by {
        reveal(acts_of);
        reveal(wholes);
    }
    lemma_blind(h, a);
    lemma_blind(h, x);
}

} // verus!
