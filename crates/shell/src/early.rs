//! What a life read before the operator asked for the stop, HTTP/3 took for good: at every view each such request is one its connection
//! accepted, so every GOAWAY names a stream past it (RFC 9114 §5.2, `parted.rs`). A GOAWAY is sent only in a turn whose clock was read
//! after the stop (`theorem::unit_turn`), and what a life reads from then on is read after a clock read after the stop.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::goaway::lemma_unit_quiet;
use crate::h3_run::acts_before;
use crate::h3_run::*;
use crate::h3_told::*;
use crate::issued::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::owed::*;
use crate::theorem::*;
use crate::wrote::*;
use quic::api_spec::h3s_view::SpecH3Server;
use quic::h3s_rxall::h3s_read;
use quic::h3s_tops::{h3s_accepted, top_one, tops_ok};
use quic::route::ConnId;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::told::h3s_told_kept;

verus! {

// =====================================================================================================================
// The stop, the clock and the GOAWAYs
// =====================================================================================================================

pub open spec fn stop_seen(h: Seq<Ev>) -> bool {
    exists|i: int| 0 <= i < h.len() && #[trigger] h[i] is Stop
}

/// A server that is to stop was asked to.
pub proof fn lemma_stop_seen(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= i < run.len(),
        run[i].stop,
    ensures
        stop_seen(run[i].hist),
    decreases i,
{
    if i > 0 {
        let (old, u, new) = (run[i - 1], units[i - 1], run[i]);
        assert(unit_ok(old, u, run[i - 1 + 1]));
        assert(run[i - 1 + 1].hist.take(old.hist.len() as int) == old.hist);
        assert(old.hist.len() <= run[i - 1 + 1].hist.len());
        crate::compose::lemma_units_frame(old, u, new);
        if old.stop {
            lemma_stop_seen(h, cfg, run, units, i - 1);
            let k = choose|k: int| 0 <= k < old.hist.len() && #[trigger] old.hist[k] is Stop;
            assert(new.hist.take(old.hist.len() as int)[k] == new.hist[k]);
        } else {
            assert(new.hist == old.hist.push(Ev::Stop));
            assert(new.hist[old.hist.len() as int] is Stop);
        }
    }
}

proof fn lemma_clocked_on(a: Seq<Ev>, b: Seq<Ev>)
    requires
        stop_clocked(a),
        a.is_prefix_of(b),
    ensures
        stop_clocked(b),
{
    let (i, k) = choose|i: int, k: int| 0 <= i < k < a.len() && #[trigger] a[i] is Stop && #[trigger] a[k] is Clock;
    assert(a[i] == b[i] && a[k] == b[k]);
}

/// One unit: a connection that has a GOAWAY after it was there before, and the clock was read since the stop.
#[verifier::spinoff_prover]
proof fn lemma_goaway_unit(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        new.slots.contains_key(c),
        old.slots.contains_key(c) && old.slots[c].q.h3s.h3.v_goaways().len() > 0 ==> stop_clocked(old.hist),
        new.slots[c].q.h3s.h3.v_goaways().len() > 0,
    ensures
        old.slots.contains_key(c),
        stop_clocked(old.hist),
{
    if !old.slots.contains_key(c) {
        let (d, now, rnd, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
        quictls::talked::lemma_goaways_accept(d, 0, now, rnd, tp, new.slots[c].q, ev);
    } else if !(u is Part) {
        lemma_unit_quiet(old, u, new, c);
    }
}

/// No connection has a GOAWAY before the clock was read after the stop.
#[verifier::spinoff_prover]
proof fn lemma_goaway_clocked(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        0 <= i < run.len(),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.h3.v_goaways().len() > 0,
    ensures
        stop_clocked(run[i].hist),
    decreases i,
{
    if i > 0 {
        let (old, u, new) = (run[i - 1], units[i - 1], run[i]);
        assert(unit_ok(old, u, run[i - 1 + 1]) && unit_turn(old, u));
        assert(run[i - 1 + 1].hist.take(old.hist.len() as int) == old.hist);
        assert(old.hist.len() <= run[i - 1 + 1].hist.len());
        if old.slots.contains_key(c) && old.slots[c].q.h3s.h3.v_goaways().len() > 0 {
            lemma_goaway_clocked(h, cfg, run, units, i - 1, c);
        }
        lemma_goaway_unit(old, u, new, c);
        lemma_clocked_on(old.hist, new.hist);
    }
}

/// What a life does after a unit before which the clock was read since the stop, it does after a clock read after the stop.
#[verifier::spinoff_prover]
proof fn lemma_tick_late(h: Seq<Ev>, h1: Seq<Ev>, h2: Seq<Ev>, l: Life, m: Life, n: int)
    requires
        h1.is_prefix_of(h),
        stop_clocked(h1),
        ticks_ok(h1, l),
        ticks_ok(h2, m),
        !over(l),
        l.acts.is_prefix_of(m.acts),
        l.acts.len() < n <= m.acts.len(),
    ensures
        last_tick(m.acts.take(n)) matches Some(t) ==> stopped(h, t),
{
    let (i, k) = choose|i: int, k: int| 0 <= i < k < h1.len() && #[trigger] h1[i] is Stop && #[trigger] h1[k] is Clock;
    let a = m.acts.take(n);
    crate::came::lemma_tick_last(a);
    if let Some(t) = last_tick(a) {
        let x = choose|x: int| 0 <= x < a.len() && #[trigger] a[x] == (Act::Tick { at: t }) && forall|y: int| x < y < a.len() ==> !(#[trigger] a[y] is Tick);
        assert(m.acts[x] == a[x]);
        assert(l.acts[0] == m.acts[0]);
        assert(born(l) == born(m));
        if born(l) < k {
            assert(ticked(l, k));
            let z = choose|z: int| 0 <= z < l.acts.len() && #[trigger] l.acts[z] == (Act::Tick { at: k });
            assert(m.acts[z] == l.acts[z] && a[z] == m.acts[z]);
            assert(z <= x);
        }
        assert(h[i] == h1[i]);
        assert(i < t);
    }
}

// =====================================================================================================================
// What was read
// =====================================================================================================================

/// What was read of a stream is not less later.
proof fn lemma_read_later(h: Seq<Ev>, a: Seq<Act>, n: int, id: u64)
    requires
        reads_well(h, a),
        0 <= n <= a.len(),
    ensures
        h3_read(a.take(n), id).0 <= h3_read(a, id).0,
    decreases a.len() - n,
{
    if n == a.len() {
        assert(a.take(n) =~= a);
    } else {
        lemma_read_later(h, a, n + 1, id);
        assert(read_well(h, a, n)) by {
            reveal(reads_well);
        }
        assert(a.take(n + 1).drop_last() =~= a.take(n));
        assert(a.take(n + 1).last() == a[n]);
    }
}

/// `id` was read before the stop, in the first acts, or later.
proof fn lemma_before_split(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, id: u64)
    requires
        a.is_prefix_of(b),
        read_before_stop(h, b, id),
    ensures
        read_before_stop(h, a, id) || exists|n: int| a.len() < n <= b.len() && (last_tick(#[trigger] b.take(n)) matches Some(t) && !stopped(h, t)),
{
    let n = choose|n: int| 0 <= n <= b.len() && (last_tick(#[trigger] b.take(n)) matches Some(t) && !stopped(h, t)) && h3_read(b.take(n), id).0 > 0;
    if n <= a.len() {
        assert(a.take(n) =~= b.take(n));
    }
}

proof fn lemma_before_read(h: Seq<Ev>, h1: Seq<Ev>, a: Seq<Act>, id: u64)
    requires
        reads_well(h1, a),
        read_before_stop(h, a, id),
    ensures
        h3_read(a, id).0 > 0,
{
    let n = choose|n: int| 0 <= n <= a.len() && (last_tick(#[trigger] a.take(n)) matches Some(t) && !stopped(h, t)) && h3_read(a.take(n), id).0 > 0;
    lemma_read_later(h1, a, n, id);
}

/// HTTP/3 of `v` took request `id`.
pub open spec fn took(v: SpecH3Server, id: u64) -> bool {
    v.started && h3s_accepted(v.h3, id)
}

/// Life `l` of connection `q`: until `q` sends a GOAWAY, each request read was taken; and after it, each read before the stop.
#[verifier::opaque]
pub open spec fn taken_early(h: Seq<Ev>, l: Life, q: SpecQuicServer) -> bool {
    forall|id: u64| id % 4 == 0 && (if q.h3s.h3.v_goaways().len() == 0 { h3_read(l.acts, id).0 > 0 } else { read_before_stop(h, l.acts, id) })
        ==> #[trigger] took(q.h3s, id)
}

/// Of an open connection with no GOAWAY.
#[verifier::spinoff_prover]
proof fn lemma_open_taken(h: Seq<Ev>, l: Life, q: SpecQuicServer)
    requires
        held(q),
        h3_at(l.acts, q),
        q.h3s.conn.v_phase_spec() is Open,
        q.h3s.h3.v_goaways().len() == 0,
    ensures
        taken_early(h, l, q),
{
    reveal(taken_early);
    reveal(h3_at);
    reveal(held);
    let v = q.h3s;
    assert forall|id: u64| id % 4 == 0 && h3_read(l.acts, id).0 > 0 implies #[trigger] took(v, id) by {
        assert(says_of(l.acts, q, id));
        assert(quic::h3s_heard::heard_read(v, id)) by {
            reveal(quic::h3s_heard::h3s_heard_ok);
        }
        assert(v.v_heard(id).len() > 0);
        assert(top_one(v.h3, (v.emitted)(id), (v.heard)(id), id)) by {
            reveal(tops_ok);
        }
    }
}

/// Over a step of the connection, in which its life did more.
#[verifier::spinoff_prover]
proof fn lemma_taken_step(h: Seq<Ev>, h1: Seq<Ev>, h2: Seq<Ev>, l: Life, m: Life, p: SpecQuicServer, q: SpecQuicServer)
    requires
        taken_early(h, l, p),
        reads_well(h1, l.acts),
        h1.is_prefix_of(h),
        ticks_ok(h1, l),
        ticks_ok(h2, m),
        !over(l),
        l.acts.is_prefix_of(m.acts),
        held(p) && held(q),
        h3s_told_kept(p.h3s, q.h3s),
        h3_at(m.acts, q),
        !(q.h3s.conn.v_phase_spec() is Open) ==> forall|id: u64| #[trigger] h3_read(m.acts, id) == h3_read(l.acts, id),
        q.h3s.h3.v_goaways().len() > 0 ==> stop_clocked(h1),
    ensures
        taken_early(h, m, q),
{
    reveal(held);
    let (g, g2) = (p.h3s.h3.v_goaways(), q.h3s.h3.v_goaways());
    if g2.len() == 0 && q.h3s.conn.v_phase_spec() is Open {
        lemma_open_taken(h, m, q);
    } else {
        assert(g.len() > 0 ==> g2.len() > 0);
        assert forall|id: u64| id % 4 == 0 && (if g2.len() == 0 { h3_read(m.acts, id).0 > 0 } else { read_before_stop(h, m.acts, id) }) implies #[trigger]
            took(q.h3s, id) by {
            if g2.len() == 0 {
                assert(h3_read(m.acts, id) == h3_read(l.acts, id));
            } else {
                lemma_before_split(h, l.acts, m.acts, id);
                if !read_before_stop(h, l.acts, id) {
                    let n = choose|n: int| l.acts.len() < n <= m.acts.len() && (last_tick(#[trigger] m.acts.take(n)) matches Some(t) && !stopped(h, t));
                    lemma_tick_late(h, h1, h2, l, m, n);
                }
                lemma_before_read(h, h1, l.acts, id);
            }
            assert(took(p.h3s, id)) by {
                reveal(taken_early);
            }
        }
        reveal(taken_early);
    }
}

/// Of a connection just made.
#[verifier::spinoff_prover]
proof fn lemma_taken_new(h: Seq<Ev>, m: Life, q: SpecQuicServer)
    requires
        held(q),
        h3_at(m.acts, q),
        !(q.h3s.conn.v_phase_spec() is Open) ==> forall|id: u64| #[trigger] h3_read(m.acts, id) == (0nat, false),
        q.h3s.h3.v_goaways().len() == 0,
    ensures
        taken_early(h, m, q),
{
    if q.h3s.conn.v_phase_spec() is Open {
        lemma_open_taken(h, m, q);
    } else {
        reveal(taken_early);
        assert forall|id: u64| id % 4 == 0 && h3_read(m.acts, id).0 > 0 implies #[trigger] took(q.h3s, id) by {
            assert(h3_read(m.acts, id) == (0nat, false));
        }
    }
}

// =====================================================================================================================
// Over the run
// =====================================================================================================================

/// `taken_early` of every connection of a view.
#[verifier::opaque]
pub open spec fn all_early(h: Seq<Ev>, s: SpecServer, w: World) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) ==> taken_early(h, w.ls[w.who[c]], s.slots[c].q)
}

/// A connection that is not open read nothing in the unit.
#[verifier::spinoff_prover]
proof fn lemma_shut_reads(old: SpecServer, u: Unit, new: SpecServer, w: World, g: World, c: ConnId, j: int)
    requires
        step_known(old, u, new, w, g),
        g.who.contains_key(c),
        g.who[c] == j,
        0 <= j < g.ls.len(),
        !(new.slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        forall|id: u64| #[trigger] h3_read(g.ls[j].acts, id) == h3_read(acts_before(w, j), id),
{
    reveal(step_known);
    reveal(filled_from);
    let w2 = acts_next(old, u, new, w);
    lemma_world_facts(old, u, new, w, w2);
    lemma_before_well(old, w, j);
    let b = lemma_life_moved(old, u, new, w, w2, j);
    lemma_life_said(old, u, new, w, w2, j);
    assert(b + Seq::<Act>::empty() =~= b);
    assert(g.ls[j].acts == b);
    assert forall|id: u64| #[trigger] h3_read(g.ls[j].acts, id) == h3_read(acts_before(w, j), id) by {
        lemma_unsaid_read(acts_before(w, j), b, id);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_early_slot(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, g: World, c: ConnId)
    requires
        all_early(h, old, w),
        step_known(old, u, new, w, g),
        grows(w.ls, g.ls),
        old.hist.is_prefix_of(h),
        world_ok(new, g),
        g.who.contains_key(c),
        old.slots.contains_key(c) ==> h3s_told_kept(old.slots[c].q.h3s, new.slots[c].q.h3s),
        new.slots[c].q.h3s.h3.v_goaways().len() > 0 ==> old.slots.contains_key(c) && stop_clocked(old.hist),
    ensures
        taken_early(h, g.ls[g.who[c]], new.slots[c].q),
{
    let j = g.who[c];
    if !(new.slots[c].q.h3s.conn.v_phase_spec() is Open) {
        lemma_shut_reads(old, u, new, w, g, c, j);
    }
    reveal(step_known);
    reveal(filled_from);
    let w2 = acts_next(old, u, new, w);
    lemma_world_facts(old, u, new, w, w2);
    lemma_who_on(w, w2, c);
    lemma_who_in(old, w, c);
    lemma_who_in(new, w2, c);
    lemma_known_at(new, g, c);
    reveal(known);
    if w.who.contains_key(c) {
        lemma_known_at(old, w, c);
        lemma_before_well(old, w, j);
        assert(taken_early(h, w.ls[j], old.slots[c].q)) by {
            reveal(all_early);
        }
        assert(life_grows(w.ls[j], g.ls[j]));
        lemma_taken_step(h, old.hist, new.hist, w.ls[j], g.ls[j], old.slots[c].q, new.slots[c].q);
    } else {
        lemma_taken_new(h, g.ls[j], new.slots[c].q);
    }
}

/// What the run says of unit `k`, for its connections.
#[verifier::spinoff_prover]
proof fn lemma_unit_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        run[k + 1].slots.contains_key(c),
    ensures
        run[k].slots.contains_key(c) ==> h3s_told_kept(run[k].slots[c].q.h3s, run[k + 1].slots[c].q.h3s),
        run[k + 1].slots[c].q.h3s.h3.v_goaways().len() > 0 ==> run[k].slots.contains_key(c) && stop_clocked(run[k].hist),
{
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    assert(unit_ok(old, u, new) && unit_turn(old, u));
    if old.slots.contains_key(c) {
        assert(conn_ok(run, c));
        reveal(conn_ok);
        assert(conn_moved(cert_names(run[k].cfg), old.slots[c].q, new.slots[c].q));
        quictls::api::lemma_told(old.slots[c].q, new.slots[c].q);
    }
    if new.slots[c].q.h3s.h3.v_goaways().len() > 0 {
        if old.slots.contains_key(c) && old.slots[c].q.h3s.h3.v_goaways().len() > 0 {
            lemma_goaway_clocked(h, cfg, run, units, k, c);
        }
        lemma_goaway_unit(old, u, new, c);
    }
}

/// At every view.
#[verifier::spinoff_prover]
pub proof fn lemma_early_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        all_early(h, run[k], led_of(run, units, k).0),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        lemma_early_upto(h, cfg, run, units, k - 1);
        lemma_step_known(h, cfg, run, units, k - 1);
        lemma_led_step(h, cfg, run, units, k - 1);
        crate::taken::lemma_prefix(h, cfg, run, units, k - 1);
        let g = led_of(run, units, k).0;
        assert forall|c: ConnId| #[trigger] g.who.contains_key(c) implies taken_early(h, g.ls[g.who[c]], run[k].slots[c].q) by {
            lemma_who_in(run[k], g, c);
            lemma_unit_told(h, cfg, run, units, k - 1, c);
            lemma_early_slot(h, run[k - 1], units[k - 1], run[k], led_of(run, units, k - 1).0, g, c);
        }
    }
    reveal(all_early);
}

} // verus!
