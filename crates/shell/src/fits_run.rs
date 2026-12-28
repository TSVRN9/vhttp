//! What a datagram may add to a path, over a run (RFC 9002 §7; master clause B7): the probes that recovery owes are ones the life's acts allow at
//! every view, and so each datagram of a life whose client stayed at one address fits its window or is a probe (`home_fits::act_fits`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::credit::lemma_none_sent;
use crate::burst_run::{lemma_spent_upto, spent_by};
use crate::came::*;
use crate::decided::*;
use crate::exact::*;
use crate::h3_told::lemma_moved;
use crate::home::*;
use crate::home_ack::*;
use crate::home_cc::*;
use crate::home_end::*;
use crate::home_fits::*;
use crate::ran_out::{cut_at, data_cut, sent_data};
use crate::gens::chain_acts;
use crate::strip::same_life;
use crate::gone_told::run_told;
use crate::rooms::rooms_between;
use crate::recovered::chain_of;
use crate::strip::strip;
use crate::recs::{acts_in, lemma_owned_in};
use crate::over::over_since;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::SpecQuicServer;
use crate::home_full::{lemma_apart_first, lemma_rise_apart};
use crate::home_pto::{lemma_seen_all, lemma_view_in, lemma_view_rises, seen_all};
use crate::home_rtt::*;
use crate::home_tally::lemma_born_ran;
use crate::home_unit::*;
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::numbers::{lemma_unit_silent, none_sent};
use crate::outs::sent_acts;
use crate::recs::{all_close, closes_from, conn_rec, flights, tied};
use crate::strip::{is_rec, same_lives, starts};
use crate::recovered::Rec;
use crate::outs::lives_told;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_after::lemma_step_at;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_aloft::n_sent;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_caught::all_low;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fits::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_gone::{given_up, paired};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_out::{lemma_owes_apart, lemma_owing_step, lemma_owing_two, owing};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::{homed, homely, lemma_homed_on, unreset};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, sents};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState};
#[cfg(verus_keep_ghost)]
use quic::api_spec::rec_at::rec_at;
use quic::datagram::PathId;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

// =====================================================================================================================
// The probes owed, over the steps of any unit
// =====================================================================================================================

/// One step: a PTO lets two probes go, and no other step has recovery owe more.
#[verifier::spinoff_prover]
proof fn lemma_owed_step(h: Seq<Ev>, r: LdRun, m: Map<PathId, Addr>, a: Seq<Act>, i: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        owed_by(h, a, r.at(i)),
    ensures
        owed_by(h, a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m), r.at(i + 1)),
{
    let (s, act, t) = (r.at(i), r.steps[i].act, r.at(i + 1));
    let ys = step_acts(s, act, t, m);
    lemma_step_at(r, i);
    lemma_owes_apart(r, i);
    lemma_owing_step(s, act, t);
    if act is Pto {
        lemma_owes_apart(r, i + 1);
        lemma_owing_two(t.v);
        assert(ys.len() == 1 && ys[0] is Pto);
        assert((a + ys).drop_last() =~= a);
        assert((a + ys).last() is Pto);
        reveal_with_fuel(probes, 2);
    } else {
        lemma_step_rec(s, act, t, m);
        if let LdAct::Pump { mad, .. } = act {
            if s.v.backlog.len() > 0 {
                lemma_persist_plain(t.v, s.v.backlog[0], mad, m, s.v.backlog[0].records.len() as int);
            }
        }
        assert forall|v: int| 0 <= v < ys.len() implies no_probing(#[trigger] ys[v]) by {}
        lemma_probes_on(h, a, ys);
    }
}

proof fn lemma_owed_steps(h: Seq<Ev>, r: LdRun, m: Map<PathId, Addr>, a: Seq<Act>, i: int, j: int)
    requires
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        owed_by(h, a, r.at(i)),
    ensures
        owed_by(h, a + run_acts(r, m, i, j), r.at(j)),
    decreases j - i,
{
    if i == j {
        assert(a + run_acts(r, m, i, j) =~= a);
    } else {
        lemma_owed_steps(h, r, m, a, i, j - 1);
        let (zs, ys) = (run_acts(r, m, i, j - 1), step_acts(r.at(j - 1), r.steps[j - 1].act, r.steps[j - 1].to, m));
        lemma_owed_step(h, r, m, a + zs, j - 1);
        assert((a + zs) + ys =~= a + run_acts(r, m, i, j));
    }
}

/// Along a unit whose own acts are no datagrams.
proof fn lemma_owed_quiet(h: Seq<Ev>, r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, mm: Map<PathId, Addr>, n: int)
    requires
        starts_at(h, r, tx, o, b, xs, mm),
        0 <= n <= xs.len(),
        b.len() > 0,
        forall|i: int| 0 <= i < xs.len() ==> !((#[trigger] xs[i]) is Sent),
        owed_by(h, b, r.at(o)),
    ensures
        owed_by(h, weave(r, m, tx, o, b, xs, n), r.at(stop(r, tx, o, xs, n))),
        weave(r, m, tx, o, b, xs, n).len() > 0,
    decreases n,
{
    lemma_far(h, r, tx, o, b, xs, mm, n);
    assert(ld_ok(r) && 0 <= o) by {
        reveal(starts_at);
    }
    let j = stop(r, tx, o, xs, n);
    if n == 0 {
        lemma_owed_steps(h, r, m, b, o, j);
    } else {
        lemma_owed_quiet(h, r, m, tx, o, b, xs, mm, n - 1);
        lemma_far(h, r, tx, o, b, xs, mm, n - 1);
        let (a, y) = (weave(r, m, tx, o, b, xs, n - 1), xs[n - 1]);
        let c = put(a, y);
        assert(probes(h, c) == probes(h, a)) by {
            if !is_rec(y) {
                lemma_probes_on(h, a, seq![moved(a, y)]);
                assert(a.push(moved(a, y)) =~= a + seq![moved(a, y)]);
            }
        }
        lemma_owed_steps(h, r, m, c, stop(r, tx, o, xs, n - 1), j);
    }
}

proof fn lemma_owed_still(h: Seq<Ev>, r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, mm: Map<PathId, Addr>)
    requires
        starts_at(h, r, tx, o, b, xs, mm),
        b.len() > 0,
        forall|i: int| 0 <= i < xs.len() ==> !((#[trigger] xs[i]) is Sent),
        owed_by(h, b, r.at(o)),
    ensures
        owed_by(h, woven(r, m, tx, o, b, xs), r.now_state()),
{
    let n = xs.len() as int;
    lemma_owed_quiet(h, r, m, tx, o, b, xs, mm, n);
    lemma_far(h, r, tx, o, b, xs, mm, n);
    assert(ld_ok(r) && 0 <= o) by {
        reveal(starts_at);
    }
    lemma_owed_steps(h, r, m, weave(r, m, tx, o, b, xs, n), stop(r, tx, o, xs, n), r.steps.len() as int);
}

// =====================================================================================================================
// The probes owed, over the run
// =====================================================================================================================

/// A unit that is no transmit adds no datagram to a life.
#[verifier::spinoff_prover]
proof fn lemma_unsent(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, j: int, n: int)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        !(u is Transmit),
        acts_as(w2, acts_next(old, u, new, w)),
        grows(w.ls, w2.ls),
        0 <= j < w2.ls.len(),
        n == (if j < w.ls.len() { w.ls[j].acts.len() as int } else { 0 }),
    ensures
        forall|v: int| 0 <= v < w2.ls[j].acts.skip(n).len() ==> !((#[trigger] w2.ls[j].acts.skip(n)[v]) is Sent),
{
    lemma_unit_silent(old, u, new, w);
    let a = if j < w.ls.len() { w.ls[j].acts } else { Seq::empty() };
    let b = w2.ls[j].acts;
    if j < w.ls.len() {
        assert(life_grows(w.ls[j], w2.ls[j]));
    }
    let xs = b.skip(a.len() as int);
    assert forall|v: int| 0 <= v < xs.len() implies !((#[trigger] xs[v]) is Sent) by {
        assert(xs[v] == b[a.len() + v]);
        lemma_none_sent(a, b, a.len() + v);
    }
}

/// A life that was there has begun.
#[verifier::spinoff_prover]
proof fn lemma_begun(h: Seq<Ev>, s: SpecServer, w: World, c: ConnId)
    requires
        world_ok(s, w),
        w.who.contains_key(c),
    ensures
        0 <= w.who[c] < w.ls.len(),
        w.ls[w.who[c]].acts.len() > 0,
{
    assert(s.slots.dom().contains(c));
}

/// A unit on a slot whose connection was open and is: recovery's log and the life's acts step from the same place.
#[verifier::spinoff_prover]
pub proof fn lemma_open_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i).0.who[c], x) || stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i + 1).0.who[c], x),
    ensures
        ({
            let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
            let j = w.who[c];
            let (e, r, m) = (run[i].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].addrs);
            let (o, b, xs) = (e.steps.len() as int, fs[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
            &&& run[i].slots[c].q.h3s.conn.v_phase_spec() is Open
            &&& w2.who[c] == j && 0 <= j < w.ls.len() <= w2.ls.len() && w.ls[j].acts.len() <= w2.ls[j].acts.len()
            &&& starts_at(h, r, units[i] is Transmit, o, b, xs, m)
            &&& whole_of(run, units, i + 1)[j] == woven(r, m, units[i] is Transmit, o, b, xs)
            &&& even(h, r, o, b)
            &&& r.at(o) == e.now_state() && r.grew(e)
            &&& b.len() > 0
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let j = w.who[c];
    lemma_unit_at(h, cfg, run, units, i);
    lemma_judged_upto(h, cfg, run, units, i);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    lemma_same_who(h, old, u, new, w, w2, c);
    lemma_unit_before(h, old, u, new, w, w2, c);
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    lemma_next_woven(h, old, u, new, w, w2, fs, c, x);
    lemma_whole_flights(h, w.ls, fs, j);
    let (e, r) = (old.slots[c].q.h3s.conn.ld, new.slots[c].q.h3s.conn.ld);
    let o = e.steps.len() as int;
    assert(r.at(o) == e.now_state() && r.steps.take(o) == e.steps) by {
        reveal(LdRun::grew);
        assert(r.steps.take(o) =~= e.steps);
    }
    assert(even(h, r, o, fs[j])) by {
        reveal(even);
    }
    assert(world_ok(old, w)) by {
        reveal(unit_at);
    }
    lemma_begun(h, old, w, c);
    assert(fs[j].len() > 0) by {
        reveal(wholes);
        crate::strip::lemma_strip_len(w.ls[j].acts);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_owed_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open ==> owed_by(
            h,
            whole_of(run, units, i)[led_of(run, units, i).0.who[c]],
            run[i].slots[c].q.h3s.conn.ld.now_state(),
        ),
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i + 1).0.who[c], x),
    ensures
        owed_by(h, whole_of(run, units, i + 1)[led_of(run, units, i + 1).0.who[c]], run[i + 1].slots[c].q.h3s.conn.ld.now_state()),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let j = w.who[c];
    lemma_open_step(h, cfg, run, units, i, c, x);
    let (r, m) = (new.slots[c].q.h3s.conn.ld, new.slots[c].addrs);
    let o = old.slots[c].q.h3s.conn.ld.steps.len() as int;
    let (b, xs) = (fs[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
    if u is Transmit && u->Transmit_slot == c {
        lemma_transmit_acts(h, cfg, run, units, i, j);
        assert forall|v: int| 0 <= v < xs.len() implies (#[trigger] xs[v]) is Sent by {
            assert(xs[v] == w2.ls[j].acts[w.ls[j].acts.len() + v]);
        }
        lemma_open_polled(h, cfg, run, units, i, c);
        lemma_owed_woven(h, r, o, b, xs, m);
    } else {
        if u is Transmit {
            lemma_transmit_acts(h, cfg, run, units, i, j);
            lemma_unit_at(h, cfg, run, units, i);
            assert(world_ok(old, w)) by {
                reveal(unit_at);
            }
            lemma_alone(old, w, u->Transmit_slot, c);
        }
        lemma_unit_unsent(h, cfg, run, units, i, j, w.ls[j].acts.len() as int);
        lemma_owed_still(h, r, m, u is Transmit, o, b, xs, m);
    }
}

/// Recovery's steps in a transmit of an open connection.
#[verifier::spinoff_prover]
pub proof fn lemma_open_polled(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        polls_on(run[i + 1].slots[c].q.h3s.conn.ld, run[i].slots[c].q.h3s.conn.ld.steps.len() as int),
        run[i + 1].slots[c].addrs == run[i].slots[c].addrs,
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    lemma_unit_at(h, cfg, run, units, i);
    lemma_same_who(h, old, u, new, led_of(run, units, i).0, led_of(run, units, i + 1).0, c);
    lemma_unit_before(h, old, u, new, led_of(run, units, i).0, led_of(run, units, i + 1).0, c);
    assert(unit_ok(old, u, new) && unit_turn(old, u)) by {
        reveal(unit_at);
    }
    assert(rec_at(old.slots[c].q.h3s.conn, old.last_now)) by {
        reveal(conn_rec);
    }
    assert(sent_ok(old, c, u->Transmit_now, new) && u->Transmit_now == old.last_now);
    lemma_open_polls(old, c, u->Transmit_now, new);
}

/// Only a transmit of its own slot adds a datagram to a life.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_unsent(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        n == (if j < led_of(run, units, i).0.ls.len() { led_of(run, units, i).0.ls[j].acts.len() as int } else { 0 }),
        !(units[i] is Transmit && led_of(run, units, i).0.who[units[i]->Transmit_slot] == j),
    ensures
        forall|v: int|
            0 <= v < led_of(run, units, i + 1).0.ls[j].acts.skip(n).len() ==> !((#[trigger] led_of(run, units, i + 1).0.ls[j].acts.skip(n)[v]) is Sent),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    if units[i] is Transmit {
        lemma_transmit_acts(h, cfg, run, units, i, j);
        assert(w2.ls[j].acts.skip(n) =~= Seq::<Act>::empty());
    } else {
        lemma_led_step(h, cfg, run, units, i);
        assert(acts_as(w2, acts_next(run[i], units[i], run[i + 1], w))) by {
            reveal(led_next);
        }
        lemma_unsent(run[i], units[i], run[i + 1], w, w2, j, n);
    }
}

/// Two slots lead two lives.
pub proof fn lemma_alone(s: SpecServer, w: World, c: ConnId, d: ConnId)
    requires
        world_ok(s, w),
        w.who.contains_key(c) && w.who.contains_key(d),
        c != d,
    ensures
        w.who[c] != w.who[d],
{
}

/// ... and a slot that the unit made owes none.
#[verifier::spinoff_prover]
proof fn lemma_owed_born(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        !led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        owing(run[i + 1].slots[c].q.h3s.conn.ld.now_state().v) == 0,
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    lemma_unit_at(h, cfg, run, units, i);
    lemma_judged_upto(h, cfg, run, units, i);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    let r = new.slots[c].q.h3s.conn.ld;
    assert(ld_ok(r)) by {
        reveal(starts_at);
    }
    let o = lemma_born_ran(h, old, u, new, w, w2, c);
    assert(forall|v: int| 0 <= v < r.steps.len() ==> !((#[trigger] r.steps[v]).act is Pto)) by {
        reveal(paired);
    }
    lemma_owing_on(r, 0, r.steps.len() as int);
}

/// At every view, recovery owes no more probes than the acts of the life let go, whose client stayed at `x`.
#[verifier::spinoff_prover]
pub proof fn lemma_owed_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
    ensures
        owed_by(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c].q.h3s.conn.ld.now_state()),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        let i = k - 1;
        if led_of(run, units, i).0.who.contains_key(c) {
            lemma_open_step(h, cfg, run, units, i, c, x);
            lemma_stay_on(h, cfg, led_of(run, units, k).0.ls, run, units, i, led_of(run, units, i).0.who[c], x);
            lemma_owed_upto(h, cfg, run, units, i, c, x);
            lemma_owed_on(h, cfg, run, units, i, c, x);
        } else {
            lemma_owed_born(h, cfg, run, units, i, c);
        }
    }
}

// =====================================================================================================================
// The clause, of acts
// =====================================================================================================================

/// `act_fits` of every act, after those before it.
#[verifier::opaque]
pub open spec fn all_fits(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Addr, a: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < a.len() ==> act_fits(h, cfg, l, x, a.take(i), #[trigger] a[i])
}

proof fn lemma_fits_push(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Addr, a: Seq<Act>, y: Act)
    requires
        all_fits(h, cfg, l, x, a),
        act_fits(h, cfg, l, x, a, y),
    ensures
        all_fits(h, cfg, l, x, a.push(y)),
{
    reveal(all_fits);
    let b = a.push(y);
    assert forall|i: int| 0 <= i < b.len() implies act_fits(h, cfg, l, x, b.take(i), #[trigger] b[i]) by {
        if i < a.len() {
            assert(b.take(i) =~= a.take(i));
            assert(b[i] == a[i]);
        } else {
            assert(b.take(i) =~= a);
        }
    }
}

proof fn lemma_fits_recs(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Addr, a: Seq<Act>, ys: Seq<Act>)
    requires
        all_fits(h, cfg, l, x, a),
        forall|v: int| 0 <= v < ys.len() ==> is_rec(#[trigger] ys[v]),
    ensures
        all_fits(h, cfg, l, x, a + ys),
        all_fits(h, cfg, l, x, join(a, ys)),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert forall|v: int| 0 <= v < zs.len() implies is_rec(#[trigger] zs[v]) by {
            assert(zs[v] == ys[v]);
        }
        lemma_fits_recs(h, cfg, l, x, a, zs);
        let y = ys[ys.len() - 1];
        assert(is_rec(y));
        assert(act_fits(h, cfg, l, x, a + zs, y)) by {
            reveal(act_fits);
        }
        lemma_fits_push(h, cfg, l, x, a + zs, y);
        assert(a + ys =~= (a + zs).push(y));
    }
}

proof fn lemma_fits_put(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Addr, a: Seq<Act>, y: Act)
    requires
        all_fits(h, cfg, l, x, a),
        act_fits(h, cfg, l, x, a, y),
    ensures
        all_fits(h, cfg, l, x, put(a, y)),
{
    if !is_rec(y) {
        assert(act_fits(h, cfg, l, x, a, moved(a, y))) by {
            reveal(act_fits);
        }
        lemma_fits_push(h, cfg, l, x, a, moved(a, y));
    }
}

/// `xs`, each with recovery's acts at their places.
proof fn lemma_fits_weave(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Addr, r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        all_fits(h, cfg, l, x, b),
        0 <= n <= xs.len(),
        forall|v: int| 0 <= v < xs.len() ==> act_fits(h, cfg, l, x, weave(r, m, tx, o, b, xs, v), #[trigger] xs[v]),
    ensures
        all_fits(h, cfg, l, x, weave(r, m, tx, o, b, xs, n)),
    decreases n,
{
    if n == 0 {
        lemma_steps_rec(r, m, o, stop(r, tx, o, xs, 0));
        lemma_fits_recs(h, cfg, l, x, b, run_acts(r, m, o, stop(r, tx, o, xs, 0)));
    } else {
        lemma_fits_weave(h, cfg, l, x, r, m, tx, o, b, xs, n - 1);
        let a = weave(r, m, tx, o, b, xs, n - 1);
        assert(act_fits(h, cfg, l, x, a, xs[n - 1]));
        lemma_fits_put(h, cfg, l, x, a, xs[n - 1]);
        let (i, j) = (stop(r, tx, o, xs, n - 1), stop(r, tx, o, xs, n));
        lemma_steps_rec(r, m, i, j);
        lemma_fits_recs(h, cfg, l, x, put(a, xs[n - 1]), run_acts(r, m, i, j));
    }
}

proof fn lemma_fits_woven(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Addr, r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>)
    requires
        all_fits(h, cfg, l, x, b),
        forall|v: int| 0 <= v < xs.len() ==> act_fits(h, cfg, l, x, weave(r, m, tx, o, b, xs, v), #[trigger] xs[v]),
    ensures
        all_fits(h, cfg, l, x, woven(r, m, tx, o, b, xs)),
{
    let n = xs.len() as int;
    lemma_fits_weave(h, cfg, l, x, r, m, tx, o, b, xs, n);
    let (i, j) = (stop(r, tx, o, xs, n), r.steps.len() as int);
    lemma_steps_rec(r, m, i, j);
    lemma_fits_recs(h, cfg, l, x, weave(r, m, tx, o, b, xs, n), run_acts(r, m, i, j));
}

proof fn lemma_fits_puts(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Addr, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        all_fits(h, cfg, l, x, b),
        0 <= n <= xs.len(),
        forall|v: int| 0 <= v < xs.len() ==> act_fits(h, cfg, l, x, put_all(b, xs.take(v)), #[trigger] xs[v]),
    ensures
        all_fits(h, cfg, l, x, put_all(b, xs.take(n))),
    decreases n,
{
    if n > 0 {
        lemma_fits_puts(h, cfg, l, x, b, xs, n - 1);
        let zs = xs.take(n);
        assert(zs.drop_last() =~= xs.take(n - 1));
        assert(zs.last() == xs[n - 1]);
        lemma_fits_put(h, cfg, l, x, put_all(b, xs.take(n - 1)), xs[n - 1]);
    }
}

/// Neither a datagram that is no close.
proof fn lemma_fits_light(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Addr, a: Seq<Act>, y: Act)
    requires
        y matches Act::Sent { ps, .. } ==> all_close(ps),
    ensures
        act_fits(h, cfg, l, x, a, y),
{
    reveal(act_fits);
    if let Act::Sent { at, ps, .. } = y {
        crate::hushed::lemma_close_hushed(h, a, ps);
        if weighs_any(h, at as int, ps) {
            let i = choose|i: int| 0 <= i < ps.len() && (#[trigger] pkt_of(ev_now(h[at as int]), ev_peer(h[at as int]), ps[i])).counts;
            assert(ps[i].padding == 0);
            assert(eliciting(ps[i].frames));
            assert(false);
        }
    }
}

// =====================================================================================================================
// One transmit
// =====================================================================================================================

/// Polls reset no path and validate none.
pub proof fn lemma_polls_home(e: LdRun, r: LdRun)
    requires
        homed(e, 0) && unreset(e),
        r.grew(e),
        polls_on(r, e.steps.len() as int),
    ensures
        homed(r, 0) && unreset(r),
{
    let o = e.steps.len() as int;
    assert(forall|v: int| o <= v < r.steps.len() ==> poll_act((#[trigger] r.steps[v]).act)) by {
        reveal(polls_on);
    }
    lemma_homed_on(e, r, 0);
    assert(unreset(r)) by {
        reveal(unreset);
        reveal(LdRun::grew);
        assert forall|v: int| 0 <= v < r.steps.len() implies !((#[trigger] r.steps[v]).act is Reset) by {
            if v < o {
                assert(r.steps.subrange(0, o)[v] == r.steps[v]);
                assert(e.steps[v] == r.steps[v]);
            }
        }
    }
}

/// The key spaces a life gave up are its connection's.
#[verifier::spinoff_prover]
pub proof fn lemma_seen_keys(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, e: LdRun, m: Map<PathId, Addr>, x: Addr)
    requires
        seen_all(h, cfg, l, b, e, m, x),
    ensures
        b.len() > 0 && (b[0] is Opened || b[0] is Refused),
        forall|k: PacketKind| #[trigger] discarded(h, cfg, l, b, k) == given_up(e.now_state(), k),
{
    hide(discarded);
    hide(given_up);
    reveal(seen_all);
    reveal(stands);
}

#[verifier::spinoff_prover]
proof fn lemma_sends_is(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, e: LdRun, r: LdRun, xs: Seq<Act>, m: Map<PathId, Addr>, x: Addr)
    requires
        seen_all(h, cfg, l, b, e, m, x),
        stayed_by(h, b, e, m, x),
        even(h, e, e.steps.len() as int, b),
        windowed(h, b, e.now_state(), x),
        owed_by(h, b, e.now_state()),
        spent_by(h, cfg, l, b, e.now_state()),
        r.grew(e),
        polls_on(r, e.steps.len() as int),
        forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v]) is Sent,
        starts_at(h, r, true, e.steps.len() as int, b, xs, m),
        crate::home_lasting::linked(b, r, e.steps.len() as int),
        all_low(r),
        rooms_between(h, r, e.steps.len() as int, b, xs),
    ensures
        sends_from(h, cfg, l, r, e.steps.len() as int, b, xs, m, x),
        homebody(h, b, x),
{
    hide(discarded);
    hide(given_up);
    let o = e.steps.len() as int;
    assert(r.at(o) == e.now_state() && r.steps.take(o) == e.steps.take(o)) by {
        reveal(LdRun::grew);
        assert(r.steps.take(o) =~= e.steps.take(o));
    }
    assert(even(h, r, o, b)) by {
        reveal(even);
    }
    assert(homed(e, 0) && unreset(e) && one_addr(m, 0, x) && slot_addr(m, 0) == x && homebody(h, b, x)) by {
        reveal(stayed_by);
    }
    lemma_polls_home(e, r);
    lemma_seen_keys(h, cfg, l, b, e, m, x);
    reveal(sends_from);
}

/// The steps from the `o`th on sent CRYPTO alone below 1-RTT, and so did those before.
#[verifier::spinoff_prover]
proof fn lemma_low_on(e: LdRun, r: LdRun)
    requires
        e.steps.len() == 0 || all_low(e),
        r.grew(e),
        forall|t: int| e.steps.len() <= t < r.steps.len() ==> quic::api_spec::ld_held::sends_low((#[trigger] r.steps[t]).act),
    ensures
        all_low(r),
{
    reveal(all_low);
    reveal(LdRun::grew);
    assert forall|t: int| 0 <= t < r.steps.len() implies quic::api_spec::ld_held::sends_low((#[trigger] r.steps[t]).act) by {
        if t < e.steps.len() {
            assert(r.steps.subrange(0, e.steps.len() as int)[t] == e.steps[t]);
        }
    }
}

pub proof fn lemma_polls_low(e: LdRun, r: LdRun)
    requires
        all_low(e),
        r.grew(e),
        polls_on(r, e.steps.len() as int),
    ensures
        all_low(r),
{
    assert forall|t: int| e.steps.len() <= t < r.steps.len() implies quic::api_spec::ld_held::sends_low((#[trigger] r.steps[t]).act) by {
        reveal(polls_on);
        reveal(quic::api_spec::ld_reported::sends_anew);
        assert(quic::api_spec::ld_reported::step_anew(r, t));
    }
    lemma_low_on(e, r);
}

proof fn lemma_unflown(h: Seq<Ev>, xs: Seq<Act>)
    requires
        forall|v: int| 0 <= v < xs.len() ==> !((#[trigger] xs[v]) is Sent),
    ensures
        flights(h, xs).len() == 0,
    decreases xs.len(),
{
    if xs.len() > 0 {
        assert(!(xs[xs.len() - 1] is Sent));
        assert forall|v: int| 0 <= v < xs.drop_last().len() implies !((#[trigger] xs.drop_last()[v]) is Sent) by {
            assert(xs.drop_last()[v] == xs[v]);
        }
        lemma_unflown(h, xs.drop_last());
    }
}

/// A unit that sent no datagram of the life.
#[verifier::spinoff_prover]
proof fn lemma_still_low(h: Seq<Ev>, e: LdRun, r: LdRun, tx: bool, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>)
    requires
        e.steps.len() == 0 || all_low(e),
        r.grew(e),
        starts_at(h, r, tx, e.steps.len() as int, b, xs, m),
        n_sent(r, e.steps.len() as int) == flights(h, b).len(),
        flights(h, xs).len() == 0,
    ensures
        all_low(r),
{
    let (o, n) = (e.steps.len() as int, r.steps.len() as int);
    lemma_starts_flights(h, r, tx, o, b, xs, m, 0);
    assert forall|t: int| o <= t < n implies quic::api_spec::ld_held::sends_low((#[trigger] r.steps[t]).act) by {
        quic::api_spec::ld_fate::lemma_sents_take(r.steps, t);
        quic::api_spec::ld_fate::lemma_sents_grow(r.steps, o, t);
        quic::api_spec::ld_fate::lemma_sents_grow(r.steps, t + 1, n);
    }
    lemma_low_on(e, r);
}

/// At every view, the packets below 1-RTT that recovery's history has are of CRYPTO alone.
#[verifier::spinoff_prover]
proof fn lemma_low_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
    ensures
        all_low(run[k].slots[c].q.h3s.conn.ld),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        let i = k - 1;
        let (w, w2) = (led_of(run, units, i).0, led_of(run, units, k).0);
        if w.who.contains_key(c) {
            let j = w.who[c];
            lemma_open_step(h, cfg, run, units, i, c, x);
            lemma_stay_on(h, cfg, w2.ls, run, units, i, j, x);
            lemma_low_upto(h, cfg, run, units, i, c, x);
            let (e, r) = (run[i].slots[c].q.h3s.conn.ld, run[k].slots[c].q.h3s.conn.ld);
            if units[i] is Transmit && units[i]->Transmit_slot == c {
                lemma_open_polled(h, cfg, run, units, i, c);
                lemma_polls_low(e, r);
            } else {
                if units[i] is Transmit {
                    lemma_transmit_acts(h, cfg, run, units, i, j);
                    lemma_unit_at(h, cfg, run, units, i);
                    assert(world_ok(run[i], w)) by {
                        reveal(unit_at);
                    }
                    lemma_alone(run[i], w, units[i]->Transmit_slot, c);
                }
                let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
                lemma_unit_unsent(h, cfg, run, units, i, j, w.ls[j].acts.len() as int);
                lemma_unflown(h, xs);
                assert(n_sent(r, e.steps.len() as int) == flights(h, whole_of(run, units, i)[j]).len()) by {
                    reveal(even);
                }
                lemma_still_low(h, e, r, units[i] is Transmit, whole_of(run, units, i)[j], xs, run[k].slots[c].addrs);
            }
        } else {
            lemma_low_born(h, cfg, run, units, i, c);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_low_born(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        !led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        all_low(run[i + 1].slots[c].q.h3s.conn.ld),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    lemma_unit_at(h, cfg, run, units, i);
    lemma_judged_upto(h, cfg, run, units, i);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    let r = new.slots[c].q.h3s.conn.ld;
    lemma_unit_new(h, old, u, new, w, w2, c);
    assert(w2.who[c] >= w.ls.len()) by {
        reveal(unit_at);
        assert(new.slots.dom().contains(c));
    }
    let e = LdRun { steps: Seq::empty(), ..r };
    assert(r.grew(e)) by {
        reveal(LdRun::grew);
        assert(r.steps.subrange(0, 0) =~= e.steps);
    }
    let (b, xs) = (Seq::<Act>::empty(), w2.ls[w2.who[c]].acts.skip(0));
    assert(n_sent(r, 0) == 0) by {
        assert(r.steps.take(0) =~= Seq::empty());
        reveal_with_fuel(sents, 1);
    }
    lemma_starts_flights(h, r, u is Transmit, 0, b, xs, new.slots[c].addrs, 0);
    assert(flights(h, b).len() == 0);
    lemma_still_low(h, e, r, u is Transmit, b, xs, new.slots[c].addrs);
}

/// A view of an open connection is where its transmit begins; `r` is its history, gone on by polls.
#[verifier::spinoff_prover]
proof fn lemma_sends_from(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr, r: LdRun, xs: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
        r.grew(run[i].slots[c].q.h3s.conn.ld),
        polls_on(r, run[i].slots[c].q.h3s.conn.ld.steps.len() as int),
        forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v]) is Sent,
        starts_at(h, r, true, run[i].slots[c].q.h3s.conn.ld.steps.len() as int, whole_of(run, units, i)[led_of(run, units, i).0.who[c]], xs, run[i].slots[c].addrs),
        rooms_between(h, r, run[i].slots[c].q.h3s.conn.ld.steps.len() as int, whole_of(run, units, i)[led_of(run, units, i).0.who[c]], xs),
    ensures
        sends_from(h, cfg, ls[led_of(run, units, i).0.who[c]], r, run[i].slots[c].q.h3s.conn.ld.steps.len() as int, whole_of(run, units, i)[led_of(run, units, i).0.who[c]],
            xs, run[i].slots[c].addrs, x),
        homebody(h, whole_of(run, units, i)[led_of(run, units, i).0.who[c]], x),
{
    hide(server_ok_run);
    let j = led_of(run, units, i).0.who[c];
    let (b, e, m) = (whole_of(run, units, i)[j], run[i].slots[c].q.h3s.conn.ld, run[i].slots[c].addrs);
    let o = e.steps.len() as int;
    lemma_seen_all(h, cfg, ls, run, units, i, c, x);
    lemma_view_stayed(h, cfg, ls, run, units, i, c, x);
    lemma_home_window(h, cfg, ls, run, units, i, c, x);
    lemma_owed_upto(h, cfg, run, units, i, c, x);
    lemma_spent_upto(h, cfg, ls, run, units, i, c, x);
    lemma_view_in(h, cfg, run, units, i);
    assert(0 <= j < led_of(run, units, i).0.ls.len());
    crate::home_lasting::lemma_lasting_upto(h, cfg, ls, run, units, i, j, x);
    assert(crate::home_lasting::linked(b, e, o)) by {
        reveal(crate::home_lasting::lasting_slot);
    }
    crate::home_lasting::lemma_linked_on(b, e, r);
    lemma_low_upto(h, cfg, run, units, i, c, x);
    lemma_polls_low(e, r);
    lemma_sends_is(h, cfg, ls[j], b, e, r, xs, m, x);
}

/// Datagrams keep a life at its address, its packets apart.
proof fn lemma_homely_first(h: Seq<Ev>, b: Seq<Act>, xs: Seq<Act>, n: int, x: Addr)
    requires
        homebody(h, b, x),
        apart_all(pkts(h, b + xs)),
        forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v]) is Sent,
        0 <= n <= xs.len(),
    ensures
        homely_acts(h, b + xs.take(n), x),
{
    let f = b + xs.take(n);
    assert(homebody(h, f, x)) by {
        reveal(homebody);
        assert forall|v: int| 0 <= v < f.len() implies home_act(h, #[trigger] f[v], x) by {
            if v >= b.len() {
                assert(f[v] == xs[v - b.len()]);
            } else {
                assert(f[v] == b[v]);
            }
        }
    }
    lemma_pkts_cat(h, f, xs.skip(n));
    assert(f + xs.skip(n) =~= b + xs);
    lemma_apart_first(pkts(h, f), pkts(h, b + xs));
}

/// The acts woven up to one of them are the first of them all.
proof fn lemma_weave_upto(r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int, k: int)
    requires
        0 <= n <= k <= xs.len(),
    ensures
        weave(r, m, tx, o, b, xs, n).is_prefix_of(weave(r, m, tx, o, b, xs, k)),
    decreases k - n,
{
    let a = weave(r, m, tx, o, b, xs, n);
    if n < k {
        lemma_weave_upto(r, m, tx, o, b, xs, n, k - 1);
        let d = weave(r, m, tx, o, b, xs, k - 1);
        let e = weave(r, m, tx, o, b, xs, k);
        assert(d.is_prefix_of(e)) by {
            assert(e.take(d.len() as int) =~= d);
        }
        assert(e.take(a.len() as int) =~= d.take(a.len() as int));
    } else {
        assert(a.take(a.len() as int) =~= a);
    }
}

proof fn lemma_weave_first(r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        0 <= n <= xs.len(),
    ensures
        weave(r, m, tx, o, b, xs, n).is_prefix_of(woven(r, m, tx, o, b, xs)),
{
    lemma_weave_upto(r, m, tx, o, b, xs, n, xs.len() as int);
    let (a, d, g) = (weave(r, m, tx, o, b, xs, n), weave(r, m, tx, o, b, xs, xs.len() as int), woven(r, m, tx, o, b, xs));
    assert(g.take(d.len() as int) =~= d);
    assert(g.take(a.len() as int) =~= d.take(a.len() as int));
}

/// The transmit of a connection that is open after it.
#[verifier::spinoff_prover]
proof fn lemma_fits_open(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i).0.who[c], x),
        all_fits(h, cfg, ls[led_of(run, units, i).0.who[c]], x, whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
    ensures
        all_fits(h, cfg, ls[led_of(run, units, i).0.who[c]], x, whole_of(run, units, i + 1)[led_of(run, units, i).0.who[c]]),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let j = w.who[c];
    lemma_view_in(h, cfg, run, units, i);
    assert(0 <= j < w.ls.len());
    lemma_transmit_acts(h, cfg, run, units, i, j);
    lemma_unit_at(h, cfg, run, units, i);
    lemma_view_back(h, cfg, ls, run, units, i, c, x);
    lemma_view_stayed(h, cfg, ls, run, units, i + 1, c, x);
    lemma_open_step(h, cfg, run, units, i, c, x);
    let (r, m) = (new.slots[c].q.h3s.conn.ld, new.slots[c].addrs);
    let o = old.slots[c].q.h3s.conn.ld.steps.len() as int;
    let (b, xs) = (fs[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
    assert forall|v: int| 0 <= v < xs.len() implies (#[trigger] xs[v]) is Sent by {
        assert(xs[v] == w2.ls[j].acts[w.ls[j].acts.len() + v]);
    }
    lemma_open_polled(h, cfg, run, units, i, c);
    assert(m == old.slots[c].addrs);
    crate::rooms::lemma_open_rooms(h, cfg, run, units, i, c);
    lemma_sends_from(h, cfg, ls, run, units, i, c, x, r, xs);
    let g = woven(r, m, true, o, b, xs);
    assert forall|v: int| 0 <= v < xs.len() implies act_fits(h, cfg, ls[j], x, weave(r, m, true, o, b, xs, v), #[trigger] xs[v]) by {
        let f = weave(r, m, true, o, b, xs, v);
        lemma_weave_first(r, m, true, o, b, xs, v);
        assert(f + g.skip(f.len() as int) =~= g) by {
            assert(g.take(f.len() as int) == f);
        }
        lemma_stayed_first(h, f, g.skip(f.len() as int), g, r, m, x);
        assert(homely_acts(h, f, x)) by {
            reveal(stayed_by);
        }
        lemma_fits_act(h, cfg, ls[j], r, o, b, xs, m, x, v, f);
    }
    lemma_fits_woven(h, cfg, ls[j], x, r, m, true, o, b, xs);
}

/// ... and of one that is not.
#[verifier::spinoff_prover]
proof fn lemma_fits_last(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        !(run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        stayed(h, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
        all_fits(h, cfg, ls[led_of(run, units, i).0.who[c]], x, whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            apart_all(pkts(h, put_all(whole_of(run, units, i)[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int))))
        }),
        0 <= led_of(run, units, i).0.who[c] < ls.len(),
        ls[led_of(run, units, i).0.who[c]].acts == whole_of(run, units, units.len() as int)[led_of(run, units, i).0.who[c]],
        data_cut(h, run, units, ls[led_of(run, units, i).0.who[c]], led_of(run, units, i).0.who[c]),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            all_fits(h, cfg, ls[j], x, put_all(whole_of(run, units, i)[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int)))
        }),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let (a, a2, b, l) = (w.ls[j].acts, w2.ls[j].acts, whole_of(run, units, i)[j], ls[j]);
    let m = a.len() as int;
    let xs = a2.skip(m);
    let y = lemma_transmit_ends(h, cfg, run, units, i, c);
    lemma_transmit_acts(h, cfg, run, units, i, j);
    assert forall|v: int| 0 <= v < xs.len() implies (#[trigger] xs[v]) is Sent by {
        assert(xs[v] == a2[m + v]);
    }
    lemma_put_all_sent(b, xs);
    assert forall|v: int| 0 <= v < xs.len() implies act_fits(h, cfg, l, x, put_all(b, xs.take(v)), #[trigger] xs[v]) by {
        let f = put_all(b, xs.take(v));
        if m + v < y.n {
            lemma_fits_before(h, cfg, ls, run, units, i, c, x, y, v);
        } else {
            assert(xs[v]->Sent_ps == a2[m + v]->Sent_ps && all_close(xs[v]->Sent_ps)) by {
                reveal(closes_from);
                assert(a2[m + v] == xs[v]);
            }
            lemma_fits_light(h, cfg, l, x, f, xs[v]);
        }
    }
    lemma_fits_puts(h, cfg, l, x, b, xs, xs.len() as int);
    assert(xs.take(xs.len() as int) =~= xs);
}

/// A datagram before the connection ended.
#[verifier::spinoff_prover]
proof fn lemma_fits_before(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr, y: Rec, v: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Transmit,
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (j, e) = (w.who[c], run[i].slots[c].q.h3s.conn);
            let (m, a) = (w.ls[j].acts.len() as int, w2.ls[j].acts);
            &&& 0 <= j < w.ls.len() && w.ls[j].acts.is_prefix_of(a)
            &&& 0 <= v && m + v < y.n <= a.len() && ld_ok(y.r) && y.r.grew(e.ld) && tied(sents(y.r.steps), flights(run[i + 1].hist, a.take(y.n)), y.addrs)
            &&& y.addrs == run[i].slots[c].addrs && polls_on(y.r, e.ld.steps.len() as int)
            &&& apart_all(pkts(h, put_all(whole_of(run, units, i)[j], a.skip(m))))
            &&& !(run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open)
            &&& ({
                let chain = chain_of(run[i], c, units[i]->Transmit_now, run[i + 1]).0;
                y.r == chain[y.n - m].h3s.conn.ld && crate::rooms::ran(chain, y.n - m) && y.n - m <= run[i + 1].hist.len() - run[i].hist.len()
            })
        }),
        0 <= led_of(run, units, i).0.who[c] < ls.len(),
        ls[led_of(run, units, i).0.who[c]].acts == whole_of(run, units, units.len() as int)[led_of(run, units, i).0.who[c]],
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        data_cut(h, run, units, ls[led_of(run, units, i).0.who[c]], led_of(run, units, i).0.who[c]),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
            act_fits(h, cfg, ls[j], x, put_all(whole_of(run, units, i)[j], xs.take(v)), xs[v])
        }),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let (a, a2, b, l) = (w.ls[j].acts, w2.ls[j].acts, whole_of(run, units, i)[j], ls[j]);
    let m = a.len() as int;
    let xs = a2.skip(m);
    let zs = xs.take(y.n - m);
    let o = run[i].slots[c].q.h3s.conn.ld.steps.len() as int;
    lemma_transmit_acts(h, cfg, run, units, i, j);
    assert forall|v: int| 0 <= v < xs.len() implies (#[trigger] xs[v]) is Sent by {
        assert(xs[v] == a2[m + v]);
    }
    assert forall|v: int| 0 <= v < zs.len() implies (#[trigger] zs[v]) is Sent by {
        assert(zs[v] == xs[v]);
    }
    lemma_ends_start(h, cfg, run, units, i, c, y);
    lemma_put_all_sent(b, xs);
    let k = y.n - m;
    crate::rooms::lemma_unit_rooms(h, cfg, run, units, i, c, y.r, k);
    assert(rooms_between(h, y.r, o, b, zs));
    lemma_sends_from(h, cfg, ls, run, units, i, c, x, y.r, zs);
    lemma_homely_first(h, b, xs, v, x);
    assert(zs.take(v) =~= xs.take(v));
    assert forall|q: int| 0 <= q < xs.take(v).len() implies (#[trigger] xs.take(v)[q]) is Sent by {
        assert(xs.take(v)[q] == xs[q]);
    }
    lemma_put_all_sent(b, xs.take(v));
    lemma_last_send(h, cfg, run, units, l, i, c, v);
    if takes_reserve(xs[v]->Sent_ps) {
        assert(cut_at(run, units, i, c)) by {
            reveal(sent_data);
            let ys = chain_acts(run[i], c, units[i]->Transmit_now, run[i + 1]);
            assert(takes_reserve(ys[v]->Sent_ps));
        }
        assert(ran_out(h, l)) by {
            reveal(data_cut);
        }
    }
    lemma_fits_act(h, cfg, l, y.r, o, b, zs, y.addrs, x, v, b + xs.take(v));
}

/// A datagram of a transmit that ends its connection is at the last time the life sends anything but CONNECTION_CLOSE.
#[verifier::spinoff_prover]
proof fn lemma_last_send(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, l: Life, i: int, c: ConnId, v: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        led_of(run, units, i).0.who.contains_key(c),
        0 <= led_of(run, units, i).0.who[c] < led_of(run, units, i).0.ls.len(),
        l.acts == whole_of(run, units, units.len() as int)[led_of(run, units, i).0.who[c]],
        !(run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        0 <= v < run[i + 1].hist.len() - run[i].hist.len(),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
            &&& xs[v] is Sent && no_later_send(h, l, xs[v]->Sent_at as int)
            &&& xs == chain_acts(run[i], c, units[i]->Transmit_now, run[i + 1])
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, n) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, units.len() as int);
    let j = w.who[c];
    let (a, a2) = (w.ls[j].acts, w2.ls[j].acts);
    let now = u->Transmit_now;
    let n0 = old.hist.len() as int;
    lemma_unit_at(h, cfg, run, units, i);
    assert(world_ok(old, w) && unit_ok(old, u, new) && unit_turn(old, u) && old.hist.is_prefix_of(new.hist)) by {
        reveal(unit_at);
    }
    lemma_transmit_acts(h, cfg, run, units, i, j);
    crate::rooms::lemma_unit_sent_acts(h, cfg, run, units, i, c);
    let xs = a2.skip(a.len() as int);
    let k = new.hist.len() - n0;
    assert(xs =~= sent_acts(n0, old.slots[c].q, new.slots[c].q, k, crate::sealed::unit_gens(old, c, now, new)));
    let at = n0 + v;
    assert(xs[v] is Sent && xs[v]->Sent_at == at);
    lemma_view_in(h, cfg, run, units, i + 1);
    lemma_unit_times(h, cfg, run, units, i, c);
    assert forall|q: int| 0 <= q < a2.len() - a.len() implies (#[trigger] a2[a.len() + q] matches Act::Sent { at, .. } && at == n0 + q) && ev_now(h[n0 + q]) == now by {
        assert(a2[a.len() + q] == xs[q]);
    }
    let w3 = led_of(run, units, n).0;
    let ls0 = w3.ls;
    assert(lives_are(run, units, ls0)) by {
        reveal(lives_are);
    }
    lemma_same_who(h, old, u, new, w, w2, c);
    crate::over::lemma_over(h, cfg, run, units, ls0, i + 1, c, j);
    lemma_wholes_upto(h, cfg, run, units, n, n);
    assert(strip(l.acts) == strip(ls0[j].acts)) by {
        reveal(wholes);
    }
    crate::received::lemma_lives_then(h, cfg, run, units, ls0, i + 1, j);
    lemma_owned_in(old, w, j);
    assert(a2.take(a.len() as int) =~= a);
    assert(h.take(n0) =~= old.hist) by {
        lemma_view_in(h, cfg, run, units, i);
    }
    lemma_later_sends(h, l, ls0[j], a, a2, n0, now, v);
}

/// The sends of a transmit unit are at its one time.
#[verifier::spinoff_prover]
proof fn lemma_unit_times(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
    ensures
        forall|q: int| 0 <= q < run[i + 1].hist.len() - run[i].hist.len() ==> #[trigger] ev_now(h[run[i].hist.len() + q]) == units[i]->Transmit_now,
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let now = u->Transmit_now;
    let n0 = old.hist.len() as int;
    lemma_unit_at(h, cfg, run, units, i);
    assert(unit_ok(old, u, new) && unit_turn(old, u)) by {
        reveal(unit_at);
    }
    lemma_view_in(h, cfg, run, units, i + 1);
    assert(sent_ok(old, c, now, new));
    let (chain0, paths0) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    let x0 = (chain0, paths0);
    assert(sends_chain(old, c, now, new, x0.0, x0.1));
    let (chain, paths) = chain_of(old, c, now, new);
    assert forall|q: int| 0 <= q < new.hist.len() - n0 implies #[trigger] ev_now(h[n0 + q]) == now by {
        assert(sent_at(new.hist, n0, old.slots[c], now, paths, chain, q));
        assert(h[n0 + q] == new.hist[n0 + q]);
    }
}

/// `v` is a datagram of the unit that sent from event `n0` on at `now`, after the acts `a`; `a2` has it, and `full`, the life at the end,
/// sends only closes after `a2`.
#[verifier::spinoff_prover]
proof fn lemma_later_sends(h: Seq<Ev>, l: Life, full: Life, a: Seq<Act>, a2: Seq<Act>, n0: int, now: u64, v: int)
    requires
        strip(l.acts) == strip(full.acts),
        a.len() <= a2.len() <= full.acts.len(),
        a2.take(a.len() as int) == a,
        full.acts.take(a2.len() as int) == a2,
        acts_in(h.take(n0), a),
        0 <= n0 <= h.len(),
        0 <= v,
        forall|q: int| 0 <= q < a2.len() - a.len() ==> (#[trigger] a2[a.len() + q] matches Act::Sent { at, .. } && at == n0 + q) && ev_now(h[n0 + q]) == now,
        v < a2.len() - a.len(),
        over_since(full, a2.len() as int),
    ensures
        no_later_send(h, l, n0 + v),
{
    let at = n0 + v;
    assert(ev_now(h[n0 + v]) == now) by {
        let _ = a2[a.len() + v];
    }
    assert forall|q: int| 0 <= q < l.acts.len() implies ((#[trigger] l.acts[q]) matches Act::Sent { at: b, ps, .. } ==> (at < b && ev_now(h[b as int])
        != ev_now(h[at]) ==> only_closes(ps))) by {
        if let Act::Sent { at: b, ps, .. } = l.acts[q] {
            if at < b && ev_now(h[b as int]) != ev_now(h[at]) {
                let t = crate::blind_rest::lemma_act_in(l.acts, full.acts, q);
                assert(full.acts[t] == l.acts[q]);
                if t < a.len() {
                    assert(full.acts.take(a2.len() as int)[t] == a2[t]);
                    assert(a2.take(a.len() as int)[t] == a2[t]);
                    assert(takes(a[t], b as int));
                    assert(false);
                } else if t < a2.len() {
                    let z = t - a.len();
                    assert(full.acts.take(a2.len() as int)[t] == a2[t]);
                    assert(a2[a.len() + z] == full.acts[t]);
                    assert(false);
                } else {
                    reveal(over_since);
                }
            }
        }
    }
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// A unit that is no transmit of the life's own slot.
#[verifier::spinoff_prover]
proof fn lemma_fits_other(h: Seq<Ev>, cfg: SpecConfig, l: Life, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr, b: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        !(units[i] is Transmit && led_of(run, units, i).0.who[units[i]->Transmit_slot] == j),
        b == (if j < led_of(run, units, i).0.ls.len() { whole_of(run, units, i)[j] } else { Seq::empty() }),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        all_fits(h, cfg, l, x, b),
    ensures
        all_fits(h, cfg, l, x, whole_of(run, units, i + 1)[j]),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let n = if j < w.ls.len() { w.ls[j].acts.len() as int } else { 0 };
    let xs = w2.ls[j].acts.skip(n);
    lemma_unit_unsent(h, cfg, run, units, i, j, n);
    assert forall|v: int, f: Seq<Act>| 0 <= v < xs.len() implies #[trigger] act_fits(h, cfg, l, x, f, xs[v]) by {
        lemma_fits_light(h, cfg, l, x, f, xs[v]);
    }
    if led(w2, j) && new.slots[leader(w2, j)].q.h3s.conn.v_phase_spec() is Open {
        let c = leader(w2, j);
        lemma_unit_at(h, cfg, run, units, i);
        lemma_next_woven(h, old, u, new, w, w2, whole_of(run, units, i), c, x);
        let o = if old.slots.contains_key(c) { old.slots[c].q.h3s.conn.ld.steps.len() as int } else { 0 };
        lemma_fits_woven(h, cfg, l, x, new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, u is Transmit, o, b, xs);
    } else {
        assert(!crate::judged_run::ends_here(old, u, new, w2, j)) by {
            if crate::judged_run::ends_here(old, u, new, w2, j) {
                lemma_transmit_acts(h, cfg, run, units, i, j);
                assert(w2.who[leader(w2, j)] == j);
            }
        }
        lemma_unit_at(h, cfg, run, units, i);
        crate::judged_run::lemma_put_shape(old, u, new, w, w2, whole_of(run, units, i), j);
        lemma_fits_puts(h, cfg, l, x, b, xs, xs.len() as int);
        assert(xs.take(xs.len() as int) =~= xs);
    }
}

/// The transmit of its own slot, the connection not open after it.
#[verifier::spinoff_prover]
proof fn lemma_fits_shut(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i).0, ls),
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        0 <= led_of(run, units, i).0.who[c] < led_of(run, units, i).0.ls.len() == led_of(run, units, i + 1).0.ls.len(),
        !(run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        stayed(h, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i).0.who[c], x),
        all_fits(h, cfg, ls[led_of(run, units, i).0.who[c]], x, whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
    ensures
        all_fits(h, cfg, ls[led_of(run, units, i).0.who[c]], x, whole_of(run, units, i + 1)[led_of(run, units, i).0.who[c]]),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let (b, l, m) = (whole_of(run, units, i)[j], ls[j], w.ls[j].acts.len() as int);
    let xs = w2.ls[j].acts.skip(m);
    if old.slots[c].q.h3s.conn.v_phase_spec() is Open {
        let y = crate::ending_home::lemma_ending_split(h, cfg, run, units, i, c);
        if y.n <= m {
            assert forall|v: int| 0 <= v < xs.len() implies act_fits(h, cfg, l, x, put_all(b, xs.take(v)), #[trigger] xs[v]) by {
                assert(crate::home_end::quit_act(xs[v]));
                lemma_fits_light(h, cfg, l, x, put_all(b, xs.take(v)), xs[v]);
            }
            lemma_fits_puts(h, cfg, l, x, b, xs, xs.len() as int);
            assert(xs.take(xs.len() as int) =~= xs);
        } else {
            let k = y.n - m;
            let (zs, us) = (xs.take(k), xs.skip(k));
            let g = woven(y.r, y.addrs, true, old.slots[c].q.h3s.conn.ld.steps.len() as int, b, zs);
            lemma_fits_ended(h, cfg, ls, run, units, i, c, x, y);
            assert forall|v: int| 0 <= v < us.len() implies act_fits(h, cfg, l, x, put_all(g, us.take(v)), #[trigger] us[v]) by {
                assert(us[v] == xs[k + v]);
                assert(crate::home_end::quit_act(xs[k + v]));
                lemma_fits_light(h, cfg, l, x, put_all(g, us.take(v)), us[v]);
            }
            lemma_fits_puts(h, cfg, l, x, g, us, us.len() as int);
            assert(us.take(us.len() as int) =~= us);
        }
    } else {
        let y = lemma_transmit_ends(h, cfg, run, units, i, c);
        assert(y.n <= m);
        lemma_transmit_acts(h, cfg, run, units, i, j);
        assert(!crate::judged_run::ends_here(old, u, new, w2, j)) by {
            if crate::judged_run::ends_here(old, u, new, w2, j) {
                lemma_leads(old, u, new, w, w2, h, c);
                reveal(crate::woven::ending_unit);
            }
        }
        lemma_unit_at(h, cfg, run, units, i);
        lemma_leads(old, u, new, w, w2, h, c);
        crate::judged_run::lemma_put_shape(old, u, new, w, w2, whole_of(run, units, i), j);
        assert forall|v: int| 0 <= v < xs.len() implies act_fits(h, cfg, l, x, put_all(b, xs.take(v)), #[trigger] xs[v]) by {
            assert(xs[v] == w2.ls[j].acts[m + v]);
            assert(xs[v] is Sent && all_close(xs[v]->Sent_ps)) by {
                reveal(closes_from);
            }
            lemma_fits_light(h, cfg, l, x, put_all(b, xs.take(v)), xs[v]);
        }
        lemma_fits_puts(h, cfg, l, x, b, xs, xs.len() as int);
        assert(xs.take(xs.len() as int) =~= xs);
    }
}

/// ... up to its last open datagram: each was let out by the history it wrote.
#[verifier::spinoff_prover]
proof fn lemma_fits_ended(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr, y: Rec)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i).0, ls),
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i).0.who[c], x),
        all_fits(h, cfg, ls[led_of(run, units, i).0.who[c]], x, whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (j, e) = (w.who[c], run[i].slots[c].q.h3s.conn);
            let (m, a, b) = (w.ls[j].acts.len() as int, w2.ls[j].acts, whole_of(run, units, i)[j]);
            let chain = chain_of(run[i], c, units[i]->Transmit_now, run[i + 1]).0;
            &&& 0 <= j < w.ls.len() && w.ls[j].acts.is_prefix_of(a)
            &&& forall|v: int| 0 <= v < a.skip(m).len() ==> (#[trigger] a.skip(m)[v]) is Sent
            &&& m < y.n <= a.len() && y.addrs == run[i].slots[c].addrs && ld_ok(y.r) && y.r.grew(e.ld) && tied(sents(y.r.steps), flights(run[i + 1].hist, a.take(y.n)), y.addrs)
            &&& polls_on(y.r, e.ld.steps.len() as int)
            &&& y.r == chain[y.n - m].h3s.conn.ld && crate::rooms::ran(chain, y.n - m) && y.n - m <= run[i + 1].hist.len() - run[i].hist.len()
            &&& whole_of(run, units, i + 1)[j] == put_all(woven(y.r, y.addrs, true, e.ld.steps.len() as int, b, a.skip(m).take(y.n - m)), a.skip(m).skip(y.n - m))
        }),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            let (m, b) = (w.ls[j].acts.len() as int, whole_of(run, units, i)[j]);
            let zs = w2.ls[j].acts.skip(m).take(y.n - m);
            all_fits(h, cfg, ls[j], x, woven(y.r, y.addrs, true, run[i].slots[c].q.h3s.conn.ld.steps.len() as int, b, zs))
        }),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let (l, b, m) = (ls[j], whole_of(run, units, i)[j], w.ls[j].acts.len() as int);
    let (r, addrs) = (y.r, y.addrs);
    let o = run[i].slots[c].q.h3s.conn.ld.steps.len() as int;
    let xs = w2.ls[j].acts.skip(m);
    let k = y.n - m;
    let zs = xs.take(k);
    let g = woven(r, addrs, true, o, b, zs);
    assert forall|v: int| 0 <= v < zs.len() implies (#[trigger] zs[v]) is Sent by {
        assert(zs[v] == xs[v]);
    }
    crate::ending_home::lemma_ending_stays(h, cfg, ls, run, units, i, c, x, y);
    lemma_ends_start(h, cfg, run, units, i, c, y);
    crate::rooms::lemma_unit_rooms(h, cfg, run, units, i, c, r, k);
    assert(rooms_between(h, r, o, b, zs));
    lemma_sends_from(h, cfg, ls, run, units, i, c, x, r, zs);
    assert forall|v: int| 0 <= v < zs.len() implies act_fits(h, cfg, l, x, weave(r, addrs, true, o, b, zs, v), #[trigger] zs[v]) by {
        let f = weave(r, addrs, true, o, b, zs, v);
        lemma_weave_first(r, addrs, true, o, b, zs, v);
        assert(f + g.skip(f.len() as int) =~= g) by {
            assert(g.take(f.len() as int) == f);
        }
        lemma_stayed_first(h, f, g.skip(f.len() as int), g, r, addrs, x);
        assert(homely_acts(h, f, x)) by {
            reveal(stayed_by);
        }
        lemma_fits_act(h, cfg, l, r, o, b, zs, addrs, x, v, f);
    }
    lemma_fits_woven(h, cfg, l, x, r, addrs, true, o, b, zs);
}

/// The clause at every view, of the lives as they came to be.
#[verifier::spinoff_prover]
proof fn lemma_fits_upto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        0 <= j < led_of(run, units, k).0.ls.len(),
        stayed(h, led_of(run, units, k).0, j, x),
        0 <= j < ls.len(),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        data_cut(h, run, units, ls[j], j),
    ensures
        all_fits(h, cfg, ls[j], x, whole_of(run, units, k)[j]),
    decreases k,
{
    hide(server_ok_run);
    if k == 0 {
        lemma_led_none(run, units);
    } else {
        let i = k - 1;
        let (u, w, w2) = (units[i], led_of(run, units, i).0, led_of(run, units, k).0);
        let b = if j < w.ls.len() { whole_of(run, units, i)[j] } else { Seq::empty() };
        if j < w.ls.len() {
            lemma_stay_on(h, cfg, ls, run, units, i, j, x);
            lemma_fits_upto(h, cfg, ls, run, units, i, j, x);
        } else {
            reveal(all_fits);
        }
        if u is Transmit && w.who[u->Transmit_slot] == j {
            let c = u->Transmit_slot;
            lemma_transmit_acts(h, cfg, run, units, i, j);
            if run[k].slots[c].q.h3s.conn.v_phase_spec() is Open {
                lemma_fits_open(h, cfg, ls, run, units, i, c, x);
            } else {
                lemma_fits_shut(h, cfg, ls, run, units, i, c, x);
            }
        } else {
            lemma_fits_other(h, cfg, ls[j], run, units, i, j, x, b);
        }
    }
}

/// A life that stayed had stayed one unit before.
#[verifier::spinoff_prover]
pub proof fn lemma_stay_on(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= j < led_of(run, units, i).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
    ensures
        tps_as(led_of(run, units, i).0, ls),
        stayed(h, led_of(run, units, i).0, j, x),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    lemma_led_step(h, cfg, run, units, i);
    assert(acts_as(w2, acts_next(run[i], units[i], run[i + 1], w))) by {
        reveal(led_next);
    }
    lemma_stayed_back(h, run[i], units[i], run[i + 1], w, w2, j, x);
    assert forall|v: int| 0 <= v < w.ls.len() implies (#[trigger] w.ls[v]).tp == ls[v].tp by {
        assert(life_grows(w.ls[v], w2.ls[v]));
    }
}

proof fn lemma_led_none(run: Seq<SpecServer>, units: Seq<Unit>)
    ensures
        led_of(run, units, 0).0.ls.len() == 0,
{
}

/// The clause of the whole lives at the end of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_fits_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        same_lives(ls, whole(run, units, ls)),
        accounts_woven(h, cfg, ls),
        accounts_woven(h, cfg, whole(run, units, ls)),
        0 <= j < ls.len(),
        one_address(h, whole(run, units, ls)[j], x),
    ensures
        all_fits(h, cfg, whole(run, units, ls)[j], x, whole(run, units, ls)[j].acts),
{
    let (ms, n) = (whole(run, units, ls), units.len() as int);
    lemma_stayed_end(h, cfg, run, units, ls, j, x);
    assert(led_of(run, units, n).0.ls == ls) by {
        reveal(lives_are);
    }
    assert(tps_as(led_of(run, units, n).0, ms));
    assert(ms[j].acts == whole_of(run, units, n)[j]);
    assert(run_told(h, cfg, run, units, ls)) by {
        reveal(run_told);
    }
    assert(same_life(ls[j], ms[j])) by {
        reveal(same_lives);
    }
    assert(life_timed(h, ls[j]) && life_timed(h, ms[j])) by {
        reveal(accounts_woven);
    }
    crate::ran_out::lemma_data_cut(h, cfg, run, units, ls, ms[j], j);
    lemma_fits_upto(h, cfg, ms, run, units, n, j, x);
}

} // verus!
