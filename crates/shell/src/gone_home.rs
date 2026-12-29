//! The grounds of a connection that had one address, for `master::gone_ok`: `end_told` less `told_retire`. quic has us retire the last
//! connection ID and say no word only when that ID is taken by another path (`conn_stranded`), and a connection to one address has one
//! path. The lemmas that give a ground (gone_told.rs, over_why.rs, blind_gone.rs) say which of these it is.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::theorem::*;
use crate::lives::*;
use crate::master::*;
use crate::exact::*;
use crate::gone::stays;
use crate::gone_told::{lemma_born_own, lemma_gone_how_said, lemma_heard_own, lemma_who_back, run_told, shut_said, timed_slot};
use crate::master::moved_about;
use crate::gone_lift::lift_from;
use crate::home_rtt::{lemma_stayed_back, stayed};
use crate::home_unit::acts_as;
#[cfg(verus_keep_ghost)]
use crate::home_tally::lemma_hist_in;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_paths::{conn_paths, lemma_conn_paths};
#[cfg(verus_keep_ghost)]
use quic::conn::conn_two_paths;
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
use quic::route::{ConnId, SpecRoute};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::numbered::spent_count;
use quic::payload::PacketKind;

verus! {

/// `end_told`, but the client's asking us to retire connection IDs.
pub open spec fn end_told_home(h: Seq<Ev>, a: Seq<Act>, at: int) -> bool {
    ||| closed_by_us(h, a) is Some
    ||| last_close(frames_in(h, a)) is Some
    ||| token_came(h, a, at)
    ||| exists|k: PacketKind| #[trigger] count_of(pkts(h, a), k) >= spent_count(k)
    ||| asked_path(h, a)
}

/// `gone_else_said`, the same.
pub open spec fn gone_else_home(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int) -> bool {
    end_told_home(h, a, at) || unproved(a) && shut_said(h, cfg, l, a)
}

/// It asks no more than the grounds it narrows.
pub proof fn lemma_home_told(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int)
    requires
        gone_else_home(h, cfg, l, a, at),
    ensures
        crate::gone_told::gone_else_said(h, cfg, l, a, at),
{
    reveal(end_told);
}

/// What it refuses: a life that was only told to retire IDs.
pub proof fn lemma_home_rejects(h: Seq<Ev>, a: Seq<Act>, at: int)
    requires
        told_retire(a),
        closed_by_us(h, a) is None,
        last_close(frames_in(h, a)) is None,
        !token_came(h, a, at),
        forall|k: PacketKind| #[trigger] count_of(pkts(h, a), k) < spent_count(k),
        !asked_path(h, a),
    ensures
        end_told(h, a, at),
        !end_told_home(h, a, at),
{
    reveal(end_told);
}

// =====================================================================================================================
// One path
// =====================================================================================================================

/// A unit leaves a slot's addresses, unless a datagram was delivered to it.
#[verifier::spinoff_prover]
proof fn lemma_addrs_unit(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
    ensures
        new.slots[c].addrs == old.slots[c].addrs || (u matches Unit::Datagram { d, from, now, rnd } && route_spec(old.route, d)
            == SpecRoute::Existing(c) && delivered(old, c, d, from, now, rnd, new)),
{
}

/// Every address of slot `s` is `x`.
pub open spec fn all_at(s: SpecSlot, x: Addr) -> bool {
    forall|p: PathId| #[trigger] s.addrs.contains_key(p) ==> s.addrs[p] == x
}

/// The slot a unit makes, its life one that stayed at `x`.
#[verifier::spinoff_prover]
proof fn lemma_addrs_born(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, x: Addr)
    requires
        unit_ok(old, u, new),
        !old.slots.contains_key(c) && new.slots.contains_key(c),
        acts_as(w2, acts_next(old, u, new, w)),
        stayed(h, w2, w2.who[c], x),
        new.hist.is_prefix_of(h),
    ensures
        all_at(new.slots[c], x),
{
    hide(unit_ok);
    lemma_born_own(old, u, new, w, c);
    reveal(stayed);
    let n = old.hist.len() as int;
    assert(w2.owner.contains_key(n) && w2.owner[n] == w2.who[c]);
    assert(h.take(new.hist.len() as int)[n] == new.hist[n]);
}

/// One that was there: it gets an address only from a datagram delivered to it, which is its life's.
#[verifier::spinoff_prover]
proof fn lemma_addrs_kept(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, x: Addr)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        acts_as(w2, acts_next(old, u, new, w)),
        w.who.contains_key(c) && w2.who[c] == w.who[c],
        stayed(h, w2, w2.who[c], x),
        new.hist.is_prefix_of(h),
        all_at(old.slots[c], x),
    ensures
        all_at(new.slots[c], x),
{
    lemma_addrs_unit(old, u, new, c);
    if new.slots[c].addrs != old.slots[c].addrs {
        lemma_heard_own(old, u, new, w, c);
        reveal(stayed);
        let n = old.hist.len() as int;
        assert(w2.owner.contains_key(n) && w2.owner[n] == w2.who[c]);
        assert(h.take(new.hist.len() as int)[n] == new.hist[n]);
        let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
        assert(from == x);
        let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
            path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
        assert forall|p: PathId| #[trigger] new.slots[c].addrs.contains_key(p) implies new.slots[c].addrs[p] == x by {
            if p != path {
                assert(old.slots[c].addrs.contains_key(p));
            }
        }
    }
}

/// A slot of a life that stayed at `x` has no other address: each is one that a datagram delivered to it came from.
#[verifier::spinoff_prover]
pub proof fn lemma_addrs_home(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        run_ok(h, cfg, run, units),
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
    ensures
        all_at(run[k].slots[c], x),
    decreases k,
{
    if k == 0 {
        lemma_none_first(h, cfg, run, units, c);
    } else if !run[k - 1].slots.contains_key(c) {
        lemma_addrs_first(h, cfg, run, units, k - 1, c, x);
    } else {
        lemma_who_kept(h, cfg, run, units, k - 1, c);
        lemma_addrs_back(h, cfg, run, units, k - 1, led_of(run, units, k).0.who[c], x);
        lemma_addrs_home(h, cfg, run, units, k - 1, c, x);
        lemma_addrs_on(h, cfg, run, units, k - 1, c, x);
    }
}

proof fn lemma_none_first(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
    ensures
        !run[0].slots.contains_key(c),
{
    assert(run[0].slots =~= Map::empty());
}

/// The unit that makes the slot.
#[verifier::spinoff_prover]
proof fn lemma_addrs_first(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        !run[i].slots.contains_key(c) && run[i + 1].slots.contains_key(c),
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i + 1).0.who[c], x),
    ensures
        all_at(run[i + 1].slots[c], x),
{
    lemma_addrs_step(h, cfg, run, units, i);
    lemma_addrs_born(h, run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0, c, x);
}

/// A unit that keeps it: its life is the same one.
#[verifier::spinoff_prover]
proof fn lemma_who_kept(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c) && run[i + 1].slots.contains_key(c),
    ensures
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who[c] == led_of(run, units, i).0.who[c],
        0 <= led_of(run, units, i).0.who[c] < led_of(run, units, i).0.ls.len(),
{
    assert(stays(run, c, i, i + 1));
    lemma_who_back(h, cfg, run, units, i, i + 1, c);
}

/// ... which had stayed.
#[verifier::spinoff_prover]
proof fn lemma_addrs_back(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
    ensures
        stayed(h, led_of(run, units, i).0, j, x),
{
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    lemma_addrs_step(h, cfg, run, units, i);
    lemma_stayed_back(h, run[i], units[i], run[i + 1], w, w2, j, x);
}

/// ... and it has no address but `x` after it.
#[verifier::spinoff_prover]
proof fn lemma_addrs_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c) && run[i + 1].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who[c] == led_of(run, units, i).0.who[c],
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i + 1).0.who[c], x),
        all_at(run[i].slots[c], x),
    ensures
        all_at(run[i + 1].slots[c], x),
{
    lemma_addrs_step(h, cfg, run, units, i);
    lemma_addrs_kept(h, run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0, c, x);
}

/// What the three ask of a unit.
#[verifier::spinoff_prover]
proof fn lemma_addrs_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            &&& unit_ok(run[i], units[i], run[i + 1])
            &&& world_ok(run[i], w)
            &&& grows(w.ls, w2.ls)
            &&& acts_as(w2, acts_next(run[i], units[i], run[i + 1], w))
        }),
        run[i + 1].hist.is_prefix_of(h),
{
    lemma_led_step(h, cfg, run, units, i);
    reveal(led_next);
    lemma_hist_in(h, cfg, run, units, i + 1);
}

/// A life that stayed up to view `n` had stayed up to each view before.
pub proof fn lemma_stayed_to(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, n: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= n <= units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
        stayed(h, led_of(run, units, n).0, j, x),
    ensures
        stayed(h, led_of(run, units, k).0, j, x),
    decreases n - k,
{
    hide(server_ok_run);
    if k < n {
        let (w, w2) = (led_of(run, units, k).0, led_of(run, units, k + 1).0);
        lemma_led_step(h, cfg, run, units, k);
        assert(acts_as(w2, acts_next(run[k], units[k], run[k + 1], w))) by {
            reveal(led_next);
        }
        lemma_stayed_to(h, cfg, run, units, k + 1, n, j, x);
        lemma_stayed_back(h, run[k], units[k], run[k + 1], w, w2, j, x);
    }
}

/// ... so its connection has one path.
pub proof fn lemma_one_path(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        run_ok(h, cfg, run, units),
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
    ensures
        !conn_two_paths(run[k].slots[c].q.h3s.conn),
{
    lemma_addrs_home(h, cfg, run, units, k, c, x);
    let s = run[k].slots[c];
    crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, k);
    assert(crate::slot_paths::slot_on_paths(s) && crate::slot_paths::addrs_apart(s.addrs)) by {
        reveal(crate::slot_paths::slots_on_paths);
    }
    let v = s.q.h3s.conn;
    lemma_conn_paths(v);
    assert(s.q.v_conn_spec() == v);
    if conn_two_paths(v) {
        let (p, q) = choose|p: PathId, q: PathId| #[trigger] v.paths.paths.has(p) && #[trigger] v.paths.paths.has(q) && p != q;
        assert(conn_paths(v).contains(p) && conn_paths(v).contains(q));
        assert(s.addrs.dom().contains(p) && s.addrs.dom().contains(q));
        assert(s.addrs.contains_key(p) && s.addrs.contains_key(q));
    }
}

/// Why the slot of a life that stayed was Closed when its state went (`lemma_gone_how_said`): with its one path, no `told_retire`.
#[verifier::spinoff_prover]
pub proof fn lemma_gone_how_home(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int, c: ConnId)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        one_clock(h),
    ensures
        ({
            ||| gone_else_home(h, cfg, ts[j], led_of(run, units, i).0.ls[j].acts, run[i].hist.len() as int)
            ||| moved_about(h, ts[j])
            ||| failed_shut(h, cfg, ts[j], led_of(run, units, i).0.ls[j].acts)
            ||| exists|m: int| #[trigger] timed_slot(run, units, m, i, c)
        }),
{
    reveal(lift_from);
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    lemma_led_heard(h, cfg, run, units, i);
    assert(0 <= j < led_of(run, units, i).0.ls.len()) by {
        assert(stays(run, c, i, i));
        lemma_who_back(h, cfg, run, units, i, i, c);
    }
    lemma_stayed_to(h, cfg, run, units, i, units.len() as int, j, x);
    lemma_one_path(h, cfg, run, units, i, c, x);
    lemma_gone_how_said(h, cfg, run, units, ts, i, c);
}

} // verus!
