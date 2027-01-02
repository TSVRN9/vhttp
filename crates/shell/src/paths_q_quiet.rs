//! A unit that hears no datagram leaves every path's window and the controller's queue what the acts say (RFC 9002 §7, B): the
//! `paths_all::win_at` of such a unit, given that the queue was theirs before it (row mm-rec-paths).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::home_cc::even;
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::paths_all::{lemma_quiet_start, quiet_unit, win_at};
use crate::paths_carry::*;
use crate::paths_fated::*;
use crate::paths_packet::*;
use crate::paths_q::{own_slots, queue_ok};
use crate::paths_q_weave::*;
#[cfg(verus_keep_ghost)]
use crate::{fits_run::lemma_open_any, home_ack::apart_all, paths_heard::lemma_dg_who, recovered::{chain_of, Rec}, slot_paths::{lemma_slots_on_paths, slots_on_paths}};
#[cfg(verus_keep_ghost)]
use crate::paths_all::{lemma_apart_at_view, lemma_quiet_spaces};
#[cfg(verus_keep_ghost)]
use crate::home_end::lemma_ends_start;
#[cfg(verus_keep_ghost)]
use crate::paths_fits::windows_told;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fits::{poll_act, polls_on};
use crate::paths_quiet::*;
use crate::paths_run::*;
use crate::paths_win::win_all;
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use crate::paths_packet::{rtt_all, view_all};
use crate::recs::{flights, recorded, tied, Flown};
use crate::slot_paths::addrs_apart;
use crate::theorem::*;
use crate::home_rtt::tps_as;
#[cfg(verus_keep_ghost)]
use crate::paths_home::same_cwnd;
use crate::paths_fits_run::told_view;
use crate::woven::*;
use quic::api_spec::ld_run::{ld_ok, sents, LdRun, LdState};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fold::{waiting, Fate};
#[cfg(verus_keep_ghost)]
use quic::api::recovery::sp;
use quic::datagram::PathId;
use quic::path::MAX_PATHS;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

/// The controller's queue at view `k` is what the acts say (`paths_q::queue_ok`).
#[verifier::opaque]
pub open spec fn queue_at(h: Seq<Ev>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> bool {
    let j = led_of(run, units, k).0.who[c];
    queue_ok(h, whole_of(run, units, k)[j], run[k].slots[c].q.h3s.conn.ld.now_state(), run[k].slots[c].addrs)
}

/// Each path of the table is in its own slot.
proof fn lemma_own_slots(m: Map<PathId, Addr>)
    requires
        addrs_apart(m),
    ensures
        own_slots(m),
{
    reveal(addrs_apart);
    assert forall|p: PathId| #[trigger] m.contains_key(p) implies slot_addr(m, p) == m[p] by {
        assert(p % (MAX_PATHS as u64) == p) by {
            assert(m.contains_key(p) && MAX_PATHS == 16);
            vstd::arithmetic::div_mod::lemma_small_mod(p as nat, 16nat);
        }
        assert(holds_slot(m, p, p));
        let q = choose|q: PathId| #[trigger] holds_slot(m, p, q);
        assert(holds_slot(m, p, q));
        assert(q % (MAX_PATHS as u64) == q) by {
            assert(m.contains_key(q) && MAX_PATHS == 16);
            vstd::arithmetic::div_mod::lemma_small_mod(q as nat, 16nat);
        }
    }
}

/// What is in flight before the unit is what `view_all` says of it, and nothing in a space given up.
#[verifier::spinoff_prover]
proof fn lemma_all_tabbed(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, r: LdRun, o: int, m: Map<PathId, Addr>)
    requires
        ld_ok(r),
        0 <= o <= r.steps.len(),
        view_all(h, cfg, l, b, r.at(o), m),
    ensures
        forall|k: PacketKind, x: int| 0 <= x < r.at(o).fl[sp(k)].len() ==> #[trigger] of_tab(h, b, k, r.at(o), m, x),
{
    assert forall|k: PacketKind, x: int| 0 <= x < r.at(o).fl[sp(k)].len() implies #[trigger] of_tab(h, b, k, r.at(o), m, x) by {
        quic::api_spec::ld_last::lemma_gone_empty(r, o, k);
        assert(space_tab(h, b, k, r.at(o), m));
        reveal(space_tab);
    }
}

/// What the unit starts with (`paths_q_weave::unit_at_o`), from what its ledger and its steps are.
#[verifier::spinoff_prover]
proof fn lemma_at_o(h: Seq<Ev>, cfg: SpecConfig, l: Life, e: LdRun, r: LdRun, m: Map<PathId, Addr>, tx: bool, b: Seq<Act>, t: Seq<Act>, xs: Seq<Act>)
    requires
        quiet_at(h, e, r, m, tx, b, xs),
        quiet_from(h, b, t, r, e.steps.len() as int, m),
        ledger(h, b, e, e.steps.len() as int, m),
        woven(r, m, tx, e.steps.len() as int, b, xs) == b + t,
        view_all(h, cfg, l, b, e.now_state(), m),
        queue_ok(h, b, e.now_state(), m),
    ensures
        unit_at_o(h, r, m, tx, e.steps.len() as int, b, xs),
{
    let o = e.steps.len() as int;
    let f = woven(r, m, tx, o, b, xs);
    assert(starts_at(h, r, tx, o, b, xs, m) && b.len() > 0 && r.at(o) == e.now_state() && addrs_apart(m)) by {
        reveal(quiet_at);
    }
    assert(forall|v: int| 0 <= v < xs.len() ==> flat(#[trigger] xs[v])) by {
        reveal(quiet_at);
    }
    assert(forall|v: int| o <= v < r.steps.len() ==> !((#[trigger] r.steps[v]).act is Reset) && !(r.steps[v].act is Acked)) by {
        reveal(quiet_at);
    }
    assert(ld_ok(r) && 0 <= o <= r.steps.len() && sents(r.steps.take(o)).len() == flights(h, b).len());
    assert(even(h, r, o, b)) by {
        reveal(even);
    }
    lemma_own_slots(m);
    crate::home_cc::lemma_starts_flights(h, r, tx, o, b, xs, m, xs.len() as int);
    lemma_tied_take(r, o, flights(h, b), flights(h, xs), m);
    assert(tied(sents(r.steps), flights(h, f), m));
    lemma_woven_tail(h, r, m, tx, o, b, xs);
    lemma_all_tabbed(h, cfg, l, b, r, o, m);
    lemma_quiet_tabbed(h, b, r, o, m, f, flights(h, f));
    assert(tabbed(h, r, m, o, b, f));
    assert(calm_run(r, o)) by {
        assert forall|k: int| o <= k < r.steps.len() implies {
            let act = (#[trigger] r.steps[k]).act;
            &&& !(act is Reset) && !(act is Acked)
            &&& quic::api_spec::ld_fold::detects(r.at(k), act).len() > 0 ==> act is Lost || act is Evicted
        } by {}
    }
    assert(frame(h, r, m, o, b, f, flights(h, b) + flights(h, xs)));
}

/// What was sent before the unit is tied to the packets of before it.
proof fn lemma_tied_take(r: LdRun, o: int, gs: Seq<Flown>, ys: Seq<Flown>, m: Map<PathId, Addr>)
    requires
        0 <= o <= r.steps.len(),
        tied(sents(r.steps), gs + ys, m),
        sents(r.steps.take(o)).len() == gs.len(),
    ensures
        tied(sents(r.steps.take(o)), gs, m),
{
    quic::api_spec::ld_fate::lemma_sents_grow(r.steps, o, r.steps.len() as int);
    assert(r.steps.take(r.steps.len() as int) =~= r.steps);
    reveal(tied);
    assert forall|i: int| 0 <= i < gs.len() implies recorded(#[trigger] sents(r.steps.take(o))[i], gs[i], m) by {
        assert(sents(r.steps.take(o))[i] == sents(r.steps)[i]);
        assert((gs + ys)[i] == gs[i]);
    }
}

/// A unit that hears no datagram leaves every window and the queue the acts'.
#[verifier::spinoff_prover]
pub proof fn lemma_quiet_win(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        open_led(run, units, i + 1, c),
        quiet_unit(run, units, i, c),
        carried(h, cfg, ls, run, units, i, c),
        queue_at(h, run, units, i, c),
    ensures
        win_at(h, run, units, i + 1, c),
        queue_at(h, run, units, i + 1, c),
{
    hide(server_ok_run);
    let t = lemma_quiet_start(h, cfg, run, units, i, c);
    let xs = lemma_quiet_facts(h, cfg, run, units, i, c);
    let j = led_of(run, units, i).0.who[c];
    let (e, r, m) = (run[i].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].addrs);
    let (b, tx, o) = (whole_of(run, units, i)[j], units[i] is Transmit, e.steps.len() as int);
    lemma_ledger_at(h, cfg, run, units, i, c);
    assert(view_all(h, cfg, ls[j], b, e.now_state(), m)) by {
        reveal(carried);
    }
    assert(queue_ok(h, b, e.now_state(), m)) by {
        reveal(queue_at);
    }
    lemma_at_o(h, cfg, ls[j], e, r, m, tx, b, t, xs);
    lemma_woven_ok(h, r, m, tx, o, b, xs);
    let a = whole_of(run, units, i + 1)[j];
    let w = woven(r, m, tx, o, b, xs);
    assert(a == strayed(run[i], units[i], run[i + 1], c, w));
    assert(win_all(h, w, r.now_state(), m) && queue_ok(h, w, r.now_state(), m));
    lemma_strayed_same(h, cfg, ls[j], run[i], units[i], run[i + 1], c, w);
    lemma_strayed_views(h, cfg, ls[j], run[i], units[i], run[i + 1], c, w, r.now_state(), m);
    assert(win_all(h, a, r.now_state(), m) && queue_ok(h, a, r.now_state(), m));
    assert(win_at(h, run, units, i + 1, c)) by {
        reveal(win_at);
    }
    assert(queue_at(h, run, units, i + 1, c)) by {
        reveal(queue_at);
    }
}

/// A connection's first unit leaves the queue the acts': no record waits yet.
#[verifier::spinoff_prover]
pub proof fn lemma_born_queue(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        !led_of(run, units, i).0.who.contains_key(c),
        open_led(run, units, i + 1, c),
    ensures
        queue_at(h, run, units, i + 1, c),
{
    hide(server_ok_run);
    crate::paths_born::lemma_born_idle(h, cfg, run, units, i, c);
    let s = run[i + 1].slots[c].q.h3s.conn.ld.now_state();
    assert(waiting(s.v.backlog) =~= Seq::<Fate>::empty()) by {
        reveal_with_fuel(waiting, 1);
    }
    reveal(queue_at);
}

/// What a transmit that leaves its connection open starts with (`paths_q_weave::unit_at_o`).
#[verifier::spinoff_prover]
pub proof fn lemma_quiet_unit_o(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        led_of(run, units, i).0.who.contains_key(c),
        open_led(run, units, i + 1, c),
        quiet_unit(run, units, i, c),
        carried(h, cfg, ls, run, units, i, c),
        queue_at(h, run, units, i, c),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            let b = whole_of(run, units, i)[j];
            &&& unit_at_o(h, run[i + 1].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].addrs, true, run[i].slots[c].q.h3s.conn.ld.steps.len() as int, b,
                led_of(run, units, i + 1).0.ls[j].acts.skip(led_of(run, units, i).0.ls[j].acts.len() as int))
            &&& b.len() > 0 && crate::strip::starts(b)
        }),
{
    hide(server_ok_run);
    let t = lemma_quiet_start(h, cfg, run, units, i, c);
    let xs = lemma_quiet_facts(h, cfg, run, units, i, c);
    let j = led_of(run, units, i).0.who[c];
    let (e, r, m) = (run[i].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].addrs);
    let (b, o) = (whole_of(run, units, i)[j], e.steps.len() as int);
    lemma_ledger_at(h, cfg, run, units, i, c);
    assert(view_all(h, cfg, ls[j], b, e.now_state(), m)) by {
        reveal(carried);
    }
    assert(queue_ok(h, b, e.now_state(), m)) by {
        reveal(queue_at);
    }
    assert(addrs_apart(m) && b.len() > 0) by {
        reveal(quiet_at);
    }
    lemma_whole_begun(h, cfg, run, units, i, c);
    lemma_at_o(h, cfg, ls[j], e, r, m, true, b, t, xs);
}

/// The woven acts of an open connection begin, with no act of recovery.
#[verifier::spinoff_prover]
proof fn lemma_whole_begun(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
    ensures
        ({
            let b = whole_of(run, units, i)[led_of(run, units, i).0.who[c]];
            b.len() > 0 && crate::strip::starts(b)
        }),
{
    hide(server_ok_run);
    let (old, w) = (run[i], led_of(run, units, i).0);
    let j = w.who[c];
    let b = whole_of(run, units, i)[j];
    lemma_wholes_upto(h, cfg, run, units, i, i);
    crate::judged_run::lemma_unit_at(h, cfg, run, units, i);
    assert(world_ok(old, w)) by {
        reveal(unit_at);
    }
    crate::fits_run::lemma_begun(h, old, w, c);
    assert(ticks_ok(old.hist, w.ls[j]));
    reveal(wholes);
    assert(crate::strip::strip(b) == crate::strip::strip(w.ls[j].acts));
    crate::strip::lemma_strip_len(w.ls[j].acts);
    crate::strip::lemma_strip_len(b);
}

/// The slot of an open connection with a life is there.
proof fn lemma_open_slot(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
    ensures
        run[i].slots.contains_key(c),
{
    hide(server_ok_run);
    crate::judged_run::lemma_unit_at(h, cfg, run, units, i);
    reveal(unit_at);
}

/// `paths_fits_run::told_view` at a view that has `view_all`.
pub proof fn lemma_told_at(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        carried(h, cfg, ls, run, units, i, c),
        crate::slot_paths::addrs_apart(run[i].slots[c].addrs),
    ensures
        told_view(h, cfg, ls, run, units, i, c),
{
    let j = led_of(run, units, i).0.who[c];
    let (b, e, m) = (whole_of(run, units, i)[j], run[i].slots[c].q.h3s.conn.ld, run[i].slots[c].addrs);
    assert(view_all(h, cfg, ls[j], b, e.now_state(), m)) by {
        reveal(carried);
    }
    assert forall|q: PathId| #[trigger] m.contains_key(q) implies e.now_state().v.cc.contains_key(q) && e.now_state().v.cc[q].cwnd == cc(h, b, m[q]).cwnd by {
        assert(win_all(h, b, e.now_state(), m));
        assert(same_cwnd(cc(h, b, m[q]), e.now_state().v.cc[q]));
    }
    reveal(windows_told);
}

/// The acts at the next view hold those a transmit woven from `y` put, so their packets are apart too.
#[verifier::spinoff_prover]
proof fn lemma_ending_apart(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, g: Seq<Act>, us: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        run[i + 1].slots.contains_key(c),
        forall|v: int| 0 <= v < us.len() ==> (#[trigger] us[v]) is Sent,
        whole_of(run, units, i + 1)[led_of(run, units, i).0.who[c]] == put_all(g, us),
    ensures
        apart_all(pkts(h, g)),
{
    hide(server_ok_run);
    lemma_dg_who(h, cfg, run, units, i, c);
    crate::judged_run::lemma_unit_at(h, cfg, run, units, i);
    assert(led_of(run, units, i + 1).0.who[c] == led_of(run, units, i).0.who[c]) by {
        reveal(unit_at);
        reveal(crate::wrote::who_kept);
    }
    lemma_apart_at_view(h, cfg, run, units, i + 1, c);
    crate::home_end::lemma_put_all_sent(g, us);
    lemma_apart_prefix(h, g, g + us);
}

/// `unit_at_o` of the datagrams of a transmit from where recovery stands after some of them: polls alone went by.
#[verifier::spinoff_prover]
proof fn lemma_sent_at_o(h: Seq<Ev>, cfg: SpecConfig, l: Life, e: LdRun, r: LdRun, m: Map<PathId, Addr>, b: Seq<Act>, zs: Seq<Act>)
    requires
        starts_at(h, r, true, e.steps.len() as int, b, zs, m),
        polls_on(r, e.steps.len() as int),
        r.at(e.steps.len() as int) == e.now_state(),
        r.steps.take(e.steps.len() as int) == e.steps,
        sents(e.steps).len() == flights(h, b).len(),
        addrs_apart(m),
        b.len() > 0,
        forall|v: int| 0 <= v < zs.len() ==> (#[trigger] zs[v]) is Sent,
        apart_all(pkts(h, woven(r, m, true, e.steps.len() as int, b, zs))),
        view_all(h, cfg, l, b, e.now_state(), m),
        queue_ok(h, b, e.now_state(), m),
    ensures
        unit_at_o(h, r, m, true, e.steps.len() as int, b, zs),
{
    let o = e.steps.len() as int;
    let f = woven(r, m, true, o, b, zs);
    assert(ld_ok(r) && 0 <= o <= r.steps.len()) by {
        reveal(starts_at);
    }
    assert(forall|v: int| 0 <= v < zs.len() ==> flat(#[trigger] zs[v]));
    assert(forall|v: int| o <= v < r.steps.len() ==> poll_act((#[trigger] r.steps[v]).act)) by {
        reveal(polls_on);
    }
    assert(even(h, r, o, b)) by {
        reveal(even);
    }
    lemma_own_slots(m);
    crate::home_cc::lemma_starts_flights(h, r, true, o, b, zs, m, zs.len() as int);
    lemma_tied_take(r, o, flights(h, b), flights(h, zs), m);
    crate::paths_met_run::lemma_woven_flights(h, r, m, true, o, b, zs);
    assert(tied(sents(r.steps), flights(h, f), m));
    lemma_woven_tail(h, r, m, true, o, b, zs);
    lemma_all_tabbed(h, cfg, l, b, r, o, m);
    lemma_quiet_tabbed(h, b, r, o, m, f, flights(h, f));
    assert(tabbed(h, r, m, o, b, f));
    assert(calm_run(r, o)) by {
        assert forall|k: int| o <= k < r.steps.len() implies {
            let act = (#[trigger] r.steps[k]).act;
            &&& !(act is Reset) && !(act is Acked)
            &&& quic::api_spec::ld_fold::detects(r.at(k), act).len() > 0 ==> act is Lost || act is Evicted
        } by {}
    }
    assert(frame(h, r, m, o, b, f, flights(h, b) + flights(h, zs)));
}

/// `lemma_ending_unit_o` once the facts of the view before the transmit are at hand.
#[verifier::spinoff_prover]
proof fn lemma_ending_tail(h: Seq<Ev>, cfg: SpecConfig, l: Life, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, e: LdRun, r: LdRun,
    a: Map<PathId, Addr>, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        run[i + 1].slots.contains_key(c),
        b == whole_of(run, units, i)[led_of(run, units, i).0.who[c]],
        0 <= n <= xs.len(),
        forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v]) is Sent,
        starts_at(h, r, true, e.steps.len() as int, b, xs.take(n), a),
        polls_on(r, e.steps.len() as int),
        r.at(e.steps.len() as int) == e.now_state(),
        r.steps.take(e.steps.len() as int) == e.steps,
        sents(e.steps).len() == flights(h, b).len(),
        addrs_apart(a),
        view_all(h, cfg, l, b, e.now_state(), a),
        queue_ok(h, b, e.now_state(), a),
        whole_of(run, units, i + 1)[led_of(run, units, i).0.who[c]] == put_all(woven(r, a, true, e.steps.len() as int, b, xs.take(n)), xs.skip(n)),
    ensures
        unit_at_o(h, r, a, true, e.steps.len() as int, b, xs.take(n)),
        b.len() > 0 && crate::strip::starts(b),
{
    hide(server_ok_run);
    let o = e.steps.len() as int;
    let zs = xs.take(n);
    assert forall|v: int| 0 <= v < zs.len() implies (#[trigger] zs[v]) is Sent by {
        assert(zs[v] == xs[v]);
    }
    lemma_whole_begun(h, cfg, run, units, i, c);
    let us = xs.skip(n);
    assert forall|v: int| 0 <= v < us.len() implies (#[trigger] us[v]) is Sent by {
        assert(us[v] == xs[n + v]);
    }
    lemma_ending_apart(h, cfg, run, units, i, c, woven(r, a, true, o, b, zs), us);
    lemma_sent_at_o(h, cfg, l, e, r, a, b, zs);
}

/// What the datagrams of a transmit that closes its connection, from before it did, start with.
#[verifier::spinoff_prover]
pub proof fn lemma_ending_unit_o(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, y: Rec)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[i + 1].slots.contains_key(c),
        carried(h, cfg, ls, run, units, i, c),
        queue_at(h, run, units, i, c),
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (j, e) = (w.who[c], run[i].slots[c].q.h3s.conn);
            let (m, a) = (w.ls[j].acts.len() as int, w2.ls[j].acts);
            &&& 0 <= j < w.ls.len() && w.ls[j].acts.is_prefix_of(a)
            &&& forall|v: int| 0 <= v < a.skip(m).len() ==> (#[trigger] a.skip(m)[v]) is Sent
            &&& m < y.n <= a.len() && y.addrs == run[i].slots[c].addrs && ld_ok(y.r) && y.r.grew(e.ld)
            &&& tied(sents(y.r.steps), flights(run[i + 1].hist, a.take(y.n)), y.addrs)
            &&& polls_on(y.r, e.ld.steps.len() as int)
            &&& whole_of(run, units, i + 1)[j] == put_all(woven(y.r, y.addrs, true, e.ld.steps.len() as int, whole_of(run, units, i)[j], a.skip(m).take(y.n - m)),
                a.skip(m).skip(y.n - m))
        }),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            let b = whole_of(run, units, i)[j];
            let m = led_of(run, units, i).0.ls[j].acts.len() as int;
            &&& unit_at_o(h, y.r, run[i].slots[c].addrs, true, run[i].slots[c].q.h3s.conn.ld.steps.len() as int, b,
                led_of(run, units, i + 1).0.ls[j].acts.skip(m).take(y.n - m))
            &&& b.len() > 0 && crate::strip::starts(b)
        }),
{
    hide(server_ok_run);
    let j = led_of(run, units, i).0.who[c];
    let m = led_of(run, units, i).0.ls[j].acts.len() as int;
    let xs = led_of(run, units, i + 1).0.ls[j].acts.skip(m);
    let zs = xs.take(y.n - m);
    let e = run[i].slots[c].q.h3s.conn.ld;
    let o = e.steps.len() as int;
    let (b, a) = (whole_of(run, units, i)[j], run[i].slots[c].addrs);
    assert forall|v: int| 0 <= v < zs.len() implies (#[trigger] zs[v]) is Sent by {
        assert(zs[v] == xs[v]);
    }
    assert(view_all(h, cfg, ls[j], b, e.now_state(), a)) by {
        reveal(carried);
    }
    assert(queue_ok(h, b, e.now_state(), a)) by {
        reveal(queue_at);
    }
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    lemma_slots_on_paths(h, cfg, run, units, i);
    assert(addrs_apart(a)) by {
        reveal(slots_on_paths);
        lemma_open_slot(h, cfg, run, units, i, c);
    }
    lemma_ends_start(h, cfg, run, units, i, c, y);
    assert(y.r.at(o) == e.now_state() && y.r.steps.take(o) == e.steps) by {
        reveal(LdRun::grew);
        assert(y.r.steps.take(o) =~= e.steps);
    }
    lemma_ending_tail(h, cfg, ls[j], run, units, i, c, e, y.r, a, b, xs, y.n - m);
}

/// The steps of `r` from where `e` ends, woven into the acts `b` with `xs`, keep what recovery says of them, if they are those of a
/// unit that hears nothing (`paths_run::quiet_at`): recovery's own step of a pump, before the datagram it kept is fed.
#[verifier::spinoff_prover]
pub proof fn lemma_quiet_run(h: Seq<Ev>, cfg: SpecConfig, l: Life, e: LdRun, r: LdRun, m: Map<PathId, Addr>, b: Seq<Act>, t: Seq<Act>, xs: Seq<Act>)
    requires
        quiet_at(h, e, r, m, false, b, xs),
        quiet_from(h, b, t, r, e.steps.len() as int, m),
        ledger(h, b, e, e.steps.len() as int, m),
        woven(r, m, false, e.steps.len() as int, b, xs) == b + t,
        view_all(h, cfg, l, b, e.now_state(), m),
        queue_ok(h, b, e.now_state(), m),
    ensures
        view_all(h, cfg, l, b + t, r.now_state(), m),
        queue_ok(h, b + t, r.now_state(), m),
{
    let o = e.steps.len() as int;
    let (a, s) = (b + t, r.now_state());
    assert(addrs_apart(m) && r.at(o) == e.now_state()) by {
        reveal(quiet_at);
    }
    lemma_at_o(h, cfg, l, e, r, m, false, b, t, xs);
    lemma_woven_ok(h, r, m, false, o, b, xs);
    assert(win_all(h, a, s, m) && queue_ok(h, a, s, m));
    assert(rtt_told(h, cfg, l, b, e.now_state(), m)) by {
        reveal(rtt_told);
        reveal(addrs_apart);
        assert forall|p: PathId| #[trigger] m.contains_key(p) implies e.now_state().v.rtt.contains_key(path_slot(p)) && e.now_state().v.cc.contains_key(path_slot(p))
            && e.now_state().v.rtt[path_slot(p)] == rtt(h, cfg, l, b, m[p]) by {
            assert(p < 16u64);
            assert(p % 16u64 == p) by (bit_vector)
                requires
                    p < 16u64,
            ;
            assert(path_slot(p) == p);
        }
    }
    lemma_quiet_rtt_told(h, cfg, l, e, r, m, false, b, xs);
    assert(rtt_all(h, cfg, l, a, s, m)) by {
        reveal(rtt_told);
        reveal(addrs_apart);
        assert forall|p: PathId| #[trigger] m.contains_key(p) implies s.v.rtt.contains_key(p) && s.v.cc.contains_key(p) && s.v.rtt[p] == rtt(h, cfg, l, a, m[p]) by {
            assert(p < 16u64);
            assert(p % 16u64 == p) by (bit_vector)
                requires
                    p < 16u64,
            ;
            assert(path_slot(p) == p);
        }
    }
    lemma_quiet_spaces(h, cfg, l, b, t, r, o, m);
}

} // verus!
