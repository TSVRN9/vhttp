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
use crate::{fits_run::lemma_open_any, home_ack::apart_all, home_end::quit_act, paths_heard::lemma_dg_who, recovered::{chain_of, Rec}, slot_paths::{lemma_slots_on_paths, slots_on_paths}};
#[cfg(verus_keep_ghost)]
use crate::paths_all::lemma_apart_at_view;
#[cfg(verus_keep_ghost)]
use crate::home_end::lemma_ends_start;
#[cfg(verus_keep_ghost)]
use crate::paths_fits_run::lemma_ended_from;
#[cfg(verus_keep_ghost)]
use crate::paths_fits::windows_told;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fits::{poll_act, polls_on};
use crate::paths_quiet::*;
use crate::paths_run::*;
use crate::paths_win::win_all;
use crate::recs::{flights, recorded, tied, Flown};
use crate::slot_paths::addrs_apart;
use crate::theorem::*;
use crate::home_rtt::tps_as;
#[cfg(verus_keep_ghost)]
use crate::paths_home::same_cwnd;
use crate::paths_fits::{lemma_path_fits, path_fits, paths_from};
use crate::home_fits::weighs_any;
use crate::paths_fits_run::{lemma_fit_from, told_view};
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
    assert(a == woven(r, m, tx, o, b, xs));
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

/// Every datagram of a transmit that hears nothing fits the path it goes on, whatever it takes of the records kept for probes: the
/// windows at each of its datagrams are the acts' (`paths_q_weave`), and so is what is in flight.
#[verifier::spinoff_prover]
pub proof fn lemma_quiet_fits(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        open_led(run, units, i + 1, c),
        quiet_unit(run, units, i, c),
        carried(h, cfg, ls, run, units, i, c),
        queue_at(h, run, units, i, c),
        0 <= n < led_of(run, units, i + 1).0.ls[led_of(run, units, i).0.who[c]].acts.len() - led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts.len(),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            let xs = led_of(run, units, i + 1).0.ls[j].acts.skip(led_of(run, units, i).0.ls[j].acts.len() as int);
            let (r, o) = (run[i + 1].slots[c].q.h3s.conn.ld, run[i].slots[c].q.h3s.conn.ld.steps.len() as int);
            let y = xs[n];
            y is Sent && (weighs_any(h, y->Sent_at as int, y->Sent_ps) ==> path_fits(h, cfg, ls[j],
                weave(r, run[i + 1].slots[c].addrs, true, o, whole_of(run, units, i)[j], xs, n), y->Sent_at as int, y->Sent_ps))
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
    lemma_told_at(h, cfg, ls, run, units, i, c);
    lemma_fit_from(h, cfg, ls, run, units, i, c);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    let (lw, fw) = (led_of(run, units, i).0.ls, whole_of(run, units, i));
    assert(crate::strip::starts(fw[j])) by {
        reveal(wholes);
        assert(crate::strip::strip(fw[j]) == crate::strip::strip(lw[j].acts));
    }
    lemma_at_o(h, cfg, ls[j], e, r, m, true, b, t, xs);
    lemma_weave_ok(h, r, m, true, o, b, xs, n);
    assert(win_all(h, weave(r, m, true, o, b, xs, n), r.at(stop(r, true, o, xs, n)), m)) by {
        reveal(ok_at);
    }
    assert(xs[n] is Sent) by {
        reveal(paths_from);
    }
    if weighs_any(h, xs[n]->Sent_at as int, xs[n]->Sent_ps) {
        lemma_path_fits(h, cfg, ls[j], r, o, b, xs, m, n);
    }
}

/// `paths_fits_run::told_view` at a view that has `view_all`.
proof fn lemma_told_at(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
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

/// `lemma_quiet_fits` of the transmit that ends its connection: every datagram of it from before it did (those before `y`) fits its path,
/// and those after it are closes, which weigh nothing.
#[verifier::spinoff_prover]
pub proof fn lemma_ending_fits(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId) -> (y: Rec)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        carried(h, cfg, ls, run, units, i, c),
        queue_at(h, run, units, i, c),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            let m = led_of(run, units, i).0.ls[j].acts.len() as int;
            let xs = led_of(run, units, i + 1).0.ls[j].acts.skip(m);
            let o = run[i].slots[c].q.h3s.conn.ld.steps.len() as int;
            forall|n: int| 0 <= n < xs.len() ==> ((#[trigger] xs[n]) matches Act::Sent { at, ps, .. } && (weighs_any(h, at as int, ps) ==> n < y.n - m && path_fits(
                h, cfg, ls[j], weave(y.r, y.addrs, true, o, whole_of(run, units, i)[j], xs.take(y.n - m), n), at as int, ps)))
        }),
{
    hide(server_ok_run);
    let y = crate::ending_home::lemma_ending_split(h, cfg, run, units, i, c);
    let j = led_of(run, units, i).0.who[c];
    let m = led_of(run, units, i).0.ls[j].acts.len() as int;
    let xs = led_of(run, units, i + 1).0.ls[j].acts.skip(m);
    let o = run[i].slots[c].q.h3s.conn.ld.steps.len() as int;
    crate::judged_run::lemma_unit_at(h, cfg, run, units, i);
    assert(run[i + 1].slots.contains_key(c)) by {
        reveal(unit_at);
    }
    assert forall|n: int| 0 <= n < xs.len() implies ((#[trigger] xs[n]) matches Act::Sent { at, ps, .. } && (weighs_any(h, at as int, ps) ==> n < y.n - m
        && path_fits(h, cfg, ls[j], weave(y.r, y.addrs, true, o, whole_of(run, units, i)[j], xs.take(y.n - m), n), at as int, ps))) by {
        assert(xs[n] is Sent);
        if n < y.n - m {
            if weighs_any(h, xs[n]->Sent_at as int, xs[n]->Sent_ps) {
                lemma_ending_fit(h, cfg, ls, run, units, i, c, y, n);
            }
        } else {
            assert(quit_act(xs[n]));
            lemma_close_light(h, xs[n]);
        }
    }
    y
}

/// A close weighs nothing.
proof fn lemma_close_light(h: Seq<Ev>, x: Act)
    requires
        x matches Act::Sent { ps, .. } && crate::recs::all_close(ps),
    ensures
        x matches Act::Sent { at, ps, .. } && !weighs_any(h, at as int, ps),
{
    let (at, ps) = (x->Sent_at, x->Sent_ps);
    if weighs_any(h, at as int, ps) {
        let k = choose|k: int| 0 <= k < ps.len() && (#[trigger] pkt_of(ev_now(h[at as int]), ev_peer(h[at as int]), ps[k])).counts;
        assert(ps[k].padding == 0);
        assert(eliciting(ps[k].frames));
        assert(false);
    }
}

/// One datagram of them.
#[verifier::spinoff_prover]
proof fn lemma_ending_fit(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, y: Rec, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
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
            &&& y.r == chain_of(run[i], c, units[i]->Transmit_now, run[i + 1]).0[y.n - m].h3s.conn.ld && crate::rooms::ran(
                chain_of(run[i], c, units[i]->Transmit_now, run[i + 1]).0, y.n - m) && y.n - m <= run[i + 1].hist.len() - run[i].hist.len()
            &&& 0 <= n < y.n - m
            &&& weighs_any(h, a.skip(m)[n]->Sent_at as int, a.skip(m)[n]->Sent_ps)
            &&& whole_of(run, units, i + 1)[j] == put_all(woven(y.r, y.addrs, true, e.ld.steps.len() as int, whole_of(run, units, i)[j], a.skip(m).take(y.n - m)),
                a.skip(m).skip(y.n - m))
        }),
        run[i + 1].slots.contains_key(c),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            let m = led_of(run, units, i).0.ls[j].acts.len() as int;
            let xs = led_of(run, units, i + 1).0.ls[j].acts.skip(m);
            let o = run[i].slots[c].q.h3s.conn.ld.steps.len() as int;
            path_fits(h, cfg, ls[j], weave(y.r, y.addrs, true, o, whole_of(run, units, i)[j], xs.take(y.n - m), n), xs[n]->Sent_at as int, xs[n]->Sent_ps)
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
    assert(zs[n] == xs[n]);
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
    }
    lemma_told_at(h, cfg, ls, run, units, i, c);
    lemma_ended_from(h, cfg, ls, run, units, i, c, y);
    lemma_ends_start(h, cfg, run, units, i, c, y);
    assert(y.r.at(o) == e.now_state() && y.r.steps.take(o) == e.steps) by {
        reveal(LdRun::grew);
        assert(y.r.steps.take(o) =~= e.steps);
    }
    lemma_wholes_upto(h, cfg, run, units, i, i);
    crate::judged_run::lemma_unit_at(h, cfg, run, units, i);
    assert(crate::strip::starts(b) && b.len() > 0) by {
        let (old, w) = (run[i], led_of(run, units, i).0);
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
    let us = xs.skip(y.n - m);
    assert forall|v: int| 0 <= v < us.len() implies (#[trigger] us[v]) is Sent by {
        assert(us[v] == xs[y.n - m + v]);
    }
    lemma_ending_apart(h, cfg, run, units, i, c, woven(y.r, a, true, o, b, zs), us);
    lemma_sent_at_o(h, cfg, ls[j], e, y.r, a, b, zs);
    lemma_weave_ok(h, y.r, a, true, o, b, zs, n);
    assert(win_all(h, weave(y.r, a, true, o, b, zs, n), y.r.at(stop(y.r, true, o, zs, n)), a)) by {
        reveal(ok_at);
    }
    lemma_path_fits(h, cfg, ls[j], y.r, o, b, zs, a, n);
}

} // verus!
