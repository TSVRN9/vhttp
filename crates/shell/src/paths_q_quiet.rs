//! A unit that hears no datagram leaves every path's window and the controller's queue what the acts say (RFC 9002 §7, B): the
//! premise `paths_all::quiet_windows`, given that the queue was theirs before the unit (row mm-rec-paths).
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
    assert(told_view(h, cfg, ls, run, units, i, c)) by {
        assert forall|q: PathId| #[trigger] m.contains_key(q) implies e.now_state().v.cc.contains_key(q) && e.now_state().v.cc[q].cwnd == cc(h, b, m[q]).cwnd by {
            assert(win_all(h, b, e.now_state(), m));
            assert(same_cwnd(cc(h, b, m[q]), e.now_state().v.cc[q]));
        }
    }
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

} // verus!
