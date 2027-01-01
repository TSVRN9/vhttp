//! Which datagrams the new acts of a unit take (`master::takes`): the one the unit received, but for a pump, which opens the one its
//! connection kept, and for a `Unit::Told`, whose `Reset` is of the datagram the history ends in. `client_reset` needs it for a
//! `Reset` behind another connection's ID, whose datagram no other life may take.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::client_reset::{apart, life_like, lemma_said_of, lemma_said_reset, none_kept, others_leave};
use crate::told_token::{all_follow, entry_new, tell_due, told_follows, told_follows_at, told_pair, took_none};
use crate::wrote::lemma_led_step;
use crate::exact::*;
use crate::reset_drain::conns_fine;
use crate::h3_run::{lemma_moved_unsaid, unsaid};
use crate::h3_told::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::{lemma_chain_ends, sent_acts};
use crate::recs::addrs_grew;
use crate::theorem::*;
use crate::wrote::*;
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
use quic::route::{ConnId, SpecRoute};
use quictls::api::{qs_end_step, qs_goaway_step, qs_reset_step};
use quictls::api_spec::qs_held::log_ext;
use quictls::api_spec::qs_step::{pump_step, receive_step, timeout_step};
use quictls::told_marks::none_taken;
use quictls::glue::TlsCall;

use quictls::api_spec::qs_view::SpecRand;

verus! {

/// What a step's entries are of `h[at]` takes no other datagram, and is no `Reset`.
pub proof fn lemma_log_takes(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat)
    ensures
        forall|i: int| 0 <= i < log_acts(log, n, k, at, r, m).len() ==> !((#[trigger] log_acts(log, n, k, at, r, m)[i]) is Reset),
        forall|i: int, b: int| 0 <= i < log_acts(log, n, k, at, r, m).len() && #[trigger] takes(log_acts(log, n, k, at, r, m)[i], b) ==> b == at,
    decreases k,
{
    if !(k <= n || k <= 0) {
        lemma_log_takes(log, n, k - 1, at, r, m);
        let xs = log_acts(log, n, k - 1, at, r, m);
        if kept(log[k - 1]) {
            let x = act_of(log[k - 1], at, r, seen_acts(log, n, log[k - 1], m));
            let ys = xs.push(x);
            assert(log_acts(log, n, k, at, r, m) == ys);
            assert(!(x is Reset));
            assert forall|i: int, b: int| 0 <= i < ys.len() && #[trigger] takes(ys[i], b) implies b == at by {
                if i < xs.len() {
                    assert(takes(xs[i], b));
                }
            }
        }
    }
}

/// Unit `u` is a pump of the slot that leads life `j`, and `at` is where the datagram it keeps came in.
pub open spec fn pumps_kept(old: SpecServer, u: Unit, new: SpecServer, w: World, j: int, at: int) -> bool {
    u is Pump && {
        let c = pumped(old, u, new).0;
        w.who.contains_key(c) && w.who[c] == j && old.slots.contains_key(c) && at == stash_ix(old.hist, w.owner, j, old.slots[c])
    }
}

/// `lemma_moved_takes`, of a pump.
#[verifier::spinoff_prover]
proof fn lemma_pump_takes(old: SpecServer, u: Unit, new: SpecServer, w: World, j: int, i: int, at: int)
    requires
        u is Pump,
        world_ok(old, w),
        unit_ok(old, u, new),
        0 <= j < moved_next(old, u, new, w).ls.len(),
        (if j < w.ls.len() { w.ls[j].acts.len() } else { 0 }) <= i < moved_next(old, u, new, w).ls[j].acts.len(),
        takes(moved_next(old, u, new, w).ls[j].acts[i], at),
    ensures
        pumps_kept(old, u, new, w, j, at),
{
    hide(unit_ok);
    reveal(moved_next);
    let m = moved_next(old, u, new, w);
    let x = m.ls[j].acts[i];

            let c = pumped(old, u, new).0;
            assert(w.who.contains_key(c) && old.slots.contains_key(c)) by {
                reveal(unit_ok);
                crate::home_unit::lemma_pumped_is(old, u, new);
                assert(w.who.dom().contains(c));
            }
            let (a, b) = (old.slots[c].q.log, new.slots[c].q.log);
            let l = w.ls[w.who[c]];
            let s = stash_ix(old.hist, w.owner, w.who[c], old.slots[c]);
            lemma_log_takes(b, a.len() as int, b.len() as int, s, draw_ix(old.hist), l.acts.len());
            assert(j == w.who[c]);
            assert(x == heard_more(l, a, b, s, draw_ix(old.hist))[i - l.acts.len()]);
        }

/// What a unit did to the connections takes the datagram it received, or the one that a pump's connection kept.
#[verifier::spinoff_prover]
proof fn lemma_moved_takes(old: SpecServer, u: Unit, new: SpecServer, w: World, j: int, i: int, at: int)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        0 <= j < moved_next(old, u, new, w).ls.len(),
        (if j < w.ls.len() { w.ls[j].acts.len() } else { 0 }) <= i < moved_next(old, u, new, w).ls[j].acts.len(),
        takes(moved_next(old, u, new, w).ls[j].acts[i], at),
    ensures
        old.hist.len() <= at || pumps_kept(old, u, new, w, j, at),
{
    hide(unit_ok);
    reveal(moved_next);
    let n = old.hist.len() as int;
    let m = moved_next(old, u, new, w);
    let x = m.ls[j].acts[i];
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            let r = draw_ix(old.hist);
            match shell_route(old, d, from) {
                quic::route::SpecRoute::Existing(c) if old.slots.contains_key(c) && delivered(old, c, d, from, now, rnd, new) => {
                    let (a, b) = (old.slots[c].q.log, new.slots[c].q.log);
                    let l = w.ls[w.who[c]];
                    lemma_log_takes(b, a.len() as int, b.len() as int, n, r, l.acts.len());
                    assert(j == w.who[c]);
                    assert(x == heard_more(l, a, b, n, r)[i - l.acts.len()]);
                },
                quic::route::SpecRoute::NewInitial if new.slots != old.slots => {
                    let c = new_slot(old, new);
                    let q = new.slots[c].q;
                    lemma_log_takes(q.log, 1, q.log.len() as int, n, r, 0);
                    assert(j == w.ls.len());
                },
                _ => {},
            }
        },
        Unit::Pump { .. } => {
            lemma_pump_takes(old, u, new, w, j, i, at);
        },
        Unit::Transmit { slot, now } => {
            assert(w.who.contains_key(slot)) by {
                reveal(unit_ok);
                assert(w.who.dom().contains(slot));
            }
            assert(x == sent_acts(n, old.slots[slot].q, new.slots[slot].q, new.hist.len() - n, crate::sealed::unit_gens(old, slot, now, new))[i
                - w.ls[w.who[slot]].acts.len()]);
        },
        _ => {},
    }
}

/// So does a unit whole: and a `Told` takes the datagram that the history ends in, by a `Reset`.
#[verifier::spinoff_prover]
pub proof fn lemma_new_takes(old: SpecServer, u: Unit, new: SpecServer, w: World, j: int, i: int, at: int)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        0 <= j < acts_next(old, u, new, w).ls.len(),
        (if j < w.ls.len() { w.ls[j].acts.len() } else { 0 }) <= i < acts_next(old, u, new, w).ls[j].acts.len(),
        takes(acts_next(old, u, new, w).ls[j].acts[i], at),
    ensures
        old.hist.len() <= at || pumps_kept(old, u, new, w, j, at) && !(acts_next(old, u, new, w).ls[j].acts[i] is Reset) || (u is Told && at
            == old.hist.len() - 1 && acts_next(old, u, new, w).ls[j].acts[i] == (Act::Reset { at })),
{
    hide(unit_ok);
    let m = moved_next(old, u, new, w);
    let w2 = acts_next(old, u, new, w);
    lemma_moved(old, u, new, w);
    assert(said_on(m.ls[j], w2.ls[j]));
    if i < m.ls[j].acts.len() {
        assert(w2.ls[j].acts[i] == m.ls[j].acts[i]);
        lemma_moved_takes(old, u, new, w, j, i, at);
        lemma_moved_unsaid(old, u, new, w);
        assert(unsaid(if j < w.ls.len() { w.ls[j].acts } else { Seq::empty() }, m.ls[j].acts));
        assert(!is_said(m.ls[j].acts[i]));
    } else {
        assert(!(u is Transmit || u is Observe));
        assert(w2 == said_next(old, u, new, m)) by {
            reveal(acts_next);
        }
        lemma_said_of(old, u, new, m, j);
        assert(led(m, j));
        let c = leader(m, j);
        let (p, q, t, b) = (conn_in(old, c), new.slots[c].q, taken_up(old, u, new), m.ls[j].acts);
        let k = i - b.len();
        assert(w2.ls[j].acts[i] == said_acts(p, q, b, t)[k]);
        lemma_said_kind(p, q, b, t);
        assert(is_said(said_acts(p, q, b, t)[k]));
        assert(said_acts(p, q, b, t)[k] is Reset);
        lemma_said_reset(p, q, b, t, k);
    }
}

/// The datagram that unit `u` gave connection `c` is the one it keeps now.
pub open spec fn keeps_new(old: SpecServer, u: Unit, new: SpecServer, c: ConnId) -> bool {
    u matches Unit::Datagram { d, from, now, rnd } && shell_route(old, d, from) == SpecRoute::Existing(c) && delivered(old, c, d, from, now, rnd, new) && (new.slots[c].q.stash matches Some((x, p))
        && x == d && new.slots[c].addrs.contains_key(p) && new.slots[c].addrs[p] == from)
}

/// ... a datagram.
#[verifier::spinoff_prover]
proof fn lemma_datagram_stash(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, c: ConnId)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
    ensures
        new.slots[c].q.stash == old.slots[c].q.stash || new.slots[c].q.stash is None || keeps_new(old, Unit::Datagram { d, from, now, rnd }, new, c),
        addrs_grew(old.slots[c].addrs, new.slots[c].addrs),
{
    let u = Unit::Datagram { d, from, now, rnd };
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    match shell_route(old, d, from) {
        SpecRoute::Existing(e) => {
            if e == c && delivered(old, c, d, from, now, rnd, new) {
                let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                    path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(a, d, path, now, rnd, b, ev);
                lemma_receive_rx(a, d, path, now, rnd, b, ev);
            } else {
                assert(new.slots[c] == old.slots[c]);
            }
        },
        SpecRoute::Reset(e) if e == c => {
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(a, tail, now, b, ev);
            lemma_reset_rx(a, tail, now, b, ev);
        },
        SpecRoute::NewInitial => {
            assert(initial_ok(old, d, from, now, rnd, new));
            assert(new.slots[c] == old.slots[c]);
        },
        _ => {
            assert(new.slots[c] == old.slots[c]);
        },
    }
}

/// A unit leaves a connection the datagram it kept, or none, or has it keep the one it was given; and no path moves.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_stash(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
    ensures
        new.slots[c].q.stash == old.slots[c].q.stash || new.slots[c].q.stash is None || keeps_new(old, u, new, c),
        addrs_grew(old.slots[c].addrs, new.slots[c].addrs),
{
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    match u {
        Unit::Datagram { d, from, now, rnd } => lemma_datagram_stash(old, d, from, now, rnd, new, c),
        Unit::Told { c: e, d, from, now } => {
            if e == c {
                let tail = d.subrange(d.len() - 16, d.len() as int);
                let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(a, tail, now, b, ev);
                lemma_reset_rx(a, tail, now, b, ev);
            }
        },
        Unit::Timer { now, rnd } => {
            let (e, ev) = choose|e: ConnId, ev: Seq<AppEvent>|
                old.timers.contains_key(e) && old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] timeout_step(
                    old.slots[e].q, now, rnd.conn, new.slots[e].q, ev) && units_frame(old, new, Some(e)) && new.slots[e].addrs == old.slots[e].addrs;
            if e == c {
                lemma_timeout_rx(a, now, rnd.conn, b, ev);
            }
        },
        Unit::Pump { now, rnd } => {
            let (e, ev, prog) = choose|e: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
                old.backlog.contains(e) && old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] pump_step(
                    old.slots[e].q, now, rnd, new.slots[e].q, ev, prog) && units_frame(old, new, Some(e)) && new.slots[e].addrs == old.slots[e].addrs;
            if e == c {
                lemma_pump_rx(a, now, rnd, b, ev, prog);
            }
        },
        Unit::Transmit { slot, now } => {
            assert(sent_ok(old, slot, now, new));
            if slot == c {
                lemma_chain_ends(old, c, now, new);
            }
        },
        Unit::Slot { c: e } => {
            if e == c {
                lemma_call_rx(a, b);
            }
        },
        Unit::Part { c: e, end, now } => {
            if e == c {
                assert(part_step(a, end, now, b));
            }
        },
        _ => {},
    }
}

// =====================================================================================================================
// The run, as one atom: its quantifiers over the units, loose in a lemma of the ledger, ran it over the cap
// =====================================================================================================================

/// A server's run of `h`.
#[verifier::opaque]
pub open spec fn told_run(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units)
}

/// What the ledger reads of unit `k` of it.
pub proof fn lemma_run_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        told_run(h, cfg, run, units),
        0 <= k < units.len(),
    ensures
        unit_ok(run[k], units[k], run[k + 1]),
        unit_turn(run[k], units[k]),
        run[k].hist.is_prefix_of(run[k + 1].hist),
        world_ok(run[k], led_of(run, units, k).0),
        world_ok(run[k + 1], led_of(run, units, k + 1).0),
        grows(led_of(run, units, k).0.ls, led_of(run, units, k + 1).0.ls),
        led_of(run, units, k + 1) == led_next(run[k], units[k], run[k + 1], place_of(run, units, k), led_of(run, units, k)),
        conns_fine(run[k], units[k]),
{
    hide(server_ok_run);
    reveal(told_run);
    lemma_led_step(h, cfg, run, units, k);
    crate::reset_drain::lemma_conns_inv(h, cfg, run, units, k);
}

/// And of view `k`.
pub proof fn lemma_run_view(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        told_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        run[k].hist.is_prefix_of(h),
        run[0].hist == seq![Ev::Start { cfg }],
{
    hide(server_ok_run);
    reveal(told_run);
    crate::client_reset::lemma_prefixed(h, cfg, run, units, k);
}

pub proof fn lemma_run_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        told_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        life_like(h, run[k], led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]], run[k].slots[c].q),
{
    hide(server_ok_run);
    reveal(told_run);
    crate::client_reset::lemma_view_told(h, cfg, run, units, k, c);
}

pub proof fn lemma_run_turn(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        told_run(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram,
        run[k].hist.len() > 0,
    ensures
        crate::came::turn_at(run[k].hist, place_of(run, units, k).0),
{
    hide(server_ok_run);
    reveal(told_run);
    crate::client_reset::lemma_unit_turn(h, cfg, run, units, k);
}

// =====================================================================================================================
// The datagram of a `Told`
// =====================================================================================================================

/// No history of a run is shorter than its first.
pub proof fn lemma_hist_len(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        told_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        run[0].hist.len() <= run[k].hist.len(),
    decreases k,
{
    if k > 0 {
        lemma_hist_len(h, cfg, run, units, k - 1);
        lemma_hist_step(h, cfg, run, units, k - 1);
    }
}

/// Nor than the one before it (apart for the rlimit: what the unit's step says is not needed here).
#[verifier::spinoff_prover]
proof fn lemma_hist_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        told_run(h, cfg, run, units),
        0 <= k < units.len(),
    ensures
        run[k].hist.len() <= run[k + 1].hist.len(),
{
    hide(unit_ok);
    lemma_run_step(h, cfg, run, units, k);
}

/// From the datagram's unit to the `Told`, the history stands.
proof fn lemma_hist_stands(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, m: int)
    requires
        told_run(h, cfg, run, units),
        0 <= i < m <= units.len(),
        forall|x: int| i < x < m ==> #[trigger] units[x] is Slot,
    ensures
        run[m].hist == run[i + 1].hist,
    decreases m,
{
    if m > i + 1 {
        lemma_hist_stands(h, cfg, run, units, i, m - 1);
        assert(units[m - 1] is Slot);
        lemma_run_step(h, cfg, run, units, m - 1);
    }
}

/// The datagram's unit that the `Told` at `k` follows.
#[verifier::spinoff_prover]
proof fn lemma_told_behind(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int) -> (d: int)
    requires
        told_run(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Told,
    ensures
        0 <= d < k,
        told_follows_at(run, units, k, d),
{
    assert(told_follows(run, units, k)) by {
        reveal(told_run);
        assert(all_follow(run, units));
    }
    reveal(told_follows);
    choose|d: int| 0 <= d < k && #[trigger] told_follows_at(run, units, k, d)
}

/// The unit that took up the datagram of the `Told` at `k`: its history ends where the `Told`'s does.
#[verifier::spinoff_prover]
pub proof fn lemma_told_unit_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int) -> (d: int)
    requires
        told_run(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Told,
    ensures
        0 <= d < k,
        told_follows_at(run, units, k, d),
        run[d + 1].hist == run[k].hist,
        run[k].hist == run[d].hist.push(run[k].hist.last()),
        run[k].hist.last() is Recv,
{
    let d = lemma_told_behind(h, cfg, run, units, k);
    lemma_hist_stands(h, cfg, run, units, d, k);
    lemma_run_step(h, cfg, run, units, d);
    lemma_due_recv(run[d], units[d], run[d + 1]);
    d
}

/// A datagram's unit that leaves a connection due logs the datagram and nothing more.
#[verifier::spinoff_prover]
proof fn lemma_due_recv(old: SpecServer, u: Unit, new: SpecServer)
    requires
        unit_ok(old, u, new),
        u is Datagram,
        tell_due(old, u->Datagram_d, u->Datagram_from, new) is Some,
    ensures
        new.hist == old.hist.push(new.hist.last()),
        new.hist.last() is Recv,
{
    let (x, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    let b = told_pair(old, x, from)->Some_0.0;
    assert(shell_route(old, x, from) == SpecRoute::Existing(b));
    assert(dispatch_ok(old, x, from, now, rnd, new));
}

// =====================================================================================================================
// What no life takes
// =====================================================================================================================

/// No life takes `h[at]`, and a connection that was given it keeps no datagram.
#[verifier::opaque]
pub open spec fn clean(s: SpecServer, w: World, at: int) -> bool {
    &&& forall|x: int, m: int| 0 <= x < w.ls.len() && 0 <= m < w.ls[x].acts.len() ==> !#[trigger] takes(w.ls[x].acts[m], at)
    &&& forall|c: ConnId| #[trigger] w.who.contains_key(c) && w.owner.contains_key(at) && w.owner[at] == w.who[c] ==> s.slots[c].q.stash is None
}

/// Entries that are no packet make no act that takes a datagram.
proof fn lemma_log_none(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat)
    requires
        0 <= n,
        k <= log.len(),
        !entry_new(log.take(n), log),
    ensures
        forall|i: int, b: int| 0 <= i < log_acts(log, n, k, at, r, m).len() ==> !#[trigger] takes(log_acts(log, n, k, at, r, m)[i], b),
    decreases k,
{
    if !(k <= n || k <= 0) {
        lemma_log_none(log, n, k - 1, at, r, m);
        let xs = log_acts(log, n, k - 1, at, r, m);
        if kept(log[k - 1]) {
            let x = act_of(log[k - 1], at, r, seen_acts(log, n, log[k - 1], m));
            let ys = xs.push(x);
            assert(log_acts(log, n, k, at, r, m) == ys);
            assert(!(log[k - 1] is Got) && !(log[k - 1] is Bad));
            assert forall|i: int, b: int| 0 <= i < ys.len() implies !#[trigger] takes(ys[i], b) by {
                if i < xs.len() {
                    assert(!takes(xs[i], b));
                }
            }
        }
    }
}

/// What the connection `b` that a datagram's unit leaves due logged of the datagram: no packet, and it did not start draining (`mark_stood`).
#[verifier::spinoff_prover]
proof fn lemma_due_marks(old: SpecServer, u: Unit, new: SpecServer) -> (b: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        u is Datagram,
        tell_due(old, u->Datagram_d, u->Datagram_from, new) is Some,
    ensures
        old.slots.contains_key(b) && new.slots.contains_key(b),
        b == told_pair(old, u->Datagram_d, u->Datagram_from)->Some_0.0,
        shell_route(old, u->Datagram_d, u->Datagram_from) == SpecRoute::Existing(b),
        ({
            let got = delivered(old, b, u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd, new);
            let (p, q) = (old.slots[b].q, new.slots[b].q);
            &&& !got ==> p == q
            &&& got ==> !entry_new(p.log, q.log) && q.log.take(p.log.len() as int) == p.log && (q.h3s.conn.v_phase_spec() is Draining
                ==> p.h3s.conn.v_phase_spec() is Draining)
        }),
{
    let (x, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    let b = told_pair(old, x, from)->Some_0.0;
    assert(shell_route(old, x, from) == SpecRoute::Existing(b));
    assert(old.slots.contains_key(b) && new.slots.contains_key(b));
    let (p, q) = (old.slots[b].q, new.slots[b].q);
    assert(dispatch_ok(old, x, from, now, rnd, new));
    assert(crate::dropped::slot_sound(p)) by {
        reveal(crate::dropped::slots_sound);
    }
    assert(quictls::api::qs_inv(p) && quic::api::conn::conn_inv(p.v_conn_spec())) by {
        reveal(crate::dropped::slot_sound);
    }
    if delivered(old, b, x, from, now, rnd, new) {
        let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
            path_of(old.slots[b], from, path, new.slots[b]) && #[trigger] receive_step(p, x, path, now, rnd, q, ev);
        quictls::told_marks::lemma_receive_marks(p, x, path, now, rnd, q, ev);
        assert(took_none(p, q));
        assert(log_ext(p.log, q.log));
        assert(q.log.take(p.log.len() as int) =~= p.log) by {
            reveal(quictls::api_spec::qs_held::log_ext);
        }
    }
    b
}

/// The same of an act said at the unit's end (apart for the rlimit): only a reset takes a datagram, and none is said.
#[verifier::spinoff_prover]
proof fn lemma_clean_said(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led, b: ConnId, y: int, i: int)
    requires
        world_ok(old, r.0),
        unit_ok(old, u, new),
        u is Datagram,
        grows(r.0.ls, led_next(old, u, new, p, r).0.ls),
        old.slots.contains_key(b) && new.slots.contains_key(b),
        r.0.who.contains_key(b),
        ({
            let got = delivered(old, b, u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd, new);
            let (a, c) = (old.slots[b].q, new.slots[b].q);
            &&& !got ==> a == c
            &&& got ==> !entry_new(a.log, c.log) && c.log.take(a.log.len() as int) == a.log && (c.h3s.conn.v_phase_spec() is Draining
                ==> a.h3s.conn.v_phase_spec() is Draining)
        }),
        shell_route(old, u->Datagram_d, u->Datagram_from) == SpecRoute::Existing(b),
        0 <= y < led_next(old, u, new, p, r).0.ls.len(),
        0 <= i < led_next(old, u, new, p, r).0.ls[y].acts.len(),
        moved_next(old, u, new, r.0).ls[y].acts.len() <= i,
        !(y < r.0.ls.len() && i < r.0.ls[y].acts.len()),
    ensures
        !takes(led_next(old, u, new, p, r).0.ls[y].acts[i], old.hist.len() as int),
{
    let (w, w2) = (r.0, led_next(old, u, new, p, r).0);
    let (x, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    let n = old.hist.len() as int;
    let z = acts_next(old, u, new, w);
    assert(z.ls.len() == w2.ls.len() && z.who == w2.who && z.owner == w2.owner && forall|y: int| 0 <= y < z.ls.len() ==> #[trigger] z.ls[y].acts
        == w2.ls[y].acts) by {
        reveal(led_next);
    }
    let (a, q) = (old.slots[b].q, new.slots[b].q);
    let got = delivered(old, b, x, from, now, rnd, new);
    lemma_moved(old, u, new, w);
    let m = moved_next(old, u, new, w);
    assert(said_on(m.ls[y], z.ls[y]));
    if takes(w2.ls[y].acts[i], n) {
        lemma_new_takes(old, u, new, w, y, i, n);
        assert(z.ls[y] == said_next(old, u, new, m).ls[y]) by {
            reveal(acts_next);
        }
        lemma_said_of(old, u, new, m, y);
        assert(led(m, y));
        let c = leader(m, y);
        let (o, v, t, a0) = (conn_in(old, c), new.slots[c].q, taken_up(old, u, new), m.ls[y].acts);
        let k0 = i - a0.len();
        assert(z.ls[y].acts[i] == said_acts(o, v, a0, t)[k0]);
        lemma_said_kind(o, v, a0, t);
        assert(is_said(said_acts(o, v, a0, t)[k0]));
        assert(said_acts(o, v, a0, t)[k0] is Reset);
        lemma_said_reset(o, v, a0, t, k0);
        assert(reset_now(o, v, t->Some_0.1));
        assert(dispatch_ok(old, x, from, now, rnd, new));
        assert(c == b);
        assert(false);
    }
}

/// The same of an act the datagram adds, before what was said.
#[verifier::spinoff_prover]
proof fn lemma_clean_heard(old: SpecServer, u: Unit, new: SpecServer, w: World, b: ConnId, y: int, i: int)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        u is Datagram,
        old.slots.contains_key(b) && new.slots.contains_key(b),
        w.who.contains_key(b),
        ({
            let got = delivered(old, b, u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd, new);
            let (a, c) = (old.slots[b].q, new.slots[b].q);
            &&& !got ==> a == c
            &&& got ==> !entry_new(a.log, c.log) && c.log.take(a.log.len() as int) == a.log && (c.h3s.conn.v_phase_spec() is Draining
                ==> a.h3s.conn.v_phase_spec() is Draining)
        }),
        shell_route(old, u->Datagram_d, u->Datagram_from) == SpecRoute::Existing(b),
        0 <= y < moved_next(old, u, new, w).ls.len(),
        0 <= i < moved_next(old, u, new, w).ls[y].acts.len(),
        !(y < w.ls.len() && i < w.ls[y].acts.len()),
    ensures
        !takes(moved_next(old, u, new, w).ls[y].acts[i], old.hist.len() as int),
{
    let (x, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    let n = old.hist.len() as int;
    let (a, q) = (old.slots[b].q, new.slots[b].q);
    let got = delivered(old, b, x, from, now, rnd, new);
    lemma_moved(old, u, new, w);
    let m = moved_next(old, u, new, w);
    reveal(moved_next);
    if got {
        let l = w.ls[w.who[b]];
        lemma_log_none(q.log, a.log.len() as int, q.log.len() as int, n, draw_ix(old.hist), l.acts.len());
        assert(y == w.who[b]);
        assert(m.ls[y].acts[i] == heard_more(l, a.log, q.log, n, draw_ix(old.hist))[i - l.acts.len()]);
    }
}

/// Filling the lives in moves none of their acts, and what the unit's end says of a life goes after them.
#[verifier::spinoff_prover]
proof fn lemma_clean_said_on(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led, y: int)
    requires
        0 <= y < led_next(old, u, new, p, r).0.ls.len(),
    ensures
        0 <= y < moved_next(old, u, new, r.0).ls.len(),
        led_next(old, u, new, p, r).0.ls[y].acts == acts_next(old, u, new, r.0).ls[y].acts,
        said_on(moved_next(old, u, new, r.0).ls[y], acts_next(old, u, new, r.0).ls[y]),
{
    let (z, w2) = (acts_next(old, u, new, r.0), led_next(old, u, new, p, r).0);
    lemma_led_same(old, u, new, p, r);
    lemma_moved(old, u, new, r.0);
}

/// The acts there were took none that came after them.
#[verifier::spinoff_prover]
proof fn lemma_clean_old(old: SpecServer, w: World, w2: World, y: int, i: int)
    requires
        world_ok(old, w),
        grows(w.ls, w2.ls),
        0 <= y < w.ls.len(),
        0 <= i < w.ls[y].acts.len(),
    ensures
        !takes(w2.ls[y].acts[i], old.hist.len() as int),
{
    assert(life_grows(w.ls[y], w2.ls[y]));
    assert(w2.ls[y].acts.take(w.ls[y].acts.len() as int)[i] == w.ls[y].acts[i]);
    assert(owns(old.hist, w.owner, w.ls[y], y));
}

/// An act that the unit leaves takes no datagram of one that names `b`, which logged no packet of it.
#[verifier::spinoff_prover]
proof fn lemma_clean_act(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led, b: ConnId, y: int, i: int)
    requires
        world_ok(old, r.0),
        unit_ok(old, u, new),
        u is Datagram,
        grows(r.0.ls, led_next(old, u, new, p, r).0.ls),
        old.slots.contains_key(b) && new.slots.contains_key(b),
        r.0.who.contains_key(b),
        ({
            let got = delivered(old, b, u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd, new);
            let (a, c) = (old.slots[b].q, new.slots[b].q);
            &&& !got ==> a == c
            &&& got ==> !entry_new(a.log, c.log) && c.log.take(a.log.len() as int) == a.log && (c.h3s.conn.v_phase_spec() is Draining
                ==> a.h3s.conn.v_phase_spec() is Draining)
        }),
        shell_route(old, u->Datagram_d, u->Datagram_from) == SpecRoute::Existing(b),
        0 <= y < led_next(old, u, new, p, r).0.ls.len(),
        0 <= i < led_next(old, u, new, p, r).0.ls[y].acts.len(),
    ensures
        !takes(led_next(old, u, new, p, r).0.ls[y].acts[i], old.hist.len() as int),
{
    hide(unit_ok);
    let (w, m, z) = (r.0, moved_next(old, u, new, r.0), acts_next(old, u, new, r.0));
    lemma_clean_said_on(old, u, new, p, r, y);
    if y < w.ls.len() && i < w.ls[y].acts.len() {
        lemma_clean_old(old, w, led_next(old, u, new, p, r).0, y, i);
    } else if i >= m.ls[y].acts.len() {
        lemma_clean_said(old, u, new, p, r, b, y, i);
    } else {
        assert(z.ls[y].acts[i] == m.ls[y].acts[i]);
        lemma_clean_heard(old, u, new, w, b, y, i);
    }
}

/// And who was given it keeps no datagram.
#[verifier::spinoff_prover]
proof fn lemma_clean_who(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led, b: ConnId, c: ConnId)
    requires
        world_ok(old, r.0),
        unit_ok(old, u, new),
        u is Datagram,
        tell_due(old, u->Datagram_d, u->Datagram_from, new) is Some,
        b == told_pair(old, u->Datagram_d, u->Datagram_from)->Some_0.0,
        r.0.who.contains_key(b),
        led_next(old, u, new, p, r).0.who.contains_key(c),
        led_next(old, u, new, p, r).0.owner.contains_key(old.hist.len() as int),
        led_next(old, u, new, p, r).0.owner[old.hist.len() as int] == led_next(old, u, new, p, r).0.who[c],
    ensures
        new.slots[c].q.stash is None,
{
    let (w, w2) = (r.0, led_next(old, u, new, p, r).0);
    let n = old.hist.len() as int;
    let z = acts_next(old, u, new, w);
    assert(z.ls.len() == w2.ls.len() && z.who == w2.who && z.owner == w2.owner && forall|y: int| 0 <= y < z.ls.len() ==> #[trigger] z.ls[y].acts
        == w2.ls[y].acts) by {
        reveal(led_next);
    }
    lemma_moved(old, u, new, w);
    reveal(moved_next);
    assert(!w.owner.contains_key(n));
    assert(w2.owner[n] == w.who[b]);
    assert(w.who.contains_key(c) && w.who[c] == w.who[b]);
}

/// So no life takes its datagram, and who was given it keeps none.
#[verifier::spinoff_prover]
proof fn lemma_clean_unit(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led)
    requires
        world_ok(old, r.0),
        unit_ok(old, u, new),
        unit_turn(old, u),
        u is Datagram,
        tell_due(old, u->Datagram_d, u->Datagram_from, new) is Some,
        grows(r.0.ls, led_next(old, u, new, p, r).0.ls),
    ensures
        clean(new, led_next(old, u, new, p, r).0, old.hist.len() as int),
{
    let (w, w2) = (r.0, led_next(old, u, new, p, r).0);
    let n = old.hist.len() as int;
    let b = lemma_due_marks(old, u, new);
    assert(w.who.contains_key(b)) by {
        assert(w.who.dom().contains(b));
    }
    assert forall|y: int, i: int| 0 <= y < w2.ls.len() && 0 <= i < w2.ls[y].acts.len() implies !#[trigger] takes(w2.ls[y].acts[i], n) by {
        lemma_clean_act(old, u, new, p, r, b, y, i);
    }
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) && w2.owner.contains_key(n) && w2.owner[n] == w2.who[c] implies new.slots[c].q.stash is None by {
        lemma_clean_who(old, u, new, p, r, b, c);
    }
    assert(clean(new, w2, n)) by {
        reveal(clean);
    }
}

/// The datagram's unit that leaves another to be told: no life takes its datagram.
#[verifier::spinoff_prover]
proof fn lemma_clean_datagram(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, d: int)
    requires
        told_run(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Told,
        0 <= d < k,
        told_follows_at(run, units, k, d),
    ensures
        clean(run[d + 1], led_of(run, units, d + 1).0, run[d].hist.len() as int),
{
    lemma_run_step(h, cfg, run, units, d);
    lemma_clean_unit(run[d], units[d], run[d + 1], place_of(run, units, d), led_of(run, units, d));
}

/// The shell's own call on a slot leaves it so.
#[verifier::spinoff_prover]
proof fn lemma_clean_slot(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, at: int)
    requires
        told_run(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Slot,
        0 <= at < run[k].hist.len(),
        clean(run[k], led_of(run, units, k).0, at),
    ensures
        clean(run[k + 1], led_of(run, units, k + 1).0, at),
{
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    let (r, r2) = (led_of(run, units, k), led_of(run, units, k + 1));
    let (w, w2) = (r.0, r2.0);
    let p = place_of(run, units, k);
    lemma_run_step(h, cfg, run, units, k);
    assert(r2 == led_next(old, u, new, p, r));
    let z = acts_next(old, u, new, w);
    assert(z.ls.len() == w2.ls.len() && z.who == w2.who && z.owner == w2.owner && forall|y: int| 0 <= y < z.ls.len() ==> #[trigger] z.ls[y].acts
        == w2.ls[y].acts) by {
        reveal(led_next);
    }
    reveal(clean);
    assert forall|y: int, i: int| 0 <= y < w2.ls.len() && 0 <= i < w2.ls[y].acts.len() implies !#[trigger] takes(w2.ls[y].acts[i], at) by {
        if y < w.ls.len() && i < w.ls[y].acts.len() {
            assert(life_grows(w.ls[y], w2.ls[y]));
            assert(w2.ls[y].acts.take(w.ls[y].acts.len() as int)[i] == w.ls[y].acts[i]);
            assert(!takes(w.ls[y].acts[i], at));
        } else if takes(w2.ls[y].acts[i], at) {
            assert(y < w.ls.len() || y >= w.ls.len());
            lemma_new_takes(old, u, new, w, y, i, at);
        }
    }
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) && w2.owner.contains_key(at) && w2.owner[at] == w2.who[c] implies new.slots[c].q.stash is None by {
        crate::attributed::lemma_owner_back(old, u, new, p, r, at);
        lemma_moved(old, u, new, w);
        reveal(moved_next);
        assert(w.who.contains_key(c) && w.who[c] == w2.who[c]);
        assert(old.slots.contains_key(c) && new.slots.contains_key(c)) by {
            assert(w.who.dom().contains(c));
            assert(w2.who.dom().contains(c));
        }
        lemma_unit_stash(old, u, new, c);
    }
}

/// So it is at the views after it, up to the `Told`.
proof fn lemma_clean_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, d: int, m: int)
    requires
        told_run(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Told,
        0 <= d < m <= k,
        told_follows_at(run, units, k, d),
        run[d].hist.len() < run[d + 1].hist.len(),
    ensures
        clean(run[m], led_of(run, units, m).0, run[d].hist.len() as int),
    decreases m,
{
    if m == d + 1 {
        lemma_clean_datagram(h, cfg, run, units, k, d);
    } else {
        lemma_clean_upto(h, cfg, run, units, k, d, m - 1);
        assert(units[m - 1] is Slot);
        lemma_hist_stands(h, cfg, run, units, d, m - 1);
        lemma_clean_slot(h, cfg, run, units, m - 1, run[d].hist.len() as int);
    }
}

/// When a `Told` comes, no life takes its datagram.
pub proof fn lemma_told_clean(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        told_run(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Told,
    ensures
        clean(run[k], led_of(run, units, k).0, run[k].hist.len() - 1),
{
    let d = lemma_told_unit_at(h, cfg, run, units, k);
    lemma_clean_upto(h, cfg, run, units, k, d, k);
}

// =====================================================================================================================
// A reset's datagram stays its life's alone
// =====================================================================================================================

/// An act of another life, after the unit, takes no datagram that reset life `j`.
#[verifier::spinoff_prover]
proof fn lemma_apart_act(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led, j: int, i: int, at: int, y: int, m: int)
    requires
        world_ok(old, r.0),
        world_ok(new, led_next(old, u, new, p, r).0),
        unit_ok(old, u, new),
        grows(r.0.ls, led_next(old, u, new, p, r).0.ls),
        0 <= j < r.0.ls.len(),
        0 <= i < r.0.ls[j].acts.len(),
        r.0.ls[j].acts[i] == (Act::Reset { at }),
        others_leave(r.0, j, at),
        none_kept(old, r.0, j, at),
        u is Told && at == old.hist.len() - 1 ==> clean(old, r.0, at),
        0 < at < old.hist.len(),
        0 <= y < led_next(old, u, new, p, r).0.ls.len(),
        0 <= m < led_next(old, u, new, p, r).0.ls[y].acts.len(),
        y != j,
    ensures
        !takes(led_next(old, u, new, p, r).0.ls[y].acts[m], at),
{
    let (w, w2) = (r.0, led_next(old, u, new, p, r).0);
    let n = old.hist.len() as int;
    let z = acts_next(old, u, new, w);
    assert(z.ls.len() == w2.ls.len() && z.who == w2.who && z.owner == w2.owner && forall|y: int| 0 <= y < z.ls.len() ==> #[trigger] z.ls[y].acts
        == w2.ls[y].acts) by {
        reveal(led_next);
    }
    if y < w.ls.len() && m < w.ls[y].acts.len() {
        assert(life_grows(w.ls[y], w2.ls[y]));
        assert(w2.ls[y].acts.take(w.ls[y].acts.len() as int)[m] == w.ls[y].acts[m]);
        assert(!takes(w.ls[y].acts[m], at));
    } else if takes(w2.ls[y].acts[m], at) {
        lemma_new_takes(old, u, new, w, y, m, at);
        if u is Told && at == n - 1 {
            reveal(clean);
            assert(takes(w.ls[j].acts[i], at));
        } else {
            assert(pumps_kept(old, u, new, w, y, at));
            let c = pumped(old, u, new).0;
            assert(owns(new.hist, w2.owner, w2.ls[y], y));
            crate::attributed::lemma_owner_back(old, u, new, p, r, at);
            assert(w.who.contains_key(c) && w.who[c] == y && old.slots.contains_key(c));
            let s = old.slots[c];
            if s.q.stash is Some {
                let x = choose|x: int| at < x && #[trigger] kept_at(old.hist, w.owner, y, s, x);
                assert(stash_told(old.hist, w.owner, y, s));
                lemma_stash_ix(old.hist, w.owner, y, s);
                assert(kept_last(old.hist, w.owner, y, s, stash_ix(old.hist, w.owner, y, s)));
            }
        }
    }
}

/// Filling the lives in moves none of their acts, nor who leads which.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_led_same(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led)
    ensures
        ({
            let (z, w2) = (acts_next(old, u, new, r.0), led_next(old, u, new, p, r).0);
            &&& z.ls.len() == w2.ls.len() && z.who == w2.who && z.owner == w2.owner
            &&& forall|y: int| 0 <= y < z.ls.len() ==> #[trigger] z.ls[y].acts == w2.ls[y].acts
        }),
{
    reveal(led_next);
}

/// What a unit leaves of who leads which life, and of whose each datagram was: the new one is the life's of the slot that may keep it.
#[verifier::spinoff_prover]
proof fn lemma_apart_who(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led, c: ConnId)
    requires
        world_ok(old, r.0),
        world_ok(new, led_next(old, u, new, p, r).0),
        unit_ok(old, u, new),
        led_next(old, u, new, p, r).0.who.contains_key(c),
        // no life born of this unit
        led_next(old, u, new, p, r).0.who[c] < r.0.ls.len(),
    ensures
        ({
            let (w, w2) = (r.0, led_next(old, u, new, p, r).0);
            &&& w.who.contains_key(c) && w.who[c] == w2.who[c]
            &&& old.slots.contains_key(c) && new.slots.contains_key(c)
            &&& old.hist.is_prefix_of(new.hist)
            &&& forall|e: int| w.owner.contains_key(e) ==> w2.owner.contains_key(e) && w2.owner[e] == #[trigger] w.owner[e]
            &&& keeps_new(old, u, new, c) ==> old.hist.len() < new.hist.len() && new.hist[old.hist.len() as int] == (Ev::Recv {
                now: u->Datagram_now,
                from: u->Datagram_from,
                bytes: u->Datagram_d,
            }) && w2.owner.contains_key(old.hist.len() as int) && w2.owner[old.hist.len() as int] == w2.who[c]
        }),
{
    hide(unit_ok);
    hide(dispatch_ok);
    hide(world_ok);
    let (w, w2) = (r.0, led_next(old, u, new, p, r).0);
    let n = old.hist.len() as int;
    let z = acts_next(old, u, new, w);
    lemma_led_same(old, u, new, p, r);
    lemma_moved(old, u, new, w);
    lemma_apart_moved(old, u, new, w, w2, c);
    assert forall|e: int| w.owner.contains_key(e) implies w2.owner.contains_key(e) && w2.owner[e] == #[trigger] w.owner[e] by {
        crate::lives::lemma_sub(w.owner, w2.owner, e);
    }
}

/// The same of any world `x` with the unit's owners and leaders.
#[verifier::spinoff_prover]
proof fn lemma_apart_moved(old: SpecServer, u: Unit, new: SpecServer, w: World, x: World, c: ConnId)
    requires
        world_ok(old, w),
        world_ok(new, x),
        unit_ok(old, u, new),
        x.who == moved_next(old, u, new, w).who,
        x.owner == moved_next(old, u, new, w).owner,
        x.who.contains_key(c),
        x.who[c] < w.ls.len(),
    ensures
        w.who.contains_key(c) && w.who[c] == x.who[c],
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.hist.is_prefix_of(new.hist),
        w.owner.submap_of(x.owner),
        keeps_new(old, u, new, c) ==> old.hist.len() < new.hist.len() && new.hist[old.hist.len() as int] == (Ev::Recv {
            now: u->Datagram_now,
            from: u->Datagram_from,
            bytes: u->Datagram_d,
        }) && x.owner.contains_key(old.hist.len() as int) && x.owner[old.hist.len() as int] == x.who[c],
{
    hide(unit_ok);
    hide(dispatch_ok);
    hide(world_ok);
    lemma_apart_same(old, u, new, w, x, c);
    lemma_apart_prefix(old, u, new);
    if keeps_new(old, u, new, c) {
        lemma_apart_new(old, u, new, w, c);
    }
    lemma_apart_owned(old, u, new, w);
}

/// The connection is the unit's life's before and after.
#[verifier::spinoff_prover]
proof fn lemma_apart_same(old: SpecServer, u: Unit, new: SpecServer, w: World, x: World, c: ConnId)
    requires
        world_ok(old, w),
        world_ok(new, x),
        x.who == moved_next(old, u, new, w).who,
        x.who.contains_key(c),
        x.who[c] < w.ls.len(),
    ensures
        w.who.contains_key(c) && w.who[c] == x.who[c],
        old.slots.contains_key(c) && new.slots.contains_key(c),
{
    assert(w.who.contains_key(c) && w.who[c] == x.who[c]) by {
        reveal(moved_next);
        reveal(world_ok);
    }
    reveal(world_ok);
    assert(w.who.dom().contains(c));
    assert(x.who.dom().contains(c));
}

/// A unit only adds to the history.
#[verifier::spinoff_prover]
proof fn lemma_apart_prefix(old: SpecServer, u: Unit, new: SpecServer)
    requires
        unit_ok(old, u, new),
    ensures
        old.hist.is_prefix_of(new.hist),
{
    reveal(dispatch_ok);
}

/// No datagram the run had changes hands.
#[verifier::spinoff_prover]
proof fn lemma_apart_owned(old: SpecServer, u: Unit, new: SpecServer, w: World)
    requires
        world_ok(old, w),
    ensures
        w.owner.submap_of(moved_next(old, u, new, w).owner),
{
    let w2 = moved_next(old, u, new, w);
    assert forall|e: int| #[trigger] w.owner.dom().contains(e) implies w2.owner.dom().contains(e) && w2.owner[e] == w.owner[e] by {
        assert(w.owner.contains_key(e));
        assert(0 <= e < old.hist.len());
        reveal(moved_next);
    }
}

/// ... and the datagram a slot may keep, new to the history, is that slot's life's.
#[verifier::spinoff_prover]
proof fn lemma_apart_new(old: SpecServer, u: Unit, new: SpecServer, w: World, c: ConnId)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        keeps_new(old, u, new, c),
        w.who.contains_key(c),
    ensures
        ({
            let n = old.hist.len() as int;
            let w2 = moved_next(old, u, new, w);
            &&& n < new.hist.len() && new.hist[n] == (Ev::Recv { now: u->Datagram_now, from: u->Datagram_from, bytes: u->Datagram_d })
            &&& w2.owner.contains_key(n) && w2.owner[n] == w.who[c]
        }),
{
    let n = old.hist.len() as int;
    let (x, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    assert(dispatch_ok(old, x, from, now, rnd, new));
    assert(new.hist == old.hist.push(Ev::Recv { now, from, bytes: x }));
    assert(moved_next(old, u, new, w).owner.contains_key(n) && moved_next(old, u, new, w).owner[n] == w.who[c]) by {
        reveal(moved_next);
        assert(!w.owner.contains_key(n));
        assert(vstd::set_lib::set_int_range(n, new.hist.len() as int).contains(n));
    }
}

/// Nor does another that was given it keep a datagram from before.
#[verifier::spinoff_prover]
proof fn lemma_apart_kept(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led, j: int, at: int, c: ConnId)
    requires
        world_ok(old, r.0),
        world_ok(new, led_next(old, u, new, p, r).0),
        unit_ok(old, u, new),
        none_kept(old, r.0, j, at),
        0 <= at < old.hist.len(),
        led_next(old, u, new, p, r).0.who.contains_key(c),
        led_next(old, u, new, p, r).0.who[c] != j,
        led_next(old, u, new, p, r).0.owner.contains_key(at),
        led_next(old, u, new, p, r).0.owner[at] == led_next(old, u, new, p, r).0.who[c],
        new.slots[c].q.stash is Some,
    ensures
        exists|x: int| at < x && #[trigger] kept_at(new.hist, led_next(old, u, new, p, r).0.owner, led_next(old, u, new, p, r).0.who[c], new.slots[c], x),
{
    let (w, w2) = (r.0, led_next(old, u, new, p, r).0);
    let n = old.hist.len() as int;
    crate::attributed::lemma_owner_back(old, u, new, p, r, at);
    assert(r.0.owner[at] < r.0.ls.len());
    lemma_apart_who(old, u, new, p, r, c);
    let y = w.who[c];
    let (a, b) = (old.slots[c], new.slots[c]);
    lemma_unit_stash(old, u, new, c);
    if keeps_new(old, u, new, c) {
        assert(kept_at(new.hist, w2.owner, y, b, n));
    } else {
        assert(b.q.stash == a.q.stash);
        assert(w.owner.contains_key(at) && w.owner[at] == w.who[c]);
        let x = choose|x: int| at < x && #[trigger] kept_at(old.hist, w.owner, y, a, x);
        assert(w.owner.contains_key(x));
        assert(w2.owner[x] == w.owner[x]);
        assert(new.hist[x] == old.hist[x]);
        assert(kept_at(new.hist, w2.owner, y, b, x));
    }
}

/// The `Reset` at `at` that life `j` had is still apart after unit `k`.
#[verifier::spinoff_prover]
pub proof fn lemma_apart_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int, i: int, at: int)
    requires
        told_run(h, cfg, run, units),
        0 <= k < units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
        0 <= i < led_of(run, units, k).0.ls[j].acts.len(),
        led_of(run, units, k).0.ls[j].acts[i] == (Act::Reset { at }),
        apart(run[k], led_of(run, units, k).0, j, at),
        0 < at < run[k].hist.len(),
    ensures
        apart(run[k + 1], led_of(run, units, k + 1).0, j, at),
{
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    let (r, r2) = (led_of(run, units, k), led_of(run, units, k + 1));
    let (w, w2) = (r.0, r2.0);
    let p = place_of(run, units, k);
    lemma_run_step(h, cfg, run, units, k);
    if u is Told && at == old.hist.len() - 1 {
        lemma_told_clean(h, cfg, run, units, k);
    }
    assert(others_leave(w, j, at) && none_kept(old, w, j, at)) by {
        reveal(apart);
    }
    assert forall|y: int, m: int| 0 <= y < w2.ls.len() && 0 <= m < w2.ls[y].acts.len() && y != j implies !#[trigger] takes(w2.ls[y].acts[m], at) by {
        lemma_apart_act(old, u, new, p, r, j, i, at, y, m);
    }
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) && w2.who[c] != j && w2.owner.contains_key(at) && w2.owner[at] == w2.who[c]
        && new.slots[c].q.stash is Some implies exists|x: int| at < x && #[trigger] kept_at(new.hist, w2.owner, w2.who[c], new.slots[c], x) by {
        lemma_apart_kept(old, u, new, p, r, j, at, c);
    }
    assert(apart(new, w2, j, at)) by {
        reveal(apart);
    }
}

} // verus!
