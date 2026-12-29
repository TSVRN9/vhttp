//! Which datagrams the new acts of a unit take (`master::takes`): the one the unit received, but for a pump, which opens the one its
//! connection kept, and for a `Unit::Told`, whose `Reset` is of the datagram the history ends in. `client_reset` needs it for a
//! `Reset` behind another connection's ID, whose datagram no other life may take.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::client_reset::{lemma_said_of, lemma_said_reset};
use crate::exact::*;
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
use quictls::api_spec::qs_step::{pump_step, receive_step, timeout_step};
use quictls::glue::TlsCall;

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
        old.hist.len() <= at || pumps_kept(old, u, new, w, j, at) || (u is Told && at == old.hist.len() - 1 && acts_next(old, u, new, w).ls[j].acts[i]
            == (Act::Reset { at })),
{
    hide(unit_ok);
    let m = moved_next(old, u, new, w);
    let w2 = acts_next(old, u, new, w);
    lemma_moved(old, u, new, w);
    assert(said_on(m.ls[j], w2.ls[j]));
    if i < m.ls[j].acts.len() {
        assert(w2.ls[j].acts[i] == m.ls[j].acts[i]);
        lemma_moved_takes(old, u, new, w, j, i, at);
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
    u matches Unit::Datagram { d, from, .. } && shell_route(old, d, from) == SpecRoute::Existing(c) && (new.slots[c].q.stash matches Some((x, p))
        && x == d && new.slots[c].addrs.contains_key(p) && new.slots[c].addrs[p] == from)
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
        Unit::Datagram { d, from, now, rnd } => {
            assert(dispatch_ok(old, d, from, now, rnd, new));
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
        },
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

} // verus!
