//! RFC 9000 §5.1.1 over the run: at every view an open connection short of a connection ID has a redraw armed
//! (`lemma_armed`), since no unit leaves one so that was not so before it (`quic::api_spec::conn_paths::v_armed_kept`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::theorem::*;

use quic::api_spec::conn_paths::{v_armed, v_armed_kept};
use quic::api_spec::conn_view::SpecConn;
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
use quic::route::{CidUpdate, ConnId};
use quic::route::SpecRoute;
use quictls::api::*;
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
use quictls::redraw::*;

verus! {

/// From `a` to `b`, the slot's connection is not left short with no redraw armed unless it was.
pub open spec fn kept(a: SpecQuicServer, b: SpecQuicServer) -> bool {
    v_armed_kept(a.h3s.conn, b.h3s.conn)
}

proof fn lemma_dgram_kept(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, c: ConnId)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
    ensures
        kept(old.slots[c].q, new.slots[c].q),
{
    match shell_route(old, d, from) {
        SpecRoute::Existing(e) if e == c && delivered(old, c, d, from, now, rnd, new) => {
            let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
            lemma_armed_receive(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
        },
        SpecRoute::Reset(e) if e == c => {
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(old.slots[c].q, tail, now, new.slots[c].q, ev);
            lemma_armed_reset(old.slots[c].q, tail, now, new.slots[c].q, ev);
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

proof fn lemma_call_kept(a: SpecQuicServer, b: SpecQuicServer)
    requires
        shell_moved(a, b),
    ensures
        kept(a, b),
{
    if exists|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(a, b, out) {
        let out = choose|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(a, b, out);
        lemma_armed_poll(a, b, out);
    } else if qs_retire_step(a, b) {
        lemma_armed_retire(a, b);
    } else if qs_count_step(a, b) {
        lemma_armed_count(a, b);
    } else {
        let (id, resp, fin, ev, r) = choose|id: u64, resp: h3::message::SpecResponse, fin: bool, ev: Seq<AppEvent>, r: Result<(), quic::h3_server_api::SendError>|
            #[trigger] respond_step(a, id, resp, fin, b, ev, r);
        lemma_armed_respond(a, id, resp, fin, b, ev, r);
    }
}

proof fn lemma_part_kept(a: SpecQuicServer, end: bool, now: u64, b: SpecQuicServer)
    requires
        part_step(a, end, now, b),
    ensures
        kept(a, b),
{
    if !end && a.h3s.started && conn_open(a) && exists|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(a, b, ev) {
        let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(a, b, ev);
        lemma_armed_goaway(a, b, ev);
    } else {
        lemma_armed_end(a, b, now);
    }
}

/// The states of a transmit's sends, one `transmit_step` each.
proof fn lemma_chain_kept(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, m: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        new.hist.len() >= old.hist.len(),
        0 <= m < chain.len(),
    ensures
        kept(chain[0], chain[m]),
    decreases m,
{
    if m > 0 {
        lemma_chain_kept(old, c, now, new, chain, paths, m - 1);
        let k = new.hist.len() - old.hist.len();
        let n0 = old.hist.len() as int;
        if m - 1 < k {
            assert(sent_at(new.hist, n0, old.slots[c], now, paths, chain, m - 1));
            let e = new.hist[n0 + m - 1];
            lemma_armed_transmit(chain[m - 1], now, chain[m], Some(paths[m - 1]), e->Sent_bytes);
        } else if chain[m] != chain[m - 1] {
            assert(m == k + 1);
            lemma_armed_transmit(chain[k], now, chain[k + 1], None, Seq::empty());
        }
    }
}

/// One unit on a slot there was.
proof fn lemma_unit_armed(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
    ensures
        kept(old.slots[c].q, new.slots[c].q),
{
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    match u {
        Unit::Datagram { d, from, now, rnd } => lemma_dgram_kept(old, d, from, now, rnd, new, c),
        Unit::Told { c: e, d, from, now } => if e == c {
            assert(crate::told_token::told_step(old, e, d, from, now, new));
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(a, tail, now, b, ev);
            lemma_armed_reset(a, tail, now, b, ev);
        },
        Unit::Timer { now, rnd } => {
            let (e, ev) = choose|e: ConnId, ev: Seq<AppEvent>|
                old.timers.contains_key(e) && old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] timeout_step(
                    old.slots[e].q, now, rnd.conn, new.slots[e].q, ev) && units_frame(old, new, Some(e));
            if e == c {
                lemma_armed_timeout(a, now, rnd.conn, b, ev);
            }
        },
        Unit::Pump { now, rnd } => {
            let (e, ev, prog) = choose|e: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
                old.backlog.contains(e) && old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] pump_step(
                    old.slots[e].q, now, rnd, new.slots[e].q, ev, prog) && units_frame(old, new, Some(e));
            if e == c {
                lemma_armed_pump(a, now, rnd, b, ev, prog);
            }
        },
        Unit::Transmit { slot, now } => if slot == c {
            let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, slot, now, new, chain, paths);
            lemma_chain_kept(old, c, now, new, chain, paths, chain.len() - 1);
        },
        Unit::Slot { c: e } => if e == c {
            lemma_call_kept(a, b);
        },
        Unit::Part { c: e, end, now } => if e == c {
            lemma_part_kept(a, end, now, b);
        },
        Unit::Told { c: e, d, from, now } => if e == c {
            assert(crate::told_token::told_step(old, e, d, from, now, new));
            let t = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(a, t, now, b, ev);
            lemma_armed_reset(a, t, now, b, ev);
        },
        _ => {},
    }
}

/// A connection is born owing none.
proof fn lemma_born_armed(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        new.slots.contains_key(c) && !old.slots.contains_key(c),
    ensures
        v_armed(new.slots[c].q.h3s.conn),
{
    let (d, now, r, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    lemma_armed_accept(d, 0, now, r, tp, new.slots[c].q, ev);
}

/// At every view, an open slot short of an ID has a redraw armed.
pub proof fn lemma_armed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        0 <= k < run.len(),
        run[k].slots.contains_key(c),
    ensures
        v_armed(run[k].slots[c].q.h3s.conn),
    decreases k,
{
    if k == 0 {
        assert(run[0].slots =~= Map::empty());
    } else {
        let (old, u, new) = (run[k - 1], units[k - 1], run[k]);
        assert(unit_ok(old, u, new) && unit_turn(old, u));
        if !old.slots.contains_key(c) {
            lemma_born_armed(old, u, new, c);
        } else {
            lemma_unit_armed(old, u, new, c);
            lemma_armed(h, cfg, run, units, k - 1, c);
        }
    }
}

} // verus!
