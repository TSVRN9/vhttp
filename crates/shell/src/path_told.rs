//! The path that a life's acts name is the one its connection is on (`master::on_path`, `pathed::road`; RFC 9000 §9.3, §9.3.2; carryovers
//! mm-rec-paths and mm-path-act). `roads.rs` says it after a packet that a connection has to follow; this file says it at every view. The acts
//! say where the connection goes: a packet that it follows, the end of a wait that it leaves the path for (`Act::Lapsed`), or
//! `Act::Path`. Nothing else moves the server's connection (`lemma_road_still`): RFC 9000 §9.3 has only a packet do it.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::{acts_next, led_of, moved_next, new_slot};
use crate::h3_told::lemma_moved;
use crate::home_unit::{acts_as, hears, lemma_pumped_is};
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::pathed::*;
use crate::amps::{amp_told, amps_told, slot_amp};
use crate::heard_step::{heard_ok, stash_told};
use crate::roads::*;
use crate::slot_paths::{addrs_apart, slot_on_paths, slots_on_paths};
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use h3::message::SpecResponse;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_paths::lemma_conn_paths;
use quic::datagram::PathId;
use quic::h3_server_api::SendError;
#[cfg(verus_keep_ghost)]
use quic::h3_server_api::h3s_next_req;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::path::timed;
use quic::route::{CidUpdate, ConnId};
#[cfg(verus_keep_ghost)]
use quic::route::SpecRoute;
#[cfg(verus_keep_ghost)]
use quictls::api::{qs_end_step, qs_goaway_step, qs_reset_step};
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
#[cfg(verus_keep_ghost)]
use quictls::path_still::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_link::rx_pkts;

verus! {

// =====================================================================================================================
// The acts
// =====================================================================================================================

/// None of the acts from the `n`th on says where the connection is.
pub open spec fn unsaid(a: Seq<Act>, n: int) -> bool {
    forall|i: int| n <= i < a.len() ==> !is_silent(#[trigger] a[i])
}

/// The first act apart, only a packet that the connection follows moves it.
proof fn lemma_went_is(h: Seq<Ev>, a: Seq<Act>, n: int)
    requires
        0 < n <= a.len(),
        unsaid(a, n),
    ensures
        on_path(h, a) == went(h, a, n, on_path(h, a.take(n))),
    decreases a.len(),
{
    if a.len() == n {
        assert(a.take(n) =~= a);
    } else {
        let b = a.drop_last();
        assert(b.take(n) =~= a.take(n));
        assert(!is_silent(a[a.len() - 1]));
        assert(unsaid(b, n)) by {
            assert forall|i: int| n <= i < b.len() implies !is_silent(#[trigger] b[i]) by {
                assert(b[i] == a[i]);
            }
        }
        lemma_went_is(h, b, n);
    }
}

/// Where no packet was opened, it stays.
pub proof fn lemma_still(h: Seq<Ev>, a: Seq<Act>, n: int)
    requires
        0 < n <= a.len(),
        unsaid(a, n),
        forall|i: int| n <= i < a.len() ==> !((#[trigger] a[i]) is Opened),
    ensures
        on_path(h, a) == on_path(h, a.take(n)),
    decreases a.len(),
{
    if a.len() == n {
        assert(a.take(n) =~= a);
    } else {
        let b = a.drop_last();
        assert(b.take(n) =~= a.take(n));
        assert(!is_silent(a[a.len() - 1]) && !(a[a.len() - 1] is Opened));
        assert forall|i: int| n <= i < b.len() implies !is_silent(#[trigger] b[i]) && !(b[i] is Opened) by {
            assert(b[i] == a[i]);
        }
        lemma_still(h, b, n);
    }
}

/// The act that `followed` puts in: right after the last packet, the only one of its kind, and the acts before it have the connection elsewhere.
#[verifier::spinoff_prover]
pub proof fn lemma_followed_off(h: Seq<Ev>, a: Seq<Act>, n: int, from: Addr, to: Addr, m: int)
    requires
        0 < n <= a.len(),
        unsaid(a, n),
        on_path(h, a.take(n)) == from,
        n <= m < followed(h, a, n, from, to).len(),
        followed(h, a, n, from, to)[m] is Path,
    ensures
        ({
            let g = followed(h, a, n, from, to);
            &&& n < m && g[m] == (Act::Path { to }) && g[m - 1] is Opened
            &&& on_path(h, g.take(m)) != to
            &&& forall|i: int| n <= i < g.len() && i != m ==> !is_silent(#[trigger] g[i])
            &&& forall|i: int| m <= i < g.len() ==> !((#[trigger] g[i]) is Opened)
        }),
{
    reveal(followed);
    let g = followed(h, a, n, from, to);
    let k = last_opened(a, n);
    lemma_last_opened(a, n);
    if g == a {
        assert(!is_silent(a[m]));
        return;
    }
    let y = Act::Path { to };
    assert(g[k] == y);
    assert forall|i: int| n <= i < g.len() && i != k implies !is_silent(#[trigger] g[i]) && (i > k ==> !(g[i] is Opened)) by {
        if i < k {
            assert(g[i] == a[i]);
        } else {
            assert(g[i] == a[i - 1]);
        }
    }
    assert(m == k);
    assert(g[k - 1] == a[k - 1]);
    assert(g.take(k) =~= a.take(k));
    lemma_went_is(h, a, n);
    assert forall|i: int| k <= i < a.len() implies !is_silent(#[trigger] a[i]) && !(a[i] is Opened) by {}
    lemma_still(h, a, k);
}

/// `Act::Path`, with no packet opened after it, says where it is.
proof fn lemma_turned_to(h: Seq<Ev>, a: Seq<Act>, i: int, to: Addr)
    requires
        0 < i <= a.len(),
        unsaid(a, i),
        forall|m: int| i <= m < a.len() ==> !((#[trigger] a[m]) is Opened),
    ensures
        on_path(h, turned(a, i, Act::Path { to })) == to,
{
    let b = turned(a, i, Act::Path { to });
    assert forall|m: int| i + 1 <= m < b.len() implies !is_silent(#[trigger] b[m]) && !(b[m] is Opened) by {
        assert(b[m] == a[m - 1]);
    }
    lemma_still(h, b, i + 1);
    assert(b.take(i + 1) =~= a.take(i).push(Act::Path { to }));
}

/// A unit's acts, `a` from the `n`th on, with what `pathed` says of the path in them, name the path to `to`, if the connection was on the path to
/// `from` that those before name; `quiet` is what the server owes: with no packet opened and no wait ended, it stays.
pub proof fn lemma_pathed_on(h: Seq<Ev>, a: Seq<Act>, n: int, of: ISet<Addr>, from: Addr, to: Addr)
    requires
        0 < n <= a.len(),
        unsaid(a, n),
        on_path(h, a.take(n)) == from,
        of == ISet::<Addr>::empty() && last_opened(a, n) == 0 ==> from == to,
        of != ISet::<Addr>::empty() ==> last_opened(a, n) == 0,
    ensures
        on_path(h, pathed(h, a, n, of, from, to)) == to,
{
    reveal(pathed);
    reveal(followed);
    lemma_last_opened(a, n);
    let i = last_opened(a, n);
    if of == ISet::<Addr>::empty() {
        lemma_went_is(h, a, n);
        if i > 0 {
            if went(h, a, n, from) != to {
                lemma_turned_to(h, a, i, to);
            }
        } else {
            lemma_still(h, a, n);
        }
    } else {
        let y = Act::Lapsed { of };
        let b = turned(a, n, y);
        assert forall|m: int| n + 1 <= m < b.len() implies !is_silent(#[trigger] b[m]) && !(b[m] is Opened) by {
            assert(b[m] == a[m - 1]);
        }
        if from != to {
            lemma_turned_to(h, b, n + 1, to);
        } else {
            lemma_still(h, b, n + 1);
            assert(b.take(n + 1) =~= a.take(n).push(y));
            assert(a.take(n).push(y).drop_last() =~= a.take(n));
        }
    }
}

/// The acts of a new life: every packet came from `x`.
pub proof fn lemma_begun_on(h: Seq<Ev>, a: Seq<Act>, x: Addr)
    requires
        a.len() > 0,
        a[0] is Opened || a[0] is Refused,
        unsaid(a, 0),
        forall|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Opened ==> ev_peer(h[a[i]->Opened_at]) == x,
        a[0] is Refused ==> ev_peer(h[a[0]->Refused_at]) == x,
    ensures
        on_path(h, a) == x,
    decreases a.len(),
{
    assert(a[a.len() - 1] == a.last());
    if a.len() > 1 {
        let b = a.drop_last();
        assert forall|i: int| 0 <= i < b.len() implies #[trigger] b[i] == a[i] by {}
        assert(unsaid(b, 0));
        lemma_begun_on(h, b, x);
    }
}

/// `pathed` reads of the history only where the packets came from.
pub proof fn lemma_pathed_hist(g: Seq<Ev>, h: Seq<Ev>, a: Seq<Act>, n: int, of: ISet<Addr>, from: Addr, to: Addr)
    requires
        forall|i: int| 0 <= i < a.len() && n <= i && (#[trigger] a[i]) is Opened ==> ev_peer(g[a[i]->Opened_at]) == ev_peer(h[a[i]->Opened_at]),
    ensures
        pathed(g, a, n, of, from, to) == pathed(h, a, n, of, from, to),
{
    reveal(pathed);
    reveal(followed);
    lemma_went_hist(g, h, a, n, from);
}

proof fn lemma_went_hist(g: Seq<Ev>, h: Seq<Ev>, a: Seq<Act>, n: int, from: Addr)
    requires
        forall|i: int| 0 <= i < a.len() && n <= i && (#[trigger] a[i]) is Opened ==> ev_peer(g[a[i]->Opened_at]) == ev_peer(h[a[i]->Opened_at]),
    ensures
        went(g, a, n, from) == went(h, a, n, from),
    decreases a.len(),
{
    if a.len() > 0 && a.len() > n {
        let b = a.drop_last();
        assert(a[a.len() - 1] == a.last());
        assert forall|i: int| 0 <= i < b.len() && n <= i && (#[trigger] b[i]) is Opened implies ev_peer(g[b[i]->Opened_at]) == ev_peer(h[b[i]->Opened_at]) by {
            assert(b[i] == a[i]);
        }
        lemma_went_hist(g, h, b, n, from);
    }
}

// =====================================================================================================================
// The server
// =====================================================================================================================

/// The slot sends where it did.
pub open spec fn stays_on(a: SpecSlot, b: SpecSlot) -> bool {
    b.addrs == a.addrs && road_id(b.q) == road_id(a.q)
}

/// The sends of a transmit unit, the first `i`.
proof fn lemma_chain_still(old: SpecServer, slot: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, i: int)
    requires
        sends_chain(old, slot, now, new, chain, paths),
        0 <= i < chain.len() - 1,
    ensures
        road_id(chain[i]) == road_id(old.slots[slot].q),
    decreases i,
{
    if i > 0 {
        lemma_chain_still(old, slot, now, new, chain, paths, i - 1);
        let e = new.hist[old.hist.len() + (i - 1)];
        assert(sent_at(new.hist, old.hist.len() as int, old.slots[slot], now, paths, chain, i - 1));
        lemma_still_transmit(chain[i - 1], now, chain[i], Some(paths[i - 1]), e->Sent_bytes);
    }
}

pub proof fn lemma_sends_still(old: SpecServer, c: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, c, now, new),
    ensures
        stays_on(old.slots[c], new.slots[c]),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    let k = new.hist.len() - old.hist.len();
    lemma_chain_still(old, c, now, new, chain, paths, k);
    if transmit_step(chain[k], now, chain[k + 1], None, Seq::empty()) {
        lemma_still_transmit(chain[k], now, chain[k + 1], None, Seq::empty());
    }
}

/// The shell's own calls.
pub proof fn lemma_calls_still(a: SpecSlot, b: SpecSlot)
    requires
        b.addrs == a.addrs,
        shell_moved(a.q, b.q) || exists|end: bool, now: u64| #[trigger] part_step(a.q, end, now, b.q),
    ensures
        stays_on(a, b),
{
    lemma_still_shell(a.q, b.q);
    if shell_answered(a.q, b.q) {
        let (id, r, fin, ev, rr) = choose|id: u64, r: SpecResponse, fin: bool, ev: Seq<AppEvent>, rr: Result<(), SendError>| #[trigger]
            respond_step(a.q, id, r, fin, b.q, ev, rr) && h3s_next_req(a.q.h3s, id) && rr != Err::<(), SendError>(SendError::Busy);
        assert(respond_step(a.q, id, r, fin, b.q, ev, rr));
    }
}

/// A datagram that is none of the slot's own, or resets it.
pub proof fn lemma_dgram_still(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, c: ConnId)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
        !(route_spec(old.route, d) == SpecRoute::Existing(c) && delivered(old, c, d, from, now, rnd, new)),
        old.slots.contains_key(c) && new.slots.contains_key(c),
    ensures
        stays_on(old.slots[c], new.slots[c]),
{
    match route_spec(old.route, d) {
        SpecRoute::Reset(e) if e == c => {
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(old.slots[c].q, tail, now, new.slots[c].q, ev);
            lemma_still_reset(old.slots[c].q, tail, now, new.slots[c].q, ev);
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

/// A timer: the connection left its path only if it gave up the challenge there, and then for another address.
proof fn lemma_timer_still(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        u is Timer,
        slots_on_paths(old) && slots_on_paths(new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.slots[c].addrs.contains_key(road_id(old.slots[c].q)),
        lapses(old, u, new, c) == ISet::<Addr>::empty(),
    ensures
        stays_on(old.slots[c], new.slots[c]),
{
    let (now, rnd) = (u->Timer_now, u->Timer_rnd);
    let (e, ev) = choose|e: ConnId, ev: Seq<AppEvent>|
        old.timers.contains_key(e) && old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] timeout_step(
            old.slots[e].q, now, rnd.conn, new.slots[e].q, ev) && units_frame(old, new, Some(e)) && new.slots[e].addrs == old.slots[e].addrs;
    if e == c {
        let (a, b) = (old.slots[c], new.slots[c]);
        let (p, q) = (road_id(a.q), road_id(b.q));
        lemma_still_timeout(a.q, now, rnd.conn, b.q, ev);
        if p != q {
            assert(slot_on_paths(a) && addrs_apart(a.addrs)) by {
                reveal(slots_on_paths);
            }
            lemma_conn_paths(a.q.v_conn_spec());
            lemma_conn_paths(b.q.v_conn_spec());
            assert(slot_on_paths(b)) by {
                reveal(slots_on_paths);
            }
            assert(b.addrs.dom().contains(q));
            assert(a.addrs.dom().contains(p));
            assert(unwaited(old, new, c, p));
            assert(a.addrs[p] != a.addrs[q]);
            assert(lapses(old, u, new, c).contains(a.addrs[p]));
        }
    } else {
        assert(new.slots[c] == old.slots[c]);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3
//# An endpoint only changes the address to which it sends packets in
//# response to the highest-numbered non-probing packet.
/// A unit in which slot `c` heard nothing and gave up no challenge leaves its connection where it is.
#[verifier::spinoff_prover]
pub proof fn lemma_road_still(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        !hears(old, u, new, c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        slots_on_paths(old) && slots_on_paths(new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        u is Timer ==> old.slots[c].addrs.contains_key(road_id(old.slots[c].q)),
        lapses(old, u, new, c) == ISet::<Addr>::empty(),
    ensures
        stays_on(old.slots[c], new.slots[c]),
{
    hide(delivered);
    reveal(hears);
    match u {
        Unit::Datagram { d, from, now, rnd } => lemma_dgram_still(old, d, from, now, rnd, new, c),
        Unit::Timer { .. } => lemma_timer_still(old, u, new, c),
        Unit::Pump { .. } => {
            lemma_pumped_is(old, u, new);
            assert(new.slots[c] == old.slots[c]);
        },
        Unit::Transmit { slot, now } => {
            assert(sent_ok(old, slot, now, new));
            if slot == c {
                lemma_sends_still(old, c, now, new);
            } else {
                assert(new.slots[c] == old.slots[c]);
            }
        },
        Unit::Slot { c: e } => if e == c {
            lemma_calls_still(old.slots[c], new.slots[c]);
        } else {
            assert(new.slots[c] == old.slots[c]);
        },
        Unit::Part { c: e, end, now } => if e == c {
            assert(part_step(old.slots[c].q, end, now, new.slots[c].q));
            lemma_calls_still(old.slots[c], new.slots[c]);
        } else {
            assert(new.slots[c] == old.slots[c]);
        },
        _ => {
            assert(new.slots[c] == old.slots[c]);
        },
    }
}

// =====================================================================================================================
// One unit
// =====================================================================================================================

/// A path that the connection holds is one the slot has the address of.
pub proof fn lemma_held(s: SpecServer, c: ConnId)
    requires
        slots_on_paths(s),
        s.slots.contains_key(c),
        s.slots[c].q.h3s.conn.paths.paths.has(road_id(s.slots[c].q)),
    ensures
        s.slots[c].addrs.contains_key(road_id(s.slots[c].q)),
{
    assert(slot_on_paths(s.slots[c])) by {
        reveal(slots_on_paths);
    }
    lemma_conn_paths(s.slots[c].q.h3s.conn);
    assert(s.slots[c].addrs.dom().contains(road_id(s.slots[c].q)));
}

/// A slot that has the address of the path its connection is on has it after the unit.
#[verifier::spinoff_prover]
proof fn lemma_held_on(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        slots_on_paths(old) && slots_on_paths(new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.slots[c].addrs.contains_key(road_id(old.slots[c].q)),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        new.slots[c].addrs.contains_key(road_id(new.slots[c].q)),
{
    if hears(old, u, new, c) {
        lemma_heard_held(old, u, new, c);
        lemma_held(new, c);
    } else if u is Timer {
        let (now, rnd) = (u->Timer_now, u->Timer_rnd);
        let (e, ev) = choose|e: ConnId, ev: Seq<AppEvent>|
            old.timers.contains_key(e) && old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] timeout_step(
                old.slots[e].q, now, rnd.conn, new.slots[e].q, ev) && units_frame(old, new, Some(e)) && new.slots[e].addrs == old.slots[e].addrs;
        if e == c {
            lemma_still_timeout(old.slots[c].q, now, rnd.conn, new.slots[c].q, ev);
            if road_id(new.slots[c].q) != road_id(old.slots[c].q) {
                lemma_held(new, c);
            }
        } else {
            assert(new.slots[c] == old.slots[c]);
        }
    } else {
        lemma_lapses_none(old, u, new, c);
        lemma_road_still(old, u, new, c);
    }
}

proof fn lemma_heard_held(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        hears(old, u, new, c),
    ensures
        new.slots[c].q.h3s.conn.paths.paths.has(road_id(new.slots[c].q)),
{
    reveal(hears);
    if let Unit::Datagram { d, from, now, rnd } = u {
        let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
            path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
        reveal(receive_step);
    } else {
        lemma_pumped_is(old, u, new);
        reveal(pump_step);
    }
}

/// Nor is a new one on another.
proof fn lemma_held_new(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        slots_on_paths(new),
        new.slots.contains_key(c) && !old.slots.contains_key(c),
    ensures
        new.slots[c].addrs.contains_key(road_id(new.slots[c].q)),
{
    let v = new.slots[c].q.h3s.conn;
    let _ = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    reveal(quictls::api_spec::qs_step::accepted_ok);
    assert(slot_on_paths(new.slots[c])) by {
        reveal(slots_on_paths);
    }
    lemma_conn_paths(v);
    assert(new.slots[c].addrs.dom().contains(road_id(new.slots[c].q)));
}

/// What one unit goes by.
#[verifier::opaque]
pub open spec fn on_facts(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>) -> bool {
    &&& unit_at(h, old, u, new, w, w2)
    &&& acts_as(w2, acts_next(old, u, new, w))
    &&& amps_told(h, old, w) && amps_told(h, new, w2)
    &&& heard_ok(old, w) && heard_ok(new, w2)
    &&& wholes(w.ls, fs)
    &&& wholes(w2.ls, whole_next(old, u, new, w, w2, fs))
    &&& slots_on_paths(old) && slots_on_paths(new)
    &&& old.hist.len() > 0
}

/// The slot heard its datagram and no packet opened: its connection did not move.
#[verifier::spinoff_prover]
proof fn lemma_heard_still(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        on_facts(h, old, u, new, w, w2, fs),
        w.who.contains_key(c) && w2.who.contains_key(c),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        hears(old, u, new, c),
        u is Datagram ==> old.slots[c].addrs.contains_key(road_id(old.slots[c].q)),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        last_opened(unpathed(old, u, new, w, w2, fs, c), fs[w.who[c]].len() as int) == 0,
    ensures
        road(new, c) == road(old, c),
{
    reveal(on_facts);
    let (p, q) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
    let gs = whole_next(old, u, new, w, w2, fs);
    let (j, n) = (w.who[c], fs[w.who[c]].len() as int);
    let a = unpathed(old, u, new, w, w2, fs, c);
    crate::home_rtt::lemma_same_who(h, old, u, new, w, w2, c);
    lemma_new_woven(old, u, new, w, w2, fs, h, c);
    lemma_last_opened(a, n);
    assert(world_ok(old, w) && world_ok(new, w2) && unit_ok(old, u, new)) by {
        reveal(unit_at);
    }
    lemma_plains_told(h, cfg, old, w, fs, c);
    lemma_plains_told(h, cfg, new, w2, gs, c);
    if on_road(old, new, c) {
        lemma_pathed_strip(new.hist, a, n, lapses(old, u, new, c), road(old, c), road(new, c));
    }
    lemma_plains_strip(a);
    lemma_plains_strip(gs[j]);
    lemma_plains_none(a, n);
    assert(a.take(n) == fs[j]);
    assert(plains(gs[j]) == plains(a));
    assert(rx_pkts(p).len() == p.rx_log.len() && rx_pkts(q).len() == q.rx_log.len());
    assert(q.rx_log.len() == p.rx_log.len());
    assert(p.rs is Some) by {
        reveal(amps_told);
        assert(slot_amp(h, old, w, c));
        reveal(amp_told);
    }
    let path = lemma_took_on(h, old, u, new, w, w2, c);
    assert(road_id(new.slots[c].q) == road_id(old.slots[c].q)) by {
        reveal(quic::api_spec::followed::rx_still);
    }
    lemma_addr_kept(old, u, new, c, road_id(old.slots[c].q));
}

/// A slot that hears a datagram keeps its addresses.
proof fn lemma_addr_kept(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, q: PathId)
    requires
        unit_ok(old, u, new),
        hears(old, u, new, c),
        u is Datagram ==> old.slots[c].addrs.contains_key(q),
    ensures
        new.slots[c].addrs[q] == old.slots[c].addrs[q],
{
    reveal(hears);
    if let Unit::Datagram { d, from, now, rnd } = u {
        let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
            path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
        assert(path_of(old.slots[c], from, path, new.slots[c]));
    } else {
        lemma_pumped_is(old, u, new);
    }
}

pub proof fn lemma_plains_none(a: Seq<Act>, n: int)
    requires
        0 <= n <= a.len(),
        forall|i: int| n <= i < a.len() ==> !((#[trigger] a[i]) is Opened),
    ensures
        plains(a) == plains(a.take(n)),
    decreases a.len(),
{
    if a.len() == n {
        assert(a.take(n) =~= a);
    } else {
        let b = a.drop_last();
        assert(b.take(n) =~= a.take(n));
        assert(!(a[a.len() - 1] is Opened));
        assert forall|i: int| n <= i < b.len() implies !((#[trigger] b[i]) is Opened) by {
            assert(b[i] == a[i]);
        }
        lemma_plains_none(b, n);
    }
}

/// The unit's datagram is the same in the history so far.
pub proof fn lemma_same_peer(h: Seq<Ev>, g: Seq<Ev>, at: int)
    requires
        g.is_prefix_of(h),
        0 <= at < g.len(),
    ensures
        g[at] == h[at],
{
    assert(h.take(g.len() as int)[at] == h[at]);
}

/// The datagram that slot `c` hears in a unit is in the history after it.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_ix(old: SpecServer, u: Unit, new: SpecServer, w: World, c: ConnId)
    requires
        unit_ok(old, u, new),
        old.hist.is_prefix_of(new.hist),
        heard_ok(old, w),
        old.hist.len() > 0,
        w.who.contains_key(c),
        hears(old, u, new, c),
    ensures
        0 <= unit_ix(old, u, w, c) < new.hist.len(),
{
    hide(delivered);
    reveal(hears);
    if u is Datagram {
        assert(dispatch_ok(old, u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd, new));
    } else {
        assert(stash_told(old.hist, w.owner, w.who[c], old.slots[c])) by {
            reveal(heard_ok);
        }
        crate::exact::lemma_stash_ix(old.hist, w.owner, w.who[c], old.slots[c]);
    }
}

/// One unit of a slot that was there.
#[verifier::spinoff_prover]
proof fn lemma_on_unit(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        on_facts(h, old, u, new, w, w2, fs),
        w.who.contains_key(c) && w2.who.contains_key(c),
        old.slots[c].addrs.contains_key(road_id(old.slots[c].q)),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        fs[w.who[c]].len() > 0,
        on_path(h, fs[w.who[c]]) == road(old, c),
    ensures
        whole_next(old, u, new, w, w2, fs)[w.who[c]].len() > 0,
        on_path(h, whole_next(old, u, new, w, w2, fs)[w.who[c]]) == road(new, c),
        new.slots[c].addrs.contains_key(road_id(new.slots[c].q)),
{
    let (j, n) = (w.who[c], fs[w.who[c]].len() as int);
    let a = unpathed(old, u, new, w, w2, fs, c);
    let of = lapses(old, u, new, c);
    assert(unit_at(h, old, u, new, w, w2) && acts_as(w2, acts_next(old, u, new, w)) && slots_on_paths(old) && slots_on_paths(new) && heard_ok(old, w) && old.hist.len()
        > 0) by {
        reveal(on_facts);
    }
    crate::home_rtt::lemma_same_who(h, old, u, new, w, w2, c);
    lemma_new_woven(old, u, new, w, w2, fs, h, c);
    lemma_last_opened(a, n);
    assert(world_ok(old, w) && unit_ok(old, u, new)) by {
        reveal(unit_at);
    }
    assert(old.slots.contains_key(c) && new.slots.contains_key(c));
    lemma_held_on(old, u, new, c);
    let on = hears(old, u, new, c);
    if on {
        assert(0 <= unit_ix(old, u, w, c) < new.hist.len()) by {
            lemma_unit_ix(old, u, new, w, c);
        }
        lemma_same_peer(h, new.hist, unit_ix(old, u, w, c));
    }
    lemma_pathed_hist(new.hist, h, a, n, of, road(old, c), road(new, c));
    assert(unsaid(a, n));
    if of != ISet::<Addr>::empty() {
        assert(u is Timer) by {
            if !(u is Timer) {
                lemma_lapses_none(old, u, new, c);
            }
        }
        assert(!on) by {
            reveal(hears);
        }
        if last_opened(a, n) > 0 {
            assert(a[last_opened(a, n) - 1] is Opened);
        }
    } else if last_opened(a, n) == 0 {
        if on {
            lemma_heard_still(h, cfg, old, u, new, w, w2, fs, c);
        } else {
            lemma_road_still(old, u, new, c);
        }
    }
    lemma_pathed_on(h, a, n, of, road(old, c), road(new, c));
    lemma_pathed_strip(new.hist, a, n, of, road(old, c), road(new, c));
}

/// Stripped of what `woven.rs` put in, a life that begins with none of it begins as it did.
pub proof fn lemma_strip_first(a: Seq<Act>)
    requires
        starts(a),
    ensures
        a.len() > 0 <==> strip(a).len() > 0,
        a.len() > 0 ==> strip(a)[0] == blank(a[0]),
    decreases a.len(),
{
    if a.len() == 1 {
        assert(strip(a.drop_last()).len() == 0);
    } else if a.len() > 1 {
        lemma_strip_first(a.drop_last());
    }
}

/// The acts of a new life are of the one datagram that it owns.
#[verifier::spinoff_prover]
pub proof fn lemma_new_acts(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, h: Seq<Ev>, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        acts_as(w2, acts_next(old, u, new, w)),
        w2.who.contains_key(c) && !w.who.contains_key(c),
    ensures
        w2.who[c] == w.ls.len(),
        w2.ls.len() == w.ls.len() + 1,
        u is Datagram && new.slots[c].addrs == Map::<PathId, Addr>::empty().insert(0, u->Datagram_from),
        new.hist.len() == old.hist.len() + 1 && ev_peer(new.hist[old.hist.len() as int]) == u->Datagram_from,
        ({
            let l = w2.ls[w2.who[c]];
            &&& ticks_ok(new.hist, l)
            &&& forall|i: int, at: int| 0 <= i < l.acts.len() && #[trigger] takes(l.acts[i], at) && !(l.acts[i] is Reset) ==> at == old.hist.len()
        }),
{
    let n = old.hist.len() as int;
    assert(world_ok(old, w) && world_ok(new, w2) && unit_ok(old, u, new) && old.hist.is_prefix_of(new.hist)) by {
        reveal(unit_at);
    }
    lemma_new_world(old, u, new, w, c);
    lemma_moved(old, u, new, w);
    let (j, l) = (w2.who[c], w2.ls[w2.who[c]]);
    assert(j == w.ls.len());
    assert(owns(new.hist, w2.owner, l, j) && ticks_ok(new.hist, l));
    lemma_owns_one(new.hist, w.owner, l, j, n, w.ls.len() as int);
}

/// What the unit that makes a slot does to the lives.
proof fn lemma_new_world(old: SpecServer, u: Unit, new: SpecServer, w: World, c: ConnId)
    requires
        unit_ok(old, u, new),
        world_ok(old, w),
        new.slots.contains_key(c) && !w.who.contains_key(c),
    ensures
        ({
            let m = moved_next(old, u, new, w);
            &&& m.who == w.who.insert(c, w.ls.len() as int)
            &&& m.owner == w.owner.insert(old.hist.len() as int, w.ls.len() as int)
            &&& m.ls.len() == w.ls.len() + 1
        }),
        u is Datagram && new.slots[c].addrs == Map::<PathId, Addr>::empty().insert(0, u->Datagram_from),
        new.hist.len() == old.hist.len() + 1 && ev_peer(new.hist[old.hist.len() as int]) == u->Datagram_from,
{
    assert(!old.slots.dom().contains(c));
    lemma_only_new(old, u, new, c);
    reveal(moved_next);
}

/// A life whose datagrams are its own, where it owns one alone.
proof fn lemma_owns_one(h: Seq<Ev>, o: Map<int, int>, l: Life, j: int, n: int, m: int)
    requires
        owns(h, o.insert(n, m), l, j),
        forall|at: int| #[trigger] o.contains_key(at) ==> o[at] < m,
        j == m,
    ensures
        forall|i: int, at: int| 0 <= i < l.acts.len() && #[trigger] takes(l.acts[i], at) && !(l.acts[i] is Reset) ==> at == n,
{
    assert forall|i: int, at: int| 0 <= i < l.acts.len() && #[trigger] takes(l.acts[i], at) && !(l.acts[i] is Reset) implies at == n by {
        if at != n {
            assert(o.contains_key(at));
        }
    }
}

/// Only a datagram's unit makes a slot, and one.
pub proof fn lemma_only_new(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        new.slots.contains_key(c) && !old.slots.contains_key(c),
    ensures
        u is Datagram && route_spec(old.route, u->Datagram_d) == SpecRoute::NewInitial && new.slots != old.slots,
        accepted(old, u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd, new),
        new.slots[c].addrs == Map::<PathId, Addr>::empty().insert(0, u->Datagram_from),
        new_slot(old, new) == c,
{
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            assert(dispatch_ok(old, d, from, now, rnd, new));
            assert(initial_ok(old, d, from, now, rnd, new));
        },
        Unit::Transmit { slot, now } => {
            assert(sent_ok(old, slot, now, new));
        },
        _ => {},
    }
}

/// Acts all of the datagram `n`, with recovery's woven in: they are still of it, and say nowhere where the connection is.
#[verifier::spinoff_prover]
pub proof fn lemma_woven_quiet(r: quic::api_spec::ld_run::LdRun, m: Map<PathId, Addr>, t: bool, xs: Seq<Act>, n: int)
    requires
        forall|i: int, at: int| 0 <= i < xs.len() && #[trigger] takes(xs[i], at) && !(xs[i] is Reset) ==> at == n,
    ensures
        ({
            let a = woven(r, m, t, 0, Seq::empty(), xs);
            forall|i: int| 0 <= i < a.len() ==> !is_silent(#[trigger] a[i]) && (a[i] is Opened ==> a[i]->Opened_at == n) && (a[i] is Refused ==> a[i]->Refused_at
                == n)
        }),
{
    let a = woven(r, m, t, 0, Seq::empty(), xs);
    let q = |y: Act| !is_silent(y) && (y is Opened ==> y->Opened_at == n) && (y is Refused ==> y->Refused_at == n);
    assert(crate::home_full::puts_all(xs, q)) by {
        reveal(crate::home_full::puts_all);
        assert forall|i: int, g: Seq<Act>| 0 <= i < xs.len() && !is_rec(xs[i]) implies q(#[trigger] moved(g, xs[i])) by {
            if let Act::Opened { at, .. } = xs[i] {
                assert(takes(xs[i], at));
            }
            if let Act::Refused { at, .. } = xs[i] {
                assert(takes(xs[i], at));
            }
        }
    }
    assert(crate::home_full::steps_all(r, m, 0, q)) by {
        reveal(crate::home_full::steps_all);
        assert forall|v: int, y: Act| 0 <= v < r.steps.len() && #[trigger] step_acts(r.at(v), r.steps[v].act, r.steps[v].to, m).contains(y) implies q(y) by {
            let ys = step_acts(r.at(v), r.steps[v].act, r.steps[v].to, m);
            lemma_step_rec(r.at(v), r.steps[v].act, r.steps[v].to, m);
            let i = choose|i: int| 0 <= i < ys.len() && ys[i] == y;
            assert(is_rec(ys[i]));
        }
    }
    crate::home_full::lemma_on_woven(r, m, t, 0, Seq::empty(), xs, q);
    assert forall|i: int| 0 <= i < a.len() implies q(#[trigger] a[i]) by {
        reveal(crate::home_full::goes_on);
    }
}

/// A life of the one datagram `n`, with recovery's acts woven in, is where that came from.
proof fn lemma_first_on(h: Seq<Ev>, g: Seq<Ev>, a: Seq<Act>, xs: Seq<Act>, l: Life, n: int, x: Addr)
    requires
        strip(a) == strip(xs) && starts(a) && starts(xs),
        l.acts == xs,
        ticks_ok(g, l),
        ev_peer(h[n]) == x,
        forall|i: int| 0 <= i < a.len() ==> !is_silent(#[trigger] a[i]) && (a[i] is Opened ==> a[i]->Opened_at == n) && (a[i] is Refused ==> a[i]->Refused_at == n),
    ensures
        a.len() > 0,
        on_path(h, a) == x,
{
    lemma_strip_first(a);
    lemma_strip_first(xs);
    assert(unsaid(a, 0));
    lemma_begun_on(h, a, x);
}

/// The unit that begins the life of slot `c`: the connection is on its one path.
#[verifier::spinoff_prover]
proof fn lemma_on_new(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        on_facts(h, old, u, new, w, w2, fs),
        w2.who.contains_key(c) && !w.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        whole_next(old, u, new, w, w2, fs)[w2.who[c]].len() > 0,
        on_path(h, whole_next(old, u, new, w, w2, fs)[w2.who[c]]) == road(new, c),
        new.slots[c].addrs.contains_key(road_id(new.slots[c].q)),
{
    assert(unit_at(h, old, u, new, w, w2) && acts_as(w2, acts_next(old, u, new, w)) && wholes(w2.ls, whole_next(old, u, new, w, w2, fs)) && slots_on_paths(new)) by {
        reveal(on_facts);
    }
    let j = w2.who[c];
    let n = old.hist.len() as int;
    let gs = whole_next(old, u, new, w, w2, fs);
    let a = gs[j];
    lemma_new_acts(old, u, new, w, w2, h, c);
    crate::home_rtt::lemma_next_pathed(h, old, u, new, w, w2, fs, c);
    assert(world_ok(old, w) && world_ok(new, w2) && new.hist.is_prefix_of(h) && unit_ok(old, u, new)) by {
        reveal(unit_at);
    }
    assert(new.slots.dom().contains(c) && !old.slots.dom().contains(c));
    lemma_held_new(old, u, new, c);
    let m = new.slots[c].addrs;
    let xs = w2.ls[j].acts;
    assert(xs.skip(0) =~= xs);
    lemma_woven_quiet(new.slots[c].q.h3s.conn.ld, m, u is Transmit, xs, n);
    assert(strip(a) == strip(xs) && starts(a) && starts(xs)) by {
        reveal(wholes);
    }
    lemma_same_peer(h, new.hist, n);
    assert(m.dom().contains(road_id(new.slots[c].q)));
    lemma_first_on(h, new.hist, a, xs, w2.ls[j], n, u->Datagram_from);
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// Every open connection is on the path that its life's acts name: `fs` are the whole acts at the view `s`.
#[verifier::opaque]
pub open spec fn paths_named(h: Seq<Ev>, s: SpecServer, w: World, fs: Seq<Seq<Act>>) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) && s.slots[c].q.h3s.conn.v_phase_spec() is Open ==> fs[w.who[c]].len() > 0 && on_path(h, fs[w.who[c]])
        == road(s, c) && s.slots[c].addrs.contains_key(road_id(s.slots[c].q))
}

/// One unit.
#[verifier::spinoff_prover]
proof fn lemma_named_unit(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>)
    requires
        on_facts(h, old, u, new, w, w2, fs),
        paths_named(h, old, w, fs),
    ensures
        paths_named(h, new, w2, whole_next(old, u, new, w, w2, fs)),
{
    reveal(paths_named);
    let gs = whole_next(old, u, new, w, w2, fs);
    assert(unit_at(h, old, u, new, w, w2)) by {
        reveal(on_facts);
    }
    assert(world_ok(old, w) && world_ok(new, w2)) by {
        reveal(unit_at);
    }
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) && new.slots[c].q.h3s.conn.v_phase_spec() is Open implies gs[w2.who[c]].len() > 0 && on_path(h, gs[w2.who[c]])
        == road(new, c) && new.slots[c].addrs.contains_key(road_id(new.slots[c].q)) by {
        assert(new.slots.dom().contains(c));
        if w.who.contains_key(c) {
            assert(old.slots.dom().contains(c));
            lemma_unit_before(h, old, u, new, w, w2, c);
            lemma_on_unit(h, cfg, old, u, new, w, w2, fs, c);
        } else {
            lemma_on_new(h, old, u, new, w, w2, fs, c);
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3
//# After changing the address to which it sends non-probing packets, an
//# endpoint can abandon any path validation for other addresses.
/// At every view of a run each open connection is on the path that its life's acts name.
#[verifier::spinoff_prover]
pub proof fn lemma_paths_named(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        paths_named(h, run[k], led_of(run, units, k).0, whole_of(run, units, k)),
    decreases k,
{
    hide(server_ok_run);
    hide(run_ok);
    if k == 0 {
        reveal(paths_named);
    } else {
        let i = k - 1;
        let (old, u, new) = (run[i], units[i], run[k]);
        let (w, w2) = (led_of(run, units, i).0, led_of(run, units, k).0);
        lemma_paths_named(h, cfg, run, units, i);
        lemma_road_facts(h, cfg, run, units, i);
        assert(run.len() == units.len() + 1) by {
            reveal(run_ok);
        }
        assert(on_facts(h, old, u, new, w, w2, whole_of(run, units, i))) by {
            reveal(on_facts);
            reveal(road_facts);
            crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, i);
            crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, k);
            crate::wrote::lemma_led_heard(h, cfg, run, units, i);
        }
        lemma_named_unit(h, cfg, old, u, new, w, w2, whole_of(run, units, i));
    }
}

} // verus!
