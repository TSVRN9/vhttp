//! Every connection ID a run gives out was made of a place in a random draw that no other ID has, in the same connection or in
//! another (master clause B, `ids_drawn_for`, `rand_apart`). `IdPlaces` says which place the ID of each number has: two IDs of one
//! unit have different ones since a connection's IDs differ, and no two units take the same pool (`draws.rs`). Its reset token is
//! the static key's (`theorem::tokens_sent`), so no two IDs of a run share one unless HMAC makes them equal.
#![allow(unused_imports)]
use vstd::imap::*;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::challenged::{lemma_leader, rank_of};
use crate::draws::*;
use crate::drawn::*;
#[cfg(verus_keep_ghost)]
use crate::io::rand_of;
use crate::io::RAND_POOL;
use crate::lives::*;
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::master_proof::lemma_tick_prefix;
use crate::outs::*;
use crate::theorem::*;
use crate::wrote::*;
use quic::conn::RAND_LEN;
#[cfg(verus_keep_ghost)]
use quic::conn::{packet_drawn, rand_cids};
use quic::datagram::{PathId, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
use quic::route::{ConnId, SpecRoute};
#[cfg(verus_keep_ghost)]
use quictls::api::{qs_goaway_step, qs_reset_step};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::qs_rand_cids;
#[cfg(verus_keep_ghost)]
use quictls::cids::{drew, lemma_accept_state};
#[cfg(verus_keep_ghost)]
use quictls::drawn::{draws_of, lemma_drew, lemma_drew_none};

verus! {

/// For each life, by its index: how many connection IDs it issued, and the place each has in the draws, as the event of the
/// history and the offset in it.
pub ghost struct IdPlaces {
    pub cnt: spec_fn(int) -> nat,
    pub loc: spec_fn(int, int) -> (int, int),
}

pub open spec fn issued(tk: IdPlaces, j: int, n: int) -> bool {
    0 <= n < (tk.cnt)(j)
}

/// The place of each connection ID of life `j`, by its sequence number.
pub open spec fn given_of(tk: IdPlaces, j: int) -> IMap<u64, (int, int)> {
    IMap::new(|n: u64| issued(tk, j, n as int), |n: u64| (tk.loc)(j, n as int))
}

/// No two connection IDs of the first `m` lives have one place, and each is before rank `bound`.
pub open spec fn id_places_apart(tk: IdPlaces, m: int, bound: int) -> bool {
    &&& forall|j: int, n: int| 0 <= j < m && #[trigger] issued(tk, j, n) ==> 0 <= (tk.loc)(j, n).0 && rank_of((tk.loc)(j, n)) < bound
    &&& forall|j: int, n: int, k: int, i: int|
        0 <= j < m && 0 <= k < m && #[trigger] issued(tk, j, n) && #[trigger] issued(tk, k, i) && (tk.loc)(j, n) == (tk.loc)(k, i) ==> j == k && n
            == i
}

/// Life `j` issued the connection IDs `g`, each made where `tk` says.
#[verifier::opaque]
pub open spec fn conn_ids(h: Seq<Ev>, tk: IdPlaces, j: int, g: Seq<Seq<u8>>) -> bool {
    &&& (tk.cnt)(j) == g.len()
    &&& forall|n: int| #[trigger] issued(tk, j, n) ==> id_made_at(h, g[n], (tk.loc)(j, n))
}

pub open spec fn ids_differ(q: SpecQuicServer) -> bool {
    draws_of(q).no_duplicates()
}

pub open spec fn id_places_told(s: SpecServer, w: World, tk: IdPlaces, bound: int) -> bool {
    &&& 0 <= bound <= 3 * s.hist.len()
    &&& id_places_apart(tk, w.ls.len() as int, bound)
    &&& forall|c: ConnId| #[trigger] w.who.contains_key(c) ==> conn_ids(s.hist, tk, w.who[c], draws_of(s.slots[c].q)) && ids_differ(
        s.slots[c].q,
    )
    &&& forall|j: int| 0 <= j < w.ls.len() ==> (#[trigger] w.ls[j]).ids == given_of(tk, j)
}

// =====================================================================================================================
// What a unit issues
// =====================================================================================================================

/// The draws slot `d` had issued.
pub open spec fn had(old: SpecServer, d: ConnId) -> Seq<Seq<u8>> {
    if old.slots.contains_key(d) {
        draws_of(old.slots[d].q)
    } else {
        Seq::empty()
    }
}

/// `g` is what slot `d` had issued, and new IDs, each at an offset of its own in the part `off.1` of the
/// draws in `old`'s history.
#[verifier::opaque]
pub open spec fn issued_more(old: SpecServer, d: ConnId, g: Seq<Seq<u8>>, off: (spec_fn(int) -> int, (int, int))) -> bool {
    let g0 = had(old, d);
    &&& g0.len() <= g.len()
    &&& forall|n: int| 0 <= n < g0.len() ==> #[trigger] g[n] == g0[n]
    &&& forall|n: int| g0.len() <= n < g.len() ==> id_made_at(old.hist, #[trigger] g[n], (off.1.0, (off.0)(n))) && rank_of(
        (off.1.0, (off.0)(n)),
    ) == rank(off.1)
    &&& forall|n: int, m: int| #![trigger g[n], g[m]] g0.len() <= n < g.len() && g0.len() <= m < g.len() && (off.0)(n) == (off.0)(m) ==> n == m
}

/// Only slot `c` issued any.
pub open spec fn unit_issued(old: SpecServer, new: SpecServer, c: Option<ConnId>, off: (spec_fn(int) -> int, (int, int))) -> bool {
    forall|d: ConnId| #[trigger] new.slots.contains_key(d) ==> {
        let q = new.slots[d].q;
        &&& old.slots.contains_key(d) && ids_differ(old.slots[d].q) || c == Some(d) ==> ids_differ(q)
        &&& if c == Some(d) {
            issued_more(old, d, draws_of(q), off)
        } else {
            old.slots.contains_key(d) && draws_of(q) == draws_of(old.slots[d].q)
        }
    }
}

/// The IDs `ks` have their places in part `at` of the draws, in the order of the ranges from offset `base` on.
pub open spec fn keys_at(h: Seq<Ev>, ks: Seq<Seq<u8>>, base: int, at: (int, int)) -> bool {
    &&& ks.len() <= 12
    &&& forall|j: int| 0 <= j < ks.len() ==> id_made_at(h, #[trigger] ks[j], (at.0, base + range_off(j))) && rank_of(
        (at.0, base + range_off(j)),
    ) == rank(at)
}

/// The work's.
proof fn lemma_work_keys(h: Seq<Ev>, rnd: SpecRand, at: (int, int))
    requires
        h.len() > 0 && h[0] is Start,
        work_drew(h, at.0, rnd),
        at.1 == 1,
    ensures
        keys_at(h, qs_rand_cids(rnd), RAND_POOL as int, at),
{
    let (p, p2) = choose|p: Seq<u8>, p2: Seq<u8>| half_at(h, at.0, false, p) && #[trigger] drawn_pool(p2, p) && rnd == rand_of(p2);
    let ks = qs_rand_cids(rnd);
    lemma_work_cid(p2, 0);
    assert forall|j: int| 0 <= j < ks.len() implies id_made_at(h, #[trigger] ks[j], (at.0, RAND_POOL + range_off(j))) && rank_of(
        (at.0, RAND_POOL + range_off(j)),
    ) == rank(at) by {
        lemma_range_drawn(h, at.0, false, p, p2, j);
        lemma_work_cid(p2, j);
    }
}

/// A timer's.
#[verifier::spinoff_prover]
proof fn lemma_timer_keys(h: Seq<Ev>, conn: Seq<u8>, at: (int, int))
    requires
        h.len() > 0 && h[0] is Start,
        at.1 == 0 || at.1 == 2,
        timer_drew(h, at.0, at.1 == 2, conn),
    ensures
        keys_at(h, rand_cids(conn), if at.1 == 2 { RAND_LEN as int } else { 0 }, at),
{
    let again = at.1 == 2;
    let o = if again { RAND_LEN as int } else { 0 };
    let (p, p2) = choose|p: Seq<u8>, p2: Seq<u8>| half_at(h, at.0, true, p) && #[trigger] drawn_pool(p2, p) && conn == p2.subrange(o, o + RAND_LEN);
    let ks = rand_cids(conn);
    lemma_timer_cid(p2, again, 0);
    assert(RAND_LEN == 129 && RAND_POOL == 579);
    assert forall|j: int| 0 <= j < ks.len() implies id_made_at(h, #[trigger] ks[j], (at.0, o + range_off(j))) && rank_of(
        (at.0, o + range_off(j)),
    ) == rank(at) by {
        let r = if again { j + 4 } else { j };
        lemma_range_drawn(h, at.0, true, p, p2, r);
        lemma_timer_cid(p2, again, j);
        assert(range_off(r) == o + range_off(j));
    }
}

/// A connection that issued draws of `ks`, its IDs all different.
proof fn lemma_issued_more(old: SpecServer, d: ConnId, q: SpecQuicServer, ks: Seq<Seq<u8>>, base: int, at: (int, int)) -> (off: (
    spec_fn(int) -> int,
    (int, int),
))
    requires
        keys_at(old.hist, ks, base, at),
        quic::conn::issued_from(had(old, d), draws_of(q), ks),
        ids_differ(q),
    ensures
        issued_more(old, d, draws_of(q), off),
        off.1 == at,
{
    reveal(issued_more);
    let (g0, g) = (had(old, d), draws_of(q));
    let which = |n: int| choose|j: int| 0 <= j < ks.len() && #[trigger] ks[j] == g[n];
    let place = |n: int| base + range_off(which(n));
    assert forall|n: int| g0.len() <= n < g.len() implies 0 <= which(n) < ks.len() && ks[which(n)] == #[trigger] g[n] by {
        assert(ks.contains(g[n]));
        let j = choose|j: int| 0 <= j < ks.len() && ks[j] == g[n];
        assert(0 <= j < ks.len() && ks[j] == g[n]);
    }
    assert forall|n: int| g0.len() <= n < g.len() implies id_made_at(old.hist, #[trigger] g[n], (at.0, place(n))) && rank_of((at.0, place(n)))
        == rank(at) by {
        assert(ks[which(n)] == g[n]);
    }
    assert forall|n: int, m: int| #![trigger g[n], g[m]] g0.len() <= n < g.len() && g0.len() <= m < g.len() && place(n) == place(m) implies n
        == m by {
        assert(ks[which(n)] == g[n] && ks[which(m)] == g[m]);
        let (a, b) = (which(n), which(m));
        assert(RAND_LEN == 129);
        assert(a == b);
        assert(g[n] == g[m]);
    }
    (place, at)
}

proof fn lemma_only_issued(old: SpecServer, new: SpecServer, c: ConnId, moved: bool, off: (spec_fn(int) -> int, (int, int)))
    requires
        units_frame(old, new, Some(c)),
        new.slots.contains_key(c) ==> {
            let q = new.slots[c].q;
            &&& if moved {
                ids_differ(q) && issued_more(old, c, draws_of(q), off)
            } else {
                old.slots.contains_key(c) && draws_of(q) == draws_of(old.slots[c].q)
            }
        },
    ensures
        unit_issued(old, new, if moved { Some(c) } else { None }, off),
{
    assert forall|d: ConnId| #[trigger] new.slots.contains_key(d) implies old.slots.contains_key(d) || d == c by {}
}

/// One of the units that draw, on a slot there was.
proof fn lemma_slot_issued(old: SpecServer, new: SpecServer, c: ConnId, ks: Seq<Seq<u8>>, base: int, at: (int, int)) -> (off: (
    spec_fn(int) -> int,
    (int, int),
))
    requires
        keys_at(old.hist, ks, base, at),
        units_frame(old, new, Some(c)),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        drew(old.slots[c].q, new.slots[c].q, ks),
        ids_differ(old.slots[c].q),
    ensures
        unit_issued(old, new, Some(c), off),
        off.1 == at,
{
    let off = lemma_issued_more(old, c, new.slots[c].q, ks, base, at);
    lemma_only_issued(old, new, c, true, off);
    off
}

/// ... to a connection that was there.
#[verifier::spinoff_prover]
proof fn lemma_existing_issued(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, at: (int, int), c: ConnId) -> (r: (Option<ConnId>,
    (spec_fn(int) -> int, (int, int))))
    requires
        old.hist.len() > 0 && old.hist[0] is Start,
        work_took(old.hist, at.0, rnd),
        rnd_taken(old, d, rnd),
        at.1 == 1,
        dispatch_ok(old, d, from, now, rnd, new),
        forall|c: ConnId| #[trigger] old.slots.contains_key(c) ==> ids_differ(old.slots[c].q),
        shell_route(old, d, from) == SpecRoute::Existing(c),
        old.slots.contains_key(c) && delivered(old, c, d, from, now, rnd, new),
    ensures
        unit_issued(old, new, r.0, r.1),
        r.1.1 == at,
{
    let given = exists|q: int| #[trigger] work_drew(old.hist, q, rnd);
    if given {
        let q = choose|q: int| #[trigger] work_drew(old.hist, q, rnd);
        lemma_one_draw(old.hist, q, at.0);
        lemma_work_keys(old.hist, rnd, at);
    }
    let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
        path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
    if given {
        lemma_drew(old.slots[c].q, new.slots[c].q, d, path, now, rnd, Seq::empty(), ev, (0, 0, 0));
        (Some(c), lemma_slot_issued(old, new, c, qs_rand_cids(rnd), RAND_POOL as int, at))
    } else {
        lemma_took_drew(old, d, path, now, rnd, new.slots[c].q, ev);
        (Some(c), lemma_slot_issued(old, new, c, Seq::empty(), 0, at))
    }
}

/// ... that begins a connection.
#[verifier::spinoff_prover]
proof fn lemma_accepted_issued(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, at: (int, int)) -> (r: (Option<ConnId>,
    (spec_fn(int) -> int, (int, int))))
    requires
        old.hist.len() > 0 && old.hist[0] is Start,
        work_took(old.hist, at.0, rnd),
        rnd_taken(old, d, rnd),
        at.1 == 1,
        dispatch_ok(old, d, from, now, rnd, new),
        forall|c: ConnId| #[trigger] old.slots.contains_key(c) ==> ids_differ(old.slots[c].q),
        shell_route(old, d, from) is NewInitial,
        accepted(old, d, from, now, rnd, new),
    ensures
        unit_issued(old, new, r.0, r.1),
        r.1.1 == at,
{
    let given = exists|q: int| #[trigger] work_drew(old.hist, q, rnd);
    if given {
        let q = choose|q: int| #[trigger] work_drew(old.hist, q, rnd);
        lemma_one_draw(old.hist, q, at.0);
        lemma_work_keys(old.hist, rnd, at);
    }
    let kr = rand_keyed(rnd, old.cfg.reset_key);
    lemma_keyed_ids(rnd, old.cfg.reset_key);
    let (c, tp, ev) = choose|c: ConnId, tp: quic::tp::TransportParams, ev: Seq<AppEvent>|
        new.slots.contains_key(c) && !old.slots.contains_key(c) && #[trigger] accepted_ok(d, 0, now, kr, tp, Some(new.slots[c].q), ev)
            && units_frame(old, new, Some(c));
    let q = new.slots[c].q;
    lemma_accept_state(d, 0, now, kr, tp, q, ev);
    let off = lemma_issued_more(old, c, q, qs_rand_cids(rnd), RAND_POOL as int, at);
    lemma_only_issued(old, new, c, true, off);
    (Some(c), off)
}

/// A datagram unit.
#[verifier::spinoff_prover]
proof fn lemma_datagram_issued(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, at: (int, int)) -> (r: (Option<ConnId>,
    (spec_fn(int) -> int, (int, int))))
    requires
        old.hist.len() > 0 && old.hist[0] is Start,
        work_took(old.hist, at.0, rnd),
        rnd_taken(old, d, rnd),
        at.1 == 1,
        dispatch_ok(old, d, from, now, rnd, new),
        forall|c: ConnId| #[trigger] old.slots.contains_key(c) ==> ids_differ(old.slots[c].q),
    ensures
        unit_issued(old, new, r.0, r.1),
        r.1.1 == at,
{
    let none = (|n: int| 0int, at);
    match shell_route(old, d, from) {
        SpecRoute::Existing(c) if old.slots.contains_key(c) && delivered(old, c, d, from, now, rnd, new) => {
            lemma_existing_issued(old, d, from, now, rnd, new, at, c)
        },
        SpecRoute::Reset(c) if old.slots.contains_key(c) => {
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(old.slots[c].q, tail, now, new.slots[c].q, ev);
            lemma_drew(old.slots[c].q, new.slots[c].q, tail, 0, now, rnd, Seq::empty(), ev, (0, 0, 0));
            (Some(c), lemma_slot_issued(old, new, c, Seq::empty(), 0, at))
        },
        SpecRoute::NewInitial if accepted(old, d, from, now, rnd, new) => {
            lemma_accepted_issued(old, d, from, now, rnd, new, at)
        },
        _ => {
            assert(new.slots == old.slots);
            (None, none)
        },
    }
}

/// One unit: the slot that issued connection IDs, if one did, with the draw the unit took.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_issued(old: SpecServer, u: Unit, new: SpecServer, at: (int, int)) -> (r: (Option<ConnId>, (spec_fn(int) -> int, (int, int))))
    requires
        old.hist.len() > 0 && old.hist[0] is Start,
        unit_ok(old, u, new),
        unit_turn(old, u),
        draws(u) ==> drew_at(old.hist, u, at),
        forall|c: ConnId| #[trigger] old.slots.contains_key(c) ==> ids_differ(old.slots[c].q),
    ensures
        unit_issued(old, new, r.0, r.1),
        r.0 is Some ==> draws(u),
        r.1.1 == at,
{
    let none = (|n: int| 0int, at);
    match u {
        Unit::Datagram { d, from, now, rnd } => lemma_datagram_issued(old, d, from, now, rnd, new, at),
        Unit::Told { c, d, from, now } => {
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(old.slots[c].q, tail, now, new.slots[c].q, ev);
            quictls::drawn::lemma_reset_drew_none(old.slots[c].q, tail, now, new.slots[c].q, ev);
            lemma_only_issued(old, new, c, false, none);
            (None, none)
        },
        Unit::Timer { now, rnd } => {
            let (c, ev) = choose|c: ConnId, ev: Seq<AppEvent>|
                old.timers.contains_key(c) && old.slots.contains_key(c) && new.slots.contains_key(c) && #[trigger] timeout_step(
                    old.slots[c].q, now, rnd.conn, new.slots[c].q, ev) && units_frame(old, new, Some(c));
            lemma_drew(old.slots[c].q, new.slots[c].q, Seq::empty(), 0, now, rnd, rnd.conn, ev, (0, 0, 0));
            lemma_timer_keys(old.hist, rnd.conn, at);
            (Some(c), lemma_slot_issued(old, new, c, rand_cids(rnd.conn), if at.1 == 2 { RAND_LEN as int } else { 0 }, at))
        },
        Unit::Pump { now, rnd } => {
            let (c, ev, prog) = choose|c: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
                old.backlog.contains(c) && old.slots.contains_key(c) && new.slots.contains_key(c) && #[trigger] pump_step(
                    old.slots[c].q, now, rnd, new.slots[c].q, ev, prog) && units_frame(old, new, Some(c));
            lemma_work_keys(old.hist, rnd, at);
            lemma_drew(old.slots[c].q, new.slots[c].q, Seq::empty(), 0, now, rnd, Seq::empty(), ev, prog);
            (Some(c), lemma_slot_issued(old, new, c, qs_rand_cids(rnd), RAND_POOL as int, at))
        },
        Unit::Transmit { slot, now } => {
            lemma_sent_issues(old, slot, now, new);
            lemma_only_issued(old, new, slot, false, none);
            (None, none)
        },
        Unit::Slot { c } => {
            if new.slots.contains_key(c) {
                lemma_drew_none(old.slots[c].q, new.slots[c].q);
            }
            lemma_only_issued(old, new, c, false, none);
            (None, none)
        },
        Unit::Part { c, end, now } => {
            lemma_drew_none(old.slots[c].q, new.slots[c].q);
            lemma_only_issued(old, new, c, false, none);
            (None, none)
        },
        _ => {
            assert(new.slots == old.slots);
            (None, none)
        },
    }
}

proof fn lemma_sent_issues(old: SpecServer, slot: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, slot, now, new),
    ensures
        draws_of(new.slots[slot].q) == draws_of(old.slots[slot].q),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, slot, now, new, chain, paths);
    lemma_chain_drawn(old, slot, now, new, chain, paths, chain.len() - 1);
}

// =====================================================================================================================
// The places, one unit on
// =====================================================================================================================

pub open spec fn issued_on(old: SpecServer, new: SpecServer, w: World, w2: World, tk: IdPlaces, off: (spec_fn(int) -> int, (int, int))) -> IdPlaces {
    IdPlaces {
        cnt: |j: int| if led(w2, j) { draws_of(new.slots[leader(w2, j)].q).len() } else { (tk.cnt)(j) },
        loc: |j: int, n: int| if j < w.ls.len() && issued(tk, j, n) { (tk.loc)(j, n) } else { (off.1.0, (off.0)(n)) },
    }
}

/// The unit `lemma_id_places_step` is about.
pub open spec fn id_places_on(old: SpecServer, new: SpecServer, w: World, w2: World, tk: IdPlaces, b: int, c: Option<ConnId>, off: (spec_fn(int) -> int, (int, int))) -> bool {
    &&& id_places_told(old, w, tk, b)
    &&& world_ok(old, w) && world_ok(new, w2)
    &&& carried(w, w2) && w.ls.len() <= w2.ls.len()
    &&& old.hist.is_prefix_of(new.hist)
    &&& unit_issued(old, new, c, off)
    &&& c is Some ==> 0 <= off.1.0 && b <= rank(off.1)
}

/// What a led life had, by its slot.
proof fn lemma_had(old: SpecServer, new: SpecServer, w: World, w2: World, tk: IdPlaces, b: int, c: Option<ConnId>, off: (spec_fn(int) -> int, (int, int)), d: ConnId)
    requires
        id_places_on(old, new, w, w2, tk, b, c, off),
        w2.who.contains_key(d),
    ensures
        new.slots.contains_key(d),
        led(w2, w2.who[d]) && leader(w2, w2.who[d]) == d,
        w2.who[d] < w.ls.len() <==> old.slots.contains_key(d),
        w2.who[d] < w.ls.len() ==> w.who.contains_key(d) && w.who[d] == w2.who[d] && (tk.cnt)(w2.who[d]) == had(old, d).len(),
        had(old, d).len() <= draws_of(new.slots[d].q).len(),
        c != Some(d) ==> draws_of(new.slots[d].q) == had(old, d),
{
    lemma_leader(new, w2, d);
    reveal(conn_ids);
    reveal(issued_more);
    assert(w.who.dom().contains(d) <==> old.slots.dom().contains(d));
    if w.who.contains_key(d) {
        assert(conn_ids(old.hist, tk, w.who[d], draws_of(old.slots[d].q)));
    }
}

/// A connection ID of the lives after the unit: one there was, or a new one of slot `c`.
#[verifier::spinoff_prover]
proof fn lemma_issued(old: SpecServer, new: SpecServer, w: World, w2: World, tk: IdPlaces, b: int, c: Option<ConnId>, off: (spec_fn(int) -> int, (int, int)), j: int, n: int)
    requires
        id_places_on(old, new, w, w2, tk, b, c, off),
        0 <= j < w2.ls.len(),
    ensures
        ({
            let tk2 = issued_on(old, new, w, w2, tk, off);
            &&& j < w.ls.len() && issued(tk, j, n) ==> issued(tk2, j, n) && (tk2.loc)(j, n) == (tk.loc)(j, n)
            &&& issued(tk2, j, n) && !(j < w.ls.len() && issued(tk, j, n)) ==> {
                &&& c matches Some(d) && w2.who.contains_key(d) && w2.who[d] == j
                &&& c matches Some(d) && had(old, d).len() <= n < draws_of(new.slots[d].q).len() && (tk2.loc)(j, n) == (off.1.0, (off.0)(n))
                    && rank_of((tk2.loc)(j, n)) == rank(off.1)
            }
        }),
{
    if led(w2, j) {
        let d = leader(w2, j);
        assert(w2.who.contains_key(d) && w2.who[d] == j);
        lemma_had(old, new, w, w2, tk, b, c, off, d);
        reveal(issued_more);
        let g = draws_of(new.slots[d].q);
        if had(old, d).len() <= n < g.len() {
            assert(issued_more(old, d, g, off));
            assert(g[n] == g[n]);
        }
    } else {
        assert(over(w2.ls[j]) || led(w2, j));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_id_places_apart(old: SpecServer, new: SpecServer, w: World, w2: World, tk: IdPlaces, b: int, c: Option<ConnId>, off: (spec_fn(int) -> int, (int, int)), b2: int)
    requires
        id_places_on(old, new, w, w2, tk, b, c, off),
        b <= b2,
        c is Some ==> rank(off.1) < b2,
    ensures
        id_places_apart(issued_on(old, new, w, w2, tk, off), w2.ls.len() as int, b2),
{
    let tk2 = issued_on(old, new, w, w2, tk, off);
    let m = w2.ls.len() as int;
    assert forall|j: int, n: int| 0 <= j < m && #[trigger] issued(tk2, j, n) implies 0 <= (tk2.loc)(j, n).0 && rank_of((tk2.loc)(j, n)) < b2 by {
        lemma_issued(old, new, w, w2, tk, b, c, off, j, n);
    }
    assert forall|j: int, n: int, k: int, i: int|
        0 <= j < m && 0 <= k < m && #[trigger] issued(tk2, j, n) && #[trigger] issued(tk2, k, i) && (tk2.loc)(j, n) == (tk2.loc)(k, i) implies j == k
        && n == i by {
        lemma_issued(old, new, w, w2, tk, b, c, off, j, n);
        lemma_issued(old, new, w, w2, tk, b, c, off, k, i);
        let (x, y) = (j < w.ls.len() && issued(tk, j, n), k < w.ls.len() && issued(tk, k, i));
        if !x && !y {
            let d = c->0;
            let g = draws_of(new.slots[d].q);
            assert(w2.who.dom().contains(d));
            assert(new.slots.contains_key(d));
            reveal(issued_more);
            assert(issued_more(old, d, g, off));
            assert(g[n] == g[n] && g[i] == g[i]);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_id_places_slot(old: SpecServer, new: SpecServer, w: World, w2: World, tk: IdPlaces, b: int, c: Option<ConnId>, off: (spec_fn(int) -> int, (int, int)), d: ConnId)
    requires
        id_places_on(old, new, w, w2, tk, b, c, off),
        w2.who.contains_key(d),
    ensures
        conn_ids(new.hist, issued_on(old, new, w, w2, tk, off), w2.who[d], draws_of(new.slots[d].q)),
        ids_differ(new.slots[d].q),
{
    let tk2 = issued_on(old, new, w, w2, tk, off);
    let j = w2.who[d];
    let g = draws_of(new.slots[d].q);
    lemma_had(old, new, w, w2, tk, b, c, off, d);
    if w.who.contains_key(d) {
        assert(ids_differ(old.slots[d].q));
    }
    reveal(conn_ids);
    reveal(issued_more);
    assert forall|n: int| #[trigger] issued(tk2, j, n) implies id_made_at(new.hist, g[n], (tk2.loc)(j, n)) by {
        lemma_issued(old, new, w, w2, tk, b, c, off, j, n);
        let at = (tk2.loc)(j, n);
        if j < w.ls.len() && issued(tk, j, n) {
            assert(conn_ids(old.hist, tk, w.who[d], draws_of(old.slots[d].q)));
            assert(g[n] == had(old, d)[n]);
        } else {
            assert(issued_more(old, d, g, off));
        }
        lemma_made_later(old.hist, new.hist, g[n], at);
    }
}

/// One unit: the places of the IDs after it.
#[verifier::spinoff_prover]
pub proof fn lemma_id_places_step(old: SpecServer, new: SpecServer, w: World, w2: World, tk: IdPlaces, b: int, c: Option<ConnId>, off: (spec_fn(int) -> int, (int, int)), b2: int)
    -> (tk2: IdPlaces)
    requires
        id_places_on(old, new, w, w2, tk, b, c, off),
        b <= b2 <= 3 * new.hist.len(),
        c is Some ==> rank(off.1) < b2,
    ensures
        id_places_apart(tk2, w2.ls.len() as int, b2),
        forall|d: ConnId| #[trigger] w2.who.contains_key(d) ==> conn_ids(new.hist, tk2, w2.who[d], draws_of(new.slots[d].q)) && ids_differ(
            new.slots[d].q,
        ),
        forall|j: int| 0 <= j < w2.ls.len() ==> (#[trigger] w2.ls[j]).ids.submap_of(given_of(tk2, j)),
        tk2 == issued_on(old, new, w, w2, tk, off),
{
    let tk2 = issued_on(old, new, w, w2, tk, off);
    lemma_id_places_apart(old, new, w, w2, tk, b, c, off, b2);
    assert forall|d: ConnId| #[trigger] w2.who.contains_key(d) implies conn_ids(new.hist, tk2, w2.who[d], draws_of(new.slots[d].q))
        && ids_differ(new.slots[d].q) by {
        lemma_id_places_slot(old, new, w, w2, tk, b, c, off, d);
    }
    assert forall|j: int| 0 <= j < w2.ls.len() implies (#[trigger] w2.ls[j]).ids.submap_of(given_of(tk2, j)) by {
        let g = given_of(tk2, j);
        assert forall|n: u64| #[trigger] w2.ls[j].ids.dom().contains(n) implies g.dom().contains(n) && w2.ls[j].ids[n] == g[n] by {
            assert(j < w.ls.len());
            assert(w.ls[j].ids == given_of(tk, j));
            lemma_issued(old, new, w, w2, tk, b, c, off, j, n as int);
        }
    }
    tk2
}

// =====================================================================================================================
// What the lives sent
// =====================================================================================================================

/// The connection IDs packet `p` gives were made where `l.ids` says.
pub open spec fn ids_placed_in(h: Seq<Ev>, l: Life, p: SpecOutPacket) -> bool {
    forall|i: int|
        0 <= i < p.frames.len() ==> (#[trigger] p.frames[i] matches SpecFrame::NewConnectionId { seq, cid, .. } ==> l.ids.dom().contains(
            seq,
        ) && id_made_at(h, cid, l.ids[seq]))
}

pub open spec fn ids_placed(h: Seq<Ev>, l: Life) -> bool {
    forall|i: int|
        0 <= i < l.acts.len() ==> (#[trigger] l.acts[i] matches Act::Sent { ps, .. } ==> forall|k: int|
            0 <= k < ps.len() ==> ids_placed_in(h, l, #[trigger] ps[k]))
}

/// No place of a draw is two connection IDs', of one life or of two (`ids_drawn_for`, `rand_apart`).
pub open spec fn ranges_apart(ls: Seq<Life>) -> bool {
    forall|j: int, k: int, m: u64, n: u64| #![trigger ls[j].ids.dom().contains(m), ls[k].ids.dom().contains(n)]
        0 <= j < ls.len() && 0 <= k < ls.len() && ls[j].ids.dom().contains(m) && ls[k].ids.dom().contains(n) && (j != k || m != n)
            ==> ls[j].ids[m] != ls[k].ids[n]
}

pub proof fn lemma_ranges_apart(s: SpecServer, w: World, tk: IdPlaces, b: int)
    requires
        id_places_told(s, w, tk, b),
    ensures
        ranges_apart(w.ls),
{
    let ls = w.ls;
    assert forall|j: int, k: int, m: u64, n: u64| #![trigger ls[j].ids.dom().contains(m), ls[k].ids.dom().contains(n)]
        0 <= j < ls.len() && 0 <= k < ls.len() && ls[j].ids.dom().contains(m) && ls[k].ids.dom().contains(n) && (j != k || m != n) implies ls[j].ids[m]
        != ls[k].ids[n] by {
        assert(ls[j].ids == given_of(tk, j) && ls[k].ids == given_of(tk, k));
        assert(issued(tk, j, m as int) && issued(tk, k, n as int));
    }
}

/// Packet `k` of act `i` of life `l`, sent before the unit that made it `m`.
#[verifier::spinoff_prover]
proof fn lemma_place_kept(h: Seq<Ev>, h2: Seq<Ev>, l: Life, m: Life, i: int, k: int)
    requires
        ids_placed(h, l),
        h.is_prefix_of(h2),
        life_grows(l, m),
        0 <= i < l.acts.len(),
        m.acts[i] matches Act::Sent { ps, .. } && 0 <= k < ps.len(),
    ensures
        ids_placed_in(h2, m, m.acts[i]->Sent_ps[k]),
{
    assert(l.acts[i] == m.acts.take(l.acts.len() as int)[i]);
    lemma_id_places_later(h, h2, l, m, m.acts[i]->Sent_ps[k]);
}

/// A log with an entry of the unit's moved.
#[verifier::spinoff_prover]
proof fn lemma_logged_moved(old: SpecServer, new: SpecServer, c: ConnId, m: int, at: int, ps: Seq<SpecOutPacket>)
    requires
        logged_since(old, new, c, m, at, ps),
    ensures
        !logs_same(old, new),
{
}

/// ... and one the unit sent, entry `m` of the log of connection `c`.
#[verifier::spinoff_prover]
proof fn lemma_place_new(old: SpecServer, u: Unit, new: SpecServer, f: World, tk: IdPlaces, b: int, c: ConnId, m: int, at: int, ps: Seq<SpecOutPacket>, k: int)
    requires
        slots_drawn(old),
        unit_ok(old, u, new),
        old.hist.is_prefix_of(new.hist),
        world_ok(new, f),
        u is Transmit || logs_same(old, new),
        id_places_told(new, f, tk, b),
        logged_since(old, new, c, m, at, ps),
        f.who.contains_key(c),
        0 <= k < ps.len(),
    ensures
        ids_placed_in(new.hist, f.ls[f.who[c]], ps[k]),
{
    lemma_logged_moved(old, new, c, m, at, ps);
    lemma_transmit_ids(old, u, new, f, tk, b, c, m, k);
}

/// Packet `k` of act `i` of life `j` after one unit: the unit sent it, or an earlier one did.
#[verifier::spinoff_prover]
proof fn lemma_unit_id_place(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, f: World, tk: IdPlaces, b: int, j: int, i: int, k: int)
    requires
        slots_drawn(old),
        unit_ok(old, u, new),
        old.hist.is_prefix_of(new.hist),
        j < w.ls.len() ==> ids_placed(old.hist, w.ls[j]),
        world_ok(new, f),
        grows(w.ls, f.ls),
        f.who == w2.who,
        f.ls.len() == w2.ls.len(),
        0 <= j < f.ls.len(),
        f.ls[j].acts == w2.ls[j].acts,
        sends_new(old, new, w, w2),
        u is Transmit || logs_same(old, new),
        id_places_told(new, f, tk, b),
        0 <= i < f.ls[j].acts.len(),
        f.ls[j].acts[i] matches Act::Sent { ps, .. } && 0 <= k < ps.len(),
    ensures
        ids_placed_in(new.hist, f.ls[j], f.ls[j].acts[i]->Sent_ps[k]),
{
    let at = f.ls[j].acts[i]->Sent_at;
    let ps = f.ls[j].acts[i]->Sent_ps;
    assert(w2.ls[j].acts[i] == f.ls[j].acts[i]);
    if j < w.ls.len() && i < w.ls[j].acts.len() {
        assert(life_grows(w.ls[j], f.ls[j]));
        lemma_place_kept(old.hist, new.hist, w.ls[j], f.ls[j], i, k);
    } else {
        let (c, m) = choose|c: ConnId, m: int| #[trigger] logged_since(old, new, c, m, at, ps) && w2.who.contains_key(c) && w2.who[c] == j;
        lemma_place_new(old, u, new, f, tk, b, c, m, at, ps, k);
    }
}

/// The lives after one unit: every connection ID they sent has its place in `l.ids`.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_id_places(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, f: World, tk: IdPlaces, b: int)
    requires
        slots_drawn(old),
        unit_ok(old, u, new),
        old.hist.is_prefix_of(new.hist),
        forall|j: int| 0 <= j < w.ls.len() ==> ids_placed(old.hist, #[trigger] w.ls[j]),
        world_ok(new, f),
        grows(w.ls, f.ls),
        f.who == w2.who,
        f.ls.len() == w2.ls.len(),
        forall|j: int| 0 <= j < f.ls.len() ==> (#[trigger] f.ls[j]).acts == w2.ls[j].acts,
        sends_new(old, new, w, w2),
        u is Transmit || logs_same(old, new),
        id_places_told(new, f, tk, b),
    ensures
        forall|j: int| 0 <= j < f.ls.len() ==> ids_placed(new.hist, #[trigger] f.ls[j]),
{
    assert forall|j: int| 0 <= j < f.ls.len() implies ids_placed(new.hist, #[trigger] f.ls[j]) by {
        assert(f.ls[j].acts == w2.ls[j].acts);
        assert forall|i: int| 0 <= i < f.ls[j].acts.len() implies (#[trigger] f.ls[j].acts[i] matches Act::Sent { ps, .. } ==> forall|k: int|
            0 <= k < ps.len() ==> ids_placed_in(new.hist, f.ls[j], #[trigger] ps[k])) by {
            if let Act::Sent { at, ps, .. } = f.ls[j].acts[i] {
                assert forall|k: int| 0 <= k < ps.len() implies ids_placed_in(new.hist, f.ls[j], #[trigger] ps[k]) by {
                    lemma_unit_id_place(old, u, new, w, w2, f, tk, b, j, i, k);
                }
            }
        }
    }
}

/// An ID made in `h` was made in a longer history.
pub proof fn lemma_made_later(h: Seq<Ev>, h2: Seq<Ev>, c: Seq<u8>, x: (int, int))
    requires
        id_made_at(h, c, x),
        h.is_prefix_of(h2),
    ensures
        id_made_at(h2, c, x),
{
    let o = choose|o: int| #[trigger] drawn_at(h, h.len() as int, Use::Id, c, x.0, o) && (o == x.1 || spare_for(x.1, o));
    lemma_tick_prefix(h, h2, x.0);
    assert(h2.take(h.len() as int)[x.0] == h2[x.0]);
    assert(drawn_at(h2, h2.len() as int, Use::Id, c, x.0, o));
}

/// A packet sent before, over a longer history and a life with more IDs.
proof fn lemma_id_places_later(h: Seq<Ev>, h2: Seq<Ev>, l: Life, m: Life, p: SpecOutPacket)
    requires
        ids_placed_in(h, l, p),
        h.is_prefix_of(h2),
        l.ids.submap_of(m.ids),
    ensures
        ids_placed_in(h2, m, p),
{
    assert forall|i: int| 0 <= i < p.frames.len() implies (#[trigger] p.frames[i] matches SpecFrame::NewConnectionId { seq, cid, .. }
        ==> m.ids.dom().contains(seq) && id_made_at(h2, cid, m.ids[seq])) by {
        if let SpecFrame::NewConnectionId { seq, cid, .. } = p.frames[i] {
            assert(l.ids.dom().contains(seq));
            assert(l.ids.contains_pair(seq, l.ids[seq]));
            assert(m.ids.contains_pair(seq, l.ids[seq]));
            lemma_made_later(h, h2, cid, l.ids[seq]);
        }
    }
}

/// A packet a transmit unit sent.
#[verifier::spinoff_prover]
proof fn lemma_transmit_ids(old: SpecServer, u: Unit, new: SpecServer, f: World, tk: IdPlaces, b: int, c: ConnId, m: int, k: int)
    requires
        slots_drawn(old),
        unit_ok(old, u, new),
        old.hist.is_prefix_of(new.hist),
        u is Transmit,
        old.slots.contains_key(c) && new.slots.contains_key(c),
        sent_log(old.slots[c].q).len() <= m < sent_log(new.slots[c].q).len(),
        0 <= k < sent_log(new.slots[c].q)[m].len(),
        world_ok(new, f),
        f.who.contains_key(c),
        id_places_told(new, f, tk, b),
    ensures
        ids_placed_in(new.hist, f.ls[f.who[c]], sent_log(new.slots[c].q)[m][k]),
{
    if let Unit::Transmit { slot, now } = u {
        assert(units_frame(old, new, Some(slot)));
        assert(slot == c);
        lemma_sent_drawn(old, slot, now, new);
        lemma_sent_issues(old, slot, now, new);
        let (p, j, g) = (sent_log(new.slots[c].q)[m][k], f.who[c], draws_of(new.slots[c].q));
        let l = f.ls[j];
        assert(packet_drawn(g, p));
        assert(conn_ids(new.hist, tk, j, g));
        assert(l.ids == given_of(tk, j));
        reveal(conn_ids);
        assert forall|i: int| 0 <= i < p.frames.len() implies (#[trigger] p.frames[i] matches SpecFrame::NewConnectionId { seq, cid, .. }
            ==> l.ids.dom().contains(seq) && id_made_at(new.hist, cid, l.ids[seq])) by {
            if let SpecFrame::NewConnectionId { seq, cid, .. } = p.frames[i] {
                assert(quic::conn::frame_drawn(g, p.frames[i]));
                assert(issued(tk, j, seq as int));
                assert(id_made_at(new.hist, g[seq as int], (tk.loc)(j, seq as int)));
            }
        }
    }
}

} // verus!
