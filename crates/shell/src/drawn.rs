//! The connection IDs a run gives out are its random draws (master clause B, `fresh_ok`): every connection drew each of
//! its IDs from the pool of an earlier event (`slots_drawn`), so every datagram's
//! NEW_CONNECTION_ID frames and long headers carry draws made before it (`drawn_in`).
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::compose::lemma_new_slot_accepted;
#[cfg(verus_keep_ghost)]
use crate::io::rand_of;
use crate::io::RAND_POOL;
use crate::lives::*;
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::master_proof::{lemma_tick_prefix};
use crate::outs::*;
use crate::theorem::*;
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
use quictls::cids::drew;
#[cfg(verus_keep_ghost)]
use quictls::drawn::{draws_of, lemma_drew, lemma_drew_accept, lemma_drew_none, lemma_transmit_drawn};
#[cfg(verus_keep_ghost)]
use quictls::qsg::sends::lemma_sent_transmit;

verus! {

/// `x` is a connection ID drawn before `h[at]`.
#[verifier::opaque]
pub open spec fn id_drawn(h: Seq<Ev>, at: int, x: Seq<u8>) -> bool {
    was_drawn(h, at, Use::Id, x)
}

pub open spec fn ids_drawn(h: Seq<Ev>, at: int, g: Seq<Seq<u8>>) -> bool {
    forall|i: int| 0 <= i < g.len() ==> id_drawn(h, at, #[trigger] g[i])
}

/// `fresh_ok` less the path challenges: `p`'s own connection IDs were drawn before `h[at]`.
pub open spec fn ids_fresh(h: Seq<Ev>, at: int, p: SpecOutPacket) -> bool {
    &&& p.kind is OneRtt || was_drawn(h, at, Use::Id, p.scid)
    &&& forall|i: int|
        0 <= i < p.frames.len() ==> (#[trigger] p.frames[i] matches SpecFrame::NewConnectionId { cid, .. } ==> was_drawn(h, at, Use::Id, cid))
}

/// So of every datagram life `l` sent.
pub open spec fn drawn_in(h: Seq<Ev>, l: Life) -> bool {
    forall|i: int|
        0 <= i < l.acts.len() ==> (#[trigger] l.acts[i] matches Act::Sent { at, ps, .. } ==> forall|k: int|
            0 <= k < ps.len() ==> ids_fresh(h, at, #[trigger] ps[k]))
}

pub open spec fn all_drawn(h: Seq<Ev>, ls: Seq<Life>) -> bool {
    forall|j: int| 0 <= j < ls.len() ==> drawn_in(h, #[trigger] ls[j])
}

/// Every connection of `s` drew its connection IDs.
pub open spec fn slots_drawn(s: SpecServer) -> bool {
    &&& s.hist.len() > 0 && s.hist[0] is Start
    &&& forall|c: ConnId| #[trigger] s.slots.contains_key(c) ==> conn_drawn(s.hist, s.slots[c].q)
}

pub open spec fn conn_drawn(h: Seq<Ev>, q: SpecQuicServer) -> bool {
    draws_of(q).len() > 0 && ids_drawn(h, h.len() as int, draws_of(q))
}

/// What was drawn before `h[at]` was drawn before a later event of a longer history.
proof fn lemma_drawn_later(h: Seq<Ev>, at: int, h2: Seq<Ev>, at2: int, u: Use, x: Seq<u8>)
    requires
        was_drawn(h, at, u, x),
        h.is_prefix_of(h2),
        at <= h.len(),
        at <= at2,
    ensures
        was_drawn(h2, at2, u, x),
{
    let (q, o) = choose|q: int, o: int| #[trigger] drawn_at(h, at, u, x, q, o);
    lemma_tick_prefix(h, h2, q);
    assert(h2[q] == h[q]);
    assert(drawn_at(h2, at2, u, x, q, o));
}

proof fn lemma_ids_later(h: Seq<Ev>, at: int, h2: Seq<Ev>, at2: int, g: Seq<Seq<u8>>)
    requires
        ids_drawn(h, at, g),
        h.is_prefix_of(h2),
        at <= h.len(),
        at <= at2,
    ensures
        ids_drawn(h2, at2, g),
{
    reveal(id_drawn);
    assert forall|i: int| 0 <= i < g.len() implies id_drawn(h2, at2, #[trigger] g[i]) by {
        assert(id_drawn(h, at, g[i]));
        lemma_drawn_later(h, at, h2, at2, Use::Id, g[i]);
    }
}

/// After a clock read, every event is in a turn.
proof fn lemma_tick_pos(h: Seq<Ev>, at: int, i: int)
    requires
        0 < i <= at,
        h[i] is Clock,
    ensures
        tick_of(h, at) > 0,
    decreases at,
{
    if !(h[at] is Clock) {
        lemma_tick_pos(h, at - 1, i);
    }
}

/// Range `j` of the pool a turn drew, redrawn or not, is an ID drawn.
#[verifier::spinoff_prover]
proof fn lemma_range_drawn(h: Seq<Ev>, p: Seq<u8>, p2: Seq<u8>, j: int)
    requires
        h[0] is Start,
        clock_read(h),
        pool_drawn(h, p),
        drawn_pool(p2, p),
        0 <= j < N_RANGES,
    ensures
        0 <= range_off(j) && range_off(j) + 8 <= RAND_POOL,
        id_drawn(h, h.len() as int, p2.subrange(range_off(j), range_off(j) + 8)),
{
    reveal(id_drawn);
    let q = h.len() - 1;
    let o = range_off(j);
    assert(N_RANGES == 12 && RAND_LEN == 129);
    let x = p2.subrange(o, o + 8);
    assert(tick_of(h, q) > 0) by {
        let i = choose|i: int| 0 <= i < h.len() && #[trigger] h[i] is Clock;
        lemma_tick_pos(h, q, i);
    }
    assert(x =~= cand(p2, j));
    assert(spared(p, j, cand(p2, j)));
    let c = choose|c: int| (c == j || N_RANGES <= c < n_cands()) && #[trigger] cand(p, c) == cand(p2, j);
    assert(0 <= cand_off(c) && cand_off(c) + 8 <= RAND_POOL);
    assert(spot(Use::Id, cand_off(c)));
    assert(drawn_at(h, h.len() as int, Use::Id, x, q, cand_off(c)));
}

/// What a unit's random input lets a connection issue was drawn.
#[verifier::spinoff_prover]
proof fn lemma_rnd_ids(h: Seq<Ev>, rnd: SpecRand)
    requires
        h[0] is Start,
        clock_read(h),
        rnd_drawn(h, rnd),
    ensures
        forall|x: Seq<u8>| #[trigger] qs_rand_cids(rnd).contains(x) ==> id_drawn(h, h.len() as int, x),
        forall|x: Seq<u8>| #[trigger] rand_cids(rnd.conn).contains(x) ==> id_drawn(h, h.len() as int, x),
{
    let (p, p2) = choose|p: Seq<u8>, p2: Seq<u8>| pool_drawn(h, p) && #[trigger] drawn_pool(p2, p) && rnd == rand_of(p2);
    let k = qs_rand_cids(rnd);
    assert forall|j: int| 0 <= j < 12 implies id_drawn(h, h.len() as int, #[trigger] k[j]) by {
        lemma_range_drawn(h, p, p2, j);
        let part = p2.subrange(RAND_LEN * (j / 4), RAND_LEN * (j / 4) + RAND_LEN);
        let m = j % 4;
        assert(k[j] == part.subrange(24 * m, 24 * m + 8)) by {
            if j < 4 {
                assert(k[j] == rand_cids(rnd.conn)[j]);
            } else if j < 8 {
                assert(k[j] == rand_cids(rnd.refeed)[j - 4]);
            } else {
                assert(k[j] == rand_cids(rnd.complete)[j - 8]);
            }
        }
        assert(k[j] =~= p2.subrange(range_off(j), range_off(j) + 8));
    }
    assert forall|x: Seq<u8>| #[trigger] rand_cids(rnd.conn).contains(x) implies id_drawn(h, h.len() as int, x) by {
        let i = choose|i: int| 0 <= i < 4 && rand_cids(rnd.conn)[i] == x;
        assert(k[i] == x);
    }
}

/// A connection that issued draws `ks` only.
proof fn lemma_conn_drew(h: Seq<Ev>, h2: Seq<Ev>, a: SpecQuicServer, b: SpecQuicServer, ks: Seq<Seq<u8>>)
    requires
        conn_drawn(h, a),
        h.is_prefix_of(h2),
        drew(a, b, ks),
        forall|x: Seq<u8>| #[trigger] ks.contains(x) ==> id_drawn(h, h.len() as int, x),
    ensures
        conn_drawn(h2, b),
{
    let (g0, g1) = (draws_of(a), draws_of(b));
    assert forall|i: int| 0 <= i < g1.len() implies id_drawn(h, h.len() as int, #[trigger] g1[i]) by {
        if i < g0.len() {
            assert(g1[i] == g0[i]);
        } else {
            assert(ks.contains(g1[i]));
        }
    }
    lemma_ids_later(h, h.len() as int, h2, h2.len() as int, g1);
}

/// The slots after a unit, apart from the ones it moves, drew what they had.
proof fn lemma_same_drawn(h: Seq<Ev>, h2: Seq<Ev>, a: SpecQuicServer, b: SpecQuicServer)
    requires
        conn_drawn(h, a),
        h.is_prefix_of(h2),
        draws_of(b) == draws_of(a),
    ensures
        conn_drawn(h2, b),
{
    lemma_ids_later(h, h.len() as int, h2, h2.len() as int, draws_of(a));
}

/// The shell's own call issues nothing.
proof fn lemma_call_drew(a: SpecQuicServer, b: SpecQuicServer)
    requires
        shell_moved(a, b),
    ensures
        draws_of(b) == draws_of(a),
{
    lemma_drew_none(a, b);
}

/// Along a transmit unit's chain nothing is issued, and each datagram is made of what was.
#[verifier::spinoff_prover]
proof fn lemma_chain_drawn(old: SpecServer, slot: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, n: int)
    requires
        sends_chain(old, slot, now, new, chain, paths),
        0 <= n < chain.len(),
    ensures
        draws_of(chain[n]) == draws_of(old.slots[slot].q),
        sent_log(chain[n]).len() >= sent_log(old.slots[slot].q).len(),
        forall|m: int, k: int| #![trigger sent_log(chain[n])[m][k]]
            sent_log(old.slots[slot].q).len() <= m < sent_log(chain[n]).len() && 0 <= k < sent_log(chain[n])[m].len() ==> packet_drawn(
                draws_of(old.slots[slot].q),
                sent_log(chain[n])[m][k],
            ),
    decreases n,
{
    if n > 0 {
        let k = n - 1;
        lemma_chain_drawn(old, slot, now, new, chain, paths, k);
        let (a, b) = (chain[k], chain[n]);
        lemma_drew_none(a, b);
        if k < chain.len() - 2 {
            assert(sent_at(new.hist, old.hist.len() as int, old.slots[slot], now, paths, chain, k));
            let out = ev_data(new.hist[old.hist.len() + k]);
            lemma_sent_transmit(a, now, b, Some(paths[k]), out);
            lemma_transmit_drawn(a, now, b, paths[k], out);
            let d = b.h3s.conn.v_out_log().last();
            assert(sent_log(b) =~= sent_log(a).push(d.packets));
        } else if b != a {
            lemma_sent_transmit(a, now, b, None, Seq::empty());
        }
    }
}

/// What a packet gives of the draws is drawn.
proof fn lemma_packet_fresh(h: Seq<Ev>, g: Seq<Seq<u8>>, h2: Seq<Ev>, at: int, p: SpecOutPacket)
    requires
        packet_drawn(g, p),
        g.len() > 0,
        ids_drawn(h, h.len() as int, g),
        h.is_prefix_of(h2),
        h.len() <= at,
    ensures
        ids_fresh(h2, at, p),
{
    reveal(id_drawn);
    lemma_ids_later(h, h.len() as int, h2, at, g);
    assert(id_drawn(h2, at, g[0]));
    assert forall|i: int| 0 <= i < p.frames.len() implies (#[trigger] p.frames[i] matches SpecFrame::NewConnectionId { cid, .. } ==> was_drawn(
        h2,
        at,
        Use::Id,
        cid,
    )) by {
        if let SpecFrame::NewConnectionId { seq, cid, .. } = p.frames[i] {
            assert(quic::conn::frame_drawn(g, p.frames[i]));
            assert(id_drawn(h2, at, g[seq as int]));
        }
    }
}

/// `drawn_in` of an unchanged life over a longer history.
proof fn lemma_fresh_later(h: Seq<Ev>, h2: Seq<Ev>, at: int, p: SpecOutPacket)
    requires
        ids_fresh(h, at, p),
        h.is_prefix_of(h2),
        at <= h.len(),
    ensures
        ids_fresh(h2, at, p),
{
    if !(p.kind is OneRtt) {
        lemma_drawn_later(h, at, h2, at, Use::Id, p.scid);
    }
    assert forall|i: int| 0 <= i < p.frames.len() implies (#[trigger] p.frames[i] matches SpecFrame::NewConnectionId { cid, .. } ==> was_drawn(
        h2,
        at,
        Use::Id,
        cid,
    )) by {
        if let SpecFrame::NewConnectionId { cid, .. } = p.frames[i] {
            lemma_drawn_later(h, at, h2, at, Use::Id, cid);
        }
    }
}

/// A unit in which no connection but `c` moved, `c` as `lemma_conn_drew` or `lemma_same_drawn` has it.
proof fn lemma_slots_frame(old: SpecServer, new: SpecServer, c: ConnId)
    requires
        slots_drawn(old),
        units_frame(old, new, Some(c)),
        old.hist.is_prefix_of(new.hist),
        new.slots.contains_key(c) ==> conn_drawn(new.hist, new.slots[c].q),
    ensures
        slots_drawn(new),
{
    assert forall|e: ConnId| #[trigger] new.slots.contains_key(e) implies conn_drawn(new.hist, new.slots[e].q) by {
        if e != c {
            assert(old.slots.contains_key(e));
            lemma_same_drawn(old.hist, new.hist, old.slots[e].q, new.slots[e].q);
        }
    }
}

/// A unit that leaves the slots.
proof fn lemma_slots_same(old: SpecServer, new: SpecServer)
    requires
        slots_drawn(old),
        new.slots == old.slots,
        old.hist.is_prefix_of(new.hist),
    ensures
        slots_drawn(new),
{
    assert forall|e: ConnId| #[trigger] new.slots.contains_key(e) implies conn_drawn(new.hist, new.slots[e].q) by {
        assert(old.slots.contains_key(e));
        lemma_same_drawn(old.hist, new.hist, old.slots[e].q, new.slots[e].q);
    }
}

/// The static key takes the place of no connection ID's bytes.
proof fn lemma_keyed_ids(rnd: SpecRand, k: Seq<u8>)
    requires
        k.len() == quic::stateless::RESET_KEY_LEN,
        rnd.conn.len() == quic::conn::RAND_LEN,
    ensures
        qs_rand_cids(rand_keyed(rnd, k)) == qs_rand_cids(rnd),
{
    let r = rand_keyed(rnd, k);
    assert forall|m: int| 0 <= m < 4 implies r.conn.subrange(24 * m, 24 * m + 8) =~= #[trigger] rnd.conn.subrange(24 * m, 24 * m + 8) by {
    }
    assert(qs_rand_cids(r) =~= qs_rand_cids(rnd));
}

/// A slot made.
#[verifier::spinoff_prover]
proof fn lemma_born_drawn(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer)
    requires
        slots_drawn(old),
        accepted(old, d, from, now, rnd, new),
        old.hist.is_prefix_of(new.hist),
        clock_read(old.hist),
        rnd_drawn(old.hist, rnd),
    ensures
        slots_drawn(new),
{
    let kr = rand_keyed(rnd, old.cfg.reset_key);
    let (c, tp, ev) = choose|c: ConnId, tp: quic::tp::TransportParams, ev: Seq<AppEvent>|
        new.slots.contains_key(c) && !old.slots.contains_key(c) && #[trigger] accepted_ok(d, 0, now, kr, tp, Some(new.slots[c].q), ev)
            && units_frame(old, new, Some(c));
    let q = new.slots[c].q;
    lemma_drew_accept(d, 0, now, kr, tp, q, ev);
    lemma_rnd_ids(old.hist, rnd);
    lemma_keyed_ids(rnd, old.cfg.reset_key);
    let (h, h2) = (old.hist, new.hist);
    assert forall|i: int| 0 <= i < draws_of(q).len() implies id_drawn(h, h.len() as int, #[trigger] draws_of(q)[i]) by {
        assert(qs_rand_cids(rnd).contains(draws_of(q)[i]));
    }
    lemma_ids_later(h, h.len() as int, h2, h2.len() as int, draws_of(q));
    lemma_slots_frame(old, new, c);
}

/// A datagram unit.
#[verifier::spinoff_prover]
proof fn lemma_datagram_drawn(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer)
    requires
        slots_drawn(old),
        dispatch_ok(old, d, from, now, rnd, new),
        old.hist.is_prefix_of(new.hist),
        clock_read(old.hist),
        rnd_drawn(old.hist, rnd),
    ensures
        slots_drawn(new),
{
    match route_spec(old.route, d) {
        SpecRoute::Existing(c) if old.slots.contains_key(c) && delivered(old, c, d, from, now, rnd, new) => {
            let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
            lemma_drew(old.slots[c].q, new.slots[c].q, d, path, now, rnd, Seq::empty(), ev, (0, 0, 0));
            lemma_rnd_ids(old.hist, rnd);
            lemma_conn_drew(old.hist, new.hist, old.slots[c].q, new.slots[c].q, qs_rand_cids(rnd));
            lemma_slots_frame(old, new, c);
        },
        SpecRoute::Reset(c) if old.slots.contains_key(c) => {
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] quictls::api_spec::qs_ensures::qs_ensures_on_reset_candidate(
                old.slots[c].q,
                new.slots[c].q,
                tail,
                now,
                Seq::empty(),
                ev,
            ) && qs_reset_step(old.slots[c].q, tail, now, new.slots[c].q, ev);
            lemma_drew(old.slots[c].q, new.slots[c].q, tail, 0, now, rnd, Seq::empty(), ev, (0, 0, 0));
            lemma_conn_drew(old.hist, new.hist, old.slots[c].q, new.slots[c].q, Seq::empty());
            lemma_slots_frame(old, new, c);
        },
        SpecRoute::NewInitial => if accepted(old, d, from, now, rnd, new) {
            lemma_born_drawn(old, d, from, now, rnd, new);
        } else {
            lemma_slots_same(old, new);
        },
        _ => lemma_slots_same(old, new),
    }
}

/// A transmit unit: what each of its datagrams gives was drawn before it.
#[verifier::spinoff_prover]
proof fn lemma_sent_drawn(old: SpecServer, slot: ConnId, now: u64, new: SpecServer)
    requires
        slots_drawn(old),
        sent_ok(old, slot, now, new),
        old.hist.is_prefix_of(new.hist),
    ensures
        slots_drawn(new),
        forall|m: int, k: int| #![trigger sent_log(new.slots[slot].q)[m][k]]
            sent_log(old.slots[slot].q).len() <= m < sent_log(new.slots[slot].q).len() && 0 <= k < sent_log(new.slots[slot].q)[m].len()
                ==> packet_drawn(draws_of(old.slots[slot].q), sent_log(new.slots[slot].q)[m][k]),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, slot, now, new, chain, paths);
    lemma_chain_drawn(old, slot, now, new, chain, paths, chain.len() - 1);
    lemma_same_drawn(old.hist, new.hist, old.slots[slot].q, new.slots[slot].q);
    lemma_slots_frame(old, new, slot);
}

/// One unit keeps `slots_drawn`.
#[verifier::spinoff_prover]
pub proof fn lemma_slots_drawn(old: SpecServer, u: Unit, new: SpecServer)
    requires
        slots_drawn(old),
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.hist.is_prefix_of(new.hist),
    ensures
        slots_drawn(new),
{
    match u {
        Unit::Datagram { d, from, now, rnd } => lemma_datagram_drawn(old, d, from, now, rnd, new),
        Unit::Timer { now, rnd } => {
            let (c, ev) = choose|c: ConnId, ev: Seq<AppEvent>|
                old.timers.contains_key(c) && old.slots.contains_key(c) && new.slots.contains_key(c) && #[trigger] timeout_step(
                    old.slots[c].q, now, rnd.conn, new.slots[c].q, ev) && units_frame(old, new, Some(c));
            lemma_drew(old.slots[c].q, new.slots[c].q, Seq::empty(), 0, now, rnd, rnd.conn, ev, (0, 0, 0));
            lemma_rnd_ids(old.hist, rnd);
            lemma_conn_drew(old.hist, new.hist, old.slots[c].q, new.slots[c].q, rand_cids(rnd.conn));
            lemma_slots_frame(old, new, c);
        },
        Unit::Pump { now, rnd } => {
            let (c, ev, prog) = choose|c: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
                old.backlog.contains(c) && old.slots.contains_key(c) && new.slots.contains_key(c) && #[trigger] pump_step(
                    old.slots[c].q, now, rnd, new.slots[c].q, ev, prog) && units_frame(old, new, Some(c));
            lemma_drew(old.slots[c].q, new.slots[c].q, Seq::empty(), 0, now, rnd, Seq::empty(), ev, prog);
            lemma_rnd_ids(old.hist, rnd);
            lemma_conn_drew(old.hist, new.hist, old.slots[c].q, new.slots[c].q, qs_rand_cids(rnd));
            lemma_slots_frame(old, new, c);
        },
        Unit::Transmit { slot, now } => lemma_sent_drawn(old, slot, now, new),
        Unit::Slot { c } => {
            if new.slots.contains_key(c) {
                lemma_call_drew(old.slots[c].q, new.slots[c].q);
                lemma_same_drawn(old.hist, new.hist, old.slots[c].q, new.slots[c].q);
            }
            lemma_slots_frame(old, new, c);
        },
        Unit::Part { c, end, now } => {
            lemma_drew_none(old.slots[c].q, new.slots[c].q);
            lemma_same_drawn(old.hist, new.hist, old.slots[c].q, new.slots[c].q);
            lemma_slots_frame(old, new, c);
        },
        _ => lemma_slots_same(old, new),
    }
}

/// The lives after one unit: every datagram they sent gives draws made before it.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_drawn(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        slots_drawn(old),
        unit_ok(old, u, new),
        old.hist.is_prefix_of(new.hist),
        all_drawn(old.hist, w.ls),
        world_ok(old, w),
        grows(w.ls, w2.ls),
        sends_new(old, new, w, w2),
        u is Transmit || logs_same(old, new),
    ensures
        all_drawn(new.hist, w2.ls),
{
    assert forall|j: int| 0 <= j < w2.ls.len() implies drawn_in(new.hist, #[trigger] w2.ls[j]) by {
        assert forall|i: int| 0 <= i < w2.ls[j].acts.len() implies (#[trigger] w2.ls[j].acts[i] matches Act::Sent { at, ps, .. } ==> forall|k: int|
            0 <= k < ps.len() ==> ids_fresh(new.hist, at, #[trigger] ps[k])) by {
            if let Act::Sent { at, ps, .. } = w2.ls[j].acts[i] {
                assert forall|k: int| 0 <= k < ps.len() implies ids_fresh(new.hist, at, #[trigger] ps[k]) by {
                    if j < w.ls.len() && i < w.ls[j].acts.len() {
                        assert(life_grows(w.ls[j], w2.ls[j]));
                        assert(w.ls[j].acts[i] == w2.ls[j].acts.take(w.ls[j].acts.len() as int)[i]);
                        assert(drawn_in(old.hist, w.ls[j]));
                        lemma_act_before(old, w, j, i, at);
                        lemma_fresh_later(old.hist, new.hist, at, ps[k]);
                    } else {
                        let (c, m) = choose|c: ConnId, m: int| #[trigger] logged_since(old, new, c, m, ps);
                        assert(u is Transmit);
                        lemma_transmit_fresh(old, u, new, c, m, at, k);
                    }
                }
            }
        }
    }
}

/// A datagram logged in a transmit unit.
#[verifier::spinoff_prover]
proof fn lemma_transmit_fresh(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, m: int, at: int, k: int)
    requires
        slots_drawn(old),
        unit_ok(old, u, new),
        u is Transmit,
        old.hist.is_prefix_of(new.hist),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        sent_log(old.slots[c].q).len() <= m < sent_log(new.slots[c].q).len(),
        0 <= k < sent_log(new.slots[c].q)[m].len(),
        old.hist.len() <= at,
    ensures
        ids_fresh(new.hist, at, sent_log(new.slots[c].q)[m][k]),
{
    if let Unit::Transmit { slot, now } = u {
        lemma_sent_drawn(old, slot, now, new);
        assert(units_frame(old, new, Some(slot)));
        assert(slot == c);
        lemma_packet_fresh(old.hist, draws_of(old.slots[c].q), new.hist, at, sent_log(new.slots[c].q)[m][k]);
    }
}

/// A datagram a life sent is in the history.
proof fn lemma_act_before(s: SpecServer, w: World, j: int, i: int, at: int)
    requires
        world_ok(s, w),
        0 <= j < w.ls.len(),
        0 <= i < w.ls[j].acts.len(),
        takes(w.ls[j].acts[i], at),
    ensures
        0 <= at < s.hist.len(),
{
    assert(owns(s.hist, w.owner, w.ls[j], j));
}

} // verus!
