//! The data of every PATH_CHALLENGE a run sends is a random draw that no other challenge takes, and each draw is for one
//! address (master clause B, `fresh_ok`, `rand_apart`; RFC 9000 §8.2.1). `Chals` says where in the history each challenge of
//! each life was drawn; a unit draws at most once and no two units take the same draw (`draws.rs`), so the places of two
//! challenges are never the same.
#![allow(unused_imports)]
use vstd::imap::*;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::compose::lemma_new_slot_accepted;
use crate::draws::*;
#[cfg(verus_keep_ghost)]
use crate::drawn::lemma_half;
#[cfg(verus_keep_ghost)]
use crate::io::rand_of;
use crate::io::RAND_POOL;
use crate::lives::*;
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::master_proof::lemma_tick_prefix;
use crate::outs::*;
use crate::theorem::*;
use crate::issued::IdPlaces;
use crate::wrote::*;
use quic::conn::RAND_LEN;
#[cfg(verus_keep_ghost)]
use quic::conn::{chals_from, chals_same, lemma_chals_ext, lemma_chals_kept, rand_chal};
use quic::datagram::{PathId, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::h3s_event::AppEvent;
use quic::path::Paths;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
use quic::route::{ConnId, SpecRoute};
#[cfg(verus_keep_ghost)]
use quictls::api::{qs_goaway_step, qs_reset_step};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
#[cfg(verus_keep_ghost)]
use quictls::chals::*;
#[cfg(verus_keep_ghost)]
use quictls::qsg::sends::lemma_sent_transmit;

verus! {

/// For each life, by its index: how many challenges it started on each path, and where each was drawn, as the event of the
/// history and the offset in it.
pub ghost struct Chals {
    pub cnt: spec_fn(int, PathId) -> nat,
    pub loc: spec_fn(int, PathId, int) -> (int, int),
}

pub open spec fn held(ch: Chals, j: int, p: PathId, i: int) -> bool {
    0 <= i < (ch.cnt)(j, p)
}

/// The `i`th challenge on path `p`, one with an address, was drawn at `k`.
pub open spec fn at_loc(ch: Chals, j: int, addrs: Map<PathId, Addr>, k: (int, int), p: PathId, i: int) -> bool {
    addrs.contains_key(p) && held(ch, j, p, i) && (ch.loc)(j, p, i) == k
}

/// The address each draw of life `j` is for: its path's.
pub open spec fn sent_to(ch: Chals, j: int, addrs: Map<PathId, Addr>) -> IMap<(int, int), Addr> {
    IMap::new(
        |k: (int, int)| exists|p: PathId, i: int| #[trigger] at_loc(ch, j, addrs, k, p, i),
        |k: (int, int)| addrs[(choose|x: (PathId, int)| #[trigger] at_loc(ch, j, addrs, k, x.0, x.1)).0],
    )
}

/// The rank (`rank`) of the part of a draw that the bytes at offset `x.1` of the event `x.0` are in.
pub open spec fn rank_of(x: (int, int)) -> int {
    rank((x.0, if x.1 >= RAND_POOL {
        1
    } else if x.1 >= 2 * RAND_LEN {
        3
    } else if x.1 >= RAND_LEN {
        2
    } else {
        0
    }))
}

/// No two challenges of the first `n` lives were drawn at one place, and each was before rank `bound`.
pub open spec fn places_apart(ch: Chals, n: int, bound: int) -> bool {
    &&& forall|j: int, p: PathId, i: int| 0 <= j < n && #[trigger] held(ch, j, p, i) ==> 0 <= (ch.loc)(j, p, i).0 && rank_of((ch.loc)(j, p, i)) < bound
    &&& forall|j: int, p: PathId, i: int, k: int, q: PathId, m: int|
        0 <= j < n && 0 <= k < n && #[trigger] held(ch, j, p, i) && #[trigger] held(ch, k, q, m) && (ch.loc)(j, p, i) == (ch.loc)(k, q, m)
            ==> j == k && p == q && i == m
}

/// Life `j` started the challenges `ps` has, each drawn where `ch` says.
#[verifier::opaque]
pub open spec fn conn_placed(h: Seq<Ev>, ch: Chals, j: int, ps: Paths) -> bool {
    &&& forall|p: PathId| (#[trigger] (ch.cnt)(j, p)) == ps.chals(p).len()
    &&& forall|p: PathId, i: int| #[trigger]
        held(ch, j, p, i) ==> drawn_at(h, h.len() as int, Use::Challenge, ps.chals(p)[i].1, (ch.loc)(j, p, i).0, (ch.loc)(j, p, i).1)
}

/// Life `l`'s draws are ones of its challenges.
pub open spec fn from_places(ch: Chals, j: int, l: Life) -> bool {
    forall|k: (int, int)| #[trigger] l.chals.dom().contains(k) ==> exists|p: PathId, i: int| #[trigger] held(ch, j, p, i) && (ch.loc)(j, p, i) == k
}

pub open spec fn chals_told(s: SpecServer, w: World, ch: Chals, bound: int) -> bool {
    &&& 0 <= bound <= 4 * s.hist.len()
    &&& places_apart(ch, w.ls.len() as int, bound)
    &&& forall|c: ConnId| #[trigger] w.who.contains_key(c) ==> conn_placed(s.hist, ch, w.who[c], paths_of(s.slots[c].q)) && w.ls[w.who[c]].chals
        == sent_to(ch, w.who[c], s.slots[c].addrs)
    &&& forall|j: int| 0 <= j < w.ls.len() ==> from_places(ch, j, #[trigger] w.ls[j])
}

// =====================================================================================================================
// What a unit starts
// =====================================================================================================================

/// The challenges slot `d` had started on path `p`.
pub open spec fn base(old: SpecServer, d: ConnId, p: PathId) -> Seq<(int, Seq<u8>)> {
    if old.slots.contains_key(d) {
        paths_of(old.slots[d].q).chals(p)
    } else {
        Seq::empty()
    }
}

/// Which of the first pool's sets of challenge slices part `j` of a due timer's draw holds (`timer_off(j) / RAND_LEN`).
pub open spec fn timer_slot(j: int) -> int {
    if j == 2 {
        1
    } else if j == 3 {
        2
    } else {
        0
    }
}

/// The offset of the `i`th challenge on path `p` in the turn's draw, of which the unit has part `part` (`drew_at`): the second pool's
/// datagram draws, then the refed one's (part 1), or a due timer's in the first pool (parts 0, 2 and 3, the slices `timer_off`).
pub open spec fn spot_of(b: Paths, mid: spec_fn(PathId) -> int, p: PathId, i: int, part: int) -> int {
    if part == 1 {
        RAND_POOL + chal_off(if i < mid(p) { 0 } else { 1 }, b.chals(p)[i].0)
    } else {
        chal_off(timer_slot(part), b.chals(p)[i].0)
    }
}

/// `b` has the challenges slot `d` had, and new ones, each drawn by part `at.1` of the draw `at.0` of `old`'s history, each elsewhere in it.
#[verifier::opaque]
pub open spec fn placed(old: SpecServer, d: ConnId, b: Paths, mid: spec_fn(PathId) -> int, at: (int, int)) -> bool {
    &&& forall|p: PathId| base(old, d, p).is_prefix_of(#[trigger] b.chals(p))
    &&& forall|p: PathId, i: int|
        base(old, d, p).len() <= i < b.chals(p).len() ==> drawn_at(
            old.hist,
            old.hist.len() as int,
            Use::Challenge,
            (#[trigger] b.chals(p)[i]).1,
            at.0,
            spot_of(b, mid, p, i, at.1),
        ) && rank_of((at.0, spot_of(b, mid, p, i, at.1))) == rank(at)
    &&& forall|p: PathId, i: int, q: PathId, j: int| #![trigger b.chals(p)[i], b.chals(q)[j]]
        base(old, d, p).len() <= i < b.chals(p).len() && base(old, d, q).len() <= j < b.chals(q).len() && spot_of(b, mid, p, i, at.1) == spot_of(
            b,
            mid,
            q,
            j,
            at.1,
        ) ==> p == q && i == j
}

pub open spec fn unmoved(old: SpecServer, d: ConnId, b: Paths) -> bool {
    forall|p: PathId| #[trigger] b.chals(p) == base(old, d, p)
}

/// Only slot `c` started challenges, and no path changed its address.
pub open spec fn unit_started(old: SpecServer, new: SpecServer, c: Option<ConnId>, mid: spec_fn(PathId) -> int, at: (int, int)) -> bool {
    forall|d: ConnId| #[trigger] new.slots.contains_key(d) ==> {
        &&& old.slots.contains_key(d) ==> old.slots[d].addrs.submap_of(new.slots[d].addrs)
        &&& if c == Some(d) {
            placed(old, d, paths_of(new.slots[d].q), mid, at)
        } else {
            old.slots.contains_key(d) && unmoved(old, d, paths_of(new.slots[d].q))
        }
    }
}

/// Challenge slice `j` of the pool's part `m` was drawn, whatever IDs were redrawn.
proof fn lemma_slice_drawn(h: Seq<Ev>, r: SpecRand, m: int, j: int, q: int)
    requires
        h.len() > 0 && h[0] is Start,
        work_took(h, q, r),
        0 <= m < 2,
        0 <= j < 4,
    ensures
        drawn_at(h, h.len() as int, Use::Challenge, rand_chal(if m == 0 { r.conn } else { r.refeed }, j), q, RAND_POOL + chal_off(m, j)),
{
    let (p, p2) = choose|p: Seq<u8>, p2: Seq<u8>| half_at(h, q, false, p) && #[trigger] rest_kept(p2, p) && r == rand_of(p2);
    let o = chal_off(m, j);
    assert(RAND_LEN == 129 && N_RANGES == 12);
    assert(pool_spot(Use::Challenge, o));
    assert(0 <= o && o + 8 <= RAND_POOL);
    lemma_half(h, q, false, p);
    assert forall|k: int| o <= k < o + 8 implies p2[k] == p[k] by {
        assert(!in_ranges(k)) by {
            assert forall|x: int| 0 <= x < N_RANGES implies !(#[trigger] range_off(x) <= k < range_off(x) + 8) by {
                assert(range_off(x) == 129 * (x / 4) + 24 * (x % 4));
                assert(0 <= x / 4 < 3 && 0 <= x % 4 < 4);
            }
        }
    }
    let part = if m == 0 { r.conn } else { r.refeed };
    assert(rand_chal(part, j) =~= p.subrange(o, o + 8));
}

/// A connection whose challenges came from `r`'s draws.
#[verifier::spinoff_prover]
proof fn lemma_started_placed(old: SpecServer, d: ConnId, a: Paths, b: Paths, r: SpecRand, at: int) -> (mid: spec_fn(PathId) -> int)
    requires
        old.hist.len() > 0 && old.hist[0] is Start,
        work_took(old.hist, at, r),
        started(a, b, r),
        forall|p: PathId| #[trigger] a.chals(p) == base(old, d, p),
    ensures
        placed(old, d, b, mid, (at, 1)),
{
    let m = choose|m: Paths| #[trigger] chals_from(a, m, r.conn, 0, 4) && chals_from(m, b, r.refeed, 0, 4);
    let mid = |p: PathId| m.chals(p).len() as int;
    reveal(chals_from);
    reveal(placed);
    assert forall|p: PathId, i: int| 0 <= i < a.chals(p).len() implies #[trigger] m.chals(p)[i] == a.chals(p)[i] by {
        assert(a.chals(p).is_prefix_of(m.chals(p)));
        assert(m.chals(p).take(a.chals(p).len() as int)[i] == m.chals(p)[i]);
    }
    assert forall|p: PathId, i: int| 0 <= i < m.chals(p).len() implies #[trigger] b.chals(p)[i] == m.chals(p)[i] by {
        assert(m.chals(p).is_prefix_of(b.chals(p)));
        assert(b.chals(p).take(m.chals(p).len() as int)[i] == b.chals(p)[i]);
    }
    assert forall|p: PathId| base(old, d, p).is_prefix_of(#[trigger] b.chals(p)) by {
        assert(a.chals(p) == base(old, d, p));
        assert(a.chals(p).is_prefix_of(m.chals(p)) && m.chals(p).is_prefix_of(b.chals(p)));
        assert(b.chals(p).take(a.chals(p).len() as int) =~= a.chals(p)) by {
            assert forall|i: int| 0 <= i < a.chals(p).len() implies b.chals(p)[i] == a.chals(p)[i] by {
                assert(m.chals(p)[i] == a.chals(p)[i]);
            }
        }
    }
    assert forall|p: PathId, i: int| base(old, d, p).len() <= i < b.chals(p).len() implies {
        let e = #[trigger] b.chals(p)[i];
        &&& 0 <= e.0 < 4
        &&& drawn_at(old.hist, old.hist.len() as int, Use::Challenge, e.1, at, spot_of(b, mid, p, i, 1))
        &&& rank_of((at, spot_of(b, mid, p, i, 1))) == rank((at, 1))
    } by {
        assert(a.chals(p) == base(old, d, p));
        let e = b.chals(p)[i];
        if i < mid(p) {
            assert(m.chals(p)[i] == e);
            lemma_slice_drawn(old.hist, r, 0, e.0, at);
        } else {
            lemma_slice_drawn(old.hist, r, 1, e.0, at);
        }
    }
    assert forall|p: PathId, i: int, q: PathId, j: int| #![trigger b.chals(p)[i], b.chals(q)[j]]
        base(old, d, p).len() <= i < b.chals(p).len() && base(old, d, q).len() <= j < b.chals(q).len() && spot_of(b, mid, p, i, 1) == spot_of(
            b,
            mid,
            q,
            j,
            1,
        ) implies p == q && i == j by {
        assert(a.chals(p) == base(old, d, p) && a.chals(q) == base(old, d, q));
        let (e, f) = (b.chals(p)[i], b.chals(q)[j]);
        assert(0 <= e.0 < 4 && 0 <= f.0 < 4);
        assert(RAND_LEN == 129);
        assert((i < mid(p)) == (j < mid(q)) && e.0 == f.0);
        if i < mid(p) {
            assert(m.chals(p)[i] == e && m.chals(q)[j] == f);
        }
    }
    mid
}

/// Challenge slice `j` of a due timer's draw was drawn, in the first pool.
proof fn lemma_timer_slice(h: Seq<Ev>, q: int, part: int, conn: Seq<u8>, j: int)
    requires
        h.len() > 0 && h[0] is Start,
        timer_drew(h, q, part, conn),
        0 <= j < 4,
    ensures
        drawn_at(h, h.len() as int, Use::Challenge, rand_chal(conn, j), q, chal_off(timer_slot(part), j)),
{
    let m: int = timer_slot(part);
    let start = timer_off(part);
    let (p, p2) = choose|p: Seq<u8>, p2: Seq<u8>| half_at(h, q, true, p) && #[trigger] drawn_pool(p2, p) && conn == p2.subrange(start, start + RAND_LEN);
    let o = chal_off(m, j);
    assert(RAND_LEN == 129 && N_RANGES == 12);
    assert(start == RAND_LEN * m);
    assert(pool_spot(Use::Challenge, o));
    assert(0 <= o && o + 8 <= RAND_POOL);
    lemma_half(h, q, true, p);
    assert forall|k: int| o <= k < o + 8 implies p2[k] == p[k] by {
        assert(!in_ranges(k)) by {
            assert forall|x: int| 0 <= x < N_RANGES implies !(#[trigger] range_off(x) <= k < range_off(x) + 8) by {
                assert(range_off(x) == 129 * (x / 4) + 24 * (x % 4));
                assert(0 <= x / 4 < 3 && 0 <= x % 4 < 4);
            }
        }
    }
    assert(rand_chal(conn, j) =~= p.subrange(o, o + 8));
}

/// A connection whose challenges, at most one a path by its first slice, came from a due timer's draw.
#[verifier::spinoff_prover]
proof fn lemma_timer_placed(old: SpecServer, d: ConnId, a: Paths, b: Paths, conn: Seq<u8>, at: (int, int)) -> (mid: spec_fn(PathId) -> int)
    requires
        old.hist.len() > 0 && old.hist[0] is Start,
        at.1 == 0 || at.1 == 2 || at.1 == 3,
        timer_drew(old.hist, at.0, at.1, conn),
        chals_from(a, b, conn, 0, 1),
        forall|p: PathId| #[trigger] a.chals(p) == base(old, d, p),
    ensures
        placed(old, d, b, mid, at),
{
    let mid = |p: PathId| 0int;
    reveal(chals_from);
    reveal(placed);
    assert forall|p: PathId| base(old, d, p).is_prefix_of(#[trigger] b.chals(p)) by {
        assert(a.chals(p) == base(old, d, p));
        assert(a.chals(p).is_prefix_of(b.chals(p)));
    }
    assert forall|p: PathId, i: int| base(old, d, p).len() <= i < b.chals(p).len() implies {
        let e = #[trigger] b.chals(p)[i];
        &&& e.0 == 0
        &&& drawn_at(old.hist, old.hist.len() as int, Use::Challenge, e.1, at.0, spot_of(b, mid, p, i, at.1))
        &&& rank_of((at.0, spot_of(b, mid, p, i, at.1))) == rank(at)
    } by {
        assert(a.chals(p) == base(old, d, p));
        assert(RAND_LEN == 129);
        lemma_timer_slice(old.hist, at.0, at.1, conn, 0);
    }
    assert forall|p: PathId, i: int, q: PathId, j: int| #![trigger b.chals(p)[i], b.chals(q)[j]]
        base(old, d, p).len() <= i < b.chals(p).len() && base(old, d, q).len() <= j < b.chals(q).len() && spot_of(b, mid, p, i, at.1) == spot_of(
            b,
            mid,
            q,
            j,
            at.1,
        ) implies p == q && i == j by {
        // one slice, so one challenge
        assert(a.chals(p) == base(old, d, p) && a.chals(q) == base(old, d, q));
        assert((b.chals(p)[i]).0 == 0 && (b.chals(q)[j]).0 == 0);
    }
    mid
}

proof fn lemma_only(old: SpecServer, new: SpecServer, c: ConnId, moved: bool, mid: spec_fn(PathId) -> int, at: (int, int))
    requires
        units_frame(old, new, Some(c)),
        new.slots.contains_key(c) ==> {
            &&& old.slots.contains_key(c) ==> old.slots[c].addrs.submap_of(new.slots[c].addrs)
            &&& if moved {
                placed(old, c, paths_of(new.slots[c].q), mid, at)
            } else {
                old.slots.contains_key(c) && chals_same(paths_of(old.slots[c].q), paths_of(new.slots[c].q))
            }
        },
    ensures
        unit_started(old, new, if moved { Some(c) } else { None }, mid, at),
{
    assert forall|d: ConnId| #[trigger] new.slots.contains_key(d) implies old.slots.contains_key(d) || d == c by {}
}

/// The reset key put into a draw (`rand_keyed`) changes no challenge slice of it.
proof fn lemma_keyed_chals(a: Paths, b: Paths, rnd: SpecRand, key: Seq<u8>)
    requires
        rnd.conn.len() == RAND_LEN,
        chals_from(a, b, rand_keyed(rnd, key).conn, 0, 4),
    ensures
        chals_from(a, b, rnd.conn, 0, 4),
{
    reveal(chals_from);
    let k = rand_keyed(rnd, key).conn;
    assert forall|j: int| 0 <= j < 4 implies rand_chal(k, j) == #[trigger] rand_chal(rnd.conn, j) by {
        assert(RAND_LEN == 129);
        assert(rand_chal(k, j) =~= rand_chal(rnd.conn, j));
    }
}

/// A datagram unit.
#[verifier::spinoff_prover]
proof fn lemma_datagram_started(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, at: int) -> (r: (Option<ConnId>,
    spec_fn(PathId) -> int))
    requires
        old.hist.len() > 0 && old.hist[0] is Start,
        work_took(old.hist, at, rnd),
        dispatch_ok(old, d, from, now, rnd, new),
    ensures
        unit_started(old, new, r.0, r.1, (at, 1)),
{
    let none = |p: PathId| 0int;
    match shell_route(old, d, from) {
        SpecRoute::Existing(c) if old.slots.contains_key(c) && delivered(old, c, d, from, now, rnd, new) => {
            let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
            let (a, b) = (paths_of(old.slots[c].q), paths_of(new.slots[c].q));
            lemma_started_receive(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
            let mid = lemma_started_placed(old, c, a, b, rnd, at);
            assert forall|p: PathId| #[trigger] old.slots[c].addrs.dom().contains(p) implies new.slots[c].addrs.dom().contains(p)
                && old.slots[c].addrs[p] == new.slots[c].addrs[p] by {
                assert(old.slots[c].addrs.contains_key(p));
                if p != path {
                    assert(new.slots[c].addrs.contains_key(p) <==> old.slots[c].addrs.contains_key(p));
                }
            }
            lemma_only(old, new, c, true, mid, (at, 1));
            (Some(c), mid)
        },
        SpecRoute::Reset(c) if old.slots.contains_key(c) => {
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(old.slots[c].q, tail, now, new.slots[c].q, ev);
            lemma_started_never(old.slots[c].q, new.slots[c].q);
            lemma_only(old, new, c, false, none, (at, 1));
            (None, none)
        },
        SpecRoute::NewInitial if accepted(old, d, from, now, rnd, new) => {
            let (c, tp, ev) = choose|c: ConnId, tp: quic::tp::TransportParams, ev: Seq<AppEvent>|
                new.slots.contains_key(c) && !old.slots.contains_key(c) && #[trigger] accepted_ok(d, 0, now, rand_keyed(rnd, old.cfg.reset_key), tp, Some(new.slots[c].q), ev)
                    && units_frame(old, new, Some(c));
            let q = new.slots[c].q;
            let k = rand_keyed(rnd, old.cfg.reset_key);
            lemma_started_accept(d, 0, now, k, tp, q, ev);
            let b = paths_of(q);
            let a = choose|a: Paths| #[trigger] chals_from(a, b, k.conn, 0, 4) && forall|p: PathId| #[trigger] a.chals(p) == Seq::<
                (int, Seq<u8>),
            >::empty();
            lemma_keyed_chals(a, b, rnd, old.cfg.reset_key);
            lemma_chals_kept(b, b, rnd.refeed, 0);
            lemma_chals_ext(b, b, b, b, rnd.refeed, 0, 4);
            assert(started(a, b, rnd));
            let mid = lemma_started_placed(old, c, a, b, rnd, at);
            lemma_only(old, new, c, true, mid, (at, 1));
            (Some(c), mid)
        },
        _ => {
            assert(new.slots == old.slots);
            (None, none)
        },
    }
}

/// One unit: the slot that started challenges, if one did, with the draw the unit took.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_started(old: SpecServer, u: Unit, new: SpecServer, at: (int, int)) -> (r: (Option<ConnId>, spec_fn(PathId) -> int))
    requires
        old.hist.len() > 0 && old.hist[0] is Start,
        unit_ok(old, u, new),
        draws(u) ==> drew_at(old.hist, u, at),
    ensures
        unit_started(old, new, r.0, r.1, at),
        r.0 is Some ==> u is Datagram || u is Pump || u is Timer,
{
    let none = |p: PathId| 0int;
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            assert(at == (at.0, 1int));
            lemma_datagram_started(old, d, from, now, rnd, new, at.0)
        },
        Unit::Timer { now, rnd } => {
            let (c, ev) = choose|c: ConnId, ev: Seq<AppEvent>|
                old.timers.contains_key(c) && old.slots.contains_key(c) && new.slots.contains_key(c) && #[trigger] timeout_step(
                    old.slots[c].q, now, rnd.conn, new.slots[c].q, ev) && units_frame(old, new, Some(c)) && new.slots[c].addrs
                    == old.slots[c].addrs;
            lemma_started_timeout(old.slots[c].q, now, rnd.conn, new.slots[c].q, ev);
            let mid = lemma_timer_placed(old, c, paths_of(old.slots[c].q), paths_of(new.slots[c].q), rnd.conn, at);
            lemma_only(old, new, c, true, mid, at);
            (Some(c), mid)
        },
        Unit::Told { c, .. } => {
            lemma_started_never(old.slots[c].q, new.slots[c].q);
            lemma_only(old, new, c, false, none, at);
            (None, none)
        },
        Unit::Pump { now, rnd } => {
            let (c, ev, prog) = choose|c: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
                old.backlog.contains(c) && old.slots.contains_key(c) && new.slots.contains_key(c) && #[trigger] pump_step(
                    old.slots[c].q, now, rnd, new.slots[c].q, ev, prog) && units_frame(old, new, Some(c)) && new.slots[c].addrs
                    == old.slots[c].addrs;
            lemma_started_pump(old.slots[c].q, now, rnd, new.slots[c].q, ev, prog);
            assert(at == (at.0, 1int));
            crate::theorem::lemma_drew_took(old.hist, u, at, rnd);
            let mid = lemma_started_placed(old, c, paths_of(old.slots[c].q), paths_of(new.slots[c].q), rnd, at.0);
            lemma_only(old, new, c, true, mid, at);
            (Some(c), mid)
        },
        Unit::Transmit { slot, now } => {
            lemma_sent_none_started(old, slot, now, new);
            lemma_only(old, new, slot, false, none, at);
            (None, none)
        },
        Unit::Slot { c } => {
            if new.slots.contains_key(c) {
                lemma_started_never(old.slots[c].q, new.slots[c].q);
            }
            lemma_only(old, new, c, false, none, at);
            (None, none)
        },
        Unit::Part { c, end, now } => {
            lemma_started_never(old.slots[c].q, new.slots[c].q);
            lemma_only(old, new, c, false, none, at);
            (None, none)
        },
        _ => {
            assert(new.slots == old.slots);
            (None, none)
        },
    }
}

/// The challenge data `y` of a datagram to `to`: the latest started on a path to that address.
pub open spec fn last_to(s: SpecSlot, to: Addr, y: Seq<u8>) -> bool {
    exists|p: PathId| #[trigger] s.addrs.contains_key(p) && s.addrs[p] == to && paths_of(s.q).chals(p).len() > 0 && paths_of(s.q).chals(p).last().1
        == y
}

/// Along a transmit unit's chain no challenge is started, and each datagram carries only the latest on its path.
#[verifier::spinoff_prover]
pub proof fn lemma_chain_chals(old: SpecServer, slot: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, n: int)
    requires
        sends_chain(old, slot, now, new, chain, paths),
        0 <= n < chain.len(),
    ensures
        chals_same(paths_of(old.slots[slot].q), paths_of(chain[n])),
        n < chain.len() - 1 ==> sent_log(chain[n]).len() == sent_log(old.slots[slot].q).len() + n,
        n == chain.len() - 1 ==> sent_log(chain[n]).len() == sent_log(old.slots[slot].q).len() + n - 1,
        forall|m: int, k: int, i: int| #![trigger sent_log(chain[n])[m][k].frames[i]]
            sent_log(old.slots[slot].q).len() <= m < sent_log(chain[n]).len() && 0 <= k < sent_log(chain[n])[m].len() && 0 <= i < sent_log(
                chain[n],
            )[m][k].frames.len() ==> (sent_log(chain[n])[m][k].frames[i] matches SpecFrame::PathChallenge(y) ==> last_to(
                old.slots[slot],
                ev_peer(new.hist[old.hist.len() + m - sent_log(old.slots[slot].q).len()]),
                y,
            )),
    decreases n,
{
    if n > 0 {
        let k = n - 1;
        lemma_chain_chals(old, slot, now, new, chain, paths, k);
        let (s, a, b) = (old.slots[slot], chain[k], chain[n]);
        assert(chals_same(paths_of(a), paths_of(b))) by {
            lemma_started_never(a, b);
            if k < chain.len() - 2 {
                assert(sent_at(new.hist, old.hist.len() as int, s, now, paths, chain, k));
                assert(transmit_step(a, now, b, Some(paths[k]), ev_data(new.hist[old.hist.len() + k])));
            } else if b != a {
                assert(transmit_step(a, now, b, None, Seq::empty()));
            }
        }
        assert forall|p: PathId| #[trigger] paths_of(b).chals(p) == paths_of(s.q).chals(p) by {
            assert(paths_of(a).chals(p) == paths_of(s.q).chals(p));
        }
        if k < chain.len() - 2 {
            let e = new.hist[old.hist.len() + k];
            assert(sent_at(new.hist, old.hist.len() as int, s, now, paths, chain, k));
            lemma_sent_transmit(a, now, b, Some(paths[k]), ev_data(e));
            lemma_chals_transmit(a, now, b, paths[k], ev_data(e));
            let d = b.h3s.conn.v_out_log().last();
            assert(sent_log(b) =~= sent_log(a).push(d.packets));
            assert forall|m: int, k2: int, i: int| #![trigger sent_log(b)[m][k2].frames[i]]
                sent_log(s.q).len() <= m < sent_log(b).len() && 0 <= k2 < sent_log(b)[m].len() && 0 <= i < sent_log(b)[m][k2].frames.len() implies (
            sent_log(b)[m][k2].frames[i] matches SpecFrame::PathChallenge(y) ==> last_to(
                s,
                ev_peer(new.hist[old.hist.len() + m - sent_log(s.q).len()]),
                y,
            )) by {
                if m < sent_log(a).len() {
                    assert(sent_log(b)[m] == sent_log(a)[m]);
                    assert(sent_log(a)[m][k2].frames[i] == sent_log(b)[m][k2].frames[i]);
                } else {
                    assert(sent_log(b)[m] == d.packets);
                    assert(paths_of(a).chals(paths[k]) == paths_of(s.q).chals(paths[k]));
                    assert(s.addrs.contains_key(paths[k]));
                    assert(d.packets[k2].frames[i] == sent_log(b)[m][k2].frames[i]);
                }
            }
        } else {
            if b != a {
                lemma_sent_transmit(a, now, b, None, Seq::empty());
            }
            assert(sent_log(b) =~= sent_log(a));
            assert forall|m: int, k2: int, i: int| #![trigger sent_log(b)[m][k2].frames[i]]
                sent_log(s.q).len() <= m < sent_log(b).len() && 0 <= k2 < sent_log(b)[m].len() && 0 <= i < sent_log(b)[m][k2].frames.len() implies (
            sent_log(b)[m][k2].frames[i] matches SpecFrame::PathChallenge(y) ==> last_to(
                s,
                ev_peer(new.hist[old.hist.len() + m - sent_log(s.q).len()]),
                y,
            )) by {
                assert(sent_log(a)[m][k2].frames[i] == sent_log(b)[m][k2].frames[i]);
            }
        }
    } else {
        assert(chain[0] == old.slots[slot].q);
        assert(sent_log(chain[n]).len() == sent_log(old.slots[slot].q).len());
    }
}

proof fn lemma_sent_none_started(old: SpecServer, slot: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, slot, now, new),
    ensures
        chals_same(paths_of(old.slots[slot].q), paths_of(new.slots[slot].q)),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, slot, now, new, chain, paths);
    lemma_chain_chals(old, slot, now, new, chain, paths, chain.len() - 1);
}

// =====================================================================================================================
// The places, one unit on
// =====================================================================================================================

pub open spec fn placed_on(old: SpecServer, new: SpecServer, w: World, w2: World, ch: Chals, mid: (spec_fn(PathId) -> int, (int, int))) -> Chals {
    Chals {
        cnt: |j: int, p: PathId| if led(w2, j) { paths_of(new.slots[leader(w2, j)].q).chals(p).len() } else { (ch.cnt)(j, p) },
        loc: |j: int, p: PathId, i: int|
            if j < w.ls.len() && held(ch, j, p, i) {
                (ch.loc)(j, p, i)
            } else {
                (mid.1.0, spot_of(paths_of(new.slots[leader(w2, j)].q), mid.0, p, i, mid.1.1))
            },
    }
}

/// The unit `lemma_challenged_step` is about.
pub open spec fn step_on(old: SpecServer, new: SpecServer, w: World, w2: World, ch: Chals, b: int, c: Option<ConnId>, mid: (spec_fn(PathId) -> int, (int, int)))
    -> bool {
    &&& chals_told(old, w, ch, b)
    &&& world_ok(old, w) && world_ok(new, w2)
    &&& carried(w, w2) && w.ls.len() <= w2.ls.len()
    &&& old.hist.is_prefix_of(new.hist)
    &&& unit_started(old, new, c, mid.0, mid.1)
    &&& c is Some ==> 0 <= mid.1.0 && b <= rank(mid.1)
}

pub proof fn lemma_leader(s: SpecServer, w: World, d: ConnId)
    requires
        world_ok(s, w),
        w.who.contains_key(d),
    ensures
        led(w, w.who[d]) && leader(w, w.who[d]) == d,
        s.slots.contains_key(d),
{
    let j = w.who[d];
    assert(led(w, j));
    let e = leader(w, j);
    assert(w.who.contains_key(e) && w.who[e] == j);
    assert(w.who.dom().contains(d));
}

/// What a led life had, by its slot.
proof fn lemma_base(old: SpecServer, new: SpecServer, w: World, w2: World, ch: Chals, b: int, c: Option<ConnId>, mid: (spec_fn(PathId) -> int, (int, int)), d: ConnId, p: PathId)
    requires
        step_on(old, new, w, w2, ch, b, c, mid),
        w2.who.contains_key(d),
    ensures
        new.slots.contains_key(d),
        led(w2, w2.who[d]) && leader(w2, w2.who[d]) == d,
        w2.who[d] < w.ls.len() <==> old.slots.contains_key(d),
        w2.who[d] < w.ls.len() ==> w.who.contains_key(d) && w.who[d] == w2.who[d] && (ch.cnt)(w2.who[d], p) == base(old, d, p).len(),
        base(old, d, p).is_prefix_of(paths_of(new.slots[d].q).chals(p)),
        c != Some(d) ==> paths_of(new.slots[d].q).chals(p) == base(old, d, p),
{
    lemma_leader(new, w2, d);
    reveal(conn_placed);
    reveal(placed);
    assert(w.who.dom().contains(d) <==> old.slots.dom().contains(d));
    if w.who.contains_key(d) {
        assert(w2.who[d] == w.who[d]);
        assert((ch.cnt)(w.who[d], p) == paths_of(old.slots[d].q).chals(p).len());
    }
    let q = paths_of(new.slots[d].q).chals(p);
    if c != Some(d) {
        assert(q == base(old, d, p));
        assert(q.take(q.len() as int) =~= q);
    }
}

/// A challenge of the lives after the unit: one there was, or a new one of slot `c`.
proof fn lemma_held(old: SpecServer, new: SpecServer, w: World, w2: World, ch: Chals, b: int, c: Option<ConnId>, mid: (spec_fn(PathId) -> int, (int, int)), j: int, p: PathId, i: int)
    requires
        step_on(old, new, w, w2, ch, b, c, mid),
        0 <= j < w2.ls.len(),
        held(placed_on(old, new, w, w2, ch, mid), j, p, i),
    ensures
        ({
            let loc = (placed_on(old, new, w, w2, ch, mid).loc)(j, p, i);
            if j < w.ls.len() && held(ch, j, p, i) {
                loc == (ch.loc)(j, p, i)
            } else {
                &&& c matches Some(d) && w2.who.contains_key(d) && w2.who[d] == j
                &&& c matches Some(d) && base(old, d, p).len() <= i < paths_of(new.slots[d].q).chals(p).len() && loc == (
                    mid.1.0,
                    spot_of(paths_of(new.slots[d].q), mid.0, p, i, mid.1.1),
                )
            }
        }),
{
    if led(w2, j) {
        let d = leader(w2, j);
        assert(w2.who.contains_key(d) && w2.who[d] == j);
        lemma_base(old, new, w, w2, ch, b, c, mid, d, p);
    } else {
        assert(j < w.ls.len()) by {
            if j >= w.ls.len() {
                assert(w2.ls[j].chals == w2.ls[j].chals);
            }
        }
    }
}

/// A new challenge is in the unit's part of the draw.
proof fn lemma_held_rank(old: SpecServer, new: SpecServer, w: World, w2: World, ch: Chals, b: int, c: Option<ConnId>, mid: (spec_fn(PathId) -> int, (int, int)), j: int, p: PathId, i: int)
    requires
        step_on(old, new, w, w2, ch, b, c, mid),
        0 <= j < w2.ls.len(),
        held(placed_on(old, new, w, w2, ch, mid), j, p, i),
    ensures
        !(j < w.ls.len() && held(ch, j, p, i)) ==> c is Some && rank_of((placed_on(old, new, w, w2, ch, mid).loc)(j, p, i)) == rank(mid.1),
{
    lemma_held(old, new, w, w2, ch, b, c, mid, j, p, i);
    if !(j < w.ls.len() && held(ch, j, p, i)) {
        let d = c->0;
        assert(w2.who.dom().contains(d));
        assert(new.slots.contains_key(d));
        reveal(placed);
        let ps = paths_of(new.slots[d].q);
        assert(placed(old, d, ps, mid.0, mid.1));
        assert(ps.chals(p)[i] == ps.chals(p)[i]);
        assert(rank_of((mid.1.0, spot_of(ps, mid.0, p, i, mid.1.1))) == rank(mid.1));
    }
}

/// What a life had held it still holds, at the same place.
proof fn lemma_kept(old: SpecServer, new: SpecServer, w: World, w2: World, ch: Chals, b: int, c: Option<ConnId>, mid: (spec_fn(PathId) -> int, (int, int)), j: int, p: PathId, i: int)
    requires
        step_on(old, new, w, w2, ch, b, c, mid),
        0 <= j < w.ls.len(),
        held(ch, j, p, i),
    ensures
        held(placed_on(old, new, w, w2, ch, mid), j, p, i),
        (placed_on(old, new, w, w2, ch, mid).loc)(j, p, i) == (ch.loc)(j, p, i),
{
    if led(w2, j) {
        let d = leader(w2, j);
        assert(w2.who.contains_key(d) && w2.who[d] == j);
        lemma_base(old, new, w, w2, ch, b, c, mid, d, p);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_step_apart(old: SpecServer, new: SpecServer, w: World, w2: World, ch: Chals, b: int, c: Option<ConnId>, mid: (spec_fn(PathId) -> int, (int, int)), b2: int)
    requires
        step_on(old, new, w, w2, ch, b, c, mid),
        b <= b2,
        c is Some ==> rank(mid.1) < b2,
    ensures
        places_apart(placed_on(old, new, w, w2, ch, mid), w2.ls.len() as int, b2),
{
    let ch2 = placed_on(old, new, w, w2, ch, mid);
    let n = w2.ls.len() as int;
    assert forall|j: int, p: PathId, i: int| 0 <= j < n && #[trigger] held(ch2, j, p, i) implies 0 <= (ch2.loc)(j, p, i).0 && rank_of(
        (ch2.loc)(j, p, i),
    ) < b2 by {
        lemma_held(old, new, w, w2, ch, b, c, mid, j, p, i);
        lemma_held_rank(old, new, w, w2, ch, b, c, mid, j, p, i);
    }
    assert forall|j: int, p: PathId, i: int, k: int, q: PathId, m: int|
        0 <= j < n && 0 <= k < n && #[trigger] held(ch2, j, p, i) && #[trigger] held(ch2, k, q, m) && (ch2.loc)(j, p, i) == (ch2.loc)(k, q, m)
            implies j == k && p == q && i == m by {
        lemma_held(old, new, w, w2, ch, b, c, mid, j, p, i);
        lemma_held(old, new, w, w2, ch, b, c, mid, k, q, m);
        lemma_held_rank(old, new, w, w2, ch, b, c, mid, j, p, i);
        lemma_held_rank(old, new, w, w2, ch, b, c, mid, k, q, m);
        let (x, y) = (j < w.ls.len() && held(ch, j, p, i), k < w.ls.len() && held(ch, k, q, m));
        if !x && !y {
            let d = c->0;
            let ps = paths_of(new.slots[d].q);
            assert(w2.who.dom().contains(d));
            assert(new.slots.contains_key(d));
            reveal(placed);
            assert(placed(old, d, ps, mid.0, mid.1));
            assert(ps.chals(p)[i] == ps.chals(p)[i] && ps.chals(q)[m] == ps.chals(q)[m]);
        }
    }
}

/// The value of `sent_to`.
pub proof fn lemma_sent_to(ch: Chals, n: int, b: int, j: int, addrs: Map<PathId, Addr>, p: PathId, i: int)
    requires
        places_apart(ch, n, b),
        0 <= j < n,
        addrs.contains_key(p),
        held(ch, j, p, i),
    ensures
        sent_to(ch, j, addrs).contains_pair((ch.loc)(j, p, i), addrs[p]),
{
    let k = (ch.loc)(j, p, i);
    assert(at_loc(ch, j, addrs, k, p, i));
    let y = (p, i);
    assert(at_loc(ch, j, addrs, k, y.0, y.1));
    let x = choose|x: (PathId, int)| #[trigger] at_loc(ch, j, addrs, k, x.0, x.1);
    assert(at_loc(ch, j, addrs, k, x.0, x.1));
    assert(x.0 == p);
}

#[verifier::spinoff_prover]
proof fn lemma_step_placed(old: SpecServer, new: SpecServer, w: World, w2: World, ch: Chals, b: int, c: Option<ConnId>, mid: (spec_fn(PathId) -> int, (int, int)), d: ConnId)
    requires
        step_on(old, new, w, w2, ch, b, c, mid),
        w2.who.contains_key(d),
    ensures
        conn_placed(new.hist, placed_on(old, new, w, w2, ch, mid), w2.who[d], paths_of(new.slots[d].q)),
{
    let ch2 = placed_on(old, new, w, w2, ch, mid);
    let j = w2.who[d];
    let ps = paths_of(new.slots[d].q);
    lemma_leader(new, w2, d);
    reveal(conn_placed);
    assert forall|p: PathId, i: int| #[trigger] held(ch2, j, p, i) implies drawn_at(
        new.hist,
        new.hist.len() as int,
        Use::Challenge,
        ps.chals(p)[i].1,
        (ch2.loc)(j, p, i).0,
        (ch2.loc)(j, p, i).1,
    ) by {
        lemma_held(old, new, w, w2, ch, b, c, mid, j, p, i);
        lemma_base(old, new, w, w2, ch, b, c, mid, d, p);
        let (q, o) = (ch2.loc)(j, p, i);
        let n = old.hist.len() as int;
        if j < w.ls.len() && held(ch, j, p, i) {
            assert(conn_placed(old.hist, ch, w.who[d], paths_of(old.slots[d].q)));
            assert(ps.chals(p)[i] == ps.chals(p).take(base(old, d, p).len() as int)[i]);
            assert(drawn_at(old.hist, n, Use::Challenge, ps.chals(p)[i].1, q, o));
        } else {
            assert(c->0 == d);
            reveal(placed);
            assert(placed(old, d, ps, mid.0, mid.1));
            assert(drawn_at(old.hist, n, Use::Challenge, ps.chals(p)[i].1, q, o));
        }
        lemma_tick_prefix(old.hist, new.hist, q);
        assert(new.hist.take(n)[q] == new.hist[q]);
    }
}

/// The draws of a life grew, and are ones of its challenges.
#[verifier::spinoff_prover]
proof fn lemma_step_life(old: SpecServer, new: SpecServer, w: World, w2: World, ch: Chals, b: int, c: Option<ConnId>, mid: (spec_fn(PathId) -> int, (int, int)), b2: int, tk: IdPlaces, j: int)
    requires
        step_on(old, new, w, w2, ch, b, c, mid),
        places_apart(placed_on(old, new, w, w2, ch, mid), w2.ls.len() as int, b2),
        0 <= j < w2.ls.len(),
    ensures
        w2.ls[j].chals.submap_of(fill_one(new, w2, placed_on(old, new, w, w2, ch, mid), tk, j).chals),
        from_places(placed_on(old, new, w, w2, ch, mid), j, fill_one(new, w2, placed_on(old, new, w, w2, ch, mid), tk, j)),
{
    let ch2 = placed_on(old, new, w, w2, ch, mid);
    let (l, f) = (w2.ls[j], fill_one(new, w2, ch2, tk, j));
    if led(w2, j) {
        let d = leader(w2, j);
        assert(w2.who.contains_key(d) && w2.who[d] == j);
        lemma_leader(new, w2, d);
        let addrs = new.slots[d].addrs;
        assert forall|k: (int, int)| #[trigger] l.chals.dom().contains(k) implies f.chals.dom().contains(k) && l.chals[k] == f.chals[k] by {
            assert(j < w.ls.len());
            lemma_base(old, new, w, w2, ch, b, c, mid, d, 0);
            let a0 = old.slots[d].addrs;
            assert(l.chals == sent_to(ch, j, a0));
            let (p, i) = choose|p: PathId, i: int| #[trigger] at_loc(ch, j, a0, k, p, i);
            lemma_sent_to(ch, w.ls.len() as int, b, j, a0, p, i);
            lemma_kept(old, new, w, w2, ch, b, c, mid, j, p, i);
            assert(a0.dom().contains(p));
            assert(addrs.dom().contains(p) && addrs[p] == a0[p]);
            lemma_sent_to(ch2, w2.ls.len() as int, b2, j, addrs, p, i);
        }
        assert forall|k: (int, int)| #[trigger] f.chals.dom().contains(k) implies exists|p: PathId, i: int| #[trigger] held(ch2, j, p, i) && (ch2.loc)(
            j,
            p,
            i,
        ) == k by {
            let (p, i) = choose|p: PathId, i: int| #[trigger] at_loc(ch2, j, addrs, k, p, i);
            assert(held(ch2, j, p, i));
        }
    } else {
        assert(j < w.ls.len()) by {
            assert(over(w2.ls[j]) || led(w2, j));
        }
        assert(l.chals == w.ls[j].chals);
        assert forall|k: (int, int)| #[trigger] f.chals.dom().contains(k) implies exists|p: PathId, i: int| #[trigger] held(ch2, j, p, i) && (ch2.loc)(
            j,
            p,
            i,
        ) == k by {
            assert(from_places(ch, j, w.ls[j]));
            assert(w.ls[j].chals.dom().contains(k));
            let (p, i) = choose|p: PathId, i: int| #[trigger] held(ch, j, p, i) && (ch.loc)(j, p, i) == k;
            lemma_kept(old, new, w, w2, ch, b, c, mid, j, p, i);
        }
    }
}

/// One unit: the places of the lives after it (whose tokens are `tk`'s, `tokens.rs`).
#[verifier::spinoff_prover]
pub proof fn lemma_challenged_step(old: SpecServer, new: SpecServer, w: World, w2: World, ch: Chals, b: int, c: Option<ConnId>, mid: (spec_fn(PathId) -> int, (int, int)), b2: int, tk: IdPlaces)
    -> (ch2: Chals)
    requires
        step_on(old, new, w, w2, ch, b, c, mid),
        b <= b2 <= 4 * new.hist.len(),
        c is Some ==> rank(mid.1) < b2,
    ensures
        chals_told(new, filled(new, w2, ch2, tk), ch2, b2),
        forall|j: int| 0 <= j < w2.ls.len() ==> (#[trigger] w2.ls[j]).chals.submap_of(fill_one(new, w2, ch2, tk, j).chals),
        ch2 == placed_on(old, new, w, w2, ch, mid),
{
    let ch2 = placed_on(old, new, w, w2, ch, mid);
    let f = filled(new, w2, ch2, tk);
    lemma_step_apart(old, new, w, w2, ch, b, c, mid, b2);
    assert forall|d: ConnId| #[trigger] f.who.contains_key(d) implies conn_placed(new.hist, ch2, f.who[d], paths_of(new.slots[d].q))
        && f.ls[f.who[d]].chals == sent_to(ch2, f.who[d], new.slots[d].addrs) by {
        lemma_step_placed(old, new, w, w2, ch, b, c, mid, d);
        lemma_leader(new, w2, d);
    }
    assert forall|j: int| 0 <= j < f.ls.len() implies from_places(ch2, j, #[trigger] f.ls[j]) by {
        lemma_step_life(old, new, w, w2, ch, b, c, mid, b2, tk, j);
    }
    assert forall|j: int| 0 <= j < w2.ls.len() implies (#[trigger] w2.ls[j]).chals.submap_of(fill_one(new, w2, ch2, tk, j).chals) by {
        lemma_step_life(old, new, w, w2, ch, b, c, mid, b2, tk, j);
    }
    ch2
}

// =====================================================================================================================
// What the lives sent
// =====================================================================================================================

/// `fresh_ok`'s path challenges: each is a draw of the life's, for the address the datagram went to.
pub open spec fn chals_fresh(h: Seq<Ev>, l: Life, at: int, p: SpecOutPacket) -> bool {
    forall|i: int|
        0 <= i < p.frames.len() ==> (#[trigger] p.frames[i] matches SpecFrame::PathChallenge(x) ==> exists|q: int, o: int| #[trigger]
            drawn_at(h, at, Use::Challenge, x, q, o) && l.chals.contains_pair((q, o), ev_peer(h[at])))
}

pub open spec fn chals_in(h: Seq<Ev>, l: Life) -> bool {
    forall|i: int|
        0 <= i < l.acts.len() ==> (#[trigger] l.acts[i] matches Act::Sent { at, ps, .. } ==> forall|k: int|
            0 <= k < ps.len() ==> chals_fresh(h, l, at, #[trigger] ps[k]))
}

pub open spec fn all_challenged(h: Seq<Ev>, ls: Seq<Life>) -> bool {
    forall|j: int| 0 <= j < ls.len() ==> chals_in(h, #[trigger] ls[j])
}

/// No draw of challenge data is in two lives (`rand_apart`).
pub open spec fn chals_apart(ls: Seq<Life>) -> bool {
    forall|j: int, k: int| 0 <= j < ls.len() && 0 <= k < ls.len() && j != k ==> (#[trigger] ls[j]).chals.dom().disjoint((#[trigger] ls[k]).chals.dom())
}

pub proof fn lemma_chals_apart(s: SpecServer, w: World, ch: Chals, b: int)
    requires
        chals_told(s, w, ch, b),
    ensures
        chals_apart(w.ls),
{
    assert forall|j: int, k: int| 0 <= j < w.ls.len() && 0 <= k < w.ls.len() && j != k implies (#[trigger] w.ls[j]).chals.dom().disjoint(
        (#[trigger] w.ls[k]).chals.dom(),
    ) by {
        assert forall|x: (int, int)| w.ls[j].chals.dom().contains(x) implies !w.ls[k].chals.dom().contains(x) by {
            assert(from_places(ch, j, w.ls[j]) && from_places(ch, k, w.ls[k]));
        }
    }
}

/// A packet sent before, over a longer history and a life with more draws.
proof fn lemma_chals_later(h: Seq<Ev>, h2: Seq<Ev>, l: Life, m: Life, at: int, p: SpecOutPacket)
    requires
        chals_fresh(h, l, at, p),
        h.is_prefix_of(h2),
        0 <= at < h.len(),
        l.chals.submap_of(m.chals),
    ensures
        chals_fresh(h2, m, at, p),
{
    assert(h2.take(h.len() as int)[at] == h2[at]);
    assert forall|i: int| 0 <= i < p.frames.len() implies (#[trigger] p.frames[i] matches SpecFrame::PathChallenge(x) ==> exists|q: int, o: int|
        #[trigger] drawn_at(h2, at, Use::Challenge, x, q, o) && m.chals.contains_pair((q, o), ev_peer(h2[at]))) by {
        if let SpecFrame::PathChallenge(x) = p.frames[i] {
            let (q, o) = choose|q: int, o: int| #[trigger]
                drawn_at(h, at, Use::Challenge, x, q, o) && l.chals.contains_pair((q, o), ev_peer(h[at]));
            lemma_tick_prefix(h, h2, q);
            assert(h2.take(h.len() as int)[q] == h2[q]);
            assert(l.chals.dom().contains((q, o)));
            assert(drawn_at(h2, at, Use::Challenge, x, q, o));
        }
    }
}

/// A packet a transmit unit sent.
#[verifier::spinoff_prover]
proof fn lemma_transmit_challenged(old: SpecServer, u: Unit, new: SpecServer, f: World, ch: Chals, b: int, c: ConnId, m: int, at: int, k: int)
    requires
        unit_ok(old, u, new),
        u is Transmit,
        old.slots.contains_key(c) && new.slots.contains_key(c),
        sent_log(old.slots[c].q).len() <= m < sent_log(new.slots[c].q).len(),
        at == old.hist.len() + m - sent_log(old.slots[c].q).len(),
        0 <= k < sent_log(new.slots[c].q)[m].len(),
        world_ok(new, f),
        f.who.contains_key(c),
        chals_told(new, f, ch, b),
        b <= 4 * old.hist.len(),
    ensures
        chals_fresh(new.hist, f.ls[f.who[c]], at, sent_log(new.slots[c].q)[m][k]),
{
    if let Unit::Transmit { slot, now } = u {
        assert(units_frame(old, new, Some(slot)));
        assert(slot == c);
        let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, slot, now, new, chain, paths);
        let n = chain.len() - 1;
        lemma_chain_chals(old, slot, now, new, chain, paths, n);
        let (p, l, j) = (sent_log(new.slots[c].q)[m][k], f.ls[f.who[c]], f.who[c]);
        let ps = paths_of(new.slots[c].q);
        assert(chain[n] == new.slots[c].q);
        assert forall|i: int| 0 <= i < p.frames.len() implies (#[trigger] p.frames[i] matches SpecFrame::PathChallenge(x) ==> exists|q: int, o: int|
            #[trigger] drawn_at(new.hist, at, Use::Challenge, x, q, o) && l.chals.contains_pair((q, o), ev_peer(new.hist[at]))) by {
            if let SpecFrame::PathChallenge(x) = p.frames[i] {
                assert(sent_log(chain[n])[m][k].frames[i] == p.frames[i]);
                let s = old.slots[c];
                let to = ev_peer(new.hist[at]);
                assert(last_to(s, to, x));
                let y = choose|y: PathId| #[trigger] s.addrs.contains_key(y) && s.addrs[y] == to && paths_of(s.q).chals(y).len() > 0 && paths_of(
                    s.q,
                ).chals(y).last().1 == x;
                assert(ps.chals(y) == paths_of(s.q).chals(y));
                let e = ps.chals(y).len() - 1;
                reveal(conn_placed);
                assert((ch.cnt)(j, y) == ps.chals(y).len());
                assert(held(ch, j, y, e));
                assert(new.slots[c].addrs == s.addrs);
                lemma_sent_to(ch, f.ls.len() as int, b, j, s.addrs, y, e);
                let (q, o) = (ch.loc)(j, y, e);
                assert(drawn_at(new.hist, at, Use::Challenge, x, q, o));
            }
        }
    }
}

/// Packet `k` of an act that life `j` had before the unit, `m` the life after it.
proof fn lemma_old_act_challenged(old: SpecServer, h2: Seq<Ev>, w: World, m: Life, j: int, i: int, k: int)
    requires
        old.hist.is_prefix_of(h2),
        all_challenged(old.hist, w.ls),
        world_ok(old, w),
        0 <= j < w.ls.len(),
        life_grows(w.ls[j], m),
        0 <= i < w.ls[j].acts.len(),
        m.acts[i] is Sent,
        0 <= k < m.acts[i]->Sent_ps.len(),
    ensures
        chals_fresh(h2, m, m.acts[i]->Sent_at, m.acts[i]->Sent_ps[k]),
{
    let (at, ps) = (m.acts[i]->Sent_at, m.acts[i]->Sent_ps);
    assert(w.ls[j].acts[i] == m.acts.take(w.ls[j].acts.len() as int)[i]);
    assert(chals_in(old.hist, w.ls[j]));
    assert(owns(old.hist, w.owner, w.ls[j], j) && takes(w.ls[j].acts[i], at));
    lemma_chals_later(old.hist, h2, w.ls[j], m, at, ps[k]);
}

/// Packet `k` of act `i` of life `j` after one unit (`lemma_unit_challenged`).
#[verifier::spinoff_prover]
proof fn lemma_act_challenged(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, f: World, ch: Chals, b: int, j: int, i: int, k: int)
    requires
        unit_ok(old, u, new),
        old.hist.is_prefix_of(new.hist),
        all_challenged(old.hist, w.ls),
        world_ok(old, w),
        world_ok(new, f),
        grows(w.ls, f.ls),
        f.who == w2.who,
        f.ls.len() == w2.ls.len(),
        forall|j: int| 0 <= j < f.ls.len() ==> (#[trigger] f.ls[j]).acts == w2.ls[j].acts,
        sends_new(old, new, w, w2),
        u is Transmit || logs_same(old, new),
        chals_told(new, f, ch, b),
        u is Transmit ==> b <= 4 * old.hist.len(),
        0 <= j < f.ls.len(),
        0 <= i < f.ls[j].acts.len(),
        f.ls[j].acts[i] is Sent,
        0 <= k < f.ls[j].acts[i]->Sent_ps.len(),
    ensures
        chals_fresh(new.hist, f.ls[j], f.ls[j].acts[i]->Sent_at, f.ls[j].acts[i]->Sent_ps[k]),
{
    let (at, ps) = (f.ls[j].acts[i]->Sent_at, f.ls[j].acts[i]->Sent_ps);
    assert(f.ls[j].acts == w2.ls[j].acts);
    assert(w2.ls[j].acts[i] == f.ls[j].acts[i]);
    if j < w.ls.len() && i < w.ls[j].acts.len() {
        assert(life_grows(w.ls[j], f.ls[j]));
        lemma_old_act_challenged(old, new.hist, w, f.ls[j], j, i, k);
    } else {
        let (c, m) = choose|c: ConnId, m: int| #[trigger] logged_since(old, new, c, m, at, ps) && w2.who.contains_key(c) && w2.who[c]
            == j;
        assert(logged_since(old, new, c, m, at, ps));
        lemma_transmit_challenged(old, u, new, f, ch, b, c, m, at, k);
    }
}

/// The lives after one unit: every path challenge they sent is a draw for the address it went to.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_challenged(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, f: World, ch: Chals, b: int)
    requires
        unit_ok(old, u, new),
        old.hist.is_prefix_of(new.hist),
        all_challenged(old.hist, w.ls),
        world_ok(old, w),
        world_ok(new, f),
        grows(w.ls, f.ls),
        f.who == w2.who,
        f.ls.len() == w2.ls.len(),
        forall|j: int| 0 <= j < f.ls.len() ==> (#[trigger] f.ls[j]).acts == w2.ls[j].acts,
        sends_new(old, new, w, w2),
        u is Transmit || logs_same(old, new),
        chals_told(new, f, ch, b),
        u is Transmit ==> b <= 4 * old.hist.len(),
    ensures
        all_challenged(new.hist, f.ls),
{
    assert forall|j: int| 0 <= j < f.ls.len() implies chals_in(new.hist, #[trigger] f.ls[j]) by {
        assert forall|i: int| 0 <= i < f.ls[j].acts.len() implies (#[trigger] f.ls[j].acts[i] matches Act::Sent { at, ps, .. } ==> forall|k: int|
            0 <= k < ps.len() ==> chals_fresh(new.hist, f.ls[j], at, #[trigger] ps[k])) by {
            if let Act::Sent { at, ps, .. } = f.ls[j].acts[i] {
                assert forall|k: int| 0 <= k < ps.len() implies chals_fresh(new.hist, f.ls[j], at, #[trigger] ps[k]) by {
                    lemma_act_challenged(old, u, new, w, w2, f, ch, b, j, i, k);
                }
            }
        }
    }
}

} // verus!
