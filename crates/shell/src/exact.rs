//! The lives of a run, by equality (docs/areas/cl-exact.md): `led_of` folds one step fn, `led_next`, over the views and units of a
//! run, and `accounted` says that the lives ARE its value. So a run has one list of lives (`lemma_one_account`), in which no act
//! is missing, doubled, moved or made up, and no life is of no connection. What each clause of `lives_told` says of the lives is
//! then a theorem about this value.
//!
//! A step reads the two views and the unit between them, never the rest of the run, so the lives of a longer run go on with those
//! of a shorter (`lemma_led_prefix`). What a unit does not name is named here by a `choose` over those alone. Most have one value
//! (`draw_ix`, `new_slot`, `stash_ix`, and the slot `pumped` has if its connection logged anything); the others choose among equal
//! bytes of one draw (`id_offs`, `chal_mid`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::challenged::*;
use crate::draws::*;
use crate::came::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::issued::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::theorem::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
use quic::datagram::{PathId, SpecPlain};
use quic::h3s_event::AppEvent;
use quic::route::{ConnId, SpecRoute};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_heard::stashed;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::glue::TlsCall;
#[cfg(verus_keep_ghost)]
use quic::h3s_cut::h3_ended;
#[cfg(verus_keep_ghost)]
use quic::h3s_rxall::h3s_read;
#[cfg(verus_keep_ghost)]
use quictls::closing_read::read_before;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::resets::{peer_closed, quiet};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_taken::got_frames;
#[cfg(verus_keep_ghost)]
use crate::master::http::{h3_read, was_replied};

#[cfg(verus_keep_ghost)]
use quic::rfc_resets::reset_told;

verus! {

// =====================================================================================================================
// Where a unit drew
// =====================================================================================================================

/// Unit `u` took part `at` of a draw, and no part before rank `b`.
pub open spec fn drew_from(h: Seq<Ev>, u: Unit, b: int, at: (int, int)) -> bool {
    drew_at(h, u, at) && b <= rank(at)
}

/// `at` is the first such part.
pub open spec fn drew_first(h: Seq<Ev>, u: Unit, b: int, at: (int, int)) -> bool {
    drew_from(h, u, b, at) && forall|x: (int, int)| #[trigger] drew_from(h, u, b, x) ==> rank(at) <= rank(x)
}

/// The rank below which the units before `k` drew, each at the first part left that gives it its bytes.
pub open spec fn drawn_to(run: Seq<SpecServer>, units: Seq<Unit>, k: int) -> int
    decreases k,
{
    if k <= 0 {
        0
    } else if draws(units[k - 1]) {
        rank(choose|at: (int, int)| #[trigger] drew_first(run[k - 1].hist, units[k - 1], drawn_to(run, units, k - 1), at)) + 1
    } else {
        drawn_to(run, units, k - 1)
    }
}

/// Where unit `k` drew.
pub open spec fn place_of(run: Seq<SpecServer>, units: Seq<Unit>, k: int) -> (int, int) {
    choose|at: (int, int)| #[trigger] drew_first(run[k].hist, units[k], drawn_to(run, units, k), at)
}

proof fn lemma_first_place(h: Seq<Ev>, u: Unit, b: int, x: (int, int)) -> (at: (int, int))
    requires
        drew_from(h, u, b, x),
    ensures
        drew_first(h, u, b, at),
    decreases rank(x) - b,
{
    if exists|y: (int, int)| #[trigger] drew_from(h, u, b, y) && rank(y) < rank(x) {
        let y = choose|y: (int, int)| #[trigger] drew_from(h, u, b, y) && rank(y) < rank(x);
        lemma_first_place(h, u, b, y)
    } else {
        x
    }
}

/// Every unit that draws has its place, after those of the units before it: taking the first part left never runs out.
pub proof fn lemma_place_of(run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        draws_once(run, units),
        0 <= k <= units.len(),
    ensures
        0 <= drawn_to(run, units, k) <= taken_to(run, units, k),
        k < units.len() && draws(units[k]) ==> drew_from(run[k].hist, units[k], drawn_to(run, units, k), place_of(run, units, k)) && drawn_to(
            run,
            units,
            k + 1,
        ) == rank(place_of(run, units, k)) + 1 && rank(place_of(run, units, k)) <= rank(parts_of(run, units)[k]),
        k < units.len() && !draws(units[k]) ==> drawn_to(run, units, k + 1) == drawn_to(run, units, k),
    decreases k,
{
    if k > 0 {
        lemma_place_of(run, units, k - 1);
    }
    if k < units.len() && draws(units[k]) {
        lemma_taken_to(run, units, k);
        let x = parts_of(run, units)[k];
        assert(drew_from(run[k].hist, units[k], drawn_to(run, units, k), x));
        let at = lemma_first_place(run[k].hist, units[k], drawn_to(run, units, k), x);
        assert(drew_first(run[k].hist, units[k], drawn_to(run, units, k), at));
    }
}

/// The draw of the turn that is on.
pub open spec fn draw_ix(h: Seq<Ev>) -> int {
    choose|r: int| #[trigger] turn_at(h, r)
}

/// A turn has one draw.
pub proof fn lemma_draw_ix(h: Seq<Ev>, r: int)
    requires
        turn_at(h, r),
    ensures
        draw_ix(h) == r,
{
    let q = draw_ix(h);
    assert(turn_at(h, q));
    if q < r {
        assert(r - 1 != q);
        assert(h[r - 1] is Clock);
    } else if r < q {
        assert(q - 1 != r);
        assert(h[q - 1] is Clock);
    }
}

// =====================================================================================================================
// What a connection received
// =====================================================================================================================

/// The acts that the entries `log[n..k]` are, after `m` acts: one for each that is a packet or a call of TLS, in order, of the datagram
/// `h[at]` and the draw `h[r]`. Each packet names how many acts there were when its datagram was taken up.
pub open spec fn log_acts(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat) -> Seq<Act>
    decreases k,
{
    if k <= n || k <= 0 {
        Seq::empty()
    } else {
        let xs = log_acts(log, n, k - 1, at, r, m);
        if kept(log[k - 1]) {
            xs.push(act_of(log[k - 1], at, r, seen_acts(log, n, log[k - 1], m)))
        } else {
            xs
        }
    }
}

/// The acts done when the datagram of the entry `e` was taken up: `m`, and one for each entry kept since `n`.
pub open spec fn seen_acts(log: Seq<TlsCall>, n: int, e: TlsCall, m: nat) -> nat {
    match e {
        TlsCall::Got { seen, .. } | TlsCall::Bad { seen, .. } => (m + count(log.take(seen as int)) - count(log.take(n))) as nat,
        _ => 0,
    }
}

/// What life `l` does in a step that took its connection's log from `a` to `b`.
pub open spec fn heard_more(l: Life, a: Seq<TlsCall>, b: Seq<TlsCall>, at: int, r: int) -> Seq<Act> {
    log_acts(b, a.len() as int, b.len() as int, at, r, l.acts.len())
}

/// The life of the connection `q` that the datagram `d`, `h[n]`, made.
pub open spec fn life_of(q: SpecQuicServer, d: Seq<u8>, n: int, r: int) -> Life {
    Life {
        odcid: quictls::cids::initial_od(d)->0,
        tp: q.tls.tp,
        out: Map::empty(),
        ids: vstd::imap::IMap::empty(),
        chals: vstd::imap::IMap::empty(),
        acts: log_acts(q.log, 1, q.log.len() as int, n, r, 0),
    }
}

/// The slot that the step made.
pub open spec fn new_slot(old: SpecServer, new: SpecServer) -> ConnId {
    choose|c: ConnId| #[trigger] new.slots.contains_key(c) && !old.slots.contains_key(c)
}

/// The slot a backlog step served.
pub open spec fn pumped(old: SpecServer, u: Unit, new: SpecServer) -> (ConnId, Seq<AppEvent>, (nat, nat, nat)) {
    let (now, rnd) = (u->Pump_now, u->Pump_rnd);
    choose|x: (ConnId, Seq<AppEvent>, (nat, nat, nat))|
        old.backlog.contains(x.0) && old.slots.contains_key(x.0) && new.slots.contains_key(x.0) && #[trigger] pump_step(
            old.slots[x.0].q, now, rnd, new.slots[x.0].q, x.1, x.2) && units_frame(old, new, Some(x.0)) && new.hist == old.hist
}

/// `h[at]` is the last datagram of life `j` that is the one slot `s` keeps, from the address that one came from.
pub open spec fn kept_last(h: Seq<Ev>, owner: Map<int, int>, j: int, s: SpecSlot, at: int) -> bool {
    kept_at(h, owner, j, s, at) && forall|b: int| #[trigger] kept_at(h, owner, j, s, b) ==> b <= at
}

/// Where the datagram that slot `s` of life `j` keeps came in: the last equal one from the address of its path. An equal one from
/// another address is not it, before it or after it: one that brings no new handshake bytes leaves the one kept (quictls
/// `stash_after`). Two equal ones from one address differ in nothing but when they came.
pub open spec fn stash_ix(h: Seq<Ev>, owner: Map<int, int>, j: int, s: SpecSlot) -> int {
    if s.q.stash is Some {
        choose|at: int| #[trigger] kept_last(h, owner, j, s, at)
    } else {
        0
    }
}

proof fn lemma_kept_last(h: Seq<Ev>, owner: Map<int, int>, j: int, s: SpecSlot, x: int) -> (at: int)
    requires
        kept_at(h, owner, j, s, x),
    ensures
        kept_last(h, owner, j, s, at),
    decreases h.len() - x,
{
    if exists|y: int| #[trigger] kept_at(h, owner, j, s, y) && x < y {
        let y = choose|y: int| #[trigger] kept_at(h, owner, j, s, y) && x < y;
        lemma_kept_last(h, owner, j, s, y)
    } else {
        x
    }
}

/// A datagram kept has its place.
pub proof fn lemma_stash_ix(h: Seq<Ev>, owner: Map<int, int>, j: int, s: SpecSlot)
    requires
        stash_told(h, owner, j, s),
    ensures
        s.q.stash is Some ==> kept_last(h, owner, j, s, stash_ix(h, owner, j, s)),
{
    if s.q.stash is Some {
        let x = choose|at: int| #[trigger] kept_at(h, owner, j, s, at);
        let at = lemma_kept_last(h, owner, j, s, x);
        assert(kept_last(h, owner, j, s, at));
    }
}

// =====================================================================================================================
// One unit
// =====================================================================================================================

/// The life of slot `c` does `xs`, and what the history gained is its.
pub open spec fn touched(old: SpecServer, new: SpecServer, w: World, c: ConnId, xs: Seq<Act>) -> World {
    World {
        ls: w.ls.update(w.who[c], more(w.ls[w.who[c]], xs)),
        who: w.who,
        owner: owned(w.owner, old.hist.len() as int, new.hist.len() as int, w.who[c]),
    }
}

/// Slot `c`'s connection logged what it did with the datagram `h[at]` and the draw `h[r]`.
pub open spec fn heard_next(old: SpecServer, new: SpecServer, w: World, c: ConnId, at: int, r: int) -> World {
    touched(old, new, w, c, heard_more(w.ls[w.who[c]], old.slots[c].q.log, new.slots[c].q.log, at, r))
}

/// Slot `c` was made by the datagram just received: a life more.
pub open spec fn born_next(old: SpecServer, w: World, c: ConnId, l: Life) -> World {
    World { ls: w.ls.push(l), who: w.who.insert(c, w.ls.len() as int), owner: w.owner.insert(old.hist.len() as int, w.ls.len() as int) }
}

/// The clock was read: every life that is not over ticks.
pub open spec fn tick_next(old: SpecServer, w: World) -> World {
    World {
        ls: Seq::new(w.ls.len(), |j: int| if over(w.ls[j]) { w.ls[j] } else { more(w.ls[j], seq![Act::Tick { at: old.hist.len() as int }]) }),
        ..w
    }
}

/// Slot `c` was dropped.
pub open spec fn gone_next(old: SpecServer, w: World, c: ConnId) -> World {
    World { ls: w.ls.update(w.who[c], more(w.ls[w.who[c]], seq![Act::Gone { at: old.hist.len() as int }])), who: w.who.remove(c), owner: w.owner }
}

/// Slot `c` sent the datagrams the history gained.
pub open spec fn sent_next(old: SpecServer, new: SpecServer, w: World, c: ConnId, now: u64) -> World {
    let k = new.hist.len() - old.hist.len();
    touched(old, new, w, c, sent_acts(old.hist.len() as int, old.slots[c].q, new.slots[c].q, k, crate::sealed::unit_gens(old, c, now, new)))
}

/// Slot `c` was told that the datagram just received, though it named another connection, is a Stateless Reset of its own (RFC 9000
/// §10.3.1): where that ended it, its life has the `Reset`. A `Reset` needs no owner of its datagram (`lives::owns`).
pub open spec fn told_next(old: SpecServer, new: SpecServer, w: World, c: ConnId, d: Seq<u8>) -> World {
    if reset_now(conn_in(old, c), new.slots[c].q, d) {
        World { ls: w.ls.update(w.who[c], more(w.ls[w.who[c]], seq![Act::Reset { at: old.hist.len() - 1 }])), ..w }
    } else {
        w
    }
}

/// The acts of a datagram unit: of the connection it reached, or of the one it made; no other outcome is an act of any life.
pub open spec fn dgram_next(old: SpecServer, u: Unit, new: SpecServer, w: World) -> World {
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    let (n, r) = (old.hist.len() as int, draw_ix(old.hist));
    match shell_route(old, d, from) {
        SpecRoute::Existing(c) if old.slots.contains_key(c) && delivered(old, c, d, from, now, rnd, new) => heard_next(old, new, w, c, n, r),
        SpecRoute::NewInitial if new.slots != old.slots => {
            let c = new_slot(old, new);
            born_next(old, w, c, life_of(new.slots[c].q, d, n, r))
        },
        _ => w,
    }
}

// ---- what HTTP/3 read and answered -----------------------------------------------------------------------------------

/// How far HTTP/3 of a connection has read each stream, and whether to its end.
pub type ReadTo = spec_fn(u64) -> (nat, bool);

/// How far HTTP/3 of the connection `q` has.
pub open spec fn read_now(q: SpecQuicServer) -> ReadTo {
    |id: u64| h3s_read(q.h3s, id)
}

/// The unit that made `q` of `p`, or began it, closed it for an error in what HTTP/3 had read: the bytes up to `r`, read on from where it
/// was in `p`, and with them the code it closed with is the error's (`quic::h3s_cut::h3_ended`).
pub open spec fn read_ended(p: Option<SpecQuicServer>, q: SpecQuicServer, r: ReadTo) -> bool {
    &&& p matches Some(o) ==> o.h3s.conn.v_phase_spec() is Open
    &&& q.h3s.conn.v_phase_spec() is Closing
    &&& q.h3s.conn.v_close_spec() matches Some((app, c, _)) && app && h3_ended(read_before(p), got_frames(q.log, 0), r, c)
}

/// How far HTTP/3 had read when it closed `q`. The close takes the streams, so no field of `q` says it: it is one that gives the reason.
pub open spec fn read_last(p: Option<SpecQuicServer>, q: SpecQuicServer) -> ReadTo {
    choose|r: ReadTo| #[trigger] read_ended(p, q, r)
}

/// The reads that bring a life with the acts `a` to where HTTP/3 of its connection is, `at`, on the streams of the client's with an ID
/// below `x`, in the order of their IDs: one for each stream it has read further of, or to its end.
pub open spec fn reads_to(at: ReadTo, a: Seq<Act>, x: int) -> Seq<Act>
    decreases x,
{
    if x <= 0 {
        Seq::empty()
    } else {
        let (r, id) = (reads_to(at, a, x - 1), (x - 1) as u64);
        if id % 2 == 0 && h3_read(a, id) != at(id) {
            r.push(Act::Read { id, n: at(id).0, fin: at(id).1 })
        } else {
            r
        }
    }
}

/// And the answers: one for each request stream that something was written on, and nothing before.
pub open spec fn replies_to(q: SpecQuicServer, a: Seq<Act>, x: int) -> Seq<Act>
    decreases x,
{
    if x <= 0 {
        Seq::empty()
    } else {
        let (r, id) = (replies_to(q, a, x - 1), (x - 1) as u64);
        if id % 4 == 0 && !was_replied(a, id) && crate::wrote::out_of(q).contains_key(id) {
            r.push(Act::Reply { id })
        } else {
            r
        }
    }
}

/// How many stream IDs there are to look at.
pub open spec fn all_ids() -> int {
    u64::MAX + 1
}

/// What the life of the connection `q`, which was `p` before the unit, read and answered since its acts `a`: all it did, while it is
/// open, and what it read last, if the unit closed it for that. (What it then wrote went with its streams: it is never sent.)
/// And that the client reset it with the datagram `h[at]`, if the unit took one up and that ended it.
pub open spec fn said_acts(p: Option<SpecQuicServer>, q: SpecQuicServer, a: Seq<Act>, at: Option<(int, Seq<u8>)>) -> Seq<Act> {
    if q.h3s.conn.v_phase_spec() is Open {
        reads_to(read_now(q), a, all_ids()) + replies_to(q, a, all_ids())
    } else if exists|r: ReadTo| #[trigger] read_ended(p, q, r) {
        reads_to(read_last(p, q), a, all_ids())
    } else if at is Some && reset_now(p, q, at->Some_0.1) {
        seq![Act::Reset { at: at->Some_0.0 }]
    } else {
        Seq::empty()
    }
}

/// The connection drains and was not closed by the client's CONNECTION_CLOSE, and one of: it had not closed itself; it processed no packet of the
/// datagram `d` (then a packet in error may have closed it first, and the token at the end drained it all the same); or its logs, this datagram's
/// packets among them, still show the token at `d`'s end as one to take (`rfc_resets::reset_told`). A Stateless Reset ended it.
pub open spec fn reset_now(p: Option<SpecQuicServer>, q: SpecQuicServer, d: Seq<u8>) -> bool {
    p matches Some(o) && o.h3s.conn.v_phase_spec() is Open && q.h3s.conn.v_phase_spec() is Draining && (quiet(q.h3s.conn) || q.h3s.conn.rx_log
        == o.h3s.conn.rx_log || d.len() >= 21 && reset_told(q.h3s.conn, d.subrange(d.len() - 16, d.len() as int))) && !peer_closed(
        o.h3s.conn,
        q.h3s.conn,
    )
}

/// The datagram that the unit took up.
pub open spec fn taken_up(old: SpecServer, new: SpecServer) -> Option<(int, Seq<u8>)> {
    let n = old.hist.len() as int;
    if n < new.hist.len() && new.hist[n] is Recv { Some((n, ev_data(new.hist[n]))) } else { None }
}

/// The connection of slot `c` in `s`, if there is one.
pub open spec fn conn_in(s: SpecServer, c: ConnId) -> Option<SpecQuicServer> {
    if s.slots.contains_key(c) { Some(s.slots[c].q) } else { None }
}

/// Every life that a slot leads, with what its connection read and answered in the unit.
pub open spec fn said_next(old: SpecServer, new: SpecServer, w: World) -> World {
    World {
        ls: Seq::new(
            w.ls.len(),
            |j: int| if led(w, j) { more(w.ls[j], said_acts(conn_in(old, leader(w, j)), new.slots[leader(w, j)].q, w.ls[j].acts, taken_up(old, new))) } else { w.ls[j] },
        ),
        ..w
    }
}

/// The acts of one unit: what it did to the connections, then what HTTP/3 read and answered (it runs last in every call that may give
/// it bytes; a transmit and an event of the shell's own give it none).
#[verifier::opaque]
pub open spec fn acts_next(old: SpecServer, u: Unit, new: SpecServer, w: World) -> World {
    if u is Transmit || u is Observe {
        moved_next(old, u, new, w)
    } else {
        said_next(old, new, moved_next(old, u, new, w))
    }
}

/// What a unit did to the connections. A timer, a call of the shell's own and a part of its stop are no act of these.
#[verifier::opaque]
pub open spec fn moved_next(old: SpecServer, u: Unit, new: SpecServer, w: World) -> World {
    match u {
        Unit::Observe { e } if e is Clock => tick_next(old, w),
        Unit::Datagram { .. } => dgram_next(old, u, new, w),
        Unit::Pump { .. } => {
            let c = pumped(old, u, new).0;
            heard_next(old, new, w, c, stash_ix(old.hist, w.owner, w.who[c], old.slots[c]), draw_ix(old.hist))
        },
        Unit::Transmit { slot, now } => sent_next(old, new, w, slot, now),
        Unit::Slot { c } if !new.slots.contains_key(c) => gone_next(old, w, c),
        Unit::Told { c, d, .. } => told_next(old, new, w, c, d),
        _ => w,
    }
}

/// The slot that started path challenges in the unit, and how many of each path's came of the first of the draw's two slices.
pub open spec fn mid_ok(old: SpecServer, u: Unit, new: SpecServer, q: int, x: (Option<ConnId>, spec_fn(PathId) -> int)) -> bool {
    unit_started(old, new, x.0, x.1, q) && (x.0 is Some ==> u is Datagram || u is Pump)
}

pub open spec fn chal_mid(old: SpecServer, u: Unit, new: SpecServer, q: int) -> (Option<ConnId>, spec_fn(PathId) -> int) {
    choose|x: (Option<ConnId>, spec_fn(PathId) -> int)| #[trigger] mid_ok(old, u, new, q, x)
}

/// The slot that issued connection IDs in the unit, and where in part `at` of the draw each was made.
pub open spec fn offs_ok(old: SpecServer, u: Unit, new: SpecServer, at: (int, int), x: (Option<ConnId>, (spec_fn(int) -> int, (int, int)))) -> bool {
    unit_issued(old, new, x.0, x.1) && (x.0 is Some ==> draws(u)) && x.1.1 == at
}

pub open spec fn id_offs(old: SpecServer, u: Unit, new: SpecServer, at: (int, int)) -> (Option<ConnId>, (spec_fn(int) -> int, (int, int))) {
    choose|x: (Option<ConnId>, (spec_fn(int) -> int, (int, int)))| #[trigger] offs_ok(old, u, new, at, x)
}

/// The lives after a unit that drew at `at`: their acts, and beside them what each connection has written, and where it drew its
/// connection IDs and its path challenges.
#[verifier::opaque]
pub open spec fn led_next(old: SpecServer, u: Unit, new: SpecServer, at: (int, int), r: Led) -> Led {
    let w2 = acts_next(old, u, new, r.0);
    let ch2 = placed_on(old, new, r.0, w2, r.1, (chal_mid(old, u, new, at.0).1, at.0));
    let tk2 = issued_on(old, new, r.0, w2, r.2, id_offs(old, u, new, at).1);
    (filled(new, w2, ch2, tk2), ch2, tk2)
}

// =====================================================================================================================
// The lives of a run
// =====================================================================================================================

/// None yet.
pub open spec fn led_none() -> Led {
    (
        World { ls: Seq::empty(), who: Map::empty(), owner: Map::empty() },
        Chals { cnt: |j: int, p: PathId| 0nat, loc: |j: int, p: PathId, i: int| (0int, 0int) },
        IdPlaces { cnt: |j: int| 0nat, loc: |j: int, n: int| (0int, 0int) },
    )
}

/// The lives at view `k` of a run.
pub open spec fn led_of(run: Seq<SpecServer>, units: Seq<Unit>, k: int) -> Led
    decreases k,
{
    if k <= 0 {
        led_none()
    } else {
        led_next(run[k - 1], units[k - 1], run[k], place_of(run, units, k - 1), led_of(run, units, k - 1))
    }
}

/// `ls` are the lives of the run: all of them, whole, and nothing else.
#[verifier::opaque]
pub open spec fn lives_are(run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>) -> bool {
    ls == led_of(run, units, units.len() as int).0.ls
}

/// A run has one list of lives.
pub proof fn lemma_one_account(run: Seq<SpecServer>, units: Seq<Unit>, a: Seq<Life>, b: Seq<Life>)
    requires
        lives_are(run, units, a),
        lives_are(run, units, b),
    ensures
        a == b,
{
    reveal(lives_are);
}

/// The lives of a run are the same in a longer one.
pub proof fn lemma_led_prefix(run0: Seq<SpecServer>, units0: Seq<Unit>, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        run0.is_prefix_of(run),
        units0.is_prefix_of(units),
        run0.len() == units0.len() + 1,
        0 <= k <= units0.len(),
    ensures
        drawn_to(run, units, k) == drawn_to(run0, units0, k),
        led_of(run, units, k) == led_of(run0, units0, k),
    decreases k,
{
    if k > 0 {
        lemma_led_prefix(run0, units0, run, units, k - 1);
        assert(run[k - 1] == run0[k - 1] && run[k] == run0[k] && units[k - 1] == units0[k - 1]);
    }
}

} // verus!
