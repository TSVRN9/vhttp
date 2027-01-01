//! The turn's schedule and what it gives over a run (docs/master-theorem.md, clause E6): the backlog and the datagrams
//! alternate, so neither waits for the other for more than one unit. A due timer goes before the turn's work, and is not in
//! its place.
//! - `turn_fair`: one turn. `Server::turn` ensures it.
//! - `turn_tied`: what the turn's labels mean, over the server's views and its history. `Server::turn` ensures it.
//! - `run_fair`: the same of every turn since boot, each from the view the last left. Between turns `Server::stop` and
//!   `Server::part` may run (`Src::Aside`): they only let the ring grow, and record sends and the stop.
//! - `backlog_served`, over the whole run (`turn` ensures it, and the next one): a connection at place `i` of the
//!   backlog ring gets to its head and is pumped there within `2 * i + 2` turns that did their work, whatever the other
//!   connections do. A turn that found no fresh connection IDs (`starved`) did no work.
//! - `socket_asked`: of any two turns that did their work, one takes a datagram or asks the socket and gets
//!   none; and so of any two turns, unless the first was a backlog step put off for its draw on the backlog's own turn.
//! - `timers_looked`: of any `MAX_CONNS` turns in a row, one looks at a given slot's timer, and serves it if it is due.
//! - `sleep_ok`, of every turn: it waits for a datagram only with an empty backlog, no request owed an answer and no timer due, and for no longer than
//!   to the earliest timer.
//! A turn's `ask` is what it asked of the socket: `server::carried` ties `asks_of` the run to the `Io`'s own record, and
//! `host::turns_fair` to the system calls.
//! A turn that did not do its work (`Src::Timer`) had a timer due and drew two pools with a connection ID in common
//! (`pools_clash`): 8 random bytes that came twice.
//!
//! Why alternation: one unit each is the least wait either side can give the other, and it needs one bit of state.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::flushed::{flushed, lemma_flushed_prefix};
#[cfg(verus_keep_ghost)]
use crate::redue::marked;
#[cfg(verus_keep_ghost)]
use crate::dropped::{ended_dropped, ended_ok, half_left, left_kept, none_new, pump_less, pump_quick, queued, slot_fit, slot_sound, slots_sound};
#[cfg(verus_keep_ghost)]
use crate::compose::{
    all_sent, dispatch_hist, explained, has_work, is_work, lemma_ran_aside, lemma_ran_trans, ran, served_at, slot_tail, stretch, works_as,
};
#[cfg(verus_keep_ghost)]
use crate::story::clocked_first;
#[cfg(verus_keep_ghost)]
use crate::wake::{timer_served, timers_armed, woke_ok};
#[cfg(verus_keep_ghost)]
use crate::wire::{reads_of, tallies, Came, Seen};
#[cfg(verus_keep_ghost)]
use crate::theorem::{cand, n_cands, pools_clash, starved, turn_events_ok, unit_ok, units_frame};
#[allow(unused_imports)]
use crate::theorem::{Ev, SpecServer, SpecSlot, Unit};
#[cfg(verus_keep_ghost)]
use crate::requests::{at_rest, rested};
#[allow(unused_imports)]
use crate::wire::Ask;
#[cfg(verus_keep_ghost)]
use crate::units::{slot_due, deadline_ok, sent_polled, tail_ok, timer_due, units_inv, UnitOut};
#[cfg(verus_keep_ghost)]
use quic::h3s_event::AppEvent;
#[allow(unused_imports)]
use quic::route::{ConnId, SpecTable, MAX_CONNS};
#[cfg(verus_keep_ghost)]
use quic::route::find_key;
#[cfg(verus_keep_ghost)]
pub use crate::io::{first_of, second_of};
use crate::io::{RAND_DRAW, RAND_POOL};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::pump_step;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::SpecRand;

#[cfg(verus_keep_ghost)]
use crate::units_g::transmit::drain_ok;

verus! {

/// What a turn's work was; a due timer's unit goes before it and is no work of its own.
pub enum Src {
    /// None: a timer was due and its unit ran, but the turn's two pools have a connection ID in common (`pools_clash`), so the
    /// timer could not be served again after the work.
    Timer,
    Backlog,
    Datagram,
    /// Nothing backlogged, nothing received; a timer may have been served.
    Nothing,
    /// No turn: `Server::stop` or `Server::part` between two turns. What they do to the slots is their own ensures.
    Aside,
}

/// One turn, as the schedule sees it.
pub ghost struct Turn {
    pub src: Src,
    /// The backlogged connection the turn pumped: the ring's head (`pump_ran`).
    pub pumped: Option<ConnId>,
    /// The backlog ring when the work began: after the due timer's unit and its transmit, if one was due.
    pub fore: Seq<ConnId>,
    /// The backlog ring after the work's unit.
    pub mid: Seq<ConnId>,
    /// What the turn asked the socket, if it did.
    pub ask: Option<Ask>,
    /// The work was put off: its random pool gave no fresh connection IDs (`theorem::starved`).
    pub starved: bool,
    /// The due timer was put off for the same reason: the slot looked at first is looked at again by the next turn.
    pub late: bool,
}

impl Turn {
    /// The turn asked the socket and got nothing it could take.
    pub open spec fn found_none(self) -> bool {
        nothing_came(self.ask)
    }
}

pub open spec fn nothing_came(ask: Option<Ask>) -> bool {
    ask matches Some(a) && !a.got
}

/// A turn from `v0` that asked `ask` waited for a datagram only with nothing else to do and no request owed an answer (clause
/// E2, `requests::at_rest`), and past no connection's timer.
#[verifier::opaque]
pub open spec fn sleep_ok(v0: SpecServer, ask: Option<Ask>) -> bool {
    ask matches Some(a) ==> {
        &&& a.sleeps() ==> at_rest(v0)
        &&& forall|c: ConnId| #[trigger] v0.timers.contains_key(c) ==> a.by_time(v0.timers[c])
    }
}

/// `ask`, as a list.
pub open spec fn ask_seq(ask: Option<Ask>) -> Seq<Ask> {
    match ask {
        Some(a) => seq![a],
        None => Seq::empty(),
    }
}

/// What the turns `ts` asked the socket, in order.
#[verifier::opaque]
pub open spec fn asks_of(ts: Seq<Turn>) -> Seq<Ask>
    decreases ts.len(),
{
    if ts.len() == 0 {
        Seq::empty()
    } else {
        match ts.last().ask {
            Some(a) => asks_of(ts.drop_last()).push(a),
            None => asks_of(ts.drop_last()),
        }
    }
}

/// Every ask of the run is that of the turn that made it: made after the clock reads of the turns before, and before its own.
#[verifier::opaque]
pub open spec fn placed(r: Run) -> bool {
    forall|k: int| 0 <= k < r.ts.len() ==> ((#[trigger] r.ts[k]).ask matches Some(a) ==> a.after == reads_of(r.views[k].hist).len())
}

pub proof fn lemma_placed_new(v: SpecServer, next: bool)
    ensures
        placed(run_new(v, next)),
{
    reveal(placed);
}

/// One more step.
pub proof fn lemma_placed_push(r: Run, q: Run, v0: SpecServer, an: bool)
    requires
        run_at(r, v0, an),
        placed(r),
        q.ts.len() == r.ts.len() + 1 && q == run_push(r, q.ts.last(), q.views.last(), q.nexts.last()),
        q.ts.last().ask matches Some(a) ==> a.after == reads_of(v0.hist).len(),
    ensures
        placed(q),
{
    reveal(placed);
    reveal(run_at);
    reveal(run_fair);
    assert forall|k: int| 0 <= k < q.ts.len() implies ((#[trigger] q.ts[k]).ask matches Some(a) ==> a.after == reads_of(
        q.views[k].hist,
    ).len()) by {
        if k < r.ts.len() {
            assert(q.ts[k] == r.ts[k] && q.views[k] == r.views[k]);
        }
    }
}

/// Ring `b` is `a` with its head `c` taken out, and perhaps queued again.
pub open spec fn ring_popped(a: Seq<ConnId>, b: Seq<ConnId>, c: ConnId) -> bool {
    &&& a.len() > 0 && a[0] == c
    &&& b == a.drop_first() || b == a.drop_first().push(c)
}

/// What a unit other than the backlog's may do to the ring: queue one connection at its end. None is taken out, and none
/// moves back.
#[verifier::opaque]
pub open spec fn ring_grew(a: Seq<ConnId>, b: Seq<ConnId>) -> bool {
    b == a || b.len() > 0 && b == a.push(b.last())
}

/// What a stretch of units may do to a ring none is taken out of: queue connections at its end. None moves back.
#[verifier::opaque]
pub open spec fn ring_kept(a: Seq<ConnId>, b: Seq<ConnId>) -> bool {
    a.len() <= b.len() && b.take(a.len() as int) == a
}

pub proof fn lemma_kept_grew(a: Seq<ConnId>, b: Seq<ConnId>)
    requires
        ring_grew(a, b),
    ensures
        ring_kept(a, b),
{
    reveal(ring_grew);
    reveal(ring_kept);
    assert(b.take(a.len() as int) =~= a);
}

pub proof fn lemma_kept_trans(a: Seq<ConnId>, b: Seq<ConnId>, c: Seq<ConnId>)
    requires
        ring_kept(a, b),
        ring_kept(b, c),
    ensures
        ring_kept(a, c),
{
    reveal(ring_kept);
    assert(c.take(b.len() as int).take(a.len() as int) =~= c.take(a.len() as int));
}

/// A ring left as it is.
pub proof fn lemma_grew_same(a: Seq<ConnId>)
    ensures
        ring_grew(a, a),
{
    reveal(ring_grew);
}

/// The backlog step ran on the ring's head `c`: `pump_step` from `old` to `new`, every other connection as it was
/// (`theorem::unit_step`'s `Pump`, for the head and no other).
#[verifier::opaque]
pub open spec fn head_pumped(old: SpecServer, now: u64, rnd: SpecRand, c: ConnId, new: SpecServer) -> bool {
    &&& old.backlog.len() > 0 && old.backlog[0] == c
    &&& old.slots.contains_key(c) && new.slots.contains_key(c) && slot_sound(old.slots[c].q) && slot_fit(new.slots[c].q)
    &&& exists|ev: Seq<AppEvent>, prog: (nat, nat, nat)| #[trigger]
        pump_step(old.slots[c].q, now, rnd, new.slots[c].q, ev, prog)
    &&& units_frame(old, new, Some(c))
    &&& new.hist == old.hist
}

/// `head_pumped` from its parts.
pub proof fn lemma_head_pumped(
    old: SpecServer,
    new: SpecServer,
    c: ConnId,
    now: u64,
    rnd: SpecRand,
    ev: Seq<AppEvent>,
    prog: (nat, nat, nat),
)
    requires
        old.backlog.len() > 0 && old.backlog[0] == c,
        old.slots.contains_key(c) && new.slots.contains_key(c),
        slot_sound(old.slots[c].q),
        slot_fit(new.slots[c].q),
        pump_step(old.slots[c].q, now, rnd, new.slots[c].q, ev, prog),
        units_frame(old, new, Some(c)),
        new.hist == old.hist,
    ensures
        head_pumped(old, now, rnd, c, new),
{
    reveal(head_pumped);
}

/// A turn's first half, from its two observations (`v2`) to `vt`: nothing with no timer due; else the due timer's unit and its
/// transmit, which touch one connection and record sends (what they do for it: `wake::woke_ok`).
#[verifier::opaque]
pub open spec fn timer_half(v2: SpecServer, vt: SpecServer) -> bool {
    let n = v2.hist.len() as int;
    &&& !timer_due(v2, v2.last_now) ==> vt == v2
    &&& exists|c: Option<ConnId>| #[trigger] units_frame(v2, vt, c)
    &&& vt.last_now == v2.last_now
    &&& vt.hist.len() >= n && vt.hist.take(n) == v2.hist && all_sent(vt.hist, n, vt.hist.len() as int)
}

/// The end of a turn after its work's unit on slot `c`: `c`'s timer if it is due (again, or armed by the unit: a redraw of connection
/// IDs), else the drain of its queue (`drain_ok`), then its transmit.
pub open spec fn work_end(v3: SpecServer, v4: SpecServer, c: ConnId, now: u64) -> bool {
    ||| v4 == v3
    ||| sent_polled(v3, c, now, v4)
    ||| exists|vm: SpecServer| #[trigger] units_frame(v3, vm, Some(c)) && vm.hist == v3.hist && (slot_due(v3, c, now) || drain_ok(v3, c, vm))
        && sent_polled(vm, c, now, v4)
}

/// The timer unit served ahead of a turn's work, from `vt` to `vm`: a due slot's, with the shell's own calls on it, so that a
/// path validation that is over is acted on before anything is taken from that path (RFC 9000 §9.3.2: "If path validation
/// fails [...] the server MUST revert to using the old peer address").
pub open spec fn ahead_step(vt: SpecServer, vm: SpecServer, now: u64) -> bool {
    &&& half_left(vt, vm)
    &&& vm.hist == vt.hist && vm.last_now == vt.last_now
    &&& exists|d: ConnId, rnd: SpecRand, vs: Seq<SpecServer>|
        #![trigger unit_ok(vt, Unit::Timer { now, rnd }, vs[0]), slot_due(vt, d, now)]
        unit_ok(vt, Unit::Timer { now, rnd }, vs[0]) && slot_due(vt, d, now) && slot_tail(d, vs) && vs.last() == vm
            && units_frame(vt, vm, Some(d))
}

/// The view the work starts from: the first half's, or that after the unit ahead, on IDs of the draw's first pool `p`.
pub open spec fn ahead_of_work(vt: SpecServer, vm: SpecServer, now: u64, p: Seq<u8>) -> bool {
    vm == vt || ahead_step(vt, vm, now) && cids_after(vt.route, vm.route, p)
}

/// The work from `vt` to `v4`, after a unit ahead of it if one ran.
pub open spec fn pump_half(vt: SpecServer, v4: SpecServer, now: u64, c: ConnId, rnd: SpecRand, vs: Seq<SpecServer>, due: bool) -> bool {
    exists|vm: SpecServer| (vm == vt || ahead_step(vt, vm, now)) && #[trigger] pump_from(vm, v4, now, c, rnd, vs, due)
}

/// The work from `vt` to `v4`: the ring's head `c` pumped, then the shell's own calls on it (`vs`, its removal once droppable
/// among them), then the turn's end.
pub open spec fn pump_from(vt: SpecServer, v4: SpecServer, now: u64, c: ConnId, rnd: SpecRand, vs: Seq<SpecServer>, due: bool) -> bool {
    &&& slot_tail(c, vs)
    &&& head_pumped(vt, now, rnd, c, vs[0])
    &&& work_end(vs.last(), v4, c, now)
}

/// A whole turn after its two observations (`v2`), to `v4`: its first half (`vt`), then `c` pumped.
pub open spec fn pump_chain(v2: SpecServer, vt: SpecServer, v4: SpecServer, c: ConnId, rnd: SpecRand, vs: Seq<SpecServer>) -> bool {
    &&& timer_half(v2, vt)
    &&& pump_half(vt, v4, v2.last_now, c, rnd, vs, timer_due(v2, v2.last_now))
}

/// Every connection ID in table `t1` was in `t0` or is a candidate of pool `p`.
pub open spec fn cids_after(t0: SpecTable, t1: SpecTable, p: Seq<u8>) -> bool {
    forall|k: Seq<u8>| #[trigger] find_key(t1.cids, k) is Some ==> find_key(t0.cids, k) is Some || exists|j: int|
        0 <= j < n_cands() && #[trigger] cand(p, j) == k
}

/// The work of the turn from `v0` that drew `bytes` was put off: its pool, the second, gave no connection IDs fresh to the
/// table as the turn's first half left it.
pub open spec fn work_starved(v0: SpecServer, due: bool, bytes: Seq<u8>) -> bool {
    exists|t1: SpecTable| #[trigger] cids_after(v0.route, t1, first_of(bytes)) && (!due ==> t1 == v0.route) && starved(
        second_of(bytes),
        t1,
        None,
    )
}

/// `v0` with the turn's two observations recorded, for a turn that ended at `v1`.
pub open spec fn observed(v0: SpecServer, v1: SpecServer) -> SpecServer {
    SpecServer { hist: v1.hist.take(v0.hist.len() as int + 2), last_now: v1.last_now, ..v0 }
}

/// The turn from `v0` to `v1` pumped `c`, the head of `v0`'s ring.
pub open spec fn pump_ran(v0: SpecServer, v1: SpecServer, c: ConnId) -> bool {
    exists|vt: SpecServer, rnd: SpecRand, vs: Seq<SpecServer>| #[trigger] pump_chain(observed(v0, v1), vt, v1, c, rnd, vs)
}

/// What turn `t`'s labels say of the server and its history, for a turn from `v0` to `v1`.
#[verifier::opaque]
pub open spec fn turn_tied(v0: SpecServer, v1: SpecServer, t: Turn) -> bool {
    let n = v0.hist.len() as int;
    &&& v1.hist.len() > n && (v1.hist[n] matches Ev::Clock { now, .. } && now == v1.last_now)
    &&& t.pumped matches Some(c) ==> pump_ran(v0, v1, c) && pump_less(v0, v1, c) && pump_quick(v0, v1, c)
    &&& t.starved ==> v1.hist.len() > n + 1 && (v1.hist[n + 1] matches Ev::Rand { bytes } && work_starved(
        v0,
        timer_due(v0, v1.last_now),
        bytes,
    ))
    &&& t.src is Timer && !t.late ==> v1.hist.len() > n + 1 && (v1.hist[n + 1] matches Ev::Rand { bytes } && pools_clash(
        first_of(bytes),
        second_of(bytes),
    ))
    &&& t.late ==> v1.hist.len() > n + 1 && (v1.hist[n + 1] matches Ev::Rand { bytes } && starved(first_of(bytes), v0.route, None))
    &&& t.src is Datagram <==> exists|i: int| n <= i < v1.hist.len() && #[trigger] v1.hist[i] is Recv
}

/// Two steps that added only candidates of `p` did so together.
pub proof fn lemma_cids_after_on(t0: SpecTable, t1: SpecTable, t2: SpecTable, p: Seq<u8>)
    requires
        cids_after(t0, t1, p),
        cids_after(t1, t2, p),
    ensures
        cids_after(t0, t2, p),
{
}

/// The same for the work's unit alone, from `v2` to `v3` with pool `pool`; `touched`: the slot it leaves to transmit.
#[verifier::opaque]
pub open spec fn unit_tied(v2: SpecServer, now: u64, pool: Seq<u8>, t: Turn, touched: Option<ConnId>, v3: SpecServer) -> bool {
    &&& t.pumped matches Some(c) ==> pump_less(v2, v3, c) && (touched matches Some(x) ==> x == c) && (touched is None ==> !v3.slots.contains_key(c)) && exists|rnd: SpecRand, vs: Seq<SpecServer>|
        #[trigger] head_pumped(v2, now, rnd, c, vs[0]) && slot_tail(c, vs) && vs.last() == v3
    &&& t.starved ==> starved(pool, v2.route, None)
    &&& !t.late
    &&& !(t.src is Datagram) ==> v3.hist == v2.hist
    &&& t.src is Datagram ==> exists|e: Ev| e is Recv && #[trigger] dispatch_hist(v2.hist, e, v3.hist)
}

/// `unit_tied` for a unit that is no datagram's: its result is `r`, and `ran` says a backlog step was not put off.
pub proof fn lemma_unit_tied(
    v2: SpecServer,
    now: u64,
    pool: Seq<u8>,
    rnd: SpecRand,
    src: Src,
    ran: bool,
    r: UnitOut,
    v3: SpecServer,
    ask: Option<Ask>,
)
    requires
        !(src is Datagram),
        v3.hist == v2.hist,
        tail_ok(r, v3),
        src is Backlog && ran ==> head_pumped(v2, now, rnd, r.1@, r.2@[0]) && (r.0 matches Some(c) ==> c == r.1@)
            && pump_less(v2, v3, r.1@) && (r.0 is None ==> !v3.slots.contains_key(r.1@)),
        src is Backlog && !ran ==> starved(pool, v2.route, None),
    ensures
        unit_tied(v2, now, pool, turn_of_unit(src, ran, r.1@, v2.backlog, v3.backlog, ask), r.0, v3),
{
    reveal(unit_tied);
    let t = turn_of_unit(src, ran, r.1@, v2.backlog, v3.backlog, ask);
    if let Some(c) = t.pumped {
        let vs = r.2@;
        assert(head_pumped(v2, now, rnd, c, vs[0]) && slot_tail(c, vs) && vs.last() == v3);
        assert(exists|rnd: SpecRand, vs: Seq<SpecServer>|
            #[trigger] head_pumped(v2, now, rnd, c, vs[0]) && slot_tail(c, vs) && vs.last() == v3);
    }
    assert(unit_tied(v2, now, pool, t, r.0, v3));
}

/// The same for the whole work, from `vt` to `v4`; `first`: the draw's first pool, whose third part the unit ahead takes.
#[verifier::opaque]
pub open spec fn work_tied(vt: SpecServer, v4: SpecServer, now: u64, first: Seq<u8>, pool: Seq<u8>, t: Turn, due: bool) -> bool {
    exists|vm: SpecServer| ahead_of_work(vt, vm, now, first) && #[trigger] work_at(vm, v4, now, pool, t, due)
}

/// `work_tied` past the unit ahead.
#[verifier::opaque]
pub open spec fn work_at(vt: SpecServer, v4: SpecServer, now: u64, pool: Seq<u8>, t: Turn, due: bool) -> bool {
    let n = vt.hist.len() as int;
    let z = v4.hist.len() as int;
    &&& z >= n && v4.hist.take(n) == vt.hist
    &&& t.pumped matches Some(c) ==> pump_less(vt, v4, c) && pump_quick(vt, v4, c) && exists|rnd: SpecRand, vs: Seq<SpecServer>| #[trigger] pump_from(vt, v4, now, c, rnd, vs, due)
    &&& t.starved ==> starved(pool, vt.route, None)
    &&& if t.src is Datagram {
        z > n && v4.hist[n] is Recv && all_sent(v4.hist, n + 1, z)
    } else {
        all_sent(v4.hist, n, z)
    }
}

/// The work's labels, from its unit's (`vt` to `v3`), the timer's served again (`again`, to `vm`) and its transmit's.
#[verifier::spinoff_prover]
pub proof fn lemma_work_tied(
    vt: SpecServer,
    v3: SpecServer,
    vm: SpecServer,
    v4: SpecServer,
    now: u64,
    pool: Seq<u8>,
    t: Turn,
    touched: Option<ConnId>,
    due: bool,
    again: bool,
)
    requires
        unit_tied(vt, now, pool, t, touched, v3),
        // `vm`: after the timer served again, if `again`, and the drain of `touched`'s queue
        units_frame(v3, vm, touched) && vm.hist == v3.hist,
        again ==> (touched matches Some(c) && slot_due(v3, c, now)),
        !again ==> (touched matches Some(c) ==> drain_ok(v3, c, vm)),
        touched is None ==> vm == v3,
        left_kept(v3, vm) && none_new(v3, vm) && slots_sound(vm),
        touched matches Some(c) ==> vm.slots.contains_key(c) ==> !quic::conn::v_has_records(vm.slots[c].q.v_conn_spec()),
        left_kept(vm, v4) && none_new(vm, v4),
        v4.hist.len() >= vm.hist.len(),
        v4.hist.take(vm.hist.len() as int) == vm.hist,
        all_sent(v4.hist, vm.hist.len() as int, v4.hist.len() as int),
        match touched {
            Some(c) => sent_polled(vm, c, now, v4),
            None => v4 == vm,
        },
        left_kept(v3, v4) && none_new(v3, v4) && slots_sound(v4),
    ensures
        work_at(vt, v4, now, pool, t, due),
{
    reveal(unit_tied);
    reveal(work_at);
    let n = vt.hist.len() as int;
    let (h2, h3, h4) = (vt.hist, v3.hist, v4.hist);
    let m = h3.len() as int;
    if let Some(c) = t.pumped {
        let (rnd, vs) = choose|rnd: SpecRand, vs: Seq<SpecServer>|
            #[trigger] head_pumped(vt, now, rnd, c, vs[0]) && slot_tail(c, vs) && vs.last() == v3;
        assert(units_frame(v3, vm, Some(c)));
        assert(work_end(v3, v4, c, now));
        assert(pump_from(vt, v4, now, c, rnd, vs, due));
        crate::dropped::lemma_pump_less_then(vt, v3, v4, c);
        if v4.slots.contains_key(c) {
            assert(vm.slots.contains_key(c) && v3.slots.contains_key(c));
            assert(touched == Some(c));
        }
        crate::dropped::lemma_quick_drained(vt, v3, vm, v4, c);
    }
    if t.src is Datagram {
        let e = choose|e: Ev| e is Recv && #[trigger] dispatch_hist(h2, e, h3);
        assert(h3.take(n + 1) == h2.push(e));
        assert(h3.take(n + 1)[n] == e);
        assert(h4.take(m)[n] == h4[n]);
        assert(h4.take(n) =~= h2) by {
            assert(h4.take(m).take(n) =~= h4.take(n));
            assert(h3.take(n + 1).take(n) =~= h3.take(n));
            assert(h2.push(e).take(n) =~= h2);
        }
        assert forall|i: int| n + 1 <= i < h4.len() implies #[trigger] h4[i] is Sent by {
            if i < m {
                assert(h4.take(m)[i] == h4[i]);
            }
        }
    }
}

/// The turn's labels, from its two halves'.
#[verifier::spinoff_prover]
pub proof fn lemma_turn_tied(
    v0: SpecServer,
    v2: SpecServer,
    vt: SpecServer,
    v4: SpecServer,
    e1: Ev,
    e2: Ev,
    now: u64,
    p: Seq<u8>,
    q: Seq<u8>,
    t: Turn,
)
    requires
        v2 == (SpecServer { hist: v0.hist.push(e1).push(e2), last_now: now, ..v0 }),
        e1 matches Ev::Clock { now: at, .. } && at == now,
        e2 == (Ev::Rand { bytes: p + q }),
        p.len() == RAND_POOL && q.len() == RAND_POOL,
        timer_half(v2, vt),
        cids_after(v2.route, vt.route, p),
        v4.last_now == now,
        if t.src is Timer {
            v4 == vt && t.pumped is None && !t.starved && (t.late || pools_clash(p, q))
        } else {
            work_tied(vt, v4, now, p, q, t, timer_due(v2, now))
        },
        t.late ==> starved(p, v2.route, None),
        half_left(v2, vt),
    ensures
        turn_tied(v0, v4, t),
{
    reveal(timer_half);
    reveal(turn_tied);
    let ghost vm = if t.src is Timer {
        vt
    } else {
        reveal(work_tied);
        choose|vm: SpecServer| ahead_of_work(vt, vm, now, p) && #[trigger] work_at(vm, v4, now, q, t, timer_due(v2, now))
    };
    if !(t.src is Timer) {
        reveal(work_at);
        assert(vm.hist == vt.hist);
    }
    let n = v0.hist.len() as int;
    let (h2, ht, h4) = (v2.hist, vt.hist, v4.hist);
    let m = ht.len() as int;
    assert(h4.take(m) =~= ht);
    assert forall|i: int| 0 <= i < m implies #[trigger] h4[i] == ht[i] by {
        assert(h4.take(m)[i] == h4[i]);
    }
    assert forall|i: int| 0 <= i < n + 2 implies #[trigger] ht[i] == h2[i] by {
        assert(ht.take(n + 2)[i] == ht[i]);
    }
    assert(h4.take(n + 2) =~= h2);
    assert(observed(v0, v4) == v2);
    assert(timer_due(v2, now) == timer_due(v0, now)) by {
        assert(v2.timers == v0.timers);
        assert(timer_due(v0, now) ==> timer_due(v2, now)) by {
            if timer_due(v0, now) {
                let c = choose|c: ConnId| #[trigger] v0.timers.contains_key(c) && v0.timers[c] <= now;
                assert(v2.timers.contains_key(c));
            }
        }
        assert(timer_due(v2, now) ==> timer_due(v0, now)) by {
            if timer_due(v2, now) {
                let c = choose|c: ConnId| #[trigger] v2.timers.contains_key(c) && v2.timers[c] <= now;
                assert(v0.timers.contains_key(c));
            }
        }
    }
    assert(first_of(p + q) =~= p);
    assert(second_of(p + q) =~= q);
    if let Some(c) = t.pumped {
        let (rnd, vs) = choose|rnd: SpecRand, vs: Seq<SpecServer>| #[trigger] pump_from(vm, v4, now, c, rnd, vs, timer_due(v2, now));
        assert(pump_half(vt, v4, now, c, rnd, vs, timer_due(v2, now)));
        assert(pump_chain(observed(v0, v4), vt, v4, c, rnd, vs));
        if vm != vt {
            crate::dropped::lemma_pump_less_before(vt, vm, v4, c);
            crate::dropped::lemma_pump_quick_before(vt, vm, v4, c);
        }
        crate::dropped::lemma_pump_less_before(v2, vt, v4, c);
        crate::dropped::lemma_pump_quick_before(v2, vt, v4, c);
        assert(pump_quick(v0, v4, c));
        assert(pump_less(v0, v4, c)) by {
            reveal(pump_less);
        }
    }
    if t.starved {
        // the work's pool was starved of the table it found: the first half's, or that after the unit ahead
        assert(cids_after(v0.route, vm.route, first_of(p + q))) by {
            if vm != vt {
                lemma_cids_after_on(v2.route, vt.route, vm.route, p);
            }
        }
        if !timer_due(v0, v4.last_now) {
            assert(vm == vt) by {
                if vm != vt {
                    let (d, rnd2, vs2) = choose|d: ConnId, rnd: SpecRand, vs: Seq<SpecServer>|
                        #![trigger unit_ok(vt, Unit::Timer { now, rnd }, vs[0]), slot_due(vt, d, now)]
                        unit_ok(vt, Unit::Timer { now, rnd }, vs[0]) && slot_due(vt, d, now) && slot_tail(d, vs)
                            && vs.last() == vm && units_frame(vt, vm, Some(d));
                    assert(vt == v2);
                    assert(v2.timers.contains_key(d) && v2.timers[d] <= now);
                }
            }
        }
    }
    if t.src is Datagram {
        assert(h4[m] is Recv);
    } else {
        assert forall|i: int| n <= i < h4.len() implies !(#[trigger] h4[i] is Recv) by {
            if i >= n + 2 && i < m {
                assert(ht[i] is Sent);
            }
        }
    }
}

/// Whose turn it is after the work of `t`: a backlog step hands over to the datagrams, a datagram to the backlog. A backlog step
/// that was put off hands over nothing: a bad draw costs no slot its place.
pub open spec fn next_after(t: Turn, an: bool) -> bool {
    match t.src {
        Src::Backlog => if t.starved { an } else { true },
        Src::Datagram => false,
        _ => an,
    }
}

/// The work's schedule, from ring `t.fore` with `an` (it is the datagrams' turn) before and `zn` after.
#[verifier::opaque]
pub open spec fn work_fair(an: bool, t: Turn, zn: bool) -> bool {
    let a = t.fore;
    &&& !(t.src is Aside) && !(t.src is Timer)
    // the backlog, but for a datagram on the datagrams' turn
    &&& a.len() > 0 ==> t.src is Backlog || an && t.src is Datagram
    // on the datagrams' turn the socket was asked
    &&& an ==> t.src is Datagram || t.found_none()
    // and so it was by a turn with nothing to do
    &&& t.src is Nothing ==> t.found_none()
    // a backlog step serves the ring's head
    &&& t.src is Backlog && !t.starved <==> t.pumped is Some
    &&& t.pumped matches Some(c) ==> a.len() > 0 && c == a[0] && ring_popped(a, t.mid, c)
    // and no other unit takes a connection out of the ring
    &&& t.pumped is None ==> ring_grew(a, t.mid)
    &&& zn == next_after(t, an)
}

/// One turn's schedule: ring `a` and `an` (it is the datagrams' turn) before, `z` and `zn` after; `due`: a timer was due. A due
/// timer goes first and takes no connection out of the ring; the work then goes as in a turn with none due.
#[verifier::opaque]
pub open spec fn turn_fair(a: Seq<ConnId>, an: bool, due: bool, t: Turn, z: Seq<ConnId>, zn: bool) -> bool {
    &&& !(t.src is Aside)
    &&& ring_kept(a, t.fore) && (!due ==> t.fore == a)
    &&& if t.src is Timer {
        due && t.mid == t.fore && t.pumped is None && !t.starved && zn == an
    } else {
        work_fair(an, t, zn)
    }
    &&& ring_kept(t.mid, z)
}

/// The turn as its work's unit leaves it: the unit was `src` on slot `c`, from ring `fore` to `mid`; `ran`: not put off.
pub open spec fn turn_of_unit(src: Src, ran: bool, c: ConnId, fore: Seq<ConnId>, mid: Seq<ConnId>, ask: Option<Ask>) -> Turn {
    Turn {
        src,
        pumped: if src is Backlog && ran {
            Some(c)
        } else {
            None
        },
        fore,
        mid,
        ask,
        starved: src is Backlog && !ran,
        late: false,
    }
}

/// The schedule's part of the work's unit: which unit ran (`held`: a datagram was there), and what it did to the ring.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_fair(
    a: Seq<ConnId>,
    an: bool,
    held: bool,
    ask: Option<Ask>,
    src: Src,
    ran: bool,
    c: ConnId,
    b: Seq<ConnId>,
)
    requires
        !(src is Aside) && !(src is Timer),
        src is Backlog ==> a.len() > 0 && !(an && held) && (if ran {
            ring_popped(a, b, c)
        } else {
            a == b
        }),
        src is Datagram ==> held && (a.len() == 0 || an),
        src is Nothing ==> !held && a.len() == 0,
        an || a.len() == 0 ==> held || nothing_came(ask),
        !(src is Backlog) ==> ring_grew(a, b),
    ensures
        work_fair(an, turn_of_unit(src, ran, c, a, b, ask), next_after(turn_of_unit(src, ran, c, a, b, ask), an)),
{
    reveal(work_fair);
    reveal(ring_grew);
}

/// What an aside adds to the history: the stop, or sends; a step of `Server::part` first reads the clock and draws a pool.
pub open spec fn aside_events(h0: Seq<Ev>, h1: Seq<Ev>, t0: u64, t1: u64) -> bool {
    let n = h0.len() as int;
    &&& h1.len() >= n && h1.take(n) == h0
    &&& forall|i: int| n <= i < h1.len() ==> #[trigger] h1[i] is Sent || h1[i] is Stop || i == n && h1[i] is Clock || i == n + 1 && h1[i] is Rand
    &&& if h1.len() > n && h1[n] is Clock {
        h1[n]->Clock_now == t1 && t0 <= t1 && h1.len() > n + 1 && h1[n + 1] is Rand
    } else {
        t1 == t0
    }
}

/// A turn's schedule from its halves'.
pub proof fn lemma_halves_fair(a: Seq<ConnId>, an: bool, due: bool, t: Turn, z: Seq<ConnId>, zn: bool)
    requires
        ring_kept(a, t.fore),
        !due ==> t.fore == a,
        ring_kept(t.mid, z),
        if t.src is Timer {
            due && t.mid == t.fore && t.pumped is None && !t.starved && zn == an
        } else {
            work_fair(an, t, zn)
        },
    ensures
        turn_fair(a, an, due, t, z, zn),
{
    reveal(turn_fair);
    reveal(work_fair);
}

/// `Server::stop` or `Server::part`, from `v0` to `v1`: connections are queued and none taken out, whose turn it is stays,
/// and nothing is received.
#[verifier::opaque]
pub open spec fn aside_ok(v0: SpecServer, an: bool, t: Turn, v1: SpecServer, zn: bool) -> bool {
    &&& t.src is Aside && t.pumped is None && !t.starved && !t.late && t.ask is None
    &&& ring_grew(v0.backlog, t.mid) && ring_grew(t.mid, v1.backlog)
    &&& zn == an
    &&& aside_events(v0.hist, v1.hist, v0.last_now, v1.last_now)
    // one that reads no clock runs no connection, and takes none
    &&& !clocked(v0, v1) ==> v1.timers == v0.timers && none_new(v0, v1)
}

/// The step from `v0` to `v1` began with a clock read.
pub open spec fn clocked(v0: SpecServer, v1: SpecServer) -> bool {
    v1.hist.len() > v0.hist.len() && v1.hist[v0.hist.len() as int] is Clock
}

/// One step of the run, from `v0` to `v1`: a turn, at the clock it read, with its schedule, what its labels mean and its
/// events; or an aside. Of either: what it does to the connections that have ended (`dropped`).
#[verifier::opaque]
pub open spec fn step_fair(v0: SpecServer, an: bool, t: Turn, v1: SpecServer, zn: bool) -> bool {
    ended_ok(v0, v1) && if t.src is Aside {
        aside_ok(v0, an, t, v1, zn)
    } else {
        &&& turn_fair(v0.backlog, an, timer_due(v0, v1.last_now), t, v1.backlog, zn)
        &&& turn_tied(v0, v1, t)
        &&& turn_events_ok(v0.hist, v1.hist, v0.last_now)
        &&& sleep_ok(v0, t.ask)
        &&& timer_due(v0, v1.last_now) && v1.last_now < u64::MAX ==> woke_ok(v0, v1)
    }
}

/// The run since boot: the server was `views[k]`, with `nexts[k]` (it is the datagrams' turn), before step `ts[k]`.
pub ghost struct Run {
    pub views: Seq<SpecServer>,
    pub nexts: Seq<bool>,
    pub ts: Seq<Turn>,
}

#[verifier::opaque]
pub open spec fn run_fair(r: Run) -> bool {
    &&& r.views.len() == r.ts.len() + 1
    &&& r.nexts.len() == r.ts.len() + 1
    &&& forall|k: int|
        0 <= k < r.ts.len() ==> step_fair(r.views[k], r.nexts[k], #[trigger] r.ts[k], r.views[k + 1], r.nexts[k + 1])
}

/// `r` with one more turn.
pub open spec fn run_push(r: Run, t: Turn, v: SpecServer, next: bool) -> Run {
    Run { views: r.views.push(v), nexts: r.nexts.push(next), ts: r.ts.push(t) }
}

/// The turns `m` to `n` of `r`.
pub open spec fn run_part(r: Run, m: int, n: int) -> Run {
    Run { views: r.views.subrange(m, n + 1), nexts: r.nexts.subrange(m, n + 1), ts: r.ts.subrange(m, n) }
}

/// E6 over the run, the backlog: from any turn `m` on, a connection at place `i` of the ring gets to its head and is
/// pumped there before `2 * i + 2` turns that did their work have passed. Being served by a datagram or a timer does not
/// count: neither takes a connection out of the ring.
#[verifier::opaque]
pub open spec fn backlog_served(r: Run) -> bool {
    forall|m: int, n: int, d: ConnId, i: int|
        0 <= m <= n <= r.ts.len() && #[trigger] waits(r.views[m].backlog, d, i) && #[trigger] worked(
            r.ts.subrange(m, n),
        ) >= 2 * i + 2 ==> exists|k: int| m <= k < n && (#[trigger] r.ts[k]).pumped == Some(d)
}

/// The last of `ts` had its work put off.
pub open spec fn last_starved(ts: Seq<Turn>) -> nat {
    if ts.len() > 0 && ts.last().starved {
        1
    } else {
        0
    }
}

/// E6 over the run, the datagrams: of any two turns that did their work, one takes a datagram or asks the socket and gets none.
/// The second may have had its work put off, and one alone does it on the datagrams' turn. Only a backlog step put off on the backlog's
/// turn promises nothing of the next: that turn is the backlog's again.
#[verifier::opaque]
pub open spec fn socket_asked(r: Run) -> bool {
    forall|m: int, n: int|
        0 <= m <= n <= r.ts.len() && #[trigger] worked(r.ts.subrange(m, n)) + last_starved(r.ts.subrange(m, n)) >= (if r.nexts[m] { 1nat } else { 2nat }) ==> exists|k: int|
            m <= k < n && ((#[trigger] r.ts[k]).src is Datagram || r.ts[k].found_none())
}

/// The turns among `ts` that did their work: all but those whose draw's two pools clash and those whose work was put off, each for
/// its draw (`turn_tied`; an aside is no turn).
pub open spec fn worked(ts: Seq<Turn>) -> nat
    decreases ts.len(),
{
    if ts.len() == 0 {
        0
    } else {
        worked(ts.drop_first()) + if ts[0].src is Timer || ts[0].src is Aside || ts[0].starved {
            0nat
        } else {
            1nat
        }
    }
}

/// Connection `d` waits at place `i` of the ring.
pub open spec fn waits(ring: Seq<ConnId>, d: ConnId, i: int) -> bool {
    0 <= i < ring.len() && ring[i] == d
}

/// The turns `d` has still to wait at place `i`, one less on the backlog's turn.
pub open spec fn wait_left(i: int, next: bool) -> int {
    2 * i + 1 + if next {
        1int
    } else {
        0
    }
}

/// One step that does not pump `d`: it still waits, and for less after a turn that did its work. A turn whose work was put off
/// costs nothing.
pub proof fn lemma_turn_waits(v0: SpecServer, an: bool, t: Turn, v1: SpecServer, zn: bool, d: ConnId, i: int) -> (j: int)
    requires
        step_fair(v0, an, t, v1, zn),
        waits(v0.backlog, d, i),
        t.pumped != Some(d),
    ensures
        waits(v1.backlog, d, j),
        wait_left(j, zn) + worked(seq![t]) <= wait_left(i, an),
{
    reveal(step_fair);
    reveal(aside_ok);
    reveal(turn_fair);
    reveal(work_fair);
    reveal(ring_grew);
    reveal(ring_kept);
    reveal_with_fuel(worked, 2);
    let z = v1.backlog;
    if t.src is Aside {
        i
    } else {
        assert(t.fore.take(v0.backlog.len() as int)[i] == t.fore[i]);
        let j = if t.src is Backlog && !t.starved {
            assert(t.fore[0] != d);
            assert(t.mid[i - 1] == d);
            i - 1
        } else {
            i
        };
        assert(t.mid[j] == d);
        assert(z.take(t.mid.len() as int)[j] == z[j]);
        j
    }
}

proof fn lemma_backlog_served(r: Run, d: ConnId, i: int)
    requires
        run_fair(r),
        waits(r.views[0].backlog, d, i),
        worked(r.ts) >= wait_left(i, r.nexts[0]),
    ensures
        exists|k: int| 0 <= k < r.ts.len() && (#[trigger] r.ts[k]).pumped == Some(d),
    decreases r.ts.len(),
{
    reveal(run_fair);
    assert(r.ts.len() > 0);
    if r.ts[0].pumped != Some(d) {
        let j = lemma_turn_waits(r.views[0], r.nexts[0], r.ts[0], r.views[1], r.nexts[1], d, i);
        let q = run_part(r, 1, r.ts.len() as int);
        let us = q.ts;
        assert(us =~= r.ts.drop_first());
        lemma_part(r, 1, r.ts.len() as int);
        reveal_with_fuel(worked, 2);
        lemma_backlog_served(q, d, j);
        let k = choose|k: int| 0 <= k < us.len() && (#[trigger] us[k]).pumped == Some(d);
        assert(r.ts[k + 1].pumped == Some(d));
    }
}

proof fn lemma_socket_asked(r: Run)
    requires
        run_fair(r),
        worked(r.ts) + last_starved(r.ts) >= if r.nexts[0] { 1nat } else { 2nat },
    ensures
        exists|k: int| 0 <= k < r.ts.len() && ((#[trigger] r.ts[k]).src is Datagram || r.ts[k].found_none()),
    decreases r.ts.len(),
{
    reveal(run_fair);
    reveal(step_fair);
    reveal(aside_ok);
    reveal(turn_fair);
    reveal(work_fair);
    assert(r.ts.len() > 0);
    if !(r.ts[0].src is Datagram || r.ts[0].found_none()) {
        let q = run_part(r, 1, r.ts.len() as int);
        let us = q.ts;
        assert(us =~= r.ts.drop_first());
        lemma_part(r, 1, r.ts.len() as int);
        if us.len() == 0 {
            assert(worked(us) == 0);
            assert(r.ts.last() == r.ts[0]);
        }
        assert(us.last() == r.ts.last());
        lemma_socket_asked(q);
        let k = choose|k: int| 0 <= k < us.len() && ((#[trigger] us[k]).src is Datagram || us[k].found_none());
        assert(r.ts[k + 1].src is Datagram || r.ts[k + 1].found_none());
    }
}

/// Part of a run is a run.
proof fn lemma_part(r: Run, m: int, n: int)
    requires
        run_fair(r),
        0 <= m <= n <= r.ts.len(),
    ensures
        run_fair(run_part(r, m, n)),
{
    reveal(run_fair);
    let q = run_part(r, m, n);
    assert forall|k: int| 0 <= k < q.ts.len() implies step_fair(
        q.views[k],
        q.nexts[k],
        #[trigger] q.ts[k],
        q.views[k + 1],
        q.nexts[k + 1],
    ) by {
        assert(q.ts[k] == r.ts[m + k]);
    }
}

/// The server as boot leaves it: no connection, and boot's three events alone (`Server::boot`).
#[verifier::opaque]
pub open spec fn just_booted(v: SpecServer) -> bool {
    &&& v.slots == Map::<ConnId, SpecSlot>::empty() && v.backlog.len() == 0
    &&& v.hist.len() == 3 && v.hist[0] is Start && v.hist[1] is DfRequested && v.hist[2] is Rand
}

/// The run `r` begins at boot and ends at view `v`, with `next` (it is the datagrams' turn).
#[verifier::opaque]
pub open spec fn run_at(r: Run, v: SpecServer, next: bool) -> bool {
    run_fair(r) && slots_looked(r) && just_booted(r.views[0]) && r.views.last() == v && r.nexts.last() == next
}

/// The turns among `ts` that looked at their slot's timer: an aside is no turn, and one whose timer was put off for its draw
/// (`Turn::late`) leaves the slot to the next.
#[verifier::opaque]
pub open spec fn turn_count(ts: Seq<Turn>) -> nat
    decreases ts.len(),
{
    if ts.len() == 0 {
        0
    } else {
        turn_count(ts.drop_last()) + if ts.last().src is Aside || ts.last().late {
            0nat
        } else {
            1nat
        }
    }
}

/// The slot whose timer the turn after `ts` looks at first: each in its turn, `MAX_CONNS` of them.
pub open spec fn slot_at(ts: Seq<Turn>) -> ConnId {
    (turn_count(ts) % (MAX_CONNS as nat)) as u64
}

/// What the turn from `v0` to `v1` did for slot `c`'s timer, having looked at it: it was not due at the turn's clock, or it was
/// served and is due no more. But for the clock's last value, which it never reads (`clock_ok`).
pub open spec fn slot_looked(v0: SpecServer, v1: SpecServer, c: ConnId) -> bool {
    ||| !slot_due(v0, c, v1.last_now)
    ||| timer_served(v0, v1, c)
    ||| v1.last_now == u64::MAX
}

/// Every turn of the run looked at the slot whose turn it was, but for one whose draw had no fresh connection IDs: the next turn
/// looks at that slot.
#[verifier::opaque]
pub open spec fn slots_looked(r: Run) -> bool {
    forall|k: int| 0 <= k < r.ts.len() ==> !((#[trigger] r.ts[k]).src is Aside) && !r.ts[k].late ==> slot_looked(
        r.views[k],
        r.views[k + 1],
        slot_at(r.ts.take(k)),
    )
}

/// One of the turns `m` to `n` of `r` looked at slot `c`'s timer.
pub open spec fn looked_in(r: Run, m: int, n: int, c: ConnId) -> bool {
    exists|k: int| m <= k < n && !((#[trigger] r.ts[k]).src is Aside) && !r.ts[k].late && slot_looked(r.views[k], r.views[k + 1], c)
}

/// E6 over the run, the timers: of any turns in a row, `MAX_CONNS` of them with a draw that served, one looked at slot `c`'s timer
/// (`slot_looked`), whatever the other connections' timers do. So a due timer waits for fewer such turns than there are slots.
#[verifier::opaque]
pub open spec fn timers_looked(r: Run) -> bool {
    forall|m: int, n: int, c: ConnId|
        0 <= m <= n <= r.ts.len() && c < MAX_CONNS && turn_count(r.ts.take(n)) >= turn_count(r.ts.take(m)) + MAX_CONNS
            ==> #[trigger] looked_in(r, m, n, c)
}

pub proof fn lemma_count_push(ts: Seq<Turn>, t: Turn)
    ensures
        turn_count(ts.push(t)) == turn_count(ts) + if t.src is Aside || t.late { 0nat } else { 1nat },
{
    reveal_with_fuel(turn_count, 2);
    assert(ts.push(t).drop_last() =~= ts);
}

/// The next turn's slot, one on.
#[verifier::spinoff_prover]
pub proof fn lemma_slot_push(ts: Seq<Turn>, t: Turn)
    ensures
        slot_at(ts) < MAX_CONNS,
        slot_at(ts.push(t)) == if t.src is Aside || t.late {
            slot_at(ts)
        } else if slot_at(ts) + 1 >= MAX_CONNS {
            0u64
        } else {
            (slot_at(ts) + 1) as u64
        },
{
    lemma_count_push(ts, t);
}

/// Between two steps, the turn that is number `x` of the run.
proof fn lemma_turn_number(ts: Seq<Turn>, m: int, n: int, x: nat) -> (k: int)
    requires
        0 <= m <= n <= ts.len(),
        turn_count(ts.take(m)) <= x < turn_count(ts.take(n)),
    ensures
        m <= k < n,
        !(ts[k].src is Aside) && !ts[k].late,
        turn_count(ts.take(k)) == x,
    decreases n,
{
    assert(m < n);
    assert(ts.take(n) =~= ts.take(n - 1).push(ts[n - 1]));
    lemma_count_push(ts.take(n - 1), ts[n - 1]);
    if turn_count(ts.take(n - 1)) <= x {
        n - 1
    } else {
        lemma_turn_number(ts, m, n - 1, x)
    }
}

pub proof fn theorem_timers(r: Run, v: SpecServer, next: bool)
    requires
        run_at(r, v, next),
    ensures
        timers_looked(r),
{
    reveal(run_at);
    reveal(slots_looked);
    reveal(timers_looked);
    assert forall|m: int, n: int, c: ConnId|
        0 <= m <= n <= r.ts.len() && c < MAX_CONNS && turn_count(r.ts.take(n)) >= turn_count(r.ts.take(m)) + MAX_CONNS
        implies #[trigger] looked_in(r, m, n, c) by {
        let a = turn_count(r.ts.take(m));
        let z = MAX_CONNS as nat;
        let up = if a % z <= c { (c - a % z) as nat } else { (z + c - a % z) as nat };
        let x = a + up;
        assert(x % z == c) by (nonlinear_arith)
            requires
                z == 102,
                c < z,
                x == a + up,
                up == if a % z <= c { (c - a % z) as nat } else { (z + c - a % z) as nat },
        ;
        let k = lemma_turn_number(r.ts, m, n, x);
        assert(slot_at(r.ts.take(k)) == c);
        assert(slot_looked(r.views[k], r.views[k + 1], c));
    }
}

/// `r2` is `r` with one more turn; a turn that served a timer alone had one due.
#[verifier::opaque]
pub open spec fn run_step(r: Run, r2: Run, due: bool) -> bool {
    &&& r2.ts.len() == r.ts.len() + 1
    &&& r2 == run_push(r, r2.ts.last(), r2.views.last(), r2.nexts.last())
    &&& r2.ts.last().src is Timer ==> due
    &&& !(r2.ts.last().src is Aside)
}

/// `r2` is `r` with one more aside.
#[verifier::opaque]
pub open spec fn run_aside(r: Run, r2: Run) -> bool {
    &&& r2.ts.len() == r.ts.len() + 1
    &&& r2 == run_push(r, r2.ts.last(), r2.views.last(), r2.nexts.last())
    &&& r2.ts.last().src is Aside
}

/// No two asides in a row: the caller (`crate::run`) makes a turn between any two.
#[verifier::opaque]
pub open spec fn asides_apart(ts: Seq<Turn>) -> bool {
    forall|k: int| 0 <= k < ts.len() - 1 ==> !#[trigger] both_aside(ts, k)
}

pub open spec fn both_aside(ts: Seq<Turn>, k: int) -> bool {
    ts[k].src is Aside && ts[k + 1].src is Aside
}

pub proof fn lemma_apart_new(v: SpecServer, next: bool)
    ensures
        asides_apart(run_new(v, next).ts),
        asides(run_new(v, next).ts) == 0,
{
    reveal(asides_apart);
}

/// A turn, and then at most one aside, keep it.
pub proof fn lemma_asides_apart(r: Run, r2: Run, r3: Run, due: bool)
    requires
        run_step(r, r2, due),
        r3 == r2 || run_aside(r2, r3),
        asides_apart(r.ts),
    ensures
        asides_apart(r3.ts),
{
    reveal(run_step);
    reveal(run_aside);
    let t = r2.ts.last();
    lemma_apart_push(r.ts, t);
    if r3 != r2 {
        lemma_apart_push(r2.ts, r3.ts.last());
    }
}

proof fn lemma_apart_push(ts: Seq<Turn>, t: Turn)
    requires
        asides_apart(ts),
        !(t.src is Aside) || ts.len() > 0 && !(ts.last().src is Aside),
    ensures
        asides_apart(ts.push(t)),
{
    reveal(asides_apart);
    let z = ts.push(t);
    assert forall|k: int| 0 <= k < z.len() - 1 implies !#[trigger] both_aside(z, k) by {
        if k < ts.len() - 1 {
            assert(!both_aside(ts, k));
        }
    }
}

/// What holds of the server between any two steps: every timer and every backlogged slot is a connection's, the timers are the
/// connections' own deadlines (`wake`), a slot is one that a turn looks at, only connections with nothing to do are off the ring (`requests`), and each connection keeps
/// its own invariants (`dropped`).
pub open spec fn view_sound(v: SpecServer) -> bool {
    units_inv(v) && timers_armed(v) && rested(v) && crate::dropped::slots_sound(v) && slots_named(v)
}

/// The slots are the first `MAX_CONNS`.
pub open spec fn slots_named(v: SpecServer) -> bool {
    forall|c: ConnId| #[trigger] v.slots.contains_key(c) ==> c < MAX_CONNS
}

/// The schedule is the server's own: `r.views` are views of `run`, in its order, the last its last, and the steps between two
/// of them are those of the turn between them (`compose::stretch`): its work is the one its label names, and no other. At each of
/// them every connection is as a transmit poll left it that found nothing to send (`flushed`).
#[verifier::opaque]
pub open spec fn woven(r: Run, run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    &&& exists|at: Seq<int>| #[trigger] woven_at(r, run, units, at)
    &&& forall|k: int| 0 <= k < r.views.len() ==> view_sound(#[trigger] r.views[k])
}

pub open spec fn woven_at(r: Run, run: Seq<SpecServer>, units: Seq<Unit>, at: Seq<int>) -> bool {
    // the boot opened no packet
    &&& forall|i: int| 0 <= i < at[0] && i < units.len() ==> !opens_acts(#[trigger] units[i])
    &&& at.len() == r.views.len() && at.len() == r.ts.len() + 1
    &&& at.last() == run.len() - 1
    &&& forall|k: int| 0 <= k < at.len() ==> 0 <= #[trigger] at[k] < run.len() && run[at[k]] == r.views[k]
    &&& forall|j: int, k: int| 0 <= j <= k < at.len() ==> #[trigger] at[j] <= #[trigger] at[k]
    &&& forall|k: int| 0 <= k < r.ts.len() ==> stretch(run, units, at[k], at[k + 1], Some(#[trigger] r.ts[k]))
    &&& forall|k: int| 0 <= k < at.len() ==> flushed(run, units, #[trigger] at[k])
    &&& forall|k: int| 0 <= k < r.ts.len() ==> clock_first(#[trigger] r.ts[k], units, at[k], at[k + 1])
    // RFC 9000 §5.1.1: at each of them a connection short of a connection ID has its ground (`redue::marked`); at the last
    // clock value no timer says a wait is over
    &&& forall|k: int| 0 <= k < at.len() ==> marked(run, units, #[trigger] at[k])
}

/// A step of the units `m` to `n` begins with its clock read, but for an aside that records the operator's stop, or does nothing.
pub open spec fn clock_first(t: Turn, units: Seq<Unit>, m: int, n: int) -> bool {
    &&& t.src is Aside ==> t.pumped is None
    &&& t.src is Aside && m == n || 0 <= m < n && m < units.len() && (units[m] matches Unit::Observe { e } && (e is Clock || t.src is Aside && e is Stop))
}

/// A unit that may open packets.
pub open spec fn opens_acts(u: Unit) -> bool {
    u is Datagram || u is Pump
}

/// Between two units that may open packets the clock was read: a turn has at most one of them (`Server::turn`).
#[verifier::opaque]
pub open spec fn one_opener_a_turn(units: Seq<Unit>) -> bool {
    forall|i: int, j: int| 0 <= i < j < units.len() && opens_acts(#[trigger] units[i]) && opens_acts(#[trigger] units[j]) ==> exists|k: int|
        i < k < j && (#[trigger] units[k] matches Unit::Observe { e } && e is Clock)
}

/// The turn that step `j` of the run is of.
proof fn lemma_turn_of(at: Seq<int>, j: int, n: int) -> (b: int)
    requires
        0 < n < at.len(),
        at[0] <= j < at[n],
    ensures
        0 <= b < n,
        at[b] <= j < at[b + 1],
    decreases n,
{
    if j >= at[n - 1] {
        n - 1
    } else {
        lemma_turn_of(at, j, n - 1)
    }
}

/// The schedule's turns say `one_opener_a_turn` of the run.
pub proof fn lemma_one_opener(r: Run, v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        woven(r, run, units),
        explained(v, run, units),
    ensures
        one_opener_a_turn(units),
{
    assert(run.len() == units.len() + 1) by {
        reveal(explained);
    }
    reveal(one_opener_a_turn);
    reveal(woven);
    let at = choose|at: Seq<int>| #[trigger] woven_at(r, run, units, at);
    assert forall|i: int, j: int| 0 <= i < j < units.len() && opens_acts(#[trigger] units[i]) && opens_acts(#[trigger] units[j]) implies exists|k: int|
        i < k < j && (#[trigger] units[k] matches Unit::Observe { e } && e is Clock) by {
        assert(at[0] <= j);
        assert(at.last() == at[at.len() - 1]);
        let n = at.len() - 1;
        if n == 0 {
            assert(at[0] == units.len());
        }
        let b = lemma_turn_of(at, j, n);
        let t = r.ts[b];
        assert(stretch(run, units, at[b], at[b + 1], Some(t)));
        assert(clock_first(t, units, at[b], at[b + 1]));
        assert(is_work(units[j]) && works_as(run[j], units[j], run[j + 1], t));
        assert(!(t.src is Aside));
        let k = at[b];
        assert(units[k] matches Unit::Observe { e } && e is Clock);
        if i >= k {
            assert(is_work(units[i]) && is_work(units[j]));
        }
        assert(i < k < j);
    }
}

/// The schedule `r` is that of a run the server theorem holds of (`server_ok`'s), ending at `v`.
#[verifier::opaque]
pub open spec fn sched_real(r: Run, v: SpecServer) -> bool {
    exists|run: Seq<SpecServer>, units: Seq<Unit>| #[trigger] explained(v, run, units) && woven(r, run, units)
}

pub proof fn lemma_woven_new(v: SpecServer, next: bool, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        explained(v, run, units),
        view_sound(v),
        flushed(run, units, run.len() - 1),
        forall|i: int| 0 <= i < units.len() ==> !opens_acts(#[trigger] units[i]),
        marked(run, units, run.len() - 1),
    ensures
        woven(run_new(v, next), run, units),
        sched_real(run_new(v, next), v),
{
    reveal(explained);
    reveal(woven);
    reveal(sched_real);
    assert(woven_at(run_new(v, next), run, units, seq![run.len() - 1]));
}

/// The stretches of a schedule's turns, and the new one's.
#[verifier::spinoff_prover]
proof fn lemma_woven_stretch(r: Run, q: Run, run0: Seq<SpecServer>, units0: Seq<Unit>, run: Seq<SpecServer>, units: Seq<Unit>, t: Turn, at0: Seq<int>)
    requires
        woven_at(r, run0, units0, at0),
        ran(run0, units0, run, units, Some(t)),
        q.ts == r.ts.push(t),
    ensures
        ({
            let at = at0.push(run.len() - 1);
            forall|k: int| 0 <= k < q.ts.len() ==> stretch(run, units, at[k], at[k + 1], Some(#[trigger] q.ts[k]))
        }),
{
    reveal(ran);
    reveal(crate::compose::ran_part);
    let at = at0.push(run.len() - 1);
    assert forall|i: int| 0 <= i < run0.len() implies #[trigger] run[i] == run0[i] by {
        assert(run.take(run0.len() as int)[i] == run[i]);
    }
    assert forall|i: int| 0 <= i < units0.len() implies #[trigger] units[i] == units0[i] by {
        assert(units.take(units0.len() as int)[i] == units[i]);
    }
    assert forall|k: int| 0 <= k < q.ts.len() implies stretch(run, units, at[k], at[k + 1], Some(#[trigger] q.ts[k])) by {
        if k < r.ts.len() {
            assert(q.ts[k] == r.ts[k]);
            assert(at[k] == at0[k] && at[k + 1] == at0[k + 1] && at0[k + 1] <= at0[at0.len() - 1]);
            lemma_stretch_same(run0, units0, run, units, at[k], at[k + 1], Some(r.ts[k]));
        } else {
            assert(at[k] == run0.len() - 1);
        }
    }
}

/// No output is left behind at the views of a schedule, in a longer run.
#[verifier::spinoff_prover]
proof fn lemma_woven_flushed(r: Run, run0: Seq<SpecServer>, units0: Seq<Unit>, run: Seq<SpecServer>, units: Seq<Unit>, at0: Seq<int>)
    requires
        woven_at(r, run0, units0, at0),
        run0.len() == units0.len() + 1 && run.len() == units.len() + 1 && run0.len() <= run.len(),
        run.take(run0.len() as int) == run0 && units.take(units0.len() as int) == units0,
        flushed(run, units, run.len() - 1),
    ensures
        ({
            let at = at0.push(run.len() - 1);
            forall|k: int| 0 <= k < at.len() ==> flushed(run, units, #[trigger] at[k])
        }),
{
    let at = at0.push(run.len() - 1);
    assert forall|i: int| 0 <= i < run0.len() implies #[trigger] run[i] == run0[i] by {
        assert(run.take(run0.len() as int)[i] == run[i]);
    }
    assert forall|i: int| 0 <= i < units0.len() implies #[trigger] units[i] == units0[i] by {
        assert(units.take(units0.len() as int)[i] == units[i]);
    }
    assert forall|k: int| 0 <= k < at.len() implies flushed(run, units, #[trigger] at[k]) by {
        if k < at0.len() {
            assert(at[k] == at0[k]);
            lemma_flushed_prefix(run0, units0, run, units, at0[k]);
        }
    }
}

/// Each turn of a schedule begins with its clock read, in a longer run too, and so does the new one.
#[verifier::spinoff_prover]
proof fn lemma_woven_clocked(r: Run, q: Run, run0: Seq<SpecServer>, units0: Seq<Unit>, run: Seq<SpecServer>, units: Seq<Unit>, t: Turn, at0: Seq<int>)
    requires
        woven_at(r, run0, units0, at0),
        run0.len() == units0.len() + 1 && units0.len() <= units.len() && run.len() == units.len() + 1,
        units.take(units0.len() as int) == units0,
        clock_first(t, units, units0.len() as int, units.len() as int),
        q.ts == r.ts.push(t),
    ensures
        ({
            let at = at0.push(run.len() - 1);
            forall|k: int| 0 <= k < q.ts.len() ==> clock_first(#[trigger] q.ts[k], units, at[k], at[k + 1])
        }),
{
    let at = at0.push(run.len() - 1);
    let ts = q.ts;
    assert forall|k: int| 0 <= k < ts.len() implies clock_first(#[trigger] ts[k], units, at[k], at[k + 1]) by {
        assert(at[k] == at0[k]);
        if k < r.ts.len() {
            let m = at0[k];
            assert(at[k + 1] == at0[k + 1] && 0 <= at0[k + 1] < run0.len());
            assert(ts[k] == r.ts[k] && clock_first(r.ts[k], units0, m, at0[k + 1]));
            if 0 <= m < units0.len() {
                assert(units.take(units0.len() as int)[m] == units[m]);
            }
        }
    }
}

/// The grounds at a schedule's views stand in a longer run, and the new view has its own.
#[verifier::spinoff_prover]
proof fn lemma_woven_marked(r: Run, q: Run, run0: Seq<SpecServer>, units0: Seq<Unit>, run: Seq<SpecServer>, units: Seq<Unit>, v: SpecServer, at0: Seq<int>)
    requires
        woven_at(r, run0, units0, at0),
        crate::marks::goes(run0, units0, run, units),
        q.views == r.views.push(v),
        marked(run, units, run.len() - 1),
    ensures
        ({
            let at = at0.push(run.len() - 1);
            forall|k: int| 0 <= k < at.len() ==> marked(run, units, #[trigger] at[k])
        }),
{
    let at = at0.push(run.len() - 1);
    assert forall|k: int| 0 <= k < at.len() implies marked(run, units, #[trigger] at[k]) by {
        if k < at0.len() {
            assert(at[k] == at0[k] && q.views[k] == r.views[k]);
            crate::marks::lemma_marked_longer(run0, units0, run, units, at0[k]);
        }
    }
}

/// Where a schedule stands, its grounds are there.
pub proof fn lemma_woven_last(r: Run, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        woven(r, run, units),
    ensures
        run.len() > 0 && r.views.len() > 0 && run.last() == r.views.last(),
        marked(run, units, run.len() - 1),
{
    reveal(woven);
    let at = choose|at: Seq<int>| #[trigger] woven_at(r, run, units, at);
    let n = at.len() - 1;
    assert(at.last() == at[n]);
    assert(run[at[n]] == r.views[n]);
}

/// One more step of the schedule, over a longer run.
#[verifier::spinoff_prover]
pub proof fn lemma_woven_push(
    r: Run,
    q: Run,
    run0: Seq<SpecServer>,
    units0: Seq<Unit>,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    v: SpecServer,
    t: Turn,
)
    requires
        woven(r, run0, units0),
        ran(run0, units0, run, units, Some(t)),
        explained(v, run, units),
        q.views == r.views.push(v),
        q.ts == r.ts.push(t),
        view_sound(v),
        flushed(run, units, run.len() - 1),
        clock_first(t, units, units0.len() as int, units.len() as int),
        marked(run, units, run.len() - 1),
    ensures
        woven(q, run, units),
        sched_real(q, v),
{
    assert(run.len() > 0 && run.last() == v) by {
        reveal(explained);
    }
    lemma_woven_longer(r, q, run0, units0, run, units, v, t);
    reveal(sched_real);
}

#[verifier::spinoff_prover]
proof fn lemma_woven_longer(r: Run, q: Run, run0: Seq<SpecServer>, units0: Seq<Unit>, run: Seq<SpecServer>, units: Seq<Unit>, v: SpecServer, t: Turn)
    requires
        woven(r, run0, units0),
        ran(run0, units0, run, units, Some(t)),
        run.len() > 0 && run.last() == v,
        q.views == r.views.push(v),
        q.ts == r.ts.push(t),
        view_sound(v),
        flushed(run, units, run.len() - 1),
        clock_first(t, units, units0.len() as int, units.len() as int),
        marked(run, units, run.len() - 1),
    ensures
        woven(q, run, units),
{
    hide(view_sound);
    hide(stretch);
    hide(clock_first);
    assert(run0.len() == units0.len() + 1 && run.len() == units.len() + 1 && run0.len() <= run.len() && run.take(run0.len() as int) == run0
        && units.take(units0.len() as int) == units0) by {
        reveal(ran);
        reveal(crate::compose::ran_part);
    }
    reveal(woven);
    let at0 = choose|at: Seq<int>| #[trigger] woven_at(r, run0, units0, at);
    let at = at0.push(run.len() - 1);
    assert forall|k: int| 0 <= k < at.len() implies 0 <= #[trigger] at[k] < run.len() && run[at[k]] == q.views[k] by {
        if k < at0.len() {
            assert(at[k] == at0[k]);
            assert(run.take(run0.len() as int)[at0[k]] == run[at0[k]]);
        }
    }
    assert forall|j: int, k: int| 0 <= j <= k < at.len() implies #[trigger] at[j] <= #[trigger] at[k] by {
        assert(j < at0.len() ==> at[j] == at0[j]);
        assert(k < at0.len() ==> at[k] == at0[k]);
    }
    assert forall|i: int| 0 <= i < at[0] && i < units.len() implies !opens_acts(#[trigger] units[i]) by {
        assert(at[0] == at0[0] && at0[0] < run0.len());
        assert(units.take(units0.len() as int)[i] == units[i]);
    }
    lemma_woven_stretch(r, q, run0, units0, run, units, t, at0);
    lemma_woven_flushed(r, run0, units0, run, units, at0);
    lemma_woven_marked(r, q, run0, units0, run, units, v, at0);
    lemma_woven_clocked(r, q, run0, units0, run, units, t, at0);
    assert(at.len() == q.views.len() && at.len() == q.ts.len() + 1);
    assert(woven_at(q, run, units, at));
}

/// A stretch is one of any longer run.
proof fn lemma_stretch_same(
    run0: Seq<SpecServer>,
    units0: Seq<Unit>,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    m: int,
    n: int,
    t: Option<Turn>,
)
    requires
        stretch(run0, units0, m, n, t),
        0 <= m,
        n < run0.len(),
        run0.len() == units0.len() + 1 && run0.len() <= run.len(),
        forall|i: int| 0 <= i < run0.len() ==> #[trigger] run[i] == run0[i],
        forall|i: int| 0 <= i < units0.len() ==> #[trigger] units[i] == units0[i],
    ensures
        stretch(run, units, m, n, t),
{
    assert forall|i: int| m <= i < n && is_work(#[trigger] units[i]) implies (t matches Some(t) && works_as(
        run[i],
        units[i],
        run[i + 1],
        t,
    )) by {
        assert(is_work(units0[i]));
        assert(run[i] == run0[i] && run[i + 1] == run0[i + 1]);
    }
    if t matches Some(t) && has_work(t) {
        let i = choose|i: int| m <= i < n && is_work(#[trigger] units0[i]);
        assert(is_work(units[i]));
    }
    if t is Some && t->Some_0.pumped is Some {
        let c = t->Some_0.pumped->Some_0;
        let (i, e) = choose|i: int, e: int| #[trigger] served_at(run0, units0, m, n, c, i, e);
        assert(run.subrange(i + 1, e) =~= run0.subrange(i + 1, e));
        assert forall|k: int| i < k < e - 1 implies #[trigger] units[k] == (Unit::Slot { c }) by {
            assert(units0[k] == Unit::Slot { c });
        }
        assert(served_at(run, units, m, n, c, i, e));
    }
}

/// The run of a server just booted.
pub open spec fn run_new(v: SpecServer, next: bool) -> Run {
    Run { views: seq![v], nexts: seq![next], ts: Seq::empty() }
}

/// `just_booted` from what `Server::boot` has: no slot, so a ring whose members have one is empty.
pub proof fn lemma_just_booted(v: SpecServer, start: Ev, df: Ev, pool: Ev)
    requires
        v.slots == Map::<ConnId, SpecSlot>::empty(),
        forall|i: int| 0 <= i < v.backlog.len() ==> v.slots.contains_key(#[trigger] v.backlog[i]),
        v.hist == seq![start, df, pool],
        start is Start && df is DfRequested && pool is Rand,
    ensures
        just_booted(v),
{
    reveal(just_booted);
    if v.backlog.len() > 0 {
        assert(v.slots.contains_key(v.backlog[0]));
    }
}

/// A server just booted has asked for nothing.
pub proof fn lemma_new_asks(v: SpecServer, next: bool)
    ensures
        asks_of(run_new(v, next).ts) == Seq::<Ask>::empty(),
{
    reveal(asks_of);
}

/// `sleep_ok` from the deadline the wait was given: 0 with a backlog or a timer due, else the earliest timer, if any.
pub proof fn lemma_sleep_ok(v0: SpecServer, dl: Option<u64>, until: Option<u64>, a: Ask)
    requires
        rested(v0),
        deadline_ok(v0, dl),
        until == (if v0.backlog.len() > 0 || timer_due(v0, v0.last_now) { Some(0u64) } else { dl }),
        until matches Some(t) ==> a.by_time(t),
    ensures
        sleep_ok(v0, Some(a)),
{
    reveal(sleep_ok);
}

pub proof fn lemma_sched_new(v: SpecServer, next: bool)
    requires
        just_booted(v),
    ensures
        run_at(run_new(v, next), v, next),
{
    reveal(run_fair);
    reveal(slots_looked);
    reveal(run_at);
}

/// One more step, of either kind.
#[verifier::spinoff_prover]
proof fn lemma_run_push(r: Run, v0: SpecServer, an: bool, t: Turn, v1: SpecServer, zn: bool) -> (q: Run)
    requires
        run_at(r, v0, an),
        step_fair(v0, an, t, v1, zn),
        t.src is Aside || t.late || slot_looked(v0, v1, slot_at(r.ts)),
    ensures
        q == run_push(r, t, v1, zn),
        run_at(q, v1, zn),
        asks_of(q.ts) == asks_of(r.ts) + ask_seq(t.ask),
        q.ts.last() == t && q.views.last() == v1 && q.nexts.last() == zn,
        backlog_served(q),
        ended_dropped(q),
        socket_asked(q),
{
    let q = run_push(r, t, v1, zn);
    reveal(run_at);
    reveal(asks_of);
    assert(r.views.len() == r.ts.len() + 1) by {
        reveal(run_fair);
    }
    assert(q.views[0] == r.views[0]);
    assert(q.ts.drop_last() =~= r.ts);
    assert(asks_of(q.ts) =~= asks_of(r.ts) + ask_seq(t.ask));
    assert(slots_looked(q)) by {
        reveal(slots_looked);
        assert forall|k: int| 0 <= k < q.ts.len() && !((#[trigger] q.ts[k]).src is Aside) && !q.ts[k].late implies slot_looked(
            q.views[k],
            q.views[k + 1],
            slot_at(q.ts.take(k)),
        ) by {
            assert(q.ts.take(k) =~= r.ts.take(k));
            if k < r.ts.len() {
                assert(q.ts[k] == r.ts[k]);
                assert(q.views[k] == r.views[k] && q.views[k + 1] == r.views[k + 1]);
            } else {
                assert(r.ts.take(k) =~= r.ts);
            }
        }
    }
    assert(run_fair(q)) by {
        reveal(run_fair);
        assert forall|k: int| 0 <= k < q.ts.len() implies step_fair(
            q.views[k],
            q.nexts[k],
            #[trigger] q.ts[k],
            q.views[k + 1],
            q.nexts[k + 1],
        ) by {
            if k < r.ts.len() {
                assert(q.ts[k] == r.ts[k]);
            }
        }
    }
    theorem_fair(q);
    assert(queued(q.views[0])) by {
        reveal(just_booted);
    }
    crate::dropped::theorem_ended_dropped(q);
    assert(q.ts.last() == t && q.views.last() == v1 && q.nexts.last() == zn);
    q
}

/// One more turn: its unit's `t`, then the transmit on the slot it served.
#[verifier::spinoff_prover]
pub proof fn lemma_sched_push(r: Run, v0: SpecServer, an: bool, t: Turn, v1: SpecServer, zn: bool) -> (q: Run)
    requires
        run_at(r, v0, an),
        turn_fair(v0.backlog, an, timer_due(v0, v1.last_now), t, v1.backlog, zn),
        turn_tied(v0, v1, t),
        turn_events_ok(v0.hist, v1.hist, v0.last_now),
        sleep_ok(v0, t.ask),
        timer_due(v0, v1.last_now) && v1.last_now < u64::MAX ==> woke_ok(v0, v1),
        t.late || slot_looked(v0, v1, slot_at(r.ts)),
        ended_ok(v0, v1),
    ensures
        run_at(q, v1, zn),
        run_step(r, q, timer_due(v0, v1.last_now)),
        q.ts.last() == t && q.ts == r.ts.push(t),
        q.views == r.views.push(v1),
        asks_of(q.ts) == asks_of(r.ts) + ask_seq(t.ask),
        backlog_served(q),
        ended_dropped(q),
        socket_asked(q),
{
    assert(!(t.src is Aside) && (t.src is Timer ==> timer_due(v0, v1.last_now))) by {
        reveal(turn_fair);
    }
    assert(step_fair(v0, an, t, v1, zn)) by {
        reveal(step_fair);
    }
    let q = lemma_run_push(r, v0, an, t, v1, zn);
    reveal(run_step);
    q
}

/// The history's clock reads are the `Io`'s.
pub proof fn lemma_reads_tied(a: Seen, h: Seq<Ev>, w: Seq<Came>)
    ensures
        tallies(a, h, w) ==> a.reads == reads_of(h),
{
    reveal(tallies);
}

/// One more turn, whole: from `v0` through its observations (`v2`) and its first half (`vt`) to `v4`, over the runs that explain
/// each.
#[verifier::spinoff_prover]
pub proof fn lemma_sched_turn(
    r: Run,
    run0: Seq<SpecServer>,
    run2: Seq<SpecServer>,
    runt: Seq<SpecServer>,
    run4: Seq<SpecServer>,
    units0: Seq<Unit>,
    units2: Seq<Unit>,
    unitst: Seq<Unit>,
    units4: Seq<Unit>,
    v0: SpecServer,
    v2: SpecServer,
    vt: SpecServer,
    v4: SpecServer,
    e1: Ev,
    e2: Ev,
    now: u64,
    p: Seq<u8>,
    pool: Seq<u8>,
    t: Turn,
    an: bool,
    zn: bool,
) -> (q: Run)
    requires
        run_at(r, v0, an),
        woven(r, run0, units0),
        ran(run0, units0, run2, units2, None) && ran(run2, units2, runt, unitst, None),
        clocked_first(units0, units2),
        ran(runt, unitst, run4, units4, Some(t)),
        explained(v4, run4, units4),
        view_sound(v4),
        flushed(run4, units4, run4.len() - 1),
        v2 == (SpecServer { hist: v0.hist.push(e1).push(e2), last_now: now, ..v0 }),
        e1 matches Ev::Clock { now: at, .. } && at == now,
        e2 == (Ev::Rand { bytes: p + pool }),
        p.len() == RAND_POOL && pool.len() == RAND_POOL,
        timer_half(v2, vt),
        half_left(v2, vt),
        ended_ok(v0, v4),
        cids_after(v2.route, vt.route, p),
        v4.last_now == now,
        if t.src is Timer {
            v4 == vt && t.pumped is None && !t.starved && (t.late || pools_clash(p, pool))
        } else {
            work_tied(vt, v4, now, p, pool, t, timer_due(v2, now))
        },
        turn_fair(v0.backlog, an, timer_due(v0, now), t, v4.backlog, zn),
        turn_events_ok(v0.hist, v4.hist, v0.last_now),
        sleep_ok(v0, t.ask),
        timer_due(v0, now) && now < u64::MAX ==> woke_ok(v0, v4),
        t.late || slot_looked(v0, v4, slot_at(r.ts)),
        t.late ==> starved(p, v2.route, None),
        run2.len() == run0.len() + 2 && run2.last() == v2,
        crate::redue::turn_left(run4, units4, run0.len() - 1, units4.len() as int, v4.last_now),
        crate::redue::stales_noted(run4, units4, run0.len() - 1, units4.len() as int),
    ensures
        run_at(q, v4, zn),
        run_step(r, q, timer_due(v0, now)),
        q.ts.last() == t && q.ts == r.ts.push(t),
        turn_tied(v0, v4, t),
        asks_of(q.ts) == asks_of(r.ts) + ask_seq(t.ask),
        backlog_served(q),
        ended_dropped(q),
        socket_asked(q),
        woven(q, run4, units4),
        sched_real(q, v4),
        placed(r) && (t.ask matches Some(a) ==> a.after == reads_of(v0.hist).len()) ==> placed(q),
{
    lemma_turn_tied(v0, v2, vt, v4, e1, e2, now, p, pool, t);
    let q = lemma_sched_push(r, v0, an, t, v4, zn);
    lemma_ran_trans(run0, units0, run2, units2, runt, unitst, None, None);
    lemma_ran_trans(run0, units0, runt, unitst, run4, units4, None, Some(t));
    assert(q.views == r.views.push(v4)) by {
        reveal(run_step);
        reveal(run_at);
    }
    assert(clocked_first(units0, units4)) by {
        lemma_ran_trans(run2, units2, runt, unitst, run4, units4, None, Some(t));
        reveal(ran);
        reveal(crate::compose::ran_part);
        assert(units4.take(units2.len() as int)[units0.len() as int] == units4[units0.len() as int]);
    }
    assert(clock_first(t, units4, units0.len() as int, units4.len() as int)) by {
        assert(!(t.src is Aside)) by {
            reveal(turn_fair);
        }
        assert(run4.len() == units4.len() + 1 && units0.len() < units4.len()) by {
            reveal(explained);
        }
    }
    assert(marked(run4, units4, run4.len() - 1)) by {
        lemma_woven_last(r, run0, units0);
        assert(r.views.last() == v0) by {
            reveal(run_at);
        }
        assert(crate::marks::goes(run0, units0, run4, units4) && stretch(run4, units4, run0.len() - 1, run4.len() - 1, Some(t))) by {
            reveal(ran);
            reveal(crate::compose::ran_part);
        }
        assert(run4[run2.len() - 1] == v2 && run4.len() >= run2.len()) by {
            lemma_ran_trans(run2, units2, runt, unitst, run4, units4, None, Some(t));
            reveal(ran);
            reveal(crate::compose::ran_part);
            assert(run4.take(run2.len() as int)[run2.len() - 1] == run4[run2.len() - 1]);
        }
        crate::marks::lemma_turn_marked(run0, units0, run4, units4, v0, v2, v4, run2.len() - 1, e1, e2, t);
    }
    lemma_woven_push(r, q, run0, units0, run4, units4, v4, t);
    if placed(r) && (t.ask matches Some(a) ==> a.after == reads_of(v0.hist).len()) {
        reveal(run_step);
        lemma_placed_push(r, q, v0, an);
    }
    q
}

/// The label of an aside's steps, before its rings are known.
pub open spec fn aside() -> Turn {
    Turn { src: Src::Aside, pumped: None, fore: Seq::empty(), mid: Seq::empty(), ask: None, starved: false, late: false }
}

/// One more aside; `mid`: the ring before its transmit.
#[verifier::spinoff_prover]
pub proof fn lemma_sched_aside(r: Run, v0: SpecServer, an: bool, mid: Seq<ConnId>, v1: SpecServer) -> (q: Run)
    requires
        run_at(r, v0, an),
        ring_grew(v0.backlog, mid),
        ring_grew(mid, v1.backlog),
        aside_events(v0.hist, v1.hist, v0.last_now, v1.last_now),
        !clocked(v0, v1) ==> v1.timers == v0.timers && none_new(v0, v1),
        ended_ok(v0, v1),
    ensures
        run_at(q, v1, an),
        run_aside(r, q),
        slot_at(q.ts) == slot_at(r.ts),
        q.ts.last().ask is None && q.ts.last().pumped is None,
        q.ts == r.ts.push(q.ts.last()),
        q.views == r.views.push(v1),
        asks_of(q.ts) == asks_of(r.ts),
        backlog_served(q),
        ended_dropped(q),
        socket_asked(q),
{
    let t = Turn { src: Src::Aside, pumped: None, fore: v0.backlog, mid, ask: None, starved: false, late: false };
    assert(step_fair(v0, an, t, v1, an)) by {
        reveal(aside_ok);
        reveal(step_fair);
    }
    lemma_slot_push(r.ts, t);
    let q = lemma_run_push(r, v0, an, t, v1, an);
    reveal(run_aside);
    assert(asks_of(r.ts) + ask_seq(None) =~= asks_of(r.ts));
    q
}

/// `Server::part`'s aside, whole: over the runs that explain its two ends, by way of the view before its transmit (`run3`).
#[verifier::spinoff_prover]
pub proof fn lemma_sched_part(
    r: Run,
    run0: Seq<SpecServer>,
    units0: Seq<Unit>,
    run3: Seq<SpecServer>,
    units3: Seq<Unit>,
    run4: Seq<SpecServer>,
    units4: Seq<Unit>,
    v0: SpecServer,
    an: bool,
    mid: Seq<ConnId>,
    v1: SpecServer,
) -> (q: Run)
    requires
        run_at(r, v0, an),
        woven(r, run0, units0),
        ran(run0, units0, run3, units3, Some(aside())) && ran(run3, units3, run4, units4, None),
        explained(v1, run4, units4),
        view_sound(v1),
        flushed(run4, units4, run4.len() - 1),
        units4.len() == units0.len() || clocked_first(units0, units4),
        ring_grew(v0.backlog, mid),
        ring_grew(mid, v1.backlog),
        aside_events(v0.hist, v1.hist, v0.last_now, v1.last_now),
        !clocked(v0, v1) ==> v1.timers == v0.timers && none_new(v0, v1),
        ended_ok(v0, v1),
        crate::redue::no_issue(run4, units4, units0.len() as int, units4.len() as int),
    ensures
        run_at(q, v1, an),
        run_aside(r, q),
        slot_at(q.ts) == slot_at(r.ts),
        asks_of(q.ts) == asks_of(r.ts),
        backlog_served(q),
        ended_dropped(q),
        socket_asked(q),
        woven(q, run4, units4),
        sched_real(q, v1),
        placed(r) ==> placed(q),
{
    let q = lemma_sched_aside(r, v0, an, mid, v1);
    assert(q.ts.last().src is Aside) by {
        reveal(run_aside);
    }
    lemma_ran_trans(run0, units0, run3, units3, run4, units4, Some(aside()), None);
    lemma_ran_aside(run0, units0, run4, units4, aside(), q.ts.last());
    assert(marked(run4, units4, run4.len() - 1)) by {
        lemma_woven_last(r, run0, units0);
        assert(run0.last() == v0) by {
            reveal(run_at);
        }
        lemma_ran_trans(run0, units0, run3, units3, run4, units4, Some(aside()), None);
        assert(crate::marks::goes(run0, units0, run4, units4) && stretch(run4, units4, run0.len() - 1, run4.len() - 1, Some(aside()))) by {
            reveal(ran);
            reveal(crate::compose::ran_part);
        }
        crate::marks::lemma_asided_marked(run0, units0, run4, units4, v0, v1);
    }
    lemma_woven_push(r, q, run0, units0, run4, units4, v1, q.ts.last());
    if placed(r) {
        reveal(run_aside);
        lemma_placed_push(r, q, v0, an);
    }
    q
}

/// The asides among `ts`.
pub open spec fn asides(ts: Seq<Turn>) -> nat
    decreases ts.len(),
{
    if ts.len() == 0 {
        0
    } else {
        asides(ts.drop_last()) + if ts.last().src is Aside {
            1nat
        } else {
            0nat
        }
    }
}

/// The asides of a stopping server are few: one that says so, and one for each slot when the clients are told and one when they are ended.
pub open spec fn asides_few(ts: Seq<Turn>) -> bool {
    asides(ts) <= 1 + 2 * MAX_CONNS
}

/// A turn is no aside, and an aside is one more.
pub proof fn lemma_asides_push(r0: Run, r1: Run, due: bool)
    ensures
        run_step(r0, r1, due) ==> asides(r1.ts) == asides(r0.ts),
        run_aside(r0, r1) ==> asides(r1.ts) == asides(r0.ts) + 1,
{
    reveal(run_step);
    reveal(run_aside);
    if run_step(r0, r1, due) || run_aside(r0, r1) {
        assert(r1.ts.drop_last() =~= r0.ts);
    }
}

/// What the run says of step `k`, for a reader of the history: its labels hold between the views it goes from and to.
pub proof fn lemma_run_tied(r: Run, k: int)
    requires
        run_fair(r),
        0 <= k < r.ts.len(),
    ensures
        step_fair(r.views[k], r.nexts[k], r.ts[k], r.views[k + 1], r.nexts[k + 1]),
        !(r.ts[k].src is Aside) ==> turn_tied(r.views[k], r.views[k + 1], r.ts[k]) && turn_events_ok(
            r.views[k].hist,
            r.views[k + 1].hist,
            r.views[k].last_now,
        ) && sleep_ok(r.views[k], r.ts[k].ask),
        r.views[k + 1].hist.len() >= r.views[k].hist.len(),
        r.views[k + 1].hist.take(r.views[k].hist.len() as int) == r.views[k].hist,
{
    reveal(run_fair);
    assert(step_fair(r.views[k], r.nexts[k], r.ts[k], r.views[k + 1], r.nexts[k + 1]));
    reveal(step_fair);
    reveal(aside_ok);
}

/// What step `k` does to the connections that have ended.
pub proof fn lemma_run_ended(r: Run, k: int)
    requires
        run_fair(r),
        0 <= k < r.ts.len(),
    ensures
        ended_ok(r.views[k], r.views[k + 1]),
{
    reveal(run_fair);
    assert(step_fair(r.views[k], r.nexts[k], r.ts[k], r.views[k + 1], r.nexts[k + 1]));
    reveal(step_fair);
}

/// Step `k` pumped `d`.
pub proof fn lemma_run_pumped(r: Run, k: int, d: ConnId)
    requires
        run_fair(r),
        0 <= k < r.ts.len(),
        r.ts[k].pumped == Some(d),
    ensures
        pump_less(r.views[k], r.views[k + 1], d),
{
    reveal(run_fair);
    assert(step_fair(r.views[k], r.nexts[k], r.ts[k], r.views[k + 1], r.nexts[k + 1]));
    reveal(step_fair);
    reveal(aside_ok);
    reveal(turn_tied);
}

/// Every step of the run is a stretch of the history `h`: each view's history is a prefix of it, so what the labels of step `k`
/// say of the events from `views[k]` to `views[k + 1]` they say of `h`'s.
#[verifier::opaque]
pub open spec fn run_in(r: Run, h: Seq<Ev>) -> bool {
    forall|k: int| 0 <= k <= r.ts.len() ==> prefix_of((#[trigger] r.views[k]).hist, h)
}

pub open spec fn prefix_of(a: Seq<Ev>, h: Seq<Ev>) -> bool {
    a.len() <= h.len() && h.take(a.len() as int) == a
}

pub proof fn lemma_run_in(r: Run, v: SpecServer, next: bool)
    requires
        run_at(r, v, next),
    ensures
        run_in(r, v.hist),
{
    reveal(run_at);
    reveal(run_in);
    assert(r.views.len() == r.ts.len() + 1) by {
        reveal(run_fair);
    }
    assert forall|k: int| 0 <= k <= r.ts.len() implies prefix_of((#[trigger] r.views[k]).hist, v.hist) by {
        lemma_run_hist(r, k, r.ts.len() as int);
    }
}

/// The history only grows along the run: every view's is a prefix of every later one's.
pub proof fn lemma_run_hist(r: Run, m: int, n: int)
    requires
        run_fair(r),
        0 <= m <= n <= r.ts.len(),
    ensures
        r.views[n].hist.len() >= r.views[m].hist.len(),
        r.views[n].hist.take(r.views[m].hist.len() as int) == r.views[m].hist,
    decreases n - m,
{
    let (a, z) = (r.views[m].hist, r.views[n].hist);
    if m == n {
        assert(a.take(a.len() as int) =~= a);
    } else {
        lemma_run_hist(r, m, n - 1);
        lemma_run_tied(r, n - 1);
        let y = r.views[n - 1].hist;
        assert(z.take(y.len() as int).take(a.len() as int) =~= z.take(a.len() as int));
    }
}

/// E6 for the backlog and the datagrams, over the whole run.
pub proof fn theorem_fair(r: Run)
    requires
        run_fair(r),
    ensures
        backlog_served(r),
        socket_asked(r),
{
    reveal(run_fair);
    reveal(backlog_served);
    reveal(socket_asked);
    assert forall|m: int, n: int, d: ConnId, i: int|
        0 <= m <= n <= r.ts.len() && #[trigger] waits(r.views[m].backlog, d, i) && #[trigger] worked(
            r.ts.subrange(m, n),
        ) >= 2 * i + 2 implies exists|k: int| m <= k < n && (#[trigger] r.ts[k]).pumped == Some(d) by {
        let q = run_part(r, m, n);
        lemma_part(r, m, n);
        lemma_backlog_served(q, d, i);
        let k = choose|k: int| 0 <= k < q.ts.len() && (#[trigger] q.ts[k]).pumped == Some(d);
        assert(r.ts[m + k].pumped == Some(d));
    }
    assert forall|m: int, n: int|
        0 <= m <= n <= r.ts.len() && #[trigger] worked(r.ts.subrange(m, n)) + last_starved(r.ts.subrange(m, n)) >= (if r.nexts[m] { 1nat } else { 2nat }) implies exists|k: int|
        m <= k < n && ((#[trigger] r.ts[k]).src is Datagram || r.ts[k].found_none()) by {
        let q = run_part(r, m, n);
        lemma_part(r, m, n);
        lemma_socket_asked(q);
        let k = choose|k: int| 0 <= k < q.ts.len() && ((#[trigger] q.ts[k]).src is Datagram || q.ts[k].found_none());
        assert(r.ts[m + k].src is Datagram || r.ts[m + k].found_none());
    }
}

/// A server just booted looks at slot 0 first.
pub proof fn lemma_slot_new(v: SpecServer, next: bool)
    ensures
        slot_at(run_new(v, next).ts) == 0,
{
    reveal(turn_count);
}

pub proof fn lemma_turn_src(a: Seq<ConnId>, an: bool, due: bool, t: Turn, z: Seq<ConnId>, zn: bool)
    requires
        turn_fair(a, an, due, t, z, zn),
    ensures
        !(t.src is Aside),
{
    reveal(turn_fair);
}

} // verus!
