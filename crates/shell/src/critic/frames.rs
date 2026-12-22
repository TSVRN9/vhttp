//! What a unit may change that no clause mentions, and a refusal that needs no reason. Each lemma takes a unit the
//! statement accepts and changes it into one it accepts too, so none rests on a connection chosen for the purpose.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::compose::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api::route::route_empty;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::datagram::PathId;
#[cfg(verus_keep_ghost)]
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]
use quic::route::{ConnId, MAX_CONNS};
#[cfg(verus_keep_ghost)]
use quic::tp::TransportParams;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::{accepted_ok, timeout_step};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::SpecRand;

verus! {

/// MC-4: `accepted_ok` holds of a refusal of every datagram, so it is no reason to refuse one.
pub proof fn lemma_refusal_needs_no_reason(d: Seq<u8>, now: u64, r: SpecRand, tp: TransportParams)
    ensures
        accepted_ok(d, 0, now, r, tp, None, Seq::empty()),
{
    reveal(accepted_ok);
}

/// MC-4, in the datagram unit: every client Initial may be refused in silence, on a server with no connection and no
/// load (`allowed_refuse_err` false), by the main branch of `dispatch_ok` and not by `Unit::Dropped`.
pub proof fn lemma_every_initial_refused(s: SpecServer, d: Seq<u8>, from: Addr, now: u64, r: SpecRand)
    requires
        route_spec(s.route, d) is NewInitial,
        s.slots == Map::<ConnId, SpecSlot>::empty(),
    ensures
        !allowed_refuse_err(s),
        dispatch_ok(s, d, from, now, r, SpecServer { hist: s.hist.push(Ev::Recv { now, from, bytes: d }), ..s }),
{
    lemma_allowed_refuse_err_rejects(s);
    lemma_refusal_needs_no_reason(d, now, r, s.cfg.params);
}

/// `s` with slot `c`'s peer addresses replaced.
pub open spec fn readdressed(s: SpecServer, c: ConnId, a: Map<PathId, Addr>) -> SpecServer {
    SpecServer { slots: s.slots.insert(c, SpecSlot { addrs: a, ..s.slots[c] }), ..s }
}

/// `s` with the clock, the ring, the size and slot `c`'s timer and memory replaced.
pub open spec fn unwound(s: SpecServer, c: ConnId, last_now: u64, ring: Seq<ConnId>, timer: u64, mem: nat, size: nat) -> SpecServer {
    SpecServer {
        slots: s.slots.insert(c, SpecSlot { mem, ..s.slots[c] }),
        timers: s.timers.insert(c, timer),
        backlog: ring,
        last_now,
        size,
        ..s
    }
}

/// The slot a timer unit ran on.
pub open spec fn timed(s: SpecServer, c: ConnId, now: u64, rnd: SpecRand, t: SpecServer) -> bool {
    &&& s.timers.contains_key(c) && s.timers[c] <= now
    &&& s.slots.contains_key(c) && t.slots.contains_key(c)
    &&& exists|ev: Seq<AppEvent>| #[trigger] timeout_step(s.slots[c].q, now, rnd.conn, t.slots[c].q, ev)
    &&& units_frame(s, t, Some(c))
    &&& t.hist == s.hist && t.route == s.route
    &&& t.slots[c].started == s.slots[c].started
    &&& s.slots.dom().finite() && t.slots.dom().len() <= MAX_CONNS
}

/// `timed` is the timer unit's clause.
proof fn lemma_timed_unit(s: SpecServer, c: ConnId, now: u64, rnd: SpecRand, t: SpecServer)
    requires
        timed(s, c, now, rnd, t),
    ensures
        unit_ok(s, Unit::Timer { now, rnd }, t),
{
    let u = Unit::Timer { now, rnd };
    let ev = choose|ev: Seq<AppEvent>| #[trigger] timeout_step(s.slots[c].q, now, rnd.conn, t.slots[c].q, ev);
    assert(s.timers.contains_key(c) && s.timers[c] <= now && s.slots.contains_key(c) && t.slots.contains_key(c)
        && timeout_step(s.slots[c].q, now, rnd.conn, t.slots[c].q, ev) && units_frame(s, t, Some(c)) && t.hist == s.hist
        && t.route == s.route && t.slots[c].started == s.slots[c].started);
    assert(u matches Unit::Timer { now: n2, rnd: r2 } && n2 == now && r2 == rnd);
    assert(unit_step(s, u, t));
    lemma_same_slots(s, t, c);
}

/// MC-5: a timer unit may give its connection any peer addresses at all, so the transmit after it sends to hosts no
/// datagram ever came from (RFC 9000 §8, §9: an endpoint sends only to an address its peer used).
pub proof fn lemma_timer_readdresses(s: SpecServer, c: ConnId, now: u64, rnd: SpecRand, t: SpecServer, a: Map<PathId, Addr>)
    requires
        timed(s, c, now, rnd, t),
    ensures
        unit_ok(s, Unit::Timer { now, rnd }, t),
        unit_ok(s, Unit::Timer { now, rnd }, readdressed(t, c, a)),
        readdressed(t, c, a).slots[c].addrs == a,
{
    let t2 = readdressed(t, c, a);
    let ev = choose|ev: Seq<AppEvent>| #[trigger] timeout_step(s.slots[c].q, now, rnd.conn, t.slots[c].q, ev);
    assert(t2.slots.dom() =~= t.slots.dom());
    lemma_timed_unit(s, c, now, rnd, t);
    assert(timeout_step(s.slots[c].q, now, rnd.conn, t2.slots[c].q, ev));
    assert(timed(s, c, now, rnd, t2));
    lemma_timed_unit(s, c, now, rnd, t2);
}

/// MC-6: the same unit may set the server's clock back, empty the backlog ring, move the slot's timer to any time and
/// give any memory and size: the view's parts that the wake, memory and cost clauses read are free in `server_ok`.
pub proof fn lemma_timer_unwinds(
    s: SpecServer,
    c: ConnId,
    now: u64,
    rnd: SpecRand,
    t: SpecServer,
    last_now: u64,
    ring: Seq<ConnId>,
    timer: u64,
    mem: nat,
    size: nat,
)
    requires
        timed(s, c, now, rnd, t),
    ensures
        unit_ok(s, Unit::Timer { now, rnd }, unwound(t, c, last_now, ring, timer, mem, size)),
{
    let t2 = unwound(t, c, last_now, ring, timer, mem, size);
    let ev = choose|ev: Seq<AppEvent>| #[trigger] timeout_step(s.slots[c].q, now, rnd.conn, t.slots[c].q, ev);
    assert(t2.slots.dom() =~= t.slots.dom());
    assert(timeout_step(s.slots[c].q, now, rnd.conn, t2.slots[c].q, ev));
    assert(timed(s, c, now, rnd, t2));
    lemma_timed_unit(s, c, now, rnd, t2);
}

/// A timer unit creates no slot.
proof fn lemma_same_slots(s: SpecServer, t: SpecServer, c: ConnId)
    requires
        s.slots.contains_key(c),
        units_frame(s, t, Some(c)),
    ensures
        forall|d: ConnId| #[trigger] t.slots.contains_key(d) ==> s.slots.contains_key(d),
{
}

/// MC-6 with no connection at all: the clock reads 1000, a stray datagram is dropped, the clock reads 5 and that is the
/// server's time again. `observe_ok` makes each read monotone against `last_now`, but only a clock read keeps `last_now`.
pub proof fn lemma_clock_runs_back(cfg: SpecConfig, from: Addr)
    ensures
        server_ok(
            seq![
                Ev::Start { cfg },
                Ev::Clock { read: 1000, now: 1000, slept: None },
                Ev::Recv { now: 1000, from, bytes: Seq::empty() },
                Ev::Clock { read: 5, now: 5, slept: None },
            ],
            cfg,
        ),
{
    let h1 = seq![Ev::Start { cfg }];
    let e1 = Ev::Clock { read: 1000, now: 1000, slept: None };
    let e2 = Ev::Recv { now: 1000, from, bytes: Seq::<u8>::empty() };
    let e3 = Ev::Clock { read: 5, now: 5, slept: None };
    let s0 = super::silent::idle(h1, cfg, route_empty());
    let s1 = SpecServer { hist: h1.push(e1), last_now: 1000, ..s0 };
    let s2 = SpecServer { hist: s1.hist.push(e2), last_now: 0, ..s1 };
    let s3 = SpecServer { hist: s2.hist.push(e3), last_now: 5, ..s2 };
    let rnd = SpecRand { conn: Seq::empty(), refeed: Seq::empty(), complete: Seq::empty(), tls: Seq::empty() };
    assert(s0.slots.dom() =~= Set::<ConnId>::empty());
    assert(super::silent::clock_after(h1) == 0) by {
        reveal_with_fuel(super::silent::clock_after, 2);
    }
    lemma_boot_run(cfg, s0);
    reveal(explained);
    let run = seq![s0];
    let units = Seq::<Unit>::empty();
    assert(explained(s0, run, units));
    lemma_unit_preserves_observe(s0, run, units, e1, s1);
    let (run1, units1) = (run.push(s1), units.push(Unit::Observe { e: e1 }));
    lemma_unit_preserves_datagram(s1, run1, units1, Seq::empty(), from, 1000, rnd, s2);
    let u = Unit::Datagram { d: Seq::empty(), from, now: 1000, rnd };
    let (run2, units2) = (run1.push(s2), units1.push(u));
    lemma_unit_preserves_observe(s2, run2, units2, e3, s3);
    lemma_explained_server_ok(s3, run2.push(s3), units2.push(Unit::Observe { e: e3 }));
    assert(s3.hist =~= seq![Ev::Start { cfg }, e1, e2, e3]);
}

} // verus!
