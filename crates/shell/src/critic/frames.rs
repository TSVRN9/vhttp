//! What a unit may change that no clause mentions, and a refusal that needs no reason. Each lemma takes a unit the
//! statement accepts and changes it into one it accepts too, so none rests on a connection chosen for the purpose.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::{initial_of, token_check, tp_for};
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::allowed_accept_err;
#[cfg(verus_keep_ghost)]
use quic::handshake::local_tp_ok;
#[allow(unused_imports)]
use quic::api_spec::p10a::Token;
#[cfg(verus_keep_ghost)]
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]
use quic::route::{ConnId, MAX_CONNS};
#[cfg(verus_keep_ghost)]
use quic::tp::TransportParams;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::{accept_keys, accepted_ok, timeout_step};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::SpecRand;

verus! {

/// MC-4 (fixed): `accepted_ok` holds of a refusal only on a ground of `allowed_accept_err`.
pub proof fn lemma_refusal_needs_no_reason_rejects(d: Seq<u8>, now: u64, r: SpecRand, tp: TransportParams, ev: Seq<AppEvent>)
    requires
        !allowed_accept_err(d, tp, accept_keys(d)),
    ensures
        !accepted_ok(d, 0, now, r, tp, None, ev),
{
    reveal(accepted_ok);
}

/// Datagram `d` brings no token of ours: a client's first Initial, say. One whose token of ours is stale is owed a
/// close (`theorem::initial_ok`; RFC 9000 §8.1.2).
pub open spec fn untokened(cfg: SpecConfig, d: Seq<u8>, from: Addr, now: u64) -> bool {
    initial_of(d) matches Some((_, _, t)) ==> token_check(cfg.retry_key, t, from.b@, now) is NotOurs
}

/// There is a ground to make no connection of `d`, which brings no token: none of its packets opens, say.
pub open spec fn refusable(cfg: SpecConfig, d: Seq<u8>, from: Addr, now: u64) -> bool {
    &&& untokened(cfg, d, from, now)
    &&& exists|tp: TransportParams| #[trigger] tp_for(tp, cfg.params, None) && local_tp_ok(tp@) && allowed_accept_err(d, tp, accept_keys(d))
}

/// Such a datagram may be refused in silence wherever the server would make a connection of it: it is not stopping and
/// owes no Retry and no close (RFC 9000 §5.2.2).
pub proof fn lemma_refused_unasked(s: SpecServer, d: Seq<u8>, from: Addr, now: u64, r: SpecRand)
    requires
        shell_route(s, d, from) is NewInitial,
        refusable(s.cfg, d, from, now),
        initial_adm(s, d, from, now) is New,
        !s.stop,
    ensures
        dispatch_ok(s, d, from, now, r, SpecServer { hist: s.hist.push(Ev::Recv { now, from, bytes: d }), ..s }),
{
    let tp = choose|tp: TransportParams| #[trigger] tp_for(tp, s.cfg.params, None) && local_tp_ok(tp@) && allowed_accept_err(d, tp, accept_keys(d));
    assert(accepted_ok(d, 0, now, rand_keyed(r, s.cfg.reset_key), tp, None, Seq::empty())) by {
        reveal(accepted_ok);
    }
    assert(token_od(s, d, from, now) is None);
    assert(accept_refused(s, d, from, now, r));
}

/// With no connection there is no load and there is room, so a datagram without a token of ours gets a connection: no
/// Retry and no refusal is owed.
pub proof fn lemma_no_load(s: SpecServer, d: Seq<u8>, from: Addr, now: u64)
    requires
        s.slots == Map::<ConnId, SpecSlot>::empty(),
        initial_of(d) is Some,
        untokened(s.cfg, d, from, now),
    ensures
        initial_adm(s, d, from, now) is New,
{
    assert(handshakes(s) =~= Set::<ConnId>::empty());
}

/// `s` with slot `c`'s memory, the size and slot `c`'s timer replaced.
pub open spec fn unwound(s: SpecServer, c: ConnId, timer: u64, mem: nat, size: nat) -> SpecServer {
    SpecServer { slots: s.slots.insert(c, SpecSlot { mem, ..s.slots[c] }), timers: s.timers.insert(c, timer), size, ..s }
}

/// The slot a timer unit ran on.
pub open spec fn timed(s: SpecServer, c: ConnId, now: u64, rnd: SpecRand, t: SpecServer) -> bool {
    &&& s.timers.contains_key(c) && s.timers[c] <= now
    &&& s.slots.contains_key(c) && t.slots.contains_key(c)
    &&& exists|ev: Seq<AppEvent>| #[trigger] timeout_step(s.slots[c].q, now, rnd.conn, t.slots[c].q, ev)
    &&& units_frame(s, t, Some(c))
    &&& t.hist == s.hist && t.route == s.route
    &&& t.slots[c].started == s.slots[c].started && t.slots[c].addrs == s.slots[c].addrs
    &&& crate::theorem::conn_fresh(s.route, rnd.conn) && t.slots[c].q.h3s.conn.v_phase_spec() is Open
        ==> quic::api_spec::conn_paths::v_short_refused(s.slots[c].q.h3s.conn, t.slots[c].q.h3s.conn, rnd.conn)
    &&& !crate::theorem::conn_fresh(s.route, rnd.conn) ==> t.slots[c].q.h3s.conn.cids.issued_g == s.slots[c].q.h3s.conn.cids.issued_g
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
        && t.route == s.route && t.slots[c].started == s.slots[c].started && t.slots[c].addrs == s.slots[c].addrs);
    assert(crate::theorem::conn_fresh(s.route, rnd.conn) && t.slots[c].q.h3s.conn.v_phase_spec() is Open
        ==> quic::api_spec::conn_paths::v_short_refused(s.slots[c].q.h3s.conn, t.slots[c].q.h3s.conn, rnd.conn));
    assert(!crate::theorem::conn_fresh(s.route, rnd.conn) ==> t.slots[c].q.h3s.conn.cids.issued_g == s.slots[c].q.h3s.conn.cids.issued_g);
    assert(u matches Unit::Timer { now: n2, rnd: r2 } && n2 == now && r2 == rnd);
    assert(unit_step(s, u, t));
    lemma_same_slots(s, t, c);
}

/// MC-5, fixed by e8812ebe: a timer or backlog unit that changes a connection's peer addresses is no unit.
pub proof fn lemma_readdress_rejects(s: SpecServer, u: Unit, c: ConnId, t: SpecServer)
    requires
        u is Timer || u is Pump,
        s.slots.contains_key(c),
        t.slots.contains_key(c),
        t.slots[c].addrs != s.slots[c].addrs,
    ensures
        !unit_ok(s, u, t),
{
}

/// MC-6, what is left of it: a timer unit may still move its slot's timer to any time and give any memory and size, so
/// the parts of the view that the wake, memory and cost clauses read are free in `server_ok`. The clock and the backlog
/// are framed since e8812ebe.
pub proof fn lemma_timer_unwinds(s: SpecServer, c: ConnId, now: u64, rnd: SpecRand, t: SpecServer, timer: u64, mem: nat, size: nat)
    requires
        timed(s, c, now, rnd, t),
    ensures
        unit_ok(s, Unit::Timer { now, rnd }, unwound(t, c, timer, mem, size)),
{
    let t2 = unwound(t, c, timer, mem, size);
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

} // verus!
