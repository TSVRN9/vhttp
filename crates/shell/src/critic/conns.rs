//! What the relations let happen inside an open connection. The witness is any server view with an open connection that
//! meets its own invariant (`qs_inv`), so each lemma says: at any moment of any run, the statement accepts this.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_view::SpecH3;
#[cfg(verus_keep_ghost)]
use h3::message::SpecRequest;
#[cfg(verus_keep_ghost)]
use quic::aead::SpecKeyPair;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_view::SpecH3Server;
#[cfg(verus_keep_ghost)]
use quic::h3_server_api::{h3s_held_at, h3s_held_ok};
#[cfg(verus_keep_ghost)]
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]
use quic::route::{ConnId, SpecRoute, MAX_CONNS};
#[cfg(verus_keep_ghost)]
use quictls::api::{qs_inv, qs_retire_step};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
#[cfg(verus_keep_ghost)]
use tls::api_spec::SpecTls;

verus! {

/// Slot `c` of `s` is an open connection that meets its invariant.
pub open spec fn open_slot(s: SpecServer, c: ConnId) -> bool {
    &&& s.slots.contains_key(c)
    &&& s.slots.dom().finite() && s.slots.dom().len() <= MAX_CONNS
    &&& s.slots[c].q.v_conn_spec().v_phase_spec() is Open
    &&& qs_inv(s.slots[c].q)
    &&& h3s_held_ok(s.slots[c].q.h3s)
}

/// `s` with slot `c`'s connection replaced.
pub open spec fn swapped(s: SpecServer, c: ConnId, q: SpecQuicServer) -> SpecServer {
    SpecServer { slots: s.slots.insert(c, SpecSlot { q, ..s.slots[c] }), ..s }
}

/// `q` with other HTTP/3 state and other requests held, its connection the same.
pub open spec fn with_h3(q: SpecQuicServer, h3: SpecH3, held: Map<u64, SpecRequest>) -> SpecQuicServer {
    SpecQuicServer { h3s: SpecH3Server { h3, held, ..q.h3s }, ..q }
}

/// `qs_retire_step` asks for no Closed connection and frames no h3: it takes an open one to any h3 state.
proof fn lemma_retire_any_h3(q: SpecQuicServer, h3: SpecH3, held: Map<u64, SpecRequest>)
    requires
        q.v_conn_spec().v_phase_spec() is Open,
        qs_inv(q),
        h3s_held_ok(with_h3(q, h3, held).h3s),
    ensures
        qs_retire_step(q, with_h3(q, h3, held)),
{
}

proof fn lemma_slot_unit(s: SpecServer, c: ConnId, q: SpecQuicServer)
    requires
        open_slot(s, c),
        qs_retire_step(s.slots[c].q, q),
    ensures
        unit_ok(s, Unit::Slot { c }, swapped(s, c, q)),
{
    let t = swapped(s, c, q);
    assert(t.slots.dom() =~= s.slots.dom());
    assert(shell_sent(s.slots[c].q, t.slots[c].q));
    assert(shell_moved(s.slots[c].q, t.slots[c].q));
    assert(units_frame(s, t, Some(c)));
}

/// MC-12: at any moment, one `Unit::Slot` forgets every request an open connection holds: h3 is "closed" under it, the
/// connection stays open and nothing is sent. C34's `slots_held` is no guard, since a closed h3 owes nothing.
pub proof fn lemma_requests_forgotten(s: SpecServer, c: ConnId)
    requires
        open_slot(s, c),
    ensures
        ({
            let q = s.slots[c].q;
            let q2 = with_h3(q, SpecH3 { closed: true, ..q.h3s.h3 }, Map::empty());
            &&& unit_ok(s, Unit::Slot { c }, swapped(s, c, q2))
            &&& q2.v_conn_spec() == q.v_conn_spec()
            &&& forall|id: u64| !q2.h3s.held.contains_key(id)
        }),
{
    let q = s.slots[c].q;
    let h = SpecH3 { closed: true, ..q.h3s.h3 };
    reveal(h3s_held_at);
    lemma_retire_any_h3(q, h, Map::empty());
    lemma_slot_unit(s, c, with_h3(q, h, Map::empty()));
}

/// MC-13: or it replaces a request the client sent by any other: the application then answers `r`, which no client asked.
pub proof fn lemma_request_forged(s: SpecServer, c: ConnId, id: u64, r: SpecRequest)
    requires
        open_slot(s, c),
        s.slots[c].q.h3s.held.contains_key(id),
    ensures
        ({
            let q = s.slots[c].q;
            let q2 = with_h3(q, q.h3s.h3, q.h3s.held.insert(id, r));
            &&& unit_ok(s, Unit::Slot { c }, swapped(s, c, q2))
            &&& q2.h3s.held[id] == r
        }),
{
    let q = s.slots[c].q;
    let held = q.h3s.held.insert(id, r);
    reveal(h3s_held_at);
    lemma_retire_any_h3(q, q.h3s.h3, held);
    lemma_slot_unit(s, c, with_h3(q, q.h3s.h3, held));
}

/// MC-14: a stateless reset (RFC 9000 §10.3.1: the endpoint "MUST enter the draining period and not send any further
/// packets") may leave the connection open, and hand it any TLS state and any keys: the reset branch asks for
/// `qs_ensures_on_reset_candidate`, not `qs_reset_step`.
pub proof fn lemma_reset_swaps_keys(
    s: SpecServer,
    c: ConnId,
    d: Seq<u8>,
    from: Addr,
    now: u64,
    rnd: SpecRand,
    tls: SpecTls,
    keys: Seq<Option<SpecKeyPair>>,
)
    requires
        open_slot(s, c),
        route_spec(s.route, d) == SpecRoute::Reset(c),
        d.len() <= MAX_RECV,
    ensures
        ({
            let q2 = SpecQuicServer { tls, keys, ..s.slots[c].q };
            let t = swapped(s, c, q2);
            &&& unit_ok(
                s,
                Unit::Datagram { d, from, now, rnd },
                SpecServer { hist: s.hist.push(Ev::Recv { now, from, bytes: d }), ..t },
            )
            &&& q2.v_conn_spec().v_phase_spec() is Open
        }),
{
    let q = s.slots[c].q;
    let q2 = SpecQuicServer { tls, keys, ..q };
    let t = SpecServer { hist: s.hist.push(Ev::Recv { now, from, bytes: d }), ..swapped(s, c, q2) };
    assert(t.slots.dom() =~= s.slots.dom());
    assert(units_frame(s, t, Some(c)));
    let ev = Seq::<AppEvent>::empty();
    assert(quictls::api_spec::qs_ensures::qs_ensures_on_reset_candidate(
        q,
        t.slots[c].q,
        d.subrange(d.len() - 16, d.len() as int),
        now,
        Seq::empty(),
        ev,
    ));
    assert(dispatch_ok(s, d, from, now, rnd, t));
}

/// MC-15: nor is a connection's transmit unit held to anything: it may end before it starts, whatever the connection
/// owes (ACKs, handshake flight, a response), without the poll that would say so (`polled_out` is not in `unit_step`).
pub proof fn lemma_transmit_sends_nothing(s: SpecServer, c: ConnId, now: u64)
    requires
        open_slot(s, c),
    ensures
        unit_ok(s, Unit::Transmit { slot: c, now }, s),
{
    let q = s.slots[c].q;
    assert(sends_chain(s, c, now, s, seq![q, q], Seq::empty()));
    assert(s.hist.take(s.hist.len() as int) =~= s.hist);
}

} // verus!
