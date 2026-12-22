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

/// MC-12 and MC-13 (closed by phase-cl-httpgapsh): the retire, `Unit::Slot`'s one call that named no state of h3, changes
/// neither the requests an open connection holds nor h3: it forgets none and puts no other in its place.
pub proof fn lemma_retire_h3_rejects(q: SpecQuicServer, h3: SpecH3, held: Map<u64, SpecRequest>)
    requires
        h3 != q.h3s.h3 || held != q.h3s.held,
    ensures
        !qs_retire_step(q, with_h3(q, h3, held)),
{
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
    reveal(quic::api_spec::h3s_ensures::h3s_talked);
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
