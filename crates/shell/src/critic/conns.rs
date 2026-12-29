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
use quic::datagram::PathId;
#[cfg(verus_keep_ghost)]
use quic::route::{ConnId, SpecRoute, MAX_CONNS};
#[cfg(verus_keep_ghost)]
use quictls::api::{qs_inv, qs_reset_step, qs_retire_step};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_kp::{kp_synced, sec_synced};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::transmit_step;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};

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

/// MC-14 (fixed but for the keys): a datagram that may be a stateless reset changes the TLS state.
pub proof fn lemma_reset_swaps_tls_rejects(s: SpecServer, c: ConnId, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, t: SpecServer)
    requires
        s.slots.contains_key(c),
        route_spec(s.route, d) == SpecRoute::Reset(c),
        t.slots[c].q.tls != s.slots[c].q.tls,
    ensures
        !dispatch_ok(s, d, from, now, rnd, t),
{
    reveal(qs_reset_step);
}

/// `q` with other keys.
pub open spec fn rekeyed(q: SpecQuicServer, o: SpecQuicServer, keys: Seq<Option<SpecKeyPair>>) -> SpecQuicServer {
    SpecQuicServer { keys, kp: kp_synced(keys, o.kp), sec: sec_synced(keys, o.sec), ..q }
}

/// The streams the client allows are told by the log, whatever the keys.
pub proof fn lemma_few_kept(r: SpecQuicServer, r2: SpecQuicServer)
    requires
        quictls::api_spec::qs_credit::few_told(r),
        r2.h3s == r.h3s && r2.tls == r.tls && r2.log == r.log,
    ensures
        quictls::api_spec::qs_credit::few_told(r2),
{
}

/// MC-14, what is left of it: any datagram that may be a stateless reset, though it is none of the client's, may leave an open
/// connection with any keys in its slots, 1-RTT ones too: `qs_h3s_only` takes them from the state after. (A key phase it does not
/// start: `key_carried`.)
pub proof fn lemma_reset_swaps_keys(
    s: SpecServer,
    c: ConnId,
    d: Seq<u8>,
    from: Addr,
    now: u64,
    rnd: SpecRand,
    t: SpecServer,
    keys: Seq<Option<SpecKeyPair>>,
)
    requires
        s.slots.contains_key(c),
        shell_route(s, d, from) == SpecRoute::Reset(c),
        dispatch_ok(s, d, from, now, rnd, t),
        rekeyed(t.slots[c].q, s.slots[c].q, keys).v_one_rtt_forgotten(),
    ensures
        dispatch_ok(s, d, from, now, rnd, swapped(t, c, rekeyed(t.slots[c].q, s.slots[c].q, keys))),
{
    let (q, r) = (s.slots[c].q, t.slots[c].q);
    let r2 = rekeyed(r, q, keys);
    let tail = d.subrange(d.len() - 16, d.len() as int);
    let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(q, tail, now, r, ev) && reset_on_path(s.slots[c], from, tail, now, r, ev);
    let path = choose|path: PathId| #[trigger] s.slots[c].addrs.contains_key(path) && s.slots[c].addrs[path] == from
        && quictls::api::qs_reset_at(q, tail, path, now, r, ev);
    assert(quictls::api_spec::qs_ensures::qs_ensures_on_reset_candidate(q, r2, tail, now, Seq::empty(), ev)) by {
        reveal(qs_reset_step);
        reveal(quictls::api_spec::qs_ensures::qs_left_kept);
    }
    assert(quictls::api_spec::qs_view::h3_on(r2) && quictls::api_spec::qs_credit::few_told(r2)) by {
        reveal(qs_reset_step);
        reveal(quictls::api_spec::qs_view::h3_on);
        lemma_few_kept(r, r2);
    }
    assert(qs_reset_step(q, tail, now, r2, ev)) by {
        reveal(qs_reset_step);
    }
    assert(quictls::api::key_carried(q, r2)) by {
        reveal(qs_reset_step);
        assert(r2.log == q.log && r2.h3s == r.h3s);
        if let Some(k) = q.kp {
            assert(k.rx.is_prefix_of(k.rx) && k.tx.is_prefix_of(k.tx));
        }
    }
    assert(quictls::api::qs_reset_at(q, tail, path, now, r2, ev)) by {
        assert(r2.h3s == r.h3s);
    }
    assert(reset_on_path(s.slots[c], from, tail, now, r2, ev));
    assert(units_frame(s, swapped(t, c, r2), Some(c)));
}

/// After a transmit call that returned no datagram no ACK is due.
proof fn lemma_dry_acks(a: SpecQuicServer, now: u64, b: SpecQuicServer)
    requires
        transmit_step(a, now, b, None, Seq::empty()),
    ensures
        b.v_conn_spec().v_acks_later(now),
{
    reveal(transmit_step);
    reveal(quictls::api_spec::qs_kp::qs_tx_kp);
}

/// MC-15 (fixed: `sends_chain` ends in a call that returned no datagram): a transmit unit that sends nothing while an ACK is due.
pub proof fn lemma_transmit_sends_nothing_rejects(s: SpecServer, c: ConnId, now: u64)
    requires
        !s.slots[c].q.v_conn_spec().v_acks_later(now),
    ensures
        !unit_ok(s, Unit::Transmit { slot: c, now }, s),
{
    if sent_ok(s, c, now, s) {
        assert forall|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| !(#[trigger] sends_chain(s, c, now, s, chain, paths)) by {
            if sends_chain(s, c, now, s, chain, paths) {
                assert(chain[1int] == s.slots[c].q);
                assert(transmit_step(chain[0], now, chain[1int], None, Seq::empty()));
                lemma_dry_acks(chain[0], now, chain[1int]);
            }
        }
    }
}

} // verus!
