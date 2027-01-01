//! T4 over the run (`closes_ok`, a conjunct of `server_ok`): a connection that has ended keeps the close it recorded,
//! every datagram the server sends for it afterwards is that close and nothing else, at the highest key level it holds,
//! and a datagram with a packet in error, or with CRYPTO bytes TLS refuses, ends the connection it reaches with that
//! error's code. An HTTP/3 or QPACK connection error in any unit that runs h3 ends the connection with an application
//! close carrying its code (`unit_h3_closes`). And no connection is closed but for a reason closed_why.rs names
//! (`closes_said`). Each clause follows
//! from the run alone (`lemma_closes`): it is the connection's own theorem (quictls closing.rs) at each unit.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // spec fns and proof fns: erased in a plain build
use crate::closed_why::{closes_said, lemma_closes_said};
#[allow(unused_imports)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::conn::conn_close_kept;
#[allow(unused_imports)]
use quic::datagram::PathId;
#[allow(unused_imports)]
use quic::h3_server_api::SendError;
#[allow(unused_imports)]
use quic::h3s_event::AppEvent;
#[allow(unused_imports)]
use quic::payload::PacketKind;
#[allow(unused_imports)]
use quic::route::{CidUpdate, ConnId};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api::{qs_poll_cids_step, qs_reset_step, qs_retire_step};
#[allow(unused_imports)]
use quictls::api_spec::qs_step::*;
#[allow(unused_imports)]
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
#[cfg(verus_keep_ghost)]  // spec fns and proof fns: erased in a plain build
use quictls::closing::{
    accept_error_ok, close_dgram_ok, close_sent, has_ended, lemma_accept_error, lemma_close_dgram, lemma_close_kept, lemma_pump_error,
    lemma_receive_error, pump_error_ok, receive_error_ok,
};
#[cfg(verus_keep_ghost)]  // spec fns and proof fns: erased in a plain build
use quictls::{api_spec::qs_kp::qs_updated, closing_why::lemma_transmit_why};
#[allow(unused_imports)]
use quic::{codes::AEAD_LIMIT_REACHED, codes::INTERNAL_ERROR, datagram::SpecOutDatagram};
#[cfg(verus_keep_ghost)]
use quic::conn::conn_table_stuck;
#[cfg(verus_keep_ghost)]  // spec fns and proof fns: erased in a plain build
use quictls::closing_h3::{
    h3_accept_ok, h3_backlog_ok, h3_receive_ok, h3_reset_ok, h3_timeout_ok, lemma_accept_h3_closes,
    lemma_backlog_h3_closes, lemma_receive_h3_closes, lemma_reset_h3_closes, lemma_timeout_h3_closes,
};
#[cfg(verus_keep_ghost)]  // spec fns and proof fns: erased in a plain build
use quic::api_spec::{conn_api::route_spec, p10a::tp_for};
#[allow(unused_imports)]
use quic::route::SpecRoute;
#[cfg(verus_keep_ghost)]  // spec fns and proof fns: erased in a plain build
use quictls::closing_tls::{
    accept_tls_ok, lemma_accept_tls_closes, lemma_pump_tls_closes, lemma_receive_tls_closes, pump_tls_ok, receive_tls_ok,
};

verus! {

/// Record `n0 + j` of the history is a datagram sent at `now` from the state `q`, and it is the close `x`.
pub open spec fn close_at(h: Seq<Ev>, n0: int, j: int, q: SpecQuicServer, now: u64, x: (bool, u64, Seq<u8>)) -> bool {
    h[n0 + j] matches Ev::Sent { bytes, .. } && close_sent(q, now, x, bytes)
}

/// A transmit unit on a slot whose connection had ended with the close `x`: every datagram it sent is `x`.
pub open spec fn only_close_sent(old: SpecServer, slot: ConnId, now: u64, new: SpecServer, x: (bool, u64, Seq<u8>)) -> bool {
    exists|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, slot, now, new, chain, paths)
        && forall|j: int| 0 <= j < paths.len() ==> #[trigger] close_at(new.hist, old.hist.len() as int, j, chain[j], now, x)
}

/// Send `j` of a transmit unit closed the connection, from `q` to `q2`, with the close `a`: the datagram it sent is that
/// close.
pub open spec fn closed_by(h: Seq<Ev>, n0: int, j: int, q: SpecQuicServer, now: u64, q2: SpecQuicServer, a: (bool, u64, Seq<u8>)) -> bool {
    has_ended(q2, a) && (h[n0 + j] matches Ev::Sent { bytes, .. } && exists|l: SpecOutDatagram| #[trigger] close_dgram_ok(
        qs_updated(q, now, true), l, a, bytes))
}

/// A send closes the connection for the AEAD's limits (RFC 9001 §6.6), or, its table of packets sent full
/// (`conn_table_stuck`), as an error of ours that leaves it unable to continue: "INTERNAL_ERROR (0x01): The endpoint
/// encountered an internal error and cannot continue with the connection" (RFC 9000 §20.1).
pub open spec fn closing_sent(h: Seq<Ev>, n0: int, j: int, q: SpecQuicServer, now: u64, q2: SpecQuicServer) -> bool {
    closed_by(h, n0, j, q, now, q2, (false, AEAD_LIMIT_REACHED, Seq::<u8>::empty())) || conn_table_stuck(q.h3s.conn)
        && closed_by(h, n0, j, q, now, q2, (false, INTERNAL_ERROR, Seq::<u8>::empty()))
}

/// The near case is refused: with its table not full, a send closes for the AEAD's limits only.
pub proof fn lemma_closing_sent_narrow_rejects(h: Seq<Ev>, n0: int, j: int, q: SpecQuicServer, now: u64, q2: SpecQuicServer)
    requires
        closing_sent(h, n0, j, q, now, q2),
        !conn_table_stuck(q.h3s.conn),
    ensures
        q2.v_conn_spec().v_close_spec() == Some((false, AEAD_LIMIT_REACHED, Seq::<u8>::empty())),
{
}

/// A transmit unit, its connection open or ended when it began: from the send that closed it on, every datagram is the
/// close it has recorded.
pub open spec fn sends_close(old: SpecServer, slot: ConnId, now: u64, new: SpecServer) -> bool {
    exists|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, slot, now, new, chain, paths) && {
        &&& forall|j: int, x: (bool, u64, Seq<u8>)| 0 <= j < paths.len() && #[trigger] has_ended(chain[j], x) ==> close_at(
            new.hist, old.hist.len() as int, j, chain[j], now, x)
        &&& forall|j: int| 0 <= j < paths.len() && chain[j].v_conn_spec().v_phase_spec() is Open
            && chain[j + 1].v_conn_spec().v_phase_spec() is Closing ==> #[trigger] closing_sent(
            new.hist, old.hist.len() as int, j, chain[j], now, chain[j + 1])
    }
}

/// The datagram `d` delivered to the open connection of slot `c`: a packet of it in error ended the connection
/// (`receive_error_ok`).
pub open spec fn error_ended(old: SpecServer, c: ConnId, d: Seq<u8>, from: Addr, now: u64, new: SpecServer) -> bool {
    old.slots[c].q.v_conn_spec().v_phase_spec() is Open ==> exists|path: PathId| #[trigger] receive_error_ok(
        old.slots[c].q,
        d,
        path,
        now,
        new.slots[c].q,
    ) && path_of(old.slots[c], from, path, new.slots[c])
}

/// The datagram `d` delivered to the open connection of slot `c`: what TLS refused of its CRYPTO bytes ended the
/// connection with the alert's code, or RFC 9001 §4.1.3's or RFC 9000 §7.4's (`receive_tls_ok`).
pub open spec fn tls_error_ended(old: SpecServer, c: ConnId, d: Seq<u8>, now: u64, rnd: SpecRand, new: SpecServer) -> bool {
    exists|path: PathId| #[trigger] receive_tls_ok(old.slots[c].q, d, path, now, rnd, new.slots[c].q)
}

/// The datagram `d` that opened the connection `q`, on the transport parameters the server gave it (`tp_for`: after a Retry
/// they name the original DCID): what TLS refused of its CRYPTO bytes ended it (`accept_tls_ok`).
pub open spec fn accepted_tls_ended(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, q: SpecQuicServer) -> bool {
    exists|tp: quic::tp::TransportParams| tp_for(tp, old.cfg.params, token_od(old, d, from, now)) && #[trigger] accept_tls_ok(
        d, 0, now, rand_keyed(rnd, old.cfg.reset_key), tp, q)
}

/// And a packet of it in error, or a frame that breaks a rule, ended it (`accept_error_ok`).
pub open spec fn accepted_error_ended(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, q: SpecQuicServer) -> bool {
    exists|tp: quic::tp::TransportParams| tp_for(tp, old.cfg.params, token_od(old, d, from, now)) && #[trigger] accept_error_ok(
        d, 0, now, rand_keyed(rnd, old.cfg.reset_key), tp, q)
}

/// The datagram `d` delivered to slot `c`: a connection error h3 reported on what it carried closed the connection
/// with that code (`h3_receive_ok`).
pub open spec fn h3_error_ended(old: SpecServer, c: ConnId, d: Seq<u8>, from: Addr, now: u64, new: SpecServer) -> bool {
    exists|path: PathId| #[trigger] h3_receive_ok(old.slots[c].q, d, path, now, new.slots[c].q) && path_of(
        old.slots[c],
        from,
        path,
        new.slots[c],
    )
}

/// The datagram `d` delivered to a connection.
pub open spec fn delivered_closes(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer) -> bool {
    forall|c: ConnId| #[trigger] delivered(old, c, d, from, now, rnd, new) ==> error_ended(old, c, d, from, now, new)
        && tls_error_ended(old, c, d, now, rnd, new) && h3_error_ended(old, c, d, from, now, new)
}

/// The datagram `d` that opened a connection.
pub open spec fn accepted_closes(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer) -> bool {
    forall|c: ConnId| #[trigger] new.slots.contains_key(c) && !old.slots.contains_key(c) ==> accepted_error_ended(
        old, d, from, now, rnd, new.slots[c].q) && accepted_tls_ended(old, d, from, now, rnd, new.slots[c].q) && h3_accept_ok(
        d, 0, now, new.slots[c].q)
}

/// The datagram `d`, a Stateless Reset candidate.
pub open spec fn candidate_closes(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, new: SpecServer) -> bool {
    forall|c: ConnId| shell_route(old, d, from) == SpecRoute::Reset(c) && #[trigger] old.slots.contains_key(c)
        ==> h3_reset_ok(old.slots[c].q, d.subrange(d.len() - 16, d.len() as int), now, new.slots[c].q)
}

/// T4's half for the datagram `d`: what in it broke a rule ended the connection it reached, or opened, with that code.
pub open spec fn datagram_closes(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer) -> bool {
    &&& delivered_closes(old, d, from, now, rnd, new)
    &&& accepted_closes(old, d, from, now, rnd, new)
    &&& candidate_closes(old, d, from, now, new)
}

/// T4's half for RFC 9114 and RFC 9204: every other call that runs h3's pump, in whichever unit makes it.
pub open spec fn unit_h3_closes(old: SpecServer, u: Unit, new: SpecServer) -> bool {
    match u {
        Unit::Timer { now, rnd } => forall|c: ConnId, ev: Seq<AppEvent>|
            old.slots.contains_key(c) && new.slots.contains_key(c) && #[trigger] timeout_step(
                old.slots[c].q, now, rnd.conn, new.slots[c].q, ev) ==> h3_timeout_ok(old.slots[c].q, now, new.slots[c].q),
        Unit::Pump { now, rnd } => forall|c: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
            old.slots.contains_key(c) && new.slots.contains_key(c) && #[trigger] pump_step(
                old.slots[c].q, now, rnd, new.slots[c].q, ev, prog) ==> h3_backlog_ok(old.slots[c].q, now, new.slots[c].q),
        _ => true,
    }
}

/// One unit's half of T4.
pub open spec fn unit_closes(old: SpecServer, u: Unit, new: SpecServer) -> bool {
    &&& u matches Unit::Transmit { slot, now } ==> forall|x: (bool, u64, Seq<u8>)| #[trigger] has_ended(
        old.slots[slot].q,
        x,
    ) ==> only_close_sent(old, slot, now, new, x)
    &&& u matches Unit::Transmit { slot, now } ==> sends_close(old, slot, now, new)
    &&& u matches Unit::Datagram { d, from, now, rnd } ==> datagram_closes(old, d, from, now, rnd, new)
    // a datagram stashed until TLS completed
    &&& u matches Unit::Pump { now, rnd } ==> forall|c: ConnId| #[trigger] old.slots.contains_key(c) && new.slots.contains_key(c)
        ==> pump_error_ok(old.slots[c].q, now, new.slots[c].q) && pump_tls_ok(old.slots[c].q, now, new.slots[c].q)
    &&& unit_h3_closes(old, u, new)
}

/// The recorded close is kept over one unit, for a slot held before and after it.
pub open spec fn close_kept(old: SpecServer, new: SpecServer, c: ConnId) -> bool {
    old.slots.contains_key(c) && new.slots.contains_key(c) ==> conn_close_kept(
        old.slots[c].q.v_conn_spec(),
        new.slots[c].q.v_conn_spec(),
    )
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.1
//# An endpoint
//# in the closing state sends a packet containing a CONNECTION_CLOSE
//# frame in response to any incoming packet that it attributes to the
//# connection.
/// No unit unwrites what TLS wrote: keys that have shown stay shown.
pub open spec fn shown_kept(old: SpecServer, new: SpecServer, c: ConnId) -> bool {
    old.slots.contains_key(c) && new.slots.contains_key(c) && quic::conn::keys_shown(old.slots[c].q.h3s.conn)
        ==> quic::conn::keys_shown(new.slots[c].q.h3s.conn)
}

/// T4 over the run: for every slot and unit, the close recorded is kept and (in a transmit) is all that is sent; a
/// packet in error ends its connection.
#[verifier::opaque]
pub open spec fn closes_ok(run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    &&& forall|i: int, c: ConnId| 0 <= i < units.len() ==> #[trigger] close_kept(run[i], run[i + 1], c)
    &&& forall|i: int, c: ConnId| 0 <= i < units.len() ==> #[trigger] shown_kept(run[i], run[i + 1], c)
    &&& forall|i: int| 0 <= i < units.len() ==> unit_closes(run[i], #[trigger] units[i], run[i + 1])
    // and it closes for no other reason (D1)
    &&& forall|i: int| 0 <= i < units.len() ==> closes_said(run[i], #[trigger] units[i], run[i + 1])
}

/// Every step of the shell's on a connection keeps the close it recorded.
pub proof fn lemma_moved_close(names: Seq<Seq<u8>>, a: SpecQuicServer, b: SpecQuicServer)
    requires
        conn_moved(names, a, b),
    ensures
        conn_close_kept(a.v_conn_spec(), b.v_conn_spec()),
        quic::conn::keys_shown(a.h3s.conn) ==> quic::conn::keys_shown(b.h3s.conn),
{
    lemma_close_kept(a, b);
}

/// The states before each send of a transmit unit on an ended connection have the same close recorded.
proof fn lemma_chain_ended(
    old: SpecServer,
    slot: ConnId,
    now: u64,
    new: SpecServer,
    chain: Seq<SpecQuicServer>,
    paths: Seq<PathId>,
    j: int,
    x: (bool, u64, Seq<u8>),
)
    requires
        sends_chain(old, slot, now, new, chain, paths),
        has_ended(old.slots[slot].q, x),
        0 <= j <= paths.len(),
    ensures
        has_ended(chain[j], x),
    decreases j,
{
    if j > 0 {
        lemma_chain_ended(old, slot, now, new, chain, paths, j - 1, x);
        assert(sent_at(new.hist, old.hist.len() as int, old.slots[slot], now, paths, chain, j - 1));
        lemma_close_kept(chain[j - 1], chain[j]);
    }
}

proof fn lemma_transmit_closes(old: SpecServer, slot: ConnId, now: u64, new: SpecServer, x: (bool, u64, Seq<u8>))
    requires
        sent_ok(old, slot, now, new),
        has_ended(old.slots[slot].q, x),
    ensures
        only_close_sent(old, slot, now, new, x),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger]
        sends_chain(old, slot, now, new, chain, paths);
    let n0 = old.hist.len() as int;
    assert forall|j: int| 0 <= j < paths.len() implies #[trigger] close_at(new.hist, n0, j, chain[j], now, x) by {
        lemma_chain_ended(old, slot, now, new, chain, paths, j, x);
        assert(sent_at(new.hist, n0, old.slots[slot], now, paths, chain, j));
        let bytes = new.hist[n0 + j]->Sent_bytes;
        lemma_close_dgram(chain[j], now, chain[j + 1], Some(paths[j]), bytes);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_sends_close(old: SpecServer, slot: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, slot, now, new),
    ensures
        sends_close(old, slot, now, new),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger]
        sends_chain(old, slot, now, new, chain, paths);
    let n0 = old.hist.len() as int;
    assert forall|j: int, x: (bool, u64, Seq<u8>)| 0 <= j < paths.len() && #[trigger] has_ended(chain[j], x) implies close_at(
        new.hist, n0, j, chain[j], now, x) by {
        assert(sent_at(new.hist, n0, old.slots[slot], now, paths, chain, j));
        lemma_close_dgram(chain[j], now, chain[j + 1], Some(paths[j]), new.hist[n0 + j]->Sent_bytes);
    }
    assert forall|j: int| 0 <= j < paths.len() && chain[j].v_conn_spec().v_phase_spec() is Open
        && chain[j + 1].v_conn_spec().v_phase_spec() is Closing implies #[trigger] closing_sent(
        new.hist, n0, j, chain[j], now, chain[j + 1]) by {
        assert(sent_at(new.hist, n0, old.slots[slot], now, paths, chain, j));
        let bytes = new.hist[n0 + j]->Sent_bytes;
        lemma_transmit_why(chain[j], now, chain[j + 1], Some(paths[j]), bytes);
        lemma_close_dgram(chain[j], now, chain[j + 1], Some(paths[j]), bytes);
    }
}

/// A datagram delivered to a connection.
#[verifier::spinoff_prover]
proof fn lemma_delivered_closes(old: SpecServer, c: ConnId, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer)
    requires
        delivered(old, c, d, from, now, rnd, new),
    ensures
        error_ended(old, c, d, from, now, new),
        tls_error_ended(old, c, d, now, rnd, new),
        h3_error_ended(old, c, d, from, now, new),
{
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
        path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(a, d, path, now, rnd, b, ev);
    lemma_receive_h3_closes(a, d, path, now, rnd, b, ev);
    lemma_receive_tls_closes(a, d, path, now, rnd, b, ev);
    if a.v_conn_spec().v_phase_spec() is Open {
        lemma_receive_error(a, d, path, now, rnd, b, ev);
    }
}

/// The datagram that opened connection `c`.
#[verifier::spinoff_prover]
proof fn lemma_accepted_closes(old: SpecServer, c: ConnId, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
        new.slots.contains_key(c),
        !old.slots.contains_key(c),
    ensures
        accepted_error_ended(old, d, from, now, rnd, new.slots[c].q),
        accepted_tls_ended(old, d, from, now, rnd, new.slots[c].q),
        h3_accept_ok(d, 0, now, new.slots[c].q),
{
    assert(accepted(old, d, from, now, rnd, new));
    let (k, tp, ev) = choose|k: ConnId, tp: quic::tp::TransportParams, ev: Seq<AppEvent>|
        new.slots.contains_key(k) && !old.slots.contains_key(k) && tp_for(tp, old.cfg.params, token_od(old, d, from, now))
            && #[trigger] accepted_ok(d, 0, now, rand_keyed(rnd, old.cfg.reset_key), tp, Some(new.slots[k].q), ev) && units_frame(old, new, Some(k));
    assert(c == k);
    let q = new.slots[c].q;
    let r = rand_keyed(rnd, old.cfg.reset_key);
    lemma_accept_h3_closes(d, 0, now, r, tp, q, ev);
    lemma_accept_tls_closes(d, 0, now, r, tp, q, ev);
    lemma_accept_error(d, 0, now, r, tp, q, ev);
}

/// A Stateless Reset candidate.
proof fn lemma_candidate_closes(old: SpecServer, c: ConnId, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
        shell_route(old, d, from) == SpecRoute::Reset(c),
        old.slots.contains_key(c),
    ensures
        h3_reset_ok(old.slots[c].q, d.subrange(d.len() - 16, d.len() as int), now, new.slots[c].q),
{
    let tail = d.subrange(d.len() - 16, d.len() as int);
    let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(old.slots[c].q, tail, now, new.slots[c].q, ev);
    lemma_reset_h3_closes(old.slots[c].q, tail, now, new.slots[c].q, ev);
}

proof fn lemma_delivered_all(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer)
    ensures
        delivered_closes(old, d, from, now, rnd, new),
{
    assert forall|c: ConnId| #[trigger] delivered(old, c, d, from, now, rnd, new) implies error_ended(
        old, c, d, from, now, new) && tls_error_ended(old, c, d, now, rnd, new) && h3_error_ended(
        old, c, d, from, now, new) by {
        lemma_delivered_closes(old, c, d, from, now, rnd, new);
    }
}

proof fn lemma_accepted_all(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
    ensures
        accepted_closes(old, d, from, now, rnd, new),
{
    hide(dispatch_ok);
    assert forall|c: ConnId| #[trigger] new.slots.contains_key(c) && !old.slots.contains_key(c)
        implies accepted_error_ended(old, d, from, now, rnd, new.slots[c].q) && accepted_tls_ended(old, d, from, now, rnd, new.slots[c].q)
        && h3_accept_ok(d, 0, now, new.slots[c].q) by {
        lemma_accepted_closes(old, c, d, from, now, rnd, new);
    }
}

proof fn lemma_candidate_all(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
    ensures
        candidate_closes(old, d, from, now, new),
{
    hide(dispatch_ok);
    assert forall|c: ConnId| shell_route(old, d, from) == SpecRoute::Reset(c) && #[trigger] old.slots.contains_key(c)
        implies h3_reset_ok(old.slots[c].q, d.subrange(d.len() - 16, d.len() as int), now, new.slots[c].q) by {
        lemma_candidate_closes(old, c, d, from, now, rnd, new);
    }
}

/// A datagram, whatever it reached (its three parts apart: together their quantifiers over the slots ran out of rlimit).
proof fn lemma_datagram_closes(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
    ensures
        datagram_closes(old, d, from, now, rnd, new),
{
    lemma_delivered_all(old, d, from, now, rnd, new);
    lemma_accepted_all(old, d, from, now, rnd, new);
    lemma_candidate_all(old, d, from, now, rnd, new);
}

/// The timer.
proof fn lemma_timer_closes(old: SpecServer, now: u64, rnd: SpecRand, new: SpecServer)
    ensures
        unit_closes(old, Unit::Timer { now, rnd }, new),
{
    assert forall|c: ConnId, ev: Seq<AppEvent>|
        old.slots.contains_key(c) && new.slots.contains_key(c) && #[trigger] timeout_step(
            old.slots[c].q, now, rnd.conn, new.slots[c].q, ev) implies h3_timeout_ok(
        old.slots[c].q, now, new.slots[c].q) by {
        lemma_timeout_h3_closes(old.slots[c].q, now, rnd.conn, new.slots[c].q, ev);
    }
}

/// The backlog pump.
#[verifier::spinoff_prover]
proof fn lemma_backlog_closes(old: SpecServer, now: u64, rnd: SpecRand, new: SpecServer)
    ensures
        unit_closes(old, Unit::Pump { now, rnd }, new),
{
    assert forall|c: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
        old.slots.contains_key(c) && new.slots.contains_key(c) && #[trigger] pump_step(
            old.slots[c].q, now, rnd, new.slots[c].q, ev, prog) implies h3_backlog_ok(
        old.slots[c].q, now, new.slots[c].q) by {
        lemma_backlog_h3_closes(old.slots[c].q, now, rnd, new.slots[c].q, ev, prog);
    }
    assert forall|c: ConnId| #[trigger] old.slots.contains_key(c) && new.slots.contains_key(c)
        implies pump_error_ok(old.slots[c].q, now, new.slots[c].q) && pump_tls_ok(old.slots[c].q, now, new.slots[c].q) by {
        lemma_pump_tls_closes(old.slots[c].q, now, new.slots[c].q);
        lemma_pump_error(old.slots[c].q, now, new.slots[c].q);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_unit_closes(old: SpecServer, u: Unit, new: SpecServer)
    requires
        unit_ok(old, u, new),
    ensures
        unit_closes(old, u, new),
{
    match u {
        Unit::Transmit { slot, now } => {
            assert forall|x: (bool, u64, Seq<u8>)| #[trigger] has_ended(old.slots[slot].q, x) implies only_close_sent(
                old, slot, now, new, x) by {
                lemma_transmit_closes(old, slot, now, new, x);
            }
            lemma_sends_close(old, slot, now, new);
        },
        Unit::Datagram { d, from, now, rnd } => lemma_datagram_closes(old, d, from, now, rnd, new),
        Unit::Timer { now, rnd } => lemma_timer_closes(old, now, rnd, new),
        Unit::Pump { now, rnd } => lemma_backlog_closes(old, now, rnd, new),
        _ => {},
    }
}

/// T4's clause holds of every run whose units meet their relations.
pub proof fn lemma_closes(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        run_ok(h, cfg, run, units),
        forall|c: ConnId| #[trigger] conn_ok(run, c),
    ensures
        closes_ok(run, units),
{
    reveal(closes_ok);
    assert forall|i: int, c: ConnId| 0 <= i < units.len() implies #[trigger] close_kept(run[i], run[i + 1], c) by {
        assert(conn_ok(run, c));
        reveal(conn_ok);
        if run[i].slots.contains_key(c) && run[i + 1].slots.contains_key(c) {
            lemma_moved_close(cert_names(run[i].cfg), run[i].slots[c].q, run[i + 1].slots[c].q);
        }
    }
    assert forall|i: int, c: ConnId| 0 <= i < units.len() implies #[trigger] shown_kept(run[i], run[i + 1], c) by {
        assert(conn_ok(run, c));
        reveal(conn_ok);
        if run[i].slots.contains_key(c) && run[i + 1].slots.contains_key(c) {
            lemma_moved_close(cert_names(run[i].cfg), run[i].slots[c].q, run[i + 1].slots[c].q);
        }
    }
    assert forall|i: int| 0 <= i < units.len() implies unit_closes(run[i], #[trigger] units[i], run[i + 1]) by {
        assert(unit_ok(run[i], units[i], run[i + 1]));
        lemma_unit_closes(run[i], units[i], run[i + 1]);
    }
    assert forall|i: int| 0 <= i < units.len() implies closes_said(run[i], #[trigger] units[i], run[i + 1]) by {
        assert(unit_ok(run[i], units[i], run[i + 1]));
        lemma_closes_said(run[i], units[i], run[i + 1]);
    }
}

} // verus!
