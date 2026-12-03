//! `H3ServerApi`'s step relations (design §9.6, §9.10, controller's call): each composes the connection's step
//! (`conn_step_*`, pipe_step.rs) with the glue's own ensures (h3s_ensures.rs, today's `H3Server` text), with the
//! frame: what the op does not name is unchanged. Composed relations are opaque (spike S8, finding 4).
use vstd::prelude::*;

use super::conn_step::*;
use super::conn_view::SpecConn;
use super::h3s_ensures::*;
use super::h3s_view::SpecH3Server;
use super::pipe_step::*;
use crate::aead::SpecKeyPair;
use crate::datagram::{PathId, SpecOutDatagram, SpecPlain};
use crate::h3_server::{AppEvent, SendError};
use h3::message::SpecResponse;

verus! {

/// Only the connection moved: h3, the pending queue, the write history and the reset-id set are as they were. Every
/// connection call `H3ServerApi` forwards for the TLS glue (`crypto_read`, `crypto_write`, `on_peer_params`,
/// `on_handshake_complete`, `on_tls_alert`, `poll_cid_updates`, `close`) is `conn_step_<op>(old.conn, new.conn, ..)`
/// with this frame.
pub open spec fn h3s_conn_only(old: SpecH3Server, new: SpecH3Server) -> bool {
    new == (SpecH3Server { conn: new.conn, ..old })
}

/// `pump`: H3Server's ensures, and the reset-id set (9b4 D12) is not its to change.
#[verifier::opaque]
pub open spec fn h3s_step_pump(old: SpecH3Server, new: SpecH3Server, a0: Seq<AppEvent>, a1: Seq<AppEvent>) -> bool {
    &&& h3s_ensures_pump(old, new, a0, a1)
    &&& new.reset_ids == old.reset_ids
}

/// `on_datagram`: the connection's step on the packets, then `pump` from there.
pub open spec fn h3s_on_datagram_mid(
    old: SpecH3Server,
    m: SpecH3Server,
    new: SpecH3Server,
    path: PathId,
    datagram_len: usize,
    packets: Seq<SpecPlain>,
    error: Option<(u64, SpecPlain)>,
    now: u64,
    rand: Seq<u8>,
    a0: Seq<AppEvent>,
    a1: Seq<AppEvent>,
) -> bool {
    &&& conn_step_on_datagram(old.conn, m.conn, path, datagram_len, packets, error, now, rand)
    &&& h3s_conn_only(old, m)
    &&& h3s_step_pump(m, new, a0, a1)
}

#[verifier::opaque]
pub open spec fn h3s_step_on_datagram(
    old: SpecH3Server,
    new: SpecH3Server,
    path: PathId,
    datagram_len: usize,
    packets: Seq<SpecPlain>,
    error: Option<(u64, SpecPlain)>,
    now: u64,
    rand: Seq<u8>,
    a0: Seq<AppEvent>,
    a1: Seq<AppEvent>,
) -> bool {
    &&& h3s_ensures_on_datagram(old, new, path, datagram_len, packets, error, now, rand, a0, a1)
    &&& exists|m: SpecH3Server| #[trigger]
        h3s_on_datagram_mid(old, m, new, path, datagram_len, packets, error, now, rand, a0, a1)
}

/// `on_timeout`: the connection's timers, then `pump`.
#[verifier::opaque]
pub open spec fn h3s_step_on_timeout(
    old: SpecH3Server,
    new: SpecH3Server,
    now: u64,
    rand: Seq<u8>,
    a0: Seq<AppEvent>,
    a1: Seq<AppEvent>,
) -> bool {
    &&& h3s_ensures_on_timeout(old, new, now, rand, a0, a1)
    &&& exists|m: SpecH3Server| #[trigger] conn_step_on_timeout(old.conn, m.conn, now, rand) && h3s_conn_only(old, m)
        && h3s_step_pump(m, new, a0, a1)
}

/// `transmit`: the connection's `poll_transmit` (protection is `QuicServerApi`'s, under its keys); nothing else moves.
#[verifier::opaque]
pub open spec fn h3s_step_transmit(old: SpecH3Server, new: SpecH3Server, now: u64, r: Option<SpecOutDatagram>) -> bool {
    &&& conn_step_poll_transmit(old.conn, new.conn, now, r)
    &&& h3s_conn_only(old, new)
}

/// `send_response`: H3Server's ensures; the reset-id set is not its to change.
#[verifier::opaque]
pub open spec fn h3s_step_send_response(
    old: SpecH3Server,
    new: SpecH3Server,
    id: u64,
    resp: SpecResponse,
    a0: Seq<AppEvent>,
    a1: Seq<AppEvent>,
    r: Result<(), SendError>,
) -> bool {
    &&& h3s_ensures_send_response(old, new, id, resp, a0, a1, r)
    &&& new.reset_ids == old.reset_ids
}

#[verifier::opaque]
pub open spec fn h3s_step_shutdown(old: SpecH3Server, new: SpecH3Server, a0: Seq<AppEvent>, a1: Seq<AppEvent>) -> bool {
    &&& h3s_ensures_shutdown(old, new, a0, a1)
    &&& new.reset_ids == old.reset_ids
}

/// `pipeline::receive` on the connection (the first half of `QuicServerApi::receive`): only the connection moves.
#[verifier::opaque]
pub open spec fn h3s_step_receive(
    old: SpecH3Server,
    keys: Seq<Option<SpecKeyPair>>,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    rand: Seq<u8>,
    new: SpecH3Server,
) -> bool {
    &&& pipe_receive_step(old.conn, keys, d, path, now, rand, new.conn)
    &&& h3s_conn_only(old, new)
}

/// `pipeline::refeed_one_rtt` on the connection: only the connection moves.
#[verifier::opaque]
pub open spec fn h3s_step_refeed(
    old: SpecH3Server,
    keys: Seq<Option<SpecKeyPair>>,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    rand: Seq<u8>,
    new: SpecH3Server,
) -> bool {
    &&& refeed_step(old.conn, keys, d, path, now, rand, new.conn)
    &&& h3s_conn_only(old, new)
}

/// The connection's view, for callers that only name the glue's.
pub open spec fn h3s_conn(s: SpecH3Server) -> SpecConn {
    s.conn
}

} // verus!
