//! H34F-R7, from the client's side (RCA 2026-12-07-h3s-contract-gaps §4): `ConnApi`'s relations alone, with no
//! `Connection` in sight, keep a connection whose streams have ended ended. `H3ServerG` holds the streams' last state
//! once they end (`es`) and relies on no later op bringing streams back (RFC 9000 §10). Each lemma takes one op's
//! relation as `ConnApi` ensures it, so a relation too weak for that fails here, before any glue is written. The
//! glue's start (`accept` fresh) and the streams that appear (nothing released) are stated here the same way.
use vstd::prelude::*;

use super::conn_step::*;
use super::conn_view::*;
#[allow(unused_imports)]
use super::conn_vocab::*;
use super::conn_vocab::unfold::{lemma_unfold_v_dead_view, lemma_unfold_v_events_spec, lemma_unfold_v_phase_spec, lemma_unfold_v_streams_view};
#[allow(unused_imports)]
use crate::conn::{conn_no_revival, conn_peer_step, conn_peer_step_by, streams_fresh, write_fin};
use crate::streams::{ev_pushed, peer_limits_kept, peer_step, peer_step_by, Streams};
#[allow(unused_imports)]
use crate::route::CidUpdate;
#[allow(unused_imports)]
use crate::datagram::{PathId, SpecOutDatagram, SpecPlain};
#[allow(unused_imports)]
use crate::payload::PacketKind;
#[allow(unused_imports)]
use crate::recv_stream::StreamEvent;
#[allow(unused_imports)]
use crate::tp::TransportParams;

verus! {

/// A connection whose streams have ended: out of Open, with no streams (`H3ServerG`'s `es is Some`).
pub open spec fn conn_ended(v: SpecConn) -> bool {
    &&& !(v.v_phase_spec() is Open)
    &&& v.streams.streams is None
}

/// The streams end with a close: `conn_peer_step`'s `Some` to `None` arm leaves the connection ended.
pub proof fn lemma_ended_by_close(old: SpecConn, new: SpecConn)
    requires
        conn_no_revival(old, new),
        old.streams.streams is Some,
        new.streams.streams is None,
    ensures
        conn_ended(new),
{
}

/// `conn_no_revival` (in `conn_peer_step` and `conn_peer_step_by`) keeps a connection ended.
pub proof fn lemma_ended_no_revival(old: SpecConn, new: SpecConn)
    requires
        conn_ended(old),
        conn_no_revival(old, new),
    ensures
        conn_ended(new),
{
}

/// The ops whose frame keeps `lc` and the streams: the phase is a function of `lc`.
proof fn lemma_ended_lc_kept(old: SpecConn, new: SpecConn)
    requires
        conn_ended(old),
        new.lc == old.lc,
        new.streams.streams == old.streams.streams,
    ensures
        conn_ended(new),
{
    lemma_unfold_v_phase_spec(old);
    lemma_unfold_v_phase_spec(new);
}

pub proof fn lemma_ended_backlog_step(old: SpecConn, new: SpecConn)
    requires conn_ended(old), conn_step_backlog_step(old, new),
    ensures conn_ended(new),
{
}

pub proof fn lemma_ended_close(old: SpecConn, new: SpecConn, code: u64, app: bool, reason: Seq<u8>, now: u64)
    requires conn_ended(old), conn_step_close(old, new, code, app, reason, now),
    ensures conn_ended(new),
{
}

pub proof fn lemma_ended_crypto_read(old: SpecConn, new: SpecConn, level: PacketKind, max: u64, old_out: Seq<u8>, new_out: Seq<u8>)
    requires conn_ended(old), conn_step_crypto_read(old, new, level, max, old_out, new_out),
    ensures conn_ended(new),
{
}

pub proof fn lemma_ended_crypto_write(old: SpecConn, new: SpecConn, level: PacketKind, data: Seq<u8>)
    requires conn_ended(old), conn_step_crypto_write(old, new, level, data),
    ensures conn_ended(new),
{
}

pub proof fn lemma_ended_discard_closed(old: SpecConn, new: SpecConn)
    requires conn_ended(old), conn_step_discard_closed(old, new),
    ensures conn_ended(new),
{
}

pub proof fn lemma_ended_free_teardown(old: SpecConn, new: SpecConn)
    requires conn_ended(old), conn_step_free_teardown(old, new),
    ensures conn_ended(new),
{
}

pub proof fn lemma_ended_on_datagram(old: SpecConn, new: SpecConn, path: PathId, datagram_len: usize, packets: Seq<SpecPlain>, error: Option<(u64, SpecPlain)>, now: u64, rand: Seq<u8>)
    requires conn_ended(old), conn_step_on_datagram(old, new, path, datagram_len, packets, error, now, rand),
    ensures conn_ended(new),
{
}

pub proof fn lemma_ended_on_handshake_complete(old: SpecConn, new: SpecConn, alpn: Seq<u8>, now: u64, rand: Seq<u8>)
    requires conn_ended(old), conn_step_on_handshake_complete(old, new, alpn, now, rand),
    ensures conn_ended(new),
{
}

pub proof fn lemma_ended_on_peer_params(old: SpecConn, new: SpecConn, tp: TransportParams, now: u64)
    requires conn_ended(old), conn_step_on_peer_params(old, new, tp, now),
    ensures conn_ended(new),
{
}

pub proof fn lemma_ended_on_reset_candidate(old: SpecConn, new: SpecConn, tail: Seq<u8>, now: u64)
    requires conn_ended(old), conn_step_on_reset_candidate(old, new, tail, now),
    ensures conn_ended(new),
{
}

pub proof fn lemma_ended_on_timeout(old: SpecConn, new: SpecConn, now: u64, rand: Seq<u8>)
    requires conn_ended(old), conn_step_on_timeout(old, new, now, rand),
    ensures conn_ended(new),
{
}

pub proof fn lemma_ended_on_tls_alert(old: SpecConn, new: SpecConn, alert: u8, now: u64)
    requires conn_ended(old), conn_step_on_tls_alert(old, new, alert, now),
    ensures conn_ended(new),
{
}

pub proof fn lemma_ended_poll_cid_updates(old: SpecConn, new: SpecConn, old_out: Seq<CidUpdate>, new_out: Seq<CidUpdate>)
    requires conn_ended(old), conn_step_poll_cid_updates(old, new, old_out, new_out),
    ensures conn_ended(new),
{
    lemma_ended_lc_kept(old, new);
}

pub proof fn lemma_ended_poll_stream_events(old: SpecConn, new: SpecConn, old_out: Seq<StreamEvent>, new_out: Seq<StreamEvent>)
    requires conn_ended(old), conn_step_poll_stream_events(old, new, old_out, new_out),
    ensures conn_ended(new),
{
    lemma_ended_lc_kept(old, new);
}

pub proof fn lemma_ended_poll_transmit(old: SpecConn, new: SpecConn, now: u64, r: Option<SpecOutDatagram>)
    requires conn_ended(old), conn_step_poll_transmit(old, new, now, r),
    ensures conn_ended(new),
{
}

pub proof fn lemma_ended_stream_release(old: SpecConn, new: SpecConn, id: u64)
    requires conn_ended(old), conn_step_stream_release(old, new, id),
    ensures conn_ended(new),
{
    lemma_ended_lc_kept(old, new);
}

pub proof fn lemma_ended_stream_reset(old: SpecConn, new: SpecConn, id: u64, code: u64)
    requires conn_ended(old), conn_step_stream_reset(old, new, id, code),
    ensures conn_ended(new),
{
}

pub proof fn lemma_ended_stream_stop_sending(old: SpecConn, new: SpecConn, id: u64, code: u64)
    requires conn_ended(old), conn_step_stream_stop_sending(old, new, id, code),
    ensures conn_ended(new),
{
}

pub proof fn lemma_ended_stream_write(old: SpecConn, new: SpecConn, id: u64, data: Seq<u8>, fin: bool, r: Result<usize, ()>)
    requires conn_ended(old), conn_step_stream_write(old, new, id, data, fin, r),
    ensures conn_ended(new),
{
}

/// H34F-R9: streams that appear (`conn_peer_step`'s `None` to `Some` arm) have released nothing, so `rel_ok`
/// (released ==> receive side ended) holds of them.
pub proof fn lemma_opened_unreleased(old: SpecConn, new: SpecConn)
    requires
        conn_peer_step(old, new),
        old.streams.streams is None,
        new.streams.streams is Some,
    ensures
        forall|x: u64| !#[trigger] new.streams.streams->0.is_released(x),
{
    reveal(peer_step);
    let s1 = new.streams.streams->0;
    let n = ev_pushed(old.streams.events, new.streams.events);
    let s = choose|s: Streams| streams_fresh(s) && peer_limits_kept(s, s1) && #[trigger] peer_step(s, s1, n);
    assert(peer_step(s, s1, n));
}

/// `lemma_opened_unreleased` for the ops stated with `conn_peer_step_by` (`stream_write`, `stream_reset`).
pub proof fn lemma_opened_unreleased_by(old: SpecConn, new: SpecConn, fin: Option<u64>, rst: Option<u64>)
    requires
        conn_peer_step_by(old, new, fin, rst),
        old.streams.streams is None,
        new.streams.streams is Some,
    ensures
        forall|x: u64| !#[trigger] new.streams.streams->0.is_released(x),
{
    reveal(peer_step_by);
    let s1 = new.streams.streams->0;
    let n = ev_pushed(old.streams.events, new.streams.events);
    let s = choose|s: Streams| streams_fresh(s) && peer_limits_kept(s, s1) && #[trigger] peer_step_by(s, s1, n, fin, rst);
    assert(peer_step_by(s, s1, n, fin, rst));
}

/// H34F-R8: `accept`'s connection has no streams, no dead streams and no event, so the glue starts with `es` empty.
pub proof fn lemma_accept_fresh(first: SpecPlain, datagram_len: usize, path: PathId, now: u64, rand: Seq<u8>, local_tp: TransportParams, c: SpecConn)
    requires conn_step_accept(first, datagram_len, path, now, rand, local_tp, Some(c)),
    ensures c.streams.streams is None && c.streams.dead is None && c.streams.events.len() == 0,
{
    lemma_unfold_v_streams_view(c);
    lemma_unfold_v_dead_view(c);
    lemma_unfold_v_events_spec(c);
}

} // verus!
