//! What `QuicServerG` reads of `H3ServerApi`'s step relations, each opened in its own lemma so the methods keep them
//! opaque (interface-only, ruling H34F-R12).
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::inv::{lemma_tp_kept_of, tp_kept};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::trans::lemma_keeps_later_live_drained;
use h3::message::SpecResponse;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::*;
use quic::api_spec::h3s_compose::*;
use quic::api_spec::h3s_view::SpecH3Server;
use quic::datagram::{SpecOutDatagram, MAX_DATAGRAM};
use quic::h3_server_api::SendError;
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::{conn_step_on_timeout, conn_step_poll_transmit};
#[cfg(verus_keep_ghost)]
use quic::datagram::out_datagram_len;
#[cfg(verus_keep_ghost)]
use quic::protect::{lemma_wf_protect_ok, protect_ok};

verus! {

/// A step that keeps the CRYPTO state and every drained level.
pub open spec fn kept(o: SpecH3Server, n: SpecH3Server) -> bool {
    &&& n.conn.v_crypto_kept(o.conn)
    &&& v_drained_kept(n.conn, o.conn)
    &&& tp_kept(n.conn, o.conn)
}

pub proof fn lemma_pump_kept(o: SpecH3Server, n: SpecH3Server, a0: Seq<AppEvent>, a1: Seq<AppEvent>)
    requires
        h3s_step_pump(o, n, a0, a1),
    ensures
        kept(o, n),
        n.conn.v_out_log() == o.conn.v_out_log(),
        quic::h3s_event::app_grew(a0, a1),
        n.conn.v_rx_measure() <= o.conn.v_rx_measure(),
        n.conn.v_phase_spec() is Open ==> o.conn.v_phase_spec() is Open,
        n.conn.v_live(quic::payload::PacketKind::OneRtt) == o.conn.v_live(quic::payload::PacketKind::OneRtt),
        n.started ==> n.conn.streams.events.len() == 0,
{
    reveal(h3s_step_pump);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_events_spec(n.conn);
    lemma_tp_kept_of(n.conn, o.conn);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_keeps_later(n.conn, o.conn);
}

pub proof fn lemma_timeout_kept(o: SpecH3Server, n: SpecH3Server, now: u64, rand: Seq<u8>, a0: Seq<AppEvent>, a1: Seq<AppEvent>)
    requires
        h3s_step_on_timeout(o, n, now, rand, a0, a1),
    ensures
        kept(o, n),
        n.conn.v_out_log() == o.conn.v_out_log(),
        o.started ==> n.started,
        n.started ==> n.conn.streams.events.len() == 0,
{
    reveal(h3s_step_on_timeout);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_timeout(o.conn, m.conn, now, rand) && h3s_conn_only(o, m)
        && h3s_step_pump(m, n, a0, a1);
    lemma_tp_kept_of(m.conn, o.conn);
    lemma_pump_kept(m, n, a0, a1);
    crate::told::lemma_told_pump(m, n, a0, a1);
}

pub proof fn lemma_respond_kept(
    o: SpecH3Server,
    n: SpecH3Server,
    id: u64,
    resp: SpecResponse,
    fin: bool,
    a0: Seq<AppEvent>,
    a1: Seq<AppEvent>,
    r: Result<(), SendError>,
)
    requires
        h3s_step_send_response(o, n, id, resp, fin, a0, a1, r),
    ensures
        kept(o, n),
        n.conn.v_out_log() == o.conn.v_out_log(),
        n.started == o.started,
        quic::api_spec::conn_rx::no_events(o.conn, n.conn),
{
    reveal(h3s_step_send_response);
    lemma_keeps_later_live_drained(n.conn, o.conn);
    lemma_tp_kept_of(n.conn, o.conn);
}

pub proof fn lemma_body_kept(
    o: SpecH3Server,
    n: SpecH3Server,
    id: u64,
    data: Seq<u8>,
    fin: bool,
    a0: Seq<AppEvent>,
    a1: Seq<AppEvent>,
    r: Result<usize, SendError>,
)
    requires
        h3s_step_send_body(o, n, id, data, fin, a0, a1, r),
    ensures
        kept(o, n),
        n.conn.v_out_log() == o.conn.v_out_log(),
        n.started == o.started,
        quic::api_spec::conn_rx::no_events(o.conn, n.conn),
{
    reveal(h3s_step_send_body);
    lemma_tp_kept_of(n.conn, o.conn);
}

/// `shutdown` keeps the CRYPTO state.
pub proof fn lemma_shutdown_kept(o: SpecH3Server, n: SpecH3Server, a0: Seq<AppEvent>, a1: Seq<AppEvent>)
    requires
        h3s_step_shutdown(o, n, a0, a1),
    ensures
        kept(o, n),
        n.conn.v_out_log() == o.conn.v_out_log(),
        n.conn.v_keeps_later(o.conn),
        quic::api_spec::conn_paths::conn_paths_kept(o.conn, n.conn),
        n.conn.v_phase_spec() is Open ==> o.conn.v_phase_spec() is Open,
        n.started == o.started,
        n.conn.paths.paths == o.conn.paths.paths,
        o.started ==> quic::api_spec::h3s_ensures::h3s_h3_told(n.h3),
        quic::api_spec::conn_rx::no_events(o.conn, n.conn),
{
    reveal(h3s_step_shutdown);
    lemma_keeps_later_live_drained(n.conn, o.conn);
    lemma_tp_kept_of(n.conn, o.conn);
}

/// `transmit`'s step: the CRYPTO state kept, only the connection moved, and a returned datagram protectable and within
/// `MAX_DATAGRAM`.
pub proof fn lemma_transmit_facts(o: SpecH3Server, n: SpecH3Server, now: u64, r: Option<SpecOutDatagram>)
    requires
        h3s_step_transmit(o, n, now, r),
    ensures
        kept(o, n),
        h3s_conn_only(o, n),
        conn_step_poll_transmit(o.conn, n.conn, now, r),
        r matches Some(d) ==> out_datagram_len(d) <= MAX_DATAGRAM && forall|i: int|
            0 <= i < d.packets.len() ==> protect_ok(#[trigger] d.packets[i]),
{
    reveal(h3s_step_transmit);
    lemma_tp_kept_of(n.conn, o.conn);
    if let Some(d) = r {
        assert forall|i: int| 0 <= i < d.packets.len() implies protect_ok(#[trigger] d.packets[i]) by {
            lemma_wf_protect_ok(d.packets[i], n.conn.v_sent(d.packets[i].kind).largest_acked_spec());
        }
    }
}

} // verus!
