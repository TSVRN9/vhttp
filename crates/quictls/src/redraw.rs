//! RFC 9000 §5.1.1: no call leaves a connection short of a connection ID with no redraw armed that was not so before it
//! (`quic::api_spec::conn_paths::v_armed_kept`), and none but the timer's leaves a due redraw not due (`v_due_kept`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::cids::*;
use crate::api::{qs_end_step, qs_poll_cids_step, qs_reset_step, qs_count_step, qs_retire_step, qs_goaway_step};
use crate::api_spec::qs_step::{accepted_ok, pump_step, receive_step, respond_step, timeout_step, transmit_step};
use crate::api_spec::qs_view::{SpecQuicServer, SpecRand};
use quic::api_spec::conn_paths::{v_armed, v_armed_kept, v_due, v_due_kept, v_wants_id};
use crate::api_spec::qs_kp::qs_nn;
use quic::api_spec::p4d_pipe::rx_of_kp;
use quic::api_spec::conn_step::{conn_step_on_reset_candidate, conn_step_on_timeout};
use quic::api_spec::conn_vocab::unfold::{lemma_unfold_v_peer_tp_known_spec, lemma_unfold_v_phase_spec};
use quic::api_spec::h3s_compose::{h3s_conn_only, h3s_step_on_timeout, h3s_step_pump, h3s_step_send_response, h3s_step_shutdown, h3s_step_transmit};
use quic::api_spec::h3s_view::SpecH3Server;
use quic::tp::TransportParams;
use quic::datagram::PathId;
use quic::h3_server_api::SendError;
use quic::h3s_event::AppEvent;

verus! {

/// The timer's step and h3's pump after it. (That an ID still short was refused a repeat is `on_timeout`'s own ensures, for a
/// timer served with a draw.)
pub proof fn lemma_short_timeout(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
    ensures
        old.h3s.conn.now <= new.h3s.conn.now,
        new.h3s.conn.v_phase_spec() is Open ==> old.h3s.conn.v_phase_spec() is Open,
        // The timer's step logs no packet.
        new.h3s.conn.rx_log == old.h3s.conn.rx_log,
        // Nor does it complete a handshake, and the IDs issued stay those recorded.
        new.h3s.conn.live == old.h3s.conn.live,
        new.h3s.conn.cids.local_cids.issued() == new.h3s.conn.cids.issued_g,
        // No redraw is left due, at any clock: none armed, or armed later than `now`.
        new.h3s.conn.v_phase_spec() is Open ==> new.h3s.conn.redraw_at == u64::MAX || new.h3s.conn.redraw_at > now,
{
    reveal(timeout_step);
    reveal(h3s_step_on_timeout);
    reveal(h3s_step_pump);
    let (o, n) = (old.h3s, new.h3s);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_timeout(o.conn, m.conn, now, rand) && h3s_conn_only(o, m) && h3s_step_pump(m, n, Seq::empty(), ev);
    lemma_pump_cids(m, n, Seq::empty(), ev);
    lemma_unfold_v_phase_spec(m.conn);
    lemma_unfold_v_phase_spec(n.conn);
    lemma_unfold_v_phase_spec(o.conn);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_now_spec(o.conn);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_now_spec(m.conn);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_now_spec(n.conn);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_keeps_later(n.conn, m.conn);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_timers_later(m.conn, now);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_redraw_term(m.conn);
}

pub proof fn lemma_armed_timeout(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
    ensures
        v_armed_kept(old.h3s.conn, new.h3s.conn),
{
    reveal(v_armed);
    reveal(timeout_step);
    reveal(h3s_step_on_timeout);
    reveal(h3s_step_pump);
    let (o, n) = (old.h3s, new.h3s);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_timeout(o.conn, m.conn, now, rand) && h3s_conn_only(o, m) && h3s_step_pump(m, n, Seq::empty(), ev);
    lemma_pump_cids(m, n, Seq::empty(), ev);
    lemma_unfold_v_phase_spec(m.conn);
    lemma_unfold_v_phase_spec(n.conn);
}

pub proof fn lemma_armed_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        v_armed_kept(old.h3s.conn, new.h3s.conn),
        v_due_kept(old.h3s.conn, new.h3s.conn),
        rx_of_kp(old.h3s.conn, old.keys, old.kp, old.failed_lh, qs_nn(old), d, now).0.packets.len() > 0 ==> v_due(new.h3s.conn),
{
    lemma_receive_ran(old, d, path, now, r, new, ev);
}

pub proof fn lemma_armed_pump(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, prog),
    ensures
        v_armed_kept(old.h3s.conn, new.h3s.conn),
        v_due_kept(old.h3s.conn, new.h3s.conn),
{
    reveal(v_due);
    reveal(pump_step);
}

pub proof fn lemma_armed_transmit(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        transmit_step(old, now, new, p, o),
    ensures
        v_armed_kept(old.h3s.conn, new.h3s.conn),
        v_due_kept(old.h3s.conn, new.h3s.conn),
        // nor does a send move the redraw's wait, open the connection again or touch TLS
        new.h3s.conn.redraw_at == old.h3s.conn.redraw_at,
        new.h3s.conn.v_phase_spec() is Open ==> old.h3s.conn.v_phase_spec() is Open,
        new.tls == old.tls,
{
    reveal(v_due);
    reveal(transmit_step);
    let i = crate::api_spec::qs_kp::qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer|
        #[trigger] crate::api_spec::qs_kp::qs_poll_close(i, m, now) && crate::api_spec::qs_kp::qs_tx_kp(m, now, new, p, o);
    crate::qsg::kp::lemma_aead_close_kept(i, m, now);
    reveal(crate::api_spec::qs_kp::qs_tx_kp);
    let dg = choose|dg: Option<quic::datagram::SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg)
        && (p is Some <==> dg is Some) && (dg matches Some(x) ==> p == Some(x.path));
    lemma_sent_cids(m.h3s, new.h3s, now, dg);
    assert(i.h3s == old.h3s);
}

/// A send logs no packet and makes no connection ID wanted that was not.
pub proof fn lemma_sent_wants(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        transmit_step(old, now, new, p, o),
    ensures
        new.h3s.conn.rx_log == old.h3s.conn.rx_log,
        v_wants_id(new.h3s.conn) ==> v_wants_id(old.h3s.conn),
{
    reveal(transmit_step);
    let i = crate::api_spec::qs_kp::qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer|
        #[trigger] crate::api_spec::qs_kp::qs_poll_close(i, m, now) && crate::api_spec::qs_kp::qs_tx_kp(m, now, new, p, o);
    crate::qsg::kp::lemma_aead_close_kept(i, m, now);
    reveal(crate::api_spec::qs_kp::qs_tx_kp);
    let dg = choose|dg: Option<quic::datagram::SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg)
        && (p is Some <==> dg is Some) && (dg matches Some(x) ==> p == Some(x.path));
    reveal(h3s_step_transmit);
    assert(i.h3s == old.h3s);
}

pub proof fn lemma_armed_reset(old: SpecQuicServer, d: Seq<u8>, now: u64, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_reset_step(old, d, now, new, ev),
    ensures
        v_armed_kept(old.h3s.conn, new.h3s.conn),
        v_due_kept(old.h3s.conn, new.h3s.conn),
        // it opens no connection again
        new.h3s.conn.v_phase_spec() is Open ==> old.h3s.conn.v_phase_spec() is Open,
{
    reveal(v_armed);
    reveal(v_due);
    reveal(qs_reset_step);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_reset_candidate(old.h3s.conn, m.conn, d, now)
        && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    let m0 = m;
    quic::api_spec::conn_on::lemma_timed_reset(old.h3s.conn, m0.conn, d, now);
    lemma_pump_cids(m, new.h3s, Seq::empty(), ev);
    lemma_unfold_v_phase_spec(old.h3s.conn);
    lemma_unfold_v_phase_spec(m.conn);
}

pub proof fn lemma_armed_retire(old: SpecQuicServer, new: SpecQuicServer)
    requires
        qs_retire_step(old, new),
    ensures
        new.h3s.conn.v_phase_spec() is Open ==> old.h3s.conn.v_phase_spec() is Open && new.h3s.conn.redraw_at == old.h3s.conn.redraw_at,
        new.h3s.conn.rx_log == old.h3s.conn.rx_log,
        new.h3s.conn.v_phase_spec() is Open && v_wants_id(new.h3s.conn) ==> v_wants_id(old.h3s.conn),
        v_armed_kept(old.h3s.conn, new.h3s.conn),
        v_due_kept(old.h3s.conn, new.h3s.conn),
{
    reveal(v_due);
    // nothing is received, and only a Closed connection moves
    assert(quic::api_spec::conn_fed::conn_fed(old.h3s.conn, new.h3s.conn, None, 0));
    let (x, y) = (old.h3s.conn.rx_log, new.h3s.conn.rx_log);
    if x.len() < y.len() {
        assert(y[x.len() as int].path == y[x.len() as int].path);
    }
    assert(y =~= x);
}

pub proof fn lemma_armed_count(old: SpecQuicServer, new: SpecQuicServer)
    requires
        qs_count_step(old, new),
    ensures
        new.h3s.conn.v_phase_spec() is Open ==> old.h3s.conn.v_phase_spec() is Open,
        new.h3s.conn.redraw_at == old.h3s.conn.redraw_at,
        new.h3s.conn.rx_log == old.h3s.conn.rx_log,
        v_wants_id(new.h3s.conn) ==> v_wants_id(old.h3s.conn),
        v_armed_kept(old.h3s.conn, new.h3s.conn),
        v_due_kept(old.h3s.conn, new.h3s.conn),
{
    reveal(v_due);
}

pub proof fn lemma_armed_poll(old: SpecQuicServer, new: SpecQuicServer, out: Seq<quic::route::CidUpdate>)
    requires
        qs_poll_cids_step(old, new, out),
    ensures
        new.h3s.conn.v_phase_spec() is Open ==> old.h3s.conn.v_phase_spec() is Open,
        new.h3s.conn.redraw_at == old.h3s.conn.redraw_at,
        new.h3s.conn.rx_log == old.h3s.conn.rx_log,
        v_wants_id(new.h3s.conn) ==> v_wants_id(old.h3s.conn),
        v_armed_kept(old.h3s.conn, new.h3s.conn),
        v_due_kept(old.h3s.conn, new.h3s.conn),
{
    reveal(v_armed);
    reveal(v_due);
    lemma_unfold_v_phase_spec(old.h3s.conn);
    lemma_unfold_v_phase_spec(new.h3s.conn);
}

pub proof fn lemma_armed_respond(old: SpecQuicServer, id: u64, resp: h3::message::SpecResponse, fin: bool, new: SpecQuicServer, ev: Seq<AppEvent>, r: Result<(), SendError>)
    requires
        respond_step(old, id, resp, fin, new, ev, r),
    ensures
        new.h3s.conn.v_phase_spec() is Open ==> old.h3s.conn.v_phase_spec() is Open,
        new.h3s.conn.redraw_at == old.h3s.conn.redraw_at,
        new.h3s.conn.rx_log == old.h3s.conn.rx_log,
        v_wants_id(new.h3s.conn) ==> v_wants_id(old.h3s.conn),
        v_armed_kept(old.h3s.conn, new.h3s.conn),
        v_due_kept(old.h3s.conn, new.h3s.conn),
{
    reveal(v_due);
    reveal(respond_step);
    reveal(h3s_step_send_response);
    lemma_kept_cids(old.h3s.conn, new.h3s.conn);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_keeps_later(new.h3s.conn, old.h3s.conn);
}

pub proof fn lemma_armed_goaway(old: SpecQuicServer, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_goaway_step(old, new, ev),
    ensures
        new.h3s.conn.redraw_at == old.h3s.conn.redraw_at,
        new.h3s.conn.rx_log == old.h3s.conn.rx_log,
        v_armed_kept(old.h3s.conn, new.h3s.conn),
        v_due_kept(old.h3s.conn, new.h3s.conn),
        // nor is an ID wanted that was not
        v_wants_id(new.h3s.conn) ==> v_wants_id(old.h3s.conn),
{
    reveal(v_due);
    reveal(h3s_step_shutdown);
    lemma_kept_cids(old.h3s.conn, new.h3s.conn);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_keeps_later(new.h3s.conn, old.h3s.conn);
}

pub proof fn lemma_armed_end(old: SpecQuicServer, new: SpecQuicServer, now: u64)
    requires
        qs_end_step(old, new, now),
    ensures
        new.h3s.conn.redraw_at == old.h3s.conn.redraw_at,
        v_armed_kept(old.h3s.conn, new.h3s.conn),
        v_due_kept(old.h3s.conn, new.h3s.conn),
{
    reveal(v_armed);
    reveal(v_due);
}

/// A connection begins with no transport parameters of the client, so none of its IDs is owed.
pub proof fn lemma_armed_accept(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        v_armed(q.h3s.conn),
        v_due(q.h3s.conn),
{
    reveal(v_armed);
    reveal(v_due);
    let (k, c) = lemma_accept_glue(d, path, now, r, tp, q, ev);
    let c0 = lemma_accept_pipe(d, path, now, r.conn, tp, k, c);
    lemma_unfold_v_peer_tp_known_spec(c0);
}

} // verus!
