//! RFC 9000 §5.1.1: after `on_timeout` a connection is short of a connection ID with no redraw armed only if a draw it
//! was given to draw from repeated. Every other call keeps it so (`quic::api_spec::conn_paths::v_armed_kept`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::cids::*;
use crate::api::{qs_end_step, qs_poll_cids_step, qs_reset_step, qs_retire_step, qs_goaway_step};
use crate::api_spec::qs_step::{accepted_ok, pump_step, receive_step, respond_step, send_body_step, timeout_step, transmit_step};
use crate::api_spec::qs_view::{SpecQuicServer, SpecRand};
use quic::api_spec::conn_paths::{v_armed, v_armed_kept, v_short_refused, v_wants_id};
use quic::api_spec::conn_step::{conn_step_on_reset_candidate, conn_step_on_timeout};
use quic::api_spec::conn_vocab::unfold::{lemma_unfold_v_peer_tp_known_spec, lemma_unfold_v_phase_spec};
use quic::api_spec::h3s_compose::{h3s_conn_only, h3s_step_on_timeout, h3s_step_pump, h3s_step_send_body, h3s_step_send_response, h3s_step_shutdown, h3s_step_transmit};
use quic::api_spec::h3s_view::SpecH3Server;
use quic::tp::TransportParams;
use quic::datagram::PathId;
use quic::h3_server_api::SendError;
use quic::h3s_event::AppEvent;

verus! {

/// The timer's step, from `o`, and h3's pump after it: left short with no redraw armed, `rand` held a real repeat.
pub proof fn lemma_timeout_refused(o: SpecH3Server, n: SpecH3Server, now: u64, rand: Seq<u8>, ev: Seq<AppEvent>)
    requires
        h3s_step_on_timeout(o, n, now, rand, Seq::empty(), ev),
    ensures
        !v_armed(n.conn) ==> quic::cid::draw_repeated(n.conn.cids.local_cids, o.conn.cids.local_cids.ever_spec().len() as int, rand),
{
    reveal(v_armed);
    reveal(h3s_step_on_timeout);
    reveal(h3s_step_pump);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_timeout(o.conn, m.conn, now, rand) && h3s_conn_only(o, m) && h3s_step_pump(m, n, Seq::empty(), ev);
    lemma_pump_cids(m, n, Seq::empty(), ev);
    lemma_unfold_v_phase_spec(m.conn);
    lemma_unfold_v_phase_spec(n.conn);
}

// Every other call: none leaves a connection short of an ID with no redraw armed that was not so before it.
pub proof fn lemma_armed_timeout(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
    ensures
        !v_armed(new.h3s.conn) ==> quic::cid::draw_repeated(new.h3s.conn.cids.local_cids, old.h3s.conn.cids.local_cids.ever_spec().len() as int, rand),
{
    reveal(timeout_step);
    lemma_timeout_refused(old.h3s, new.h3s, now, rand, ev);
}

pub proof fn lemma_armed_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        v_armed_kept(old.h3s.conn, new.h3s.conn),
{
    lemma_receive_ran(old, d, path, now, r, new, ev);
}

pub proof fn lemma_armed_pump(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, prog),
    ensures
        v_armed_kept(old.h3s.conn, new.h3s.conn),
{
    reveal(pump_step);
}

pub proof fn lemma_armed_transmit(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        transmit_step(old, now, new, p, o),
    ensures
        v_armed_kept(old.h3s.conn, new.h3s.conn),
{
    reveal(transmit_step);
    let i = crate::api_spec::qs_kp::qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer|
        #[trigger] crate::api_spec::qs_kp::qs_aead_close(i, m, now) && crate::api_spec::qs_kp::qs_tx_kp(m, now, new, p, o);
    crate::qsg::kp::lemma_aead_close_kept(i, m, now);
    reveal(crate::api_spec::qs_kp::qs_tx_kp);
    let dg = choose|dg: Option<quic::datagram::SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg)
        && (p is Some <==> dg is Some) && (dg matches Some(x) ==> p == Some(x.path));
    lemma_sent_cids(m.h3s, new.h3s, now, dg);
    assert(i.h3s == old.h3s);
}

pub proof fn lemma_armed_reset(old: SpecQuicServer, d: Seq<u8>, now: u64, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_reset_step(old, d, now, new, ev),
    ensures
        v_armed_kept(old.h3s.conn, new.h3s.conn),
{
    reveal(v_armed);
    reveal(qs_reset_step);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_reset_candidate(old.h3s.conn, m.conn, d, now)
        && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    lemma_pump_cids(m, new.h3s, Seq::empty(), ev);
    lemma_unfold_v_phase_spec(old.h3s.conn);
    lemma_unfold_v_phase_spec(m.conn);
}

pub proof fn lemma_armed_retire(old: SpecQuicServer, new: SpecQuicServer)
    requires
        qs_retire_step(old, new),
    ensures
        v_armed_kept(old.h3s.conn, new.h3s.conn),
{
}

pub proof fn lemma_armed_poll(old: SpecQuicServer, new: SpecQuicServer, out: Seq<quic::route::CidUpdate>)
    requires
        qs_poll_cids_step(old, new, out),
    ensures
        v_armed_kept(old.h3s.conn, new.h3s.conn),
{
    reveal(v_armed);
    lemma_unfold_v_phase_spec(old.h3s.conn);
    lemma_unfold_v_phase_spec(new.h3s.conn);
}

pub proof fn lemma_armed_respond(old: SpecQuicServer, id: u64, resp: h3::message::SpecResponse, fin: bool, new: SpecQuicServer, ev: Seq<AppEvent>, r: Result<(), SendError>)
    requires
        respond_step(old, id, resp, fin, new, ev, r),
    ensures
        v_armed_kept(old.h3s.conn, new.h3s.conn),
{
    reveal(respond_step);
    reveal(h3s_step_send_response);
    lemma_kept_cids(old.h3s.conn, new.h3s.conn);
}

pub proof fn lemma_armed_body(old: SpecQuicServer, id: u64, data: Seq<u8>, fin: bool, new: SpecQuicServer, ev: Seq<AppEvent>, r: Result<usize, SendError>)
    requires
        send_body_step(old, id, data, fin, new, ev, r),
    ensures
        v_armed_kept(old.h3s.conn, new.h3s.conn),
{
    reveal(send_body_step);
    reveal(h3s_step_send_body);
    lemma_kept_cids(old.h3s.conn, new.h3s.conn);
}

pub proof fn lemma_armed_goaway(old: SpecQuicServer, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_goaway_step(old, new, ev),
    ensures
        v_armed_kept(old.h3s.conn, new.h3s.conn),
{
    reveal(h3s_step_shutdown);
    lemma_kept_cids(old.h3s.conn, new.h3s.conn);
}

pub proof fn lemma_armed_end(old: SpecQuicServer, new: SpecQuicServer, now: u64)
    requires
        qs_end_step(old, new, now),
    ensures
        v_armed_kept(old.h3s.conn, new.h3s.conn),
{
    reveal(v_armed);
}

/// A connection begins with no transport parameters of the client, so none of its IDs is owed.
pub proof fn lemma_armed_accept(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        v_armed(q.h3s.conn),
{
    reveal(v_armed);
    let (k, c) = lemma_accept_glue(d, path, now, r, tp, q, ev);
    let c0 = lemma_accept_pipe(d, path, now, r.conn, tp, k, c);
    lemma_unfold_v_peer_tp_known_spec(c0);
}

} // verus!
