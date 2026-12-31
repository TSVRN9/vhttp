//! An ended connection's state goes (RFC 9000 §10.2, clause E5): every call on a connection that has ended leaves it
//! ended with no more left to free (`qs_left_kept`, `lemma_left`), a pump with a backlog leaves less
//! (`qs_ensures_pump_backlog`), and nothing is left exactly when there is no backlog (`lemma_left_none`).
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api::{qs_end_step, qs_goaway_step, qs_inv, qs_poll_cids_step, qs_reset_step, qs_retire_step};
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_view::*;
#[cfg(verus_keep_ghost)]  // the lemmas are erased in a plain build
use crate::qsg::pump::{crypto_post, drain_post, step_post};
use h3::message::SpecResponse;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use h3::api::h3_droppable;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::h3s_compose::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::h3s_ensures::{h3s_h3_idle, lemma_h3s_fed_grew};
use quic::api_spec::h3s_view::SpecH3Server;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::p4d_pipe::*;
#[cfg(verus_keep_ghost)]  // the lemmas are erased in a plain build
use quic::api_spec::conn_vocab::unfold::{lemma_unfold_v_phase_spec, lemma_unfold_v_tokens_in_sync, lemma_unfold_v_updates_spec};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::conn::{conn_ended_less, conn_left, conn_left_ok, conn_tx_ended};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api::conn::conn_inv;
use quic::datagram::PathId;
use quic::h3_server_api::SendError;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::recv_stream::event_views;
use quic::route::CidUpdate;
use tls::flight::Level;

verus! {

pub proof fn lemma_left_trans(a: SpecQuicServer, b: SpecQuicServer, c: SpecQuicServer)
    requires
        qs_left_kept(a, b),
        qs_left_kept(b, c),
    ensures
        qs_left_kept(a, c),
{
    reveal(qs_left_kept);
}

/// h3's pump on an ended connection: h3 does not start, and a closed one takes no event.
pub proof fn lemma_left_pump(o: SpecH3Server, n: SpecH3Server, a0: Seq<AppEvent>, a1: Seq<AppEvent>)
    requires
        h3s_step_pump(o, n, a0, a1),
    ensures
        o.conn.v_phase_spec() is Closed ==> h3s_left_kept(o, n),
{
    reveal(h3s_step_pump);
    if o.conn.v_phase_spec() is Closed && o.started {
        let es = event_views(o.conn.v_events_spec());
        lemma_h3s_fed_grew(o.h3, es, n.h3);
        if o.conn.v_closed_retired() {
            quic::conn::lemma_retired_events(o.conn);
            assert(es.len() == 0);
            assert(n.h3 == o.h3) by {
                reveal(quic::api_spec::h3s_ensures::v_fed);
            }
        }
    }
}

/// `settle`: h3's pump, then at most `crypto_drop`.
proof fn lemma_left_settle(o: SpecQuicServer, n: SpecQuicServer, a0: Seq<AppEvent>, a1: Seq<AppEvent>)
    requires
        qs_ensures_settle(o, n, a0, a1),
    ensures
        o.h3s.conn.v_phase_spec() is Closed ==> h3s_left_kept(o.h3s, n.h3s),
{
    let m = choose|m: SpecH3Server| #[trigger] h3s_step_pump(o.h3s, m, a0, a1) && quic::h3_server_api::h3s_start_ok(o.h3s, m) && (n.h3s == m
        || !(m.conn.v_phase_spec() is Open) && quic::api::conn::conn_step_crypto_drop(m.conn, n.h3s.conn) && h3s_conn_only(m, n.h3s));
    lemma_left_pump(o.h3s, m, a0, a1);
}

/// `receive`'s steps on a closed connection: the pipeline, TLS and the refeed leave h3 alone; its pump comes last.
#[verifier::spinoff_prover]
proof fn lemma_left_mid(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        old.h3s.conn.v_phase_spec() is Closed,
    ensures
        h3s_left_kept(old.h3s, new.h3s),
        old.stash is None ==> new.stash is None,
{
    reveal(h3s_step_receive_kp);
    reveal(h3s_step_refeed_kp);
    assert(s2.h3s.h3 == old.h3s.h3);
    assert(s3c.h3s.h3 == old.h3s.h3);
    lemma_left_settle(SpecQuicServer { stash: new.stash, ..s3c }, new, Seq::empty(), ev);
}

/// `receive`.
#[verifier::spinoff_prover]
proof fn lemma_left_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        qs_left_kept(old, new),
{
    crate::cids::lemma_issues_receive(old, d, path, now, r, new, ev);
    reveal(receive_step);
    if old.h3s.conn.v_phase_spec() is Closed {
        let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
            s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
        lemma_left_mid(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    }
    reveal(qs_left_kept);
}

/// `pump_backlog`: h3's drain step drops a stream, `backlog_step` leaves h3 alone, and nothing is fed or refed. The
/// CIDs it issued are the draws' only.
#[verifier::spinoff_prover]
pub proof fn lemma_left_backlog(v0: SpecQuicServer, va: SpecQuicServer, v1: SpecQuicServer, v2: SpecQuicServer,
    v3: SpecQuicServer, v4: SpecQuicServer, drained: bool, now: u64, r: SpecRand, ev: Seq<AppEvent>)
    requires
        drain_post(v0, va, drained),
        step_post(va, v1),
        crypto_post(v1, v2),
        pump_refeed(v2, v3, now, r),
        qs_ensures_settle(v3, v4, Seq::empty(), ev),
        quic::conn::conn_cids_by(v0.h3s.conn, v3.h3s.conn, qs_rand_cids(r)),
    ensures
        quic::conn::conn_cids_by(v0.h3s.conn, v4.h3s.conn, qs_rand_cids(r)),
        qs_left_kept(v0, v4),
        // Closed teardown: `backlog_step` left no 1-RTT record of a Closed one outside its teardown, and none comes back.
        v0.h3s.conn.v_phase_spec() is Closed ==> !quic::conn::v_rec_left(v4.h3s.conn),
        // and h3 of a retired one tracks no stream when it ends.
        v0.h3s.conn.v_phase_spec() is Closed && v0.h3s.conn.v_closed_retired() ==> h3_droppable(v4.h3s.h3),
{
    reveal(qs_left_kept);
    reveal(drain_post);
    reveal(step_post);
    reveal(crypto_post);
    reveal(pump_refeed);
    reveal(h3s_step_refeed_kp);
    crate::cids::lemma_settle_cids(v3, v4, Seq::empty(), ev);
    quic::conn::lemma_cids_by_trans(v0.h3s.conn, v3.h3s.conn, v4.h3s.conn, qs_rand_cids(r));
    lemma_left_settle(v3, v4, Seq::empty(), ev);
    if v0.h3s.conn.v_phase_spec() is Closed && v0.h3s.conn.v_closed_retired() {
        assert(h3s_h3_idle(va.h3s.h3)) by {
            assert(h3_droppable(va.h3s.h3));
            assert(va.h3s.h3.rstate.dom() =~= Set::<u64>::empty());
        }
        assert(h3s_h3_idle(v3.h3s.h3));
        assert(v3.h3s.conn.v_closed_retired());
        assert(h3s_h3_idle(v4.h3s.h3));
    }
}

/// `transmit`: the key phase's step, the AEAD limit's close (of an Open connection only) and `poll_transmit`. A
/// retired connection stays retired.
#[verifier::spinoff_prover]
pub proof fn lemma_left_transmit(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        transmit_step(old, now, new, p, o),
    ensures
        qs_left_kept(old, new),
        old.h3s.conn.v_phase_spec() is Closed && old.h3s.conn.v_closed_retired() ==> new.h3s.conn.v_closed_retired(),
{
    reveal(qs_left_kept);
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_poll_close(i, m, now) && qs_tx_kp(m, now, new, p, o);
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<quic::datagram::SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg)
        && (p is Some <==> dg is Some) && (dg matches Some(x) ==> p == Some(x.path));
    reveal(h3s_step_transmit);
}

/// `on_timeout`: the connection's step, then h3's pump.
proof fn lemma_left_timeout(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
    ensures
        qs_left_kept(old, new),
{
    reveal(qs_left_kept);
    reveal(timeout_step);
    reveal(h3s_step_on_timeout);
    let m = choose|m: SpecH3Server| #[trigger] quic::api_spec::conn_step::conn_step_on_timeout(old.h3s.conn, m.conn, now, rand)
        && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    lemma_left_pump(m, new.h3s, Seq::empty(), ev);
    reveal(h3s_step_pump);
}

/// Every call on an ended connection leaves it ended, with no more left to free.
pub proof fn lemma_left(old: SpecQuicServer, new: SpecQuicServer)
    ensures
        forall|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger]
            receive_step(old, d, path, now, r, new, ev) ==> qs_left_kept(old, new),
        forall|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger]
            timeout_step(old, now, rand, new, ev) ==> qs_left_kept(old, new),
        forall|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger]
            pump_step(old, now, r, new, ev, p) ==> qs_left_kept(old, new),
        forall|tail: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger]
            qs_ensures_on_reset_candidate(old, new, tail, now, Seq::empty(), ev) ==> qs_left_kept(old, new),
        forall|now: u64, p: Option<PathId>, o: Seq<u8>| #[trigger]
            transmit_step(old, now, new, p, o) ==> qs_left_kept(old, new),
        forall|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(old, new, out) ==> qs_left_kept(old, new),
        qs_retire_step(old, new) ==> qs_left_kept(old, new),
        crate::api::qs_count_step(old, new) ==> qs_left_kept(old, new),
        forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
            respond_step(old, id, resp, fin, new, e, x) ==> qs_left_kept(old, new),
        forall|id: u64, data: Seq<u8>, fin: bool, e: Seq<AppEvent>, x: Result<usize, SendError>| #[trigger]
            send_body_step(old, id, data, fin, new, e, x) ==> qs_left_kept(old, new),
        forall|e: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, e) ==> qs_left_kept(old, new),
        forall|t: u64| #[trigger] qs_end_step(old, new, t) ==> qs_left_kept(old, new),
        crate::api::qs_count_step(old, new) ==> qs_left_kept(old, new),
{
    reveal(qs_left_kept);
    if crate::api::qs_count_step(old, new) {
        crate::cids::lemma_issues_count(old, new);
    }
    assert forall|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger]
        receive_step(old, d, path, now, r, new, ev) implies qs_left_kept(old, new) by {
        lemma_left_receive(old, d, path, now, r, new, ev);
    }
    assert forall|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger]
        timeout_step(old, now, rand, new, ev) implies qs_left_kept(old, new) by {
        lemma_left_timeout(old, now, rand, new, ev);
    }
    assert forall|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger]
        pump_step(old, now, r, new, ev, p) implies qs_left_kept(old, new) by {
        reveal(pump_step);
    }
    assert forall|now: u64, p: Option<PathId>, o: Seq<u8>| #[trigger]
        transmit_step(old, now, new, p, o) implies qs_left_kept(old, new) by {
        lemma_left_transmit(old, now, new, p, o);
    }
    if qs_retire_step(old, new) {
        crate::cids::lemma_issues_retire(old, new);
    }
    if crate::api::qs_count_step(old, new) {
        crate::cids::lemma_issues_count(old, new);
    }
    assert forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
        respond_step(old, id, resp, fin, new, e, x) implies qs_left_kept(old, new) by {
        crate::cids::lemma_issues_respond(old, id, resp, fin, new, e, x);
        reveal(respond_step);
        reveal(h3s_step_send_response);
    }
    assert forall|id: u64, data: Seq<u8>, fin: bool, e: Seq<AppEvent>, x: Result<usize, SendError>| #[trigger]
        send_body_step(old, id, data, fin, new, e, x) implies qs_left_kept(old, new) by {
        crate::cids::lemma_issues_body(old, id, data, fin, new, e, x);
        reveal(send_body_step);
        reveal(h3s_step_send_body);
    }
    assert forall|e: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, e) implies qs_left_kept(old, new) by {
        crate::cids::lemma_issues_goaway(old, new, e);
        reveal(h3s_step_shutdown);
    }
    assert forall|t: u64| #[trigger] qs_end_step(old, new, t) implies qs_left_kept(old, new) by {
        crate::cids::lemma_issues_end(old, new, t);
    }
}

/// The shell's calls after a unit's main one: a poll sweeps the CID updates, a response adds none, and `retire` retires an
/// ended connection, adding none to one already retired.
pub proof fn lemma_left_swept(a: SpecQuicServer, b: SpecQuicServer)
    ensures
        forall|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(a, b, out) ==> qs_swept(b),
        forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
            respond_step(a, id, resp, fin, b, e, x) && qs_swept(a) && a.v_conn_spec().v_phase_spec() is Closed ==> qs_swept(b),
        qs_retire_step(a, b) && a.v_conn_spec().v_phase_spec() is Closed ==> b.v_conn_spec().v_closed_retired(),
        qs_retire_step(a, b) && a.v_conn_spec().v_phase_spec() is Closed && a.v_conn_spec().v_closed_retired() && qs_swept(a)
            ==> qs_swept(b),
{
    let (c, d) = (a.v_conn_spec(), b.v_conn_spec());
    lemma_unfold_v_tokens_in_sync(c);
    lemma_unfold_v_tokens_in_sync(d);
    lemma_unfold_v_updates_spec(c);
    lemma_unfold_v_updates_spec(d);
    lemma_unfold_v_phase_spec(c);
    lemma_unfold_v_phase_spec(d);
    assert forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
        respond_step(a, id, resp, fin, b, e, x) && qs_swept(a) && a.v_conn_spec().v_phase_spec() is Closed implies qs_swept(b) by {
        crate::cids::lemma_issues_respond(a, id, resp, fin, b, e, x);
        reveal(respond_step);
        reveal(h3s_step_send_response);
    }
}

/// And those calls leave a swept connection swept whatever its phase: a response adds no CID update and no reset token,
/// and `retire` none to a connection that has not ended.
pub proof fn lemma_swept_shell(a: SpecQuicServer, b: SpecQuicServer)
    requires
        qs_swept(a),
    ensures
        forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
            respond_step(a, id, resp, fin, b, e, x) ==> qs_swept(b) && b.v_conn_spec().v_phase_spec() == a.v_conn_spec().v_phase_spec(),
        qs_retire_step(a, b) && !(a.v_conn_spec().v_phase_spec() is Closed) ==> qs_swept(b),
{
    let (c, d) = (a.v_conn_spec(), b.v_conn_spec());
    lemma_unfold_v_tokens_in_sync(c);
    lemma_unfold_v_tokens_in_sync(d);
    lemma_unfold_v_updates_spec(c);
    lemma_unfold_v_updates_spec(d);
    lemma_unfold_v_phase_spec(c);
    lemma_unfold_v_phase_spec(d);
    assert forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
        respond_step(a, id, resp, fin, b, e, x) implies qs_swept(b) && b.v_conn_spec().v_phase_spec() == a.v_conn_spec().v_phase_spec() by {
        crate::cids::lemma_issues_respond(a, id, resp, fin, b, e, x);
        reveal(respond_step);
        reveal(h3s_step_send_response);
    }
}

/// A connection whose reset tokens and updates are as they were stays swept.
pub proof fn lemma_swept_same(a: SpecQuicServer, b: SpecQuicServer)
    requires
        b.h3s.conn.cids.tokens_registered == a.h3s.conn.cids.tokens_registered,
        b.h3s.conn.cids.peer_cids == a.h3s.conn.cids.peer_cids,
        b.h3s.conn.v_phase_spec() == a.h3s.conn.v_phase_spec(),
        b.h3s.conn.v_updates_spec() == a.h3s.conn.v_updates_spec(),
    ensures
        qs_swept(a) ==> qs_swept(b),
{
    lemma_unfold_v_tokens_in_sync(a.h3s.conn);
    lemma_unfold_v_tokens_in_sync(b.h3s.conn);
    lemma_unfold_v_phase_spec(a.h3s.conn);
    lemma_unfold_v_phase_spec(b.h3s.conn);
}

/// `qs_left_kept` over the measure: it does not rise.
pub proof fn lemma_left_measure(a: SpecQuicServer, b: SpecQuicServer)
    requires
        qs_left_kept(a, b),
        qs_inv(b),
        a.h3s.conn.v_phase_spec() is Closed,
    ensures
        b.h3s.conn.v_phase_spec() is Closed,
        b.v_backlog_measure() <= a.v_backlog_measure(),
{
    reveal(qs_left_kept);
}

/// An ended, retired connection: it has no backlog exactly when nothing is left to free of it.
proof fn lemma_left_none(v: SpecQuicServer)
    requires
        conn_inv(v.h3s.conn),
        qs_inv(v),
        v.h3s.conn.v_phase_spec() is Closed,
        v.h3s.conn.v_closed_retired(),
    ensures
        v.v_has_backlog_spec() <==> conn_left(v.h3s.conn) > 0 || !h3s_h3_idle(v.h3s.h3),
{
    reveal(conn_left_ok);
    if h3_droppable(v.h3s.h3) {
        assert(v.h3s.h3.rstate.dom() =~= Set::<u64>::empty());
    }
}

/// A retired connection stays retired, and one without a backlog gets none back: the next pump drops it.
pub proof fn lemma_left_idle(a: SpecQuicServer, b: SpecQuicServer)
    requires
        qs_left_kept(a, b),
        conn_inv(a.h3s.conn) && qs_inv(a),
        conn_inv(b.h3s.conn) && qs_inv(b),
        a.h3s.conn.v_phase_spec() is Closed,
        a.h3s.conn.v_closed_retired(),
    ensures
        b.h3s.conn.v_closed_retired(),
        !a.v_has_backlog_spec() ==> !b.v_has_backlog_spec(),
{
    reveal(qs_left_kept);
    lemma_left_none(a);
    lemma_left_none(b);
}

/// Closed teardown: a retired connection with no record, and no 1-RTT space left to discard, has no backlog after a pump
/// and calls that leave no teardown.
pub proof fn lemma_pumped_out(q0: SpecQuicServer, q1: SpecQuicServer, q2: SpecQuicServer, now: u64, r: SpecRand, ev: Seq<AppEvent>,
    p: (nat, nat, nat))
    requires
        pump_step(q0, now, r, q1, ev, p),
        qs_left_kept(q1, q2),
        conn_inv(q0.h3s.conn) && qs_inv(q0),
        conn_inv(q2.h3s.conn) && qs_inv(q2),
        q0.h3s.conn.v_phase_spec() is Closed,
        q0.h3s.conn.v_closed_retired(),
        // nothing of loss recovery's is left to free
        quic::conn::v_rec_measure(q0.h3s.conn) == 0,
        !q2.h3s.conn.v_td_pending(),
    ensures
        !q2.v_has_backlog_spec(),
{
    lemma_left(q0, q1);
    lemma_left_trans(q0, q1, q2);
    assert(h3_droppable(q1.h3s.h3)) by {
        reveal(pump_step);
    }
    reveal(qs_left_kept);
    reveal(conn_left_ok);
    assert(!quic::conn::v_rec_left(q0.h3s.conn));
    assert(quic::conn::v_rec_measure(q2.h3s.conn) == 0);
    assert(q2.h3s.conn.v_phase_spec() is Closed && q2.h3s.conn.v_closed_retired());
    assert(!quic::conn::v_rec_backlog(q2.h3s.conn));
    assert(h3s_h3_idle(q1.h3s.h3)) by {
        assert(q1.h3s.h3.rstate.dom() =~= Set::<u64>::empty());
    }
    assert(q1.h3s.conn.v_closed_retired());
    assert(h3s_h3_idle(q2.h3s.h3));
    assert(h3_droppable(q2.h3s.h3));
}

} // verus!
