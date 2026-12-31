//! D1 (docs/master-theorem.md), over a connection's life: whatever call closed it, its record says why (`why_known`), at every later call
//! too. A transport close of ours is for a frame of the last packet processed, a packet refused that the log has, what the log says TLS
//! refused, or the AEAD's limits. `closing_why` is the same of one call; this is what the server's run composes.
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

use crate::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
use crate::api_spec::qs_ensures::qs_ensures_settle;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_held::log_ext;
use crate::api_spec::qs_link::{ends_told, lemma_ends_kept};
use crate::api_spec::qs_taken::{born_logged, closed_told, rx_ext, rx_logged};
use crate::api_spec::qs_view::*;
use crate::api_spec::tls_broke::*;
use crate::cids::*;
use crate::closing::lemma_close_kept;
use crate::closing_why::*;
use crate::glue::TlsCall;
use h3::message::SpecResponse;
use quic::api_spec::conn_vocab::unfold::{lemma_unfold_v_client_scid_spec, lemma_unfold_v_close_spec, lemma_unfold_v_out_log, lemma_unfold_v_phase_spec};
use quic::codes::{AEAD_LIMIT_REACHED, INTERNAL_ERROR};
#[cfg(verus_keep_ghost)]
use quic::conn::conn_table_stuck;
use quic::conn::{conn_cids_by, conn_close_kept, conn_why_kept, lemma_cids_by_trans, log_grown};
use quic::api_spec::h3s_compose::h3s_step_transmit;
use quic::datagram::{PathId, SpecOutDatagram};
use quic::h3_server_api::SendError;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::rfc_conn::{frame_ended, lemma_frame_ended_kept};
use crate::api_spec::tls_broke::closes_aead;
use crate::worn_out::*;
use quic::route::CidUpdate;
use quic::tp::TransportParams;

verus! {

/// The log has a packet refused with `code`.
pub open spec fn refused_in(log: Seq<TlsCall>, code: u64) -> bool {
    exists|i: int| 0 <= i < log.len() && (#[trigger] log[i] matches TlsCall::Bad { code: x, .. } && x == code)
}

/// What `v` records gives a reason for a transport close with `code`.
pub open spec fn reason_known(v: SpecQuicServer, code: u64) -> bool {
    reason_by((true, true), v, code)
}

/// So too, where `w` says that the glue had a reason of its own to close before the poll (`qs_aead_close`): the AEAD's limits
/// (RFC 9001 §6.6), or a full table of packets sent with a PATH_RESPONSE owed. The record has neither's counts any more.
pub open spec fn reason_by(w: (bool, bool), v: SpecQuicServer, code: u64) -> bool {
    ||| frame_ended(v.h3s.conn)
    ||| refused_in(v.log, code)
    ||| closed_by_tls(v)
    ||| w.0 && code == AEAD_LIMIT_REACHED
    ||| w.1 && code == INTERNAL_ERROR
}

/// `v` has ended, its close recorded, and the record gives the reason unless the close is the application's.
pub open spec fn reasoned(v: SpecQuicServer) -> bool {
    reasoned_by((true, true), v)
}

pub open spec fn reasoned_by(w: (bool, bool), v: SpecQuicServer) -> bool {
    &&& !(v.h3s.conn.v_phase_spec() is Open)
    &&& v.h3s.conn.v_close_spec() matches Some((app, c, y)) && y.len() == 0 && (app || reason_by(w, v, c))
}

/// If `v` is closing with a transport error, its record gives the reason; and it does if `b`, whatever became of `v` since.
#[verifier::opaque]
pub open spec fn why_so(b: bool, w: (bool, bool), v: SpecQuicServer) -> bool {
    b || v.h3s.conn.v_phase_spec() is Closing ==> reasoned_by(w, v)
}

/// If `v` is closing with a transport error, its record gives the reason.
pub open spec fn why_known(v: SpecQuicServer) -> bool {
    why_so(false, (true, true), v)
}

/// An ended connection whose log and TLS stay keeps the reason.
proof fn lemma_ended_known(b: bool, w: (bool, bool), o: SpecQuicServer, n: SpecQuicServer)
    requires
        why_so(b, w, o),
        !(o.h3s.conn.v_phase_spec() is Open),
        end_kept(o, n),
        n.log == o.log,
        n.tls == o.tls,
    ensures
        why_so(b, w, n),
{
    reveal(why_so);
    let (a, b) = (o.h3s.conn, n.h3s.conn);
    lemma_unfold_v_out_log(a);
    lemma_unfold_v_out_log(b);
    lemma_unfold_v_client_scid_spec(a);
    lemma_unfold_v_client_scid_spec(b);
    if frame_ended(a) {
        lemma_frame_ended_kept(a, b);
    }
    reveal(closed_by_tls);
}

/// A step that neither packets nor TLS closed.
pub proof fn lemma_aside_known(b: bool, w: (bool, bool), o: SpecQuicServer, n: SpecQuicServer)
    requires
        why_so(b, w, o),
        aside_told(o, n),
        closes_aead(o, n) ==> w.0,
    ensures
        why_so(b, w, n),
{
    reveal(aside_told);
    if o.h3s.conn.v_phase_spec() is Open {
        reveal(why_so);
    } else {
        lemma_ended_known(b, w, o, n);
    }
}

/// A datagram's packets.
pub proof fn lemma_rx_known(b: bool, w: (bool, bool), o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>)
    requires
        why_so(b, w, o),
        rx_logged(o, n, d),
        end_kept(o, n),
        n.tls == o.tls,
    ensures
        why_so(b, w, n),
{
    reveal(rx_logged);
    if o.h3s.conn.v_phase_spec() is Open {
        reveal(why_so);
        reveal(closed_told);
    } else {
        lemma_ended_known(b, w, o, n);
    }
}

/// What TLS does with the CRYPTO bytes.
pub proof fn lemma_tls_known(b: bool, w: (bool, bool), o: SpecQuicServer, n: SpecQuicServer)
    requires
        why_so(b, w, o),
        tls_told(o, n),
    ensures
        why_so(b, w, n),
{
    reveal(tls_told);
    if o.h3s.conn.v_phase_spec() is Open {
        reveal(why_so);
        reveal(closed_by_tls);
    } else {
        lemma_ended_known(b, w, o, n);
    }
}

/// The AEAD limits' step is aside.
pub proof fn lemma_aead_aside(o: SpecQuicServer, n: SpecQuicServer, now: u64)
    requires
        qs_aead_close(o, n, now),
    ensures
        aside_told(o, n),
        closes_aead(o, n) ==> qs_close_due(o, now),
{
    reveal(aside_told);
    crate::qsg::kp::lemma_aead_close_kept(o, n, now);
    if o.h3s.conn.v_phase_spec() is Open && n.h3s.conn.v_phase_spec() is Closing {
        lemma_aead_why(o, n, now);
    }
}

/// `settle` closes for h3's reasons alone.
pub proof fn lemma_settle_aside(o: SpecQuicServer, n: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_ensures_settle(o, n, Seq::empty(), ev),
    ensures
        aside_told(o, n),
        !closes_aead(o, n),
{
    reveal(aside_told);
    lemma_settle_cids(o, n, Seq::empty(), ev);
    if o.h3s.conn.v_phase_spec() is Open && n.h3s.conn.v_phase_spec() is Closing {
        let code = lemma_settle_why(o, n, ev);
    }
}

// ---- the calls -------------------------------------------------------------------------------------------------------

/// The refeed, from `s2` to `s3c`.
proof fn lemma_refed_known(b: bool, w: (bool, bool), s2: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, s2b: SpecQuicServer, s3: SpecQuicServer,
    s3c: SpecQuicServer)
    requires
        why_so(b, w, s2),
        quic::api_spec::p4d_pipe::h3s_step_refeed_kp(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, rand, s2b.h3s, s2b.kp,
            s2b.failed_lh),
        rx_logged(s2, s2b, d),
        s2b.tls == s2.tls,
        tls_told(s2b, s3),
        qs_aead_close(s3, s3c, now),
        is_open(s3) && qs_close_due(s3, now) ==> w.0,
    ensures
        why_so(b, w, s3c),
{
    lemma_refeed_cids(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, rand, s2b.h3s, s2b.kp, s2b.failed_lh);
    lemma_rx_known(b, w, s2, s2b, d);
    lemma_tls_known(b, w, s2b, s3);
    lemma_aead_aside(s3, s3c, now);
    lemma_aside_known(b, w, s3, s3c);
}

#[verifier::spinoff_prover]
proof fn lemma_receive_known(b: bool, w: (bool, bool), old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        why_so(b, w, old),
        receive_step(old, d, path, now, r, new, ev),
        is_open(old) && due_cause(old, new, pkts_from(d, 0)) ==> w.0,
    ensures
        why_so(b, w, new),
{
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_receive_mid_spent(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_pipe_cids(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, r.conn, s1.h3s, s1.kp, s1.failed_lh);
    lemma_rx_known(b, w, old, s1, d);
    lemma_tls_known(b, w, s1, s2);
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        lemma_refed_known(b, w, s2, d, path, now, r.refeed, s2b, s3, s3c);
    } else {
        lemma_aead_aside(s3, s3c, now);
        lemma_aside_known(b, w, s3, s3c);
    }
    let s4 = SpecQuicServer { stash: new.stash, ..s3c };
    lemma_stash_known(b, w, s3c, s4);
    lemma_settle_aside(s4, new, ev);
    lemma_aside_known(b, w, s4, new);
}

/// The token at a datagram's end drained a connection that a packet of it had closed for an error first: its record says why all the same.
#[verifier::spinoff_prover]
pub proof fn lemma_drain_known(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
        is_open(old),
        new.h3s.conn.v_phase_spec() is Draining,
        new.h3s.conn.v_close_spec() is Some,
        !crate::resets::peer_closed(old.h3s.conn, new.h3s.conn),
    ensures
        reasoned_by((false, false), new),
        new.h3s.conn.v_close_spec() matches Some((app, _, _)) && !app,
{
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_receive_mid_spent(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_pipe_cids(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, r.conn, s1.h3s, s1.kp, s1.failed_lh);
    crate::resets::lemma_drained_pass(old, d, path, now, r.conn, s1);
    crate::resets::lemma_receive_rest(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    let (a, c, e) = (old.h3s.conn, s1.h3s.conn, new.h3s.conn);
    assert(c.v_phase_spec() is Draining && !crate::resets::peer_closed(a, c));
    assert(c.v_close_spec() == e.v_close_spec());
    reveal(rx_logged);
    assert(why_so(true, (false, false), s1) && (c.v_close_spec() matches Some((app, _, _)) && !app)) by {
        reveal(why_so);
        reveal(closed_told);
    }
    lemma_tls_known(true, (false, false), s1, s2);
    crate::resets::lemma_drained_tls(s1, s2, now, r, feed_max(d));
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        crate::resets::lemma_drained_refed(s2, d, path, now, r, s2b, s3, feed_max(d));
        lemma_refed_known(true, (false, false), s2, d, path, now, r.refeed, s2b, s3, s3c);
    } else {
        lemma_aead_aside(s3, s3c, now);
        lemma_aside_known(true, (false, false), s3, s3c);
    }
    let s4 = SpecQuicServer { stash: new.stash, ..s3c };
    lemma_stash_known(true, (false, false), s3c, s4);
    lemma_settle_aside(s4, new, ev);
    lemma_aside_known(true, (false, false), s4, new);
    reveal(why_so);
}

/// The datagram kept for later says nothing of a close.
proof fn lemma_stash_known(b: bool, w: (bool, bool), o: SpecQuicServer, n: SpecQuicServer)
    requires
        why_so(b, w, o),
        n.h3s == o.h3s,
        n.log == o.log,
        n.tls == o.tls,
    ensures
        why_so(b, w, n),
{
    reveal(why_so);
    reveal(closed_by_tls);
}

#[verifier::spinoff_prover]
proof fn lemma_pump_known(b: bool, w: (bool, bool), old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, p: (nat, nat, nat))
    requires
        why_so(b, w, old),
        pump_step(old, now, r, new, ev, p),
        is_open(old) && due_cause(old, new, 0) ==> w.0,
    ensures
        why_so(b, w, new),
{
    reveal(pump_step);
    let (s2, s2b, s3, s3c) = choose|s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer|
        #[trigger] pump_mid_kp(old, now, r, new, s2, s2b, s3, s3c);
    lemma_pump_mid_spent(old, now, r, new, s2, s2b, s3, s3c);
    lemma_tls_known(b, w, old, s2);
    if pump_refeeds(old, s2) {
        lemma_refed_known(b, w, s2, old.stash->Some_0.0, old.stash->Some_0.1, now, r.refeed, s2b, s3, s3c);
    } else {
        lemma_stash_known(b, w, s2, s3c);
    }
    lemma_aside_known(b, w, s3c, new);
}

/// The connection just accepted.
proof fn lemma_born_ends(s1: SpecQuicServer, d: Seq<u8>)
    requires
        born_logged(s1, d),
    ensures
        s1.log.len() > 1,
        quic::rfc_conn::ends_of(s1.h3s.conn).cs == crate::api_spec::qs_acts::scid_of(s1.log),
{
    reveal(born_logged);
    reveal(crate::api_spec::qs_taken::first_entry);
    lemma_unfold_v_client_scid_spec(s1.h3s.conn);
}

proof fn lemma_accept_ends(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>,
    k: Seq<Option<quic::aead::SpecKeyPair>>, c: quic::api_spec::conn_view::SpecConn, s1: SpecQuicServer, s2: SpecQuicServer)
    requires
        accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2),
    ensures
        ends_told(q),
{
    reveal(accept_mid_kp);
    assert(ends_told(s1)) by {
        lemma_born_ends(s1, d);
        reveal(ends_told);
    }
    lemma_settle_cids(s2, q, Seq::empty(), ev);
    lemma_cids_by_trans(c, s2.h3s.conn, q.h3s.conn, qs_rand_cids(r));
    lemma_ends_kept(s1, q);
}

/// `accept`: the connection's record starts with the packet it was made for.
#[verifier::spinoff_prover]
pub proof fn lemma_accept_known(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        why_told(q),
        why_so(false, (false, false), q),
{
    reveal(accepted_ok);
    let (k, c, s1, s2) = choose|k: Seq<Option<quic::aead::SpecKeyPair>>, c: quic::api_spec::conn_view::SpecConn, s1: SpecQuicServer,
        s2: SpecQuicServer| #[trigger] accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2);
    reveal(accept_mid_kp);
    assert(why_so(false, (false, false), s1)) by {
        reveal(born_logged);
        reveal(closed_told);
        reveal(why_so);
    }
    lemma_tls_known(false, (false, false), s1, s2);
    lemma_settle_aside(s2, q, ev);
    lemma_aside_known(false, (false, false), s2, q);
    lemma_accept_ends(d, path, now, r, tp, q, ev, k, c, s1, s2);
    lemma_why_more(false, (false, false), (true, true), q);
}

/// Every other call, once it is known to close for no transport error but the AEAD's.
proof fn lemma_call_known(b: bool, w: (bool, bool), old: SpecQuicServer, new: SpecQuicServer)
    requires
        why_so(b, w, old),
        conn_why_kept(old.h3s.conn, new.h3s.conn),
        log_grown(old.v_conn_spec().v_out_log(), new.v_conn_spec().v_out_log()),
        new.log == old.log,
        new.tls == old.tls,
        closes_aead(old, new) ==> w.0,
        old.h3s.conn.v_phase_spec() is Open && new.h3s.conn.v_phase_spec() is Closing ==> closing_with(new.h3s.conn, false, AEAD_LIMIT_REACHED)
            || exists|c: u64| #[trigger] closing_with(new.h3s.conn, true, c),
    ensures
        why_so(b, w, new),
        end_kept(old, new),
        new.log == old.log,
        new.tls == old.tls,
{
    assert(aside_told(old, new)) by {
        reveal(aside_told);
    }
    lemma_aside_known(b, w, old, new);
}

pub proof fn lemma_timeout_known(b: bool, w: (bool, bool), old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        why_so(b, w, old),
        timeout_step(old, now, rand, new, ev),
    ensures
        why_so(b, w, new),
        end_kept(old, new),
        new.log == old.log,
        new.tls == old.tls,
{
    lemma_issues_timeout(old, now, rand, new, ev);
    lemma_timeout_why(old, now, rand, new, ev);
    reveal(timeout_step);
    lemma_call_known(b, w, old, new);
}

pub proof fn lemma_reset_known(b: bool, w: (bool, bool), old: SpecQuicServer, d: Seq<u8>, now: u64, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        why_so(b, w, old),
        qs_reset_step(old, d, now, new, ev),
    ensures
        why_so(b, w, new),
        end_kept(old, new),
        new.log == old.log,
        new.tls == old.tls,
{
    lemma_issues_reset(old, d, now, new, ev);
    lemma_reset_why(old, d, now, new, ev);
    reveal(qs_reset_step);
    lemma_call_known(b, w, old, new);
}

#[verifier::spinoff_prover]
pub proof fn lemma_transmit_known(b: bool, w: (bool, bool), old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        why_so(b, w, old),
        transmit_step(old, now, new, p, o),
        is_open(old) && tx_cause(old, qs_updated(old, now, p is Some), new) ==> w.0,
        is_open(old) && conn_table_stuck(old.h3s.conn) ==> w.1,
    ensures
        why_so(b, w, new),
        end_kept(old, new),
        new.log == old.log,
        new.tls == old.tls,
{
    lemma_issues_transmit(old, now, new, p, o);
    lemma_transmit_why(old, now, new, p, o);
    lemma_transmit_spent(old, now, new, p, o);
    crate::keys_run::lemma_tx_log(old, now, new, p, o);
    if old.h3s.conn.v_phase_spec() is Open && new.h3s.conn.v_phase_spec() is Closing && closing_with(new.h3s.conn, false, INTERNAL_ERROR) {
        // the close for a full table: the call's own ground
        assert(conn_table_stuck(old.h3s.conn));
        reveal(why_so);
    } else {
        lemma_call_known(b, w, old, new);
    }
}

/// The calls that receive nothing and wait for nothing.
pub open spec fn app_call(old: SpecQuicServer, new: SpecQuicServer) -> bool {
    ||| exists|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(old, new, out)
    ||| qs_retire_step(old, new)
    ||| crate::api::qs_count_step(old, new)
    ||| exists|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, ev)
    ||| exists|now: u64| #[trigger] qs_end_step(old, new, now)
    ||| exists|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
        respond_step(old, id, resp, fin, new, e, x)
    ||| exists|id: u64, data: Seq<u8>, fin: bool, e: Seq<AppEvent>, x: Result<usize, SendError>| #[trigger]
        send_body_step(old, id, data, fin, new, e, x)
}

#[verifier::spinoff_prover]
pub proof fn lemma_app_known(b: bool, w: (bool, bool), old: SpecQuicServer, new: SpecQuicServer)
    requires
        why_so(b, w, old),
        app_call(old, new),
    ensures
        why_so(b, w, new),
        end_kept(old, new),
        new.log == old.log,
        new.tls == old.tls,
{
    lemma_no_close(old, new);
    if exists|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(old, new, out) {
        lemma_unfold_v_phase_spec(old.h3s.conn);
        lemma_unfold_v_phase_spec(new.h3s.conn);
        lemma_unfold_v_close_spec(old.h3s.conn);
        lemma_unfold_v_close_spec(new.h3s.conn);
        lemma_unfold_v_out_log(old.h3s.conn);
        lemma_unfold_v_out_log(new.h3s.conn);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_closes(old.h3s.conn);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_closes(new.h3s.conn);
    } else if qs_retire_step(old, new) {
        lemma_issues_retire(old, new);
    } else if crate::api::qs_count_step(old, new) {
        crate::cids::lemma_issues_count(old, new);
    } else if exists|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, ev) {
        let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, ev);
        lemma_issues_goaway(old, new, ev);
    } else if exists|now: u64| #[trigger] qs_end_step(old, new, now) {
        let now = choose|now: u64| #[trigger] qs_end_step(old, new, now);
        lemma_issues_end(old, new, now);
        lemma_end_why(old, new, now);
    } else if exists|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
        respond_step(old, id, resp, fin, new, e, x) {
        let (id, resp, fin, e, x) = choose|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
            respond_step(old, id, resp, fin, new, e, x);
        lemma_issues_respond(old, id, resp, fin, new, e, x);
        reveal(respond_step);
    } else {
        let (id, data, fin, e, x) = choose|id: u64, data: Seq<u8>, fin: bool, e: Seq<AppEvent>, x: Result<usize, SendError>| #[trigger]
            send_body_step(old, id, data, fin, new, e, x);
        lemma_issues_body(old, id, data, fin, new, e, x);
        reveal(send_body_step);
    }
    lemma_call_known(b, w, old, new);
}

/// `new` is `old` after one call.
pub open spec fn one_call(old: SpecQuicServer, new: SpecQuicServer) -> bool {
    ||| exists|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger] receive_step(old, d, path, now, r, new, ev)
    ||| exists|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, now, rand, new, ev)
    ||| exists|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger] pump_step(old, now, r, new, ev, p)
    ||| exists|d: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, now, new, ev)
    ||| exists|now: u64, p: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(old, now, new, p, o)
    ||| app_call(old, new)
}

/// More is known of the limits.
pub proof fn lemma_why_more(b: bool, w: (bool, bool), w2: (bool, bool), v: SpecQuicServer)
    requires
        why_so(b, w, v),
        w.0 ==> w2.0,
        w.1 ==> w2.1,
    ensures
        why_so(b, w2, v),
{
    reveal(why_so);
}

/// `new` is `old` after one call that sends nothing; `n` is the packets of the datagram that it took, if any.
pub open spec fn called(old: SpecQuicServer, new: SpecQuicServer, n: nat) -> bool {
    ||| exists|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger] receive_step(old, d, path, now, r, new, ev) && n
        == pkts_from(d, 0)
    ||| n == 0 && exists|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger] pump_step(old, now, r, new, ev, p)
    ||| n == 0 && exists|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, now, rand, new, ev)
    ||| n == 0 && exists|d: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, now, new, ev)
    ||| n == 0 && app_call(old, new)
}

/// Such a call: what it adds to the counts, and that it closed for the AEAD's limits only for `due_cause`.
#[verifier::spinoff_prover]
pub proof fn lemma_spend_step(w: (bool, bool), old: SpecQuicServer, new: SpecQuicServer, n: nat)
    requires
        why_so(false, w, old),
        called(old, new, n),
        is_open(old) && due_cause(old, new, n) ==> w.0,
    ensures
        why_so(false, w, new),
        is_open(new) ==> is_open(old) && reach(new) <= reach(old) + n,
        over_kept(old, new),
        seals_none(old.kp, new.kp),
{
    if exists|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger] receive_step(old, d, path, now, r, new, ev) && n
        == pkts_from(d, 0) {
        let (d, path, now, r, ev) = choose|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger]
            receive_step(old, d, path, now, r, new, ev) && n == pkts_from(d, 0);
        lemma_receive_known(false, w, old, d, path, now, r, new, ev);
        lemma_receive_spent(old, d, path, now, r, new, ev);
    } else if exists|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger] pump_step(old, now, r, new, ev, p) {
        let (now, r, ev, p) = choose|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger]
            pump_step(old, now, r, new, ev, p);
        lemma_pump_known(false, w, old, now, r, new, ev, p);
        lemma_pump_spent(old, now, r, new, ev, p);
    } else {
        lemma_other_spent(old, new);
        if exists|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, now, rand, new, ev) {
            let (now, rand, ev) = choose|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, now, rand, new, ev);
            lemma_timeout_known(false, w, old, now, rand, new, ev);
        } else if exists|d: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, now, new, ev) {
            let (d, now, ev) = choose|d: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, now, new, ev);
            lemma_reset_known(false, w, old, d, now, new, ev);
        } else {
            lemma_app_known(false, w, old, new);
        }
    }
}

/// What every connection's record says at every moment: why it closed, and what the client's close is judged by.
pub open spec fn why_told(v: SpecQuicServer) -> bool {
    why_known(v) && ends_told(v)
}

proof fn lemma_receive_ext(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        log_ext(old.log, new.log),
{
    reveal(receive_step);
    reveal(crate::api_spec::qs_heard::log_by);
}

proof fn lemma_pump_ext(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, p: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, p),
    ensures
        log_ext(old.log, new.log),
        new.tls.tp == old.tls.tp,
{
    reveal(pump_step);
    reveal(crate::api_spec::qs_heard::log_by);
}

/// A call that takes no datagram and feeds TLS nothing logs nothing but a key change.
#[verifier::spinoff_prover]
proof fn lemma_rest_ext(old: SpecQuicServer, new: SpecQuicServer)
    requires
        app_call(old, new) || (exists|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, now, rand, new, ev))
            || (exists|d: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, now, new, ev)) || (exists|
            now: u64,
            p: Option<PathId>,
            o: Seq<u8>,
        | #[trigger] transmit_step(old, now, new, p, o)),
    ensures
        log_ext(old.log, new.log),
{
    reveal(log_ext);
    if exists|now: u64, p: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(old, now, new, p, o) {
        reveal(transmit_step);
        reveal(qs_tx_kp);
        reveal(crate::api_spec::qs_heard::log_by);
    } else {
        reveal(timeout_step);
        reveal(qs_reset_step);
        reveal(respond_step);
        reveal(send_body_step);
    }
}

/// Every `QuicServerApi` step's log goes on.
pub proof fn lemma_call_ext(old: SpecQuicServer, new: SpecQuicServer)
    requires
        one_call(old, new),
    ensures
        log_ext(old.log, new.log),
{
    assert(old.log == new.log ==> log_ext(old.log, new.log)) by { reveal(log_ext) }
    if exists|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger] receive_step(old, d, path, now, r, new, ev) {
        let (d, path, now, r, ev) = choose|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger]
            receive_step(old, d, path, now, r, new, ev);
        lemma_receive_ext(old, d, path, now, r, new, ev);
    } else if exists|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger] pump_step(old, now, r, new, ev, p) {
        let (now, r, ev, p) = choose|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger]
            pump_step(old, now, r, new, ev, p);
        lemma_pump_ext(old, now, r, new, ev, p);
    } else {
        lemma_rest_ext(old, new);
    }
}

/// Every `QuicServerApi` step keeps it, and says when the packets it took came (`conn_why_kept`).
#[verifier::spinoff_prover]
pub proof fn lemma_known_step(old: SpecQuicServer, new: SpecQuicServer)
    requires
        why_told(old),
        one_call(old, new),
    ensures
        why_told(new),
        conn_why_kept(old.h3s.conn, new.h3s.conn),
        log_ext(old.log, new.log),
        reasoned(old) ==> reasoned(new),
{
    let (b, w) = (reasoned(old), (true, true));
    assert(why_so(b, w, old)) by {
        reveal(why_so);
    }
    lemma_close_kept(old, new);
    assert(old.log == new.log ==> log_ext(old.log, new.log)) by {
        reveal(log_ext);
    }
    if exists|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger] receive_step(old, d, path, now, r, new, ev) {
        let (d, path, now, r, ev) = choose|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger]
            receive_step(old, d, path, now, r, new, ev);
        lemma_receive_known(b, w, old, d, path, now, r, new, ev);
        lemma_issues_receive(old, d, path, now, r, new, ev);
        lemma_receive_ext(old, d, path, now, r, new, ev);
    } else if exists|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, now, rand, new, ev) {
        let (now, rand, ev) = choose|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, now, rand, new, ev);
        lemma_timeout_known(b, w, old, now, rand, new, ev);
    } else if exists|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger] pump_step(old, now, r, new, ev, p) {
        let (now, r, ev, p) = choose|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger]
            pump_step(old, now, r, new, ev, p);
        lemma_pump_known(b, w, old, now, r, new, ev, p);
        lemma_pump_ext(old, now, r, new, ev, p);
    } else if exists|d: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, now, new, ev) {
        let (d, now, ev) = choose|d: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, now, new, ev);
        lemma_reset_known(b, w, old, d, now, new, ev);
    } else if exists|now: u64, p: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(old, now, new, p, o) {
        let (now, p, o) = choose|now: u64, p: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(old, now, new, p, o);
        lemma_transmit_known(b, w, old, now, new, p, o);
    } else {
        lemma_app_known(b, w, old, new);
    }
    lemma_ends_kept(old, new);
    reveal(why_so);
}

/// A datagram with a CONNECTION_CLOSE comes of a connection that has ended for a reason its record gives.
#[verifier::spinoff_prover]
pub proof fn lemma_close_reasoned(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        why_told(old),
        transmit_step(old, now, new, p, o),
        p is Some,
        !quic::conn::no_close(new.h3s.conn.v_out_log().last()),
    ensures
        reasoned(new),
{
    assert(one_call(old, new));
    lemma_known_step(old, new);
    if !reasoned(old) {
        reveal(transmit_step);
        let i = qs_updated(old, now, p is Some);
        let m = choose|m: SpecQuicServer| #[trigger] qs_poll_close(i, m, now) && qs_tx_kp(m, now, new, p, o);
        reveal(qs_tx_kp);
        let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg) && (p is Some <==> dg is Some) && (
        dg matches Some(x) ==> p == Some(x.path));
        reveal(h3s_step_transmit);
        let d = dg->0;
        let (c, n) = (m.h3s.conn, new.h3s.conn);
        assert(n.v_out_log().last() == d);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_transmit_ok(c, n, d);
        assert(!(c.v_phase_spec() is Open));
        assert(c.v_phase_spec() is Closing);
        // `old` is Open, or it would be Closing, and `reasoned`
        assert(old.h3s.conn.v_phase_spec() is Open) by {
            reveal(why_so);
        }
        assert(conn_close_kept(c, n));
    }
}

/// A datagram with a CONNECTION_CLOSE is a closing connection's.
#[verifier::spinoff_prover]
proof fn lemma_close_from(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        transmit_step(old, now, new, p, o),
        p is Some,
        !quic::conn::no_close(new.h3s.conn.v_out_log().last()),
    ensures
        !(old.h3s.conn.v_phase_spec() is Open) ==> old.h3s.conn.v_phase_spec() is Closing,
        old.h3s.conn.v_phase_spec() is Open ==> !(new.h3s.conn.v_phase_spec() is Open) && (new.h3s.conn.v_close_spec() matches Some((app, c, y))
            && y.len() == 0 && (qs_close_due(qs_updated(old, now, true), now) && c == AEAD_LIMIT_REACHED || conn_table_stuck(old.h3s.conn) && c == INTERNAL_ERROR)),
{
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_poll_close(i, m, now) && qs_tx_kp(m, now, new, p, o);
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg) && (p is Some <==> dg is Some) && (
    dg matches Some(x) ==> p == Some(x.path));
    reveal(h3s_step_transmit);
    let d = dg->0;
    let (c, n) = (m.h3s.conn, new.h3s.conn);
    assert(n.v_out_log().last() == d);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_transmit_ok(c, n, d);
    assert(!(c.v_phase_spec() is Open));
    assert(c.v_phase_spec() is Closing);
    assert(conn_close_kept(c, n));
}

/// So too, by whether the AEAD's limits gave a reason to close (`tx_cause`).
pub proof fn lemma_close_by(w: (bool, bool), old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        why_so(false, w, old),
        is_open(old) && tx_cause(old, qs_updated(old, now, p is Some), new) ==> w.0,
        is_open(old) && conn_table_stuck(old.h3s.conn) ==> w.1,
        transmit_step(old, now, new, p, o),
        p is Some,
        !quic::conn::no_close(new.h3s.conn.v_out_log().last()),
    ensures
        reasoned_by(w, new),
{
    hide(tx_cause);
    lemma_close_from(old, now, new, p, o);
    if old.h3s.conn.v_phase_spec() is Open {
        lemma_transmit_spent(old, now, new, p, o);
    } else {
        assert(why_so(true, w, old)) by {
            reveal(why_so);
        }
        lemma_transmit_known(true, w, old, now, new, p, o);
        reveal(why_so);
    }
}

} // verus!
