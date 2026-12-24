//! D1 (docs/master-theorem.md), over a connection's life: whatever call closed it, its record says why (`why_known`), at every later call
//! too. A transport close of ours is for a frame of the last packet processed, a packet refused that the log has, what the log says TLS
//! refused, or the AEAD's limits. `closing_why` is the same of one call; this is what the server's run composes.
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

use crate::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
use crate::api_spec::qs_ensures::qs_ensures_settle;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_taken::{born_logged, closed_told, rx_logged};
use crate::api_spec::qs_view::*;
use crate::api_spec::tls_broke::*;
use crate::cids::*;
use crate::closing_why::*;
use crate::glue::TlsCall;
use h3::message::SpecResponse;
use quic::api_spec::conn_vocab::unfold::{lemma_unfold_v_client_scid_spec, lemma_unfold_v_close_spec, lemma_unfold_v_out_log, lemma_unfold_v_phase_spec};
use quic::codes::AEAD_LIMIT_REACHED;
use quic::conn::{conn_cids_by, conn_why_kept, log_grown};
use quic::datagram::PathId;
use quic::h3_server_api::SendError;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::rfc_conn::{frame_ended, lemma_frame_ended_kept};
use quic::route::CidUpdate;
use quic::tp::TransportParams;

verus! {

/// The log has a packet refused with `code`.
pub open spec fn refused_in(log: Seq<TlsCall>, code: u64) -> bool {
    exists|i: int| 0 <= i < log.len() && (#[trigger] log[i] matches TlsCall::Bad { code: x, .. } && x == code)
}

/// What `v` records gives a reason for a transport close with `code`.
pub open spec fn reason_known(v: SpecQuicServer, code: u64) -> bool {
    ||| frame_ended(v.h3s.conn)
    ||| refused_in(v.log, code)
    ||| closed_by_tls(v)
    ||| code == AEAD_LIMIT_REACHED
}

/// If `v` is closing with a transport error, its record gives the reason.
#[verifier::opaque]
pub open spec fn why_known(v: SpecQuicServer) -> bool {
    v.h3s.conn.v_phase_spec() is Closing ==> (v.h3s.conn.v_close_spec() matches Some((app, c, _)) && (app || reason_known(v, c)))
}

/// An ended connection whose log and TLS stay keeps the reason.
#[verifier::spinoff_prover]
proof fn lemma_ended_known(o: SpecQuicServer, n: SpecQuicServer)
    requires
        why_known(o),
        !(o.h3s.conn.v_phase_spec() is Open),
        end_kept(o, n),
        n.log == o.log,
        n.tls == o.tls,
    ensures
        why_known(n),
{
    reveal(why_known);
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
pub proof fn lemma_aside_known(o: SpecQuicServer, n: SpecQuicServer)
    requires
        why_known(o),
        aside_told(o, n),
    ensures
        why_known(n),
{
    reveal(aside_told);
    if o.h3s.conn.v_phase_spec() is Open {
        reveal(why_known);
    } else {
        lemma_ended_known(o, n);
    }
}

/// A datagram's packets.
proof fn lemma_rx_known(o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>)
    requires
        why_known(o),
        rx_logged(o, n, d),
        end_kept(o, n),
        n.tls == o.tls,
    ensures
        why_known(n),
{
    reveal(rx_logged);
    if o.h3s.conn.v_phase_spec() is Open {
        reveal(why_known);
        reveal(closed_told);
    } else {
        lemma_ended_known(o, n);
    }
}

/// What TLS does with the CRYPTO bytes.
proof fn lemma_tls_known(o: SpecQuicServer, n: SpecQuicServer)
    requires
        why_known(o),
        tls_told(o, n),
    ensures
        why_known(n),
{
    reveal(tls_told);
    if o.h3s.conn.v_phase_spec() is Open {
        reveal(why_known);
        reveal(closed_by_tls);
    } else {
        lemma_ended_known(o, n);
    }
}

/// The AEAD limits' step is aside.
pub proof fn lemma_aead_aside(o: SpecQuicServer, n: SpecQuicServer, now: u64)
    requires
        qs_aead_close(o, n, now),
    ensures
        aside_told(o, n),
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
{
    reveal(aside_told);
    lemma_settle_cids(o, n, Seq::empty(), ev);
    if o.h3s.conn.v_phase_spec() is Open && n.h3s.conn.v_phase_spec() is Closing {
        let code = lemma_settle_why(o, n, ev);
    }
}

// ---- the calls -------------------------------------------------------------------------------------------------------

/// The refeed, from `s2` to `s3c`.
#[verifier::spinoff_prover]
proof fn lemma_refed_known(s2: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, s2b: SpecQuicServer, s3: SpecQuicServer,
    s3c: SpecQuicServer)
    requires
        why_known(s2),
        quic::api_spec::p4d_pipe::h3s_step_refeed_kp(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, rand, s2b.h3s, s2b.kp,
            s2b.failed_lh),
        rx_logged(s2, s2b, d),
        s2b.tls == s2.tls,
        tls_told(s2b, s3),
        qs_aead_close(s3, s3c, now),
    ensures
        why_known(s3c),
{
    lemma_refeed_cids(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, rand, s2b.h3s, s2b.kp, s2b.failed_lh);
    lemma_rx_known(s2, s2b, d);
    lemma_tls_known(s2b, s3);
    lemma_aead_aside(s3, s3c, now);
    lemma_aside_known(s3, s3c);
}

#[verifier::spinoff_prover]
proof fn lemma_receive_known(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        why_known(old),
        receive_step(old, d, path, now, r, new, ev),
    ensures
        why_known(new),
{
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_pipe_cids(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, r.conn, s1.h3s, s1.kp, s1.failed_lh);
    lemma_rx_known(old, s1, d);
    lemma_tls_known(s1, s2);
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        lemma_refed_known(s2, d, path, now, r.refeed, s2b, s3, s3c);
    } else {
        lemma_aead_aside(s3, s3c, now);
        lemma_aside_known(s3, s3c);
    }
    let s4 = SpecQuicServer { stash: new.stash, ..s3c };
    lemma_stash_known(s3c, s4);
    lemma_settle_aside(s4, new, ev);
    lemma_aside_known(s4, new);
}

/// The datagram kept for later says nothing of a close.
proof fn lemma_stash_known(o: SpecQuicServer, n: SpecQuicServer)
    requires
        why_known(o),
        n.h3s == o.h3s,
        n.log == o.log,
        n.tls == o.tls,
    ensures
        why_known(n),
{
    reveal(why_known);
    reveal(closed_by_tls);
}

#[verifier::spinoff_prover]
proof fn lemma_pump_known(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, p: (nat, nat, nat))
    requires
        why_known(old),
        pump_step(old, now, r, new, ev, p),
    ensures
        why_known(new),
{
    reveal(pump_step);
    let (s2, s2b, s3, s3c) = choose|s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer|
        #[trigger] pump_mid_kp(old, now, r, new, s2, s2b, s3, s3c);
    lemma_tls_known(old, s2);
    if pump_refeeds(old, s2) {
        lemma_refed_known(s2, old.stash->Some_0.0, old.stash->Some_0.1, now, r.refeed, s2b, s3, s3c);
    } else {
        lemma_stash_known(s2, s3c);
    }
    lemma_aside_known(s3c, new);
}

/// `accept`: the connection's record starts with the packet it was made for.
#[verifier::spinoff_prover]
pub proof fn lemma_accept_known(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        why_known(q),
{
    reveal(accepted_ok);
    let (k, c, s1, s2) = choose|k: Seq<Option<quic::aead::SpecKeyPair>>, c: quic::api_spec::conn_view::SpecConn, s1: SpecQuicServer,
        s2: SpecQuicServer| #[trigger] accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2);
    reveal(accept_mid_kp);
    assert(why_known(s1)) by {
        reveal(born_logged);
        reveal(closed_told);
        reveal(why_known);
    }
    lemma_tls_known(s1, s2);
    lemma_settle_aside(s2, q, ev);
    lemma_aside_known(s2, q);
}

/// Every other call, once it is known to close for no transport error but the AEAD's.
proof fn lemma_call_known(old: SpecQuicServer, new: SpecQuicServer)
    requires
        why_known(old),
        conn_why_kept(old.h3s.conn, new.h3s.conn),
        log_grown(old.v_conn_spec().v_out_log(), new.v_conn_spec().v_out_log()),
        new.log == old.log,
        new.tls == old.tls,
        old.h3s.conn.v_phase_spec() is Open && new.h3s.conn.v_phase_spec() is Closing ==> closing_with(new.h3s.conn, false, AEAD_LIMIT_REACHED)
            || exists|c: u64| #[trigger] closing_with(new.h3s.conn, true, c),
    ensures
        why_known(new),
{
    assert(aside_told(old, new)) by {
        reveal(aside_told);
    }
    lemma_aside_known(old, new);
}

#[verifier::spinoff_prover]
proof fn lemma_timeout_known(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        why_known(old),
        timeout_step(old, now, rand, new, ev),
    ensures
        why_known(new),
{
    lemma_issues_timeout(old, now, rand, new, ev);
    lemma_timeout_why(old, now, rand, new, ev);
    reveal(timeout_step);
    lemma_call_known(old, new);
}

#[verifier::spinoff_prover]
proof fn lemma_reset_known(old: SpecQuicServer, d: Seq<u8>, now: u64, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        why_known(old),
        qs_reset_step(old, d, now, new, ev),
    ensures
        why_known(new),
{
    lemma_issues_reset(old, d, now, new, ev);
    lemma_reset_why(old, d, now, new, ev);
    reveal(qs_reset_step);
    lemma_call_known(old, new);
}

#[verifier::spinoff_prover]
proof fn lemma_transmit_known(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        why_known(old),
        transmit_step(old, now, new, p, o),
    ensures
        why_known(new),
{
    lemma_issues_transmit(old, now, new, p, o);
    lemma_transmit_why(old, now, new, p, o);
    crate::keys_run::lemma_tx_log(old, now, new, p, o);
    lemma_call_known(old, new);
}

#[verifier::spinoff_prover]
proof fn lemma_app_known(old: SpecQuicServer, new: SpecQuicServer)
    requires
        why_known(old),
        ({
            ||| exists|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(old, new, out)
            ||| qs_retire_step(old, new)
            ||| exists|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, ev)
            ||| exists|now: u64| #[trigger] qs_end_step(old, new, now)
            ||| exists|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
                respond_step(old, id, resp, fin, new, e, x)
            ||| exists|id: u64, data: Seq<u8>, fin: bool, e: Seq<AppEvent>, x: Result<usize, SendError>| #[trigger]
                send_body_step(old, id, data, fin, new, e, x)
        }),
    ensures
        why_known(new),
{
    lemma_no_close(old, new);
    if exists|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(old, new, out) {
        lemma_unfold_v_phase_spec(old.h3s.conn);
        lemma_unfold_v_phase_spec(new.h3s.conn);
        lemma_unfold_v_close_spec(old.h3s.conn);
        lemma_unfold_v_close_spec(new.h3s.conn);
        lemma_unfold_v_out_log(old.h3s.conn);
        lemma_unfold_v_out_log(new.h3s.conn);
    } else if qs_retire_step(old, new) {
        lemma_issues_retire(old, new);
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
    lemma_call_known(old, new);
}

/// Every `QuicServerApi` step keeps the reason.
pub proof fn lemma_known_step(old: SpecQuicServer, new: SpecQuicServer)
    requires
        why_known(old),
    ensures
        forall|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger]
            receive_step(old, d, path, now, r, new, ev) ==> why_known(new),
        forall|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, now, rand, new, ev) ==> why_known(new),
        forall|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger]
            pump_step(old, now, r, new, ev, p) ==> why_known(new),
        forall|d: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, now, new, ev) ==> why_known(new),
        forall|now: u64, p: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(old, now, new, p, o) ==> why_known(new),
        forall|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(old, new, out) ==> why_known(new),
        qs_retire_step(old, new) ==> why_known(new),
        forall|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, ev) ==> why_known(new),
        forall|now: u64| #[trigger] qs_end_step(old, new, now) ==> why_known(new),
        forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
            respond_step(old, id, resp, fin, new, e, x) ==> why_known(new),
        forall|id: u64, data: Seq<u8>, fin: bool, e: Seq<AppEvent>, x: Result<usize, SendError>| #[trigger]
            send_body_step(old, id, data, fin, new, e, x) ==> why_known(new),
{
    assert forall|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger]
        receive_step(old, d, path, now, r, new, ev) implies why_known(new) by {
        lemma_receive_known(old, d, path, now, r, new, ev);
    }
    assert forall|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(old, now, rand, new, ev) implies why_known(new) by {
        lemma_timeout_known(old, now, rand, new, ev);
    }
    assert forall|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger]
        pump_step(old, now, r, new, ev, p) implies why_known(new) by {
        lemma_pump_known(old, now, r, new, ev, p);
    }
    assert forall|d: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger] qs_reset_step(old, d, now, new, ev) implies why_known(new) by {
        lemma_reset_known(old, d, now, new, ev);
    }
    assert forall|now: u64, p: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(old, now, new, p, o) implies why_known(new) by {
        lemma_transmit_known(old, now, new, p, o);
    }
    assert forall|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(old, new, out) implies why_known(new) by {
        lemma_app_known(old, new);
    }
    if qs_retire_step(old, new) {
        lemma_app_known(old, new);
    }
    assert forall|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, ev) implies why_known(new) by {
        lemma_app_known(old, new);
    }
    assert forall|now: u64| #[trigger] qs_end_step(old, new, now) implies why_known(new) by {
        lemma_app_known(old, new);
    }
    assert forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
        respond_step(old, id, resp, fin, new, e, x) implies why_known(new) by {
        lemma_app_known(old, new);
    }
    assert forall|id: u64, data: Seq<u8>, fin: bool, e: Seq<AppEvent>, x: Result<usize, SendError>| #[trigger]
        send_body_step(old, id, data, fin, new, e, x) implies why_known(new) by {
        lemma_app_known(old, new);
    }
}

} // verus!
