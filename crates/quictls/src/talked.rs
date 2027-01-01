//! What the server says on a request stream, from the bytes it heard there (RFC 9114 §4.1), across the connection's
//! life. `answered(ans, v)`: on each request stream nothing was written, or the answer h3 gives by itself to the
//! bytes heard, or one response, whole: `ans` of the request those bytes carry. Every `QuicServerApi` relation keeps
//! it, the application's responses being `ans` of the request held (`lemma_answered_step`, `lemma_answered_respond`).
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_view::*;
#[cfg(verus_keep_ghost)]
use crate::told::{h3s_told_kept, lemma_told};
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use h3::api_spec::h3_own::{lemma_own_status_stays, own_answer, rfc_own_status};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use h3::conn::{one_response_f, response_wire, writes_on};
use h3::conn::SpecOutput;
use h3::message::{SpecRequest, SpecResponse};
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use h3::req_head::{lemma_request_head_stays, rfc_request_head};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api::conn::conn_step_crypto_drop;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::conn_step::{conn_step_on_reset_candidate, conn_step_on_timeout};
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::h3s_compose::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::h3s_ensures::{h3s_answers, h3s_em_grew, h3s_own_kept, h3s_own_ok, h3s_talk_one, h3s_talked};
use quic::api_spec::h3s_view::{SpecH3Server, SpecRefusal};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::p4d_pipe::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::pipe_step::pipe_mid;
use quic::datagram::PathId;
use quic::h3_server_api::SendError;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use quic::h3_server_api::h3s_start_ok;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::qsg::reads::lemma_reads_shell;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use h3::request::{rfc_request_stream, ReqError};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::h3_server_api::{h3s_held_ok, h3s_next_req};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::h3s_rxall::h3s_read;
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]  // proof fns: erased in a plain build
use quic::h3s_ans::{lemma_talked_refl, lemma_talked_trans};
#[cfg(verus_keep_ghost)]  // proof fns: erased in a plain build
use quic::h3s_own::{lemma_own_fresh, lemma_own_pump, lemma_own_respond, lemma_own_same};
#[cfg(verus_keep_ghost)]
use quic::h3s_once::{h3s_gone, h3s_once};
use quic::payload::PacketKind;
use quic::route::CidUpdate;
use tls::flight::Level;

#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_view::h3_on;

#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_rx::conn_rx_run;

#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_rx::conn_read_still;

#[cfg(verus_keep_ghost)]
use quic::h3s_rxall::h3s_rx_ok;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1
//# A server
//# sends zero or more interim HTTP responses on the same stream as the
//# request, followed by a single final HTTP response, as detailed below.
/// What a server answering `ans` has said on a request stream where it heard `hd`: `em` is empty, or h3's own answer to
/// those bytes (`own_answer`), or exactly `ans`'s response to the request they carry.
pub open spec fn said(ans: spec_fn(SpecRequest) -> SpecResponse, hd: Seq<u8>, em: Seq<u8>) -> bool {
    ||| em.len() == 0
    ||| own_answer(hd, em)
    ||| rfc_request_head(hd) matches Some(q) && response_wire(em, ans(q))
}

/// A response refused for the request on a stream where it heard `hd`: the request is the one those bytes carry, and the response `ans`'s, whole.
pub open spec fn refused_so(ans: spec_fn(SpecRequest) -> SpecResponse, hd: Seq<u8>, f: SpecRefusal) -> bool {
    rfc_request_head(hd) == Some(f.req) && f.resp == ans(f.req) && f.fin
}

/// `refused_so` of every request cancelled for a refused response; and while the connection is open, nothing was written on its stream,
/// nor will be: h3 does not let the application answer it (any more).
#[verifier::opaque]
pub open spec fn all_refused_so(ans: spec_fn(SpecRequest) -> SpecResponse, v: SpecH3Server) -> bool {
    forall|x: u64| #[trigger] v.refused.contains_key(x) ==> x % 4 == 0 && refused_so(ans, v.v_heard(x), v.refused[x]) && kept_silent(v, x)
}

pub open spec fn kept_silent(v: SpecH3Server, x: u64) -> bool {
    v.conn.v_phase_spec() is Open ==> v.v_emitted(x).len() == 0 && h3s_gone(v, x)
}

/// `said` of every request stream of the connection; and of our own streams, the control stream holds what h3 says it wrote
/// there (SETTINGS and GOAWAY frames, `h3::api::h3_ctrl_ok`), any other nothing (`h3s_own_ok`).
#[verifier::opaque]
pub open spec fn answered(ans: spec_fn(SpecRequest) -> SpecResponse, v: SpecH3Server) -> bool {
    &&& forall|x: u64| x % 4 == 0 ==> #[trigger] said(ans, v.v_heard(x), v.v_emitted(x))
    &&& h3s_own_ok(v)
    &&& all_refused_so(ans, v)
    // Each response was given whole.
    &&& v.parts == Set::<u64>::empty()
}

/// The glue's part of a step in which the application answers nothing and is not told to stop.
pub open spec fn h3s_quiet(o: SpecH3Server, n: SpecH3Server) -> bool {
    &&& h3s_talked(o.emitted, o.heard, n.emitted, n.heard)
    &&& h3s_own_kept(o, n)
    &&& n.h3.v_goaways() == o.h3.v_goaways()
    &&& n.refused == o.refused
    &&& n.parts == o.parts
}

proof fn lemma_quiet_trans(a: SpecH3Server, b: SpecH3Server, c: SpecH3Server)
    requires
        h3s_quiet(a, b),
        h3s_quiet(b, c),
    ensures
        h3s_quiet(a, c),
{
    lemma_talked_trans(a.emitted, a.heard, b.emitted, b.heard, c.emitted, c.heard);
}

/// A step of the connection alone, or one that lets go of h3's streams under a closed connection.
proof fn lemma_quiet_conn(o: SpecH3Server, n: SpecH3Server)
    requires
        n.started == o.started,
        n.h3.v_ctrl_bytes() == o.h3.v_ctrl_bytes(),
        n.h3.v_goaways() == o.h3.v_goaways(),
        n.emitted == o.emitted,
        n.refused == o.refused,
        n.heard == o.heard,
        n.parts == o.parts,
    ensures
        h3s_quiet(o, n),
{
    lemma_talked_refl(o.emitted, o.heard);
    lemma_own_same(o, n);
}

/// A step of the connection alone, then h3's pump.
pub proof fn lemma_quiet_pump(o: SpecH3Server, m: SpecH3Server, n: SpecH3Server, ev: Seq<AppEvent>)
    requires
        h3s_conn_only(o, m),
        h3s_step_pump(m, n, Seq::empty(), ev),
    ensures
        h3s_quiet(o, n),
{
    lemma_own_pump(m, n, Seq::empty(), ev);
    reveal(h3s_step_pump);
}

/// `settle`: h3's pump, then at most `crypto_drop`.
proof fn lemma_quiet_settle(o: SpecQuicServer, n: SpecQuicServer, a0: Seq<AppEvent>, a1: Seq<AppEvent>)
    requires
        qs_ensures_settle(o, n, a0, a1),
    ensures
        h3s_quiet(o.h3s, n.h3s),
{
    let m = choose|m: SpecH3Server| #[trigger] h3s_step_pump(o.h3s, m, a0, a1) && h3s_start_ok(o.h3s, m) && (n.h3s == m
        || !(m.conn.v_phase_spec() is Open) && conn_step_crypto_drop(m.conn, n.h3s.conn) && h3s_conn_only(m, n.h3s));
    lemma_own_pump(o.h3s, m, a0, a1);
    reveal(h3s_step_pump);
}

/// The pipeline's pass and its refeed move the connection alone.
proof fn lemma_quiet_pipe(o: SpecH3Server, keys: Seq<Option<quic::aead::SpecKeyPair>>, kp: Option<quic::api_spec::p4d::SpecKeyPhase>,
    f: nat, nn: quic::aead::SpecKeyPair, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, n: SpecH3Server,
    kp1: Option<quic::api_spec::p4d::SpecKeyPhase>, f1: nat)
    ensures
        h3s_step_receive_kp(o, keys, kp, f, nn, d, path, now, rand, n, kp1, f1) ==> h3s_quiet(o, n),
        h3s_step_refeed_kp(o, keys, kp, f, nn, d, path, now, rand, n, kp1, f1) ==> h3s_quiet(o, n),
{
    reveal(h3s_step_receive_kp);
    reveal(h3s_step_refeed_kp);
    lemma_talked_refl(o.emitted, o.heard);
}

/// `receive` up to the second round.
#[verifier::spinoff_prover]
proof fn lemma_quiet_round(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        h3s_quiet(old.h3s, s2.h3s),
{
    lemma_quiet_pipe(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, r.conn, s1.h3s, s1.kp,
        s1.failed_lh);
    lemma_quiet_conn(s1.h3s, s2.h3s);
    lemma_quiet_trans(old.h3s, s1.h3s, s2.h3s);
}

/// The second round, of the packets held for the 1-RTT keys.
#[verifier::spinoff_prover]
proof fn lemma_quiet_again(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        h3s_quiet(s2.h3s, s3.h3s),
{
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        lemma_quiet_pipe(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, r.refeed, s2b.h3s, s2b.kp,
            s2b.failed_lh);
        let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
            qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true, feed_max(d), ok, w, wb);
        lemma_quiet_conn(s2b.h3s, s3.h3s);
        lemma_quiet_trans(s2.h3s, s2b.h3s, s3.h3s);
    } else {
        lemma_quiet_conn(s2.h3s, s3.h3s);
    }
}

/// What `receive` does last.
#[verifier::spinoff_prover]
proof fn lemma_quiet_rest(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        h3s_quiet(s3.h3s, new.h3s),
{
    lemma_quiet_conn(s3.h3s, s3c.h3s);
    lemma_quiet_settle(SpecQuicServer { stash: new.stash, ..s3c }, new, Seq::empty(), ev);
    lemma_quiet_trans(s3.h3s, s3c.h3s, new.h3s);
}

/// `receive`.
#[verifier::spinoff_prover]
proof fn lemma_quiet_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        h3s_quiet(old.h3s, new.h3s),
{
    assert(exists|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c)) by {
        reveal(receive_step);
    }
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_quiet_round(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_quiet_again(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_quiet_rest(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_quiet_trans(old.h3s, s2.h3s, s3.h3s);
    lemma_quiet_trans(old.h3s, s3.h3s, new.h3s);
}

/// `transmit`.
proof fn lemma_quiet_transmit(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        transmit_step(old, now, new, p, o),
    ensures
        h3s_quiet(old.h3s, new.h3s),
{
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_poll_close(i, m, now) && qs_tx_kp(m, now, new, p, o);
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<quic::datagram::SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg)
        && (p is Some <==> dg is Some) && (dg matches Some(x) ==> p == Some(x.path));
    lemma_quiet_sent(m.h3s, new.h3s, now, dg);
    lemma_quiet_closed(i, m, now);
    assert(i.h3s == old.h3s);
    lemma_quiet_trans(old.h3s, m.h3s, new.h3s);
}

proof fn lemma_quiet_sent(o: SpecH3Server, n: SpecH3Server, now: u64, dg: Option<quic::datagram::SpecOutDatagram>)
    requires
        h3s_step_transmit(o, n, now, dg),
    ensures
        h3s_quiet(o, n),
{
    reveal(h3s_step_transmit);
    lemma_quiet_conn(o, n);
}

proof fn lemma_quiet_closed(i: SpecQuicServer, m: SpecQuicServer, now: u64)
    requires
        qs_poll_close(i, m, now),
    ensures
        h3s_quiet(i.h3s, m.h3s),
{
    lemma_quiet_conn(i.h3s, m.h3s);
}

/// `on_timeout` and `on_reset_candidate`: the connection's step, then h3's pump.
proof fn lemma_quiet_timeout(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
    ensures
        h3s_quiet(old.h3s, new.h3s),
{
    reveal(timeout_step);
    reveal(h3s_step_on_timeout);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_timeout(old.h3s.conn, m.conn, now, rand)
        && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    lemma_own_pump(m, new.h3s, Seq::empty(), ev);
    reveal(h3s_step_pump);
}

proof fn lemma_quiet_reset(old: SpecQuicServer, tail: Seq<u8>, now: u64, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_reset_step(old, tail, now, new, ev),
    ensures
        h3s_quiet(old.h3s, new.h3s),
{
    reveal(qs_reset_step);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_reset_candidate(old.h3s.conn, m.conn, tail, now)
        && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    reveal(h3s_step_pump);
}

/// `pump_backlog`'s steps from `v0`: up to `v1` the connection's and h3's teardown, then the CRYPTO feed, the stash's
/// refeed and `settle`.
#[verifier::spinoff_prover]
pub proof fn lemma_quiet_backlog(v0: SpecQuicServer, v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer,
    v4: SpecQuicServer, now: u64, r: SpecRand, ev: Seq<AppEvent>)
    requires
        v1.h3s.emitted == v0.h3s.emitted,
        v1.h3s.heard == v0.h3s.heard,
        v1.h3s.parts == v0.h3s.parts,
        v1.h3s.started == v0.h3s.started,
        v1.h3s.refused == v0.h3s.refused,
        v1.h3s.h3.v_ctrl_bytes() == v0.h3s.h3.v_ctrl_bytes(),
        v1.h3s.h3.v_goaways() == v0.h3s.h3.v_goaways(),
        pump_feed(v1, v2, now, r),
        pump_refeed(v2, v3, now, r),
        qs_ensures_settle(v3, v4, Seq::empty(), ev),
    ensures
        h3s_quiet(v0.h3s, v4.h3s),
{
    assert(v2.h3s.emitted == v1.h3s.emitted && v2.h3s.heard == v1.h3s.heard && v2.h3s.parts == v1.h3s.parts && v2.h3s.h3 == v1.h3s.h3 && v2.h3s.started
        == v1.h3s.started && v2.h3s.refused == v1.h3s.refused) by {
        reveal(pump_feed);
    }
    lemma_quiet_conn(v0.h3s, v2.h3s);
    lemma_quiet_refeed(v2, v3, now, r);
    lemma_quiet_settle(v3, v4, Seq::empty(), ev);
    lemma_quiet_trans(v0.h3s, v2.h3s, v3.h3s);
    lemma_quiet_trans(v0.h3s, v3.h3s, v4.h3s);
}

/// The stash's refeed (split from `lemma_quiet_backlog` for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_quiet_refeed(v2: SpecQuicServer, v3: SpecQuicServer, now: u64, r: SpecRand)
    requires
        pump_refeed(v2, v3, now, r),
    ensures
        h3s_quiet(v2.h3s, v3.h3s),
{
    reveal(pump_refeed);
    lemma_talked_refl(v2.h3s.emitted, v2.h3s.heard);
    if !(v3 == (SpecQuicServer { stash: v3.stash, ..v2 })) {
        let (d, p, s2b, s3) = choose|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
            pump_refed(v2, s3, now, r, d, p, s2b) && qs_aead_close(s3, v3, now);
        lemma_quiet_pipe(v2.h3s, v2.keys, v2.kp, v2.failed_lh, qs_nn(v2), d, p, now, r.refeed, s2b.h3s, s2b.kp,
            s2b.failed_lh);
        lemma_quiet_conn(s2b.h3s, v3.h3s);
        lemma_quiet_trans(v2.h3s, s2b.h3s, v3.h3s);
    }
}

/// `said` of one request stream over calls in which the application answered nothing.
proof fn lemma_said_stays(ans: spec_fn(SpecRequest) -> SpecResponse, em0: Seq<u8>, hd0: Seq<u8>, em1: Seq<u8>, hd1: Seq<u8>)
    requires
        said(ans, hd0, em0),
        h3s_talk_one(em0, hd0, em1, hd1),
    ensures
        said(ans, hd1, em1),
{
    hide(response_wire);
    let d = hd1.skip(hd0.len() as int);
    assert(hd1 =~= hd0 + d);
    lemma_own_status_stays(hd0, d);
    lemma_request_head_stays(hd0, d);
}

/// Our own streams over such calls.
proof fn lemma_own_stays(o: SpecH3Server, n: SpecH3Server)
    requires
        h3s_own_ok(o),
        h3s_own_kept(o, n),
    ensures
        h3s_own_ok(n),
{
}

/// `said` of stream `x` over a step in which the application answers nothing.
#[verifier::spinoff_prover]
proof fn lemma_answered_one(ans: spec_fn(SpecRequest) -> SpecResponse, o: SpecH3Server, n: SpecH3Server, x: u64)
    requires
        x % 4 == 0,
        said(ans, o.v_heard(x), o.v_emitted(x)),
        h3s_talked(o.emitted, o.heard, n.emitted, n.heard),
    ensures
        said(ans, n.v_heard(x), n.v_emitted(x)),
{
    hide(said);
    hide(h3s_talk_one);
    hide(h3s_em_grew);
    reveal(h3s_talked);
    assert(h3s_talk_one((o.emitted)(x), (o.heard)(x), (n.emitted)(x), (n.heard)(x)));
    lemma_said_stays(ans, o.v_emitted(x), o.v_heard(x), n.v_emitted(x), n.v_heard(x));
}

/// A step in which the application answers nothing keeps `answered`: the bytes heard only grow, so the answer they ask
/// for stays, and h3 writes nothing, or its own answer.
#[verifier::spinoff_prover]
proof fn lemma_answered_quiet(ans: spec_fn(SpecRequest) -> SpecResponse, o: SpecH3Server, n: SpecH3Server)
    requires
        answered(ans, o),
        h3s_talked(o.emitted, o.heard, n.emitted, n.heard),
        h3s_own_kept(o, n),
        n.refused == o.refused,
        n.parts == o.parts,
        h3s_told_kept(o, n) || forall|x: u64| !#[trigger] o.refused.contains_key(x),
    ensures
        answered(ans, n),
{
    hide(said);
    hide(h3s_own_ok);
    hide(h3s_own_kept);
    reveal(answered);
    lemma_refused_quiet(ans, o, n);
    lemma_own_stays(o, n);
    assert forall|x: u64| x % 4 == 0 implies #[trigger] said(ans, n.v_heard(x), n.v_emitted(x)) by {
        assert(said(ans, o.v_heard(x), o.v_emitted(x)));
        lemma_answered_one(ans, o, n, x);
    }
}

/// Later bytes leave a stream's request the one it is.
#[verifier::spinoff_prover]
proof fn lemma_refused_quiet(ans: spec_fn(SpecRequest) -> SpecResponse, o: SpecH3Server, n: SpecH3Server)
    requires
        h3s_talked(o.emitted, o.heard, n.emitted, n.heard),
        n.refused == o.refused,
        h3s_told_kept(o, n) || forall|x: u64| !#[trigger] o.refused.contains_key(x),
    ensures
        all_refused_so(ans, o) ==> all_refused_so(ans, n),
{
    reveal(all_refused_so);
    if all_refused_so(ans, o) {
        assert forall|x: u64| #[trigger] n.refused.contains_key(x) implies x % 4 == 0 && refused_so(ans, n.v_heard(x), n.refused[x])
            && kept_silent(n, x) by {
            reveal(h3s_talked);
            assert(o.refused.contains_key(x));
            let (h0, h1) = (o.v_heard(x), n.v_heard(x));
            assert(h3s_talk_one((o.emitted)(x), (o.heard)(x), (n.emitted)(x), (n.heard)(x)));
            assert(h0.is_prefix_of(h1));
            assert(h1 =~= h0 + h1.skip(h0.len() as int));
            lemma_request_head_stays(h0, h1.skip(h0.len() as int));
            if n.conn.v_phase_spec() is Open {
                assert(h3s_gone(o, x) && h3s_gone(n, x)) by { reveal(h3s_once) }
                lemma_asked_not_own(h1);
            }
        }
    }
}

/// Bytes that carry a request ask h3 for no answer of its own.
proof fn lemma_asked_not_own(b: Seq<u8>)
    ensures
        rfc_request_head(b) is Some ==> rfc_own_status(b) is None,
{
    reveal(rfc_own_status);
    reveal(rfc_request_head);
}

/// The application's response `ans` to the request held on stream `id`, taken or refused.
#[verifier::spinoff_prover]
proof fn lemma_refused_respond(ans: spec_fn(SpecRequest) -> SpecResponse, o: SpecH3Server, n: SpecH3Server, id: u64, ev: Seq<AppEvent>,
    r: Result<(), SendError>)
    requires
        all_refused_so(ans, o),
        h3s_step_send_response(o, n, id, ans(o.held[id]), true, Seq::empty(), ev, r),
        h3s_told_kept(o, n),
    ensures
        all_refused_so(ans, n),
{
    reveal(h3s_step_send_response);
    reveal(all_refused_so);
    assert forall|x: u64| #[trigger] n.refused.contains_key(x) implies x % 4 == 0 && refused_so(ans, n.v_heard(x), n.refused[x])
        && kept_silent(n, x) by {
        if x != id || n.refused == o.refused {
            assert(o.refused.contains_key(x));
            if n.conn.v_phase_spec() is Open {
                assert(h3s_gone(o, x) && h3s_gone(n, x)) by { reveal(h3s_once) }
                lemma_respond_other(o, n, id, ans(o.held[id]), ev, r, x);
            }
        } else if n.conn.v_phase_spec() is Open {
            assert(n.v_emitted(x) == o.v_emitted(x));
            assert(!n.h3.v_closed());
        }
    }
}

/// A request the application cannot answer stays silent when it answers.
proof fn lemma_respond_other(o: SpecH3Server, n: SpecH3Server, id: u64, resp: SpecResponse, ev: Seq<AppEvent>, r: Result<(), SendError>, x: u64)
    requires
        h3s_step_send_response(o, n, id, resp, true, Seq::empty(), ev, r),
        o.v_emitted(x).len() == 0,
        !o.h3.v_req_answerable(x),
    ensures
        n.v_emitted(x).len() == 0,
{
    reveal(h3s_step_send_response);
    if r is Ok {
        assert(x != id);
        let a = choose|a: Seq<SpecOutput>| #[trigger] one_response_f(a, id, resp, true) && forall|j: u64| #[trigger]
            n.v_emitted(j) == o.v_emitted(j) + writes_on(a, j);
        assert(a.drop_last() =~= Seq::<SpecOutput>::empty());
        reveal_with_fuel(writes_on, 2);
        assert(a.last() == a[0]);
        assert(n.v_emitted(x) =~= o.v_emitted(x));
    } else {
        assert(n.v_emitted(x) == o.v_emitted(x));
    }
}

/// The application's response `ans` of the request held on stream `id`, sent whole, keeps `answered`.
pub proof fn lemma_answered_respond(ans: spec_fn(SpecRequest) -> SpecResponse, old: SpecQuicServer, id: u64,
    new: SpecQuicServer, ev: Seq<AppEvent>, r: Result<(), SendError>)
    requires
        answered(ans, old.h3s),
        respond_step(old, id, ans(old.h3s.held[id]), true, new, ev, r),
    ensures
        answered(ans, new.h3s),
{
    reveal(respond_step);
    lemma_own_respond(old.h3s, new.h3s, id, ans(old.h3s.held[id]), true, Seq::empty(), ev, r);
    reveal(h3s_step_send_response);
    reveal(answered);
    lemma_told(old, new);
    lemma_refused_respond(ans, old.h3s, new.h3s, id, ev, r);
    let (o, n) = (old.h3s, new.h3s);
    let resp = ans(o.held[id]);
    if r is Ok {
        let a = choose|a: Seq<SpecOutput>| #[trigger] one_response_f(a, id, resp, true) && forall|j: u64| #[trigger]
            n.v_emitted(j) == o.v_emitted(j) + writes_on(a, j);
        assert forall|x: u64| x % 4 == 0 implies #[trigger] said(ans, n.v_heard(x), n.v_emitted(x)) by {
            assert(said(ans, o.v_heard(x), o.v_emitted(x)));
            assert(a.drop_last() =~= Seq::<SpecOutput>::empty());
            reveal_with_fuel(writes_on, 2);
            let w = a[0]->StreamWrite_data;
            assert(a.last() == a[0]);
            if x == id {
                assert(n.v_emitted(x) =~= w);
            } else {
                assert(n.v_emitted(x) =~= o.v_emitted(x));
            }
        }
    } else {
        assert forall|x: u64| x % 4 == 0 implies #[trigger] said(ans, n.v_heard(x), n.v_emitted(x)) by {
            assert(said(ans, o.v_heard(x), o.v_emitted(x)));
        }
    }
}

/// A connection `accept` made: it heard and said nothing, up to `settle`'s pump.
pub proof fn lemma_answered_accept(ans: spec_fn(SpecRequest) -> SpecResponse, d: Seq<u8>, path: PathId, now: u64,
    r: SpecRand, tp: quic::tp::TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        answered(ans, q.h3s),
{
    reveal(accepted_ok);
    reveal(accept_mid_kp);
    let (k, c, s1, s2) = choose|k: Seq<Option<quic::aead::SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer|
        #[trigger] accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2);
    lemma_quiet_conn(s1.h3s, s2.h3s);
    lemma_quiet_settle(s2, q, Seq::empty(), ev);
    lemma_quiet_trans(s1.h3s, s2.h3s, q.h3s);
    reveal(answered);
    lemma_own_fresh(s1.h3s);
    assert(all_refused_so(ans, s1.h3s)) by {
        reveal(all_refused_so);
    }
    lemma_answered_quiet(ans, s1.h3s, q.h3s);
}

/// A connection `accept` made sent no GOAWAY.
pub proof fn lemma_goaways_accept(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: quic::tp::TransportParams,
    q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        q.h3s.h3.v_goaways().len() == 0,
{
    reveal(accepted_ok);
    reveal(accept_mid_kp);
    let (k, c, s1, s2) = choose|k: Seq<Option<quic::aead::SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer|
        #[trigger] accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2);
    lemma_quiet_settle(s2, q, Seq::empty(), ev);
}

/// Every relation of a live connection but `goaway` sends no GOAWAY.
pub proof fn lemma_goaways_step(old: SpecQuicServer, new: SpecQuicServer)
    ensures
        forall|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger]
            receive_step(old, d, path, now, r, new, ev) ==> new.h3s.h3.v_goaways() == old.h3s.h3.v_goaways(),
        forall|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger]
            timeout_step(old, now, rand, new, ev) ==> new.h3s.h3.v_goaways() == old.h3s.h3.v_goaways(),
        forall|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger]
            pump_step(old, now, r, new, ev, p) ==> new.h3s.h3.v_goaways() == old.h3s.h3.v_goaways(),
        forall|tail: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger]
            qs_ensures_on_reset_candidate(old, new, tail, now, Seq::empty(), ev) ==> new.h3s.h3.v_goaways()
                == old.h3s.h3.v_goaways(),
        forall|now: u64, p: Option<PathId>, o: Seq<u8>| #[trigger]
            transmit_step(old, now, new, p, o) ==> new.h3s.h3.v_goaways() == old.h3s.h3.v_goaways(),
        forall|out: Seq<CidUpdate>| #[trigger]
            qs_poll_cids_step(old, new, out) ==> new.h3s.h3.v_goaways() == old.h3s.h3.v_goaways(),
        qs_retire_step(old, new) ==> new.h3s.h3.v_goaways() == old.h3s.h3.v_goaways(),
        forall|t: u64| #[trigger] qs_end_step(old, new, t) ==> new.h3s.h3.v_goaways() == old.h3s.h3.v_goaways(),
        forall|id: u64, resp: SpecResponse, fin: bool, ev: Seq<AppEvent>, r: Result<(), SendError>| #[trigger]
            respond_step(old, id, resp, fin, new, ev, r) ==> new.h3s.h3.v_goaways() == old.h3s.h3.v_goaways(),
{
    let (o, n) = (old.h3s, new.h3s);
    assert forall|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger]
        receive_step(old, d, path, now, r, new, ev) implies h3s_quiet(o, n) by {
        lemma_quiet_receive(old, d, path, now, r, new, ev);
    }
    assert forall|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger]
        timeout_step(old, now, rand, new, ev) implies h3s_quiet(o, n) by {
        lemma_quiet_timeout(old, now, rand, new, ev);
    }
    assert forall|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger]
        pump_step(old, now, r, new, ev, p) implies h3s_quiet(o, n) by {
        reveal(pump_step);
    }
    assert forall|now: u64, p: Option<PathId>, x: Seq<u8>| #[trigger]
        transmit_step(old, now, new, p, x) implies h3s_quiet(o, n) by {
        lemma_quiet_transmit(old, now, new, p, x);
    }
    assert forall|id: u64, resp: SpecResponse, fin: bool, ev: Seq<AppEvent>, r: Result<(), SendError>| #[trigger]
        respond_step(old, id, resp, fin, new, ev, r) implies n.h3.v_goaways() == o.h3.v_goaways() by {
        reveal(respond_step);
        lemma_own_respond(o, n, id, resp, fin, Seq::empty(), ev, r);
    }
}

/// Every relation of a live connection but the application's sends keeps `answered`.
pub proof fn lemma_answered_step(ans: spec_fn(SpecRequest) -> SpecResponse, old: SpecQuicServer, new: SpecQuicServer)
    requires
        answered(ans, old.h3s),
    ensures
        forall|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger]
            receive_step(old, d, path, now, r, new, ev) ==> answered(ans, new.h3s),
        forall|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger]
            timeout_step(old, now, rand, new, ev) ==> answered(ans, new.h3s),
        forall|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger]
            pump_step(old, now, r, new, ev, p) ==> answered(ans, new.h3s),
        forall|tail: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger]
            qs_reset_step(old, tail, now, new, ev) ==> answered(ans, new.h3s),
        forall|now: u64, p: Option<PathId>, o: Seq<u8>| #[trigger]
            transmit_step(old, now, new, p, o) ==> answered(ans, new.h3s),
        forall|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(old, new, out) ==> answered(ans, new.h3s),
        qs_retire_step(old, new) ==> answered(ans, new.h3s),
        crate::api::qs_count_step(old, new) ==> answered(ans, new.h3s),
        forall|e: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, e) ==> answered(ans, new.h3s),
        forall|t: u64| #[trigger] qs_end_step(old, new, t) ==> answered(ans, new.h3s),
{
    let (o, n) = (old.h3s, new.h3s);
    lemma_told(old, new);
    if h3s_talked(o.emitted, o.heard, n.emitted, n.heard) && h3s_own_kept(o, n) && n.parts == o.parts && n.refused == o.refused
        && h3s_told_kept(o, n) {
        lemma_answered_quiet(ans, o, n);
    }
    if n.emitted == o.emitted && n.heard == o.heard && n.parts == o.parts && n.refused == o.refused && n.h3 == o.h3 && n.started == o.started {
        lemma_quiet_conn(o, n);
    }
    assert forall|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger]
        receive_step(old, d, path, now, r, new, ev) implies h3s_quiet(o, n) by {
        lemma_quiet_receive(old, d, path, now, r, new, ev);
    }
    assert forall|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger]
        timeout_step(old, now, rand, new, ev) implies h3s_quiet(o, n) by {
        lemma_quiet_timeout(old, now, rand, new, ev);
    }
    assert forall|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger]
        pump_step(old, now, r, new, ev, p) implies h3s_quiet(o, n) by {
        reveal(pump_step);
    }
    assert forall|tail: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger]
        qs_reset_step(old, tail, now, new, ev) implies h3s_quiet(o, n) by {
        lemma_quiet_reset(old, tail, now, new, ev);
    }
    assert forall|now: u64, p: Option<PathId>, x: Seq<u8>| #[trigger]
        transmit_step(old, now, new, p, x) implies h3s_quiet(o, n) by {
        lemma_quiet_transmit(old, now, new, p, x);
    }
    assert forall|e: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, e) implies h3s_talked(o.emitted, o.heard, n.emitted, n.heard)
        && h3s_own_kept(o, n) && n.parts == o.parts && n.refused == o.refused by {
        reveal(h3s_step_shutdown);
        reveal(h3s_talked);
        assert forall|x: u64| x % 4 == 0 implies #[trigger]
            h3s_talk_one((o.emitted)(x), (o.heard)(x), (n.emitted)(x), (n.heard)(x)) by {
            assert(n.v_emitted(x) == o.v_emitted(x));
        }
        lemma_shut_grows(o, n, Seq::empty(), e);
    }
}

/// A GOAWAY only adds to our control stream.
proof fn lemma_shut_grows(o: SpecH3Server, n: SpecH3Server, a0: Seq<AppEvent>, a1: Seq<AppEvent>)
    requires
        h3s_step_shutdown(o, n, a0, a1),
    ensures
        h3s_em_grew(o.emitted, n.emitted),
{
    reveal(h3s_step_shutdown);
    assert forall|x: u64| (#[trigger] (o.emitted)(x)).is_prefix_of((n.emitted)(x)) by {
        if x != 3 {
            assert(n.v_emitted(x) == o.v_emitted(x));
        }
    }
}

/// What h3 emitted on each stream only grows, and a response, written whole, stays as it is; and `began_one` of each request stream.
pub open spec fn spoke_on(o: SpecH3Server, n: SpecH3Server) -> bool {
    &&& h3s_em_grew(o.emitted, n.emitted)
    &&& forall|x: u64| x % 4 == 0 && (#[trigger] (o.emitted)(x)).len() > 0 ==> (n.emitted)(x) == (o.emitted)(x)
    &&& forall|x: u64| x % 4 == 0 ==> #[trigger] began_one(o, n, x)
}

/// The bytes heard on request stream `x` only grow; and if something was first written there, the application could answer the request, or h3 did so
/// itself (`own_answer`), for what it heard only now.
pub open spec fn began_one(o: SpecH3Server, n: SpecH3Server, x: u64) -> bool {
    &&& o.v_heard(x).is_prefix_of(n.v_heard(x))
    &&& o.v_emitted(x).len() == 0 && n.v_emitted(x).len() > 0 ==> o.h3.v_req_answerable(x) || rfc_own_status(o.v_heard(x)) is None && own_answer(
        n.v_heard(x),
        n.v_emitted(x),
    )
}

proof fn lemma_spoke_talked(o: SpecH3Server, n: SpecH3Server)
    requires
        h3s_talked(o.emitted, o.heard, n.emitted, n.heard),
    ensures
        spoke_on(o, n),
{
    reveal(h3s_talked);
    assert forall|x: u64| x % 4 == 0 && (#[trigger] (o.emitted)(x)).len() > 0 implies (n.emitted)(x) == (o.emitted)(x) by {
        assert(h3s_talk_one((o.emitted)(x), (o.heard)(x), (n.emitted)(x), (n.heard)(x)));
    }
    assert forall|x: u64| x % 4 == 0 implies #[trigger] began_one(o, n, x) by {
        assert(h3s_talk_one((o.emitted)(x), (o.heard)(x), (n.emitted)(x), (n.heard)(x)));
    }
}

/// The application's response is the first thing written on its stream.
#[verifier::spinoff_prover]
proof fn lemma_spoke_respond(old: SpecQuicServer, id: u64, resp: SpecResponse, fin: bool, new: SpecQuicServer, ev: Seq<AppEvent>,
    r: Result<(), SendError>)
    requires
        respond_step(old, id, resp, fin, new, ev, r),
    ensures
        spoke_on(old.h3s, new.h3s),
{
    reveal(respond_step);
    reveal(h3s_step_send_response);
    let (o, n) = (old.h3s, new.h3s);
    if r is Ok {
        let a = choose|a: Seq<SpecOutput>| #[trigger] one_response_f(a, id, resp, fin) && forall|j: u64| #[trigger]
            n.v_emitted(j) == o.v_emitted(j) + writes_on(a, j);
        assert forall|x: u64| true implies (#[trigger] (o.emitted)(x)).is_prefix_of((n.emitted)(x)) && (x % 4 == 0 && (o.emitted)(x).len()
            > 0 ==> (n.emitted)(x) == (o.emitted)(x)) by {
            assert(n.v_emitted(x) == o.v_emitted(x) + writes_on(a, x));
            quic::h3s_ans::lemma_cat_prefix(o.v_emitted(x), writes_on(a, x));
            if x != id {
                assert(a.drop_last() =~= Seq::<SpecOutput>::empty());
                reveal_with_fuel(writes_on, 2);
                assert(a.last() == a[0]);
                assert(n.v_emitted(x) =~= o.v_emitted(x));
            }
        }
    } else {
        assert forall|x: u64| true implies (n.emitted)(x) == #[trigger] (o.emitted)(x) by {
            assert(n.v_emitted(x) == o.v_emitted(x));
        }
    }
    assert forall|x: u64| x % 4 == 0 implies #[trigger] began_one(o, n, x) by {
        lemma_whole_prefix(o.v_heard(x));
        if r is Ok && x != id {
            assert((n.emitted)(x) == (o.emitted)(x) || (o.emitted)(x).len() > 0) by {
                let a = choose|a: Seq<SpecOutput>| #[trigger] one_response_f(a, id, resp, fin) && forall|j: u64| #[trigger]
                    n.v_emitted(j) == o.v_emitted(j) + writes_on(a, j);
                assert(a.drop_last() =~= Seq::<SpecOutput>::empty());
                reveal_with_fuel(writes_on, 2);
                assert(a.last() == a[0]);
                assert(n.v_emitted(x) =~= o.v_emitted(x));
            }
        }
        if r is Err {
            assert(n.v_emitted(x) == o.v_emitted(x));
        }
    }
}

proof fn lemma_whole_prefix(b: Seq<u8>)
    ensures
        b.is_prefix_of(b),
{
    assert(b.take(b.len() as int) =~= b);
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1
//# A server can send a complete
//# response prior to the client sending an entire request if the response
//# does not depend on any portion of the request that has not been sent
//# and received.
/// The bytes heard on request stream `x` of `v` may have a response: they end in no stream error, or h3 answers their head by itself and reads
/// no further (`rfc_own_status`).
pub open spec fn whole_request(v: SpecH3Server, x: u64) -> bool {
    rfc_own_status(v.v_heard(x)) is Some || !(rfc_request_stream(v.v_heard(x), h3s_read(v, x).1).1 matches Some(ReqError::Stream(_)))
}

/// What a connection just made had written: nothing.
pub open spec fn silent() -> spec_fn(u64) -> Seq<u8> {
    |x: u64| Seq::<u8>::empty()
}

/// Each request stream written first between `em0` and `n` had a request that may have a response.
#[verifier::opaque]
pub open spec fn answers_whole(em0: spec_fn(u64) -> Seq<u8>, n: SpecH3Server) -> bool {
    n.conn.v_phase_spec() is Open ==> forall|x: u64| x % 4 == 0 && (#[trigger] em0(x)).len() == 0 && (n.emitted)(x).len() > 0 ==> whole_request(n, x)
}

proof fn lemma_whole_talked(o: SpecH3Server, n: SpecH3Server)
    requires
        h3s_talked(o.emitted, o.heard, n.emitted, n.heard),
    ensures
        answers_whole(o.emitted, n),
{
    reveal(h3s_talked);
    reveal(answers_whole);
    assert forall|x: u64| x % 4 == 0 && (#[trigger] (o.emitted)(x)).len() == 0 && (n.emitted)(x).len() > 0 implies whole_request(n, x) by {
        assert(h3s_talk_one((o.emitted)(x), (o.heard)(x), (n.emitted)(x), (n.heard)(x)));
    }
}

/// No bytes are no error.
proof fn lemma_empty_whole()
    ensures
        rfc_request_stream(Seq::empty(), false).1 is None,
{
    assert(h3::frame::rfc_frame_header(Seq::<u8>::empty()) is None);
}

/// A held request's stream, over a call that read nothing, has no stream error (`quic::h3s_cuts::lemma_held_whole`).
#[verifier::spinoff_prover]
proof fn lemma_whole_held(o: SpecH3Server, n: SpecH3Server, x: u64)
    requires
        x % 4 == 0,
        o.held.contains_key(x),
        h3s_held_ok(o),
        h3s_rx_ok(n),
        conn_rx_run(o.conn, n.conn, Seq::empty()),
        conn_read_still(o.conn, n.conn),
        o.conn.v_phase_spec() is Open,
        n.conn.v_phase_spec() is Open,
        !o.h3.v_closed(),
        !n.h3.v_closed(),
        n.v_heard(x) == o.v_heard(x),
    ensures
        whole_request(n, x),
{
    quic::h3s_rxrun::lemma_read_same(o, n, x);
    assert(quic::h3s_heard::heard_read(o, x)) by {
        reveal(quic::h3s_heard::h3s_heard_ok);
    }
    if o.conn.streams.streams is Some {
        quic::h3s_cuts::lemma_held_whole(o, x);
    } else {
        assert(o.v_heard(x) =~= Seq::<u8>::empty());
        lemma_empty_whole();
    }
}

/// What a response to request `id` left: only `id`'s stream was written, nothing was heard, and nothing read.
#[verifier::spinoff_prover]
proof fn lemma_respond_left(old: SpecQuicServer, id: u64, resp: SpecResponse, fin: bool, new: SpecQuicServer, ev: Seq<AppEvent>,
    r: Result<(), SendError>)
    requires
        respond_step(old, id, resp, fin, new, ev, r),
        h3s_next_req(old.h3s, id),
        h3s_held_ok(old.h3s),
        h3_on(old),
    ensures
        ({
            let (o, n) = (old.h3s, new.h3s);
            n.conn.v_phase_spec() is Open ==> {
                &&& conn_rx_run(o.conn, n.conn, Seq::empty())
                &&& conn_read_still(o.conn, n.conn)
                &&& o.conn.v_phase_spec() is Open
                &&& !o.h3.v_closed() && !n.h3.v_closed()
                &&& h3s_rx_ok(n)
                &&& forall|x: u64| #[trigger] n.v_heard(x) == o.v_heard(x)
                &&& forall|x: u64| x != id ==> #[trigger] n.v_emitted(x) == o.v_emitted(x)
            }
        }),
{
    let (o, n) = (old.h3s, new.h3s);
    lemma_reads_shell(old, new, Seq::empty(), id, resp, Seq::empty(), fin, ev, r, Ok(0));
    reveal(respond_step);
    reveal(h3s_step_send_response);
    if n.conn.v_phase_spec() is Open {
        assert(o.conn.v_phase_spec() is Open && !o.h3.v_closed() && !n.h3.v_closed());
        assert(o.conn.streams.events.len() == 0) by {
            // What we respond to is a request held, so h3 has started and been told all the streams had for it.
            assert(o.started) by {
                reveal(quic::h3_server_api::h3s_held_at);
                assert(o.held.contains_key(id));
                assert(o.h3.v_req_answerable(id));
                assert(o.h3.v_req_known(id));
            }
            reveal(h3_on);
        }
        assert forall|x: u64| x != id implies #[trigger] n.v_emitted(x) == o.v_emitted(x) by {
            if r is Ok {
                let a = choose|a: Seq<SpecOutput>| #[trigger] one_response_f(a, id, resp, fin) && forall|j: u64| #[trigger]
                    n.v_emitted(j) == o.v_emitted(j) + writes_on(a, j);
                assert(n.v_emitted(x) == o.v_emitted(x) + writes_on(a, x));
                assert(a.drop_last() =~= Seq::<SpecOutput>::empty());
                reveal_with_fuel(writes_on, 2);
                assert(a.last() == a[0]);
                assert(n.v_emitted(x) =~= o.v_emitted(x));
            }
        }
    }
}

/// The application's response goes to a request held, and no request held has a stream error (`quic::h3s_cuts::lemma_held_whole`).
#[verifier::spinoff_prover]
proof fn lemma_whole_respond(old: SpecQuicServer, id: u64, resp: SpecResponse, fin: bool, new: SpecQuicServer, ev: Seq<AppEvent>,
    r: Result<(), SendError>)
    requires
        respond_step(old, id, resp, fin, new, ev, r),
        h3s_next_req(old.h3s, id),
        h3s_held_ok(old.h3s),
        h3_on(old),
    ensures
        answers_whole(old.h3s.emitted, new.h3s),
{
    let (o, n) = (old.h3s, new.h3s);
    reveal(answers_whole);
    lemma_respond_left(old, id, resp, fin, new, ev, r);
    if n.conn.v_phase_spec() is Open {
        assert forall|x: u64| x % 4 == 0 && (#[trigger] (o.emitted)(x)).len() == 0 && (n.emitted)(x).len() > 0 implies whole_request(n, x) by {
            assert(o.v_emitted(x).len() == 0 && n.v_emitted(x).len() > 0);
            assert(x == id);
            assert(n.v_heard(x) == o.v_heard(x));
            lemma_whole_held(o, n, id);
        }
    }
}

/// Every relation of a connection that may write on a request stream writes there only a response those bytes may have.
pub proof fn lemma_whole_step(old: SpecQuicServer, new: SpecQuicServer)
    ensures
        forall|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger]
            receive_step(old, d, path, now, r, new, ev) ==> answers_whole(old.h3s.emitted, new.h3s),
        forall|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger]
            timeout_step(old, now, rand, new, ev) ==> answers_whole(old.h3s.emitted, new.h3s),
        forall|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger]
            pump_step(old, now, r, new, ev, p) ==> answers_whole(old.h3s.emitted, new.h3s),
        forall|tail: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger]
            qs_ensures_on_reset_candidate(old, new, tail, now, Seq::empty(), ev) ==> answers_whole(old.h3s.emitted, new.h3s),
        forall|now: u64, p: Option<PathId>, o: Seq<u8>| #[trigger]
            transmit_step(old, now, new, p, o) ==> answers_whole(old.h3s.emitted, new.h3s),
        forall|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(old, new, out) ==> answers_whole(old.h3s.emitted, new.h3s),
        crate::api::qs_count_step(old, new) ==> answers_whole(old.h3s.emitted, new.h3s),
        qs_retire_step(old, new) ==> answers_whole(old.h3s.emitted, new.h3s),
        crate::api::qs_count_step(old, new) ==> answers_whole(old.h3s.emitted, new.h3s),
        forall|e: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, e) ==> answers_whole(old.h3s.emitted, new.h3s),
        forall|t: u64| #[trigger] qs_end_step(old, new, t) ==> answers_whole(old.h3s.emitted, new.h3s),
        crate::api::qs_count_step(old, new) ==> answers_whole(old.h3s.emitted, new.h3s),
        forall|id: u64, resp: SpecResponse, fin: bool, ev: Seq<AppEvent>, r: Result<(), SendError>| #[trigger]
            respond_step(old, id, resp, fin, new, ev, r) && h3s_next_req(old.h3s, id) && h3s_held_ok(old.h3s) && h3_on(old)
            ==> answers_whole(
            old.h3s.emitted,
            new.h3s,
        ),
{
    let (o, n) = (old.h3s, new.h3s);
    if h3s_talked(o.emitted, o.heard, n.emitted, n.heard) {
        lemma_whole_talked(o, n);
    }
    if n.emitted == o.emitted {
        assert(answers_whole(o.emitted, n)) by {
            reveal(answers_whole);
        }
    }
    assert forall|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger]
        receive_step(old, d, path, now, r, new, ev) implies h3s_quiet(o, n) by {
        lemma_quiet_receive(old, d, path, now, r, new, ev);
    }
    assert forall|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger]
        timeout_step(old, now, rand, new, ev) implies h3s_quiet(o, n) by {
        lemma_quiet_timeout(old, now, rand, new, ev);
    }
    assert forall|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger]
        pump_step(old, now, r, new, ev, p) implies h3s_quiet(o, n) by {
        reveal(pump_step);
    }
    assert forall|now: u64, p: Option<PathId>, x: Seq<u8>| #[trigger]
        transmit_step(old, now, new, p, x) implies h3s_quiet(o, n) by {
        lemma_quiet_transmit(old, now, new, p, x);
    }
    assert forall|e: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, e) implies answers_whole(o.emitted, n) by {
        lemma_shut_grows(o, n, Seq::empty(), e);
        reveal(h3s_step_shutdown);
        reveal(answers_whole);
        assert forall|x: u64| x % 4 == 0 implies (n.emitted)(x) == #[trigger] (o.emitted)(x) by {
            assert(n.v_emitted(x) == o.v_emitted(x));
        }
    }
    assert forall|id: u64, resp: SpecResponse, fin: bool, ev: Seq<AppEvent>, r: Result<(), SendError>| #[trigger]
        respond_step(old, id, resp, fin, new, ev, r) && h3s_next_req(o, id) && h3s_held_ok(o) && h3_on(old) implies answers_whole(o.emitted, n) by {
        lemma_whole_respond(old, id, resp, fin, new, ev, r);
    }
}

/// A connection `accept` made wrote on its request streams only responses those bytes may have.
pub proof fn lemma_whole_accept(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: quic::tp::TransportParams, q: SpecQuicServer,
    ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        answers_whole(silent(), q.h3s),
{
    reveal(accepted_ok);
    reveal(accept_mid_kp);
    let (k, c, s1, s2) = choose|k: Seq<Option<quic::aead::SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer|
        #[trigger] accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2);
    lemma_quiet_conn(s1.h3s, s2.h3s);
    lemma_quiet_settle(s2, q, Seq::empty(), ev);
    lemma_quiet_trans(s1.h3s, s2.h3s, q.h3s);
    lemma_own_fresh(s1.h3s);
    assert forall|x: u64| (#[trigger] (s1.h3s.emitted)(x)).len() == 0 by {
        assert(s1.h3s.v_emitted(x) == Seq::<u8>::empty());
    }
    lemma_whole_from(s1.h3s, q.h3s);
}

/// `lemma_whole_talked` from a connection that had written nothing.
proof fn lemma_whole_from(o: SpecH3Server, n: SpecH3Server)
    requires
        h3s_quiet(o, n),
        forall|x: u64| (#[trigger] (o.emitted)(x)).len() == 0,
    ensures
        answers_whole(silent(), n),
{
    lemma_whole_talked(o, n);
    reveal(answers_whole);
    let none = silent();
    assert forall|x: u64| x % 4 == 0 && (#[trigger] none(x)).len() == 0 && (n.emitted)(x).len() > 0 && n.conn.v_phase_spec() is Open implies whole_request(n, x) by {
        assert((o.emitted)(x).len() == 0);
    }
}

/// Every relation of a live connection only adds to what h3 emitted.
pub proof fn lemma_spoke_step(old: SpecQuicServer, new: SpecQuicServer)
    ensures
        forall|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger]
            receive_step(old, d, path, now, r, new, ev) ==> spoke_on(old.h3s, new.h3s),
        forall|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger]
            timeout_step(old, now, rand, new, ev) ==> spoke_on(old.h3s, new.h3s),
        forall|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger]
            pump_step(old, now, r, new, ev, p) ==> spoke_on(old.h3s, new.h3s),
        forall|tail: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger]
            qs_ensures_on_reset_candidate(old, new, tail, now, Seq::empty(), ev) ==> spoke_on(old.h3s, new.h3s),
        forall|now: u64, p: Option<PathId>, o: Seq<u8>| #[trigger]
            transmit_step(old, now, new, p, o) ==> spoke_on(old.h3s, new.h3s),
        forall|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(old, new, out) ==> spoke_on(old.h3s, new.h3s),
        qs_retire_step(old, new) ==> spoke_on(old.h3s, new.h3s),
        crate::api::qs_count_step(old, new) ==> spoke_on(old.h3s, new.h3s),
        forall|e: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, e) ==> spoke_on(old.h3s, new.h3s),
        forall|t: u64| #[trigger] qs_end_step(old, new, t) ==> spoke_on(old.h3s, new.h3s),
        forall|id: u64, resp: SpecResponse, fin: bool, ev: Seq<AppEvent>, r: Result<(), SendError>| #[trigger]
            respond_step(old, id, resp, fin, new, ev, r) ==> spoke_on(old.h3s, new.h3s),
{
    let (o, n) = (old.h3s, new.h3s);
    if h3s_talked(o.emitted, o.heard, n.emitted, n.heard) {
        lemma_spoke_talked(o, n);
    }
    if n.emitted == o.emitted {
        lemma_talked_refl(o.emitted, o.heard);
        if n.heard == o.heard {
            lemma_spoke_talked(o, n);
        }
    }
    assert forall|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger]
        receive_step(old, d, path, now, r, new, ev) implies h3s_quiet(o, n) by {
        lemma_quiet_receive(old, d, path, now, r, new, ev);
    }
    assert forall|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger]
        timeout_step(old, now, rand, new, ev) implies h3s_quiet(o, n) by {
        lemma_quiet_timeout(old, now, rand, new, ev);
    }
    assert forall|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger]
        pump_step(old, now, r, new, ev, p) implies h3s_quiet(o, n) by {
        reveal(pump_step);
    }
    assert forall|now: u64, p: Option<PathId>, x: Seq<u8>| #[trigger]
        transmit_step(old, now, new, p, x) implies h3s_quiet(o, n) by {
        lemma_quiet_transmit(old, now, new, p, x);
    }
    assert forall|e: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, e) implies spoke_on(o, n) by {
        lemma_shut_grows(o, n, Seq::empty(), e);
        reveal(h3s_step_shutdown);
        assert forall|x: u64| x % 4 == 0 implies (n.emitted)(x) == #[trigger] (o.emitted)(x) by {
            assert(n.v_emitted(x) == o.v_emitted(x));
        }
        assert forall|x: u64| x % 4 == 0 implies #[trigger] began_one(o, n, x) by {
            lemma_whole_prefix(o.v_heard(x));
            assert(n.v_emitted(x) == o.v_emitted(x));
        }
    }
    assert forall|id: u64, resp: SpecResponse, fin: bool, ev: Seq<AppEvent>, r: Result<(), SendError>| #[trigger]
        respond_step(old, id, resp, fin, new, ev, r) implies spoke_on(o, n) by {
        lemma_spoke_respond(old, id, resp, fin, new, ev, r);
    }
}

} // verus!
