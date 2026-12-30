//! The connection IDs a server issues, down to the datagrams it sends: no call changes one issued,
//! each new one is a draw of the call's random input (`drew`, crate::cids), and `transmit` puts them, and no others, in its
//! NEW_CONNECTION_ID frames and its long headers (`quic::conn::packet_drawn`).
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
use crate::api_spec::qs_acts::*;
use crate::api_spec::qs_kp::*;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use crate::api_spec::qs_link::taken_same;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_view::*;
use crate::cids::*;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use crate::api_spec::qs_credit::plain_frames;
use crate::glue::TlsCall;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use quic::rfc_tokens::has_token;
use h3::message::SpecResponse;
use quic::api_spec::h3s_compose::*;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use quic::api_spec::conn_vocab::unfold::{lemma_unfold_v_draws_spec, lemma_unfold_v_transmit_ok};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::conn::{packet_drawn, rand_cids};
use quic::datagram::{PathId, SpecOutDatagram, SpecOutPacket, SpecPlain};
use quic::h3_server_api::SendError;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::route::CidUpdate;
use quic::tp::TransportParams;

verus! {

/// The connection IDs it issued as they were drawn, by sequence number.
pub open spec fn draws_of(q: SpecQuicServer) -> Seq<Seq<u8>> {
    q.h3s.conn.cids.issued_g
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.9.1
//# a server MUST discard Initial keys when it first
//# successfully processes a Handshake packet.
// scope: Thus, a client MUST discard Initial keys when it first sends a Handshake packet and: the client's half; this is the server.
/// `x` is the client's own first connection ID, which its Initial packets carry, and no Handshake packet was taken: `x` still names
/// the connection. Read from the log, as the acts of a life are.
pub open spec fn first_held(q: SpecQuicServer, x: Seq<u8>) -> bool {
    x == odcid_of(q.log) && forall|pn: u64| !#[trigger] was_got(q.log, PacketKind::Handshake, pn)
}

/// `x` is the client's own first connection ID, and no Handshake packet was taken unless as the last of all: the connection keeps
/// the ID while its record holds no Handshake packet, and one whose processing ended the connection is not in it.
pub open spec fn first_kept(q: SpecQuicServer, x: Seq<u8>) -> bool {
    x == odcid_of(q.log) && crate::api_spec::qs_link::hs_final(got_pkts(q.log))
}

/// `x` is an ID of the connection's: a draw of its, whose sequence number fits its field, or the client's first while that is kept.
pub open spec fn own_id(q: SpecQuicServer, x: Seq<u8>) -> bool {
    draws_of(q).contains(x) && draws_of(q).len() <= u64::MAX || first_kept(q, x)
}

/// A call that takes no datagram and no random input keeps them.
pub proof fn lemma_own_kept(old: SpecQuicServer, new: SpecQuicServer, x: Seq<u8>)
    requires
        own_id(old, x),
        ({
            ||| qs_retire_step(old, new)
            ||| crate::api::qs_count_step(old, new)
            ||| exists|now: u64, p: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(old, now, new, p, o)
            ||| exists|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, r: Result<(), SendError>| #[trigger]
                respond_step(old, id, resp, fin, new, e, r)
        }),
    ensures
        own_id(new, x),
{
    lemma_drew_none(old, new);
    if exists|now: u64, p: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(old, now, new, p, o) {
        reveal(transmit_step);
        reveal(qs_tx_kp);
    }
    if exists|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, r: Result<(), SendError>| #[trigger]
        respond_step(old, id, resp, fin, new, e, r) {
        reveal(respond_step);
    }
    assert(new.log == old.log);
}

/// A reset candidate draws no ID and keeps the log (RFC 9000 §10.3.1).
pub proof fn lemma_own_reset(old: SpecQuicServer, tail: Seq<u8>, now: u64, new: SpecQuicServer, ev: Seq<AppEvent>, x: Seq<u8>)
    requires
        own_id(old, x),
        qs_reset_step(old, tail, now, new, ev),
    ensures
        own_id(new, x),
{
    crate::cids::lemma_issues_reset(old, tail, now, new, ev);
    lemma_drew_empty(old, new);
    reveal(qs_reset_step);
    assert(new.log == old.log);
}

/// After a poll the table routes nothing but the connection's own.
pub proof fn lemma_polled_own(old: SpecQuicServer, new: SpecQuicServer, out: Seq<CidUpdate>, x: Seq<u8>)
    requires
        qs_poll_cids_step(old, new, out),
        crate::api::qs_inv(new),
        quic::api::conn::conn_inv(new.h3s.conn),
        qs_clean(new),
        qs_routed(new).contains(x),
    ensures
        own_id(new, x),
{
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_updates_spec(new.h3s.conn);
    lemma_routed_named(new, x);
}

/// The connection IDs routed to a connection whose log of updates moves none are its own draws, and the client's first while it is kept.
pub proof fn lemma_routed_named(q: SpecQuicServer, x: Seq<u8>)
    requires
        crate::api::qs_inv(q),
        quic::api::conn::conn_inv(q.h3s.conn),
        qs_clean(q),
        forall|i: int| 0 <= i < qlog(q).len() ==> !((#[trigger] qlog(q)[i]) is Add) && !(qlog(q)[i] is Remove),
        qs_routed(q).contains(x),
    ensures
        own_id(q, x),
{
    let c = q.h3s.conn;
    reveal(taken_same);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_updates_spec(c);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_odcid_spec(c);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_recv(c, PacketKind::Handshake);
    assert forall|i: int| 0 <= i < c.cids.cid_updates.len() implies !((#[trigger] c.cids.cid_updates[i]) is Add) && !(c.cids.cid_updates[i]
        is Remove) by {
        assert(qlog(q)[i] == c.cids.cid_updates[i]);
    }
    quic::conn::lemma_routed_ours(c, x);
}

/// The connection's own record says it too.
pub proof fn lemma_first_held(q: SpecQuicServer, x: Seq<u8>)
    requires
        crate::api::qs_inv(q),
        first_held(q, x),
    ensures
        quic::conn::first_used(q.h3s.conn),
        x == q.h3s.conn.hs.ids@.odcid,
{
    let c = q.h3s.conn;
    reveal(taken_same);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_odcid_spec(c);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_recv(c, PacketKind::Handshake);
    let r = c.v_recv(PacketKind::Handshake).received_pns();
    assert forall|pn: u64| !#[trigger] r.contains(pn) by {
        if r.contains(pn) {
            assert(c.v_recv(PacketKind::Handshake).received_pns().contains(pn));
            assert(was_got(q.log, PacketKind::Handshake, pn));
        }
    }
    assert(r =~= Set::<u64>::empty());
}

/// A packet of the log had a NEW_CONNECTION_ID frame with the stateless reset token `t`.
pub open spec fn token_given(log: Seq<TlsCall>, t: Seq<u8>) -> bool {
    exists|i: int| 0 <= i < plain_frames(got_pkts(log)).len() && has_token(#[trigger] plain_frames(got_pkts(log))[i], t)
}

/// Frame `j` of packet `i` is one of the frames.
pub proof fn lemma_frame_in(ps: Seq<SpecPlain>, i: int, j: int) -> (m: int)
    requires
        0 <= i < ps.len(),
        0 <= j < ps[i].frames.len(),
    ensures
        0 <= m < plain_frames(ps).len(),
        plain_frames(ps)[m] == ps[i].frames[j],
    decreases ps.len(),
{
    if i == ps.len() - 1 {
        plain_frames(ps.drop_last()).len() + j
    } else {
        lemma_frame_in(ps.drop_last(), i, j)
    }
}

/// The client gave each token that the connection has registered with the table (RFC 9000 §10.3.1), by the logs alone.
pub proof fn lemma_told_given(q: SpecQuicServer, t: [u8; 16])
    requires
        quic::rfc_tokens::registered_told(q.h3s.conn),
        crate::api_spec::qs_link::pkts_told(q),
        q.h3s.conn.cids.tokens_registered.contains(t),
    ensures
        token_given(q.log, t@),
{
    let l = q.h3s.conn.rx_log;
    reveal(crate::api_spec::qs_link::pkts_told);
    assert(quic::rfc_tokens::token_told(l, t@)) by {
        reveal(quic::rfc_tokens::registered_told);
    }
    let (i, j) = choose|i: int, j: int| #[trigger] quic::rfc_tokens::token_at(l, i, j, t@);
    let ps = crate::api_spec::qs_link::rx_pkts(q.h3s.conn);
    assert(ps[i] == l[i].p);
    let m = lemma_frame_in(ps, i, j);
}

/// `transmit`'s datagram carries only connection IDs drawn before the call, which draws none.
#[verifier::spinoff_prover]
pub proof fn lemma_transmit_drawn(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: PathId, out: Seq<u8>)
    requires
        transmit_step(old, now, new, Some(p), out),
    ensures
        forall|i: int|
            0 <= i < new.h3s.conn.v_out_log().last().packets.len() ==> packet_drawn(
                draws_of(old),
                #[trigger] new.h3s.conn.v_out_log().last().packets[i],
            ),
{
    reveal(transmit_step);
    reveal(qs_tx_kp);
    reveal(h3s_step_transmit);
    let i = qs_updated(old, now, true);
    let m = choose|m: SpecQuicServer| #[trigger] qs_poll_close(i, m, now) && qs_tx_kp(m, now, new, Some(p), out);
    crate::qsg::kp::lemma_aead_close_kept(i, m, now);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg) && dg is Some
        && (dg matches Some(x) ==> Some(p) == Some(x.path));
    let d = dg->0;
    lemma_unfold_v_draws_spec(m.h3s.conn);
    lemma_unfold_v_transmit_ok(m.h3s.conn, new.h3s.conn, d);
    assert(new.h3s.conn.v_out_log().last() == d);
}

/// A connection `accept` made issued the first ID and draws of `r` only.
pub proof fn lemma_drew_accept(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, new: SpecQuicServer,
    ev: Seq<AppEvent>)
    requires
        accepted_ok(d, path, now, r, tp, Some(new), ev),
    ensures
        draws_of(new).len() > 0,
        forall|a: int| 0 <= a < draws_of(new).len() ==> qs_rand_cids(r).contains(#[trigger] draws_of(new)[a]),
{
    lemma_accept_state(d, path, now, r, tp, new, ev);
}

/// The calls that take random input issue its draws only.
pub proof fn lemma_drew(old: SpecQuicServer, new: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand,
    rand: Seq<u8>, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    ensures
        receive_step(old, d, path, now, r, new, ev) ==> drew(old, new, qs_rand_cids(r)),
        timeout_step(old, now, rand, new, ev) ==> drew(old, new, rand_cids(rand)),
        pump_step(old, now, r, new, ev, prog) ==> drew(old, new, qs_rand_cids(r)),
        qs_reset_step(old, d, now, new, ev) ==> drew(old, new, Seq::empty()),
{
    if receive_step(old, d, path, now, r, new, ev) {
        lemma_issues_receive(old, d, path, now, r, new, ev);
    }
    if timeout_step(old, now, rand, new, ev) {
        lemma_issues_timeout(old, now, rand, new, ev);
    }
    if pump_step(old, now, r, new, ev, prog) {
        reveal(pump_step);
        lemma_issues_of(old, new, qs_rand_cids(r), qs_rand_cids(r));
    }
    if qs_reset_step(old, d, now, new, ev) {
        lemma_issues_reset(old, d, now, new, ev);
    }
}

/// The others issue none.
pub proof fn lemma_drew_none(old: SpecQuicServer, new: SpecQuicServer)
    ensures
        forall|now: u64, p: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(old, now, new, p, o) ==> draws_of(new) == draws_of(old),
        forall|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(old, new, out) ==> draws_of(new) == draws_of(old),
        qs_retire_step(old, new) ==> draws_of(new) == draws_of(old),
        crate::api::qs_count_step(old, new) ==> draws_of(new) == draws_of(old),
        forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
            respond_step(old, id, resp, fin, new, e, x) ==> draws_of(new) == draws_of(old),
        forall|e: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, e) ==> draws_of(new) == draws_of(old),
        forall|t: u64| #[trigger] qs_end_step(old, new, t) ==> draws_of(new) == draws_of(old),
{
    assert forall|now: u64, p: Option<PathId>, o: Seq<u8>| #[trigger] transmit_step(old, now, new, p, o) implies draws_of(new)
        == draws_of(old) by {
        lemma_issues_transmit(old, now, new, p, o);
        lemma_drew_empty(old, new);
    }
    if qs_retire_step(old, new) {
        lemma_issues_retire(old, new);
        lemma_drew_empty(old, new);
    }
    if crate::api::qs_count_step(old, new) {
        crate::cids::lemma_issues_count(old, new);
        lemma_drew_empty(old, new);
    }
    assert forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
        respond_step(old, id, resp, fin, new, e, x) implies draws_of(new) == draws_of(old) by {
        lemma_issues_respond(old, id, resp, fin, new, e, x);
        lemma_drew_empty(old, new);
    }
    assert forall|e: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, e) implies draws_of(new) == draws_of(old) by {
        lemma_issues_goaway(old, new, e);
        lemma_drew_empty(old, new);
    }
    assert forall|t: u64| #[trigger] qs_end_step(old, new, t) implies draws_of(new) == draws_of(old) by {
        lemma_issues_end(old, new, t);
        lemma_drew_empty(old, new);
    }
}

/// A Stateless Reset taken draws nothing.
pub proof fn lemma_reset_drew_none(old: SpecQuicServer, tail: Seq<u8>, now: u64, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_reset_step(old, tail, now, new, ev),
    ensures
        draws_of(new) == draws_of(old),
{
    crate::cids::lemma_issues_reset(old, tail, now, new, ev);
    lemma_drew_empty(old, new);
}

/// No draw, none issued.
proof fn lemma_drew_empty(a: SpecQuicServer, b: SpecQuicServer)
    requires
        drew(a, b, Seq::empty()),
    ensures
        draws_of(b) == draws_of(a),
{
    let (g0, g1) = (draws_of(a), draws_of(b));
    if g0.len() < g1.len() {
        assert(Seq::<Seq<u8>>::empty().contains(g1[g0.len() as int]));
    }
    assert(g1 =~= g0);
}

} // verus!
