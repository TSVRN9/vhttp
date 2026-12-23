//! Phase 9b P4 at `QuicServerApi` (rule 6's second fact): a connection that has left Open keeps the close it
//! recorded through every call (`lemma_close_kept`), and every datagram `transmit` returns while it is Closing is that
//! close, sealed: each packet's payload is CONNECTION_CLOSE with the recorded code at its key level and nothing else
//! (`lemma_close_dgram`). `closed_with` (quic p9c.rs) is the first fact, which each closing step states.
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_view::*;
#[cfg(verus_keep_ghost)]  // the lemmas are erased in a plain build
use crate::cids::{
    lemma_issues_body, lemma_issues_end, lemma_issues_goaway, lemma_issues_receive, lemma_issues_reset, lemma_issues_respond,
    lemma_issues_retire, lemma_issues_transmit, lemma_routed, routed_kept,
};
use h3::message::SpecResponse;
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::conn_vocab::unfold::{lemma_unfold_v_close_spec, lemma_unfold_v_deadline_passed, lemma_unfold_v_now_spec, lemma_unfold_v_phase_spec, lemma_unfold_v_timed_out};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::conn_vocab::v_transmit_ok;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::h3s_compose::{h3s_conn_only, h3s_step_on_timeout, h3s_step_pump, h3s_step_transmit};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::conn_step::conn_step_on_timeout;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::p4d_pipe::rfc_protect_datagram_kp;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::p9c::{close_carries, close_carries_at, close_frame_spec, closed_with};
use quic::codes::AEAD_LIMIT_REACHED;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::conn::{conn_close_kept, conn_pn_spent, conn_stranded};
use quic::payload::PacketKind;
use quic::datagram::{PathId, SpecOutDatagram, SpecOutPacket};
use quic::h3_server_api::SendError;
use quic::api_spec::h3s_view::SpecH3Server;
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::payload::{non_padding, rfc_payload, theorem_payload_padded};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::protect::spec_plaintext;
use quic::route::CidUpdate;

verus! {

/// `p`'s plaintext, read back by RFC 9000 §12.4's rules, is one or more CONNECTION_CLOSE frames, each the one for the
/// close `c` at `p`'s level (§10.2.3), and no other frame.
pub open spec fn close_packet_rfc(p: SpecOutPacket, c: (bool, u64, Seq<u8>)) -> bool {
    rfc_payload(spec_plaintext(p), p.kind) matches Ok(fs) && fs.len() > 0 && forall|j: int|
        0 <= j < fs.len() ==> #[trigger] fs[j] == close_frame_spec(c.0, c.1, c.2, p.kind)
}

/// What `transmit` returned (`out`, from the logged datagram `l`) for the close `c`, under the keys `i` holds.
pub open spec fn close_dgram_ok(i: SpecQuicServer, l: SpecOutDatagram, c: (bool, u64, Seq<u8>), out: Seq<u8>) -> bool {
    &&& out == rfc_protect_datagram_kp(l, i.keys, i.kp).0
    &&& l.packets.len() > 0
    &&& forall|k: int| 0 <= k < l.packets.len() ==> close_packet_rfc(#[trigger] l.packets[k], c)
}

proof fn lemma_non_padding_id(fs: Seq<quic::frame::SpecFrame>)
    requires
        forall|j: int| 0 <= j < fs.len() ==> !(#[trigger] fs[j] is Padding),
    ensures
        non_padding(fs) == fs,
    decreases fs.len(),
{
    if fs.len() > 0 {
        lemma_non_padding_id(fs.skip(1));
        assert(seq![fs[0]] + fs.skip(1) =~= fs);
    } else {
        assert(fs =~= Seq::empty());
    }
}

/// The packets of a datagram that carries the close `c` read back as `c`'s CONNECTION_CLOSE.
pub proof fn lemma_close_dgram_rfc(o: SpecConn, n: SpecConn, l: SpecOutDatagram, c: (bool, u64, Seq<u8>))
    requires
        close_carries(o, l),
        o.v_close_spec() == Some(c),
        v_transmit_ok(o, n, l),
    ensures
        forall|k: int| 0 <= k < l.packets.len() ==> close_packet_rfc(#[trigger] l.packets[k], c),
{
    assert forall|k: int| 0 <= k < l.packets.len() implies close_packet_rfc(#[trigger] l.packets[k], c) by {
        let p = l.packets[k];
        assert forall|j: int| 0 <= j < p.frames.len() implies #[trigger] p.frames[j] == close_frame_spec(
            c.0, c.1, c.2, p.kind) by {
            assert(l.packets[k].frames[j] == close_frame_spec(c.0, c.1, c.2, l.packets[k].kind));
        }
        lemma_non_padding_id(p.frames);
        theorem_payload_padded(p.frames, p.padding, p.kind);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.3
//# When sending a CONNECTION_CLOSE frame, the goal is to ensure that the
//# peer will process the frame.  Generally, this means sending the frame
//# in a packet with the highest level of packet protection to avoid the
//# packet being discarded.  After the handshake is confirmed (see
//# Section 4.1.2 of [QUIC-TLS]), an endpoint MUST send any
//# CONNECTION_CLOSE frames in a 1-RTT packet.
/// Every datagram `transmit` returns on a Closing connection carries the recorded close, at the live levels and the
/// highest of them (`close_carries`), and is that datagram sealed; one returned by the call that itself closes with
/// AEAD_LIMIT_REACHED (RFC 9001 §6.6) carries that code. Draining and Closed send nothing.
pub proof fn lemma_close_dgram(old: SpecQuicServer, now: u64, new: SpecQuicServer, r: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(old, now, new, r, out),
    ensures
        ({
            let c0 = old.v_conn_spec();
            let c1 = new.v_conn_spec();
            let i = qs_updated(old, now, r is Some);
            let l = c1.v_out_log().last();
            &&& c0.v_phase_spec() is Draining || c0.v_phase_spec() is Closed ==> r is None
            &&& c0.v_phase_spec() is Closing && r is Some ==> c1.v_out_log() == c0.v_out_log().push(l)
                && close_carries(c0, l) && close_dgram_ok(i, l, c0.v_close_spec()->Some_0, out)
            &&& c0.v_phase_spec() is Open && qs_close_due(i, now) ==> {
                let a = (false, AEAD_LIMIT_REACHED, Seq::<u8>::empty());
                &&& !(c1.v_phase_spec() is Open) && c1.v_close_spec() == Some(a)
                &&& r is Some ==> close_dgram_ok(i, l, a, out)
            }
        }),
{
    reveal(transmit_step);
    let i = qs_updated(old, now, r is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(i, m, now) && qs_tx_kp(m, now, new, r, out);
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg) && (r is Some
        <==> dg is Some) && (dg matches Some(x) ==> r == Some(x.path));
    reveal(h3s_step_transmit);
    let (cm, c1) = (m.h3s.conn, new.h3s.conn);
    if dg is Some {
        let l = c1.v_out_log().last();
        assert(cm.v_out_log().push(dg->Some_0).last() == dg->Some_0);
        if cm.v_phase_spec() is Closing {
            lemma_close_dgram_rfc(cm, c1, l, cm.v_close_spec()->Some_0);
        }
    }
}

/// A step that writes nothing of the lifecycle keeps the phase and the recorded close.
pub proof fn lemma_close_same(o: SpecConn, c: SpecConn)
    requires
        c.lc == o.lc,
    ensures
        conn_close_kept(o, c),
{
    lemma_unfold_v_phase_spec(o);
    lemma_unfold_v_phase_spec(c);
    lemma_unfold_v_close_spec(o);
    lemma_unfold_v_close_spec(c);
}

/// No call reopens a connection or changes the close it recorded (RFC 9000 §10.2: "An endpoint in the closing state"
/// keeps answering with the one CONNECTION_CLOSE): with `lemma_close_dgram`, every datagram sent after a close carries
/// that close.
pub proof fn lemma_close_kept(
    old: SpecQuicServer,
    new: SpecQuicServer,
    out: Seq<CidUpdate>,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    r: SpecRand,
    rand: Seq<u8>,
    ev: Seq<AppEvent>,
    prog: (nat, nat, nat),
    p: Option<PathId>,
    o: Seq<u8>,
)
    requires
        ({
            ||| receive_step(old, d, path, now, r, new, ev)
            ||| timeout_step(old, now, rand, new, ev)
            ||| pump_step(old, now, r, new, ev, prog)
            ||| qs_reset_step(old, d, now, new, ev)
            ||| transmit_step(old, now, new, p, o)
            ||| qs_retire_step(old, new)
            ||| qs_poll_cids_step(old, new, out)
            ||| exists|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
                respond_step(old, id, resp, fin, new, e, x)
            ||| exists|id: u64, data: Seq<u8>, fin: bool, e: Seq<AppEvent>, x: Result<usize, SendError>| #[trigger]
                send_body_step(old, id, data, fin, new, e, x)
        }),
    ensures
        conn_close_kept(old.v_conn_spec(), new.v_conn_spec()),
{
    let tp = arbitrary();
    lemma_routed(old, new, out, d, path, now, r, rand, ev, prog, tp, p, o);
    if qs_poll_cids_step(old, new, out) {  // it writes neither
        lemma_close_same(old.h3s.conn, new.h3s.conn);
    }
}

/// One of the deadlines that end `c` without a word has passed at `t`: the idle timeout (RFC 9000 §10.1), the
/// handshake's while it is not complete, or the closing or draining period's end (§10.2). Or the validation of the
/// path in use has failed and `n`, the connection after, has no path left to send on (§8.2.4, §9.3.2).
pub open spec fn timer_ground(c: SpecConn, n: SpecConn, t: u64) -> bool {
    ||| c.v_deadline_passed(t)
    ||| quic::path::expired(c.paths.paths.path(c.paths.paths.active_spec()), t, c.v_pto_spec()) && quic::api_spec::p10a::no_fallback(
        n.paths.paths,
        n.cids.peer_cids.entries(),
    )
}

/// The later of the call's time and the connection's clock.
pub open spec fn clock_at(c: SpecConn, now: u64) -> u64 {
    if now > c.v_now_spec() { now } else { c.v_now_spec() }
}

/// Why a call ended a connection silently (its phase Closed, no CONNECTION_CLOSE owed): it has nowhere to send, or, on
/// the timer's call only (`at`), a deadline has passed, or, on a poll for a datagram only (`poll`), no packet number.
pub open spec fn end_ground(c: SpecConn, n: SpecConn, at: Option<u64>, poll: bool) -> bool {
    ||| conn_stranded(n)
    ||| at matches Some(now) && timer_ground(c, n, clock_at(c, now))
    ||| poll && exists|k: PacketKind| #[trigger] conn_pn_spent(n, k)
}

/// The connection has ended: it sends nothing more, not even a CONNECTION_CLOSE.
pub open spec fn conn_ended(q: SpecQuicServer) -> bool {
    q.v_conn_spec().v_phase_spec() is Closed
}

/// `end_ground` for a connection that was not Closed and is.
pub open spec fn end_ok(old: SpecQuicServer, new: SpecQuicServer, at: Option<u64>, poll: bool) -> bool {
    conn_ended(new) && !conn_ended(old) ==> end_ground(old.v_conn_spec(), new.v_conn_spec(), at, poll)
}

/// The timer's call: `on_timeout`, whose own ends are `v_timed_out`'s, then h3's pump.
#[verifier::spinoff_prover]
proof fn lemma_end_timeout(old: SpecQuicServer, now: u64, rand: Seq<u8>, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        timeout_step(old, now, rand, new, ev),
    ensures
        end_ok(old, new, Some(now), false),
{
    reveal(timeout_step);
    reveal(h3s_step_on_timeout);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_timeout(old.h3s.conn, m.conn, now, rand)
        && h3s_conn_only(old.h3s, m) && h3s_step_pump(m, new.h3s, Seq::empty(), ev);
    reveal(h3s_step_pump);
    let c = old.h3s.conn;
    lemma_unfold_v_timed_out(m.conn, c, now);
    lemma_unfold_v_now_spec(m.conn);
    lemma_unfold_v_deadline_passed(c, m.conn.v_now_spec());
    lemma_unfold_v_deadline_passed(c, clock_at(c, now));
    lemma_unfold_v_phase_spec(c);
    lemma_unfold_v_phase_spec(m.conn);
}

/// A poll for a datagram: the key phase's step and the AEAD limit's close end nothing silently, so the end is
/// `poll_transmit`'s.
#[verifier::spinoff_prover]
pub proof fn lemma_end_transmit(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        transmit_step(old, now, new, p, o),
    ensures
        end_ok(old, new, None, true),
{
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(i, m, now) && qs_tx_kp(m, now, new, p, o);
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg) && (p is Some
        <==> dg is Some) && (dg matches Some(x) ==> p == Some(x.path));
    reveal(h3s_step_transmit);
}

/// Every silent end has its ground, whatever the call.
pub proof fn lemma_end_ground(
    old: SpecQuicServer,
    new: SpecQuicServer,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    r: SpecRand,
    rand: Seq<u8>,
    ev: Seq<AppEvent>,
    prog: (nat, nat, nat),
    p: Option<PathId>,
    o: Seq<u8>,
)
    ensures
        receive_step(old, d, path, now, r, new, ev) ==> end_ok(old, new, None, false),
        pump_step(old, now, r, new, ev, prog) ==> end_ok(old, new, None, false),
        crate::api_spec::qs_ensures::qs_ensures_on_reset_candidate(old, new, d, now, Seq::empty(), ev) ==> end_ok(old, new, None, false),
        forall|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(old, new, out) ==> end_ok(old, new, None, false),
        qs_retire_step(old, new) ==> end_ok(old, new, None, false),
        timeout_step(old, now, rand, new, ev) ==> end_ok(old, new, Some(now), false),
        transmit_step(old, now, new, p, o) ==> end_ok(old, new, None, true),
        forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
            respond_step(old, id, resp, fin, new, e, x) ==> end_ok(old, new, None, false),
        forall|id: u64, data: Seq<u8>, fin: bool, e: Seq<AppEvent>, x: Result<usize, SendError>| #[trigger]
            send_body_step(old, id, data, fin, new, e, x) ==> end_ok(old, new, None, false),
        forall|e: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, e) ==> end_ok(old, new, None, false),
        forall|t: u64| #[trigger] qs_end_step(old, new, t) ==> end_ok(old, new, None, false),
{
    if receive_step(old, d, path, now, r, new, ev) {
        lemma_issues_receive(old, d, path, now, r, new, ev);
    }
    if pump_step(old, now, r, new, ev, prog) {
        reveal(pump_step);
    }
    if qs_retire_step(old, new) {
        lemma_issues_retire(old, new);
    }
    if timeout_step(old, now, rand, new, ev) {
        lemma_end_timeout(old, now, rand, new, ev);
    }
    if transmit_step(old, now, new, p, o) {
        lemma_end_transmit(old, now, new, p, o);
    }
    assert forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
        respond_step(old, id, resp, fin, new, e, x) implies end_ok(old, new, None, false) by {
        lemma_issues_respond(old, id, resp, fin, new, e, x);
    }
    assert forall|id: u64, data: Seq<u8>, fin: bool, e: Seq<AppEvent>, x: Result<usize, SendError>| #[trigger]
        send_body_step(old, id, data, fin, new, e, x) implies end_ok(old, new, None, false) by {
        lemma_issues_body(old, id, data, fin, new, e, x);
    }
    assert forall|e: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, e) implies end_ok(old, new, None, false) by {
        lemma_issues_goaway(old, new, e);
    }
    assert forall|t: u64| #[trigger] qs_end_step(old, new, t) implies end_ok(old, new, None, false) by {
        lemma_issues_end(old, new, t);
    }
}

/// A connection `accept` returned ended: it had nowhere to send.
pub proof fn lemma_accept_end(
    d: Seq<u8>,
    path: PathId,
    now: u64,
    r: SpecRand,
    tp: quic::tp::TransportParams,
    new: SpecQuicServer,
    ev: Seq<AppEvent>,
)
    requires
        accepted_ok(d, path, now, r, tp, Some(new), ev),
    ensures
        conn_ended(new) ==> conn_stranded(new.v_conn_spec()),
{
    crate::cids::lemma_accept_state(d, path, now, r, tp, new, ev);
}

} // verus!
