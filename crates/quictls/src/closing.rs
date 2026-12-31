//! Phase 9b P4 at `QuicServerApi` (rule 6's second fact): a connection that has left Open keeps the close it
//! recorded through every call (`lemma_close_kept`), and every datagram `transmit` returns while it is Closing is that
//! close, sealed: each packet's payload is CONNECTION_CLOSE with the recorded code at its key level and nothing else
//! (`lemma_close_dgram`). `closed_with` (quic p9c.rs) is the first fact, which each closing step states.
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
use crate::api_spec::qs_kp::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api_spec::qs_ensures::qs_ensures_settle;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_view::*;
#[cfg(verus_keep_ghost)]  // the lemmas are erased in a plain build
use crate::cids::{
    lemma_issues_body, lemma_issues_end, lemma_issues_goaway, lemma_issues_of, lemma_issues_receive, lemma_issues_reset, lemma_issues_respond,
    lemma_issues_retire, lemma_issues_timeout, lemma_issues_transmit, lemma_routed, lemma_refeed_cids, lemma_settle_cids, routed_kept,
};
#[cfg(verus_keep_ghost)]  // the lemmas are erased in a plain build
use crate::qsg::kp::lemma_aead_close_kept;
use h3::message::SpecResponse;
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::conn_vocab::unfold::{lemma_unfold_v_close_spec, lemma_unfold_v_closes, lemma_unfold_v_deadline_passed, lemma_unfold_v_now_spec, lemma_unfold_v_phase_spec, lemma_unfold_v_timed_out};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::conn_vocab::v_transmit_ok;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::h3s_compose::{h3s_conn_only, h3s_step_on_timeout, h3s_step_pump, h3s_step_transmit};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::conn_step::{conn_step_on_datagram, conn_step_on_reset_candidate, conn_step_on_timeout};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::p4d_pipe::{h3s_step_receive_kp, h3s_step_refeed_kp, rfc_protect_datagram_kp, rx_of_kp};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::pipe_step::{accept_counted, accept_cx, accept_datagram_step, accept_mid, again_len, all_to_spec, header_dcid, pass_cx, pipe_mid};
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use quic::api_spec::passes::{first_ok, lemma_first_pass, lemma_passes_keep, open_next_kp, pass_at, passes, PassCx};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::p4d::SpecKeyPhase;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::p4d_pipe::accept_failed;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api::conn::conn_inv;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::p4d_pipe::rfc_open_datagram_kp;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::pipeline::rx_keys;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::p9c::{close_carries, close_carries_at, close_frame_spec, closed_with};
use quic::aead::SpecKeyPair;
use quic::codes::{AEAD_LIMIT_REACHED, INTERNAL_ERROR};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::cid::LOCAL_CID_LEN;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::rfc_conn::conn_frames_lawful;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::conn::{conn_close_kept, conn_pn_spent, conn_stranded, conn_close_refused, conn_error_ends, conn_frames_judged, error_code_v};
use quic::payload::PacketKind;
use quic::datagram::{PathId, SpecOutDatagram, SpecOutPacket};
use quic::h3_server_api::SendError;
use quic::api_spec::h3s_view::SpecH3Server;
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::payload::{non_padding, rfc_payload, theorem_payload_padded};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::header::rfc_header;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::protect::{rfc_open_datagram, spec_plaintext, SpecRx};
use quic::tp::TransportParams;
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

/// The connection has left Open and recorded the close `x`.
pub open spec fn has_ended(q: SpecQuicServer, x: (bool, u64, Seq<u8>)) -> bool {
    !(q.v_conn_spec().v_phase_spec() is Open) && q.v_conn_spec().v_close_spec() == Some(x)
}

/// The datagram `out`, sent from the state `q` at `now`, is the close `x` and nothing else, sealed under the keys `q`
/// holds (after a key update that is due, RFC 9001 §6.6).
pub open spec fn close_sent(q: SpecQuicServer, now: u64, x: (bool, u64, Seq<u8>), out: Seq<u8>) -> bool {
    has_ended(q, x) && exists|l: SpecOutDatagram| #[trigger] close_carries(q.v_conn_spec(), l) && close_dgram_ok(
        qs_initiate(q, now),
        l,
        x,
        out,
    )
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
            &&& c0.v_phase_spec() is Open && !(c1.v_phase_spec() is Open) && c1.v_close_spec() == Some(
                (false, INTERNAL_ERROR, Seq::<u8>::empty())) && r is Some ==> close_dgram_ok(
                i, l, (false, INTERNAL_ERROR, Seq::<u8>::empty()), out)
        }),
{
    reveal(transmit_step);
    let i = qs_updated(old, now, r is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_poll_close(i, m, now) && qs_tx_kp(m, now, new, r, out);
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
    lemma_unfold_v_closes(o);
    lemma_unfold_v_closes(c);
}

/// No call reopens a connection or changes the close it recorded (RFC 9000 §10.2: "An endpoint in the closing state"
/// keeps answering with the one CONNECTION_CLOSE): with `lemma_close_dgram`, every datagram sent after a close carries
/// that close.
pub proof fn lemma_close_kept(old: SpecQuicServer, new: SpecQuicServer)
    ensures
        forall|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger]
            receive_step(old, d, path, now, r, new, ev) ==> quic::conn::conn_why_kept(old.v_conn_spec(), new.v_conn_spec()),
        forall|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger]
            timeout_step(old, now, rand, new, ev) ==> quic::conn::conn_why_kept(old.v_conn_spec(), new.v_conn_spec()),
        forall|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger]
            pump_step(old, now, r, new, ev, p) ==> quic::conn::conn_why_kept(old.v_conn_spec(), new.v_conn_spec()),
        forall|d: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger]
            qs_reset_step(old, d, now, new, ev) ==> quic::conn::conn_why_kept(old.v_conn_spec(), new.v_conn_spec()),
        forall|now: u64, p: Option<PathId>, o: Seq<u8>| #[trigger]
            transmit_step(old, now, new, p, o) ==> quic::conn::conn_why_kept(old.v_conn_spec(), new.v_conn_spec()),
        forall|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(old, new, out) ==> quic::conn::conn_why_kept(
            old.v_conn_spec(), new.v_conn_spec()),
        qs_retire_step(old, new) ==> quic::conn::conn_why_kept(old.v_conn_spec(), new.v_conn_spec()),
        forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
            respond_step(old, id, resp, fin, new, e, x) ==> quic::conn::conn_why_kept(old.v_conn_spec(), new.v_conn_spec()),
        forall|id: u64, data: Seq<u8>, fin: bool, e: Seq<AppEvent>, x: Result<usize, SendError>| #[trigger]
            send_body_step(old, id, data, fin, new, e, x) ==> quic::conn::conn_why_kept(old.v_conn_spec(), new.v_conn_spec()),
        forall|e: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, e) ==> quic::conn::conn_why_kept(old.v_conn_spec(), new.v_conn_spec()),
        forall|t: u64| #[trigger] qs_end_step(old, new, t) ==> quic::conn::conn_why_kept(old.v_conn_spec(), new.v_conn_spec()),
{
    let (o, n) = (old.v_conn_spec(), new.v_conn_spec());
    assert forall|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger]
        receive_step(old, d, path, now, r, new, ev) implies quic::conn::conn_why_kept(o, n) by {
        lemma_issues_receive(old, d, path, now, r, new, ev);
    }
    assert forall|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger]
        timeout_step(old, now, rand, new, ev) implies quic::conn::conn_why_kept(o, n) by {
        lemma_issues_timeout(old, now, rand, new, ev);
    }
    assert forall|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger]
        pump_step(old, now, r, new, ev, p) implies quic::conn::conn_why_kept(o, n) by {
        reveal(pump_step);
        lemma_issues_of(old, new, qs_rand_cids(r), qs_rand_cids(r));
    }
    assert forall|d: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger]
        qs_reset_step(old, d, now, new, ev) implies quic::conn::conn_why_kept(o, n) by {
        lemma_issues_reset(old, d, now, new, ev);
    }
    assert forall|now: u64, p: Option<PathId>, out: Seq<u8>| #[trigger]
        transmit_step(old, now, new, p, out) implies quic::conn::conn_why_kept(o, n) by {
        lemma_issues_transmit(old, now, new, p, out);
    }
    assert forall|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(old, new, out) implies quic::conn::conn_why_kept(o, n) by {
        lemma_close_same(old.h3s.conn, new.h3s.conn);
    }
    if qs_retire_step(old, new) {
        lemma_issues_retire(old, new);
    }
    assert forall|id: u64, resp: SpecResponse, fin: bool, e: Seq<AppEvent>, x: Result<(), SendError>| #[trigger]
        respond_step(old, id, resp, fin, new, e, x) implies quic::conn::conn_why_kept(o, n) by {
        lemma_issues_respond(old, id, resp, fin, new, e, x);
    }
    assert forall|id: u64, data: Seq<u8>, fin: bool, e: Seq<AppEvent>, x: Result<usize, SendError>| #[trigger]
        send_body_step(old, id, data, fin, new, e, x) implies quic::conn::conn_why_kept(o, n) by {
        lemma_issues_body(old, id, data, fin, new, e, x);
    }
    assert forall|e: Seq<AppEvent>| #[trigger] qs_goaway_step(old, new, e) implies quic::conn::conn_why_kept(o, n) by {
        lemma_issues_goaway(old, new, e);
    }
    assert forall|t: u64| #[trigger] qs_end_step(old, new, t) implies quic::conn::conn_why_kept(o, n) by {
        lemma_issues_end(old, new, t);
    }
}

// ---- a packet in error (S1) ------------------------------------------------------------------------------------------

/// The connection left Open recording the close `(app, code)`, with no reason text.
pub open spec fn ended_with(c: SpecConn, app: bool, code: u64) -> bool {
    !(c.v_phase_spec() is Open) && c.v_close_spec() == Some((app, code, Seq::<u8>::empty()))
}

/// What `receive` opens of the datagram `d` under the keys held: its packets, and the error that stopped it with the
/// packet in error. RFC 9000 §12.4, §17.2 and §17.3.1's codes and §19's frame rules are `rfc_payload`'s and
/// `rfc_open`'s, which the error is read from (`rfc_open_datagram_kp`).
pub open spec fn received_rx(old: SpecQuicServer, d: Seq<u8>, now: u64) -> SpecRx {
    rx_of_kp(old.h3s.conn, old.keys, old.kp, old.failed_lh, qs_nn(old), d, now).0
}

/// What the datagram's packets did to the connection (`c1`, before TLS and h3 ran) when a packet of it was in error with
/// `code`: the connection is still open only if that packet `h` is one to discard (another destination than the first
/// packet's, §12.2; a path not held; refused by the gate), and if it closed, it closed with `code` or for a frame of a
/// packet opened before `h` (`datagram_refused`). And whether or not a packet was in error, each frame of the packets
/// before it was judged in the state the frames before it left, the first to break a rule closing the connection with
/// that rule's code, and only such a frame (`conn_frames_judged`: RFC 9000 §4.1, §4.5, §4.6, §5.1.1, §7.5, §13.1, §19). The
/// rules are the RFC's over the packets received and the datagrams sent (`conn_frames_lawful`).
pub open spec fn error_stops(old: SpecConn, c1: SpecConn, rx: SpecRx, path: PathId, len: usize) -> bool {
    &&& conn_error_ends(c1, path, len, rx.packets, rx.error)
    &&& conn_close_refused(old, c1, rx.packets, error_code_v(rx.error))
    &&& conn_frames_judged(old, c1, path, len, rx.packets, rx.error)
    &&& conn_frames_lawful(old, c1, error_code_v(rx.error))
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-11
//# An endpoint that detects an error SHOULD signal the existence of that
//# error to its peer.
/// A datagram with a packet in error (a malformed or forbidden frame, a reserved bit set, a key update error: every
/// error `rfc_open_datagram_kp` reports) ends an open connection with that error's code, unless the packet is one to
/// discard or a packet before it ended the connection first. Alone in its datagram, on a path held and past the gate,
/// it always does. With `lemma_close_kept` and `lemma_close_dgram`, every datagram sent afterwards carries that code.
pub open spec fn receive_error_ok(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, new: SpecQuicServer) -> bool {
    let rx = received_rx(old, d, now);
    let c0 = old.v_conn_spec();
    &&& exists|c1: SpecConn| #[trigger] error_stops(c0, c1, rx, path, d.len() as usize) && conn_close_kept(
        c1,
        new.v_conn_spec(),
    )
    // the 1-RTT packets coalesced with the ones that completed TLS
    &&& forall|r: SpecRand, ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer,
        s3: SpecQuicServer, s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b,
        s3, s3c) && !c0.v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) ==> refeed_error_ok(
        s2, d, path, now, new)
    &&& rx.error matches Some((code, h)) ==> rx.packets.len() == 0 && c0.v_has_path(path) && c0.v_gate_spec(
        path,
        d.len() as usize,
        h,
    ) ==> ended_with(new.v_conn_spec(), false, code)
}

/// The 1-RTT packets of the datagram `d` opened again from the state `s`, once TLS completed: a packet in error stops
/// the connection as in `receive_error_ok`. The gate asks no size of a 1-RTT packet.
pub open spec fn refeed_error_ok(s: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, new: SpecQuicServer) -> bool {
    let c = s.v_conn_spec();
    let rx = rx_of_kp(c, seq![None, None, s.keys[2]], s.kp, s.failed_lh, qs_nn(s), d, now).0;
    c.v_live(PacketKind::OneRtt) && c.v_phase_spec() is Open ==> (rfc_header(d, LOCAL_CID_LEN as nat) matches Some(h)
        && all_to_spec(rx, header_dcid(h)) ==> exists|c1: SpecConn| #[trigger] error_stops(c, c1, rx, path, again_len(c, path, d))
        && conn_close_kept(c1, new.v_conn_spec()))
}

/// What `on_datagram` does with a packet in error, under one name.
#[verifier::spinoff_prover]
proof fn lemma_error_stops(c0: SpecConn, c1: SpecConn, rx: SpecRx, path: PathId, len: usize, now: u64, rand: Seq<u8>)
    requires
        conn_step_on_datagram(c0, c1, path, len, rx.packets, rx.error, now, rand),
    ensures
        error_stops(c0, c1, rx, path, len),
{
}

#[verifier::spinoff_prover]
proof fn lemma_refeed_error(s: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, b: SpecQuicServer, new: SpecQuicServer)
    requires
        h3s_step_refeed_kp(s.h3s, s.keys, s.kp, s.failed_lh, qs_nn(s), d, path, now, rand, b.h3s, b.kp, b.failed_lh),
        conn_close_kept(b.v_conn_spec(), new.v_conn_spec()),
    ensures
        refeed_error_ok(s, d, path, now, new),
{
    reveal(h3s_step_refeed_kp);
    let c = s.v_conn_spec();
    let rx = rx_of_kp(c, seq![None, None, s.keys[2]], s.kp, s.failed_lh, qs_nn(s), d, now).0;
    if c.v_live(PacketKind::OneRtt) && c.v_phase_spec() is Open && rfc_header(d, LOCAL_CID_LEN as nat) is Some
        && all_to_spec(rx, header_dcid(rfc_header(d, LOCAL_CID_LEN as nat)->Some_0)) {
        lemma_error_stops(c, b.h3s.conn, rx, path, again_len(c, path, d), now, rand);
    }
}

/// `receive`'s refeed: the datagram that completed TLS may also carry 1-RTT packets (RFC 9000 §12.2's coalescing).
proof fn lemma_receive_refeed_error(
    old: SpecQuicServer,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    r: SpecRand,
    new: SpecQuicServer,
    ev: Seq<AppEvent>,
    s1: SpecQuicServer,
    s2: SpecQuicServer,
    s2b: SpecQuicServer,
    s3: SpecQuicServer,
    s3c: SpecQuicServer,
)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        !old.v_conn_spec().v_live(PacketKind::OneRtt),
        s2.v_conn_spec().v_live(PacketKind::OneRtt),
    ensures
        refeed_error_ok(s2, d, path, now, new),
{
    lemma_aead_close_kept(s3, s3c, now);
    lemma_settle_cids(SpecQuicServer { stash: new.stash, ..s3c }, new, Seq::empty(), ev);
    lemma_refeed_error(s2, d, path, now, r.refeed, s2b, new);
}

/// A pump that opened the stashed datagram again (`pump_refed`): a packet of it in error stopped the connection.
pub open spec fn pump_error_ok(old: SpecQuicServer, now: u64, new: SpecQuicServer) -> bool {
    forall|r: SpecRand, ev: Seq<AppEvent>, v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer,
        s3: SpecQuicServer, d: Seq<u8>, p: PathId, s2b: SpecQuicServer|
        #[trigger] pump_mid(old, now, r, new, ev, v1, v2, v3) && #[trigger] pump_refed(v2, s3, now, r, d, p, s2b)
        && qs_aead_close(s3, v3, now) ==> refeed_error_ok(v2, d, p, now, new)
}

/// What `accept` opens of a client's first datagram under the Initial keys `k`.
pub open spec fn accepted_rx(d: Seq<u8>, k: Seq<Option<SpecKeyPair>>) -> SpecRx {
    rfc_open_datagram(d, rx_keys(k, false), seq![None, None, None])
}

/// `accept_mid`'s middle state `m`: the connection after `on_datagram`'s pass over the datagram's packets up to the first in error,
/// from which the passes over those behind it (RFC 9000 §12.2) led to `c`, with `f` packets failed by then.
pub open spec fn accept_passed(d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, k: Seq<Option<SpecKeyPair>>, c0: SpecConn, m: SpecConn,
    c: SpecConn, f: nat) -> bool {
    let rx = accepted_rx(d, k);
    &&& conn_step_on_datagram(c0, m, path, d.len() as usize, rx.packets, rx.error, now, rand)
    &&& conn_inv(m)
    &&& exists|kp: Option<SpecKeyPhase>, nn: SpecKeyPair| #[trigger] passes(accept_cx(d, path, now, rand, k, nn), m, rx.end, None,
        accept_failed(d, k), c, kp, f)
}

/// The datagram that opens a connection (RFC 9000 §17.2.2): a packet of it in error stops the new connection as in
/// `receive_error_ok`, under the Initial keys `k`.
pub open spec fn accept_error_ok(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer) -> bool {
    exists|ev: Seq<AppEvent>, k: Seq<Option<SpecKeyPair>>, c0: SpecConn, m: SpecConn, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer|
        #[trigger] accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2) && accept_mid(d, path, now, r.conn, tp, k, c0, c, s1.failed_lh)
            && #[trigger] accept_passed(d, path, now, r.conn, k, c0, m, c, s1.failed_lh)
            && error_stops(c0, m, accepted_rx(d, k), path, d.len() as usize) && conn_close_kept(m, q.v_conn_spec())
            && conn_close_kept(c, q.v_conn_spec())
}

/// The states between the steps of the pipeline's receive (`pipe_mid`).
pub proof fn lemma_pipe_states(o: SpecH3Server, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, nn: SpecKeyPair,
    d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, n: SpecH3Server, kp1: Option<SpecKeyPhase>, f1: nat) -> (s: (SpecConn, SpecConn))
    requires
        h3s_step_receive_kp(o, keys, kp, f, nn, d, path, now, rand, n, kp1, f1),
    ensures
        ({
            let x = rx_of_kp(o.conn, keys, kp, f, nn, d, now);
            pipe_mid(pass_cx(o.conn, keys, nn, d, path, now, rand), o.conn, x.0, x.1, x.2, s.0, s.1, n.conn, kp1, f1)
        }),
{
    reveal(h3s_step_receive_kp);
    let x = rx_of_kp(o.conn, keys, kp, f, nn, d, now);
    let w = pass_cx(o.conn, keys, nn, d, path, now, rand);
    choose|m: SpecConn, c1: SpecConn| #[trigger] pipe_mid(w, o.conn, x.0, x.1, x.2, m, c1, n.conn, kp1, f1)
}

/// No pass behind the first reopens a connection or changes the close it recorded.
pub proof fn lemma_passes_close_kept(w: PassCx, m: SpecConn, off: nat, kp: Option<SpecKeyPhase>, f: nat, n: SpecConn,
    kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        passes(w, m, off, kp, f, n, kp1, f1),
    ensures
        conn_close_kept(m, n),
{
    let inv = |x: SpecConn| conn_close_kept(m, x);
    assert forall|a: SpecConn, z: nat, k: Option<SpecKeyPhase>, g: nat, b: SpecConn| inv(a) && #[trigger] pass_at(w, a, z, k, g, b) implies inv(b) by {
        assert(conn_close_kept(a, b));
    }
    lemma_passes_keep(w, m, off, kp, f, n, kp1, f1, inv);
}

/// `rx`, `kp0` and `f0` are what the walk over `d` gave the connection `c`. Closed: the proofs over the passes need not unfold the walk.
#[verifier::opaque]
pub open spec fn walk_is(c: SpecConn, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, nn: SpecKeyPair, d: Seq<u8>, now: u64,
    rx: SpecRx, kp0: Option<SpecKeyPhase>, f0: nat) -> bool {
    rx_of_kp(c, keys, kp, f, nn, d, now) == (rx, kp0, f0)
}

/// `lemma_pipe_states`, with the walk's result held by name.
pub proof fn lemma_pipe_walk(o: SpecH3Server, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, nn: SpecKeyPair,
    d: Seq<u8>, path: PathId, now: u64, rand: Seq<u8>, n: SpecH3Server, kp1: Option<SpecKeyPhase>, f1: nat)
    -> (s: (SpecRx, Option<SpecKeyPhase>, nat, SpecConn, SpecConn))
    requires
        h3s_step_receive_kp(o, keys, kp, f, nn, d, path, now, rand, n, kp1, f1),
    ensures
        walk_is(o.conn, keys, kp, f, nn, d, now, s.0, s.1, s.2),
        pipe_mid(pass_cx(o.conn, keys, nn, d, path, now, rand), o.conn, s.0, s.1, s.2, s.3, s.4, n.conn, kp1, f1),
{
    let x = rx_of_kp(o.conn, keys, kp, f, nn, d, now);
    let (m, c1) = lemma_pipe_states(o, keys, kp, f, nn, d, path, now, rand, n, kp1, f1);
    assert(walk_is(o.conn, keys, kp, f, nn, d, now, x.0, x.1, x.2)) by {
        reveal(walk_is);
    }
    (x.0, x.1, x.2, m, c1)
}

/// What the walk over a datagram says of where it ended, and of the key phase if it left packets behind.
#[verifier::spinoff_prover]
pub proof fn lemma_rx_first(c: SpecConn, keys: Seq<Option<SpecKeyPair>>, kp: Option<SpecKeyPhase>, f: nat, nn: SpecKeyPair, d: Seq<u8>,
    path: PathId, now: u64, rand: Seq<u8>, rx: SpecRx, kp0: Option<SpecKeyPhase>, f0: nat)
    requires
        keys.len() == 3,
        walk_is(c, keys, kp, f, nn, d, now, rx, kp0, f0),
    ensures
        first_ok(d, rx),
        rx.end < d.len() ==> kp0 == kp,
{
    let w = pass_cx(c, keys, nn, d, path, now, rand);
    let y = rfc_open_datagram_kp(w.d, w.keys, kp, f, w.largest, w.nn, w.now, w.pto);
    lemma_first_pass(w, kp, f);
    assert(y == (rx, kp0, f0)) by {
        reveal(walk_is);
    }
}

/// The first pass stops at the error, and nothing after it undoes the close.
proof fn lemma_mid_stops(w: PassCx, c0: SpecConn, rx: SpecRx, kp: Option<SpecKeyPhase>, f: nat, m: SpecConn, c1: SpecConn, c2: SpecConn,
    kp1: Option<SpecKeyPhase>, f1: nat)
    requires
        pipe_mid(w, c0, rx, kp, f, m, c1, c2, kp1, f1),
    ensures
        error_stops(c0, m, rx, w.path, w.d.len() as usize),
        conn_close_kept(m, c2),
        // alone in its datagram, on a path held and past the gate, the error ends the connection with its code
        c0.v_phase_spec() is Open ==> (rx.error matches Some((code, h)) ==> rx.packets.len() == 0 && c0.v_has_path(w.path)
            && c0.v_gate_spec(w.path, w.d.len() as usize, h) ==> ended_with(m, false, code)),
{
    lemma_passes_close_kept(w, m, rx.end, kp, f, c1, kp1, f1);
    assert(conn_close_kept(c1, c2));
    if rx.error is Some && rx.packets.len() == 0 {
        reveal(quic::conn::datagram_refused);
    }
}

/// Of `receive_error_ok`: the first pass, whose close the steps after it keep (split off for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_receive_first(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, s1: SpecQuicServer)
    requires
        h3s_step_receive_kp(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, r.conn, s1.h3s, s1.kp, s1.failed_lh),
        conn_close_kept(s1.h3s.conn, new.h3s.conn),
        old.v_conn_spec().v_phase_spec() is Open,
    ensures
        exists|c1: SpecConn| #[trigger] error_stops(old.v_conn_spec(), c1, received_rx(old, d, now), path, d.len() as usize) && conn_close_kept(
            c1,
            new.v_conn_spec(),
        ),
        received_rx(old, d, now).error matches Some((code, h)) ==> received_rx(old, d, now).packets.len() == 0 && old.v_conn_spec().v_has_path(
            path,
        ) && old.v_conn_spec().v_gate_spec(path, d.len() as usize, h) ==> ended_with(new.v_conn_spec(), false, code),
{
    let w = pass_cx(old.h3s.conn, old.keys, qs_nn(old), d, path, now, r.conn);
    let (rx0, kp0, f0, m, c1) = lemma_pipe_walk(old.h3s, old.keys, old.kp, old.failed_lh, qs_nn(old), d, path, now, r.conn, s1.h3s, s1.kp,
        s1.failed_lh);
    lemma_mid_stops(w, old.h3s.conn, rx0, kp0, f0, m, c1, s1.h3s.conn, s1.kp, s1.failed_lh);
    assert(received_rx(old, d, now) == rx0) by {
        reveal(walk_is);
    }
    assert(conn_close_kept(m, new.h3s.conn));
}

#[verifier::spinoff_prover]
pub proof fn lemma_receive_error(
    old: SpecQuicServer,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    r: SpecRand,
    new: SpecQuicServer,
    ev: Seq<AppEvent>,
)
    requires
        receive_step(old, d, path, now, r, new, ev),
        old.v_conn_spec().v_phase_spec() is Open,
    ensures
        receive_error_ok(old, d, path, now, new),
{
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_receive_error_mid(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
}

/// ... from the call's middle states.
#[verifier::spinoff_prover]
proof fn lemma_receive_error_mid(
    old: SpecQuicServer,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    r: SpecRand,
    new: SpecQuicServer,
    ev: Seq<AppEvent>,
    s1: SpecQuicServer,
    s2: SpecQuicServer,
    s2b: SpecQuicServer,
    s3: SpecQuicServer,
    s3c: SpecQuicServer,
)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
        old.v_conn_spec().v_phase_spec() is Open,
    ensures
        receive_error_ok(old, d, path, now, new),
{
    lemma_after_pipe(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_receive_first(old, d, path, now, r, new, s1);
    lemma_receive_refeeds(old, d, path, now, r, new, ev);
}

/// Of `receive_error_ok`: the 1-RTT packets opened again, whatever the middle states.
proof fn lemma_receive_refeeds(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        old.v_conn_spec().v_phase_spec() is Open,
    ensures
        forall|r: SpecRand, ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer,
            s3: SpecQuicServer, s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b,
            s3, s3c) && !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) ==> refeed_error_ok(
            s2, d, path, now, new),
{
    let c0 = old.h3s.conn;
    assert forall|r: SpecRand, ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer,
        s3: SpecQuicServer, s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b,
        s3, s3c) && !c0.v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt)
        implies refeed_error_ok(s2, d, path, now, new) by {
        lemma_receive_refeed_error(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    }
}

/// `accept`'s datagram.
pub proof fn lemma_accept_error(
    d: Seq<u8>,
    path: PathId,
    now: u64,
    r: SpecRand,
    tp: TransportParams,
    q: SpecQuicServer,
    ev: Seq<AppEvent>,
)
    requires
        accepted_ok(d, path, now, r, tp, Some(q), ev),
    ensures
        accept_error_ok(d, path, now, r, tp, q),
{
    reveal(accepted_ok);
    reveal(accept_mid_kp);
    let (k, c, s1, s2) = choose|k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer|
        #[trigger] accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2);
    let f = s1.failed_lh;
    assert(accept_counted(d, path, now, r.conn, tp, k, c, f));
    reveal(accept_counted);
    let c0 = choose|c0: SpecConn| #[trigger] accept_mid(d, path, now, r.conn, tp, k, c0, c, f);
    let rx = accepted_rx(d, k);
    let (m, kp, nn) = choose|m: SpecConn, kp: Option<SpecKeyPhase>, nn: SpecKeyPair| conn_step_on_datagram(c0, m, path, d.len() as usize,
        rx.packets, rx.error, now, r.conn) && conn_inv(m) && #[trigger] passes(accept_cx(d, path, now, r.conn, k, nn), m, rx.end, None,
        accept_failed(d, k), c, kp, f);
    assert(accept_passed(d, path, now, r.conn, k, c0, m, c, f));
    lemma_settle_cids(s2, q, Seq::empty(), ev);
    lemma_passes_close_kept(accept_cx(d, path, now, r.conn, k, nn), m, rx.end, None, accept_failed(d, k), c, kp, f);
    assert(error_stops(c0, m, rx, path, d.len() as usize));
    assert(conn_close_kept(c, q.v_conn_spec()));
}

/// `pump_error_ok` holds of every two states.
pub proof fn lemma_pump_error(old: SpecQuicServer, now: u64, new: SpecQuicServer)
    ensures
        pump_error_ok(old, now, new),
{
    assert forall|r: SpecRand, ev: Seq<AppEvent>, v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer,
        s3: SpecQuicServer, d: Seq<u8>, p: PathId, s2b: SpecQuicServer|
        #[trigger] pump_mid(old, now, r, new, ev, v1, v2, v3) && #[trigger] pump_refed(v2, s3, now, r, d, p, s2b)
        && qs_aead_close(s3, v3, now) implies refeed_error_ok(v2, d, p, now, new) by {
        lemma_pump_refeed_error(v2, v3, s3, now, r, d, p, s2b, new, ev);
    }
}

/// `pump_backlog`'s refeed of the datagram stashed while TLS had bytes to read, from the state `v2`.
proof fn lemma_pump_refeed_error(
    v2: SpecQuicServer,
    v3: SpecQuicServer,
    s3: SpecQuicServer,
    now: u64,
    r: SpecRand,
    d: Seq<u8>,
    p: PathId,
    s2b: SpecQuicServer,
    new: SpecQuicServer,
    ev: Seq<AppEvent>,
)
    requires
        pump_refed(v2, s3, now, r, d, p, s2b),
        qs_aead_close(s3, v3, now),
        qs_ensures_settle(v3, new, Seq::empty(), ev),
    ensures
        refeed_error_ok(v2, d, p, now, new),
{
    lemma_aead_close_kept(s3, v3, now);
    lemma_settle_cids(v3, new, Seq::empty(), ev);
    lemma_refeed_error(v2, d, p, now, r.refeed, s2b, new);
}

/// After the pipeline's step a receive keeps a close it made.
pub proof fn lemma_after_pipe(
    old: SpecQuicServer,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    r: SpecRand,
    new: SpecQuicServer,
    ev: Seq<AppEvent>,
    s1: SpecQuicServer,
    s2: SpecQuicServer,
    s2b: SpecQuicServer,
    s3: SpecQuicServer,
    s3c: SpecQuicServer,
)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        conn_close_kept(s1.h3s.conn, new.h3s.conn),
        conn_close_kept(s2.h3s.conn, new.h3s.conn),
        conn_close_kept(s3.h3s.conn, new.h3s.conn),
{
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        lemma_refeed_cids(s2.h3s, s2.keys, s2.kp, s2.failed_lh, qs_nn(s2), d, path, now, r.refeed, s2b.h3s, s2b.kp,
            s2b.failed_lh);
    }
    lemma_aead_close_kept(s3, s3c, now);
    lemma_settle_cids(SpecQuicServer { stash: new.stash, ..s3c }, new, Seq::empty(), ev);
}

/// One of the deadlines that end `c` without a word has passed at `t`: the idle timeout (RFC 9000 §10.1), the
/// handshake's while it is not complete, or the closing or draining period's end (§10.2). Or the validation of the
/// path in use has failed and `n`, the connection after, has no path left to send on (§8.2.4, §9.3.2).
pub open spec fn timer_ground(c: SpecConn, n: SpecConn, t: u64) -> bool {
    ||| c.v_deadline_passed(t)
    ||| quic::path::expired(c.paths.paths.path(c.paths.paths.active_spec()), t) && quic::api_spec::p10a::no_fallback(
        n.paths.paths,
        n.cids.peer_cids,
        n.hs.hs_path,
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
pub proof fn lemma_end_transmit(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        transmit_step(old, now, new, p, o),
    ensures
        end_ok(old, new, None, true),
{
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_poll_close(i, m, now) && qs_tx_kp(m, now, new, p, o);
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
        qs_reset_step(old, d, now, new, ev) ==> end_ok(old, new, None, false),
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
    if qs_reset_step(old, d, now, new, ev) {
        lemma_issues_reset(old, d, now, new, ev);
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
