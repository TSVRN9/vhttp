//! Phase 9b P4 at `QuicServerApi` (rule 6's second fact): a connection that has left Open keeps the close it
//! recorded through every call (`lemma_close_kept`), and every datagram `transmit` returns while it is Closing is that
//! close, sealed: each packet's payload is CONNECTION_CLOSE with the recorded code at its key level and nothing else
//! (`lemma_close_dgram`). `closed_with` (quic p9c.rs) is the first fact, which each closing step states.
#![allow(unused_imports)]  // the lemmas are erased in a plain build
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api::{qs_poll_cids_step, qs_reset_step, qs_retire_step};
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_view::*;
#[cfg(verus_keep_ghost)]  // the lemmas are erased in a plain build
use crate::cids::{lemma_issues_transmit, lemma_routed, routed_kept};
use h3::message::SpecResponse;
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::conn_vocab::unfold::{lemma_unfold_v_close_spec, lemma_unfold_v_phase_spec};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::conn_vocab::v_transmit_ok;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::h3s_compose::h3s_step_transmit;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::p4d_pipe::rfc_protect_datagram_kp;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::p9c::{close_carries, close_carries_at, close_frame_spec, closed_with};
use quic::codes::AEAD_LIMIT_REACHED;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::conn::conn_close_kept;
use quic::datagram::{PathId, SpecOutDatagram, SpecOutPacket};
use quic::h3_server_api::SendError;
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
            let i = qs_initiate(old, now);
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
    let i = qs_initiate(old, now);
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

} // verus!
