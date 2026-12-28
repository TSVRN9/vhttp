//! CONN-IF-2, Phase 9c's interface (spec only): the close seams. Rule 6 asks every close for two facts: the connection
//! is Closing with that exact code, and every datagram sent afterwards carries CONNECTION_CLOSE with that code at the
//! right key level. `conn_step_close` and its siblings state the first; `conn_step_poll_transmit` states the second
//! as `close_tx_ok`. The other seams: a reported error closes with its code
//! (`error_closes`), the first MUST-close violation of a datagram decides the code (`violations_close`, catalog C7's
//! `violates ==> closed_with(X)` at the dispatcher), and an HTTP/3 connection error closes the QUIC connection with an
//! application CONNECTION_CLOSE carrying the HTTP/3 code (`h3_closes`).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::conn_view::SpecConn;
#[allow(unused_imports)]
use super::conn_vocab::*;
use crate::codes::APPLICATION_ERROR;
use crate::datagram::{PathId, SpecOutDatagram, SpecOutPacket};
use crate::frame::SpecFrame;
use crate::lifecycle::Phase;
use crate::payload::PacketKind;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.3
//# A CONNECTION_CLOSE of type 0x1d MUST be replaced by a
//# CONNECTION_CLOSE of type 0x1c when sending the frame in Initial or
//# Handshake packets.
/// The CONNECTION_CLOSE a packet of kind `k` carries for the close `(app, code, reason)`: `lifecycle::close_frame`'s
/// ensures as a function (an application close below 1-RTT becomes APPLICATION_ERROR with no reason, §10.2.3).
pub open spec fn close_frame_spec(app: bool, code: u64, reason: Seq<u8>, k: PacketKind) -> SpecFrame {
    if app && !(k is OneRtt) {
        SpecFrame::ConnectionClose { app: false, error_code: APPLICATION_ERROR, frame_type: 0, reason: Seq::empty() }
    } else {
        SpecFrame::ConnectionClose { app, error_code: code, frame_type: 0, reason }
    }
}

/// Whether level `k` is live among `(li, lh, l1)` (Initial, Handshake, 1-RTT keys held).
pub open spec fn live_at(li: bool, lh: bool, l1: bool, k: PacketKind) -> bool {
    match k {
        PacketKind::Initial => li,
        PacketKind::Handshake => lh,
        PacketKind::OneRtt => l1,
    }
}

/// The highest live level: the one the peer is surest to process (RFC 9000 §10.2.3: "sending the frame in a packet
/// with the highest level of packet protection").
pub open spec fn top_live(li: bool, lh: bool, l1: bool) -> PacketKind {
    if l1 {
        PacketKind::OneRtt
    } else if lh {
        PacketKind::Handshake
    } else {
        PacketKind::Initial
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.3
//# When sending a CONNECTION_CLOSE frame, the goal is to ensure that the
//# peer will process the frame.  Generally, this means sending the frame
//# in a packet with the highest level of packet protection to avoid the
//# packet being discarded.  After the handshake is confirmed (see
//# Section 4.1.2 of [QUIC-TLS]), an endpoint MUST send any
//# CONNECTION_CLOSE frames in a 1-RTT packet.
/// The reason phrase of the close `r` in a packet of level `k`, with `l1` 1-RTT keys to send under: empty below 1-RTT
/// when a 1-RTT packet goes too, so that the three packets fit one datagram of closes (docs/areas/cl-asleep4.md).
pub open spec fn close_reason(l1: bool, r: Seq<u8>, k: PacketKind) -> Seq<u8> {
    if l1 && !(k is OneRtt) {
        Seq::empty()
    } else {
        r
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.3
//# Prior to
//# confirming the handshake, a peer might be unable to process 1-RTT
//# packets, so an endpoint SHOULD send a CONNECTION_CLOSE frame in both
//# Handshake and 1-RTT packets.
/// Rule 6's second fact, over the live levels (`l1`: 1-RTT keys to send under; `done`: the handshake is complete, which
/// for a server is confirmed, RFC 9001 §4.1.2): `d` has a packet, each packet is at a live level (only 1-RTT once done)
/// and carries only the CONNECTION_CLOSE for `c` at its level (at least one), with `close_reason`'s phrase, and one
/// packet is at the highest live level.
pub open spec fn close_carries_at(li: bool, lh: bool, l1: bool, done: bool, c: (bool, u64, Seq<u8>), d: SpecOutDatagram) -> bool {
    &&& d.packets.len() > 0
    &&& forall|i: int| 0 <= i < d.packets.len() ==> live_at(li, lh, l1, #[trigger] d.packets[i].kind)
    &&& forall|i: int| 0 <= i < d.packets.len() && done ==> (#[trigger] d.packets[i]).kind is OneRtt
    &&& done ==> d.packets.len() == 1
    // One 1-RTT packet, so the closes sent are the packets the key protected (RFC 9001 §6.6).
    &&& forall|i: int, j: int| 0 <= i < d.packets.len() && 0 <= j < d.packets.len() && (#[trigger] d.packets[i]).kind is OneRtt
        && (#[trigger] d.packets[j]).kind is OneRtt ==> i == j
    &&& forall|i: int| 0 <= i < d.packets.len() ==> (#[trigger] d.packets[i]).frames.len() > 0
    &&& forall|i: int, j: int|
        0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() ==> #[trigger] d.packets[i].frames[j]
            == close_frame_spec(c.0, c.1, close_reason(l1, c.2, d.packets[i].kind), d.packets[i].kind)
    &&& exists|i: int| 0 <= i < d.packets.len() && (#[trigger] d.packets[i]).kind == top_live(li, lh, l1)
}

/// `close_carries_at` on a connection's view `v` (the state the datagram was built from) and its recorded close: the levels are
/// those TLS has given keys for (`v_hs_keyed`), so a close before the Handshake keys is an Initial packet alone.
pub open spec fn close_carries(v: SpecConn, d: SpecOutDatagram) -> bool {
    v.v_close_spec() matches Some(c) && close_carries_at(
        v.v_live(PacketKind::Initial),
        v.v_hs_keyed(),
        v.v_tx_open(),
        v.v_live(PacketKind::OneRtt),
        c,
        d,
    )
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.6
//# If a key update is not possible or
//# integrity limits are reached, the endpoint MUST stop using the
//# connection and only send stateless resets in response to receiving
//# packets.
/// Every space in use can number a packet more, and the 1-RTT space whether it is in use or not: no key that has no update sealed all it
/// may, no number is used up (RFC 9000 §12.3), and four bytes tell the next one (§17.1).
pub open spec fn nums_left(v: SpecConn) -> bool {
    forall|k: PacketKind| #[trigger] v.v_no_pn(k) ==> !v.v_live(k) && !(k is OneRtt)
}

/// `conn_step_poll_transmit`'s clause (next to P3's `v_only_close`): a datagram polled while Closing carries
/// the recorded close at the right level. And open or Closing, it goes only if every space in use can number a packet more.
pub open spec fn close_tx_ok(old: SpecConn, r: Option<SpecOutDatagram>) -> bool {
    match r {
        Some(d) => nums_left(old) && (old.v_phase_spec() is Closing ==> close_carries(old, d)),
        None => true,
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3
//# An endpoint that wishes to communicate a fatal
//# connection error MUST use a CONNECTION_CLOSE frame if it is able.
/// The closes of every state: none sent while open; a closing connection that has sent none owes one, which goes by the first
/// `poll_transmit` that §8.1's limit lets send it (`v_close_out`); and never more than `CLOSES_MAX`.
pub open spec fn closes_ok(v: SpecConn) -> bool {
    // Open: no close is recorded, and none was sent.
    &&& v.v_phase_spec() is Open ==> v.v_closes() == 0 && v.v_close_spec() is None
    &&& v.v_phase_spec() is Closing && v.v_closes() == 0 ==> v.lc.lc.owed_spec()
    &&& v.v_closes() <= crate::lifecycle::CLOSES_MAX
}

/// Rule 6's first fact for a close this call makes: an Open connection ends Closing with exactly `(app, code)` and no
/// reason (error closes carry none).
pub open spec fn closed_with(old: SpecConn, new: SpecConn, app: bool, code: u64) -> bool {
    old.v_phase_spec() is Open ==> new.v_phase_spec() is Closing && new.v_close_spec() == Some(
        (app, code, Seq::<u8>::empty()),
    )
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-11
//# An endpoint that detects an error SHOULD signal the existence of that
//# error to its peer.
/// 9c's clause for `conn_step_on_datagram` (the converse half of its existing line `packets.len() == 0 && error ...
/// ==> Closing`): the pipeline's reported error (`rfc_open_datagram`'s, RFC 9000 §12.4, §17.2, §17.3.1; RFC 9001
/// §6.2 from 4d) closes with exactly its code when the datagram passed the gate on a known path and no packet
/// before it already ended the connection.
pub open spec fn error_closes(
    old: SpecConn,
    new: SpecConn,
    path: PathId,
    datagram_len: usize,
    n_packets: nat,
    error: Option<(u64, crate::datagram::SpecPlain)>,
) -> bool {
    match error {
        Some((c, h)) => n_packets == 0 && old.v_gate_spec(path, datagram_len, h) && old.v_has_path(path) ==> closed_with(
            old,
            new,
            false,
            c,
        ),
        None => true,
    }
}

/// The first MUST-close violation among a datagram's packets (`codes[i]` the code packet `i` violates with, `None` if
/// it violates none): catalog C7's dispatcher order (RFC 9000 §12.2: packets are processed in order).
pub open spec fn first_violation(codes: Seq<Option<u64>>) -> Option<u64>
    decreases codes.len(),
{
    if codes.len() == 0 {
        None
    } else if codes[0] is Some {
        codes[0]
    } else {
        first_violation(codes.drop_first())
    }
}

/// Catalog C7 at the dispatcher: an Open connection whose packets violate a MUST-close rule closes with the first
/// violation's code (trigger implies close, rule 6's converse); 9c's fill gives `codes` as its per-packet relation
/// `rfc_packet_violation` (the conn-dependent half of each `allowed_*err` this phase turns into an iff).
pub open spec fn violations_close(old: SpecConn, new: SpecConn, codes: Seq<Option<u64>>) -> bool {
    first_violation(codes) matches Some(c) ==> closed_with(old, new, false, c)
}

/// An HTTP/3 connection error `e` (RFC 9114 §8: codes 0x0100 to 0x0110, QPACK's 0x0200 to 0x0202) closes the QUIC
/// connection with an application close carrying that code (`H3ServerApi`'s apply path, 9c).
pub open spec fn h3_closes(old: SpecConn, new: SpecConn, e: Option<u64>) -> bool {
    e matches Some(c) ==> closed_with(old, new, true, c)
}

/// Non-vacuity witnesses (rule 5's kind, for the new clauses): a datagram with a wrong code or only below the highest
/// live level is rejected; one 1-RTT packet with the right frame is accepted.
pub proof fn lemma_close_carries_at_rejects()
    ensures
        ({
            let c = (false, 0x0au64, Seq::<u8>::empty());
            let f = close_frame_spec(false, 0x0a, Seq::empty(), PacketKind::OneRtt);
            let p = SpecOutPacket {
                kind: PacketKind::OneRtt,
                dcid: Seq::empty(),
                scid: Seq::empty(),
                pn: 0,
                pn_len: 1,
                frames: seq![f],
                padding: 0,
                spin: false,
            };
            let ph = SpecOutPacket { kind: PacketKind::Handshake, ..p };
            let pw = SpecOutPacket { frames: seq![close_frame_spec(false, 0x01, Seq::empty(), PacketKind::OneRtt)], ..p };
            &&& close_carries_at(true, true, true, true, c, SpecOutDatagram { path: 0, packets: seq![p] })
            &&& !close_carries_at(true, true, true, true, c, SpecOutDatagram { path: 0, packets: seq![ph] })
            &&& !close_carries_at(true, true, true, true, c, SpecOutDatagram { path: 0, packets: seq![pw] })
        }),
{
    let c = (false, 0x0au64, Seq::<u8>::empty());
    let f = close_frame_spec(false, 0x0a, Seq::empty(), PacketKind::OneRtt);
    let p = SpecOutPacket {
        kind: PacketKind::OneRtt,
        dcid: Seq::empty(),
        scid: Seq::empty(),
        pn: 0,
        pn_len: 1,
        frames: seq![f],
        padding: 0,
        spin: false,
    };
    let ph = SpecOutPacket { kind: PacketKind::Handshake, ..p };
    let pw = SpecOutPacket { frames: seq![close_frame_spec(false, 0x01, Seq::empty(), PacketKind::OneRtt)], ..p };
    let d = SpecOutDatagram { path: 0, packets: seq![p] };
    assert(d.packets[0] == p);
    assert(close_carries_at(true, true, true, true, c, d));
    let dh = SpecOutDatagram { path: 0, packets: seq![ph] };
    assert(dh.packets[0] == ph);
    assert(!close_carries_at(true, true, true, true, c, dh));
    let dw = SpecOutDatagram { path: 0, packets: seq![pw] };
    assert(dw.packets[0].frames[0] != close_frame_spec(false, 0x0a, Seq::empty(), PacketKind::OneRtt));
}

/// `first_violation` takes the first, not any: a later violation does not override an earlier one.
pub proof fn lemma_first_violation_rejects()
    ensures
        first_violation(seq![None, Some(7u64), Some(3u64)]) == Some(7u64),
        first_violation(Seq::<Option<u64>>::empty()) is None,
{
    let s = seq![None, Some(7u64), Some(3u64)];
    assert(s.drop_first() =~= seq![Some(7u64), Some(3u64)]);
    reveal_with_fuel(first_violation, 2);
}

} // verus!
