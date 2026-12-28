//! The Initial packet with a CONNECTION_CLOSE that answers a client Initial the server does not take (RFC 9000 §5.2.2,
//! §8.1.2): the packet, which the shell protects under the client's Initial keys and sends. No connection is made and
//! nothing is kept. quinn's `Endpoint::initial_close` does the same.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use wire::varint::{spec_varint, theorem_serialize_matches_rfc};

#[cfg(verus_keep_ghost)]
use crate::codes::{CONNECTION_REFUSED, INVALID_TOKEN};
use crate::datagram::{OutPacket, SpecOutPacket};
#[cfg(verus_keep_ghost)]
use crate::datagram::out_packet_len;
use crate::frame::{Frame, SpecFrame};
#[cfg(verus_keep_ghost)]
use crate::frame::spec_frame_bytes;
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use crate::payload::spec_frames_bytes;
#[cfg(verus_keep_ghost)]
use crate::protect::protect_ok;
#[cfg(verus_keep_ghost)]
use crate::aead::SpecKeys;
#[cfg(verus_keep_ghost)]
use crate::header::{spec_long_first_byte, LongType};
#[cfg(verus_keep_ghost)]
use crate::protect::{lemma_protected_nibble, rfc_protect, spec_header_bytes};

verus! {

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1.2
//# If a server
//# receives a client Initial that contains an invalid Retry token but is
//# otherwise valid, it knows the client will not accept another Retry
//# token.  The server can discard such a packet and allow the client to
//# time out to detect handshake failure, but that could impose a
//# significant latency penalty on the client.  Instead, the server SHOULD
//# immediately close (Section 10.2) the connection with an INVALID_TOKEN
//# error.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-5.2.2
//# If a server refuses to accept a new connection, it SHOULD send an
//# Initial packet containing a CONNECTION_CLOSE frame with error code
//# CONNECTION_REFUSED.
/// The error code of the close: INVALID_TOKEN when the token is one of ours that is no longer good, else
/// CONNECTION_REFUSED.
pub open spec fn refusal_code(stale: bool) -> u64 {
    if stale {
        INVALID_TOKEN
    } else {
        CONNECTION_REFUSED
    }
}

/// The close as a packet: an Initial to the client's Source Connection ID `scid`, from the ID `dcid` that the client
/// chose for us, so nothing is drawn for it. Its packet number is 0, in one byte.
pub open spec fn refusal_packet(dcid: Seq<u8>, scid: Seq<u8>, code: u64) -> SpecOutPacket {
    SpecOutPacket {
        kind: PacketKind::Initial,
        dcid: scid,
        scid: dcid,
        pn: 0,
        pn_len: 1,
        frames: seq![SpecFrame::ConnectionClose { app: false, error_code: code, frame_type: 0, reason: Seq::empty() }],
        padding: 0,
        spin: false,
    }
}

/// The close is a packet `protect` accepts, of `30 + |dcid| + |scid|` bytes.
pub proof fn lemma_refusal_packet(dcid: Seq<u8>, scid: Seq<u8>, code: u64)
    requires
        dcid.len() <= 20,
        scid.len() <= 20,
        code < 64,
    ensures
        protect_ok(refusal_packet(dcid, scid, code)),
        out_packet_len(refusal_packet(dcid, scid, code)) == 30 + dcid.len() + scid.len(),
{
    let p = refusal_packet(dcid, scid, code);
    let f = p.frames[0];
    theorem_serialize_matches_rfc(0x1c);
    theorem_serialize_matches_rfc(code);
    theorem_serialize_matches_rfc(0);
    theorem_serialize_matches_rfc(21);
    assert(spec_frame_bytes(f).len() == 4);
    assert(p.frames.skip(1) =~= Seq::<SpecFrame>::empty());
    reveal_with_fuel(spec_frames_bytes, 2);
    assert(spec_frames_bytes(p.frames).len() == 4);
}

/// Protected, it is an Initial packet by its first four bits: no Retry, whose byte starts `0xf`.
pub proof fn lemma_refusal_first(dcid: Seq<u8>, scid: Seq<u8>, code: u64, k: SpecKeys)
    requires
        dcid.len() <= 20,
        scid.len() <= 20,
        code < 64,
    ensures
        rfc_protect(refusal_packet(dcid, scid, code), k).len() > 0,
        rfc_protect(refusal_packet(dcid, scid, code), k)[0] & 0xf0u8 == 0xc0u8,
{
    let p = refusal_packet(dcid, scid, code);
    lemma_refusal_packet(dcid, scid, code);
    let h = spec_header_bytes(p);
    let b = h[0];
    assert(h.len() > 0 && b == spec_long_first_byte(LongType::Initial, 1));
    assert(b == 0xc0u8) by {
        assert(spec_long_first_byte(LongType::Initial, 1) == 0xc0u8) by (compute);
    }
    assert(b & 0x80u8 == 0x80u8 && b & 0xf0u8 == 0xc0u8) by (bit_vector)
        requires
            b == 0xc0u8,
    ;
    lemma_protected_nibble(p, k);
}

/// `refusal_packet`, built.
pub fn refusal_out(dcid: Vec<u8>, scid: Vec<u8>, stale: bool) -> (p: OutPacket)
    requires
        dcid@.len() <= 20,
        scid@.len() <= 20,
    ensures
        p@ == refusal_packet(dcid@, scid@, refusal_code(stale)),
        protect_ok(p@),
        out_packet_len(p@) == 30 + dcid@.len() + scid@.len(),
{
    let code: u64 = if stale {
        crate::codes::INVALID_TOKEN
    } else {
        crate::codes::CONNECTION_REFUSED
    };
    proof {
        lemma_refusal_packet(dcid@, scid@, code);
    }
    let ghost (d0, s0) = (dcid@, scid@);
    let mut frames: Vec<Frame> = Vec::new();
    frames.push(Frame::ConnectionClose { app: false, error_code: code, frame_type: 0, reason: Vec::new() });
    let p = OutPacket { kind: PacketKind::Initial, dcid: scid, scid: dcid, pn: 0, pn_len: 1, frames, padding: 0, spin: false };
    assert(p@.frames =~= refusal_packet(d0, s0, code).frames);
    p
}

} // verus!
