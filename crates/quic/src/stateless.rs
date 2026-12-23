//! The Version Negotiation builder (RFC 9000 §6.1, §17.2.1). It is stateless; the shell
//! calls it at most once per datagram, which keeps §17.2.1's "no more than one Version
//! Negotiation packet" true. We never send a Stateless Reset (§10.3).
use vstd::prelude::*;

use crate::codes::*;
use crate::header::*;
#[cfg(verus_keep_ghost)]
use crate::protect::lemma_header_bounds;
use crypto::bytes::copy_at_vec;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9000#section-17.2.1
//# The value in the Unused field is set to an arbitrary value by the
//# server.  Clients MUST ignore the value of this field.  Where QUIC
//# might be multiplexed with other protocols (see [RFC7983]), servers
//# SHOULD set the most significant bit of this field (0x40) to 1 so that
//# Version Negotiation packets appear to have the Fixed Bit field.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-17.2.1
//# The Version field of a Version Negotiation packet MUST be set to
//# 0x00000000.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-17.2.1
//# The server MUST include the value from the Source Connection ID field
//# of the packet it receives in the Destination Connection ID field.
//# The value for Source Connection ID MUST be copied from the
//# Destination Connection ID of the received packet, which is initially
//# randomly selected by a client.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-17.2.1
//# The remainder of the Version Negotiation packet is a list of 32-bit
//# versions that the server supports.
/// A Version Negotiation packet: first byte 0xc0, Version 0, the client's SCID as our DCID,
/// the client's DCID as our SCID, then the one version we support. Both CIDs come from
/// `rfc_long_header`, which reads each length from one byte, so each is at most 255 bytes
/// and the `as u8` casts are lossless; `version_negotiation` proves the resulting bound of
/// 1 + 4 + 2 * (1 + 255) + 4 = 521 bytes.
pub open spec fn spec_vn_bytes(dcid: Seq<u8>, scid: Seq<u8>) -> Seq<u8>
    recommends
        dcid.len() <= 255,
        scid.len() <= 255,
{
    seq![0xc0u8, 0u8, 0u8, 0u8, 0u8, scid.len() as u8] + scid + seq![dcid.len() as u8] + dcid
        + seq![
        (QUIC_V1 >> 24u32) as u8,
        (QUIC_V1 >> 16u32) as u8,
        (QUIC_V1 >> 8u32) as u8,
        QUIC_V1 as u8,
    ]
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-6.1
//# An endpoint MUST NOT send a Version Negotiation packet
//# in response to receiving a Version Negotiation packet.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-17.2.1
//# Version-
//# specific rules for the connection ID therefore MUST NOT influence a
//# decision about whether to send a Version Negotiation packet.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-17.2.1
//# A server MUST NOT send more than one Version Negotiation packet in
//# response to a single UDP datagram.
/// The response to a datagram: `Some` only when it is at least 1200 bytes (§5.2.2) and its
/// first packet has an unsupported version. `rfc_long_header` drops version 0, so a Version
/// Negotiation packet never gets one, and it applies no version-specific CID limits to
/// unsupported versions.
pub open spec fn rfc_version_negotiation(d: Seq<u8>) -> Option<Seq<u8>> {
    if d.len() < MIN_INITIAL_DATAGRAM {
        None
    } else {
        match rfc_long_header(d) {
            Some(SpecHeader::UnsupportedVersion { version, dcid, scid }) => Some(
                spec_vn_bytes(dcid, scid),
            ),
            _ => None,
        }
    }
}

/// The Version Negotiation packet for these connection IDs, created at its final length (design §6.6).
fn vn_packet(dcid: &[u8], scid: &[u8]) -> (out: Vec<u8>)
    requires
        dcid@.len() <= 255,
        scid@.len() <= 255,
    ensures
        out@ == spec_vn_bytes(dcid@, scid@),
        out@.len() == 11 + scid@.len() + dcid@.len(),
{
    let sl = scid.len();
    let dl = dcid.len();
    let mut out: Vec<u8> = vec![0u8; 11 + sl + dl];
    out.set(0, 0xc0);
    out.set(5, sl as u8);
    copy_at_vec(&mut out, 6, scid);
    out.set(6 + sl, dl as u8);
    copy_at_vec(&mut out, 7 + sl, dcid);
    out.set(10 + sl + dl, 1);
    proof {
        assert(QUIC_V1 >> 24u32 == 0 && QUIC_V1 >> 16u32 == 0 && QUIC_V1 >> 8u32 == 0) by (compute_only);
        assert(out@ =~= spec_vn_bytes(dcid@, scid@));
    }
    out
}

/// The Version Negotiation packet answering `datagram`, if it warrants one, with its cost: the header's parse, the
/// packet's buffer and its bytes, a constant for a header of an unsupported version.
pub fn version_negotiation(datagram: &[u8]) -> (r: (Option<Vec<u8>>, Ghost<nat>))
    ensures
        r.0.deep_view() == rfc_version_negotiation(datagram@),
        r.0 matches Some(v) ==> v@.len() <= 521,
        rfc_long_header(datagram@) matches Some(SpecHeader::UnsupportedVersion { .. }) ==> r.1@ <= 1552,
        r.1@ <= c_header(datagram@.len()) + 1040,
{
    if datagram.len() < MIN_INITIAL_DATAGRAM {
        return (None, Ghost(0));
    }
    proof {
        lemma_header_bounds(datagram@);
    }
    let (h, Ghost(w)) = parse_long_header(datagram);
    match h {
        Some(Header::UnsupportedVersion { version: _, dcid, scid }) => {
            proof {
                let d = datagram@[5] as int;
                assert(dcid@.len() == d);
                assert(scid@.len() == datagram@[6 + d] as int);
            }
            let ghost n = scid@.len() + dcid@.len();
            let out = vn_packet(dcid.as_slice(), scid.as_slice());
            // the buffer made (its bytes and one), the IDs copied, five bytes set, the two IDs freed
            (Some(out), Ghost(w + (12 + n) + n + 7))
        },
        _ => (None, Ghost(w)),
    }
}

// Sending a Stateless Reset is optional (§10.3: "An endpoint MAY send a Stateless Reset"),
// and this server never sends one, so every sender-side requirement below holds vacuously.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3
//= type=exception
//= reason=We never send a Stateless Reset.
//# Endpoints MUST send Stateless Resets formatted as a packet with a
//# short header.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3
//= type=exception
//= reason=We never send a Stateless Reset.
//# A Stateless Reset uses an entire UDP datagram, starting with the
//# first two bits of the packet header.  The remainder of the first byte
//# and an arbitrary number of bytes following it are set to values that
//# SHOULD be indistinguishable from random.  The last 16 bytes of the
//# datagram contain a stateless reset token.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3
//= type=exception
//= reason=We never send a Stateless Reset.
//# An endpoint that sends a Stateless Reset in response to a packet that is
//# 43 bytes or shorter SHOULD send a Stateless Reset that is one byte
//# shorter than the packet it responds to.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3
//= type=exception
//= reason=We never send a Stateless Reset.
//# An endpoint MUST NOT send a Stateless Reset that is three times or
//# more larger than the packet it receives to avoid being used for
//# amplification.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.3
//= type=exception
//= reason=We never send a Stateless Reset.
//# An endpoint MUST ensure that every Stateless Reset that it sends is
//# smaller than the packet that triggered it, unless it maintains state
//# sufficient to prevent looping.
// Stateless Reset sending is absent (carryover sc-cf-stateless-reset); the builder returns with the 3x-size ensures.

} // verus!
