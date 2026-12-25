//! What the server sends without a connection: the Version Negotiation packet (RFC 9000 §6.1,
//! §17.2.1), and the Stateless Reset (§10.3) with the tokens it carries (§10.3.2). Both are
//! stateless; the shell calls each at most once per datagram, which keeps §17.2.1's "no more
//! than one Version Negotiation packet" true.
//!
//! A reset token is `HMAC-SHA256(key, connection ID)` cut to 16 bytes, §10.3.2's own example, so
//! it is known from the connection ID alone once the connection is gone. The key is 16 random
//! bytes the process draws at start and shares with nobody. So a reset ends a connection this
//! process has dropped; after a restart the key is new and the old connections time out.
use byteq::budget::Budget;
use vstd::prelude::*;

use crate::codes::*;
use crate::header::*;
#[cfg(verus_keep_ghost)]
use crate::protect::lemma_header_bounds;
use byteq::wipe::wipe16;
#[cfg(verus_keep_ghost)]
use byteq::wipe::zeroed;
use crypto::bytes::copy_at;
use crypto::hmac::hmac_sha256_work;
#[cfg(verus_keep_ghost)]
use crypto::hmac::spec_hmac_sha256;
use vstd::slice::slice_subrange;
use crate::cid::LOCAL_CID_LEN;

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
fn vn_packet(dcid: &[u8], scid: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (out: Vec<u8>)
    requires
        dcid@.len() <= 255,
        scid@.len() <= 255,
    ensures
        final(bud).n() == old(bud).n(),
        final(bud).asked() == old(bud).asked() + 11 + scid@.len() + dcid@.len(),
        out@ == spec_vn_bytes(dcid@, scid@),
        out@.len() == 11 + scid@.len() + dcid@.len(),
{
    let sl = scid.len();
    let dl = dcid.len();
    proof {
        bud.ask((11 + sl + dl) as nat);
    }
    let mut out: Vec<u8> = vec![0u8; 11 + sl + dl];
    out.set(0, 0xc0);
    out.set(5, sl as u8);
    copy_at(&mut out, 6, scid);
    out.set(6 + sl, dl as u8);
    copy_at(&mut out, 7 + sl, dcid);
    out.set(10 + sl + dl, 1);
    proof {
        assert(QUIC_V1 >> 24u32 == 0 && QUIC_V1 >> 16u32 == 0 && QUIC_V1 >> 8u32 == 0) by (compute_only);
        assert(out@ =~= spec_vn_bytes(dcid@, scid@));
    }
    out
}

/// The Version Negotiation packet answering `datagram`, if it warrants one, with its cost: the header's parse, the
/// packet's buffer and its bytes, a constant for a header of an unsupported version.
pub fn version_negotiation(datagram: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: (Option<Vec<u8>>, Ghost<nat>))
    ensures
        final(bud).n() == old(bud).n(),
        final(bud).asked() <= old(bud).asked() + datagram@.len() + 521,
        datagram@.len() < MIN_INITIAL_DATAGRAM ==> final(bud).asked() <= old(bud).asked(),
        r.0.deep_view() == rfc_version_negotiation(datagram@),
        r.0 matches Some(v) ==> v@.len() <= 521,
        rfc_long_header(datagram@) matches Some(SpecHeader::UnsupportedVersion { .. }) ==> r.1@ <= 1552
            && final(bud).asked() <= old(bud).asked() + crate::api_spec::mem_ask::m_vn(),
        r.1@ <= c_header(datagram@.len()) + 1040,
{
    if datagram.len() < MIN_INITIAL_DATAGRAM {
        return (None, Ghost(0));
    }
    proof {
        lemma_header_bounds(datagram@);
    }
    let (h, Ghost(w)) = parse_long_header(datagram, Tracked(bud));
    match h {
        Some(Header::UnsupportedVersion { version: _, dcid, scid }) => {
            proof {
                let d = datagram@[5] as int;
                assert(dcid@.len() == d);
                assert(scid@.len() == datagram@[6 + d] as int);
            }
            let ghost n = scid@.len() + dcid@.len();
            let out = vn_packet(dcid.as_slice(), scid.as_slice(), Tracked(bud));
            // the buffer made (its bytes and one), the IDs copied, five bytes set, the two IDs freed
            (Some(out), Ghost(w + (12 + n) + n + 7))
        },
        _ => (None, Ghost(w)),
    }
}

// =============================================================================
// The Stateless Reset
// =============================================================================

/// A reset token's length, and the length of the longest reset sent.
pub const RESET_TOKEN: usize = 16;

pub const RESET_MAX: usize = 43;

/// The static key's length.
pub const RESET_KEY_LEN: usize = 16;

/// The work of one token: `3 * (16 + 8) + 1400`, the MAC of a CID.
pub const TOKEN_WORK: usize = 1472;

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.2
//# A single static key can be used across all connections to the same
//# endpoint by generating the proof using a pseudorandom function that
//# takes a static key and the connection ID chosen by the endpoint (see
//# Section 5.1) as input.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.2
//# The
//# output of this function is truncated to 16 bytes to produce the
//# stateless reset token for that connection.
/// The stateless reset token of the connection ID `cid` under the static key `key`. Opaque (rlimit): the connection's
/// proofs carry it whole.
#[verifier::opaque]
pub open spec fn rfc_reset_token(key: Seq<u8>, cid: Seq<u8>) -> Seq<u8> {
    spec_hmac_sha256(key, cid).take(RESET_TOKEN as int)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.2
//# An endpoint that uses this design MUST
//# either use the same connection ID length for all connections or
//# encode the length of the connection ID such that it can be recovered
//# without state.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.2
//# The connection ID comes from the packet
//# that the endpoint receives.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3
//# Because the stateless reset token is not available
//# until connection establishment is complete or near completion,
//# ignoring an unknown packet with a long header might be as effective
//# as sending a Stateless Reset.
/// The connection ID a reset answering `d` is for: the Destination Connection ID, of the one length we issue, of a
/// short header. None for a long header, and none for a datagram of fewer than 22 bytes: a reset is at least 21 bytes
/// and shorter than `d`.
pub open spec fn rfc_reset_dcid(d: Seq<u8>) -> Option<Seq<u8>> {
    match rfc_header(d, LOCAL_CID_LEN as nat) {
        Some(SpecHeader::Short { dcid, .. }) if d.len() > MIN_SHORT_PACKET => Some(dcid),
        _ => None,
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3
//# An
//# endpoint that sends a Stateless Reset in response to a packet that is
//# 43 bytes or shorter SHOULD send a Stateless Reset that is one byte
//# shorter than the packet it responds to.
/// The length of the reset answering a datagram of `n` bytes: one byte shorter, at most 43.
pub open spec fn rfc_reset_len(n: nat) -> nat {
    if n <= RESET_MAX {
        (n - 1) as nat
    } else {
        RESET_MAX as nat
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3
//# Endpoints MUST send Stateless Resets formatted as a packet with a
//# short header.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3
//# A Stateless Reset uses an entire UDP datagram, starting with the
//# first two bits of the packet header.  The remainder of the first byte
//# and an arbitrary number of bytes following it are set to values that
//# SHOULD be indistinguishable from random.  The last 16 bytes of the
//# datagram contain a stateless reset token.
/// The reset for the connection ID `cid`, `n` bytes, its unpredictable bits taken from the random bytes `r`: the bits
/// 0 and 1 of a short header, 38 bits or more of `r`, the token.
pub open spec fn rfc_stateless_reset(key: Seq<u8>, cid: Seq<u8>, n: nat, r: Seq<u8>) -> Seq<u8> {
    seq![(r[0] & 0x3fu8) | 0x40u8] + r.subrange(1, n - RESET_TOKEN) + rfc_reset_token(key, cid)
}

/// The answer to a datagram `d` no connection owns: none, or the reset for its connection ID.
pub open spec fn rfc_reset_answer(key: Seq<u8>, d: Seq<u8>, r: Seq<u8>) -> Option<Seq<u8>> {
    match rfc_reset_dcid(d) {
        Some(cid) => Some(rfc_stateless_reset(key, cid, rfc_reset_len(d.len()), r)),
        None => None,
    }
}

/// A token is 16 bytes.
pub proof fn lemma_reset_token_len(key: Seq<u8>, cid: Seq<u8>)
    ensures
        rfc_reset_token(key, cid).len() == RESET_TOKEN,
{
    reveal(rfc_reset_token);
    crate::admission::lemma_mac_len(key, cid);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3
//# An endpoint MUST NOT send a Stateless Reset that is three times or
//# more larger than the packet it receives to avoid being used for
//# amplification.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.3
//# An endpoint MUST ensure that every Stateless Reset that it sends is
//# smaller than the packet that triggered it, unless it maintains state
//# sufficient to prevent looping.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3
//# For the Stateless Reset
//# to appear as a valid QUIC packet, the Unpredictable Bits field needs
//# to include at least 38 bits of data (or 5 bytes, less the two fixed
//# bits).
/// §10.3's and §10.3.3's rules hold of every answer: smaller than `d` (so under three times it), at least 21 bytes and
/// at most 43, the first two bits 0 and 1, our own parser's short header, and the last 16 bytes the token.
pub proof fn theorem_reset_answer(key: Seq<u8>, d: Seq<u8>, r: Seq<u8>)
    requires
        r.len() >= RESET_MAX - RESET_TOKEN,
    ensures
        rfc_reset_answer(key, d, r) matches Some(p) ==> {
            &&& MIN_SHORT_PACKET <= p.len() <= RESET_MAX
            &&& p.len() < d.len()
            &&& p.len() < 3 * d.len()
            &&& d.len() <= RESET_MAX ==> p.len() == d.len() - 1
            &&& p[0] & 0xc0 == 0x40
            &&& rfc_header(p, LOCAL_CID_LEN as nat) is Some
            &&& rfc_header(p, LOCAL_CID_LEN as nat)->0 is Short
            &&& p.subrange(p.len() - RESET_TOKEN, p.len() as int) == rfc_reset_token(key, rfc_reset_dcid(d)->0)
        },
        // Never an answer to a long header.
        d.len() > 0 && d[0] & 0x80 != 0 ==> rfc_reset_answer(key, d, r) is None,
{
    if let Some(cid) = rfc_reset_dcid(d) {
        let p = rfc_stateless_reset(key, cid, rfc_reset_len(d.len()), r);
        lemma_reset_token_len(key, cid);
        let x = r[0];
        assert(((x & 0x3fu8) | 0x40u8) & 0xc0u8 == 0x40u8 && ((x & 0x3fu8) | 0x40u8) & 0x80u8 == 0 && ((x & 0x3fu8)
            | 0x40u8) & 0x40u8 != 0) by (bit_vector);
        assert(p[0] == (x & 0x3fu8) | 0x40u8);
        assert(p.subrange(p.len() - RESET_TOKEN, p.len() as int) =~= rfc_reset_token(key, cid));
    }
    if d.len() > 0 && d[0] & 0x80 != 0 {
        reveal(rfc_long_header);
    }
}

/// The token of `cid` under `key`, with its cost.
#[ct::secret(key)] #[ct::public(cid)]
pub fn reset_token(key: &[u8; 16], cid: &[u8]) -> (r: ([u8; 16], Ghost<nat>))
    requires
        cid@.len() <= LOCAL_CID_LEN,
    ensures
        r.0@ == rfc_reset_token(key@, cid@),
        r.1@ <= TOKEN_WORK,
{
    let (m, w) = hmac_sha256_work(key.as_slice(), cid);
    let t = [
        m[0], m[1], m[2], m[3], m[4], m[5], m[6], m[7], m[8], m[9], m[10], m[11], m[12], m[13], m[14], m[15],
    ];
    proof {
        reveal(rfc_reset_token);
        assert(t@ =~= rfc_reset_token(key@, cid@));
    }
    (t, w)
}

/// The server's static key for reset tokens.
pub struct ResetKey {
    key: [u8; 16],
}

/// The server's own copy is zeroed when it goes.
impl Drop for ResetKey {
    fn drop(&mut self)
        opens_invariants none
        no_unwind
    {
        wipe16(&mut self.key);
        assert(self.key@ == zeroed(16));
    }
}

impl ResetKey {
    pub closed spec fn key(&self) -> Seq<u8> {
        self.key@
    }

    /// The key `k`, 16 random bytes drawn at start.
    pub fn new(k: &[u8; 16]) -> (r: Self)
        ensures
            r.key() == k@,
    {
        ResetKey { key: *k }
    }

    /// The key's bytes, for the connection being accepted: it makes the tokens of the CIDs it issues.
    pub fn bytes(&self) -> (r: &[u8; 16])
        ensures
            r@ == self.key(),
    {
        &self.key
    }

    /// The Stateless Reset answering `datagram`, which no connection owns, if it warrants one; `rand` is fresh. With its
    /// cost: the header's parse, a MAC, and at most 43 bytes made and written.
    #[ct::secret(self, rand)] #[ct::public(datagram)]
    pub fn answer(&self, datagram: &[u8], rand: &[u8]) -> (r: (Option<Vec<u8>>, Ghost<nat>))
        requires
            rand@.len() >= RESET_MAX - RESET_TOKEN,
        ensures
            r.0.deep_view() == rfc_reset_answer(self.key(), datagram@, rand@),
            r.0 matches Some(v) ==> MIN_SHORT_PACKET <= v@.len() <= RESET_MAX && v@.len() < datagram@.len(),
            r.1@ <= TOKEN_WORK + 128,
    {
        let n = datagram.len();
        if n <= MIN_SHORT_PACKET || datagram[0] & 0x80 != 0 || datagram[0] & 0x40 == 0 {
            return (None, Ghost(0));
        }
        let cid = slice_subrange(datagram, 1, 1 + LOCAL_CID_LEN);
        let (t, Ghost(w)) = reset_token(&self.key, cid);
        let len = if n <= RESET_MAX { n - 1 } else { RESET_MAX };
        let body = len - RESET_TOKEN;
        let mut out: Vec<u8> = vec![0u8; len];
        out.set(0, (rand[0] & 0x3f) | 0x40);
        copy_at(&mut out, 1, slice_subrange(rand, 1, body));
        copy_at(&mut out, body, t.as_slice());
        proof {
            theorem_reset_answer(self.key(), datagram@, rand@);
            lemma_reset_token_len(self.key(), cid@);
            assert(out@ =~= rfc_stateless_reset(self.key(), cid@, len as nat, rand@));
        }
        (Some(out), Ghost(w + 2 * RESET_MAX as nat + 3))
    }
}

} // verus!
