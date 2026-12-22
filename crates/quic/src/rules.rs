//! What of quic's secret-made values is public (`byteq::release`): each rule states the value and cites why.
#[cfg(verus_keep_ghost)]
use crate::{
    api_spec::p10a::retry_mac_input,
    protect::rfc_protect_g,
};
#[cfg(verus_keep_ghost)]
use crate::header::spec_pn_len;
#[cfg(verus_keep_ghost)]
use crate::pkt_ct::rfc_open_ct;
use crate::{aead::SpecKeys, datagram::SpecOutPacket};
use byteq::release::{Rule, Value};
#[cfg(verus_keep_ghost)]
use crypto::gcm_sel::zeros;
#[cfg(verus_keep_ghost)]
use crypto::hmac::spec_hmac_sha256;
#[cfg(verus_keep_ghost)]
use crypto::siphash::token_key_spec;
use vstd::prelude::*;

verus! {

/// A protected packet goes on the wire: RFC 9001 section 5.3 (its AEAD) and section 5.4 (its header protection).
pub ghost struct Sealed {
    pub p: SpecOutPacket,
    pub k: SpecKeys,
    /// The key phase bit (RFC 9001 section 6).
    pub kp: bool,
}

impl Rule for Sealed {
    open spec fn bytes(self) -> Seq<u8> {
        rfc_protect_g(self.p, self.k, self.kp)
    }
}

/// What a received packet holds: the attacker is the client, or anyone who sends as one, and it made the packet. Nothing
/// of a packet that fails is in the value, and that it failed shows (RFC 9001 section 5.5: it is discarded).
pub ghost struct Opened {
    pub pkt: Seq<u8>,
    pub o: nat,
    pub k: SpecKeys,
    pub largest: Option<u64>,
}

impl Opened {
    pub open spec fn got(self) -> Option<(u64, u8, Seq<u8>)> {
        rfc_open_ct(self.pkt, self.o, self.k, self.largest)
    }
}

/// The packet's plaintext, and the zeros `open_ct` pads it with.
impl Rule for Opened {
    open spec fn bytes(self) -> Seq<u8> {
        match self.got() {
            Some((_, b0, pt)) => pt + zeros((spec_pn_len(b0) - 1) as nat),
            None => Seq::empty(),
        }
    }
}

/// The packet's number.
pub ghost struct OpenedPn(pub Opened);

impl Value for OpenedPn {
    type T = u64;

    open spec fn value(self) -> u64 {
        self.0.got()->Some_0.0
    }
}

/// The packet's first byte without its protection.
pub ghost struct OpenedFirst(pub Opened);

impl Value for OpenedFirst {
    type T = u8;

    open spec fn value(self) -> u8 {
        self.0.got()->Some_0.1
    }
}

/// The MAC of a Retry token, which the server sends in the clear (RFC 9000 section 8.1.2).
pub ghost struct TokenMac {
    pub key: Seq<u8>,
    pub e: u64,
    pub addr: Seq<u8>,
    pub odcid: Seq<u8>,
}

impl Rule for TokenMac {
    open spec fn bytes(self) -> Seq<u8> {
        spec_hmac_sha256(self.key, retry_mac_input(self.e, self.addr, self.odcid))
    }
}

/// Whether a received token carries its MAC: the server answers a valid token and an invalid one differently (RFC 9000
/// section 8.1.2, section 8.1.3).
pub ghost struct TokenOk {
    pub mac: TokenMac,
    pub got: Seq<u8>,
}

impl Value for TokenOk {
    type T = bool;

    open spec fn value(self) -> bool {
        self.mac.bytes() == self.got
    }
}

/// Word `i` of a reset token's key in the token trie, whose order the lookups' time shows. The token is a peer's, which
/// knows it; the key is secret. Word 0 is a pseudorandom function (SipHash) of the token, words 1 and 2 are the token
/// under one of a fixed tag. RFC 9000 section 10.3.1 lets tokens be compared so: "where the transformation is defined
/// as a cryptographically secure pseudorandom function using a secret key".
pub ghost struct TokenWord {
    pub key: Seq<u8>,
    pub t: Seq<u8>,
    pub i: nat,
}

impl Value for TokenWord {
    type T = u64;

    open spec fn value(self) -> u64 {
        let k = token_key_spec(self.key, self.t);
        if self.i == 0 {
            k.0
        } else if self.i == 1 {
            k.1
        } else {
            k.2
        }
    }
}

} // verus!
