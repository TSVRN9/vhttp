//! What of TLS's secret-made values is public (`byteq::release`): each rule states the value and cites why.
use byteq::release::{Rule, Value};
#[cfg(verus_keep_ghost)]
use crypto::{ecdsa::spec_ecdsa_p256_sha256_sign, p256::spec_p256_public_key};
use vstd::prelude::*;

verus! {

/// The public point of a P-256 scalar, the key the server's certificate carries (RFC 5480 section 2.2).
pub ghost struct PublicPoint {
    pub d: Seq<u8>,
}

impl Rule for PublicPoint {
    open spec fn bytes(self) -> Seq<u8> {
        spec_p256_public_key(self.d)->Some_0
    }
}

/// The (r, s) of an ECDSA signature, which CertificateVerify carries (RFC 8446 section 4.4.3) in DER.
pub ghost struct EcdsaRs {
    pub d: Seq<u8>,
    pub m: Seq<u8>,
}

impl Rule for EcdsaRs {
    open spec fn bytes(self) -> Seq<u8> {
        spec_ecdsa_p256_sha256_sign(self.d, self.m)->Some_0
    }
}

/// Whether the client's Finished is the one expected: the server ends the connection when it is not (RFC 8446 section
/// 4.4.4, decrypt_error).
pub ghost struct FinishedOk {
    pub got: Seq<u8>,
    pub want: Seq<u8>,
}

impl Value for FinishedOk {
    type T = bool;

    open spec fn value(self) -> bool {
        self.got == self.want
    }
}

} // verus!
