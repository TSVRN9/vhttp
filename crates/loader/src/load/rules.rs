//! What of the key file is public (`byteq::release`): each rule states the value and cites why. The server reads the file
//! once, before it listens: a refusal of the file ends the program, and its message names the reason (`LoadErr`).
#[cfg(verus_keep_ghost)]
use crate::load::{
    b64::{spec_np, spec_ok_upto},
    dershape::spec_shape,
    pemshape::spec_pem_shape,
    pkcs8::{lay8_key, spec_pkcs8},
    rsakey::{rsa_arith, rsa_primes},
};
use crate::load::{pkcs8::Lay8, pratt::SpecKeyCert};
use byteq::release::{Rule, Value};
use vstd::prelude::*;

verus! {

/// The lines of a PEM file (RFC 7468): every octet but a text line's base64 characters, which show as one letter.
pub ghost struct PemShape {
    pub b: Seq<u8>,
}

impl Rule for PemShape {
    open spec fn bytes(self) -> Seq<u8> {
        spec_pem_shape(self.b)
    }
}

/// How many pad characters end a base64 text (RFC 4648 section 4): the length of what it decodes to.
pub ghost struct Pads {
    pub s: Seq<u8>,
}

impl Value for Pads {
    type T = u64;

    open spec fn value(self) -> u64 {
        spec_np(self.s) as u64
    }
}

/// Whether a text is base64: a key file that is not is refused.
pub ghost struct IsB64 {
    pub s: Seq<u8>,
}

impl Value for IsB64 {
    type T = bool;

    open spec fn value(self) -> bool {
        spec_ok_upto(self.s, (self.s.len() / 4) as int, spec_np(self.s))
    }
}

/// The DER tags, lengths and object identifiers of a key (RFC 5958 section 2, RFC 8017 appendix A.1.2): which algorithm it
/// is of, and how long its numbers are. A number's octets show as whether they encode it minimally.
pub ghost struct DerShape {
    pub b: Seq<u8>,
}

impl Rule for DerShape {
    open spec fn bytes(self) -> Seq<u8> {
        spec_shape(self.b)
    }
}

/// Whether the key's numbers are where its DER says: a key file where they are not is refused.
pub ghost struct IsKey {
    pub l: Lay8,
    pub b: Seq<u8>,
}

impl Value for IsKey {
    type T = bool;

    open spec fn value(self) -> bool {
        lay8_key(self.l, self.b) is Some
    }
}

/// Whether an RSA key's numbers belong together (`rsa_arith`): a key file whose numbers do not is refused.
pub ghost struct IsRsa {
    pub n: Seq<u8>,
    pub e: Seq<u8>,
    pub d: Seq<u8>,
    pub p: Seq<u8>,
    pub q: Seq<u8>,
    pub kc: SpecKeyCert,
}

impl Value for IsRsa {
    type T = bool;

    open spec fn value(self) -> bool {
        rsa_arith(self.n, self.e, self.d, self.p, self.q, self.kc.kp, self.kc.kq)
    }
}

/// Whether the key file proves p and q prime: a key file that does not is refused.
pub ghost struct ArePrime {
    pub p: Seq<u8>,
    pub q: Seq<u8>,
    pub kc: SpecKeyCert,
}

impl Value for ArePrime {
    type T = bool;

    open spec fn value(self) -> bool {
        rsa_primes(self.kc.nodes, self.p, self.q)
    }
}

/// An RSA key's modulus, which its certificate carries (RFC 8017 appendix A.1.1).
pub ghost struct Modulus {
    pub kd: Seq<u8>,
}

impl Rule for Modulus {
    open spec fn bytes(self) -> Seq<u8> {
        spec_pkcs8(self.kd)->Some_0->Rsa_n
    }
}

/// An RSA key's public exponent, which its certificate carries (RFC 8017 appendix A.1.1).
pub ghost struct Exponent {
    pub kd: Seq<u8>,
}

impl Rule for Exponent {
    open spec fn bytes(self) -> Seq<u8> {
        spec_pkcs8(self.kd)->Some_0->Rsa_e
    }
}

} // verus!
