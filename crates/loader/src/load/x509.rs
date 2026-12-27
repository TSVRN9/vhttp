//! X.509 certificate reading (RFC 5280 §4.1, DER per X.690): one certificate to the fields the end-entity checks and
//! `chain_schemes` (RFC 8446 §4.4.2.2) read: the version, the issuer and subject Name octets, the SubjectPublicKeyInfo, the
//! keyUsage digitalSignature bit, whether the authority key identifier names the certificate's own key, and the signature
//! algorithm. Positions are carried as ranges into the certificate; the
//! specs (`spec_*`) are the grammar, one fn per DER structure, and each exec fn equals its spec. Every octet is read a
//! bounded number of times (O(d)).
//! Of duplicated extensions (RFC 5280 §4.2) those of the three types read here are rejected: a check for every extnID would
//! need a nested scan.
use crate::load::der::*;
use vstd::prelude::*;

verus! {

pub enum SpecSpki {
    P256 { point: Seq<u8> },
    Rsa { n: Seq<u8>, e: Seq<u8> },
    RsaPss,
    Other,
}

pub enum SigAlg {
    EcdsaSha1,
    EcdsaSha256,
    EcdsaSha384,
    EcdsaSha512,
    RsaSha1,
    RsaSha256,
    RsaSha384,
    RsaSha512,
    PssSha256,
    PssSha384,
    PssSha512,
    Ed25519,
    Ed448,
    Other,
}

pub struct SpecCertInfo {
    pub v3: bool,
    pub issuer: Seq<u8>,
    pub subject: Seq<u8>,
    pub spki: SpecSpki,
    pub digital_signature: Option<bool>,
    /// The authorityKeyIdentifier names this certificate's own key, or none (`own_key`).
    pub own_key: bool,
    pub sig: SigAlg,
}

/// A SubjectPublicKeyInfo's key as ranges into the certificate.
pub enum SpkiR {
    /// The 65 octets `04 X Y` at `b[s..e]`.
    P256 { s: int, e: int },
    /// Magnitudes `b[ns..ne]` and `b[es..ee]`.
    Rsa { ns: int, ne: int, es: int, ee: int },
    RsaPss,
    Other,
}

/// `SpecCertInfo` as ranges into the certificate.
pub struct CertR {
    pub v3: bool,
    pub issuer_s: int,
    pub issuer_e: int,
    pub subject_s: int,
    pub subject_e: int,
    pub spki: SpkiR,
    pub ds: Option<bool>,
    pub own_key: bool,
    pub sig: SigAlg,
}

impl SpkiR {
    pub open spec fn spki(self, b: Seq<u8>) -> SpecSpki {
        match self {
            SpkiR::P256 { s, e } => SpecSpki::P256 { point: b.subrange(s, e) },
            SpkiR::Rsa { ns, ne, es, ee } => SpecSpki::Rsa { n: b.subrange(ns, ne), e: b.subrange(es, ee) },
            SpkiR::RsaPss => SpecSpki::RsaPss,
            SpkiR::Other => SpecSpki::Other,
        }
    }
}

impl CertR {
    pub open spec fn info(self, b: Seq<u8>) -> SpecCertInfo {
        SpecCertInfo {
            v3: self.v3,
            issuer: b.subrange(self.issuer_s, self.issuer_e),
            subject: b.subrange(self.subject_s, self.subject_e),
            spki: self.spki.spki(b),
            digital_signature: self.ds,
            own_key: self.own_key,
            sig: self.sig,
        }
    }
}

// ---------------------------------------------------------------------------------------------------------------------
// Specs.

/// The object identifiers this module tells apart, by content octets (X.690 §8.19), as a code; 0 is any other.
/// 1-4 ecdsa-with-SHA1/256/384/512 (RFC 3279 §2.2.3, RFC 5758 §3.2), 5-8 sha1/256/384/512WithRSAEncryption (RFC 8017
/// App. A.2.4, RFC 4055 §5), 9 id-RSASSA-PSS (RFC 4055 §3.1), 10 Ed25519, 11 Ed448 (RFC 8410 §3), 12 id-ecPublicKey
/// (RFC 5480 §2.1.1), 13 rsaEncryption (RFC 8017 App. A.1), 14 id-mgf1, 15-17 id-sha256/384/512 (RFC 4055 §2.1,
/// RFC 5754 §2).
pub open spec fn oid_code(o: Seq<u8>) -> int {
    if o == seq![0x2au8, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x01] {
        1
    } else if o == seq![0x2au8, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x02] {
        2
    } else if o == seq![0x2au8, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x03] {
        3
    } else if o == seq![0x2au8, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x04] {
        4
    } else if o == seq![0x2au8, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x05] {
        5
    } else if o == seq![0x2au8, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0b] {
        6
    } else if o == seq![0x2au8, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0c] {
        7
    } else if o == seq![0x2au8, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0d] {
        8
    } else if o == seq![0x2au8, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0a] {
        9
    } else if o == seq![0x2bu8, 0x65, 0x70] {
        10
    } else if o == seq![0x2bu8, 0x65, 0x71] {
        11
    } else if o == seq![0x2au8, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01] {
        12
    } else if o == seq![0x2au8, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01] {
        13
    } else if o == seq![0x2au8, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x08] {
        14
    } else if o == seq![0x60u8, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x01] {
        15
    } else if o == seq![0x60u8, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x02] {
        16
    } else if o == seq![0x60u8, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x03] {
        17
    } else {
        0
    }
}

/// AlgorithmIdentifier ::= SEQUENCE { algorithm OBJECT IDENTIFIER, parameters ANY DEFINED BY algorithm OPTIONAL }
/// (RFC 5280 §4.1.1.2) at `b[i..]`: the OID content `b[os..oe]` and the end `ae`; the parameters are `b[oe..ae]`.
pub open spec fn spec_algid(b: Seq<u8>, i: int) -> Option<(int, int, int)> {
    match spec_expect(b, i, 0x30) {
        None => None,
        Some((s, e)) => match spec_expect(b, s, 0x06) {
            None => None,
            Some((os, oe)) => if os < oe && oe <= e {
                Some((os, oe, e))
            } else {
                None
            },
        },
    }
}

/// A hash AlgorithmIdentifier at `b[i..]` (RFC 4055 §2.1: parameters NULL or absent): the hash's OID code (15-17) and
/// the end.
pub open spec fn spec_hashalg(b: Seq<u8>, i: int) -> Option<(int, int)> {
    match spec_algid(b, i) {
        None => None,
        Some((os, oe, ae)) => {
            let c = oid_code(b.subrange(os, oe));
            let p = b.subrange(oe, ae);
            if 15 <= c <= 17 && (p.len() == 0 || p == seq![5u8, 0]) {
                Some((c, ae))
            } else {
                None
            }
        },
    }
}

/// `[2] saltLength` at `b[m1..e]` (RFC 4055 §3.1): an INTEGER equal to the length of hash `hc`, the last element;
/// then no `[3] trailerField` (RFC 8446 §4.2.3). The hash's OID code.
pub open spec fn spec_pss_salt(b: Seq<u8>, m1: int, e: int, hc: int) -> Option<int> {
    match spec_expect(b, m1, 0xa2) {
        None => None,
        Some((l0, l1)) => if l1 != e {
            None
        } else {
            match spec_expect(b, l0, 0x02) {
                None => None,
                Some((n0, n1)) => if n1 == l1 && n1 == n0 + 1 && b[n0] == (if hc == 15 {
                    32u8
                } else if hc == 16 {
                    48u8
                } else {
                    64u8
                }) {
                    Some(hc)
                } else {
                    None
                },
            }
        },
    }
}

/// `[1] maskGenAlgorithm` at `b[h1..e]` (RFC 4055 §3.1): MGF1 whose parameter is the same hash `hc` (RFC 8446 §4.2.3).
pub open spec fn spec_pss_mgf(b: Seq<u8>, h1: int, e: int, hc: int) -> Option<int> {
    match spec_expect(b, h1, 0xa1) {
        None => None,
        Some((m0, m1)) => match spec_expect(b, m0, 0x30) {
            None => None,
            Some((ms, me)) => if me != m1 {
                None
            } else {
                match spec_expect(b, ms, 0x06) {
                    None => None,
                    Some((os, oe)) => if oid_code(b.subrange(os, oe)) != 14 {
                        None
                    } else {
                        match spec_hashalg(b, oe) {
                            None => None,
                            Some((hc2, he2)) => if he2 != me || hc2 != hc {
                                None
                            } else {
                                spec_pss_salt(b, m1, e, hc)
                            },
                        }
                    },
                }
            },
        },
    }
}

/// RSASSA-PSS-params (RFC 4055 §3.1) in the RFC 8446 §4.2.3 form, at `b[ps..pe]`: `[0]` the hash, `[1]` MGF1 with that
/// same hash, `[2]` saltLength = the hash length, no `[3]` trailerField. The hash's OID code.
pub open spec fn spec_pss_hash(b: Seq<u8>, ps: int, pe: int) -> Option<int> {
    match spec_expect(b, ps, 0x30) {
        None => None,
        Some((s, e)) => if e != pe {
            None
        } else {
            match spec_expect(b, s, 0xa0) {
                None => None,
                Some((h0, h1)) => match spec_hashalg(b, h0) {
                    None => None,
                    Some((hc, he)) => if he != h1 {
                        None
                    } else {
                        spec_pss_mgf(b, h1, e, hc)
                    },
                },
            }
        },
    }
}

/// The algorithm an OID code names when the parameters are absent.
pub open spec fn spec_sig_plain(c: int) -> SigAlg {
    if c == 1 {
        SigAlg::EcdsaSha1
    } else if c == 2 {
        SigAlg::EcdsaSha256
    } else if c == 3 {
        SigAlg::EcdsaSha384
    } else if c == 4 {
        SigAlg::EcdsaSha512
    } else if c == 10 {
        SigAlg::Ed25519
    } else if c == 11 {
        SigAlg::Ed448
    } else {
        SigAlg::Other
    }
}

/// The algorithm an OID code names when the parameters are NULL.
pub open spec fn spec_sig_null(c: int) -> SigAlg {
    if c == 5 {
        SigAlg::RsaSha1
    } else if c == 6 {
        SigAlg::RsaSha256
    } else if c == 7 {
        SigAlg::RsaSha384
    } else if c == 8 {
        SigAlg::RsaSha512
    } else {
        SigAlg::Other
    }
}

/// The RSASSA-PSS algorithm a hash code names.
pub open spec fn spec_sig_pss(h: Option<int>) -> SigAlg {
    match h {
        Some(h) => if h == 15 {
            SigAlg::PssSha256
        } else if h == 16 {
            SigAlg::PssSha384
        } else {
            SigAlg::PssSha512
        },
        None => SigAlg::Other,
    }
}

/// The signature algorithm named by the AlgorithmIdentifier whose OID is `b[os..oe]` and parameters `b[oe..ae]`
/// (§4.1.1.2; RFC 3279, RFC 4055, RFC 5758, RFC 8410): ECDSA and EdDSA with absent parameters, RSA PKCS#1 with NULL,
/// RSASSA-PSS with the RFC 8446 §4.2.3 parameters; else `Other`.
pub open spec fn spec_sigalg(b: Seq<u8>, os: int, oe: int, ae: int) -> SigAlg {
    let c = oid_code(b.subrange(os, oe));
    let p = b.subrange(oe, ae);
    if p.len() == 0 {
        spec_sig_plain(c)
    } else if p == seq![5u8, 0] {
        spec_sig_null(c)
    } else if c == 9 {
        spec_sig_pss(spec_pss_hash(b, oe, ae))
    } else {
        SigAlg::Other
    }
}

/// RSAPublicKey ::= SEQUENCE { modulus INTEGER, publicExponent INTEGER } (RFC 8017 App. A.1.1) at `b[i..k1]`, nothing
/// after: the magnitude ranges `(ns, ne, es, ee)` of `spec_uint`.
pub open spec fn spec_rsapub(b: Seq<u8>, i: int, k1: int) -> Option<(int, int, int, int)> {
    match spec_expect(b, i, 0x30) {
        None => None,
        Some((s, e)) => if e != k1 {
            None
        } else {
            match spec_expect(b, s, 0x02) {
                None => None,
                Some((ns, ne)) => match spec_uint(b, ns, ne) {
                    None => None,
                    Some(nm) => match spec_expect(b, ne, 0x02) {
                        None => None,
                        Some((es, ee)) => if ee != e {
                            None
                        } else {
                            match spec_uint(b, es, ee) {
                                None => None,
                                Some(em) => Some((nm, ne, em, ee)),
                            }
                        },
                    },
                },
            }
        },
    }
}

/// The key of a SubjectPublicKeyInfo with algorithm OID `b[os..oe]`, parameters `b[oe..ae]` and BIT STRING content
/// `b[k0..k1]` (RFC 5480 §2.1.1 and §2.2 for P-256, RFC 8017 App. A.1 for RSA, RFC 4055 §1.2 for PSS keys).
pub open spec fn spec_spki_kind(b: Seq<u8>, os: int, oe: int, ae: int, k0: int, k1: int) -> SpkiR {
    let c = oid_code(b.subrange(os, oe));
    let p = b.subrange(oe, ae);
    if c == 12 && p == seq![0x06u8, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07] && k1 - k0 == 66 && b[k0]
        == 0 && b[k0 + 1] == 4 {
        SpkiR::P256 { s: k0 + 1, e: k1 }
    } else if c == 13 && p == seq![5u8, 0] && b[k0] == 0 {
        match spec_rsapub(b, k0 + 1, k1) {
            Some((ns, ne, es, ee)) => SpkiR::Rsa { ns, ne, es, ee },
            None => SpkiR::Other,
        }
    } else if c == 9 {
        SpkiR::RsaPss
    } else {
        SpkiR::Other
    }
}

/// SubjectPublicKeyInfo ::= SEQUENCE { algorithm AlgorithmIdentifier, subjectPublicKey BIT STRING } (§4.1.2.7) at
/// `b[i..]`: the key and the end. A well-formed SPKI with an algorithm or key this module does not take is `Other`.
pub open spec fn spec_spki(b: Seq<u8>, i: int) -> Option<(SpkiR, int)> {
    match spec_expect(b, i, 0x30) {
        None => None,
        Some((s, e)) => match spec_algid(b, s) {
            None => None,
            Some((os, oe, ae)) => if ae > e {
                None
            } else {
                match spec_expect(b, ae, 0x03) {
                    None => None,
                    Some((k0, k1)) => if k1 != e || k0 >= k1 {
                        None
                    } else {
                        Some((spec_spki_kind(b, os, oe, ae, k0, k1), e))
                    },
                }
            },
        },
    }
}

/// What an extension of one certificate says, for the types read here; positions are in the certificate.
pub enum ExtKR {
    /// keyUsage: the digitalSignature bit.
    Ku(bool),
    /// subjectKeyIdentifier: the KeyIdentifier's octets.
    Ski(int, int),
    /// authorityKeyIdentifier: the keyIdentifier's octets, if it has one.
    Aki(Option<(int, int)>),
    Other,
}

/// The extensions read: `None` for one that is absent.
pub struct ExtsR {
    pub ku: Option<bool>,
    pub ski: Option<(int, int)>,
    pub aki: Option<Option<(int, int)>>,
}

/// The last octet of an extnID of RFC 5280's id-ce, 2.5.29.x (§4.2.1); 0 for any other.
pub open spec fn ce_id(b: Seq<u8>, os: int, oe: int) -> u8 {
    if oe - os == 3 && b[os] == 0x55 && b[os + 1] == 0x1d {
        b[os + 2]
    } else {
        0
    }
}

/// KeyUsage ::= BIT STRING (§4.2.1.3) filling `b[v0..v1]`, with unused-bits octet <= 7 and at least one value octet:
/// digitalSignature is bit 0, the MSB of the first value octet.
pub open spec fn spec_ku(b: Seq<u8>, v0: int, v1: int) -> Option<ExtKR> {
    match spec_expect(b, v0, 0x03) {
        None => None,
        Some((u0, u1)) => if u1 == v1 && u1 >= u0 + 2 && b[u0] <= 7 {
            Some(ExtKR::Ku(b[u0 + 1] & 0x80 != 0))
        } else {
            None
        },
    }
}

/// SubjectKeyIdentifier ::= KeyIdentifier, an OCTET STRING (§4.2.1.2), filling `b[v0..v1]`.
pub open spec fn spec_ski(b: Seq<u8>, v0: int, v1: int) -> Option<ExtKR> {
    match spec_expect(b, v0, 0x04) {
        None => None,
        Some((s, e)) => if e == v1 {
            Some(ExtKR::Ski(s, e))
        } else {
            None
        },
    }
}

/// AuthorityKeyIdentifier ::= SEQUENCE { keyIdentifier [0] KeyIdentifier OPTIONAL, authorityCertIssuer [1] GeneralNames
/// OPTIONAL, authorityCertSerialNumber [2] CertificateSerialNumber OPTIONAL } (§4.2.1.1; tags implicit) filling
/// `b[v0..v1]`. What the other two hold is not read.
pub open spec fn spec_aki(b: Seq<u8>, v0: int, v1: int) -> Option<ExtKR> {
    match spec_expect(b, v0, 0x30) {
        None => None,
        Some((s, e)) => if e != v1 {
            None
        } else if s == e {
            Some(ExtKR::Aki(None))
        } else {
            let p = spec_skip_opt(b, s, 0x80);
            let q = if p < e { spec_skip_opt(b, p, 0xa1) } else { p };
            let t = if q < e { spec_skip_opt(b, q, 0x82) } else { q };
            if t != e {
                None
            } else {
                Some(ExtKR::Aki(spec_expect(b, s, 0x80)))
            }
        },
    }
}

/// One `Extension ::= SEQUENCE { extnID OBJECT IDENTIFIER, critical BOOLEAN DEFAULT FALSE, extnValue OCTET STRING }`
/// (§4.1.2.9; X.690 §11.5: a DEFAULT is omitted, TRUE is `ff`) at `b[i..]`: the end, and what it says if its type is
/// keyUsage (id-ce 15), subjectKeyIdentifier (14) or authorityKeyIdentifier (35).
pub open spec fn spec_ext(b: Seq<u8>, i: int) -> Option<(int, ExtKR)> {
    match spec_expect(b, i, 0x30) {
        None => None,
        Some((s, e)) => match spec_expect(b, s, 0x06) {
            None => None,
            Some((os, oe)) => if os >= oe || oe > e {
                None
            } else {
                let crit: Option<int> = match spec_expect(b, oe, 0x01) {
                    None => Some(oe),
                    Some((cs, ce)) => if ce == cs + 1 && b[cs] == 0xff {
                        Some(ce)
                    } else {
                        None
                    },
                };
                match crit {
                    None => None,
                    Some(p) => match spec_expect(b, p, 0x04) {
                        None => None,
                        Some((v0, v1)) => if v1 != e {
                            None
                        } else {
                            match spec_ext_val(b, ce_id(b, os, oe), v0, v1) {
                                None => None,
                                Some(k) => Some((e, k)),
                            }
                        },
                    },
                }
            },
        },
    }
}

/// The extnValue `b[v0..v1]` of the extension id-ce `c`.
pub open spec fn spec_ext_val(b: Seq<u8>, c: u8, v0: int, v1: int) -> Option<ExtKR> {
    if c == 0x0f {
        spec_ku(b, v0, v1)
    } else if c == 0x0e {
        spec_ski(b, v0, v1)
    } else if c == 0x23 {
        spec_aki(b, v0, v1)
    } else {
        Some(ExtKR::Other)
    }
}

/// `x` with one extension more. RFC 5280 §4.2: "A certificate MUST NOT include more than one instance of a particular
/// extension", so a second one is `None`.
pub open spec fn ext_add(x: ExtsR, k: ExtKR) -> Option<ExtsR> {
    match k {
        ExtKR::Other => Some(x),
        ExtKR::Ku(d) => if x.ku is Some {
            None
        } else {
            Some(ExtsR { ku: Some(d), ..x })
        },
        ExtKR::Ski(s, e) => if x.ski is Some {
            None
        } else {
            Some(ExtsR { ski: Some((s, e)), ..x })
        },
        ExtKR::Aki(k) => if x.aki is Some {
            None
        } else {
            Some(ExtsR { aki: Some(k), ..x })
        },
    }
}

pub open spec fn no_exts() -> ExtsR {
    ExtsR { ku: None, ski: None, aki: None }
}

/// The certificate's authority key identifier names the certificate's own key, or no key at all. RFC 5280 §4.2.1.1: "The
/// keyIdentifier field of the authorityKeyIdentifier extension MUST be included in all certificates generated by
/// conforming CAs to facilitate certification path construction. There is one exception; where a CA distributes its public
/// key in the form of a "self-signed" certificate, the authority key identifier MAY be omitted."
pub open spec fn own_key(b: Seq<u8>, x: ExtsR) -> bool {
    x.aki matches Some(Some((s, e))) ==> (x.ski matches Some((p, q)) && b.subrange(s, e) == b.subrange(p, q))
}

/// The extensions `b[i..end]`, after those of `acc`.
pub open spec fn spec_exts(b: Seq<u8>, i: int, end: int, acc: ExtsR) -> Option<ExtsR>
    decreases end - i,
{
    if i >= end {
        if i == end {
            Some(acc)
        } else {
            None
        }
    } else {
        match spec_ext(b, i) {
            None => None,
            Some((n, k)) => if n <= i || n > end {
                None
            } else {
                match ext_add(acc, k) {
                    None => None,
                    Some(x) => spec_exts(b, n, end, x),
                }
            },
        }
    }
}

/// `[3] EXPLICIT Extensions` (§4.1.2.9) at `b[i..t1]`, or nothing when `i == t1`. Extensions need a v3 certificate
/// (§4.1.2.9) and are a nonempty SEQUENCE (§4.1).
pub open spec fn spec_exts_field(b: Seq<u8>, i: int, t1: int, v3: bool) -> Option<ExtsR> {
    if i == t1 {
        Some(no_exts())
    } else {
        match spec_expect(b, i, 0xa3) {
            None => None,
            Some((x0, x1)) => if x1 != t1 || !v3 {
                None
            } else {
                match spec_expect(b, x0, 0x30) {
                    None => None,
                    Some((l0, l1)) => if l1 == x1 && l0 < l1 {
                        spec_exts(b, l0, l1, no_exts())
                    } else {
                        None
                    },
                }
            },
        }
    }
}

/// `[0] EXPLICIT version` at `b[i..]` (§4.1.2.1): v3 and the end; absent is v1 (not v3), and 0 and 1 are not v3.
pub open spec fn spec_version(b: Seq<u8>, i: int) -> Option<(bool, int)> {
    match spec_tlv(b, i) {
        Some((0xa0, s, e)) => match spec_expect(b, s, 0x02) {
            None => None,
            Some((ns, ne)) => if ne == e && ne - ns == 1 {
                if b[ns] == 2 {
                    Some((true, e))
                } else if b[ns] < 2 {
                    Some((false, e))
                } else {
                    None
                }
            } else {
                None
            },
        },
        _ => Some((false, i)),
    }
}

/// The end of the optional element of tag `tag` at `b[i..]`, or `i` when absent.
pub open spec fn spec_skip_opt(b: Seq<u8>, i: int, tag: u8) -> int {
    match spec_expect(b, i, tag) {
        Some((_, e)) => e,
        None => i,
    }
}

/// TBSCertificate after the version (§4.1.2.2-§4.1.2.9) from `b[i..t1]`; the signature field must equal the outer
/// AlgorithmIdentifier `b[a0..a1]` (§4.1.1.2).
pub open spec fn spec_tbs_rest(b: Seq<u8>, i: int, t1: int, a0: int, a1: int, v3: bool, sig: SigAlg) -> Option<CertR> {
    match spec_expect(b, i, 0x02) {
        None => None,
        Some((_, p2)) => match spec_algid(b, p2) {
            None => None,
            Some((_, _, p3)) => if b.subrange(p2, p3) != b.subrange(a0, a1) {
                None
            } else {
                match spec_expect(b, p3, 0x30) {
                    None => None,
                    Some((_, p4)) => match spec_expect(b, p4, 0x30) {
                        None => None,
                        Some((_, p5)) => match spec_expect(b, p5, 0x30) {
                            None => None,
                            Some((_, p6)) => match spec_spki(b, p6) {
                                None => None,
                                Some((k, p7)) => {
                                    let p9 = spec_skip_opt(b, spec_skip_opt(b, p7, 0x81), 0x82);
                                    match spec_exts_field(b, p9, t1, v3) {
                                        None => None,
                                        Some(x) => Some(
                                            CertR {
                                                v3,
                                                issuer_s: p3,
                                                issuer_e: p4,
                                                subject_s: p5,
                                                subject_e: p6,
                                                spki: k,
                                                ds: x.ku,
                                                own_key: own_key(b, x),
                                                sig,
                                            },
                                        ),
                                    }
                                },
                            },
                        },
                    },
                }
            },
        },
    }
}

/// Certificate ::= SEQUENCE { tbsCertificate, signatureAlgorithm AlgorithmIdentifier, signatureValue BIT STRING }
/// (§4.1) filling `b`.
pub open spec fn spec_cert_r(b: Seq<u8>) -> Option<CertR> {
    match spec_expect(b, 0, 0x30) {
        None => None,
        Some((s, e)) => if e != b.len() {
            None
        } else {
            match spec_expect(b, s, 0x30) {
                None => None,
                Some((t0, t1)) => match spec_algid(b, t1) {
                    None => None,
                    Some((os, oe, ae)) => match spec_expect(b, ae, 0x03) {
                        None => None,
                        Some((k0, k1)) => if k1 != e || k0 >= k1 {
                            None
                        } else {
                            match spec_version(b, t0) {
                                None => None,
                                Some((v3, p1)) => spec_tbs_rest(b, p1, t1, t1, ae, v3, spec_sigalg(b, os, oe, ae)),
                            }
                        },
                    },
                },
            }
        },
    }
}

/// The certificate `b` (RFC 5280 §4.1), or `None`.
#[verifier::opaque]
pub open spec fn spec_cert(b: Seq<u8>) -> Option<SpecCertInfo> {
    match spec_cert_r(b) {
        Some(r) => Some(r.info(b)),
        None => None,
    }
}

// ---------------------------------------------------------------------------------------------------------------------
// Exec.

pub enum Spki {
    P256 { s: usize, e: usize },
    Rsa { ns: usize, ne: usize, es: usize, ee: usize },
    RsaPss,
    Other,
}

impl View for Spki {
    type V = SpkiR;

    open spec fn view(&self) -> SpkiR {
        match *self {
            Spki::P256 { s, e } => SpkiR::P256 { s: s as int, e: e as int },
            Spki::Rsa { ns, ne, es, ee } => SpkiR::Rsa { ns: ns as int, ne: ne as int, es: es as int, ee: ee as int },
            Spki::RsaPss => SpkiR::RsaPss,
            Spki::Other => SpkiR::Other,
        }
    }
}

/// A certificate's fields as ranges into the certificate octets (`view` and `CertR::info` give the spec value).
pub struct CertInfo {
    pub v3: bool,
    pub issuer_s: usize,
    pub issuer_e: usize,
    pub subject_s: usize,
    pub subject_e: usize,
    pub spki: Spki,
    pub ds: Option<bool>,
    pub own_key: bool,
    pub sig: SigAlg,
}

impl View for CertInfo {
    type V = CertR;

    open spec fn view(&self) -> CertR {
        CertR {
            v3: self.v3,
            issuer_s: self.issuer_s as int,
            issuer_e: self.issuer_e as int,
            subject_s: self.subject_s as int,
            subject_e: self.subject_e as int,
            spki: self.spki@,
            ds: self.ds,
            own_key: self.own_key,
            sig: self.sig,
        }
    }
}

proof fn lemma_expect_bounds(b: Seq<u8>, i: int, tag: u8)
    ensures
        match spec_expect(b, i, tag) {
            Some((s, e)) => i + 2 <= s && s <= e && e <= b.len(),
            None => true,
        },
{
}

/// `expect`, with the range within `b` and after `i`.
pub fn ex(b: &[u8], i: usize, tag: u8) -> (r: Option<(usize, usize)>)
    ensures
        match r {
            None => spec_expect(b@, i as int, tag) is None,
            Some((s, e)) => spec_expect(b@, i as int, tag) == Some((s as int, e as int)) && i + 2 <= s && s <= e && e
                <= b@.len(),
        },
{
    proof {
        lemma_expect_bounds(b@, i as int, tag);
    }
    expect(b, i, tag)
}

/// `b[s1..e1] == b[s2..e2]`.
pub fn range_eq(b: &[u8], s1: usize, e1: usize, s2: usize, e2: usize) -> (r: (bool, Ghost<nat>))
    requires
        s1 <= e1 <= b@.len(),
        s2 <= e2 <= b@.len(),
    ensures
        r.0 == (b@.subrange(s1 as int, e1 as int) == b@.subrange(s2 as int, e2 as int)),
        r.1@ <= e1 - s1,
        r.0 ==> r.1@ == e1 - s1,
{
    let ghost mut work: nat = 0;
    if e1 - s1 != e2 - s2 {
        proof {
            assert(b@.subrange(s1 as int, e1 as int).len() != b@.subrange(s2 as int, e2 as int).len());
        }
        return (false, Ghost(work));
    }
    let n = e1 - s1;
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n,
            n == e1 - s1,
            n == e2 - s2,
            s1 <= e1 <= b@.len(),
            s2 <= e2 <= b@.len(),
            forall|j: int| 0 <= j < k ==> #[trigger] b@[s1 + j] == b@[s2 + j],
            work == k,
        decreases n - k,
    {
        proof {
            work = work + 1;
        }
        if b[s1 + k] != b[s2 + k] {
            proof {
                assert(b@.subrange(s1 as int, e1 as int)[k as int] != b@.subrange(s2 as int, e2 as int)[k as int]);
            }
            return (false, Ghost(work));
        }
        k += 1;
    }
    proof {
        assert forall|j: int| 0 <= j < n implies b@.subrange(s1 as int, e1 as int)[j] == b@.subrange(
            s2 as int,
            e2 as int,
        )[j] by {
            assert(b@.subrange(s1 as int, e1 as int)[j] == b@[s1 + j]);
            assert(b@.subrange(s2 as int, e2 as int)[j] == b@[s2 + j]);
        }
        assert(b@.subrange(s1 as int, e1 as int) =~= b@.subrange(s2 as int, e2 as int));
    }
    (true, Ghost(work))
}

/// `oid_code` of `b[s..e]`, in two halves to keep each proof small.
fn oid_code_b(b: &[u8], s: usize, e: usize) -> (r: (u8, Ghost<nat>))
    requires
        s <= e <= b@.len(),
    ensures
        r.1@ <= 137,
        r.0 as int == oid_code(b@.subrange(s as int, e as int)),
{
    let ghost mut work: nat = 0;
    let (m0, Ghost(w0)) = bytes_eq(b, s, e, &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x01]);
    proof {
        work = work + w0;
    }
    if m0 {
        return (1, Ghost(work));
    }
    let (m1, Ghost(w1)) = bytes_eq(b, s, e, &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x02]);
    proof {
        work = work + w1;
    }
    if m1 {
        return (2, Ghost(work));
    }
    let (m2, Ghost(w2)) = bytes_eq(b, s, e, &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x03]);
    proof {
        work = work + w2;
    }
    if m2 {
        return (3, Ghost(work));
    }
    let (m3, Ghost(w3)) = bytes_eq(b, s, e, &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x04]);
    proof {
        work = work + w3;
    }
    if m3 {
        return (4, Ghost(work));
    }
    let (m4, Ghost(w4)) = bytes_eq(b, s, e, &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x05]);
    proof {
        work = work + w4;
    }
    if m4 {
        return (5, Ghost(work));
    }
    let (m5, Ghost(w5)) = bytes_eq(b, s, e, &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0b]);
    proof {
        work = work + w5;
    }
    if m5 {
        return (6, Ghost(work));
    }
    let (m6, Ghost(w6)) = bytes_eq(b, s, e, &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0c]);
    proof {
        work = work + w6;
    }
    if m6 {
        return (7, Ghost(work));
    }
    let (m7, Ghost(w7)) = bytes_eq(b, s, e, &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0d]);
    proof {
        work = work + w7;
    }
    if m7 {
        return (8, Ghost(work));
    }
    let (m8, Ghost(w8)) = bytes_eq(b, s, e, &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0a]);
    proof {
        work = work + w8;
    }
    if m8 {
        return (9, Ghost(work));
    }
    let (c, Ghost(w)) = oid_code_b2(b, s, e);
    proof {
        work = work + w;
    }
    (c, Ghost(work))
}

/// The later cases of `oid_code`.
#[verifier::spinoff_prover]
fn oid_code_b2(b: &[u8], s: usize, e: usize) -> (r: (u8, Ghost<nat>))
    requires
        s <= e <= b@.len(),
    ensures
        r.1@ <= 61,
        ({
            let o = b@.subrange(s as int, e as int);
            let c = oid_code(o);
            r.0 as int == if c >= 10 {
                c
            } else {
                0
            }
        }),
{
    let ghost mut work: nat = 0;
    let (m0, Ghost(w0)) = bytes_eq(b, s, e, &[0x2b, 0x65, 0x70]);
    proof {
        work = work + w0;
    }
    if m0 {
        return (10, Ghost(work));
    }
    let (m1, Ghost(w1)) = bytes_eq(b, s, e, &[0x2b, 0x65, 0x71]);
    proof {
        work = work + w1;
    }
    if m1 {
        return (11, Ghost(work));
    }
    let (m2, Ghost(w2)) = bytes_eq(b, s, e, &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01]);
    proof {
        work = work + w2;
    }
    if m2 {
        return (12, Ghost(work));
    }
    let (m3, Ghost(w3)) = bytes_eq(b, s, e, &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01]);
    proof {
        work = work + w3;
    }
    if m3 {
        return (13, Ghost(work));
    }
    let (m4, Ghost(w4)) = bytes_eq(b, s, e, &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x08]);
    proof {
        work = work + w4;
    }
    if m4 {
        return (14, Ghost(work));
    }
    let (m5, Ghost(w5)) = bytes_eq(b, s, e, &[0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x01]);
    proof {
        work = work + w5;
    }
    if m5 {
        return (15, Ghost(work));
    }
    let (m6, Ghost(w6)) = bytes_eq(b, s, e, &[0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x02]);
    proof {
        work = work + w6;
    }
    if m6 {
        return (16, Ghost(work));
    }
    let (m7, Ghost(w7)) = bytes_eq(b, s, e, &[0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x03]);
    proof {
        work = work + w7;
    }
    if m7 {
        return (17, Ghost(work));
    }
    (0, Ghost(work))
}


proof fn lemma_uint_bounds(b: Seq<u8>, s: int, e: int)
    ensures
        match spec_uint(b, s, e) {
            Some(m) => s <= m && m <= e,
            None => true,
        },
{
}

/// `uint`, with the magnitude's start within `s..=e`.
fn uint_b(b: &[u8], s: usize, e: usize) -> (r: Option<usize>)
    requires
        s <= e <= b@.len(),
    ensures
        match r {
            None => spec_uint(b@, s as int, e as int) is None,
            Some(m) => spec_uint(b@, s as int, e as int) == Some(m as int) && s <= m && m <= e,
        },
{
    proof {
        lemma_uint_bounds(b@, s as int, e as int);
    }
    uint(b, s, e)
}

/// `spec_algid`, with `i < os < oe <= ae <= len`.
fn algid(b: &[u8], i: usize) -> (r: Option<(usize, usize, usize)>)
    ensures
        match r {
            None => spec_algid(b@, i as int) is None,
            Some((os, oe, ae)) => spec_algid(b@, i as int) == Some((os as int, oe as int, ae as int)) && i < os && os
                < oe && oe <= ae && ae <= b@.len(),
        },
{
    match ex(b, i, 0x30) {
        None => None,
        Some((s, e)) => match ex(b, s, 0x06) {
            None => None,
            Some((os, oe)) => if os < oe && oe <= e {
                Some((os, oe, e))
            } else {
                None
            },
        },
    }
}

/// `spec_hashalg`, with `i < ae <= len`.
fn hashalg(b: &[u8], i: usize) -> (r: (Option<(u8, usize)>, Ghost<nat>))
    ensures
        r.1@ <= 139,
        match r.0 {
            None => spec_hashalg(b@, i as int) is None,
            Some((c, ae)) => spec_hashalg(b@, i as int) == Some((c as int, ae as int)) && i < ae && ae <= b@.len(),
        },
{
    let ghost mut work: nat = 0;
    match algid(b, i) {
        None => (None, Ghost(work)),
        Some((os, oe, ae)) => {
            let (c, Ghost(w0)) = oid_code_b(b, os, oe);
            proof {
                work = work + w0;
            }
            if 15 <= c && c <= 17 {
                let null_ok = if oe == ae {
                    true
                } else {
                    let (x, Ghost(w1)) = bytes_eq(b, oe, ae, &[5, 0]);
                    proof {
                        work = work + w1;
                    }
                    x
                };
                if null_ok {
                    return (Some((c, ae)), Ghost(work));
                }
            }
            (None, Ghost(work))
        },
    }
}

/// `spec_pss_salt`.
fn pss_salt(b: &[u8], m1: usize, e: usize, hc: u8) -> (r: Option<u8>)
    ensures
        match r {
            None => spec_pss_salt(b@, m1 as int, e as int, hc as int) is None,
            Some(h) => spec_pss_salt(b@, m1 as int, e as int, hc as int) == Some(h as int),
        },
{
    let Some((l0, l1)) = ex(b, m1, 0xa2) else { return None };
    if l1 != e {
        return None;
    }
    let Some((n0, n1)) = ex(b, l0, 0x02) else { return None };
    if n1 == l1 && n1 - n0 == 1 && b[n0] == (if hc == 15 {
        32u8
    } else if hc == 16 {
        48u8
    } else {
        64u8
    }) {
        Some(hc)
    } else {
        None
    }
}

/// `spec_pss_mgf`.
fn pss_mgf(b: &[u8], h1: usize, e: usize, hc: u8) -> (r: (Option<u8>, Ghost<nat>))
    ensures
        r.1@ <= 276,
        match r.0 {
            None => spec_pss_mgf(b@, h1 as int, e as int, hc as int) is None,
            Some(h) => spec_pss_mgf(b@, h1 as int, e as int, hc as int) == Some(h as int),
        },
{
    let ghost mut work: nat = 0;
    let Some((m0, m1)) = ex(b, h1, 0xa1) else { return (None, Ghost(work)) };
    let Some((ms, me)) = ex(b, m0, 0x30) else { return (None, Ghost(work)) };
    if me != m1 {
        return (None, Ghost(work));
    }
    let Some((os, oe)) = ex(b, ms, 0x06) else { return (None, Ghost(work)) };
    let (c, Ghost(w0)) = oid_code_b(b, os, oe);
    proof {
        work = work + w0;
    }
    if c != 14 {
        return (None, Ghost(work));
    }
    let (h, Ghost(w1)) = hashalg(b, oe);
    proof {
        work = work + w1;
    }
    let Some((hc2, he2)) = h else { return (None, Ghost(work)) };
    if he2 != me || hc2 != hc {
        return (None, Ghost(work));
    }
    (pss_salt(b, m1, e, hc), Ghost(work))
}

/// `spec_pss_hash`.
fn pss_hash(b: &[u8], ps: usize, pe: usize) -> (r: (Option<u8>, Ghost<nat>))
    ensures
        r.1@ <= 415,
        match r.0 {
            None => spec_pss_hash(b@, ps as int, pe as int) is None,
            Some(h) => spec_pss_hash(b@, ps as int, pe as int) == Some(h as int),
        },
{
    let ghost mut work: nat = 0;
    let Some((s, e)) = ex(b, ps, 0x30) else { return (None, Ghost(work)) };
    if e != pe {
        return (None, Ghost(work));
    }
    let Some((h0, h1)) = ex(b, s, 0xa0) else { return (None, Ghost(work)) };
    let (h, Ghost(w0)) = hashalg(b, h0);
    proof {
        work = work + w0;
    }
    let Some((hc, he)) = h else { return (None, Ghost(work)) };
    if he != h1 {
        return (None, Ghost(work));
    }
    let (m, Ghost(w1)) = pss_mgf(b, h1, e, hc);
    proof {
        work = work + w1;
    }
    (m, Ghost(work))
}

/// `spec_sigalg` with no parameters: the algorithm the OID code names.
fn sig_plain(c: u8) -> (r: SigAlg)
    ensures
        r == spec_sig_plain(c as int),
{
    if c == 1 {
        SigAlg::EcdsaSha1
    } else if c == 2 {
        SigAlg::EcdsaSha256
    } else if c == 3 {
        SigAlg::EcdsaSha384
    } else if c == 4 {
        SigAlg::EcdsaSha512
    } else if c == 10 {
        SigAlg::Ed25519
    } else if c == 11 {
        SigAlg::Ed448
    } else {
        SigAlg::Other
    }
}

/// `spec_sigalg` with NULL parameters: the algorithm the OID code names.
fn sig_null(c: u8) -> (r: SigAlg)
    ensures
        r == spec_sig_null(c as int),
{
    if c == 5 {
        SigAlg::RsaSha1
    } else if c == 6 {
        SigAlg::RsaSha256
    } else if c == 7 {
        SigAlg::RsaSha384
    } else if c == 8 {
        SigAlg::RsaSha512
    } else {
        SigAlg::Other
    }
}

fn sig_pss(h: Option<u8>) -> (r: SigAlg)
    ensures
        r == spec_sig_pss(match h {
            Some(x) => Some(x as int),
            None => None,
        }),
{
    match h {
        Some(h) => if h == 15 {
            SigAlg::PssSha256
        } else if h == 16 {
            SigAlg::PssSha384
        } else {
            SigAlg::PssSha512
        },
        None => SigAlg::Other,
    }
}

/// `spec_sigalg`.
#[verifier::spinoff_prover]
fn sigalg(b: &[u8], os: usize, oe: usize, ae: usize) -> (r: (SigAlg, Ghost<nat>))
    requires
        os <= oe <= ae <= b@.len(),
    ensures
        r.1@ <= 554,
        r.0 == spec_sigalg(b@, os as int, oe as int, ae as int),
{
    let ghost mut work: nat = 0;
    let (c, Ghost(w0)) = oid_code_b(b, os, oe);
    proof {
        work = work + w0;
    }
    let null = if oe == ae {
        false
    } else {
        let (x, Ghost(w1)) = bytes_eq(b, oe, ae, &[5, 0]);
        proof {
            work = work + w1;
        }
        x
    };
    let pss = if oe != ae && !null && c == 9 {
        let (x, Ghost(w2)) = pss_hash(b, oe, ae);
        proof {
            work = work + w2;
        }
        x
    } else {
        None
    };
    let a = if oe == ae {
        sig_plain(c)
    } else if null {
        sig_null(c)
    } else if c == 9 {
        sig_pss(pss)
    } else {
        SigAlg::Other
    };
    (a, Ghost(work))
}

/// `spec_rsapub`, magnitudes within `b`.
fn rsapub(b: &[u8], i: usize, k1: usize) -> (r: Option<(usize, usize, usize, usize)>)
    ensures
        match r {
            None => spec_rsapub(b@, i as int, k1 as int) is None,
            Some((ns, ne, es, ee)) => spec_rsapub(b@, i as int, k1 as int) == Some(
                (ns as int, ne as int, es as int, ee as int),
            ) && ns <= ne && ne <= b@.len() && es <= ee && ee <= b@.len(),
        },
{
    let Some((s, e)) = ex(b, i, 0x30) else { return None };
    if e != k1 {
        return None;
    }
    let Some((ns, ne)) = ex(b, s, 0x02) else { return None };
    let Some(nm) = uint_b(b, ns, ne) else { return None };
    let Some((es, ee)) = ex(b, ne, 0x02) else { return None };
    if ee != e {
        return None;
    }
    let Some(em) = uint_b(b, es, ee) else { return None };
    Some((nm, ne, em, ee))
}

/// A key's ranges lie within `b`.
pub open spec fn spki_wf(k: SpkiR, len: int) -> bool {
    match k {
        SpkiR::P256 { s, e } => 0 <= s <= e <= len,
        SpkiR::Rsa { ns, ne, es, ee } => 0 <= ns <= ne <= len && 0 <= es <= ee <= len,
        _ => true,
    }
}

/// `spec_spki_kind`.
fn spki_kind(b: &[u8], os: usize, oe: usize, ae: usize, k0: usize, k1: usize) -> (r: (Spki, Ghost<nat>))
    requires
        os <= oe <= ae <= k0 < k1 <= b@.len(),
    ensures
        r.1@ <= 149,
        r.0@ == spec_spki_kind(b@, os as int, oe as int, ae as int, k0 as int, k1 as int),
        spki_wf(r.0@, b@.len() as int),
{
    let ghost mut work: nat = 0;
    let (c, Ghost(w0)) = oid_code_b(b, os, oe);
    proof {
        work = work + w0;
    }
    let p256 = if c == 12 {
        let (x, Ghost(w1)) = bytes_eq(b, oe, ae, &[0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07]);
        proof {
            work = work + w1;
        }
        x
    } else {
        false
    };
    let null = if c == 13 {
        let (x, Ghost(w2)) = bytes_eq(b, oe, ae, &[5, 0]);
        proof {
            work = work + w2;
        }
        x
    } else {
        false
    };
    let k = if p256 && k1 - k0 == 66 && b[k0] == 0 && b[k0 + 1] == 4 {
        Spki::P256 { s: k0 + 1, e: k1 }
    } else if c == 13 && null && b[k0] == 0 {
        match rsapub(b, k0 + 1, k1) {
            Some((ns, ne, es, ee)) => Spki::Rsa { ns, ne, es, ee },
            None => Spki::Other,
        }
    } else if c == 9 {
        Spki::RsaPss
    } else {
        Spki::Other
    };
    (k, Ghost(work))
}

/// `spec_spki`, with `i < e <= len`.
fn spki(b: &[u8], i: usize) -> (r: (Option<(Spki, usize)>, Ghost<nat>))
    ensures
        r.1@ <= 149,
        match r.0 {
            None => spec_spki(b@, i as int) is None,
            Some((k, e)) => spec_spki(b@, i as int) == Some((k@, e as int)) && spki_wf(k@, b@.len() as int) && i < e
                && e <= b@.len(),
        },
{
    let Some((s, e)) = ex(b, i, 0x30) else { return (None, Ghost(0)) };
    let Some((os, oe, ae)) = algid(b, s) else { return (None, Ghost(0)) };
    if ae > e {
        return (None, Ghost(0));
    }
    let Some((k0, k1)) = ex(b, ae, 0x03) else { return (None, Ghost(0)) };
    if k1 != e || k0 >= k1 {
        return (None, Ghost(0));
    }
    let (k, Ghost(w)) = spki_kind(b, os, oe, ae, k0, k1);
    (Some((k, e)), Ghost(w))
}

/// `ExtKR`, exec.
pub enum ExtK {
    Ku(bool),
    Ski(usize, usize),
    Aki(Option<(usize, usize)>),
    Other,
}

pub open spec fn r_of(x: Option<(usize, usize)>) -> Option<(int, int)> {
    match x {
        Some((s, e)) => Some((s as int, e as int)),
        None => None,
    }
}

/// A range lies within `len` octets.
pub open spec fn r_wf(x: Option<(usize, usize)>, len: int) -> bool {
    x matches Some((s, e)) ==> s <= e && e <= len
}

impl View for ExtK {
    type V = ExtKR;

    open spec fn view(&self) -> ExtKR {
        match *self {
            ExtK::Ku(d) => ExtKR::Ku(d),
            ExtK::Ski(s, e) => ExtKR::Ski(s as int, e as int),
            ExtK::Aki(k) => ExtKR::Aki(r_of(k)),
            ExtK::Other => ExtKR::Other,
        }
    }
}

impl ExtK {
    pub open spec fn wf(self, len: int) -> bool {
        match self {
            ExtK::Ski(s, e) => s <= e && e <= len,
            ExtK::Aki(k) => r_wf(k, len),
            _ => true,
        }
    }
}

/// `ExtsR`, exec.
pub struct Exts {
    pub ku: Option<bool>,
    pub ski: Option<(usize, usize)>,
    pub aki: Option<Option<(usize, usize)>>,
}

impl View for Exts {
    type V = ExtsR;

    open spec fn view(&self) -> ExtsR {
        ExtsR {
            ku: self.ku,
            ski: r_of(self.ski),
            aki: match self.aki {
                Some(k) => Some(r_of(k)),
                None => None,
            },
        }
    }
}

impl Exts {
    pub open spec fn wf(self, len: int) -> bool {
        r_wf(self.ski, len) && (self.aki matches Some(k) ==> r_wf(k, len))
    }
}

/// `spec_ku`.
fn ku_val(b: &[u8], v0: usize, v1: usize) -> (r: Option<ExtK>)
    ensures
        match r {
            None => spec_ku(b@, v0 as int, v1 as int) is None,
            Some(k) => spec_ku(b@, v0 as int, v1 as int) == Some(k@) && k.wf(b@.len() as int),
        },
{
    let Some((u0, u1)) = ex(b, v0, 0x03) else { return None };
    if u1 == v1 && u1 - u0 >= 2 && b[u0] <= 7 {
        Some(ExtK::Ku(b[u0 + 1] & 0x80 != 0))
    } else {
        None
    }
}

/// `spec_ski`.
fn ski_val(b: &[u8], v0: usize, v1: usize) -> (r: Option<ExtK>)
    ensures
        match r {
            None => spec_ski(b@, v0 as int, v1 as int) is None,
            Some(k) => spec_ski(b@, v0 as int, v1 as int) == Some(k@) && k.wf(b@.len() as int),
        },
{
    let Some((s, e)) = ex(b, v0, 0x04) else { return None };
    if e == v1 {
        Some(ExtK::Ski(s, e))
    } else {
        None
    }
}

/// `spec_aki`.
fn aki_val(b: &[u8], v0: usize, v1: usize) -> (r: Option<ExtK>)
    ensures
        match r {
            None => spec_aki(b@, v0 as int, v1 as int) is None,
            Some(k) => spec_aki(b@, v0 as int, v1 as int) == Some(k@) && k.wf(b@.len() as int),
        },
{
    let Some((s, e)) = ex(b, v0, 0x30) else { return None };
    if e != v1 {
        return None;
    }
    if s == e {
        return Some(ExtK::Aki(None));
    }
    let k = ex(b, s, 0x80);
    let p = match k {
        Some((_, x)) => x,
        None => s,
    };
    let q = if p < e { skip_opt(b, p, 0xa1) } else { p };
    let t = if q < e { skip_opt(b, q, 0x82) } else { q };
    if t != e {
        None
    } else {
        Some(ExtK::Aki(k))
    }
}

/// `spec_ext`, with `i < e <= len`; the work is the extnID's three octets.
fn ext(b: &[u8], i: usize) -> (r: (Option<(usize, ExtK)>, Ghost<nat>))
    ensures
        r.1@ <= 3,
        match r.0 {
            None => spec_ext(b@, i as int) is None,
            Some((e, k)) => spec_ext(b@, i as int) == Some((e as int, k@)) && i < e && e <= b@.len() && k.wf(
                b@.len() as int,
            ),
        },
{
    let Some((s, e)) = ex(b, i, 0x30) else { return (None, Ghost(0)) };
    let Some((os, oe)) = ex(b, s, 0x06) else { return (None, Ghost(0)) };
    if os >= oe || oe > e {
        return (None, Ghost(0));
    }
    let p = match ex(b, oe, 0x01) {
        None => oe,
        Some((cs, ce)) => if ce - cs == 1 && b[cs] == 0xff {
            ce
        } else {
            return (None, Ghost(0));
        },
    };
    let Some((v0, v1)) = ex(b, p, 0x04) else { return (None, Ghost(0)) };
    if v1 != e {
        return (None, Ghost(0));
    }
    let c = if oe - os == 3 && b[os] == 0x55 && b[os + 1] == 0x1d {
        b[os + 2]
    } else {
        0
    };
    let k = if c == 0x0f {
        ku_val(b, v0, v1)
    } else if c == 0x0e {
        ski_val(b, v0, v1)
    } else if c == 0x23 {
        aki_val(b, v0, v1)
    } else {
        Some(ExtK::Other)
    };
    match k {
        None => (None, Ghost(3)),
        Some(k) => (Some((e, k)), Ghost(3)),
    }
}

/// `ext_add`.
fn add_ext(x: Exts, k: ExtK, Ghost(len): Ghost<int>) -> (r: Option<Exts>)
    requires
        x.wf(len),
        k.wf(len),
    ensures
        match r {
            None => ext_add(x@, k@) is None,
            Some(y) => ext_add(x@, k@) == Some(y@) && y.wf(len),
        },
{
    match k {
        ExtK::Other => Some(x),
        ExtK::Ku(d) => if x.ku.is_some() {
            None
        } else {
            Some(Exts { ku: Some(d), ski: x.ski, aki: x.aki })
        },
        ExtK::Ski(s, e) => if x.ski.is_some() {
            None
        } else {
            Some(Exts { ku: x.ku, ski: Some((s, e)), aki: x.aki })
        },
        ExtK::Aki(k) => if x.aki.is_some() {
            None
        } else {
            Some(Exts { ku: x.ku, ski: x.ski, aki: Some(k) })
        },
    }
}

/// `own_key`, one unit per octet compared.
fn own_key_x(b: &[u8], x: &Exts) -> (r: (bool, Ghost<nat>))
    requires
        x.wf(b@.len() as int),
    ensures
        r.0 == own_key(b@, x@),
        r.1@ <= b@.len(),
{
    match (x.aki, x.ski) {
        (Some(Some((s, e))), Some((p, q))) => range_eq(b, s, e, p, q),
        (Some(Some(_)), None) => (false, Ghost(0)),
        _ => (true, Ghost(0)),
    }
}

/// `spec_exts` from `l0`.
fn exts(b: &[u8], l0: usize, l1: usize) -> (r: (Option<Exts>, Ghost<nat>))
    requires
        l0 <= l1 <= b@.len(),
    ensures
        r.1@ <= 4 * (l1 - l0),
        match r.0 {
            None => spec_exts(b@, l0 as int, l1 as int, no_exts()) is None,
            Some(x) => spec_exts(b@, l0 as int, l1 as int, no_exts()) == Some(x@) && x.wf(b@.len() as int),
        },
{
    let ghost mut work: nat = 0;
    let mut i = l0;
    let mut acc = Exts { ku: None, ski: None, aki: None };
    while i < l1
        invariant
            i <= l1 <= b@.len(),
            l0 <= i,
            work <= 4 * (i - l0),
            acc.wf(b@.len() as int),
            spec_exts(b@, l0 as int, l1 as int, no_exts()) == spec_exts(b@, i as int, l1 as int, acc@),
        decreases l1 - i,
    {
        proof {
            reveal_with_fuel(spec_exts, 2);
        }
        let (x, Ghost(w)) = ext(b, i);
        proof {
            work = work + 1 + w;
        }
        let Some((n, k)) = x else { return (None, Ghost(work)) };
        if n > l1 {
            return (None, Ghost(work));
        }
        match add_ext(acc, k, Ghost(b@.len() as int)) {
            None => return (None, Ghost(work)),
            Some(y) => acc = y,
        }
        i = n;
    }
    (Some(acc), Ghost(work))
}

/// `spec_exts_field`.
fn exts_field(b: &[u8], i: usize, t1: usize, v3: bool) -> (r: (Option<Exts>, Ghost<nat>))
    requires
        t1 <= b@.len(),
    ensures
        r.1@ <= 4 * b@.len(),
        match r.0 {
            None => spec_exts_field(b@, i as int, t1 as int, v3) is None,
            Some(x) => spec_exts_field(b@, i as int, t1 as int, v3) == Some(x@) && x.wf(b@.len() as int),
        },
{
    if i == t1 {
        return (Some(Exts { ku: None, ski: None, aki: None }), Ghost(0));
    }
    let Some((x0, x1)) = ex(b, i, 0xa3) else { return (None, Ghost(0)) };
    if x1 != t1 || !v3 {
        return (None, Ghost(0));
    }
    let Some((l0, l1)) = ex(b, x0, 0x30) else { return (None, Ghost(0)) };
    if l1 == x1 && l0 < l1 {
        exts(b, l0, l1)
    } else {
        (None, Ghost(0))
    }
}

/// `spec_version`.
fn version(b: &[u8], i: usize) -> (r: Option<(bool, usize)>)
    ensures
        match r {
            None => spec_version(b@, i as int) is None,
            Some((v3, p)) => spec_version(b@, i as int) == Some((v3, p as int)),
        },
{
    match tlv(b, i) {
        Some((t, s, e)) => if t == 0xa0 {
            let Some((ns, ne)) = ex(b, s, 0x02) else { return None };
            if ne == e && ne - ns == 1 {
                if b[ns] == 2 {
                    Some((true, e))
                } else if b[ns] < 2 {
                    Some((false, e))
                } else {
                    None
                }
            } else {
                None
            }
        } else {
            Some((false, i))
        },
        None => Some((false, i)),
    }
}

/// `spec_skip_opt`.
pub fn skip_opt(b: &[u8], i: usize, tag: u8) -> (r: usize)
    ensures
        r as int == spec_skip_opt(b@, i as int, tag),
{
    match ex(b, i, tag) {
        Some((_, e)) => e,
        None => i,
    }
}

/// A certificate's ranges lie within `b`.
pub open spec fn cert_wf(c: CertR, len: int) -> bool {
    0 <= c.issuer_s <= c.issuer_e <= len && 0 <= c.subject_s <= c.subject_e <= len && spki_wf(c.spki, len)
}

/// `spec_tbs_rest`.
fn tbs_rest(b: &[u8], i: usize, t1: usize, a0: usize, a1: usize, v3: bool, sig: SigAlg) -> (r: (
    Option<CertInfo>,
    Ghost<nat>,
))
    requires
        t1 <= b@.len(),
        a0 <= a1 <= b@.len(),
    ensures
        r.1@ <= 6 * b@.len() + 149,
        match r.0 {
            None => spec_tbs_rest(b@, i as int, t1 as int, a0 as int, a1 as int, v3, sig) is None,
            Some(c) => spec_tbs_rest(b@, i as int, t1 as int, a0 as int, a1 as int, v3, sig) == Some(c@) && cert_wf(
                c@,
                b@.len() as int,
            ),
        },
{
    let ghost mut work: nat = 0;
    let Some((_, p2)) = ex(b, i, 0x02) else { return (None, Ghost(work)) };
    let Some((_, _, p3)) = algid(b, p2) else { return (None, Ghost(work)) };
    let (same, Ghost(w0)) = range_eq(b, p2, p3, a0, a1);
    proof {
        work = work + w0;
    }
    if !same {
        return (None, Ghost(work));
    }
    let Some((_, p4)) = ex(b, p3, 0x30) else { return (None, Ghost(work)) };
    let Some((_, p5)) = ex(b, p4, 0x30) else { return (None, Ghost(work)) };
    let Some((_, p6)) = ex(b, p5, 0x30) else { return (None, Ghost(work)) };
    let (sk, Ghost(w1)) = spki(b, p6);
    proof {
        work = work + w1;
    }
    let Some((k, p7)) = sk else { return (None, Ghost(work)) };
    let p8 = skip_opt(b, p7, 0x81);
    let p9 = skip_opt(b, p8, 0x82);
    let (x, Ghost(w2)) = exts_field(b, p9, t1, v3);
    proof {
        work = work + w2;
    }
    let Some(x) = x else { return (None, Ghost(work)) };
    let (own_key, Ghost(w3)) = own_key_x(b, &x);
    proof {
        work = work + w3;
    }
    (
        Some(CertInfo { v3, issuer_s: p3, issuer_e: p4, subject_s: p5, subject_e: p6, spki: k, ds: x.ku, own_key, sig }),
        Ghost(work),
    )
}

/// The certificate `b` (RFC 5280 §4.1): its fields as ranges into `b`, and the work, linear in `b`'s length.
pub fn cert(b: &[u8]) -> (r: (Option<CertInfo>, Ghost<nat>))
    ensures
        r.1@ <= 6 * b@.len() + 703,
        match r.0 {
            None => spec_cert_r(b@) is None && spec_cert(b@) is None,
            Some(c) => spec_cert_r(b@) == Some(c@) && spec_cert(b@) == Some(c@.info(b@)) && cert_wf(c@, b@.len() as int),
        },
{
    reveal(spec_cert);
    let Some((s, e)) = ex(b, 0, 0x30) else { return (None, Ghost(0)) };
    if e != b.len() {
        return (None, Ghost(0));
    }
    let Some((t0, t1)) = ex(b, s, 0x30) else { return (None, Ghost(0)) };
    let Some((os, oe, ae)) = algid(b, t1) else { return (None, Ghost(0)) };
    let Some((k0, k1)) = ex(b, ae, 0x03) else { return (None, Ghost(0)) };
    if k1 != e || k0 >= k1 {
        return (None, Ghost(0));
    }
    let Some((v3, p1)) = version(b, t0) else { return (None, Ghost(0)) };
    let (sig, Ghost(w0)) = sigalg(b, os, oe, ae);
    let (c, Ghost(w1)) = tbs_rest(b, p1, t1, t1, ae, v3, sig);
    (c, Ghost(w0 + w1))
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    // crates/os/tests/data/cert.pem as DER (ecdsa-with-SHA256, P-256, v3, no keyUsage)
    const CERT: [u8; 412] = [
      0x30, 0x82, 0x01, 0x98, 0x30, 0x82, 0x01, 0x3f, 0xa0, 0x03, 0x02, 0x01,
      0x02, 0x02, 0x14, 0x09, 0x6e, 0x93, 0x35, 0x15, 0x5c, 0xcd, 0x30, 0x1f,
      0x02, 0x4f, 0xd5, 0x22, 0xeb, 0x97, 0x48, 0xaa, 0x81, 0x4f, 0xb8, 0x30,
      0x0a, 0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x04, 0x03, 0x02, 0x30,
      0x14, 0x31, 0x12, 0x30, 0x10, 0x06, 0x03, 0x55, 0x04, 0x03, 0x0c, 0x09,
      0x6c, 0x6f, 0x63, 0x61, 0x6c, 0x68, 0x6f, 0x73, 0x74, 0x30, 0x1e, 0x17,
      0x0d, 0x32, 0x36, 0x31, 0x31, 0x30, 0x35, 0x31, 0x35, 0x32, 0x32, 0x32,
      0x31, 0x5a, 0x17, 0x0d, 0x33, 0x36, 0x31, 0x31, 0x30, 0x32, 0x31, 0x35,
      0x32, 0x32, 0x32, 0x31, 0x5a, 0x30, 0x14, 0x31, 0x12, 0x30, 0x10, 0x06,
      0x03, 0x55, 0x04, 0x03, 0x0c, 0x09, 0x6c, 0x6f, 0x63, 0x61, 0x6c, 0x68,
      0x6f, 0x73, 0x74, 0x30, 0x59, 0x30, 0x13, 0x06, 0x07, 0x2a, 0x86, 0x48,
      0xce, 0x3d, 0x02, 0x01, 0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03,
      0x01, 0x07, 0x03, 0x42, 0x00, 0x04, 0xd6, 0xb3, 0x48, 0x8d, 0xf3, 0x98,
      0x31, 0x0d, 0xb6, 0xf5, 0x33, 0x18, 0xdf, 0x07, 0xf3, 0x1d, 0xab, 0xb0,
      0xf0, 0xc8, 0xf4, 0x28, 0x37, 0xc4, 0x4d, 0x8d, 0xe6, 0x52, 0x5b, 0x3a,
      0xff, 0x5f, 0x0b, 0xbd, 0xb0, 0x58, 0x21, 0xeb, 0xdf, 0xf4, 0x40, 0x2d,
      0x57, 0x2a, 0xa7, 0x5f, 0x97, 0xa5, 0xde, 0xbb, 0x49, 0xe0, 0x9e, 0xd2,
      0xba, 0xfe, 0x4c, 0x79, 0x2e, 0x51, 0xcd, 0x49, 0x23, 0xc7, 0xa3, 0x6f,
      0x30, 0x6d, 0x30, 0x1d, 0x06, 0x03, 0x55, 0x1d, 0x0e, 0x04, 0x16, 0x04,
      0x14, 0x05, 0x1f, 0x46, 0xc0, 0xee, 0x1f, 0x3c, 0x15, 0xfe, 0x7b, 0x96,
      0x0a, 0x47, 0x6b, 0xd0, 0xac, 0x97, 0xb7, 0x2d, 0x57, 0x30, 0x1f, 0x06,
      0x03, 0x55, 0x1d, 0x23, 0x04, 0x18, 0x30, 0x16, 0x80, 0x14, 0x05, 0x1f,
      0x46, 0xc0, 0xee, 0x1f, 0x3c, 0x15, 0xfe, 0x7b, 0x96, 0x0a, 0x47, 0x6b,
      0xd0, 0xac, 0x97, 0xb7, 0x2d, 0x57, 0x30, 0x0f, 0x06, 0x03, 0x55, 0x1d,
      0x13, 0x01, 0x01, 0xff, 0x04, 0x05, 0x30, 0x03, 0x01, 0x01, 0xff, 0x30,
      0x1a, 0x06, 0x03, 0x55, 0x1d, 0x11, 0x04, 0x13, 0x30, 0x11, 0x82, 0x09,
      0x6c, 0x6f, 0x63, 0x61, 0x6c, 0x68, 0x6f, 0x73, 0x74, 0x87, 0x04, 0x7f,
      0x00, 0x00, 0x01, 0x30, 0x0a, 0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d,
      0x04, 0x03, 0x02, 0x03, 0x47, 0x00, 0x30, 0x44, 0x02, 0x20, 0x70, 0x3c,
      0x5e, 0x58, 0x56, 0xf5, 0xb8, 0x50, 0x52, 0xc3, 0xfd, 0x93, 0x16, 0xd0,
      0x62, 0x09, 0xaa, 0x39, 0xee, 0xec, 0x71, 0xee, 0x27, 0x95, 0x06, 0x0f,
      0x8c, 0xb4, 0xf2, 0x6b, 0x07, 0x51, 0x02, 0x20, 0x28, 0x8a, 0x58, 0x75,
      0x5e, 0xff, 0x26, 0xee, 0x7d, 0x8c, 0xd0, 0x00, 0xf1, 0xe9, 0x4a, 0x31,
      0x5e, 0x2f, 0x80, 0x3c, 0xf6, 0xb7, 0x8e, 0xfa, 0xc3, 0x54, 0xae, 0xdd,
      0x75, 0x21, 0x96, 0x7d
    ];

    #[test]
    fn test_cert_parses() {
        let c = cert(&CERT).0.unwrap();
        assert!(c.v3);
        assert!(matches!(c.sig, SigAlg::EcdsaSha256));
        assert!(matches!(c.spki, Spki::P256 { s, e } if e - s == 65 && CERT[s] == 4));
        assert_eq!(c.issuer_e - c.issuer_s, c.subject_e - c.subject_s);
        let mut bad = CERT.to_vec();
        bad.push(0);
        assert!(cert(&bad).0.is_none());
        assert!(cert(&CERT[..400]).0.is_none());
    }
}
