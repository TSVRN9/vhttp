//! Server-side negotiation of one ClientHello (RFC 8446 §4.1.1, §4.2.3, §4.2.8, §4.4.2.2;
//! RFC 9001 §8.1): cipher suite, then ALPN, then certificate chain and signature scheme, then
//! key-exchange group. The check order is the requirement (outline Decision 7).
use crate::ch_ext::*;
use crate::client_hello::*;
use crate::codes::*;
use crate::config::*;
use byteq::budget::{tick, Budget};
#[allow(unused_imports)]
use crate::ch_machine::*;
#[allow(unused_imports)]
use crate::bits::*;
use vstd::prelude::*;

verus! {

/// `Proceed`: send a ServerHello for `chain` (an index into the config), signing with `scheme`,
/// keyed on the client's `share`-th KeyShareEntry. `Retry`: send a HelloRetryRequest for
/// secp256r1.
#[cfg_attr(feature = "test-support", derive(Clone, Copy, Debug, PartialEq, Eq))]
pub enum Choice {
    Proceed { chain: usize, scheme: u16, share: usize },
    Retry,
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.3
//# The keys found in certificates MUST also
//# be of appropriate type for the signature algorithms they are used
//# with.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.3
//# They MUST NOT be offered or negotiated by any
//# implementation.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.3
//# In particular, MD5 [SLOTH], SHA-224, and DSA
//# MUST NOT be used.
// We sign only with ecdsa_secp256r1_sha256 and rsa_pss_rsae_sha256 (`key_scheme`).
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.3
//# The length of the Salt MUST be equal to the length of the output
//# of the digest algorithm.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.3
//# If the public key is carried in an X.509
//# certificate, it MUST use the rsaEncryption OID [RFC5280].
// rsa_pss_rsae_sha256: crypto::rsa signs with a 32-byte salt (SHA-256's output length); the
// rsaEncryption OID is a property of the configured certificate (TRUSTED.md, config row).
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.3
//= type=exception
//= reason=binds the signer of an RSASSA-PSS-keyed certificate; we sign CertificateVerify only with rsa_pss_rsae_sha256 and pass certificates through opaque
//# The length of the Salt MUST be equal to the length of the digest
//# algorithm.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.3
//= type=exception
//= reason=binds the signer of an RSASSA-PSS-keyed certificate; we sign CertificateVerify only with rsa_pss_rsae_sha256 and pass certificates through opaque
//# If the public key is carried in an X.509 certificate,
//# it MUST use the RSASSA-PSS OID [RFC5756].
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.3
//= type=exception
//= reason=binds certificate issuers; the server signs no certificate
//# When used in
//# certificate signatures, the algorithm parameters MUST be DER
//# encoded.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.3
//= type=exception
//= reason=binds certificate issuers; the server signs no certificate
//# If the corresponding public key's parameters are
//# present, then the parameters in the signature MUST be identical to
//# those in the public key.
//= https://www.rfc-editor.org/rfc/rfc8446#section-9.1
//# A TLS-compliant application MUST support digital signatures with
//# rsa_pkcs1_sha256 (for certificates), rsa_pss_rsae_sha256 (for
//# CertificateVerify and certificates), and ecdsa_secp256r1_sha256.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.3
//= type=exception
//= reason=client-only
//# Clients which desire the
//# server to authenticate itself via a certificate MUST send the
//# "signature_algorithms" extension.
/// §4.2.3: "If no "signature_algorithms_cert" extension is present, then the
/// "signature_algorithms" extension also applies to signatures appearing in certificates."
pub open spec fn cert_offered(ch: SpecClientHello) -> Seq<u16> {
    match ch.sig_algs_cert {
        Some(s) => s,
        None => ch.sig_algs,
    }
}

pub open spec fn key_usable(ch: SpecClientHello, c: SpecCertChain) -> bool {
    ch.sig_algs.contains(key_scheme(c.key))
}

pub open spec fn chain_fits(c: SpecCertChain, offered: Seq<u16>) -> bool {
    forall|k: int| 0 <= k < c.chain_schemes.len() ==> offered.contains(#[trigger] c.chain_schemes[k])
}

pub open spec fn is_sha1(s: u16) -> bool {
    s == RSA_PKCS1_SHA1 || s == DSA_SHA1_RESERVED || s == ECDSA_SHA1
}

pub open spec fn no_sha1(c: SpecCertChain) -> bool {
    forall|k: int| 0 <= k < c.chain_schemes.len() ==> !is_sha1(#[trigger] c.chain_schemes[k])
}

pub open spec fn sha1_ok(c: SpecCertChain, offered: Seq<u16>) -> bool {
    forall|k: int|
        0 <= k < c.chain_schemes.len() && is_sha1(#[trigger] c.chain_schemes[k]) ==> offered.contains(
            c.chain_schemes[k],
        )
}

/// The chain test of selection pass `pass`:
/// 0. signed only with offered schemes, none of them SHA-1;
/// 1. signed only with offered schemes;
/// 2. (the fallback, §4.4.2.2) no SHA-1 scheme in it;
/// 3. (the last resort) every SHA-1 scheme in it is offered.
pub open spec fn chain_ok(ch: SpecClientHello, c: SpecCertChain, pass: u8) -> bool {
    key_usable(ch, c) && if pass == 0 {
        chain_fits(c, cert_offered(ch)) && no_sha1(c)
    } else if pass == 1 {
        chain_fits(c, cert_offered(ch))
    } else if pass == 2 {
        no_sha1(c)
    } else {
        sha1_ok(c, cert_offered(ch))
    }
}

/// The least `i >= k` with `chain_ok(ch, cfg[i], pass)`.
pub open spec fn scan_chain(cfg: Seq<SpecCertChain>, ch: SpecClientHello, pass: u8, k: nat) -> Option<nat>
    decreases cfg.len() - k,
{
    if k >= cfg.len() {
        None
    } else if chain_ok(ch, cfg[k as int], pass) {
        Some(k)
    } else {
        scan_chain(cfg, ch, pass, k + 1)
    }
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2.2
//# -  The certificate type MUST be X.509v3 [RFC5280], unless explicitly
//# negotiated otherwise (e.g., [RFC7250]).
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2.2
//# -  The server's end-entity certificate's public key (and associated
//# restrictions) MUST be compatible with the selected authentication
//# algorithm from the client's "signature_algorithms" extension
//# (currently RSA, ECDSA, or EdDSA).
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2.2
//# -  The certificate MUST allow the key to be used for signing (i.e.,
//# the digitalSignature bit MUST be set if the Key Usage extension is
//# present) with a signature scheme indicated in the client's
//# "signature_algorithms"/"signature_algorithms_cert" extensions (see
//# Section 4.2.3).
// X.509v3, the key's type and digitalSignature are properties of the configured chain
// (TRUSTED.md, config row); the key's scheme must be in signature_algorithms (`key_usable`).
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2.2
//= type=exception
//= reason=a client SHOULD; this server selects without server_name
//# As servers
//# MAY require the presence of the "server_name" extension, clients
//# SHOULD send this extension, when applicable.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2.2
//# All certificates provided by the server MUST be signed by a signature
//# algorithm advertised by the client if it is able to provide such a
//# chain (see Section 4.2.3).
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2.2
//# Certificates that are self-signed or
//# certificates that are expected to be trust anchors are not validated
//# as part of the chain and therefore MAY be signed with any algorithm.
// `chain_schemes` excludes the anchor's own signature, so a self-signed leaf has none.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2.2
//# If the server cannot produce a certificate chain that is signed only
//# via the indicated supported algorithms, then it SHOULD continue the
//# handshake by sending the client a certificate chain of its choice
//# that may include algorithms that are not known to be supported by the
//# client.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2.2
//# This fallback chain SHOULD NOT use the deprecated SHA-1 hash
//# algorithm in general, but MAY do so if the client's advertisement
//# permits it, and MUST NOT do so otherwise.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.3
//# TLS 1.3 servers MUST NOT offer a SHA-1 signed certificate unless
//# no valid certificate chain can be produced without it (see
//# Section 4.4.2.2).
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2.2
//= type=exception
//= reason=client-only
//# If the client cannot construct an acceptable chain using the provided
//# certificates and decides to abort the handshake, then it MUST abort
//# the handshake with an appropriate certificate-related alert (by
//# default, "unsupported_certificate"; see Section 6.2 for more
//# information).
pub open spec fn rfc_select_chain(cfg: Seq<SpecCertChain>, ch: SpecClientHello) -> Option<nat> {
    match scan_chain(cfg, ch, 0, 0) {
        Some(i) => Some(i),
        None => match scan_chain(cfg, ch, 1, 0) {
            Some(i) => Some(i),
            None => match scan_chain(cfg, ch, 2, 0) {
                Some(i) => Some(i),
                None => scan_chain(cfg, ch, 3, 0),
            },
        },
    }
}

/// The least `j >= k` with `ks[j].group == SECP256R1`.
pub open spec fn scan_share(ks: Seq<SpecKeyShare>, k: nat) -> Option<nat>
    decreases ks.len() - k,
{
    if k >= ks.len() {
        None
    } else if ks[k as int].group == SECP256R1 {
        Some(k)
    } else {
        scan_share(ks, k + 1)
    }
}

pub open spec fn offers_p256(ch: SpecClientHello) -> bool {
    ch.groups matches Some(gs) && gs.contains(SECP256R1)
}

/// The first secp256r1 KeyShareEntry, if secp256r1 is in supported_groups (§4.2.8: a share for
/// a group the client did not list is unusable).
pub open spec fn p256_share(ch: SpecClientHello) -> Option<nat> {
    if offers_p256(ch) {
        match ch.key_shares {
            Some(ks) => scan_share(ks, 0),
            None => None,
        }
    } else {
        None
    }
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.1
//# If the server is unable to negotiate a supported set of parameters
//# (i.e., there is no overlap between the client and server parameters),
//# it MUST abort the handshake with either a "handshake_failure" or
//# "insufficient_security" fatal alert (see Section 6).
/// Rule 5: a negotiation error is `rfc_negotiate`'s (RFC 8446 §4.1.1, §9.1, §4.2.8; RFC 9001 §8.1, each cited at
/// its branch there).
pub open spec fn allowed_negotiate_err(ch: SpecClientHello, cfg: Seq<SpecCertChain>, h: bool, e: u64) -> bool {
    rfc_negotiate(ch, cfg, h) == Err::<Choice, u64>(e)
}

/// `allowed_negotiate_err` is not vacuous: without TLS_AES_128_GCM_SHA256 the only error is handshake_failure.
proof fn lemma_allowed_negotiate_err_rejects(ch: SpecClientHello, cfg: Seq<SpecCertChain>, h: bool)
    requires
        !ch.cipher_suites.contains(TLS_AES_128_GCM_SHA256),
    ensures
        !allowed_negotiate_err(ch, cfg, h, ALERT_ILLEGAL_PARAMETER),
        allowed_negotiate_err(ch, cfg, h, ALERT_HANDSHAKE_FAILURE),
{
}

/// `after_hrr`: `ch` is the ClientHello that answers our HelloRetryRequest.
pub open spec fn rfc_negotiate(ch: SpecClientHello, cfg: Seq<SpecCertChain>, after_hrr: bool) -> Result<Choice, u64> {
    //= https://www.rfc-editor.org/rfc/rfc8446#section-2.1
    //# If no
    //# common cryptographic parameters can be negotiated, the server MUST
    //# abort the handshake with an appropriate alert.
    //= https://www.rfc-editor.org/rfc/rfc8446#section-9.1
    //# A TLS-compliant application MUST implement the TLS_AES_128_GCM_SHA256
    //# [GCM] cipher suite and SHOULD implement the TLS_AES_256_GCM_SHA384
    //# [GCM] and TLS_CHACHA20_POLY1305_SHA256 [RFC8439] cipher suites (see
    //# Appendix B.4).
    if !ch.cipher_suites.contains(TLS_AES_128_GCM_SHA256) {
        // 1
        //= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.1
        //# If the server is unable to negotiate a supported set of parameters
        //# (i.e., there is no overlap between the client and server parameters),
        //# it MUST abort the handshake with either a "handshake_failure" or
        //# "insufficient_security" fatal alert (see Section 6).
        Err(ALERT_HANDSHAKE_FAILURE)
    } else if !(ch.alpn matches Some(a) && a.contains(H3_ALPN@)) {
        // 2: an absent ALPN extension negotiates nothing either.
        //= https://www.rfc-editor.org/rfc/rfc9001#section-8.1
        //# Unless another
        //# mechanism is used for agreeing on an application protocol, endpoints
        //# MUST use ALPN for this purpose.
        //= https://www.rfc-editor.org/rfc/rfc9001#section-8.1
        //# When using ALPN, endpoints MUST immediately close a connection (see
        //# Section 10.2 of [QUIC-TRANSPORT]) with a no_application_protocol TLS
        //# alert (QUIC error code 0x0178; see Section 4.8) if an application
        //# protocol is not negotiated.
        //= https://www.rfc-editor.org/rfc/rfc9001#section-8.1
        //# Servers MUST select an application protocol compatible
        //# with the QUIC version that the client has selected.
        //= https://www.rfc-editor.org/rfc/rfc9001#section-8.1
        //# The server MUST
        //# treat the inability to select a compatible application protocol as a
        //# connection error of type 0x0178 (no_application_protocol).
        Err(ALERT_NO_APPLICATION_PROTOCOL)
    } else {
        match rfc_select_chain(cfg, ch) {
            // 3
            //= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.3
            //# If the CertificateVerify message is sent by a server, the signature
            //# algorithm MUST be one offered in the client's "signature_algorithms"
            //# extension unless no valid certificate chain can be produced without
            //# unsupported algorithms (see Section 4.2.3).
            None => Err(ALERT_HANDSHAKE_FAILURE),
            Some(i) => {
                let scheme = key_scheme(cfg[i as int].key);
                // 4
                //= https://www.rfc-editor.org/rfc/rfc8446#section-9.1
                //# A
                //# TLS-compliant application MUST support key exchange with secp256r1
                //# (NIST P-256) and SHOULD support key exchange with X25519 [RFC7748].
                //= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.8
                //# This value MUST be in the same
                //# group as the KeyShareEntry value offered by the client that the
                //# server has selected for the negotiated key exchange.
                //= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.8
                //# Servers
                //# MUST NOT send a KeyShareEntry for any group not indicated in the
                //# client's "supported_groups" extension and MUST NOT send a
                //# KeyShareEntry when using the "psk_ke" PskKeyExchangeMode.
                // Only a secp256r1 share is used, and only when secp256r1 is in supported_groups.
                if after_hrr {
                    // §4.1.2: CH2 replaces the shares "with a list containing a single
                    // KeyShareEntry from the indicated group".
                    if offers_p256(ch) && (ch.key_shares matches Some(ks) && ks.len() == 1
                        && ks[0].group == SECP256R1) {
                        Ok(Choice::Proceed { chain: i as usize, scheme, share: 0 })
                    } else {
                        Err(ALERT_ILLEGAL_PARAMETER)
                    }
                } else if p256_share(ch) is Some {
                    Ok(
                        Choice::Proceed {
                            chain: i as usize,
                            scheme,
                            share: p256_share(ch)->Some_0 as usize,
                        },
                    )
                } else if offers_p256(ch) {
                    //= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.1
                    //# If the server selects an (EC)DHE group and the client did not offer a
                    //# compatible "key_share" extension in the initial ClientHello, the
                    //# server MUST respond with a HelloRetryRequest (Section 4.1.4) message.
                    Ok(Choice::Retry)
                } else {
                    //= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.1
                    //# If there is no overlap between the received
                    //# "supported_groups" and the groups supported by the server, then the
                    //# server MUST abort the handshake with a "handshake_failure" or an
                    //# "insufficient_security" alert.
                    Err(ALERT_HANDSHAKE_FAILURE)
                }
            },
        }
    }
}

// =============================================================================
// Theorems
// =============================================================================

proof fn lemma_scan_chain(cfg: Seq<SpecCertChain>, ch: SpecClientHello, pass: u8, k: nat)
    ensures
        scan_chain(cfg, ch, pass, k) matches Some(i) ==> k <= i < cfg.len() && chain_ok(
            ch,
            cfg[i as int],
            pass,
        ),
    decreases cfg.len() - k,
{
    if k < cfg.len() && !chain_ok(ch, cfg[k as int], pass) {
        lemma_scan_chain(cfg, ch, pass, k + 1);
    }
}

/// No chain from `k` on passes `pass` when the scan finds none.
pub proof fn lemma_scan_none(cfg: Seq<SpecCertChain>, ch: SpecClientHello, pass: u8, k: nat, i: int)
    requires
        scan_chain(cfg, ch, pass, k) is None,
        k <= i < cfg.len(),
    ensures
        !chain_ok(ch, cfg[i], pass),
    decreases cfg.len() - k,
{
    if k < i {
        lemma_scan_none(cfg, ch, pass, k + 1, i);
    }
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2.2
//# All certificates provided by the server MUST be signed by a signature
//# algorithm advertised by the client if it is able to provide such a
//# chain (see Section 4.2.3).
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2.2
//# This fallback chain SHOULD NOT use the deprecated SHA-1 hash
//# algorithm in general, but MAY do so if the client's advertisement
//# permits it, and MUST NOT do so otherwise.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.3
//# TLS 1.3 servers MUST NOT offer a SHA-1 signed certificate unless
//# no valid certificate chain can be produced without it (see
//# Section 4.4.2.2).
/// Chain `i` may answer the client, said of the chains and not of the search: its key signs with an offered scheme; it is
/// signed only with offered schemes if some usable chain is; any SHA-1 in it was offered; and it has SHA-1 only where
/// every usable chain without SHA-1 would break the first rule (it uses a scheme not offered, and chain `i` does not).
/// `sig`: the client's signature_algorithms; `off`: its schemes for certificates.
pub open spec fn rfc_chain_choice(cfg: Seq<SpecCertChain>, sig: Seq<u16>, off: Seq<u16>, i: int) -> bool {
    &&& 0 <= i < cfg.len()
    &&& sig.contains(key_scheme(cfg[i].key))
    &&& sha1_ok(cfg[i], off)
    &&& forall|j: int|
        0 <= j < cfg.len() && sig.contains(key_scheme((#[trigger] cfg[j]).key)) ==> {
            &&& chain_fits(cfg[j], off) ==> chain_fits(cfg[i], off)
            &&& no_sha1(cfg[j]) && !no_sha1(cfg[i]) ==> chain_fits(cfg[i], off) && !chain_fits(cfg[j], off)
        }
}

/// `rfc_select_chain` meets §4.4.2.2 and §4.2.3, and finds no chain only when none may be sent.
pub proof fn theorem_select_chain(cfg: Seq<SpecCertChain>, ch: SpecClientHello)
    ensures
        match rfc_select_chain(cfg, ch) {
            Some(i) => rfc_chain_choice(cfg, ch.sig_algs, cert_offered(ch), i as int),
            None => forall|j: int|
                0 <= j < cfg.len() ==> !(key_usable(ch, #[trigger] cfg[j]) && sha1_ok(cfg[j], cert_offered(ch))),
        },
{
    hide(cert_offered);
    let off = cert_offered(ch);
    lemma_scan_chain(cfg, ch, 0, 0);
    lemma_scan_chain(cfg, ch, 1, 0);
    lemma_scan_chain(cfg, ch, 2, 0);
    lemma_scan_chain(cfg, ch, 3, 0);
    assert forall|j: int, p: u8| 0 <= j < cfg.len() && scan_chain(cfg, ch, p, 0) is None implies !#[trigger] chain_ok(
        ch,
        cfg[j],
        p,
    ) by {
        lemma_scan_none(cfg, ch, p, 0, j);
    }
    assert forall|j: int| 0 <= j < cfg.len() implies {
        &&& scan_chain(cfg, ch, 0, 0) is None ==> !chain_ok(ch, #[trigger] cfg[j], 0)
        &&& scan_chain(cfg, ch, 1, 0) is None ==> !chain_ok(ch, cfg[j], 1)
        &&& scan_chain(cfg, ch, 2, 0) is None ==> !chain_ok(ch, cfg[j], 2)
        &&& scan_chain(cfg, ch, 3, 0) is None ==> !chain_ok(ch, cfg[j], 3)
    } by {}
}

proof fn lemma_scan_share(ks: Seq<SpecKeyShare>, k: nat)
    ensures
        scan_share(ks, k) matches Some(j) ==> k <= j < ks.len() && ks[j as int].group == SECP256R1,
    decreases ks.len() - k,
{
    if k < ks.len() && ks[k as int].group != SECP256R1 {
        lemma_scan_share(ks, k + 1);
    }
}

/// A ClientHello answering our HelloRetryRequest never gets a second one.
pub proof fn theorem_no_second_hrr(ch: SpecClientHello, cfg: Seq<SpecCertChain>)
    ensures
        rfc_negotiate(ch, cfg, true) != Ok::<Choice, u64>(Choice::Retry),
{
}

/// The bounds hold for every exec value (`Vec` lengths are `usize`); they make the `as usize`
/// indices in `Choice` round-trip.
pub proof fn theorem_proceed_facts(ch: SpecClientHello, cfg: Seq<SpecCertChain>, h: bool)
    requires
        cfg.len() <= usize::MAX,
        ch.key_shares matches Some(ks) ==> ks.len() <= usize::MAX,
    ensures
        rfc_negotiate(ch, cfg, h) matches Ok(Choice::Proceed { chain, scheme, share }) ==> {
            &&& chain < cfg.len()
            &&& scheme == key_scheme(cfg[chain as int].key)
            &&& ch.sig_algs.contains(scheme)
            &&& ch.key_shares matches Some(ks)
            &&& share < ks.len()
            &&& ks[share as int].group == SECP256R1
            &&& ch.alpn matches Some(a)
            &&& a.contains(H3_ALPN@)
        },
{
    lemma_scan_chain(cfg, ch, 0, 0);
    lemma_scan_chain(cfg, ch, 1, 0);
    lemma_scan_chain(cfg, ch, 2, 0);
    lemma_scan_chain(cfg, ch, 3, 0);
    if let Some(ks) = ch.key_shares {
        lemma_scan_share(ks, 0);
    }
}

/// The chain `rfc_negotiate` proceeds with is one of the configuration's (`theorem_proceed_facts`' first bound, which
/// needs no premise).
pub proof fn theorem_proceed_chain(ch: SpecClientHello, cfg: Seq<SpecCertChain>, h: bool)
    ensures
        rfc_negotiate(ch, cfg, h) matches Ok(Choice::Proceed { chain, .. }) ==> chain < cfg.len(),
{
    lemma_scan_chain(cfg, ch, 0, 0);
    lemma_scan_chain(cfg, ch, 1, 0);
    lemma_scan_chain(cfg, ch, 2, 0);
    lemma_scan_chain(cfg, ch, 3, 0);
}

/// Negotiation succeeds only on a ClientHello with a key_share extension (4a's §9.2
/// supported_groups ⇔ key_share check). With ALPN `h3` (step 2) and quic_transport_parameters
/// and supported_versions always present, every extension in our ServerHello,
/// HelloRetryRequest and EncryptedExtensions answers one the client sent (§4.2).
pub proof fn theorem_no_unsolicited(body: Seq<u8>, cfg: Seq<SpecCertChain>, h: bool)
    requires
        rfc_client_hello(body) is Ok,
        rfc_negotiate(rfc_client_hello(body)->Ok_0, cfg, h) is Ok,
    ensures
        rfc_client_hello(body)->Ok_0.key_shares is Some,
{
    let ch = rfc_client_hello(body)->Ok_0;
    assert(ch.groups is Some);
}

// =============================================================================
// Exec
// =============================================================================

fn has_h3(a: &Vec<Vec<u8>>) -> (r: bool)
    ensures
        r == a.deep_view().contains(H3_ALPN@),
{
    let mut i: usize = 0;
    while i < a.len()
        invariant
            i <= a@.len(),
            forall|k: int| 0 <= k < i ==> a.deep_view()[k] != H3_ALPN@,
        decreases a@.len() - i,
    {
        assert(a.deep_view()[i as int] == a@[i as int]@);
        if a[i].len() == 2 && a[i][0] == H3_ALPN[0] && a[i][1] == H3_ALPN[1] {
            assert(a.deep_view()[i as int] =~= H3_ALPN@);
            return true;
        }
        i += 1;
    }
    false
}

/// One scheme's test in selection pass `pass` (see `chain_ok`).
pub open spec fn scheme_ok(pass: u8, offered: Seq<u16>, s: u16) -> bool {
    if pass == 0 {
        offered.contains(s) && !is_sha1(s)
    } else if pass == 1 {
        offered.contains(s)
    } else if pass == 2 {
        !is_sha1(s)
    } else {
        is_sha1(s) ==> offered.contains(s)
    }
}

fn schemes_ok(schemes: &Vec<u16>, offered: &Vec<u16>, pass: u8) -> (r: bool)
    ensures
        r == forall|k: int| 0 <= k < schemes@.len() ==> scheme_ok(pass, offered@, #[trigger] schemes@[k]),
{
    let mut i: usize = 0;
    while i < schemes.len()
        invariant
            i <= schemes@.len(),
            forall|k: int| 0 <= k < i ==> scheme_ok(pass, offered@, #[trigger] schemes@[k]),
        decreases schemes@.len() - i,
    {
        let s = schemes[i];
        let sha1 = s == RSA_PKCS1_SHA1 || s == DSA_SHA1_RESERVED || s == ECDSA_SHA1;
        let ok = if pass == 0 {
            !sha1 && has_u16(offered, s)
        } else if pass == 1 {
            has_u16(offered, s)
        } else if pass == 2 {
            !sha1
        } else {
            !sha1 || has_u16(offered, s)
        };
        if !ok {
            return false;
        }
        i += 1;
    }
    true
}

fn select_chain(ch: &ClientHello, cfg: &ServerConfig, pass: u8) -> (r: Option<usize>)
    ensures
        r == (match scan_chain(cfg@, ch@, pass, 0) {
            Some(i) => Some(i as usize),
            None => None::<usize>,
        }),
        r matches Some(i) ==> i < cfg@.len() && scan_chain(cfg@, ch@, pass, 0) == Some(i as nat),
{
    let offered = match &ch.sig_algs_cert {
        Some(s) => s,
        None => &ch.sig_algs,
    };
    proof {
        assert(ch.sig_algs.deep_view() =~= ch.sig_algs@);
        if let Some(s) = &ch.sig_algs_cert {
            assert(s.deep_view() =~= s@);
        }
        assert(offered@ == cert_offered(ch@));
    }
    let mut i: usize = 0;
    while i < cfg.chains.len()
        invariant
            i <= cfg@.len(),
            offered@ == cert_offered(ch@),
            scan_chain(cfg@, ch@, pass, 0) == scan_chain(cfg@, ch@, pass, i as nat),
        decreases cfg@.len() - i,
    {
        let c = &cfg.chains[i];
        assert(cfg@[i as int] == c@);
        let usable = has_u16(&ch.sig_algs, key_scheme_of(&c.key));
        let fits = schemes_ok(&c.chain_schemes, offered, pass);
        assert(cfg@[i as int].chain_schemes == c.chain_schemes@);
        assert(offered@ == cert_offered(ch@));
        if usable && fits {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn first_p256(ks: &Vec<KeyShareEntry>) -> (r: Option<usize>)
    ensures
        r == (match scan_share(ks.deep_view(), 0) {
            Some(j) => Some(j as usize),
            None => None::<usize>,
        }),
{
    let mut i: usize = 0;
    while i < ks.len()
        invariant
            i <= ks@.len(),
            scan_share(ks.deep_view(), 0) == scan_share(ks.deep_view(), i as nat),
        decreases ks@.len() - i,
    {
        assert(ks.deep_view()[i as int] == ks@[i as int]@);
        if ks[i].group == SECP256R1 {
            return Some(i);
        }
        i += 1;
    }
    None
}

pub fn negotiate(ch: &ClientHello, cfg: &ServerConfig, after_hrr: bool) -> (r: Result<Choice, u64>)
    ensures
        r == rfc_negotiate(ch@, cfg@, after_hrr),
        // Rule 5: every refusal is one RFC 8446 §4.1.1, §4.2.8, §9.1 or RFC 9001 §8.1 asks for.
        r matches Err(e) ==> allowed_negotiate_err(ch@, cfg@, after_hrr, e),
{
    if !has_u16(&ch.cipher_suites, TLS_AES_128_GCM_SHA256) {
        return Err(ALERT_HANDSHAKE_FAILURE);
    }
    let h3 = match &ch.alpn {
        Some(a) => has_h3(a),
        None => false,
    };
    if !h3 {
        return Err(ALERT_NO_APPLICATION_PROTOCOL);
    }
    let i = match select_chain(ch, cfg, 0) {
        Some(i) => i,
        None => match select_chain(ch, cfg, 1) {
            Some(i) => i,
            None => match select_chain(ch, cfg, 2) {
                Some(i) => i,
                None => match select_chain(ch, cfg, 3) {
                    Some(i) => i,
                    None => return Err(ALERT_HANDSHAKE_FAILURE),
                },
            },
        },
    };
    let scheme = key_scheme_of(&cfg.chains[i].key);
    assert(cfg@[i as int] == cfg.chains@[i as int]@);
    let g = match &ch.groups {
        Some(gs) => {
            assert(gs.deep_view() =~= gs@);
            has_u16(gs, SECP256R1)
        },
        None => false,
    };
    if after_hrr {
        match &ch.key_shares {
            Some(ks) => {
                if g && ks.len() == 1 && ks[0].group == SECP256R1 {
                    assert(ks.deep_view()[0] == ks@[0]@);
                    return Ok(Choice::Proceed { chain: i, scheme, share: 0 });
                }
                assert(ks.len() == 1 ==> ks.deep_view()[0] == ks@[0]@);
            },
            None => {},
        }
        return Err(ALERT_ILLEGAL_PARAMETER);
    }
    if !g {
        return Err(ALERT_HANDSHAKE_FAILURE);
    }
    match &ch.key_shares {
        Some(ks) => match first_p256(ks) {
            Some(j) => Ok(Choice::Proceed { chain: i, scheme, share: j }),
            None => Ok(Choice::Retry),
        },
        None => Ok(Choice::Retry),
    }
}

// =============================================================================
// Negotiation from the parser's summaries (9b5 P5, D10): O(MAX_CHAINS), no pass over the ClientHello
// =============================================================================

/// The summaries a parsed ClientHello gives negotiation (`theorem_ch_masks_any`), over the configuration's table `d`.
pub open spec fn sums_ok(
    ch: SpecClientHello,
    d: Seq<u16>,
    aes: bool,
    h3: bool,
    p256: bool,
    sa: u64,
    sc_some: bool,
    sc: u64,
    cnt: usize,
    sec: Option<usize>,
) -> bool {
    &&& aes == ch.cipher_suites.contains(TLS_AES_128_GCM_SHA256)
    &&& h3 == (ch.alpn matches Some(a) && a.contains(H3_ALPN@))
    &&& p256 == offers_p256(ch)
    &&& forall|i: nat| i < d.len() ==> #[trigger] bit(sa, i) == ch.sig_algs.contains(d[i as int])
    &&& sc_some == ch.sig_algs_cert is Some
    &&& forall|i: nat| i < d.len() ==> #[trigger] bit(sc, i) == (ch.sig_algs_cert matches Some(c) && c.contains(
        d[i as int],
    ))
    &&& match ch.key_shares {
        Some(ks) => cnt as nat == ks.len() && match sec {
            Some(i) => scan_share(ks, 0) == Some(i as nat),
            None => scan_share(ks, 0) is None,
        },
        None => cnt == 0 && sec is None,
    }
}

/// `offered`'s mask: signature_algorithms_cert's, else signature_algorithms' (`cert_offered`).
pub open spec fn offered_mask(sa: u64, sc_some: bool, sc: u64) -> u64 {
    if sc_some { sc } else { sa }
}

proof fn lemma_offered(ch: SpecClientHello, d: Seq<u16>, sa: u64, sc_some: bool, sc: u64, i: nat)
    requires
        forall|i: nat| i < d.len() ==> #[trigger] bit(sa, i) == ch.sig_algs.contains(d[i as int]),
        sc_some == ch.sig_algs_cert is Some,
        forall|i: nat| i < d.len() ==> #[trigger] bit(sc, i) == (ch.sig_algs_cert matches Some(c) && c.contains(
            d[i as int],
        )),
        i < d.len(),
    ensures
        bit(offered_mask(sa, sc_some, sc), i) == cert_offered(ch).contains(d[i as int]),
{
    assert(bit(sa, i) == ch.sig_algs.contains(d[i as int]));
    assert(bit(sc, i) == (ch.sig_algs_cert matches Some(c) && c.contains(d[i as int])));
}

/// A scheme the chain uses sits in `d`.
proof fn lemma_in_d(cfg: Seq<SpecCertChain>, d: Seq<u16>, c: int, x: u16) -> (j: nat)
    requires
        0 <= c < cfg.len(),
        forall|y: u16| #[trigger] d.contains(y) <==> cfg_uses(cfg, y),
        key_scheme(cfg[c].key) == x || cfg[c].chain_schemes.contains(x),
    ensures
        j < d.len(),
        d[j as int] == x,
{
    assert(cfg_uses(cfg, x));
    assert(d.contains(x));
    let k = choose|k: int| 0 <= k < d.len() && d[k] == x;
    k as nat
}

/// `chain_ok` from the masks.
proof fn lemma_chain_ok_masks(
    cfg: Seq<SpecCertChain>,
    d: Seq<u16>,
    ch: SpecClientHello,
    c: int,
    cm: u64,
    sm: u64,
    kb: u64,
    sa: u64,
    o: u64,
)
    requires
        0 <= c < cfg.len(),
        d_ok(d),
        forall|y: u16| #[trigger] d.contains(y) <==> cfg_uses(cfg, y),
        chain_masks_ok(d, cfg[c], cm, sm, kb),
        forall|i: nat| i < d.len() ==> #[trigger] bit(sa, i) == ch.sig_algs.contains(d[i as int]),
        forall|i: nat| i < d.len() ==> #[trigger] bit(o, i) == cert_offered(ch).contains(d[i as int]),
    ensures
        ((sa & kb) != 0) == key_usable(ch, cfg[c]),
        ((cm & !o) == 0) == chain_fits(cfg[c], cert_offered(ch)),
        (sm == 0) == no_sha1(cfg[c]),
        ((sm & !o) == 0) == sha1_ok(cfg[c], cert_offered(ch)),
{
    let cc = cfg[c];
    let off = cert_offered(ch);
    let cs = cc.chain_schemes;
    // the key's bit
    let jk = lemma_in_d(cfg, d, c, key_scheme(cc.key));
    lemma_idx16(d, key_scheme(cc.key));
    if let Some(i) = idx16(d, key_scheme(cc.key)) {
        if i != jk {
            if i < jk {
                assert(d[i as int] < d[jk as int]);
            } else {
                assert(d[jk as int] < d[i as int]);
            }
        }
    }
    assert(kb == 0u64 | (1u64 << (jk as u64)));
    assert(0u64 | (1u64 << (jk as u64)) == (1u64 << (jk as u64))) by (bit_vector);
    lemma_one_bit(sa, jk);
    assert(bit(sa, jk) == ch.sig_algs.contains(d[jk as int]));
    // chain_fits
    lemma_sub_mask(cm, o);
    if sub_below(cm, o, 64) {
        assert forall|k: int| 0 <= k < cs.len() implies off.contains(#[trigger] cs[k]) by {
            assert(cs.contains(cs[k]));
            let j = lemma_in_d(cfg, d, c, cs[k]);
            assert(bit(cm, j));
            assert(bit(o, j));
        }
    }
    if chain_fits(cc, off) {
        assert forall|j: nat| j < 64 implies (#[trigger] bit(cm, j) ==> bit(o, j)) by {
            if bit(cm, j) {
                let k = choose|k: int| 0 <= k < cs.len() && cs[k] == d[j as int];
                assert(off.contains(cs[k]));
            }
        }
    }
    // no_sha1
    lemma_zero_mask(sm);
    if sm == 0 {
        assert forall|k: int| 0 <= k < cs.len() implies !is_sha1(#[trigger] cs[k]) by {
            assert(cs.contains(cs[k]));
            let j = lemma_in_d(cfg, d, c, cs[k]);
            assert(!bit(sm, j));
        }
    }
    if no_sha1(cc) {
        assert forall|j: nat| j < 64 implies !#[trigger] bit(sm, j) by {
            if bit(sm, j) {
                let k = choose|k: int| 0 <= k < cs.len() && cs[k] == d[j as int];
                assert(!is_sha1(cs[k]));
            }
        }
    }
    // sha1_ok
    lemma_sub_mask(sm, o);
    if sub_below(sm, o, 64) {
        assert forall|k: int| 0 <= k < cs.len() && is_sha1(#[trigger] cs[k]) implies off.contains(cs[k]) by {
            assert(cs.contains(cs[k]));
            let j = lemma_in_d(cfg, d, c, cs[k]);
            assert(bit(sm, j));
            assert(bit(o, j));
        }
    }
    if sha1_ok(cc, off) {
        assert forall|j: nat| j < 64 implies (#[trigger] bit(sm, j) ==> bit(o, j)) by {
            if bit(sm, j) {
                let k = choose|k: int| 0 <= k < cs.len() && cs[k] == d[j as int];
                assert(is_sha1(cs[k]));
            }
        }
    }
}

/// `chain_ok(ch, cfg[i], pass)` in O(1).
fn chain_ok_x(cfg: &ServerConfig, i: usize, pass: u8, sa: u64, o: u64, Ghost(ch): Ghost<SpecClientHello>) -> (r: bool)
    requires
        cfg.wf(),
        i < cfg@.len(),
        forall|k: nat| k < cfg.d().len() ==> #[trigger] bit(sa, k) == ch.sig_algs.contains(cfg.d()[k as int]),
        forall|k: nat| k < cfg.d().len() ==> #[trigger] bit(o, k) == cert_offered(ch).contains(cfg.d()[k as int]),
    ensures
        r == chain_ok(ch, cfg@[i as int], pass),
{
    let (cm, sm, kb) = cfg.chain_masks(i);
    proof {
        cfg.lemma_caps();
        lemma_chain_ok_masks(cfg@, cfg.d(), ch, i as int, cm, sm, kb, sa, o);
    }
    if sa & kb == 0 {
        return false;
    }
    if pass == 0 {
        cm & !o == 0 && sm == 0
    } else if pass == 1 {
        cm & !o == 0
    } else if pass == 2 {
        sm == 0
    } else {
        sm & !o == 0
    }
}

/// One pass of `rfc_select_chain` over the masks: at most `MAX_CHAINS` chains.
fn scan_m(cfg: &ServerConfig, pass: u8, sa: u64, o: u64, Ghost(ch): Ghost<SpecClientHello>) -> (r: Option<usize>)
    requires
        cfg.wf(),
        forall|k: nat| k < cfg.d().len() ==> #[trigger] bit(sa, k) == ch.sig_algs.contains(cfg.d()[k as int]),
        forall|k: nat| k < cfg.d().len() ==> #[trigger] bit(o, k) == cert_offered(ch).contains(cfg.d()[k as int]),
    ensures
        match r {
            Some(x) => scan_chain(cfg@, ch, pass, 0) == Some(x as nat),
            None => scan_chain(cfg@, ch, pass, 0) is None,
        },
{
    hide(chain_ok);
    let n = cfg.len();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            n == cfg@.len(),
            cfg.wf(),
            forall|k: nat| k < cfg.d().len() ==> #[trigger] bit(sa, k) == ch.sig_algs.contains(cfg.d()[k as int]),
            forall|k: nat| k < cfg.d().len() ==> #[trigger] bit(o, k) == cert_offered(ch).contains(cfg.d()[k as int]),
            scan_chain(cfg@, ch, pass, 0) == scan_chain(cfg@, ch, pass, i as nat),
        decreases n - i,
    {
        if chain_ok_x(cfg, i, pass, sa, o, Ghost(ch)) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// `rfc_select_chain` over the masks: four passes.
fn select_chain_m(cfg: &ServerConfig, sa: u64, o: u64, Ghost(ch): Ghost<SpecClientHello>) -> (r: Option<usize>)
    requires
        cfg.wf(),
        forall|k: nat| k < cfg.d().len() ==> #[trigger] bit(sa, k) == ch.sig_algs.contains(cfg.d()[k as int]),
        forall|k: nat| k < cfg.d().len() ==> #[trigger] bit(o, k) == cert_offered(ch).contains(cfg.d()[k as int]),
    ensures
        match r {
            Some(x) => rfc_select_chain(cfg@, ch) == Some(x as nat) && x < cfg@.len(),
            None => rfc_select_chain(cfg@, ch) is None,
        },
{
    proof {
        lemma_scan_chain(cfg@, ch, 0, 0);
        lemma_scan_chain(cfg@, ch, 1, 0);
        lemma_scan_chain(cfg@, ch, 2, 0);
        lemma_scan_chain(cfg@, ch, 3, 0);
    }
    match scan_m(cfg, 0, sa, o, Ghost(ch)) {
        Some(i) => Some(i),
        None => match scan_m(cfg, 1, sa, o, Ghost(ch)) {
            Some(i) => Some(i),
            None => match scan_m(cfg, 2, sa, o, Ghost(ch)) {
                Some(i) => Some(i),
                None => scan_m(cfg, 3, sa, o, Ghost(ch)),
            },
        },
    }
}

proof fn lemma_offered_all(ch: SpecClientHello, d: Seq<u16>, sa: u64, sc_some: bool, sc: u64)
    requires
        forall|i: nat| i < d.len() ==> #[trigger] bit(sa, i) == ch.sig_algs.contains(d[i as int]),
        sc_some == ch.sig_algs_cert is Some,
        forall|i: nat| i < d.len() ==> #[trigger] bit(sc, i) == (ch.sig_algs_cert matches Some(c) && c.contains(
            d[i as int],
        )),
    ensures
        forall|k: nat| k < d.len() ==> #[trigger] bit(offered_mask(sa, sc_some, sc), k) == cert_offered(ch).contains(
            d[k as int],
        ),
{
    assert forall|k: nat| k < d.len() implies #[trigger] bit(offered_mask(sa, sc_some, sc), k)
        == cert_offered(ch).contains(d[k as int]) by {
        lemma_offered(ch, d, sa, sc_some, sc, k);
    }
}

/// The key-share half of `rfc_negotiate` once a chain is chosen, from the summaries.
proof fn lemma_share_sums(ch: SpecClientHello, cnt: usize, sec: Option<usize>)
    requires
        match ch.key_shares {
            Some(ks) => cnt as nat == ks.len() && match sec {
                Some(i) => scan_share(ks, 0) == Some(i as nat),
                None => scan_share(ks, 0) is None,
            },
            None => cnt == 0 && sec is None,
        },
    ensures
        (ch.key_shares matches Some(ks) && ks.len() == 1 && ks[0].group == SECP256R1) == (cnt == 1 && sec == Some(
            0usize,
        )),
        match ch.key_shares {
            Some(ks) => scan_share(ks, 0) == (match sec { Some(i) => Some(i as nat), None => None }),
            None => sec is None,
        },
{
    if let Some(ks) = ch.key_shares {
        lemma_scan_share(ks, 0);
        if ks.len() >= 1 {
            lemma_scan_share(ks, 1);
        }
    }
}

/// `rfc_negotiate` from the parser's summaries.
pub fn negotiate_ch(
    cfg: &ServerConfig,
    after_hrr: bool,
    aes: bool,
    h3: bool,
    p256: bool,
    sa: u64,
    sc_some: bool,
    sc: u64,
    cnt: usize,
    sec: Option<usize>,
    Ghost(ch): Ghost<SpecClientHello>,
) -> (r: Result<Choice, u64>)
    requires
        cfg.wf(),
        sums_ok(ch, cfg.d(), aes, h3, p256, sa, sc_some, sc, cnt, sec),
    ensures
        r == rfc_negotiate(ch, cfg@, after_hrr),
        r matches Err(e) ==> allowed_negotiate_err(ch, cfg@, after_hrr, e),
{
    hide(rfc_select_chain);
    hide(scan_share);
    hide(cert_offered);
    if !aes {
        return Err(ALERT_HANDSHAKE_FAILURE);
    }
    if !h3 {
        return Err(ALERT_NO_APPLICATION_PROTOCOL);
    }
    let o = if sc_some { sc } else { sa };
    proof {
        lemma_offered_all(ch, cfg.d(), sa, sc_some, sc);
        lemma_share_sums(ch, cnt, sec);
        assert(o == offered_mask(sa, sc_some, sc));
    }
    let i = match select_chain_m(cfg, sa, o, Ghost(ch)) {
        Some(i) => i,
        None => return Err(ALERT_HANDSHAKE_FAILURE),
    };
    let scheme = cfg.key_scheme_at(i);
    assert(rfc_select_chain(cfg@, ch) == Some(i as nat));
    assert(ch.cipher_suites.contains(TLS_AES_128_GCM_SHA256));
    assert(ch.alpn matches Some(a) && a.contains(H3_ALPN@));
    if after_hrr {
        if p256 && cnt == 1 && sec == Some(0usize) {
            assert(offers_p256(ch));
            assert(ch.key_shares matches Some(ks) && ks.len() == 1 && ks[0].group == SECP256R1);
            return Ok(Choice::Proceed { chain: i, scheme, share: 0 });
        }
        return Err(ALERT_ILLEGAL_PARAMETER);
    }
    match sec {
        Some(j) => {
            if !p256 {
                return Err(ALERT_HANDSHAKE_FAILURE);
            }
            Ok(Choice::Proceed { chain: i, scheme, share: j })
        },
        None => {
            if !p256 {
                return Err(ALERT_HANDSHAKE_FAILURE);
            }
            Ok(Choice::Retry)
        },
    }
}

// ---- The budget forms (T17 template): twins of the negotiation loops, one unit per chain tried.

/// `scan_m` on the budget: one unit per chain tried.: at most `MAX_CHAINS` chains.
fn scan_m_b(
    cfg: &ServerConfig,
    pass: u8,
    sa: u64,
    o: u64,
    Ghost(ch): Ghost<SpecClientHello>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: Option<usize>)
    requires
        cfg.wf(),
        old(b).n() >= MAX_CHAINS,
        forall|k: nat| k < cfg.d().len() ==> #[trigger] bit(sa, k) == ch.sig_algs.contains(cfg.d()[k as int]),
        forall|k: nat| k < cfg.d().len() ==> #[trigger] bit(o, k) == cert_offered(ch).contains(cfg.d()[k as int]),
    ensures
        match r {
            Some(x) => scan_chain(cfg@, ch, pass, 0) == Some(x as nat),
            None => scan_chain(cfg@, ch, pass, 0) is None,
        },
        old(b).n() - final(b).n() <= MAX_CHAINS,
{
    hide(chain_ok);
    proof {
        cfg.lemma_caps();
    }
    let n = cfg.len();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            n == cfg@.len(),
            cfg.wf(),
            forall|k: nat| k < cfg.d().len() ==> #[trigger] bit(sa, k) == ch.sig_algs.contains(cfg.d()[k as int]),
            forall|k: nat| k < cfg.d().len() ==> #[trigger] bit(o, k) == cert_offered(ch).contains(cfg.d()[k as int]),
            scan_chain(cfg@, ch, pass, 0) == scan_chain(cfg@, ch, pass, i as nat),
            n <= MAX_CHAINS,
            old(b).n() >= MAX_CHAINS,
            old(b).n() - b.n() == i,
        decreases n - i,
    {
        tick(Tracked(b), 1);
        if chain_ok_x(cfg, i, pass, sa, o, Ghost(ch)) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// `select_chain_m` on the budget.
fn select_chain_m_b(
    cfg: &ServerConfig,
    sa: u64,
    o: u64,
    Ghost(ch): Ghost<SpecClientHello>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: Option<usize>)
    requires
        cfg.wf(),
        old(b).n() >= 4 * MAX_CHAINS,
        forall|k: nat| k < cfg.d().len() ==> #[trigger] bit(sa, k) == ch.sig_algs.contains(cfg.d()[k as int]),
        forall|k: nat| k < cfg.d().len() ==> #[trigger] bit(o, k) == cert_offered(ch).contains(cfg.d()[k as int]),
    ensures
        match r {
            Some(x) => rfc_select_chain(cfg@, ch) == Some(x as nat) && x < cfg@.len(),
            None => rfc_select_chain(cfg@, ch) is None,
        },
        old(b).n() - final(b).n() <= 4 * MAX_CHAINS,
{
    proof {
        lemma_scan_chain(cfg@, ch, 0, 0);
        lemma_scan_chain(cfg@, ch, 1, 0);
        lemma_scan_chain(cfg@, ch, 2, 0);
        lemma_scan_chain(cfg@, ch, 3, 0);
    }
    match scan_m_b(cfg, 0, sa, o, Ghost(ch), Tracked(b)) {
        Some(i) => Some(i),
        None => match scan_m_b(cfg, 1, sa, o, Ghost(ch), Tracked(b)) {
            Some(i) => Some(i),
            None => match scan_m_b(cfg, 2, sa, o, Ghost(ch), Tracked(b)) {
                Some(i) => Some(i),
                None => scan_m_b(cfg, 3, sa, o, Ghost(ch), Tracked(b)),
            },
        },
    }
}

/// `negotiate_ch` on the budget: `4 · MAX_CHAINS` units at most (9b5's `c·(MAX_CHAINS + 1)`).
pub fn negotiate_ch_b(
    cfg: &ServerConfig,
    after_hrr: bool,
    aes: bool,
    h3: bool,
    p256: bool,
    sa: u64,
    sc_some: bool,
    sc: u64,
    cnt: usize,
    sec: Option<usize>,
    Ghost(ch): Ghost<SpecClientHello>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: Result<Choice, u64>)
    requires
        cfg.wf(),
        old(b).n() >= 4 * MAX_CHAINS,
        sums_ok(ch, cfg.d(), aes, h3, p256, sa, sc_some, sc, cnt, sec),
    ensures
        r == rfc_negotiate(ch, cfg@, after_hrr),
        r matches Err(e) ==> allowed_negotiate_err(ch, cfg@, after_hrr, e),
        old(b).n() - final(b).n() <= 4 * MAX_CHAINS,
{
    hide(rfc_select_chain);
    hide(scan_share);
    hide(cert_offered);
    if !aes {
        return Err(ALERT_HANDSHAKE_FAILURE);
    }
    if !h3 {
        return Err(ALERT_NO_APPLICATION_PROTOCOL);
    }
    let o = if sc_some { sc } else { sa };
    proof {
        lemma_offered_all(ch, cfg.d(), sa, sc_some, sc);
        lemma_share_sums(ch, cnt, sec);
        assert(o == offered_mask(sa, sc_some, sc));
    }
    let i = match select_chain_m_b(cfg, sa, o, Ghost(ch), Tracked(b)) {
        Some(i) => i,
        None => return Err(ALERT_HANDSHAKE_FAILURE),
    };
    let scheme = cfg.key_scheme_at(i);
    assert(rfc_select_chain(cfg@, ch) == Some(i as nat));
    assert(ch.cipher_suites.contains(TLS_AES_128_GCM_SHA256));
    assert(ch.alpn matches Some(a) && a.contains(H3_ALPN@));
    if after_hrr {
        if p256 && cnt == 1 && sec == Some(0usize) {
            assert(offers_p256(ch));
            assert(ch.key_shares matches Some(ks) && ks.len() == 1 && ks[0].group == SECP256R1);
            return Ok(Choice::Proceed { chain: i, scheme, share: 0 });
        }
        return Err(ALERT_ILLEGAL_PARAMETER);
    }
    match sec {
        Some(j) => {
            if !p256 {
                return Err(ALERT_HANDSHAKE_FAILURE);
            }
            Ok(Choice::Proceed { chain: i, scheme, share: j })
        },
        None => {
            if !p256 {
                return Err(ALERT_HANDSHAKE_FAILURE);
            }
            Ok(Choice::Retry)
        },
    }
}

} // verus!
