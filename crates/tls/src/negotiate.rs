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
#[cfg(verus_keep_ghost)]
use crate::ext::{lemma_ext_list_two, rfc_ext_list, spec_ext_bytes, spec_find};
#[allow(unused_imports)]
use crate::ext::SpecExt;
#[cfg(verus_keep_ghost)]
use crate::handshake::spec_hs_bytes;
#[cfg(verus_keep_ghost)]
use crate::pl::{lemma_be_roundtrip, spec_be_bytes, spec_vec_bytes};
#[cfg(verus_keep_ghost)]
use crate::server_msgs::*;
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
/// 2. (the fallback) every SHA-1 scheme in it is offered.
pub open spec fn chain_ok(ch: SpecClientHello, c: SpecCertChain, pass: u8) -> bool {
    key_usable(ch, c) && if pass == 0 {
        chain_fits(c, cert_offered(ch)) && no_sha1(c)
    } else if pass == 1 {
        chain_fits(c, cert_offered(ch))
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
            None => scan_chain(cfg, ch, 2, 0),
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
}

/// The extension block of a ServerHello, a HelloRetryRequest and an EncryptedExtensions of ours.
pub open spec fn sh_ext_block(g: u16, kx: Seq<u8>) -> Seq<u8> {
    spec_sh_key_share_bytes(g, kx) + spec_sh_versions_bytes()
}

pub open spec fn hrr_ext_block(g: u16) -> Seq<u8> {
    spec_ext_bytes(EXT_KEY_SHARE, spec_be_bytes(g as nat, 2)) + spec_sh_versions_bytes()
}

pub open spec fn ee_ext_block(tp: Seq<u8>) -> Seq<u8> {
    spec_ext_bytes(EXT_ALPN, spec_vec_bytes(0xffff, spec_vec_bytes(255, H3_ALPN@))) + spec_ext_bytes(
        EXT_QUIC_TRANSPORT_PARAMETERS,
        tp,
    )
}

/// Every extension of the block `b` has the type of one in `x`.
pub open spec fn solicited(b: Seq<u8>, x: Seq<SpecExt>) -> bool {
    rfc_ext_list(b) matches Some(l) && forall|i: int| 0 <= i < l.len() ==> spec_find(x, (#[trigger] l[i]).ty) is Some
}

/// `theorem_no_unsolicited`'s ServerHello (split from it for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_sh_solicited(x: Seq<SpecExt>)
    requires
        spec_find(x, EXT_KEY_SHARE) is Some,
        spec_find(x, EXT_SUPPORTED_VERSIONS) is Some,
    ensures
        forall|random: Seq<u8>, sid: Seq<u8>, g: u16, kx: Seq<u8>| kx.len() <= 1024 ==> {
            &&& #[trigger] spec_server_hello_bytes(random, sid, g, kx) == spec_hs_bytes(
                HT_SERVER_HELLO,
                spec_hello_body_bytes(random, sid, sh_ext_block(g, kx)),
            )
            &&& solicited(sh_ext_block(g, kx), x)
        },
{
    let v = SpecExt { ty: EXT_SUPPORTED_VERSIONS, data: spec_be_bytes(TLS13 as nat, 2) };
    lemma_be_roundtrip(TLS13 as nat, 2, Seq::empty());
    assert forall|random: Seq<u8>, sid: Seq<u8>, g: u16, kx: Seq<u8>| kx.len() <= 1024 implies {
        &&& #[trigger] spec_server_hello_bytes(random, sid, g, kx) == spec_hs_bytes(
            HT_SERVER_HELLO,
            spec_hello_body_bytes(random, sid, sh_ext_block(g, kx)),
        )
        &&& solicited(sh_ext_block(g, kx), x)
    } by {
        lemma_be_roundtrip(g as nat, 2, Seq::empty());
        lemma_be_roundtrip(kx.len(), 2, Seq::empty());
        lemma_ext_list_two(
            SpecExt { ty: EXT_KEY_SHARE, data: spec_be_bytes(g as nat, 2) + spec_vec_bytes(0xffff, kx) },
            v,
        );
    }
}

/// `theorem_no_unsolicited`'s HelloRetryRequest.
#[verifier::spinoff_prover]
proof fn lemma_hrr_solicited(x: Seq<SpecExt>)
    requires
        spec_find(x, EXT_KEY_SHARE) is Some,
        spec_find(x, EXT_SUPPORTED_VERSIONS) is Some,
    ensures
        forall|sid: Seq<u8>, g: u16| {
            &&& #[trigger] spec_hello_retry_request_bytes(sid, g) == spec_hs_bytes(
                HT_SERVER_HELLO,
                spec_hello_body_bytes(HRR_RANDOM@, sid, hrr_ext_block(g)),
            )
            &&& solicited(hrr_ext_block(g), x)
        },
{
    let v = SpecExt { ty: EXT_SUPPORTED_VERSIONS, data: spec_be_bytes(TLS13 as nat, 2) };
    lemma_be_roundtrip(TLS13 as nat, 2, Seq::empty());
    assert forall|sid: Seq<u8>, g: u16| {
        &&& #[trigger] spec_hello_retry_request_bytes(sid, g) == spec_hs_bytes(
            HT_SERVER_HELLO,
            spec_hello_body_bytes(HRR_RANDOM@, sid, hrr_ext_block(g)),
        )
        &&& solicited(hrr_ext_block(g), x)
    } by {
        lemma_be_roundtrip(g as nat, 2, Seq::empty());
        lemma_ext_list_two(SpecExt { ty: EXT_KEY_SHARE, data: spec_be_bytes(g as nat, 2) }, v);
    }
}

/// `theorem_no_unsolicited`'s EncryptedExtensions.
#[verifier::spinoff_prover]
proof fn lemma_ee_solicited(x: Seq<SpecExt>)
    requires
        spec_find(x, EXT_ALPN) is Some,
        spec_find(x, EXT_QUIC_TRANSPORT_PARAMETERS) is Some,
    ensures
        forall|tp: Seq<u8>| tp.len() <= 0xffff ==> {
            &&& #[trigger] spec_encrypted_extensions_bytes(tp) == spec_hs_bytes(
                HT_ENCRYPTED_EXTENSIONS,
                spec_vec_bytes(0xffff, ee_ext_block(tp)),
            )
            &&& solicited(ee_ext_block(tp), x)
        },
{
    let a = SpecExt { ty: EXT_ALPN, data: spec_vec_bytes(0xffff, spec_vec_bytes(255, H3_ALPN@)) };
    lemma_be_roundtrip(H3_ALPN@.len(), 1, Seq::empty());
    lemma_be_roundtrip(spec_vec_bytes(255, H3_ALPN@).len(), 2, Seq::empty());
    assert forall|tp: Seq<u8>| tp.len() <= 0xffff implies {
        &&& #[trigger] spec_encrypted_extensions_bytes(tp) == spec_hs_bytes(
            HT_ENCRYPTED_EXTENSIONS,
            spec_vec_bytes(0xffff, ee_ext_block(tp)),
        )
        &&& solicited(ee_ext_block(tp), x)
    } by {
        lemma_ext_list_two(a, SpecExt { ty: EXT_QUIC_TRANSPORT_PARAMETERS, data: tp });
    }
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2
//# Implementations MUST NOT send extension responses if the remote
//# endpoint did not send the corresponding extension requests, with the
//# exception of the "cookie" extension in the HelloRetryRequest.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.4
//# As
//# with the ServerHello, a HelloRetryRequest MUST NOT contain any
//# extensions that were not first offered by the client in its
//# ClientHello, with the exception of optionally the "cookie" (see
//# Section 4.2.2) extension.
/// Negotiation succeeds only on a ClientHello with a key_share extension (4a's §9.2
/// supported_groups ⇔ key_share check), an ALPN one offering `h3` (step 2), a quic_transport_parameters and a
/// supported_versions one offering TLS 1.3: the four types our ServerHello (`spec_server_hello_bytes`),
/// HelloRetryRequest (`spec_hello_retry_request_bytes`) and EncryptedExtensions (`spec_encrypted_extensions_bytes`)
/// carry, so each answers one the client sent (§4.2). Our CertificateEntry extensions are empty.
pub proof fn theorem_no_unsolicited(body: Seq<u8>, cfg: Seq<SpecCertChain>, h: bool)
    requires
        rfc_client_hello(body) is Ok,
        rfc_negotiate(rfc_client_hello(body)->Ok_0, cfg, h) is Ok,
    ensures
        rfc_client_hello(body)->Ok_0.key_shares is Some,
        rfc_client_hello(body)->Ok_0.versions.contains(TLS13),
        rfc_client_hello(body)->Ok_0.alpn matches Some(a) && a.contains(H3_ALPN@),
        rfc_ch_fields(body) matches Some(f) && {
            let x = rfc_ch_exts(f);
            &&& spec_find(x, EXT_KEY_SHARE) is Some
            &&& spec_find(x, EXT_SUPPORTED_VERSIONS) is Some
            &&& spec_find(x, EXT_ALPN) is Some
            &&& spec_find(x, EXT_QUIC_TRANSPORT_PARAMETERS) is Some
            // The messages that carry extensions, whatever their contents: every extension in their block is one of `x`.
            &&& forall|random: Seq<u8>, sid: Seq<u8>, g: u16, kx: Seq<u8>| kx.len() <= 1024 ==> {
                &&& #[trigger] spec_server_hello_bytes(random, sid, g, kx) == spec_hs_bytes(
                    HT_SERVER_HELLO,
                    spec_hello_body_bytes(random, sid, sh_ext_block(g, kx)),
                )
                &&& solicited(sh_ext_block(g, kx), x)
            }
            &&& forall|sid: Seq<u8>, g: u16| {
                &&& #[trigger] spec_hello_retry_request_bytes(sid, g) == spec_hs_bytes(
                    HT_SERVER_HELLO,
                    spec_hello_body_bytes(HRR_RANDOM@, sid, hrr_ext_block(g)),
                )
                &&& solicited(hrr_ext_block(g), x)
            }
            &&& forall|tp: Seq<u8>| tp.len() <= 0xffff ==> {
                &&& #[trigger] spec_encrypted_extensions_bytes(tp) == spec_hs_bytes(
                    HT_ENCRYPTED_EXTENSIONS,
                    spec_vec_bytes(0xffff, ee_ext_block(tp)),
                )
                &&& solicited(ee_ext_block(tp), x)
            }
        },
{
    let ch = rfc_client_hello(body)->Ok_0;
    assert(ch.groups is Some);
    let x = rfc_ch_exts(rfc_ch_fields(body)->0);
    lemma_sh_solicited(x);
    lemma_hrr_solicited(x);
    lemma_ee_solicited(x);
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
                None => return Err(ALERT_HANDSHAKE_FAILURE),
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

/// `rfc_select_chain` over the masks: three passes.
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
    }
    match scan_m(cfg, 0, sa, o, Ghost(ch)) {
        Some(i) => Some(i),
        None => match scan_m(cfg, 1, sa, o, Ghost(ch)) {
            Some(i) => Some(i),
            None => scan_m(cfg, 2, sa, o, Ghost(ch)),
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
        old(b).n() >= 3 * MAX_CHAINS,
        forall|k: nat| k < cfg.d().len() ==> #[trigger] bit(sa, k) == ch.sig_algs.contains(cfg.d()[k as int]),
        forall|k: nat| k < cfg.d().len() ==> #[trigger] bit(o, k) == cert_offered(ch).contains(cfg.d()[k as int]),
    ensures
        match r {
            Some(x) => rfc_select_chain(cfg@, ch) == Some(x as nat) && x < cfg@.len(),
            None => rfc_select_chain(cfg@, ch) is None,
        },
        old(b).n() - final(b).n() <= 3 * MAX_CHAINS,
{
    proof {
        lemma_scan_chain(cfg@, ch, 0, 0);
        lemma_scan_chain(cfg@, ch, 1, 0);
        lemma_scan_chain(cfg@, ch, 2, 0);
    }
    match scan_m_b(cfg, 0, sa, o, Ghost(ch), Tracked(b)) {
        Some(i) => Some(i),
        None => match scan_m_b(cfg, 1, sa, o, Ghost(ch), Tracked(b)) {
            Some(i) => Some(i),
            None => scan_m_b(cfg, 2, sa, o, Ghost(ch), Tracked(b)),
        },
    }
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.4
//# Servers MUST ensure that they negotiate the same cipher suite when
//# receiving a conformant updated ClientHello (if the server selects the
//# cipher suite as the first step in the negotiation, then this will
//# happen automatically).
//= https://www.rfc-editor.org/rfc/rfc9001#section-5.3
//# A cipher suite MUST NOT be negotiated unless a header protection
//# scheme is defined for the cipher suite.
//= https://www.rfc-editor.org/rfc/rfc9001#section-5.3
//# An endpoint MUST NOT reject a ClientHello that offers a cipher suite
//# that it does not support, or it would be impossible to deploy a new
//# cipher suite.
/// `negotiate_ch` on the budget: `3 · MAX_CHAINS` units at most (9b5's `c·(MAX_CHAINS + 1)`).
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
        old(b).n() >= 3 * MAX_CHAINS,
        sums_ok(ch, cfg.d(), aes, h3, p256, sa, sc_some, sc, cnt, sec),
    ensures
        r == rfc_negotiate(ch, cfg@, after_hrr),
        r matches Err(e) ==> allowed_negotiate_err(ch, cfg@, after_hrr, e),
        old(b).n() - final(b).n() <= 3 * MAX_CHAINS,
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

// Duvet exceptions: the MUSTs of RFC 8446 that bind a client, a middlebox or IANA, or that name an optional feature this
// server declines (docs/requirements.md, "Declined").
//= https://www.rfc-editor.org/rfc/rfc8446#appendix-D.1
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# If the version chosen by the server is not supported by the client (or is not acceptable), the client MUST abort
//# the handshake with a "protocol_version" alert.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.2
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# When a client first connects to a server, it is REQUIRED to send the ClientHello as its first TLS message.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.2
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# In TLS 1.3, the client indicates its version preferences in the "supported_versions" extension (Section 4.2.1)
//# and the legacy_version field MUST be set to 0x0303, which is the version number for TLS 1.2.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.2
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# In compatibility mode (see Appendix D.4), this field MUST be non-empty, so a client not offering a pre-TLS 1.3
//# session MUST generate a new 32-byte value.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.2
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# Otherwise, it MUST be set as a zero-length vector (i.e., a zero-valued single byte length field).
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.3
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A client which receives a legacy_session_id_echo field that does not match what it sent in the ClientHello MUST
//# abort the handshake with an "illegal_parameter" alert.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.3
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A client which receives a cipher suite that was not offered MUST abort the handshake with an "illegal_parameter"
//# alert.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.3
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# TLS 1.3 clients receiving a ServerHello indicating TLS 1.2 or below MUST check that the last 8 bytes are not
//# equal to either of these values.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.3
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# If a match is found, the client MUST abort the handshake with an "illegal_parameter" alert.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.4
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# Upon receipt of a HelloRetryRequest, the client MUST check the legacy_version, legacy_session_id_echo,
//# cipher_suite, and legacy_compression_method as specified in Section 4.1.3 and then process the extensions,
//# starting with determining the version using "supported_versions". Clients MUST abort the handshake with an
//# "illegal_parameter" alert if the HelloRetryRequest would not result in any change in the ClientHello. If a
//# client receives a second HelloRetryRequest in the same connection (i.e., where the ClientHello was itself in
//# response to a HelloRetryRequest), it MUST abort the handshake with an "unexpected_message" alert. Otherwise, the
//# client MUST process all extensions in the HelloRetryRequest and send a second updated ClientHello.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.4
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# A client which receives a cipher suite that was not offered MUST abort the handshake.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.4
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# Upon receiving the ServerHello, clients MUST check that the cipher suite supplied in the ServerHello is the same
//# as that in the HelloRetryRequest and otherwise abort the handshake with an "illegal_parameter" alert.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.1
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# Implementations of this specification MUST send this extension in the ClientHello containing all versions of TLS
//# which they are prepared to negotiate (for this specification, that means minimally 0x0304, but if previous
//# versions of TLS are allowed to be negotiated, they MUST be present as well).
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.1
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# Clients MUST check for this extension prior to processing the rest of the ServerHello (although they will have
//# to parse the ServerHello in order to read the extension). If this extension is present, clients MUST ignore the
//# ServerHello.legacy_version value and MUST use only the "supported_versions" extension to determine the selected
//# version. If the "supported_versions" extension in the ServerHello contains a version not offered by the client
//# or contains a version prior to TLS 1.3, the client MUST abort the handshake with an "illegal_parameter" alert.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.3
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# Clients offering these values MUST list them as the lowest priority (listed after all other algorithms in
//# SignatureSchemeList).
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.7
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# Clients MUST NOT act upon any information found in "supported_groups" prior to successful completion of the
//# handshake but MAY use the information learned from a successfully completed handshake to change what groups they
//# use in their "key_share" extension in subsequent connections.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.8
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# Each KeyShareEntry value MUST correspond to a group offered in the "supported_groups" extension and MUST appear
//# in the same order.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.8
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# Clients MUST NOT offer multiple KeyShareEntry values for the same group.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.8
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# Upon receipt of this extension in a HelloRetryRequest, the client MUST verify that (1) the selected_group field
//# corresponds to a group which was provided in the "supported_groups" extension in the original ClientHello and
//# (2) the selected_group field does not correspond to a group which was provided in the "key_share" extension in
//# the original ClientHello. If either of these checks fails, then the client MUST abort the handshake with an
//# "illegal_parameter" alert. Otherwise, when sending the new ClientHello, the client MUST replace the original
//# "key_share" extension with one containing only a new KeyShareEntry for the group indicated in the selected_group
//# field of the triggering HelloRetryRequest.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.8
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# If using (EC)DHE key establishment and a HelloRetryRequest containing a "key_share" extension was received by
//# the client, the client MUST verify that the selected NamedGroup in the ServerHello is the same as that in the
//# HelloRetryRequest. If this check fails, the client MUST abort the handshake with an "illegal_parameter" alert.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.3.2
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# Clients MUST ignore unrecognized extensions.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2.4
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# If the server supplies an empty Certificate message, the client MUST abort the handshake with a "decode_error"
//# alert.
//= https://www.rfc-editor.org/rfc/rfc8446#section-9.3
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# - A client sending a ClientHello MUST support all parameters advertised in it.
//= https://www.rfc-editor.org/rfc/rfc8446#section-9.3
//= type=exception
//= reason=Client-only: this endpoint is a server.
//# In TLS 1.3, a client receiving a CertificateRequest or NewSessionTicket MUST also ignore all unrecognized
//# extensions.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.8
//= type=exception
//= reason=Client-only: it is about the list of shares in a ClientHello. The server sends one share, of the ephemeral scalar drawn for this handshake.
//# The key_exchange values for each KeyShareEntry MUST be generated independently.
//= https://www.rfc-editor.org/rfc/rfc8446#appendix-D.3
//= type=exception
//= reason=Client-only, and 0-RTT is declined: this server never accepts early data.
//# A client that attempts to send 0-RTT data MUST fail a connection if it receives a ServerHello with TLS 1.2 or
//# older.
//= https://www.rfc-editor.org/rfc/rfc8446#appendix-E.5
//= type=exception
//= reason=Client-only, and 0-RTT is declined: this server never accepts early data.
//# Because clients do not know the exact details of server behavior, they MUST NOT send messages in early data
//# which are not safe to have replayed and which they would not be willing to retry across multiple 1-RTT
//# connections.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.10
//= type=exception
//= reason=Client-only, and 0-RTT is declined: this server never accepts early data.
//# If the client opts to do so, it MUST supply both the "pre_shared_key" and "early_data" extensions.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.10
//= type=exception
//= reason=Client-only, and 0-RTT is declined: this server never accepts early data.
//# The PSK used to encrypt the early data MUST be the first PSK listed in the client's "pre_shared_key" extension.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.10
//= type=exception
//= reason=Client-only, and 0-RTT is declined: this server never accepts early data.
//# A client MUST NOT include the "early_data" extension in its followup ClientHello.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.10
//= type=exception
//= reason=Client-only, and 0-RTT is declined: this server never accepts early data.
//# A TLS implementation MUST NOT automatically resend early data unless the negotiated connection selects the same
//# ALPN protocol.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.5
//= type=exception
//= reason=Client-only, and 0-RTT is declined: this server never accepts early data.
//# If the server sent an "early_data" extension in EncryptedExtensions, the client MUST send an EndOfEarlyData
//# message after receiving the server Finished. If the server does not send an "early_data" extension in
//# EncryptedExtensions, then the client MUST NOT send an EndOfEarlyData message.
//= https://www.rfc-editor.org/rfc/rfc8446#section-8
//= type=exception
//= reason=Client-only, and 0-RTT is declined: this server never accepts early data.
//# Therefore, in normal operation, clients will not know which, if any, of these mechanisms servers actually
//# implement and hence MUST only send early data which they deem safe to be replayed.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.9
//= type=exception
//= reason=Client-only, and PSK and tickets are declined: this server never selects a PSK and sends no NewSessionTicket.
//# In order to use PSKs, clients MUST also send a "psk_key_exchange_modes" extension.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.9
//= type=exception
//= reason=Client-only, and PSK and tickets are declined: this server never selects a PSK and sends no NewSessionTicket.
//# A client MUST provide a "psk_key_exchange_modes" extension if it offers a "pre_shared_key" extension.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.11
//= type=exception
//= reason=Client-only, and PSK and tickets are declined: this server never selects a PSK and sends no NewSessionTicket.
//# Clients MUST verify that the server's selected_identity is within the range supplied by the client, that the
//# server selected a cipher suite indicating a Hash associated with the PSK, and that a server "key_share"
//# extension is present if required by the ClientHello "psk_key_exchange_modes" extension. If these values are not
//# consistent, the client MUST abort the handshake with an "illegal_parameter" alert. If the server supplies an
//# "early_data" extension, the client MUST verify that the server's selected_identity is 0. If any other value is
//# returned, the client MUST abort the handshake with an "illegal_parameter" alert.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.11.1
//= type=exception
//= reason=Client-only, and PSK and tickets are declined: this server never selects a PSK and sends no NewSessionTicket.
//# Clients MUST NOT attempt to use tickets which have ages greater than the "ticket_lifetime" value which was
//# provided with the ticket.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.6.1
//= type=exception
//= reason=Client-only, and PSK and tickets are declined: this server never selects a PSK and sends no NewSessionTicket.
//# Clients MUST only resume if the new SNI value is valid for the server certificate presented in the original
//# session and SHOULD only resume if the SNI value matches the one used in the original session.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.6.1
//= type=exception
//= reason=Client-only, and PSK and tickets are declined: this server never selects a PSK and sends no NewSessionTicket.
//# Clients MUST NOT cache tickets for longer than 7 days, regardless of the ticket_lifetime, and MAY delete tickets
//# earlier based on local policy.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.6.1
//= type=exception
//= reason=Client-only, and PSK and tickets are declined: this server never selects a PSK and sends no NewSessionTicket.
//# Clients MUST ignore unrecognized extensions.
//= https://www.rfc-editor.org/rfc/rfc8446#appendix-D.2
//= type=exception
//= reason=TLS 1.2 and older declined: `rfc_client_hello` step 5 refuses a ClientHello that does not offer 0x0304 (protocol_version), so no earlier version is ever negotiated.
//# If the "supported_versions" extension is not present, the server MUST negotiate the minimum of
//# ClientHello.legacy_version and TLS 1.2.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.2
//= type=exception
//= reason=TLS 1.2 and older declined: `rfc_client_hello` step 5 refuses a ClientHello that does not offer 0x0304 (protocol_version), so no earlier version is ever negotiated.
//# If a server established a TLS connection with a previous version of TLS and receives a TLS 1.3 ClientHello in a
//# renegotiation, it MUST retain the previous protocol version. In particular, it MUST NOT negotiate TLS 1.3.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.2
//= type=exception
//= reason=TLS 1.2 and older declined: `rfc_client_hello` step 5 refuses a ClientHello that does not offer 0x0304 (protocol_version), so no earlier version is ever negotiated.
//# Note that TLS 1.3 servers might receive TLS 1.2 or prior ClientHellos which contain other compression methods
//# and (if negotiating such a prior version) MUST follow the procedures for the appropriate prior version of TLS.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.2
//= type=exception
//= reason=TLS 1.2 and older declined: `rfc_client_hello` step 5 refuses a ClientHello that does not offer 0x0304 (protocol_version), so no earlier version is ever negotiated.
//# If negotiating a version of TLS prior to 1.3, a server MUST check that the message either contains no data after
//# legacy_compression_methods or that it contains a valid extensions block with no data following. If not, then it
//# MUST abort the handshake with a "decode_error" alert.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.1
//= type=exception
//= reason=TLS 1.2 and older declined: `rfc_client_hello` step 5 refuses a ClientHello that does not offer 0x0304 (protocol_version), so no earlier version is ever negotiated.
//# If this extension is not present, servers which are compliant with this specification and which also support TLS
//# 1.2 MUST negotiate TLS 1.2 or prior as specified in [RFC5246], even if ClientHello.legacy_version is 0x0304 or
//# later.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.1
//= type=exception
//= reason=TLS 1.2 and older declined: `rfc_client_hello` step 5 refuses a ClientHello that does not offer 0x0304 (protocol_version), so no earlier version is ever negotiated.
//# A server which negotiates a version of TLS prior to TLS 1.3 MUST set ServerHello.version and MUST NOT send the
//# "supported_versions" extension.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.3
//= type=exception
//= reason=TLS 1.2 and older declined: `rfc_client_hello` step 5 refuses a ClientHello that does not offer 0x0304 (protocol_version), so no earlier version is ever negotiated.
//# TLS 1.3 implementations willing to negotiate TLS 1.2 MUST behave in accordance with the requirements of
//# [RFC5246] when negotiating that version.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.3
//= type=exception
//= reason=TLS 1.2 and older declined: `rfc_client_hello` step 5 refuses a ClientHello that does not offer 0x0304 (protocol_version), so no earlier version is ever negotiated.
//# If TLS 1.2 is negotiated, implementations MUST be prepared to accept a signature that uses any curve that they
//# advertised in the "supported_groups" extension.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.3
//= type=exception
//= reason=TLS 1.2 and older declined: `rfc_client_hello` step 5 refuses a ClientHello that does not offer 0x0304 (protocol_version), so no earlier version is ever negotiated.
//# - Implementations that advertise support for RSASSA-PSS (which is mandatory in TLS 1.3) MUST be prepared to
//# accept a signature using that scheme even when TLS 1.2 is negotiated.
//= https://www.rfc-editor.org/rfc/rfc8446#appendix-E.1
//= type=exception
//= reason=PSK, session tickets and 0-RTT declined (docs/requirements.md): `rfc_negotiate` never selects a PSK, `spec_flight` builds no NewSessionTicket and no early_data, and `Level` has no 0-RTT.
//# Implementations MUST NOT combine external PSKs with certificate-based authentication of either the client or the
//# server unless negotiated by some extension.
//= https://www.rfc-editor.org/rfc/rfc8446#section-2.2
//= type=exception
//= reason=PSK, session tickets and 0-RTT declined (docs/requirements.md): `rfc_negotiate` never selects a PSK, `spec_flight` builds no NewSessionTicket and no early_data, and `Level` has no 0-RTT.
//# When PSKs are provisioned out of band, the PSK identity and the KDF hash algorithm to be used with the PSK MUST
//# also be provisioned.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.1
//= type=exception
//= reason=PSK, session tickets and 0-RTT declined (docs/requirements.md): `rfc_negotiate` never selects a PSK, `spec_flight` builds no NewSessionTicket and no early_data, and `Level` has no 0-RTT.
//# If the server selects a PSK, then it MUST also select a key establishment mode from the set indicated by the
//# client's "psk_key_exchange_modes" extension (at present, PSK alone or with (EC)DHE).
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.9
//= type=exception
//= reason=PSK, session tickets and 0-RTT declined (docs/requirements.md): `rfc_negotiate` never selects a PSK, `spec_flight` builds no NewSessionTicket and no early_data, and `Level` has no 0-RTT.
//# In this mode, the server MUST NOT supply a "key_share" value.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.9
//= type=exception
//= reason=PSK, session tickets and 0-RTT declined (docs/requirements.md): `rfc_negotiate` never selects a PSK, `spec_flight` builds no NewSessionTicket and no early_data, and `Level` has no 0-RTT.
//# In this mode, the client and server MUST supply "key_share" values as described in Section 4.2.8.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.10
//= type=exception
//= reason=PSK, session tickets and 0-RTT declined (docs/requirements.md): `rfc_negotiate` never selects a PSK, `spec_flight` builds no NewSessionTicket and no early_data, and `Level` has no 0-RTT.
//# For PSKs provisioned via NewSessionTicket, a server MUST validate that the ticket age for the selected PSK
//# identity (computed by subtracting ticket_age_add from PskIdentity.obfuscated_ticket_age modulo 2^32) is within a
//# small tolerance of the time since the ticket was issued (see Section 8).
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.10
//= type=exception
//= reason=PSK, session tickets and 0-RTT declined (docs/requirements.md): `rfc_negotiate` never selects a PSK, `spec_flight` builds no NewSessionTicket and no early_data, and `Level` has no 0-RTT.
//# In order to accept early data, the server MUST have accepted a PSK cipher suite and selected the first key
//# offered in the client's "pre_shared_key" extension. In addition, it MUST verify that the following values are
//# the same as those associated with the selected PSK:
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.10
//= type=exception
//= reason=PSK, session tickets and 0-RTT declined (docs/requirements.md): `rfc_negotiate` never selects a PSK, `spec_flight` builds no NewSessionTicket and no early_data, and `Level` has no 0-RTT.
//# If any of these checks fail, the server MUST NOT respond with the extension and must discard all the
//# first-flight data using one of the first two mechanisms listed above (thus falling back to 1-RTT or 2-RTT).
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.10
//= type=exception
//= reason=PSK, session tickets and 0-RTT declined (docs/requirements.md): `rfc_negotiate` never selects a PSK, `spec_flight` builds no NewSessionTicket and no early_data, and `Level` has no 0-RTT.
//# If the server chooses to accept the "early_data" extension, then it MUST comply with the same error-handling
//# requirements specified for all records when processing early data records. Specifically, if the server fails to
//# decrypt a 0-RTT record following an accepted "early_data" extension, it MUST terminate the connection with a
//# "bad_record_mac" alert as per Section 5.2.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.11
//= type=exception
//= reason=PSK, session tickets and 0-RTT declined (docs/requirements.md): `rfc_negotiate` never selects a PSK, `spec_flight` builds no NewSessionTicket and no early_data, and `Level` has no 0-RTT.
//# For identities established externally, an obfuscated_ticket_age of 0 SHOULD be used, and servers MUST ignore the
//# value.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.11
//= type=exception
//= reason=PSK, session tickets and 0-RTT declined (docs/requirements.md): `rfc_negotiate` never selects a PSK, `spec_flight` builds no NewSessionTicket and no early_data, and `Level` has no 0-RTT.
//# For externally established PSKs, the Hash algorithm MUST be set when the PSK is established or default to
//# SHA-256 if no such algorithm is defined. The server MUST ensure that it selects a compatible PSK (if any) and
//# cipher suite.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.11
//= type=exception
//= reason=PSK, session tickets and 0-RTT declined (docs/requirements.md): `rfc_negotiate` never selects a PSK, `spec_flight` builds no NewSessionTicket and no early_data, and `Level` has no 0-RTT.
//# Prior to accepting PSK key establishment, the server MUST validate the corresponding binder value (see Section
//# 4.2.11.2 below). If this value is not present or does not validate, the server MUST abort the handshake.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.11.3
//= type=exception
//= reason=PSK, session tickets and 0-RTT declined (docs/requirements.md): `rfc_negotiate` never selects a PSK, `spec_flight` builds no NewSessionTicket and no early_data, and `Level` has no 0-RTT.
//# In order to avoid deadlocks, when accepting "early_data", servers MUST process the client's ClientHello and then
//# immediately send their flight of messages, rather than waiting for the client's EndOfEarlyData message before
//# sending its ServerHello.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.3.2
//= type=exception
//= reason=PSK, session tickets and 0-RTT declined (docs/requirements.md): `rfc_negotiate` never selects a PSK, `spec_flight` builds no NewSessionTicket and no early_data, and `Level` has no 0-RTT.
//# Servers which are authenticating with a PSK MUST NOT send the CertificateRequest message in the main handshake,
//# though they MAY send it in post-handshake authentication (see Section 4.6.2) provided that the client has sent
//# the "post_handshake_auth" extension (see Section 4.2.6).
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.6.1
//= type=exception
//= reason=PSK, session tickets and 0-RTT declined (docs/requirements.md): `rfc_negotiate` never selects a PSK, `spec_flight` builds no NewSessionTicket and no early_data, and `Level` has no 0-RTT.
//# Any ticket MUST only be resumed with a cipher suite that has the same KDF hash algorithm as that used to
//# establish the original connection.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.6.1
//= type=exception
//= reason=PSK, session tickets and 0-RTT declined (docs/requirements.md): `rfc_negotiate` never selects a PSK, `spec_flight` builds no NewSessionTicket and no early_data, and `Level` has no 0-RTT.
//# On resumption, if reporting an SNI value to the calling application, implementations MUST use the value sent in
//# the resumption ClientHello rather than the value sent in the previous session.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.6.1
//= type=exception
//= reason=PSK, session tickets and 0-RTT declined (docs/requirements.md): `rfc_negotiate` never selects a PSK, `spec_flight` builds no NewSessionTicket and no early_data, and `Level` has no 0-RTT.
//# Servers MUST NOT use any value greater than 604800 seconds (7 days).
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.6.1
//= type=exception
//= reason=PSK, session tickets and 0-RTT declined (docs/requirements.md): `rfc_negotiate` never selects a PSK, `spec_flight` builds no NewSessionTicket and no early_data, and `Level` has no 0-RTT.
//# The server MUST generate a fresh value for each ticket it sends.
//= https://www.rfc-editor.org/rfc/rfc8446#section-8
//= type=exception
//= reason=PSK, session tickets and 0-RTT declined (docs/requirements.md): `rfc_negotiate` never selects a PSK, `spec_flight` builds no NewSessionTicket and no early_data, and `Level` has no 0-RTT.
//# The server MUST ensure that any instance of it (be it a machine, a thread, or any other entity within the
//# relevant serving infrastructure) would accept 0-RTT for the same 0-RTT handshake at most once; this limits the
//# number of replays to the number of server instances in the deployment.
//= https://www.rfc-editor.org/rfc/rfc8446#section-8
//= type=exception
//= reason=PSK, session tickets and 0-RTT declined (docs/requirements.md): `rfc_negotiate` never selects a PSK, `spec_flight` builds no NewSessionTicket and no early_data, and `Level` has no 0-RTT.
//# The second class of attack cannot be prevented at the TLS layer and MUST be dealt with by any application.
//= https://www.rfc-editor.org/rfc/rfc8446#section-8.2
//= type=exception
//= reason=PSK, session tickets and 0-RTT declined (docs/requirements.md): `rfc_negotiate` never selects a PSK, `spec_flight` builds no NewSessionTicket and no early_data, and `Level` has no 0-RTT.
//# Servers MAY also implement data stores with false positives, such as Bloom filters, in which case they MUST
//# respond to apparent replay by rejecting 0-RTT but MUST NOT abort the handshake. The server MUST derive the
//# storage key only from validated sections of the ClientHello.
//= https://www.rfc-editor.org/rfc/rfc8446#section-9.2
//= type=exception
//= reason=PSK, session tickets and 0-RTT declined (docs/requirements.md): `rfc_negotiate` never selects a PSK, `spec_flight` builds no NewSessionTicket and no early_data, and `Level` has no 0-RTT.
//# - "pre_shared_key" is REQUIRED for PSK key agreement.
//= https://www.rfc-editor.org/rfc/rfc8446#section-9.2
//= type=exception
//= reason=PSK, session tickets and 0-RTT declined (docs/requirements.md): `rfc_negotiate` never selects a PSK, `spec_flight` builds no NewSessionTicket and no early_data, and `Level` has no 0-RTT.
//# - "psk_key_exchange_modes" is REQUIRED for PSK key agreement.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.5
//= type=exception
//= reason=Client certificates declined: `spec_flight` sends no CertificateRequest, and `rfc_tls13_server_awaits` expects no Certificate or CertificateVerify, so neither is ever received.
//# This extension, if provided by the server, MUST only be sent in the CertificateRequest message.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.5
//= type=exception
//= reason=Client certificates declined: `spec_flight` sends no CertificateRequest, and `rfc_tls13_server_awaits` expects no Certificate or CertificateVerify, so neither is ever received.
//# If the server has included a non-empty filters list, the client certificate included in the response MUST
//# contain all of the specified extension OIDs that the client recognizes. For each extension OID recognized by the
//# client, all of the specified values MUST be present in the client certificate (but the certificate MAY have
//# other values as well). However, the client MUST ignore and skip any unrecognized certificate extension OIDs.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.5
//= type=exception
//= reason=Client certificates declined: `spec_flight` sends no CertificateRequest, and `rfc_tls13_server_awaits` expects no Certificate or CertificateVerify, so neither is ever received.
//# Any given OID MUST NOT appear more than once in the filters list.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.5
//= type=exception
//= reason=Client certificates declined: `spec_flight` sends no CertificateRequest, and `rfc_tls13_server_awaits` expects no Certificate or CertificateVerify, so neither is ever received.
//# The special anyExtendedKeyUsage OID MUST NOT be used in the request.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.6
//= type=exception
//= reason=Client certificates declined: `spec_flight` sends no CertificateRequest, and `rfc_tls13_server_awaits` expects no Certificate or CertificateVerify, so neither is ever received.
//# Servers MUST NOT send a post-handshake CertificateRequest to clients which do not offer this extension.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.3.2
//= type=exception
//= reason=Client certificates declined: `spec_flight` sends no CertificateRequest, and `rfc_tls13_server_awaits` expects no Certificate or CertificateVerify, so neither is ever received.
//# This message, if sent, MUST follow EncryptedExtensions.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.3.2
//= type=exception
//= reason=Client certificates declined: `spec_flight` sends no CertificateRequest, and `rfc_tls13_server_awaits` expects no Certificate or CertificateVerify, so neither is ever received.
//# The certificate_request_context MUST be unique within the scope of this connection (thus preventing replay of
//# client CertificateVerify messages). This field SHALL be zero length unless used for the post-handshake
//# authentication exchanges described in Section 4.6.2.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.3.2
//= type=exception
//= reason=Client certificates declined: `spec_flight` sends no CertificateRequest, and `rfc_tls13_server_awaits` expects no Certificate or CertificateVerify, so neither is ever received.
//# The "signature_algorithms" extension MUST be specified, and other extensions may optionally be included if
//# defined for this message.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2
//= type=exception
//= reason=Client certificates declined: `spec_flight` sends no CertificateRequest, and `rfc_tls13_server_awaits` expects no Certificate or CertificateVerify, so neither is ever received.
//# The client MUST send a Certificate message if and only if the server has requested client authentication via a
//# CertificateRequest message (Section 4.3.2). If the server requests client authentication but no suitable
//# certificate is available, the client MUST send a Certificate message containing no certificates (i.e., with the
//# "certificate_list" field having length 0). A Finished message MUST be sent regardless of whether the Certificate
//# message is empty.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2
//= type=exception
//= reason=Client certificates declined: `spec_flight` sends no CertificateRequest, and `rfc_tls13_server_awaits` expects no Certificate or CertificateVerify, so neither is ever received.
//# Extensions in the Certificate message from the client MUST correspond to extensions in the CertificateRequest
//# message from the server.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2.1
//= type=exception
//= reason=Client certificates declined: `spec_flight` sends no CertificateRequest, and `rfc_tls13_server_awaits` expects no Certificate or CertificateVerify, so neither is ever received.
//# If the client opts to send an OCSP response, the body of its "status_request" extension MUST be a
//# CertificateStatus structure as defined in [RFC6066].
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2.3
//= type=exception
//= reason=Client certificates declined: `spec_flight` sends no CertificateRequest, and `rfc_tls13_server_awaits` expects no Certificate or CertificateVerify, so neither is ever received.
//# - The certificate type MUST be X.509v3 [RFC5280], unless explicitly negotiated otherwise (e.g., [RFC7250]).
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2.3
//= type=exception
//= reason=Client certificates declined: `spec_flight` sends no CertificateRequest, and `rfc_tls13_server_awaits` expects no Certificate or CertificateVerify, so neither is ever received.
//# - The certificates MUST be signed using an acceptable signature algorithm, as described in Section 4.3.2.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2.3
//= type=exception
//= reason=Client certificates declined: `spec_flight` sends no CertificateRequest, and `rfc_tls13_server_awaits` expects no Certificate or CertificateVerify, so neither is ever received.
//# - If the CertificateRequest message contained a non-empty "oid_filters" extension, the end-entity certificate
//# MUST match the extension OIDs that are recognized by the client, as described in Section 4.2.5.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2.4
//= type=exception
//= reason=Client certificates declined: `spec_flight` sends no CertificateRequest, and `rfc_tls13_server_awaits` expects no Certificate or CertificateVerify, so neither is ever received.
//# Any endpoint receiving any certificate which it would need to validate using any signature algorithm using an
//# MD5 hash MUST abort the handshake with a "bad_certificate" alert.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.3
//= type=exception
//= reason=Client certificates declined: `spec_flight` sends no CertificateRequest, and `rfc_tls13_server_awaits` expects no Certificate or CertificateVerify, so neither is ever received.
//# Clients MUST send this message whenever authenticating via a certificate (i.e., when the Certificate message is
//# non-empty).
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.3
//= type=exception
//= reason=Client certificates declined: `spec_flight` sends no CertificateRequest, and `rfc_tls13_server_awaits` expects no Certificate or CertificateVerify, so neither is ever received.
//# If sent by a client, the signature algorithm used in the signature MUST be one of those present in the
//# supported_signature_algorithms field of the "signature_algorithms" extension in the CertificateRequest message.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.3
//= type=exception
//= reason=Client certificates declined: `spec_flight` sends no CertificateRequest, and `rfc_tls13_server_awaits` expects no Certificate or CertificateVerify, so neither is ever received.
//# The receiver of a CertificateVerify message MUST verify the signature field.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.3
//= type=exception
//= reason=Client certificates declined: `spec_flight` sends no CertificateRequest, and `rfc_tls13_server_awaits` expects no Certificate or CertificateVerify, so neither is ever received.
//# If the verification fails, the receiver MUST terminate the handshake with a "decrypt_error" alert.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.6.2
//= type=exception
//= reason=Client certificates declined: `spec_flight` sends no CertificateRequest, and `rfc_tls13_server_awaits` expects no Certificate or CertificateVerify, so neither is ever received.
//# The client MUST respond with the appropriate Authentication messages (see Section 4.4). If the client chooses to
//# authenticate, it MUST send Certificate, CertificateVerify, and Finished. If it declines, it MUST send a
//# Certificate message containing no certificates followed by Finished. All of the client's messages for a given
//# response MUST appear consecutively on the wire with no intervening messages of other types. A client that
//# receives a CertificateRequest message without having sent the "post_handshake_auth" extension MUST send an
//# "unexpected_message" fatal alert. Note: Because client authentication could involve prompting the user, servers
//# MUST be prepared for some delay, including receiving an arbitrary number of other messages between sending the
//# CertificateRequest and receiving a response.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2.1
//= type=exception
//= reason=OCSP stapling is not offered: every CertificateEntry this server sends has empty extensions (`spec_cert_entries_bytes`), so no status_request.
//# Specifically, the body of the "status_request" extension from the server MUST be a CertificateStatus structure
//# as defined in [RFC6066], which is interpreted as defined in [RFC6960].
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.8.1
//= type=exception
//= reason=Finite-field groups are never negotiated: `rfc_negotiate` uses secp256r1 only.
//# Peers MUST validate each other's public key Y by ensuring that 1 < Y < p-1.
//= https://www.rfc-editor.org/rfc/rfc8446#appendix-E.1
//= type=exception
//= reason=No exporter is implemented, so no exported value exists.
//# Note: Exporters can produce arbitrary-length values; if exporters are to be used as channel bindings, the
//# exported value MUST be large enough to provide collision resistance.
//= https://www.rfc-editor.org/rfc/rfc8446#appendix-E.5
//= type=exception
//= reason=Binds whoever defines an extension or an application profile, not a server; 0-RTT is declined here.
//# Application protocols MUST NOT use 0-RTT data without a profile that defines its use.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.10
//= type=exception
//= reason=Binds whoever defines an extension or an application profile, not a server; 0-RTT is declined here.
//# Future extensions MUST define their interaction with 0-RTT.
//= https://www.rfc-editor.org/rfc/rfc8446#section-11
//= type=exception
//= reason=IANA registry procedure, not endpoint behaviour.
//# IESG Approval is REQUIRED for a Y->N transition.
//= https://www.rfc-editor.org/rfc/rfc8446#section-11
//= type=exception
//= reason=IANA registry procedure, not endpoint behaviour.
//# IESG Approval is REQUIRED for a Y->N transition.
//= https://www.rfc-editor.org/rfc/rfc8446#section-9.3
//= type=exception
//= reason=Introduces the list of invariants, each of which has its own annotation.
//# This section describes invariants that TLS endpoints and middleboxes MUST follow.
//= https://www.rfc-editor.org/rfc/rfc8446#section-9.3
//= type=exception
//= reason=Middlebox-only: this endpoint is an origin server and forwards no TLS.
//# - A middlebox which terminates a TLS connection MUST behave as a compliant TLS server (to the original client),
//# including having a certificate which the client is willing to accept, and also as a compliant TLS client (to the
//# original server), including verifying the original server's certificate. In particular, it MUST generate its own
//# ClientHello containing only parameters it understands, and it MUST generate a fresh ServerHello random value,
//# rather than forwarding the endpoint's value.
//= https://www.rfc-editor.org/rfc/rfc8446#section-9.3
//= type=exception
//= reason=Middlebox-only: this endpoint is an origin server and forwards no TLS.
//# - A middlebox which forwards ClientHello parameters it does not understand MUST NOT process any messages beyond
//# that ClientHello. It MUST forward all subsequent traffic unmodified.
//= https://www.rfc-editor.org/rfc/rfc8446#appendix-D.5
//= type=exception
//= reason=This endpoint sends no ClientHello, of any version.
//# Implementations MUST NOT send an SSL version 2.0 compatible CLIENT-HELLO.
//= https://www.rfc-editor.org/rfc/rfc8446#appendix-D.5
//= type=exception
//= reason=The truncated_hmac extension is never sent (`spec_encrypted_extensions_bytes` holds ALPN and the transport parameters only), and the one cipher suite is an AEAD.
//# Implementations MUST NOT use the Truncated HMAC extension, defined in Section 7 of [RFC6066], as it is not
//# applicable to AEAD algorithms and has been shown to be insecure in some scenarios.
//= https://www.rfc-editor.org/rfc/rfc8446#appendix-D.2
//= type=exception
//= reason=TLS records are not used by QUIC (RFC 9001 §4): there is no record version, and change_cipher_spec is neither sent nor expected.
//# Servers will receive various TLS 1.x versions in this field, but its value MUST always be ignored.
//= https://www.rfc-editor.org/rfc/rfc8446#appendix-D.5
//= type=exception
//= reason=TLS records are not used by QUIC (RFC 9001 §4): there is no record version, and change_cipher_spec is neither sent nor expected.
//# Implementations MUST NOT send any records with a version less than 0x0300.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.2
//= type=exception
//= reason=TLS records are not used by QUIC (RFC 9001 §4): there is no record version, and change_cipher_spec is neither sent nor expected.
//# Servers operating statelessly MUST ignore these records.
//= https://www.rfc-editor.org/rfc/rfc8446#appendix-D.4
//= type=exception
//= reason=QUIC does not use compatibility mode (RFC 9001 §8.4): `rfc_client_hello` step 7 refuses a non-empty session ID, and no change_cipher_spec record exists.
//# change_cipher_spec at any time during the handshake, as they must be ignored by the peer, but if the client
//# sends a non-empty session ID, the server MUST send the change_cipher_spec as described in this appendix.