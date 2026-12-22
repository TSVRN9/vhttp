//! The alerts RFC 8446 lets this server send, each rule transcribed with the scope its text gives it (C20 RFC SCOPE,
//! docs/rca/2026-11-23-rfc-quote-out-of-scope.md): the role, version, curve, cipher suite or transport a rule applies
//! to is in its `rfc_*` model's name and definition. Every alert `allowed_tls_err` (api.rs) allows is one `rfc_server_abort`
//! allows (`theorem_tls_err_in_scope`, and `TlsApi::on_crypto`'s ensures), so a handshake check stricter than these
//! rules fails the proof, even where `spec_on_crypto` and the code agree on it.
//!
//! The models do not read `rfc_client_hello`'s or `rfc_negotiate`'s errors, `rfc_ch_ext_check`, `spec_expected`,
//! `spec_ch2_same` or `MAX_HS_BODY`: a check tightened there does not tighten the rule it is held to. They share the
//! wire grammars (pl.rs, ext.rs, ch_ext.rs, `rfc_ch_fields`) and, for which message is being answered, the success
//! results of `spec_step`, `rfc_client_hello` and `rfc_negotiate`.
#[allow(unused_imports)]
use crate::ch_ext::*;
#[allow(unused_imports)]
use crate::client_hello::*;
#[allow(unused_imports)]
use crate::codes::*;
#[allow(unused_imports)]
use crate::config::*;
#[allow(unused_imports)]
use crate::ext::*;
#[allow(unused_imports)]
use crate::flight::*;
#[allow(unused_imports)]
use crate::handshake::*;
#[allow(unused_imports)]
use crate::negotiate::*;
#[allow(unused_imports)]
use crate::pl::*;
#[allow(unused_imports)]
use crate::schedule::*;
#[allow(unused_imports)]
use crate::server::*;
#[allow(unused_imports)]
use crate::server_msgs::*;
#[allow(unused_imports)]
use crate::sign::*;
#[allow(unused_imports)]
use crypto::p256::*;
#[allow(unused_imports)]
use crypto::sha256::*;
use vstd::prelude::*;

verus! {

// =============================================================================
// Message framing and order (any ClientHello, before a version is known)
// =============================================================================

//= https://www.rfc-editor.org/rfc/rfc8446#section-4
//# A peer which receives a
//# handshake message in an unexpected order MUST abort the handshake
//# with an "unexpected_message" alert.
/// The one message a server that asks for no client certificate and accepts no 0-RTT waits for (RFC 8446 Appendix A.2),
/// at the encryption level RFC 9001 §4.1.4 carries it: a ClientHello at Initial, also after a HelloRetryRequest, then
/// the client Finished at Handshake, then nothing.
pub open spec fn rfc_tls13_server_awaits(p: SpecPhase) -> Option<(Level, u8)> {
    match p {
        SpecPhase::Start | SpecPhase::HrrSent => Some((Level::Initial, HT_CLIENT_HELLO)),
        SpecPhase::WaitFinished => Some((Level::Handshake, HT_FINISHED)),
        SpecPhase::Complete | SpecPhase::Failed => None,
    }
}

/// unexpected_message for bytes at a level where the server awaits no message.
pub open spec fn rfc_quic_server_level_abort(p: SpecPhase, level: Level, data: Seq<u8>) -> bool {
    data.len() > 0 && !(rfc_tls13_server_awaits(p) matches Some((l, _)) && l == level)
}

/// unexpected_message for a message of another type than the awaited one.
pub open spec fn rfc_tls13_server_type_abort(buf: Seq<u8>, awaited: u8) -> bool {
    buf.len() > 0 && buf[0] != awaited
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-7.5
//# Implementations MUST support buffering at least 4096 bytes of data
//# received in out-of-order CRYPTO frames.
//= https://www.rfc-editor.org/rfc/rfc9000#section-7.5
//# If an endpoint does not expand its buffer, it MUST close
//# the connection with a CRYPTO_BUFFER_EXCEEDED error code.
/// CRYPTO_BUFFER_EXCEEDED only for a message longer, header included, than the 4096 bytes every QUIC endpoint buffers.
pub open spec fn rfc_quic_over_4096_abort(buf: Seq<u8>) -> bool {
    buf.len() >= 4 && 4 + be(buf.subrange(1, 4), 3) > 4096
}

// =============================================================================
// One ClientHello (`f` its fields, `x` its extensions)
// =============================================================================

//= https://www.rfc-editor.org/rfc/rfc8446#section-9.2
//# A client is considered to be attempting to negotiate using this
//# specification if the ClientHello contains a "supported_versions"
//# extension with 0x0304 contained in its body.
/// The version scope of every `rfc_tls13_*` rule on a ClientHello.
pub open spec fn rfc_tls13_offered(x: Seq<SpecExt>) -> bool {
    spec_find(x, EXT_SUPPORTED_VERSIONS) matches Some(d) && rfc_versions(d) matches Some(v) && v.contains(TLS13)
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2
//# There MUST NOT be more than one extension of the
//# same type in a given extension block.
/// Any version, any extension type; the RFC names no alert, §6's for a semantically invalid message is
/// illegal_parameter.
pub open spec fn rfc_any_version_ch_dup_ext_abort(x: Seq<SpecExt>) -> bool {
    exists|i: int, j: int| 0 <= i < j < x.len() && #[trigger] x[i].ty == #[trigger] x[j].ty
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.11
//# Servers MUST check that it is the last extension and otherwise fail
//# the handshake with an "illegal_parameter" alert.
/// Server only, pre_shared_key only.
pub open spec fn rfc_server_psk_not_last_abort(x: Seq<SpecExt>) -> bool {
    exists|i: int| 0 <= i < x.len() - 1 && #[trigger] x[i].ty == EXT_PRE_SHARED_KEY
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2
//# If an implementation receives an extension
//# which it recognizes and which is not specified for the message in
//# which it appears, it MUST abort the handshake with an
//# "illegal_parameter" alert.
/// The one recognized extension §4.2's table does not list for a ClientHello: oid_filters (CertificateRequest only).
pub open spec fn rfc_ch_oid_filters_abort(x: Seq<SpecExt>) -> bool {
    exists|i: int| 0 <= i < x.len() && #[trigger] x[i].ty == EXT_OID_FILTERS
}

//= https://www.rfc-editor.org/rfc/rfc8446#appendix-D.5
//# Implementations MUST NOT send a ClientHello.legacy_version or
//# ServerHello.legacy_version set to 0x0300 or less.  Any endpoint
//# receiving a Hello message with ClientHello.legacy_version or
//# ServerHello.legacy_version set to 0x0300 MUST abort the handshake
//# with a "protocol_version" alert.
/// The legacy_version values no client may send, "0x0300 or less". The receiver's MUST names 0x0300 alone; a smaller
/// value breaks the sender's MUST NOT, so refusing it refuses no conforming client. 0x0301 and up, 0x0304 and up
/// included, is never refused for its legacy_version (§4.2.1).
pub open spec fn rfc_any_version_ch_ssl30_abort(legacy_version: u16) -> bool {
    legacy_version <= 0x0300
}

//= https://www.rfc-editor.org/rfc/rfc8446#appendix-D.2
//# If the "supported_versions" extension is absent and the
//# server only supports versions greater than
//# ClientHello.legacy_version, the server MUST abort the handshake with
//# a "protocol_version" alert.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.1
//# Servers MAY abort the
//# handshake upon receiving a ClientHello with legacy_version 0x0304 or
//# later.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.1
//# Servers MUST only select a version of TLS present in
//# that extension and MUST ignore any unknown versions that are present
//# in that extension.
/// A server that supports TLS 1.3 only: supported_versions is absent or, well formed, does not list 0x0304.
pub open spec fn rfc_tls13_only_server_version_abort(x: Seq<SpecExt>) -> bool {
    spec_find(x, EXT_SUPPORTED_VERSIONS) matches Some(d) ==> rfc_versions(d) matches Some(v) && !v.contains(TLS13)
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-6
//# Peers which receive a message which is syntactically correct but
//# semantically invalid (e.g., a DHE share of p - 1, or an invalid enum)
//# MUST terminate the connection with an "illegal_parameter" alert.
/// RFC 6066 §3: "The ServerNameList MUST NOT contain more than one name of the same name_type", whatever the version.
pub open spec fn rfc_any_version_ch_two_host_names_abort(x: Seq<SpecExt>) -> bool {
    ch_two_hosts(x)
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.2
//# If a
//# TLS 1.3 ClientHello is received with any other value in this
//# field, the server MUST abort the handshake with an
//# "illegal_parameter" alert.
/// A TLS 1.3 ClientHello only: an older one may list other compression methods.
pub open spec fn rfc_tls13_ch_compression_abort(x: Seq<SpecExt>, compression: Seq<u8>) -> bool {
    rfc_tls13_offered(x) && compression != seq![0u8]
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-8.4
//# A server SHOULD treat the receipt of a
//# TLS ClientHello with a non-empty legacy_session_id field as a
//# connection error of type PROTOCOL_VIOLATION.
/// TLS over QUIC only: over TCP a non-empty legacy_session_id is legal (RFC 8446 Appendix D.4). And only a TLS 1.3
/// ClientHello: an older one may resume its session by it, and RFC 8446 §D.2's protocol_version is its alert.
pub open spec fn rfc_quic_server_session_id_abort(x: Seq<SpecExt>, legacy_session_id: Seq<u8>) -> bool {
    rfc_tls13_offered(x) && legacy_session_id.len() != 0
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.2
//# When sending the new ClientHello, the client MUST copy
//# the contents of the extension received in the HelloRetryRequest into
//# a "cookie" extension in the new ClientHello.  Clients MUST NOT use
//# cookies in their initial ClientHello in subsequent connections.
/// A server whose HelloRetryRequest carries no cookie (`spec_hello_retry_request_bytes`): any cookie is one it never sent.
pub open spec fn rfc_tls13_cookieless_server_cookie_abort(x: Seq<SpecExt>) -> bool {
    rfc_tls13_offered(x) && spec_find(x, EXT_COOKIE) is Some
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.3
//# If a server is authenticating via
//# a certificate and the client has not sent a "signature_algorithms"
//# extension, then the server MUST abort the handshake with a
//# "missing_extension" alert (see Section 9.2).
//= https://www.rfc-editor.org/rfc/rfc8446#section-9.2
//# Such a ClientHello
//# message MUST meet the following requirements:
//= https://www.rfc-editor.org/rfc/rfc8446#section-9.2
//# -  If not containing a "pre_shared_key" extension, it MUST contain
//# both a "signature_algorithms" extension and a "supported_groups"
//# extension.
//= https://www.rfc-editor.org/rfc/rfc8446#section-9.2
//# -  If containing a "supported_groups" extension, it MUST also contain
//# a "key_share" extension, and vice versa.
//= https://www.rfc-editor.org/rfc/rfc8446#section-9.2
//# Servers receiving a ClientHello which does not conform to these
//# requirements MUST abort the handshake with a "missing_extension"
//# alert.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.9
//# If clients offer
//# "pre_shared_key" without a "psk_key_exchange_modes" extension,
//# servers MUST abort the handshake.
/// A TLS 1.3 ClientHello, to a server authenticating with a certificate.
pub open spec fn rfc_tls13_cert_server_missing_ext_abort(x: Seq<SpecExt>) -> bool {
    let psk = spec_find(x, EXT_PRE_SHARED_KEY) is Some;
    let groups = spec_find(x, EXT_SUPPORTED_GROUPS) is Some;
    let share = spec_find(x, EXT_KEY_SHARE) is Some;
    rfc_tls13_offered(x) && {
        ||| spec_find(x, EXT_SIGNATURE_ALGORITHMS) is None
        ||| !psk && !groups
        ||| groups != share
        ||| psk && spec_find(x, EXT_PSK_KEY_EXCHANGE_MODES) is None
    }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-8.2
//# endpoints that
//# receive ClientHello or EncryptedExtensions messages without the
//# quic_transport_parameters extension MUST close the connection with an
//# error of type 0x016d (equivalent to a fatal TLS missing_extension
//# alert, see Section 4.8).
/// TLS over QUIC only, and only a TLS 1.3 ClientHello: another has no QUIC to speak of (RFC 9001 §4.2), and RFC 8446
/// §D.2's protocol_version is its alert.
pub open spec fn rfc_quic_ch_no_transport_params_abort(x: Seq<SpecExt>) -> bool {
    rfc_tls13_offered(x) && spec_find(x, EXT_QUIC_TRANSPORT_PARAMETERS) is None
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-6
//# Peers which receive a message which
//# cannot be parsed according to the syntax (e.g., have a length
//# extending beyond the message boundary or contain an out-of-range
//# length) MUST terminate the connection with a "decode_error" alert.
//= https://www.rfc-editor.org/rfc/rfc8446#section-6
//# Peers which receive a message which is syntactically correct but
//# semantically invalid (e.g., a DHE share of p - 1, or an invalid enum)
//# MUST terminate the connection with an "illegal_parameter" alert.
/// The alerts a parsed ClientHello's own content allows, whatever the server's configuration.
pub open spec fn rfc_server_ch_fields_abort(f: SpecChFields, e: u64) -> bool {
    let x = rfc_ch_exts(f);
    ||| e == ALERT_DECODE_ERROR && ch_ext_body_bad(x)
    ||| e == ALERT_ILLEGAL_PARAMETER && {
        ||| rfc_any_version_ch_dup_ext_abort(x)
        ||| rfc_server_psk_not_last_abort(x)
        ||| rfc_ch_oid_filters_abort(x)
        ||| rfc_any_version_ch_two_host_names_abort(x)
        ||| rfc_tls13_ch_compression_abort(x, f.compression)
        ||| rfc_tls13_cookieless_server_cookie_abort(x)
    }
    ||| e == ALERT_PROTOCOL_VERSION && {
        ||| rfc_any_version_ch_ssl30_abort(f.legacy_version)
        ||| rfc_tls13_only_server_version_abort(x)
    }
    ||| e == PROTOCOL_VIOLATION && rfc_quic_server_session_id_abort(x, f.legacy_session_id)
    ||| e == ALERT_MISSING_EXTENSION && {
        ||| rfc_tls13_cert_server_missing_ext_abort(x)
        ||| rfc_quic_ch_no_transport_params_abort(x)
    }
}

// =============================================================================
// Negotiation
// =============================================================================

/// The groups of `x`'s supported_groups.
pub open spec fn rfc_ch_groups(x: Seq<SpecExt>) -> Seq<u16> {
    match spec_find(x, EXT_SUPPORTED_GROUPS) {
        Some(d) => rfc_groups(d).unwrap_or(seq![]),
        None => seq![],
    }
}

/// The KeyShareEntry list of `x`'s key_share.
pub open spec fn rfc_ch_shares(x: Seq<SpecExt>) -> Seq<SpecKeyShare> {
    match spec_find(x, EXT_KEY_SHARE) {
        Some(d) => rfc_key_shares(d).unwrap_or(seq![]),
        None => seq![],
    }
}

/// The schemes of `x`'s signature_algorithms.
pub open spec fn rfc_ch_sig_algs(x: Seq<SpecExt>) -> Seq<u16> {
    match spec_find(x, EXT_SIGNATURE_ALGORITHMS) {
        Some(d) => rfc_sig_schemes(d).unwrap_or(seq![]),
        None => seq![],
    }
}

/// §4.2.3: "If no "signature_algorithms_cert" extension is present, then the
/// "signature_algorithms" extension also applies to signatures appearing in certificates."
pub open spec fn rfc_ch_cert_sig_algs(x: Seq<SpecExt>) -> Seq<u16> {
    match spec_find(x, EXT_SIGNATURE_ALGORITHMS_CERT) {
        Some(d) => rfc_sig_schemes(d).unwrap_or(seq![]),
        None => rfc_ch_sig_algs(x),
    }
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.1
//# If the server is unable to negotiate a supported set of parameters
//# (i.e., there is no overlap between the client and server parameters),
//# it MUST abort the handshake with either a "handshake_failure" or
//# "insufficient_security" fatal alert (see Section 6).
/// A server whose one cipher suite is TLS_AES_128_GCM_SHA256.
pub open spec fn rfc_aes128gcm_server_cipher_abort(suites: Seq<u16>) -> bool {
    !suites.contains(TLS_AES_128_GCM_SHA256)
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.1
//# If there is no overlap between the received
//# "supported_groups" and the groups supported by the server, then the
//# server MUST abort the handshake with a "handshake_failure" or an
//# "insufficient_security" alert.
/// A server whose one group is secp256r1. A client that lists it without a share for it is owed a HelloRetryRequest.
pub open spec fn rfc_secp256r1_server_group_abort(x: Seq<SpecExt>) -> bool {
    !rfc_ch_groups(x).contains(SECP256R1)
}

/// The SHA-1 entries of SignatureScheme (RFC 8446 §4.2.3, Appendix B.3.1.3): rsa_pkcs1_sha1, dsa_sha1_RESERVED, ecdsa_sha1.
pub open spec fn rfc_sha1_scheme(s: u16) -> bool {
    s == 0x0201 || s == 0x0202 || s == 0x0203
}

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
/// Chain `c` may answer `x`: its key signs with an offered scheme, and no certificate in it has a SHA-1 signature the
/// client did not offer. An unoffered scheme that is not SHA-1 does not rule it out.
pub open spec fn rfc_server_chain_sendable(c: SpecCertChain, x: Seq<SpecExt>) -> bool {
    &&& rfc_ch_sig_algs(x).contains(key_scheme(c.key))
    &&& forall|k: int|
        0 <= k < c.chain_schemes.len() && rfc_sha1_scheme(#[trigger] c.chain_schemes[k])
            ==> rfc_ch_cert_sig_algs(x).contains(c.chain_schemes[k])
}

/// handshake_failure (§4.1.1) for the certificate only when none of the server's chains may be sent.
pub open spec fn rfc_cert_server_no_chain_abort(cfg: Seq<SpecCertChain>, x: Seq<SpecExt>) -> bool {
    forall|i: int| 0 <= i < cfg.len() ==> !rfc_server_chain_sendable(#[trigger] cfg[i], x)
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-8.1
//# When using ALPN, endpoints MUST immediately close a connection (see
//# Section 10.2 of [QUIC-TRANSPORT]) with a no_application_protocol TLS
//# alert (QUIC error code 0x0178; see Section 4.8) if an application
//# protocol is not negotiated.
/// TLS over QUIC, a server whose one protocol is h3.
pub open spec fn rfc_quic_h3_server_alpn_abort(x: Seq<SpecExt>) -> bool {
    !(spec_find(x, EXT_ALPN) matches Some(d) && rfc_alpn(d) matches Some(names) && names.contains(H3_ALPN@))
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.2
//# -  If a "key_share" extension was supplied in the HelloRetryRequest,
//# replacing the list of shares with a list containing a single
//# KeyShareEntry from the indicated group.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.8
//# Clients MUST NOT offer any KeyShareEntry values
//# for groups not listed in the client's "supported_groups" extension.
//# Servers MAY check for violations of these rules and abort the
//# handshake with an "illegal_parameter" alert if one is violated.
/// Only the ClientHello that answers a HelloRetryRequest naming secp256r1: its shares are not one secp256r1 share, or
/// it does not list secp256r1.
pub open spec fn rfc_after_secp256r1_hrr_share_abort(x: Seq<SpecExt>) -> bool {
    let ks = rfc_ch_shares(x);
    !(ks.len() == 1 && ks[0].group == SECP256R1 && rfc_ch_groups(x).contains(SECP256R1))
}

/// The alerts negotiating a parsed ClientHello allows; `after_hrr`: it answers our HelloRetryRequest.
pub open spec fn rfc_server_negotiate_abort(cfg: Seq<SpecCertChain>, f: SpecChFields, after_hrr: bool, e: u64) -> bool {
    let x = rfc_ch_exts(f);
    ||| e == ALERT_HANDSHAKE_FAILURE && {
        ||| rfc_aes128gcm_server_cipher_abort(f.cipher_suites)
        ||| rfc_cert_server_no_chain_abort(cfg, x)
        ||| rfc_secp256r1_server_group_abort(x)
    }
    ||| e == ALERT_NO_APPLICATION_PROTOCOL && rfc_quic_h3_server_alpn_abort(x)
    ||| after_hrr && e == ALERT_ILLEGAL_PARAMETER && rfc_after_secp256r1_hrr_share_abort(x)
}

// =============================================================================
// The second ClientHello, the server flight, the client Finished
// =============================================================================

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.2
//# In that case, the client MUST send the same
//# ClientHello without modification, except as follows:
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.2
//# -  Removing the "early_data" extension (Section 4.2.10) if one was
//# present.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.2
//# -  Including a "cookie" extension if one was provided in the
//# HelloRetryRequest.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.2
//# -  Updating the "pre_shared_key" extension if present by recomputing
//# the "obfuscated_ticket_age" and binder values and (optionally)
//# removing any PSKs which are incompatible with the server's
//# indicated cipher suite.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.2
//# -  Optionally adding, removing, or changing the length of the
//# "padding" extension [RFC7685].
/// §4.1.2's exceptions, by extension type: key_share (its rule is `rfc_after_secp256r1_hrr_share_abort`), early_data,
/// cookie, pre_shared_key (we select none, so a stale binder is not ours to refuse) and padding.
pub open spec fn rfc_ch2_exempt_ext(t: u16) -> bool {
    t == EXT_KEY_SHARE || t == EXT_EARLY_DATA || t == EXT_COOKIE || t == EXT_PRE_SHARED_KEY || t == EXT_PADDING
}

/// `x` without §4.1.2's exceptions.
pub open spec fn rfc_ch2_fixed_exts(x: Seq<SpecExt>) -> Seq<SpecExt> {
    x.filter(|t: SpecExt| !rfc_ch2_exempt_ext(t.ty))
}

/// Only the ClientHello (`c2`, extensions `x2`) that answers a HelloRetryRequest: something §4.1.2 does not except
/// differs from the first (`c1`, `x1`). A different key_shares alone is no difference.
pub open spec fn rfc_after_hrr_ch_changed_abort(
    c1: SpecClientHello,
    x1: Seq<SpecExt>,
    c2: SpecClientHello,
    x2: Seq<SpecExt>,
) -> bool {
    ||| c1.random != c2.random
    ||| c1.legacy_session_id != c2.legacy_session_id
    ||| c1.cipher_suites != c2.cipher_suites
    ||| c1.versions != c2.versions
    ||| c1.groups != c2.groups
    ||| c1.sig_algs != c2.sig_algs
    ||| c1.sig_algs_cert != c2.sig_algs_cert
    ||| c1.alpn != c2.alpn
    ||| c1.server_name != c2.server_name
    ||| c1.transport_params != c2.transport_params
    ||| rfc_ch2_fixed_exts(x1) != rfc_ch2_fixed_exts(x2)
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-6.2
//# internal_error:  An internal error unrelated to the peer or the
//# correctness of the protocol (such as a memory allocation failure)
//# makes it impossible to continue.
/// Our own key signs no CertificateVerify for some transcript hash with this salt.
pub open spec fn rfc_server_sign_abort(key: SpecSigningKey, salt: Seq<u8>) -> bool {
    exists|th: Seq<u8>| (#[trigger] spec_cv_signature(key, th, salt)) is None
}

/// The alerts the flight to a KeyShareEntry of `group` allows: `flight_kx_allowed_err` (the all-zero abort only through
/// `rfc_dh_zero_abort`, X25519 and X448) and internal_error when our key does not sign.
pub open spec fn rfc_server_flight_abort(
    key: SpecSigningKey,
    group: u16,
    peer: Seq<u8>,
    rand: Seq<u8>,
    e: u64,
) -> bool {
    ||| flight_kx_allowed_err(group, rand.subrange(0, 32), rand.subrange(32, 64), peer, e)
    ||| e == ALERT_INTERNAL_ERROR && rfc_server_sign_abort(key, rand.subrange(64, 96))
}

/// The alerts one ClientHello body allows, up to and including the flight that answers it.
pub open spec fn rfc_server_ch_abort(
    cfg: Seq<SpecCertChain>,
    body: Seq<u8>,
    after_hrr: bool,
    rand: Seq<u8>,
    e: u64,
) -> bool {
    match rfc_ch_fields(body) {
        None => e == ALERT_DECODE_ERROR,
        Some(f) => {
            ||| rfc_server_ch_fields_abort(f, e)
            ||| rfc_server_negotiate_abort(cfg, f, after_hrr, e)
            ||| rfc_client_hello(body) matches Ok(ch) && rfc_negotiate(ch, cfg, after_hrr) matches Ok(
                Choice::Proceed { chain, share, .. },
            ) && rfc_server_flight_abort(
                cfg[chain as int].key,
                rfc_ch_shares(rfc_ch_exts(f))[share as int].group,
                rfc_ch_shares(rfc_ch_exts(f))[share as int].key_exchange,
                rand,
                e,
            )
        },
    }
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.4
//# Recipients of Finished messages MUST verify that the contents are
//# correct and if incorrect MUST terminate the connection with a
//# "decrypt_error" alert.
/// The client Finished under a SHA-256 cipher suite, whose verify_data is Hash.length = 32 bytes: another length is
/// decode_error, 32 bytes other than the expected `vd` are decrypt_error.
pub open spec fn rfc_sha256_client_finished_abort(body: Seq<u8>, vd: Seq<u8>, e: u64) -> bool {
    ||| body.len() != 32 && e == ALERT_DECODE_ERROR
    ||| body.len() == 32 && body != vd && e == ALERT_DECRYPT_ERROR
}

/// The alerts one complete message `m` (header included) of the awaited type allows.
pub open spec fn rfc_server_msg_abort(
    cfg: Seq<SpecCertChain>,
    s: SpecServerHs,
    m: Seq<u8>,
    rand: Seq<u8>,
    e: u64,
) -> bool {
    match s.phase {
        SpecPhase::Start => rfc_server_ch_abort(cfg, m.skip(4), false, rand, e),
        SpecPhase::HrrSent => {
            ||| rfc_server_ch_abort(cfg, m.skip(4), true, rand, e)
            ||| e == ALERT_ILLEGAL_PARAMETER && (rfc_client_hello(m.skip(4)) matches Ok(ch)
                && rfc_after_hrr_ch_changed_abort(s.ch1->Some_0, s.ch1_exts, ch, spec_ch_exts(m.skip(4))))
        },
        SpecPhase::WaitFinished => rfc_sha256_client_finished_abort(m.skip(4), s.client_vd, e),
        SpecPhase::Complete | SpecPhase::Failed => false,
    }
}

// =============================================================================
// One call
// =============================================================================

/// The alerts the bytes buffered at `level` allow: the first message's framing, its content, or, once it is accepted,
/// those after it.
pub open spec fn rfc_server_bytes_abort(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    level: Level,
    rand: Seq<u8>,
    e: u64,
) -> bool
    decreases spec_rank(s.phase),
    via lemma_bytes_abort_decreases
{
    rfc_tls13_server_awaits(s.phase) matches Some((l, ty)) && l == level && {
        let buf = spec_reader(s, level);
        ||| e == ALERT_UNEXPECTED_MESSAGE && rfc_tls13_server_type_abort(buf, ty)
        ||| e == CRYPTO_BUFFER_EXCEEDED && rfc_quic_over_4096_abort(buf)
        ||| rfc_next_message(buf, ty) matches Ok(Some(n)) && {
            let s1 = spec_with_reader(s, level, buf.skip(n as int));
            ||| rfc_server_msg_abort(cfg, s1, buf.take(n as int), rand, e)
            ||| spec_step(cfg, tp, s1, buf.take(n as int), rand) matches Ok((s2, _)) && rfc_server_bytes_abort(
                cfg,
                tp,
                s2,
                level,
                rand,
                e,
            )
        }
    }
}

#[via_fn]
proof fn lemma_bytes_abort_decreases(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    level: Level,
    rand: Seq<u8>,
    e: u64,
) {
    hide(spec_step);
    if let Some((_, ty)) = rfc_tls13_server_awaits(s.phase) {
        let buf = spec_reader(s, level);
        if let Ok(Some(n)) = rfc_next_message(buf, ty) {
            lemma_step_facts(cfg, tp, spec_with_reader(s, level, buf.skip(n as int)), buf.take(n as int), rand);
        }
    }
}

/// The alerts RFC 8446 (over QUIC: RFC 9001, RFC 9000 §7.5) allows this server for CRYPTO bytes `data` at `level`: a
/// failed handshake repeats its own; else bytes at a level that awaits none, or what the buffered messages allow.
/// Opaque: `on_crypto`'s callers need no more than `theorem_tls_err_in_scope`.
#[verifier::opaque]
pub open spec fn rfc_server_abort(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    level: Level,
    data: Seq<u8>,
    rand: Seq<u8>,
    e: u64,
) -> bool {
    if s.phase is Failed {
        e == s.err
    } else {
        ||| e == ALERT_UNEXPECTED_MESSAGE && rfc_quic_server_level_abort(s.phase, level, data)
        ||| rfc_server_bytes_abort(cfg, tp, spec_with_reader(s, level, spec_reader(s, level) + data), level, rand, e)
    }
}

// =============================================================================
// Every error of the handshake's spec is in scope
// =============================================================================

pub proof fn lemma_ch_fields_scope(body: Seq<u8>, e: u64)
    requires
        rfc_client_hello(body) == Err::<SpecClientHello, u64>(e),
    ensures
        rfc_ch_fields(body) is None ==> e == ALERT_DECODE_ERROR,
        rfc_ch_fields(body) matches Some(f) ==> rfc_server_ch_fields_abort(f, e),
{
    hide(rfc_ch_fields);
}

/// An accepted ClientHello's typed fields are its wire fields.
pub proof fn lemma_ch_wire(body: Seq<u8>, ch: SpecClientHello)
    requires
        rfc_client_hello(body) == Ok::<SpecClientHello, u64>(ch),
    ensures
        rfc_ch_fields(body) matches Some(f) && {
            let x = rfc_ch_exts(f);
            &&& ch.cipher_suites == f.cipher_suites
            &&& ch.groups.unwrap_or(seq![]) == rfc_ch_groups(x)
            &&& ch.key_shares.unwrap_or(seq![]) == rfc_ch_shares(x)
            &&& ch.sig_algs == rfc_ch_sig_algs(x)
            &&& cert_offered(ch) == rfc_ch_cert_sig_algs(x)
            &&& (ch.alpn matches Some(a) && a.contains(H3_ALPN@)) == !rfc_quic_h3_server_alpn_abort(x)
        },
{
    hide(rfc_ch_fields);
}

pub proof fn lemma_negotiate_scope(body: Seq<u8>, ch: SpecClientHello, cfg: Seq<SpecCertChain>, h: bool, e: u64)
    requires
        rfc_client_hello(body) == Ok::<SpecClientHello, u64>(ch),
        rfc_negotiate(ch, cfg, h) == Err::<Choice, u64>(e),
    ensures
        rfc_ch_fields(body) matches Some(f) && rfc_server_negotiate_abort(cfg, f, h, e),
{
    hide(rfc_client_hello);
    hide(rfc_ch_fields);
    hide(rfc_ch_groups);
    hide(rfc_ch_shares);
    hide(rfc_ch_sig_algs);
    hide(rfc_ch_cert_sig_algs);
    hide(rfc_quic_h3_server_alpn_abort);
    lemma_ch_wire(body, ch);
    let x = rfc_ch_exts(rfc_ch_fields(body)->Some_0);
    if rfc_select_chain(cfg, ch) is None {
        assert forall|i: int| 0 <= i < cfg.len() implies !rfc_server_chain_sendable(#[trigger] cfg[i], x) by {
            lemma_scan_none(cfg, ch, 3, 0, i);
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_flight_scope(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    t0: Seq<u8>,
    ch: SpecClientHello,
    chain: nat,
    scheme: u16,
    share: nat,
    rand: Seq<u8>,
    e: u64,
)
    requires
        spec_flight(cfg, tp, t0, ch, chain, scheme, share, rand) == Err::<SpecFlight, u64>(e),
    ensures
        rfc_server_flight_abort(
            cfg[chain as int].key,
            ch.key_shares.unwrap()[share as int].group,
            ch.key_shares.unwrap()[share as int].key_exchange,
            rand,
            e,
        ),
{
    hide(spec_sha256);
    hide(spec_p256_public_key);
    hide(spec_p256_ecdh);
    hide(spec_encrypted_extensions_bytes);
    hide(spec_certificate_bytes);
    hide(spec_certificate_verify_bytes);
    hide(spec_finished_bytes);
    hide(spec_cv_signature);
    hide(spec_server_hello_bytes);
    reveal(spec_flight);
}

/// `ch2_kept` is §4.1.2's exception list applied as a filter.
pub proof fn lemma_kept_is_fixed(x: Seq<SpecExt>)
    ensures
        ch2_kept(x) == rfc_ch2_fixed_exts(x),
    decreases x.len(),
{
    reveal(Seq::filter);
    if x.len() > 0 {
        lemma_kept_is_fixed(x.drop_last());
    }
}

/// One message's error is in scope.
proof fn lemma_step_scope(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    m: Seq<u8>,
    rand: Seq<u8>,
    e: u64,
)
    requires
        spec_step(cfg, tp, s, m, rand) matches Err(e2) && e2 == e,
        rfc_tls13_server_awaits(s.phase) is Some,
    ensures
        rfc_server_msg_abort(cfg, s, m, rand, e),
{
    hide(rfc_client_hello);
    hide(rfc_ch_fields);
    hide(rfc_negotiate);
    hide(spec_message_hash);
    hide(spec_hello_retry_request_bytes);
    hide(rfc_server_ch_fields_abort);
    hide(rfc_server_negotiate_abort);
    hide(rfc_server_flight_abort);
    hide(rfc_ch2_fixed_exts);
    hide(ch2_kept);
    hide(rfc_ch_shares);
    let body = m.skip(4);
    let h = s.phase is HrrSent;
    if !(s.phase is WaitFinished) {
        match rfc_client_hello(body) {
            Err(e1) => {
                lemma_ch_fields_scope(body, e1);
            },
            Ok(ch) => {
                lemma_ch_wire(body, ch);
                if h {
                    lemma_kept_is_fixed(s.ch1_exts);
                    lemma_kept_is_fixed(spec_ch_exts(body));
                    theorem_no_second_hrr(ch, cfg);
                }
                match rfc_negotiate(ch, cfg, h) {
                    Err(e1) => {
                        lemma_negotiate_scope(body, ch, cfg, h, e1);
                    },
                    Ok(Choice::Proceed { chain, scheme, share }) => {
                        lemma_proceed_share(ch, cfg, h);
                        let t0 = if h { s.transcript + m } else { m };
                        if spec_flight(cfg, tp, t0, ch, chain as nat, scheme, share as nat, rand) is Err {
                            let e1 = spec_flight(cfg, tp, t0, ch, chain as nat, scheme, share as nat, rand)->Err_0;
                            lemma_flight_scope(cfg, tp, t0, ch, chain as nat, scheme, share as nat, rand, e1);
                        }
                    },
                    Ok(Choice::Retry) => {},
                }
            },
        }
    }
}

/// A negotiated ClientHello has a key_share.
proof fn lemma_proceed_share(ch: SpecClientHello, cfg: Seq<SpecCertChain>, h: bool)
    ensures
        rfc_negotiate(ch, cfg, h) matches Ok(Choice::Proceed { .. }) ==> ch.key_shares is Some,
{
}

proof fn lemma_bytes_scope(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    level: Level,
    rand: Seq<u8>,
    acc: Seq<SpecTlsEvent>,
    e: u64,
)
    requires
        spec_drain(cfg, tp, s, level, rand, acc).1 == Err::<Seq<SpecTlsEvent>, u64>(e),
    ensures
        rfc_server_bytes_abort(cfg, tp, s, level, rand, e),
    decreases spec_rank(s.phase),
{
    hide(spec_step);
    hide(rfc_server_msg_abort);
    if let Some((_, ty)) = spec_expected(s.phase) {
        let buf = spec_reader(s, level);
        match rfc_next_message(buf, ty) {
            Ok(Some(n)) => {
                let s1 = spec_with_reader(s, level, buf.skip(n as int));
                let m = buf.take(n as int);
                lemma_step_facts(cfg, tp, s1, m, rand);
                match spec_step(cfg, tp, s1, m, rand) {
                    Err(e1) => {
                        lemma_step_scope(cfg, tp, s1, m, rand, e1);
                    },
                    Ok((s2, evs)) => {
                        lemma_bytes_scope(cfg, tp, s2, level, rand, acc + evs, e);
                    },
                }
            },
            Ok(None) => {},
            Err(_) => {
                assert(4 + MAX_HS_BODY >= 4096) by (compute);
            },
        }
    }
}

/// C20's catch for TLS: every error of `spec_on_crypto`, which `on_crypto` refines exactly, is one the scoped models
/// allow. A handshake check that applies a rule outside its curve, role or version breaks this proof.
pub proof fn theorem_tls_err_in_scope(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    level: Level,
    data: Seq<u8>,
    rand: Seq<u8>,
)
    ensures
        forall|e: u64| #[trigger]
            crate::api::allowed_tls_err(cfg, tp, s, level, data, rand, e) ==> rfc_server_abort(
                cfg,
                tp,
                s,
                level,
                data,
                rand,
                e,
            ),
        spec_on_crypto(cfg, tp, s, level, data, rand).1 matches Err(e) ==> rfc_server_abort(
            cfg,
            tp,
            s,
            level,
            data,
            rand,
            e,
        ),
{
    hide(spec_step);
    hide(spec_drain);
    hide(rfc_server_bytes_abort);
    reveal(rfc_server_abort);
    if let Err(e) = spec_on_crypto(cfg, tp, s, level, data, rand).1 {
        if !(s.phase is Failed) && !rfc_quic_server_level_abort(s.phase, level, data) {
            lemma_bytes_scope(
                cfg,
                tp,
                spec_with_reader(s, level, spec_reader(s, level) + data),
                level,
                rand,
                seq![],
                e,
            );
        }
    }
}

// =============================================================================
// Non-vacuity: what each rule allows inside its scope and refuses outside it
// =============================================================================

/// A minimal TLS 1.3 ClientHello body a QUIC client may send (its key_share, one octet, is refused later, by the key
/// exchange): legacy_version 0x0303, 32 zero octets, no session id, TLS_AES_128_GCM_SHA256, null compression, then
/// supported_versions {0x0304}, signature_algorithms {ecdsa_secp256r1_sha256}, supported_groups {secp256r1},
/// key_share {secp256r1}, ALPN of one two-octet name `a b` (h3 in `witness_ch`) and empty quic_transport_parameters.
pub open spec fn witness_ch_alpn(a: u8, b: u8) -> Seq<u8> {
    seq![
        3u8, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 2, 0x13, 1, 1, 0, 0, 47,
        0, 43, 0, 3, 2, 3, 4,
        0, 13, 0, 4, 0, 2, 4, 3,
        0, 10, 0, 4, 0, 2, 0, 0x17,
        0, 51, 0, 7, 0, 5, 0, 0x17, 0, 1, 9,
        0, 16, 0, 5, 0, 3, 2, a, b,
        0, 57, 0, 0,
    ]
}

/// `witness_ch_alpn` offering h3.
pub open spec fn witness_ch() -> Seq<u8> {
    witness_ch_alpn(H3_ALPN[0], H3_ALPN[1])
}

/// `witness_ch`'s extensions, with supported_versions `sv`, key_share `ks` and ALPN name `a b`.
pub open spec fn witness_exts_alpn(sv: Seq<u8>, ks: Seq<u8>, a: u8, b: u8) -> Seq<SpecExt> {
    seq![
        SpecExt { ty: EXT_SUPPORTED_VERSIONS, data: sv },
        SpecExt { ty: EXT_SIGNATURE_ALGORITHMS, data: seq![0u8, 2, 4, 3] },
        SpecExt { ty: EXT_SUPPORTED_GROUPS, data: seq![0u8, 2, 0, 0x17] },
        SpecExt { ty: EXT_KEY_SHARE, data: ks },
        SpecExt { ty: EXT_ALPN, data: seq![0u8, 3, 2, a, b] },
        SpecExt { ty: EXT_QUIC_TRANSPORT_PARAMETERS, data: seq![] },
    ]
}

/// `witness_exts_alpn` offering h3.
pub open spec fn witness_exts(sv: Seq<u8>, ks: Seq<u8>) -> Seq<SpecExt> {
    witness_exts_alpn(sv, ks, H3_ALPN[0], H3_ALPN[1])
}

/// supported_versions {0x0304}.
pub open spec fn sv13() -> Seq<u8> {
    seq![2u8, 3, 4]
}

/// supported_versions {0x0303}: a TLS 1.2 offer.
pub open spec fn sv12() -> Seq<u8> {
    seq![2u8, 3, 3]
}

/// key_share with one one-octet share of secp256r1.
pub open spec fn ks_p256() -> Seq<u8> {
    seq![0u8, 5, 0, 0x17, 0, 1, 9]
}

/// An empty key_share: §9.2 permits it.
pub open spec fn ks_none() -> Seq<u8> {
    seq![0u8, 0]
}

/// `witness_ch`'s fields, with extensions `x`.
pub open spec fn witness_fields(x: Seq<SpecExt>) -> SpecChFields {
    SpecChFields {
        legacy_version: 0x0303,
        random: witness_ch().subrange(2, 34),
        legacy_session_id: seq![],
        cipher_suites: seq![TLS_AES_128_GCM_SHA256],
        compression: seq![0u8],
        exts: Some(x),
    }
}

/// The witness's vectors parse to the lists their names say.
proof fn lemma_witness_lists()
    ensures
        rfc_versions(sv13()) == Some(seq![0x0304u16]),
        rfc_versions(sv12()) == Some(seq![0x0303u16]),
        rfc_sig_schemes(seq![0u8, 2, 4, 3]) == Some(seq![ECDSA_SECP256R1_SHA256]),
        rfc_groups(seq![0u8, 2, 0, 0x17]) == Some(seq![SECP256R1]),
        rfc_key_shares(ks_p256()) == Some(seq![SpecKeyShare { group: SECP256R1, key_exchange: seq![9u8] }]),
        rfc_key_shares(ks_none()) == Some(Seq::<SpecKeyShare>::empty()),
        rfc_alpn(seq![0u8, 3, 2, H3_ALPN[0], H3_ALPN[1]]) == Some(seq![H3_ALPN@]),
{
    assert(rfc_versions(seq![2u8, 3, 4]) == Some(seq![0x0304u16])) by (compute);
    assert(rfc_versions(seq![2u8, 3, 3]) == Some(seq![0x0303u16])) by (compute);
    assert(rfc_sig_schemes(seq![0u8, 2, 4, 3]) == Some(seq![ECDSA_SECP256R1_SHA256])) by (compute);
    assert(rfc_groups(seq![0u8, 2, 0, 0x17]) == Some(seq![SECP256R1])) by (compute);
    assert(rfc_key_shares(seq![0u8, 5, 0, 0x17, 0, 1, 9]) == Some(
        seq![SpecKeyShare { group: SECP256R1, key_exchange: seq![9u8] }],
    )) by (compute);
    assert(rfc_key_shares(seq![0u8, 0]) == Some(Seq::<SpecKeyShare>::empty())) by (compute);
    lemma_alpn_one(H3_ALPN[0], H3_ALPN[1]);
    assert(H3_ALPN@ =~= seq![H3_ALPN[0], H3_ALPN[1]]);
}

/// The data `witness_exts` holds for type `ty`.
pub open spec fn witness_find(sv: Seq<u8>, ks: Seq<u8>, ty: u16) -> Option<Seq<u8>> {
    if ty == EXT_SUPPORTED_VERSIONS {
        Some(sv)
    } else if ty == EXT_SIGNATURE_ALGORITHMS {
        Some(seq![0u8, 2, 4, 3])
    } else if ty == EXT_SUPPORTED_GROUPS {
        Some(seq![0u8, 2, 0, 0x17])
    } else if ty == EXT_KEY_SHARE {
        Some(ks)
    } else if ty == EXT_ALPN {
        Some(seq![0u8, 3, 2, H3_ALPN[0], H3_ALPN[1]])
    } else if ty == EXT_QUIC_TRANSPORT_PARAMETERS {
        Some(seq![])
    } else {
        None
    }
}

/// What a rule finds in `witness_exts`, and in it with `t`, of another type, added; both have distinct types.
proof fn lemma_witness_find(sv: Seq<u8>, ks: Seq<u8>, t: SpecExt)
    requires
        forall|i: int| 0 <= i < 6 ==> #[trigger] witness_exts(sv, ks)[i].ty != t.ty,
    ensures
        ({
            let x = witness_exts(sv, ks);
            let y = x.push(t);
            &&& forall|ty: u16| #[trigger] spec_find(x, ty) == witness_find(sv, ks, ty)
            &&& forall|ty: u16| #[trigger]
                spec_find(y, ty) == if ty == t.ty {
                    Some(t.data)
                } else {
                    witness_find(sv, ks, ty)
                }
            &&& !rfc_any_version_ch_dup_ext_abort(x) && !rfc_any_version_ch_dup_ext_abort(y)
        }),
{
    let x = witness_exts(sv, ks);
    let y = x.push(t);
    assert forall|ty: u16| #[trigger] spec_find(x, ty) == witness_find(sv, ks, ty) by {
        reveal_with_fuel(spec_find, 8);
    }
    assert forall|ty: u16| #[trigger]
        spec_find(y, ty) == if ty == t.ty {
            Some(t.data)
        } else {
            witness_find(sv, ks, ty)
        } by {
        reveal_with_fuel(spec_find, 8);
    }
}

/// The content rules, one ClientHello inside and one outside each scope. `t` is an extension of a type this server does
/// not recognize, `e` any alert:
/// - the conforming hello, the same with `t` added, with an empty key_share (§9.2 permits it) or with legacy_version
///   0x0301 allow no alert;
/// - legacy_version 0x0300 allows protocol_version alone;
/// - a non-null compression allows illegal_parameter alone, and in a TLS 1.2 offer protocol_version alone;
/// - a cookie allows illegal_parameter alone; a session id PROTOCOL_VIOLATION alone, and in a TLS 1.2 offer
///   protocol_version alone.
#[verifier::spinoff_prover]
proof fn lemma_rfc_server_ch_fields_abort_rejects(t: SpecExt, ck: Seq<u8>, e: u64)
    requires
        t.ty == 0x0a0a || t.ty == EXT_PADDING || t.ty >= 0x1000,
        rfc_cookie_ok(ck),
    ensures
        ({
            let x = witness_exts(sv13(), ks_p256());
            let f = witness_fields(x);
            let old = witness_fields(witness_exts(sv12(), ks_p256()));
            &&& !rfc_server_ch_fields_abort(f, e)
            &&& !rfc_server_ch_fields_abort(witness_fields(x.push(t)), e)
            &&& !rfc_server_ch_fields_abort(witness_fields(witness_exts(sv13(), ks_none())), e)
            &&& !rfc_server_ch_fields_abort(SpecChFields { legacy_version: 0x0301, ..f }, e)
            &&& rfc_server_ch_fields_abort(SpecChFields { legacy_version: 0x0300, ..f }, e) == (e
                == ALERT_PROTOCOL_VERSION)
            &&& rfc_server_ch_fields_abort(SpecChFields { compression: seq![1u8, 0], ..f }, e) == (e
                == ALERT_ILLEGAL_PARAMETER)
            &&& rfc_server_ch_fields_abort(SpecChFields { compression: seq![1u8, 0], ..old }, e) == (e
                == ALERT_PROTOCOL_VERSION)
            &&& rfc_server_ch_fields_abort(witness_fields(x.push(SpecExt { ty: EXT_COOKIE, data: ck })), e) == (e
                == ALERT_ILLEGAL_PARAMETER)
            &&& rfc_server_ch_fields_abort(SpecChFields { legacy_session_id: seq![7u8], ..f }, e) == (e
                == PROTOCOL_VIOLATION)
            &&& rfc_server_ch_fields_abort(SpecChFields { legacy_session_id: seq![7u8], ..old }, e) == (e
                == ALERT_PROTOCOL_VERSION)
        }),
{
    hide(spec_find);
    hide(rfc_versions);
    hide(rfc_sig_schemes);
    hide(rfc_groups);
    hide(rfc_key_shares);
    hide(rfc_alpn);
    hide(rfc_cookie_ok);
    lemma_witness_lists();
    assert(seq![0x0304u16][0] == TLS13);
    assert(!seq![0x0303u16].contains(TLS13));
    assert(seq![1u8, 0].len() != seq![0u8].len());
    lemma_witness_find(sv13(), ks_p256(), t);
    lemma_witness_find(sv13(), ks_p256(), SpecExt { ty: EXT_COOKIE, data: ck });
    lemma_witness_find(sv13(), ks_none(), t);
    lemma_witness_find(sv12(), ks_p256(), t);
}

/// The negotiation rules. The server has one ECDSA chain whose certificate signature is `s`, `e` is any alert:
/// - a certificate signature the client did not offer allows no alert unless it is SHA-1, then handshake_failure alone;
/// - secp256r1 listed without a share allows none on the first ClientHello (a HelloRetryRequest is owed), and
///   illegal_parameter alone on the one that answers it;
/// - without TLS_AES_128_GCM_SHA256, handshake_failure alone.
#[verifier::spinoff_prover]
proof fn lemma_rfc_server_negotiate_abort_rejects(c: SpecCertChain, s: u16, h: bool, e: u64)
    requires
        c.key is EcdsaP256,
        c.chain_schemes == seq![s],
        s != ECDSA_SECP256R1_SHA256,
    ensures
        ({
            let f = witness_fields(witness_exts(sv13(), ks_p256()));
            let g = witness_fields(witness_exts(sv13(), ks_none()));
            let ok = c.chain_schemes[0] != 0x0201 && s != 0x0202 && s != 0x0203;
            &&& rfc_server_negotiate_abort(seq![c], f, h, e) == (!ok && e == ALERT_HANDSHAKE_FAILURE)
            &&& ok ==> !rfc_server_negotiate_abort(seq![c], g, false, e)
            &&& ok ==> rfc_server_negotiate_abort(seq![c], g, true, e) == (e == ALERT_ILLEGAL_PARAMETER)
            &&& rfc_server_negotiate_abort(seq![c], SpecChFields { cipher_suites: seq![0x1302u16], ..f }, h, e) == (e
                == ALERT_HANDSHAKE_FAILURE)
        }),
{
    hide(spec_find);
    hide(rfc_versions);
    hide(rfc_sig_schemes);
    hide(rfc_groups);
    hide(rfc_key_shares);
    hide(rfc_alpn);
    let t = SpecExt { ty: 0x0a0a, data: seq![] };
    let cfg = seq![c];
    lemma_witness_lists();
    lemma_witness_find(sv13(), ks_p256(), t);
    lemma_witness_find(sv13(), ks_none(), t);
    assert(cfg[0] == c);
    assert(seq![ECDSA_SECP256R1_SHA256][0] == ECDSA_SECP256R1_SHA256);
    assert(seq![SECP256R1][0] == SECP256R1);
    assert(seq![H3_ALPN@][0] == H3_ALPN@);
    assert(seq![TLS_AES_128_GCM_SHA256][0] == TLS_AES_128_GCM_SHA256);
    assert(c.chain_schemes[0] == s);
    let x = witness_exts(sv13(), ks_p256());
    let y = witness_exts(sv13(), ks_none());
    assert(rfc_server_chain_sendable(cfg[0], x) == !rfc_sha1_scheme(s));
    assert(rfc_server_chain_sendable(cfg[0], y) == !rfc_sha1_scheme(s));
}

/// End to end on bytes: `witness_ch`, a ClientHello every rule accepts, is accepted by `rfc_client_hello` and
/// `rfc_negotiate`, since any error of theirs would be in scope. A check added there that refuses it fails here too
/// (named for the uncalled-lemma gate: the rules refuse none of it).
proof fn lemma_witness_ch_rejects(c: SpecCertChain, h: bool)
    requires
        c.key is EcdsaP256,
        c.chain_schemes == seq![RSA_PSS_RSAE_SHA256],
    ensures
        rfc_client_hello(witness_ch()) matches Ok(ch) && rfc_negotiate(ch, seq![c], h) is Ok,
{
    hide(rfc_client_hello);
    hide(rfc_ch_fields);
    hide(rfc_negotiate);
    hide(rfc_server_ch_fields_abort);
    hide(rfc_server_negotiate_abort);
    hide(witness_ch);
    hide(witness_exts);
    hide(witness_fields);
    let ck = seq![0u8, 1, 9];
    assert(rfc_cookie_ok(seq![0u8, 1, 9])) by (compute);
    lemma_witness_parse();
    if let Err(e) = rfc_client_hello(witness_ch()) {
        lemma_ch_fields_scope(witness_ch(), e);
        lemma_rfc_server_ch_fields_abort_rejects(SpecExt { ty: 0x0a0a, data: seq![] }, ck, e);
    } else {
        let ch = rfc_client_hello(witness_ch())->Ok_0;
        if let Err(e) = rfc_negotiate(ch, seq![c], h) {
            lemma_negotiate_scope(witness_ch(), ch, seq![c], h, e);
            lemma_rfc_server_negotiate_abort_rejects(c, RSA_PSS_RSAE_SHA256, h, e);
        }
    }
}

/// The names' octets are parameters: `by (compute)` does not evaluate `H3_ALPN`.
proof fn lemma_alpn_one(a: u8, b: u8)
    ensures
        rfc_alpn(seq![0u8, 3, 2, a, b]) == Some(seq![seq![a, b]]),
{
    assert(rfc_alpn(seq![0u8, 3, 2, a, b]) == Some(seq![seq![a, b]])) by (compute);
}

proof fn lemma_witness_parse_alpn(a: u8, b: u8)
    ensures
        rfc_ch_fields(witness_ch_alpn(a, b)) == Some(
            SpecChFields {
                legacy_version: 0x0303,
                random: witness_ch_alpn(a, b).subrange(2, 34),
                legacy_session_id: seq![],
                cipher_suites: seq![TLS_AES_128_GCM_SHA256],
                compression: seq![0u8],
                exts: Some(witness_exts_alpn(sv13(), ks_p256(), a, b)),
            },
        ),
{
    assert(rfc_ch_fields(witness_ch_alpn(a, b)) == Some(
        SpecChFields {
            legacy_version: 0x0303,
            random: witness_ch_alpn(a, b).subrange(2, 34),
            legacy_session_id: seq![],
            cipher_suites: seq![TLS_AES_128_GCM_SHA256],
            compression: seq![0u8],
            exts: Some(witness_exts_alpn(sv13(), ks_p256(), a, b)),
        },
    )) by (compute);
}

proof fn lemma_witness_parse()
    ensures
        rfc_ch_fields(witness_ch()) == Some(witness_fields(witness_exts(sv13(), ks_p256()))),
{
    hide(rfc_ch_fields);
    hide(witness_ch_alpn);
    hide(witness_exts_alpn);
    lemma_witness_parse_alpn(H3_ALPN[0], H3_ALPN[1]);
}

/// The second-ClientHello rule: changing key_shares, or adding an extension §4.1.2 excepts, is no change; adding any
/// other extension, or another random, is.
proof fn lemma_rfc_after_hrr_ch_changed_abort_rejects(
    c: SpecClientHello,
    ks: Option<Seq<SpecKeyShare>>,
    r: Seq<u8>,
    x: Seq<SpecExt>,
    t: SpecExt,
)
    ensures
        rfc_after_hrr_ch_changed_abort(c, x, SpecClientHello { key_shares: ks, ..c }, x.push(t))
            == !rfc_ch2_exempt_ext(t.ty),
        !rfc_after_hrr_ch_changed_abort(c, x, SpecClientHello { key_shares: ks, ..c }, x),
        r != c.random ==> rfc_after_hrr_ch_changed_abort(c, x, SpecClientHello { random: r, ..c }, x),
{
    reveal(Seq::filter);
    assert(x.push(t).drop_last() =~= x);
    assert(rfc_ch2_fixed_exts(x).push(t).len() != rfc_ch2_fixed_exts(x).len());
}

/// The flight rules on a valid secp256r1 exchange, when our key signs: no alert, whatever the shared secret (the
/// all-zero abort is X25519's and X448's). With an invalid peer point, illegal_parameter alone.
proof fn lemma_rfc_server_flight_abort_rejects(key: SpecSigningKey, peer: Seq<u8>, rand: Seq<u8>, e: u64)
    requires
        rand.subrange(0, 32) != HRR_RANDOM@,
        spec_p256_public_key(rand.subrange(32, 64)) is Some,
        forall|th: Seq<u8>| #[trigger] spec_cv_signature(key, th, rand.subrange(64, 96)) is Some,
    ensures
        rfc_server_flight_abort(key, SECP256R1, peer, rand, e) == (spec_p256_ecdh(rand.subrange(32, 64), peer) is None
            && e == ALERT_ILLEGAL_PARAMETER),
{
    hide(spec_p256_public_key);
    hide(spec_p256_ecdh);
    hide(spec_cv_signature);
    hide(flight_kx_allowed_err);
    lemma_secp256r1_kx(rand.subrange(0, 32), rand.subrange(32, 64), peer, e);
}

/// `flight_kx_allowed_err` on secp256r1, our random and scalar good.
proof fn lemma_secp256r1_kx(random: Seq<u8>, d: Seq<u8>, peer: Seq<u8>, e: u64)
    requires
        random != HRR_RANDOM@,
        spec_p256_public_key(d) is Some,
    ensures
        flight_kx_allowed_err(SECP256R1, random, d, peer, e) == (spec_p256_ecdh(d, peer) is None && e
            == ALERT_ILLEGAL_PARAMETER),
{
    hide(spec_p256_public_key);
    hide(spec_p256_ecdh);
}

/// The Finished and framing rules: the expected verify_data allows no alert, another 32 bytes decrypt_error alone,
/// another length decode_error alone; a message of 4096 bytes, header included, never CRYPTO_BUFFER_EXCEEDED, one of
/// 4097 does.
proof fn lemma_rfc_server_message_rejects(vd: Seq<u8>, b: Seq<u8>, e: u64)
    requires
        vd.len() == 32,
    ensures
        rfc_sha256_client_finished_abort(b, vd, e) == (b != vd && e == if b.len() == 32 {
            ALERT_DECRYPT_ERROR
        } else {
            ALERT_DECODE_ERROR
        }),
        !rfc_quic_over_4096_abort(seq![1u8, 0, 0x0f, 0xfc]),
        rfc_quic_over_4096_abort(seq![1u8, 0, 0x0f, 0xfd]),
        !rfc_tls13_server_type_abort(seq![HT_FINISHED], HT_FINISHED),
        rfc_tls13_server_type_abort(seq![HT_CLIENT_HELLO], HT_FINISHED),
{
    assert(!rfc_quic_over_4096_abort(seq![1u8, 0, 0x0f, 0xfc])) by (compute);
    assert(rfc_quic_over_4096_abort(seq![1u8, 0, 0x0f, 0xfd])) by (compute);
}

} // verus!
