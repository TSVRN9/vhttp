//! Clause C of the master theorem: the TLS 1.3 server handshake is RFC 8446's, over QUIC (RFC 9001). `SpecHsWire` is what
//! crossed TLS's boundary, and `rfc8446_server` says what RFC 8446 asks of a server given those bytes and the server's
//! configuration, naming nothing of our state machine. It is a function of the bytes received up to the server's own
//! choices (which allowed chain), so it reads both ways: what a rule refuses is refused with that rule's alert, and
//! what no rule refuses is answered. The refusal rules are rfc_scope.rs's, the grammars of what we send
//! rfc8446_sent.rs's. The proof is in rfc8446_inv.rs.
#[allow(unused_imports)]
use crate::api_spec::*;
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
use crate::hkdf_label::*;
#[allow(unused_imports)]
use crate::negotiate::*;
#[allow(unused_imports)]
use crate::rfc8446_sent::*;
#[allow(unused_imports)]
use crate::rfc_scope::*;
#[allow(unused_imports)]
use crate::schedule::*;
#[allow(unused_imports)]
use crate::sign::*;
#[allow(unused_imports)]
use crypto::p256::*;
#[allow(unused_imports)]
use crypto::sha256::*;
use vstd::prelude::*;

verus! {

// =============================================================================
// What crossed the boundary
// =============================================================================

/// How the handshake stands: still open, complete (the client's Finished verified), or ended by the alert.
pub enum SpecHsOut {
    Open,
    Done,
    Alert(u64),
}

/// The handshake seen from outside. It stops at the alert (RFC 8446 §6.2: nothing is sent or received after it).
pub struct SpecHsWire {
    /// The CRYPTO bytes received, in stream order: Initial, Handshake, 1-RTT.
    pub rx_i: Seq<u8>,
    pub rx_h: Seq<u8>,
    pub rx_1: Seq<u8>,
    /// The CRYPTO bytes sent: Initial, Handshake, 1-RTT.
    pub tx_i: Seq<u8>,
    pub tx_h: Seq<u8>,
    pub tx_1: Seq<u8>,
    /// The traffic secrets given to QUIC, (client, server): handshake, application.
    pub hs: Option<(Seq<u8>, Seq<u8>)>,
    pub ap: Option<(Seq<u8>, Seq<u8>)>,
    /// The client's quic_transport_parameters, given to QUIC.
    pub peer_tp: Option<Seq<u8>>,
    /// The random bytes drawn for the flight (the last call's until there is one): [0..32] the ServerHello random,
    /// [32..64] the ephemeral private key, [64..96] the signature's salt.
    pub draw: Seq<u8>,
    /// How much had been received at Initial when the handshake secrets were given to QUIC, and at Handshake when the
    /// handshake completed: what came later came to a level that had ended.
    pub end_i: nat,
    pub end_h: nat,
    /// Something was given to QUIC twice or out of order (`wire_event`), which the fields above would not show.
    pub bad: bool,
    pub out: SpecHsOut,
}

pub open spec fn wire_start() -> SpecHsWire {
    SpecHsWire {
        rx_i: seq![],
        rx_h: seq![],
        rx_1: seq![],
        tx_i: seq![],
        tx_h: seq![],
        tx_1: seq![],
        hs: None,
        ap: None,
        peer_tp: None,
        draw: seq![],
        end_i: 0,
        end_h: 0,
        bad: false,
        out: SpecHsOut::Open,
    }
}

/// One thing given to QUIC. In order (`bad` else): the ServerHello, the handshake secrets, the rest of the flight, the
/// application secrets, completion; the secrets of a level and the client's parameters once.
pub open spec fn wire_event(w: SpecHsWire, e: SpecTlsEvent) -> SpecHsWire {
    match e {
        SpecTlsEvent::Send { level: Level::Initial, data } => SpecHsWire {
            tx_i: w.tx_i + data,
            bad: w.bad || w.hs is Some,
            ..w
        },
        SpecTlsEvent::Send { level: Level::Handshake, data } => SpecHsWire {
            tx_h: w.tx_h + data,
            bad: w.bad || w.hs is None || w.ap is Some,
            ..w
        },
        SpecTlsEvent::Send { level: Level::OneRtt, data } => SpecHsWire { tx_1: w.tx_1 + data, ..w },
        SpecTlsEvent::Secrets { level: Level::Initial, .. } => SpecHsWire { bad: true, ..w },
        SpecTlsEvent::Secrets { level: Level::Handshake, client, server } => SpecHsWire {
            hs: Some((client, server)),
            end_i: w.rx_i.len(),
            bad: w.bad || w.hs is Some || w.tx_i.len() == 0,
            ..w
        },
        SpecTlsEvent::Secrets { level: Level::OneRtt, client, server } => SpecHsWire {
            ap: Some((client, server)),
            bad: w.bad || w.ap is Some || w.tx_h.len() == 0,
            ..w
        },
        SpecTlsEvent::PeerParams(p) => SpecHsWire { peer_tp: Some(p), bad: w.bad || w.peer_tp is Some, ..w },
        SpecTlsEvent::Complete => SpecHsWire {
            out: SpecHsOut::Done,
            end_h: w.rx_h.len(),
            bad: w.bad || !(w.out is Open) || w.ap is None,
            ..w
        },
    }
}

pub open spec fn wire_events(w: SpecHsWire, evs: Seq<SpecTlsEvent>) -> SpecHsWire
    decreases evs.len(),
{
    if evs.len() == 0 {
        w
    } else {
        wire_event(wire_events(w, evs.drop_last()), evs.last())
    }
}

/// `data` arrives at `level`, with `rand` drawn for the call.
pub open spec fn wire_rx(w: SpecHsWire, level: Level, data: Seq<u8>, rand: Seq<u8>) -> SpecHsWire {
    let w = SpecHsWire { draw: if w.tx_h.len() == 0 { rand } else { w.draw }, ..w };
    match level {
        Level::Initial => SpecHsWire { rx_i: w.rx_i + data, ..w },
        Level::Handshake => SpecHsWire { rx_h: w.rx_h + data, ..w },
        Level::OneRtt => SpecHsWire { rx_1: w.rx_1 + data, ..w },
    }
}

/// One call: `data` received at `level`, answered by `r`.
pub open spec fn wire_step(
    w: SpecHsWire,
    level: Level,
    data: Seq<u8>,
    rand: Seq<u8>,
    r: Result<Seq<SpecTlsEvent>, u64>,
) -> SpecHsWire {
    if w.out is Alert {
        w
    } else {
        match r {
            Ok(evs) => wire_events(wire_rx(w, level, data, rand), evs),
            Err(e) => SpecHsWire { out: SpecHsOut::Alert(e), ..wire_rx(w, level, data, rand) },
        }
    }
}

// =============================================================================
// The ClientHellos: what is refused, and what a HelloRetryRequest answers
// =============================================================================

/// An alert some rule gives this ClientHello body (`after_hrr`: it answers our HelloRetryRequest). Nothing is negotiated
/// from a ClientHello its own rules refuse, so theirs is the alert: protocol_version for a client without TLS 1.3
/// (RFC 8446 §D.2), missing_extension (§9.2), decode_error (§6).
pub open spec fn rfc_hello_refused(cfg: Seq<SpecCertChain>, body: Seq<u8>, after_hrr: bool, e: u64) -> bool {
    match rfc_ch_fields(body) {
        None => e == ALERT_DECODE_ERROR,
        Some(f) => {
            ||| rfc_server_ch_fields_abort(f, e)
            ||| (forall|d: u64| !rfc_server_ch_fields_abort(f, d)) && rfc_server_negotiate_abort(cfg, f, after_hrr, e)
        },
    }
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.2
//# In that case, the client MUST send the same
//# ClientHello without modification, except as follows:
// scope: In that case: `f2` answers the HelloRetryRequest that `f1` was answered with.
/// The second ClientHello `f2` changes something of the first that §4.1.2 does not except. (A changed legacy_version is
/// let through: the field is not used, and the RFC asks no server to check it.)
pub open spec fn rfc_second_hello_changed(f1: SpecChFields, f2: SpecChFields) -> bool {
    ||| f1.random != f2.random
    ||| f1.legacy_session_id != f2.legacy_session_id
    ||| f1.cipher_suites != f2.cipher_suites
    ||| rfc_ch2_fixed_exts(rfc_ch_exts(f1)) != rfc_ch2_fixed_exts(rfc_ch_exts(f2))
}

/// The key_exchange of a secp256r1 KeyShareEntry of the client's.
pub open spec fn rfc_p256_offer(f: SpecChFields, peer: Seq<u8>) -> bool {
    rfc_ch_shares(rfc_ch_exts(f)).contains(SpecKeyShare { group: SECP256R1, key_exchange: peer })
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.1
//# If the server selects an (EC)DHE group and the client did not offer a
//# compatible "key_share" extension in the initial ClientHello, the
//# server MUST respond with a HelloRetryRequest (Section 4.1.4) message.
/// For a ClientHello no rule refuses, which therefore lists secp256r1.
pub open spec fn rfc_needs_retry(f: SpecChFields) -> bool {
    forall|peer: Seq<u8>| !rfc_p256_offer(f, peer)
}

// =============================================================================
// What the server sends
// =============================================================================

/// The content of an extension of type `ty`, given that `x` holds one of each type at most.
pub open spec fn rfc_ext_is(x: Seq<SpecExt>, ty: u16, d: Seq<u8>) -> bool {
    x.contains(SpecExt { ty, data: d })
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2
//# Implementations MUST NOT send extension responses if the remote
//# endpoint did not send the corresponding extension requests, with the
//# exception of the "cookie" extension in the HelloRetryRequest.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2
//# There MUST NOT be more than one extension of the
//# same type in a given extension block.
/// The extensions `x` we send are answers to the client's `asked`, one of each type.
pub open spec fn rfc_answers(x: Seq<SpecExt>, asked: Seq<SpecExt>) -> bool {
    &&& !rfc_any_version_ch_dup_ext_abort(x)
    &&& forall|i: int| 0 <= i < x.len() ==> spec_find(asked, (#[trigger] x[i]).ty) is Some
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.3
//# In TLS 1.3, the TLS server indicates
//# its version using the "supported_versions" extension
//# (Section 4.2.1), and the legacy_version field MUST be set to
//# 0x0303, which is the version number for TLS 1.2.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.3
//# legacy_compression_method:  A single byte which MUST have the
//# value 0.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.1
//# A server which negotiates TLS 1.3 MUST respond by sending a
//# "supported_versions" extension containing the selected version value
//# (0x0304).
/// What a ServerHello and a HelloRetryRequest share: the versions, the session id echoed, a suite the client offered,
/// no compression, and exactly two extensions, supported_versions and key_share with content `share`.
pub open spec fn rfc_hello_common(h: SpecServerHello, f: SpecChFields, share: Seq<u8>) -> bool {
    &&& h.legacy_version == 0x0303
    &&& h.legacy_session_id_echo == f.legacy_session_id
    &&& h.cipher_suite == TLS_AES_128_GCM_SHA256
    &&& f.cipher_suites.contains(h.cipher_suite)
    &&& h.legacy_compression_method == 0
    &&& h.extensions.len() == 2
    &&& rfc_answers(h.extensions, rfc_ch_exts(f))
    &&& rfc_ext_is(h.extensions, EXT_KEY_SHARE, share)
    &&& exists|v: Seq<u8>| #[trigger] rfc_ext_is(h.extensions, EXT_SUPPORTED_VERSIONS, v) && rfc_u16_exact(v) == Some(
        TLS13,
    )
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.4
//# The server's extensions MUST contain "supported_versions".
/// The whole of `b` is the HelloRetryRequest for secp256r1 that answers `f`. It has no cookie.
pub open spec fn rfc_hello_retry(b: Seq<u8>, f: SpecChFields) -> bool {
    rfc_hs_msg(b, HT_SERVER_HELLO) matches Some((body, rest)) && rest.len() == 0 && (rfc_server_hello(body) matches Some(
        h,
    ) && h.random == HRR_RANDOM@ && exists|share: Seq<u8>| #[trigger]
        rfc_hello_common(h, f, share) && rfc_u16_exact(share) == Some(SECP256R1))
}

/// The whole of `b` is the ServerHello that answers `f` with `random` and the secp256r1 public key `pk`.
pub open spec fn rfc_server_hello_msg(b: Seq<u8>, f: SpecChFields, random: Seq<u8>, pk: Seq<u8>) -> bool {
    rfc_hs_msg(b, HT_SERVER_HELLO) matches Some((body, rest)) && rest.len() == 0 && (rfc_server_hello(body) matches Some(
        h,
    ) && h.random == random && random != HRR_RANDOM@ && exists|share: Seq<u8>| #[trigger]
        rfc_hello_common(h, f, share) && rfc_sh_key_share(share) == Some(
            SpecKeyShare { group: SECP256R1, key_exchange: pk },
        ))
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.3.1
//# In all handshakes, the server MUST send the EncryptedExtensions
//# message immediately after the ServerHello message.
//= https://www.rfc-editor.org/rfc/rfc9001#section-8.2
//# Endpoints MUST send the quic_transport_parameters extension;
/// EncryptedExtensions: h3 selected by ALPN, our transport parameters, nothing else.
pub open spec fn rfc_ee_content(body: Seq<u8>, f: SpecChFields, tp: Seq<u8>) -> bool {
    rfc_encrypted_extensions(body) matches Some(x) && {
        &&& x.len() == 2
        &&& rfc_answers(x, rfc_ch_exts(f))
        &&& rfc_ext_is(x, EXT_QUIC_TRANSPORT_PARAMETERS, tp)
        &&& exists|a: Seq<u8>| #[trigger] rfc_ext_is(x, EXT_ALPN, a) && rfc_alpn(a) == Some(seq![H3_ALPN@])
    }
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2
//# The server's certificate_list MUST always be non-empty.
/// Certificate: chain `c`, no request context (none was requested), no extension in any entry.
pub open spec fn rfc_cert_content(body: Seq<u8>, c: SpecCertChain) -> bool {
    rfc_certificate(body) matches Some((ctx, l)) && {
        &&& ctx.len() == 0
        &&& l.len() == c.der.len() > 0
        &&& forall|i: int| 0 <= i < l.len() ==> (#[trigger] l[i]).0 == c.der[i] && l[i].1.len() == 0
    }
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.3
//# If the CertificateVerify message is sent by a server, the signature
//# algorithm MUST be one offered in the client's "signature_algorithms"
//# extension unless no valid certificate chain can be produced without
//# unsupported algorithms (see Section 4.2.3).
/// CertificateVerify: the signature by `c`'s key, with its scheme, which the client offered, over the transcript `t`
/// (`spec_cv_content`: 64 spaces, the server's context string, a zero, the transcript's hash).
pub open spec fn rfc_cv_content(body: Seq<u8>, f: SpecChFields, c: SpecCertChain, t: Seq<u8>, salt: Seq<u8>) -> bool {
    rfc_certificate_verify(body) matches Some((scheme, sig)) && {
        &&& scheme == key_scheme(c.key)
        &&& rfc_ch_sig_algs(rfc_ch_exts(f)).contains(scheme)
        &&& spec_cv_signature(c.key, spec_sha256(t), salt) == Some(sig)
    }
}

/// The messages of the Handshake level, whole: `b` is EncryptedExtensions, Certificate, CertificateVerify, Finished in
/// this order and nothing else (§4.4: "in the order"). The bodies, and the bytes left after the first three.
pub struct SpecHsMsgs {
    pub ee: Seq<u8>,
    pub after_ee: Seq<u8>,
    pub cert: Seq<u8>,
    pub after_cert: Seq<u8>,
    pub cv: Seq<u8>,
    pub after_cv: Seq<u8>,
    pub fin: Seq<u8>,
}

pub open spec fn rfc_handshake_msgs(b: Seq<u8>, m: SpecHsMsgs) -> bool {
    &&& rfc_hs_msg(b, HT_ENCRYPTED_EXTENSIONS) == Some((m.ee, m.after_ee))
    &&& rfc_hs_msg(m.after_ee, HT_CERTIFICATE) == Some((m.cert, m.after_cert))
    &&& rfc_hs_msg(m.after_cert, HT_CERTIFICATE_VERIFY) == Some((m.cv, m.after_cv))
    &&& rfc_hs_msg(m.after_cv, HT_FINISHED) == Some((m.fin, Seq::<u8>::empty()))
}

/// `b` without its last bytes `tail`.
pub open spec fn upto(b: Seq<u8>, tail: Seq<u8>) -> Seq<u8> {
    b.take(b.len() - tail.len())
}

/// §7.1's secrets, (client, server), of handshake secret `s` over ClientHello...ServerHello `t`.
pub open spec fn rfc_hs_secrets(s: Seq<u8>, t: Seq<u8>) -> (Seq<u8>, Seq<u8>) {
    (spec_derive_secret(s, LABEL_C_HS@, t), spec_derive_secret(s, LABEL_S_HS@, t))
}

/// §7.1's application secrets over ClientHello...server Finished `t`.
pub open spec fn rfc_ap_secrets(s: Seq<u8>, t: Seq<u8>) -> (Seq<u8>, Seq<u8>) {
    (spec_derive_secret(spec_master_secret(s), LABEL_C_AP@, t), spec_derive_secret(spec_master_secret(s), LABEL_S_AP@, t))
}

/// The server's flight, with chain `c` and the client's share `peer`: ServerHello `hello` at Initial, the rest at
/// Handshake, each message over the transcript before it; the secrets; and `vd`, the only client Finished that will be
/// accepted. `t0` is the transcript up to the ClientHello `f` it answers.
pub open spec fn rfc_flight(
    c: SpecCertChain,
    tp: Seq<u8>,
    w: SpecHsWire,
    hello: Seq<u8>,
    t0: Seq<u8>,
    f: SpecChFields,
    peer: Seq<u8>,
    m: SpecHsMsgs,
    vd: Seq<u8>,
) -> bool {
    let key = w.draw.subrange(32, 64);
    let t1 = t0 + hello;
    let t4 = t1 + w.tx_h;
    &&& w.draw.len() == TLS_RAND_LEN
    &&& spec_p256_public_key(key) matches Some(pk) && rfc_server_hello_msg(hello, f, w.draw.subrange(0, 32), pk)
    &&& spec_p256_ecdh(key, peer) matches Some(z) && {
        let s = spec_handshake_secret(z);
        &&& w.hs == Some(rfc_hs_secrets(s, t1))
        &&& rfc_handshake_msgs(w.tx_h, m)
        &&& rfc_ee_content(m.ee, f, tp)
        &&& rfc_cert_content(m.cert, c)
        &&& rfc_cv_content(m.cv, f, c, t1 + upto(w.tx_h, m.after_cert), w.draw.subrange(64, 96))
        &&& m.fin == spec_verify_data(rfc_hs_secrets(s, t1).1, t1 + upto(w.tx_h, m.after_cv))
        &&& w.ap == Some(rfc_ap_secrets(s, t4))
        &&& vd == spec_verify_data(rfc_hs_secrets(s, t1).0, t4)
    }
    &&& w.peer_tp is Some && w.peer_tp == spec_find(rfc_ch_exts(f), EXT_QUIC_TRANSPORT_PARAMETERS)
}

/// The chain sent is one RFC 8446 lets us choose for the client's offer (`rfc_chain_choice`).
pub open spec fn rfc_flight_chain(cfg: Seq<SpecCertChain>, f: SpecChFields, i: int) -> bool {
    rfc_chain_choice(cfg, rfc_ch_sig_algs(rfc_ch_exts(f)), rfc_ch_cert_sig_algs(rfc_ch_exts(f)), i)
}

/// Some flight answers `f`, and `vd` is the client Finished it asks for.
#[verifier::opaque]
pub open spec fn rfc_flight_sent(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    w: SpecHsWire,
    hello: Seq<u8>,
    t0: Seq<u8>,
    f: SpecChFields,
    vd: Seq<u8>,
) -> bool {
    exists|i: int, peer: Seq<u8>, m: SpecHsMsgs| #[trigger]
        rfc_flight_chain(cfg, f, i) && rfc_p256_offer(f, peer) && #[trigger] rfc_flight(
            cfg[i],
            tp,
            w,
            hello,
            t0,
            f,
            peer,
            m,
            vd,
        )
}

/// `hello`, `ee` and `cert` are whole messages that a flight with chain `c` would begin with.
pub open spec fn rfc_flight_begun(
    c: SpecCertChain,
    tp: Seq<u8>,
    w: SpecHsWire,
    f: SpecChFields,
    hello: Seq<u8>,
    ee: Seq<u8>,
    cert: Seq<u8>,
) -> bool {
    &&& spec_p256_public_key(w.draw.subrange(32, 64)) matches Some(pk) && rfc_server_hello_msg(
        hello,
        f,
        w.draw.subrange(0, 32),
        pk,
    )
    &&& rfc_hs_msg(ee, HT_ENCRYPTED_EXTENSIONS) matches Some((b, rest)) && rest.len() == 0 && rfc_ee_content(b, f, tp)
    &&& rfc_hs_msg(cert, HT_CERTIFICATE) matches Some((b, rest)) && rest.len() == 0 && rfc_cert_content(b, c)
}

/// Our key does not sign the CertificateVerify of the flight that would answer `f`, over that very transcript.
pub open spec fn rfc_flight_unsigned(
    c: SpecCertChain,
    tp: Seq<u8>,
    w: SpecHsWire,
    t0: Seq<u8>,
    f: SpecChFields,
) -> bool {
    exists|hello: Seq<u8>, ee: Seq<u8>, cert: Seq<u8>| #[trigger]
        rfc_flight_begun(c, tp, w, f, hello, ee, cert) && spec_cv_signature(
            c.key,
            spec_sha256(t0 + hello + ee + cert),
            w.draw.subrange(64, 96),
        ) is None
}

/// The alert when no flight can answer an acceptable ClientHello `f` (`t0`: the transcript up to it): the client's share
/// is no point of the curve (illegal_parameter), or our own draw or key failed (internal_error).
#[verifier::opaque]
pub open spec fn rfc_flight_refused(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    w: SpecHsWire,
    t0: Seq<u8>,
    f: SpecChFields,
    e: u64,
) -> bool {
    w.draw.len() == TLS_RAND_LEN && exists|i: int, peer: Seq<u8>| #[trigger]
        rfc_flight_chain(cfg, f, i) && #[trigger] rfc_p256_offer(f, peer) && {
            ||| flight_kx_allowed_err(SECP256R1, w.draw.subrange(0, 32), w.draw.subrange(32, 64), peer, e)
            ||| e == ALERT_INTERNAL_ERROR && rfc_flight_unsigned(cfg[i], tp, w, t0, f)
        }
}

// =============================================================================
// The whole handshake
// =============================================================================

/// Nothing was sent at Handshake and QUIC was given nothing.
pub open spec fn rfc_no_flight(w: SpecHsWire) -> bool {
    w.tx_h.len() == 0 && w.hs is None && w.ap is None && w.peer_tp is None
}

/// More of the ClientHello is awaited, at Initial. Bytes at any other level end the handshake.
pub open spec fn rfc_awaits_hello(w: SpecHsWire) -> bool {
    w.out == if w.rx_h.len() > 0 || w.rx_1.len() > 0 {
        SpecHsOut::Alert(ALERT_UNEXPECTED_MESSAGE)
    } else {
        SpecHsOut::Open
    }
}

/// Nothing is awaited but, before the client's Finished, more of it: the outcome is `out`, or unexpected_message once a
/// byte came to a level that awaits none (`stray`).
pub open spec fn rfc_nothing_else(w: SpecHsWire, stray: bool, out: SpecHsOut) -> bool {
    w.out == if stray {
        SpecHsOut::Alert(ALERT_UNEXPECTED_MESSAGE)
    } else {
        out
    }
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.4
//# Recipients of Finished messages MUST verify that the contents are
//# correct and if incorrect MUST terminate the connection with a
//# "decrypt_error" alert.
/// After the flight: the client's Finished is awaited at Handshake, and must be `vd`. A byte that comes to Initial after
/// the call that ended it, to Handshake after the call that completed the handshake, or to 1-RTT at all is refused. The
/// bytes after a level's last message in the call that brought it are not TLS's to refuse: QUIC closes the
/// connection on them when the keys change (RFC 9001 §4.1.3, PROTOCOL_VIOLATION).
pub open spec fn rfc_client_finished(w: SpecHsWire, vd: Seq<u8>) -> bool {
    let stray = w.rx_i.len() > w.end_i || w.rx_1.len() > 0;
    match rfc_next_message(w.rx_h, HT_FINISHED) {
        Err(e) => w.out == SpecHsOut::Alert(e),
        Ok(None) => rfc_nothing_else(w, stray, SpecHsOut::Open),
        Ok(Some(n)) => {
            let body = w.rx_h.subrange(4, n as int);
            if body == vd && body.len() == 32 {
                n <= w.end_h <= w.rx_h.len() && rfc_nothing_else(w, stray || w.rx_h.len() > w.end_h, SpecHsOut::Done)
            } else {
                w.out matches SpecHsOut::Alert(e) && rfc_sha256_client_finished_abort(body, vd, e)
            }
        },
    }
}

/// No flight can answer the acceptable ClientHello `f`: nothing of one is sent, only the alert.
pub open spec fn rfc_unanswerable(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    w: SpecHsWire,
    t0: Seq<u8>,
    f: SpecChFields,
) -> bool {
    rfc_no_flight(w) && (w.out matches SpecHsOut::Alert(e) && rfc_flight_refused(cfg, tp, w, t0, f, e))
}

/// The flight answers `f`, the last of the `used` bytes read at Initial, and then the client's Finished is awaited.
pub open spec fn rfc_answered(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    w: SpecHsWire,
    hello: Seq<u8>,
    t0: Seq<u8>,
    f: SpecChFields,
    used: nat,
) -> bool {
    &&& used <= w.end_i <= w.rx_i.len()
    &&& exists|vd: Seq<u8>| #[trigger] rfc_flight_sent(cfg, tp, w, hello, t0, f, vd) && rfc_client_finished(w, vd)
}

/// After the HelloRetryRequest that answered ClientHello1 `m1` (fields `f1`); `rest` is what came at Initial after it.
/// An alert in the call that brought `m1` sends no HelloRetryRequest.
pub open spec fn rfc_after_retry(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    w: SpecHsWire,
    m1: Seq<u8>,
    f1: SpecChFields,
    rest: Seq<u8>,
) -> bool {
    let sent = rfc_no_flight(w) && rfc_hello_retry(w.tx_i, f1);
    let none = rfc_no_flight(w) && (w.tx_i.len() == 0 || rfc_hello_retry(w.tx_i, f1));
    match rfc_next_message(rest, HT_CLIENT_HELLO) {
        Err(e) => none && w.out == SpecHsOut::Alert(e),
        Ok(None) => sent && rfc_awaits_hello(w),
        Ok(Some(n)) => {
            let m2 = rest.take(n as int);
            let changed = rfc_ch_fields(m2.skip(4)) matches Some(f2) && rfc_second_hello_changed(f1, f2);
            if changed || exists|e: u64| rfc_hello_refused(cfg, m2.skip(4), true, e) {
                none && (w.out matches SpecHsOut::Alert(e) && (rfc_hello_refused(cfg, m2.skip(4), true, e) || changed && e
                    == ALERT_ILLEGAL_PARAMETER))
            } else {
                let f2 = rfc_ch_fields(m2.skip(4))->Some_0;
                ||| exists|retry: Seq<u8>| #[trigger]
                    rfc_hello_retry(retry, f1) && (w.tx_i.len() == 0 || w.tx_i == retry) && rfc_unanswerable(
                        cfg,
                        tp,
                        w,
                        spec_message_hash(m1) + retry + m2,
                        f2,
                    )
                ||| exists|retry: Seq<u8>, hello: Seq<u8>| #[trigger]
                    (retry + hello) == w.tx_i && rfc_hello_retry(retry, f1) && rfc_answered(
                        cfg,
                        tp,
                        w,
                        hello,
                        spec_message_hash(m1) + retry + m2,
                        f2,
                        m1.len() + n,
                    )
            }
        },
    }
}

/// How many of the bytes `rx` received at Initial the ClientHellos take: the first, and once a HelloRetryRequest has to
/// answer it, the second.
pub open spec fn rfc_hellos_len(rx: Seq<u8>) -> nat {
    match rfc_next_message(rx, HT_CLIENT_HELLO) {
        Ok(Some(n)) => if rfc_needs_retry(rfc_ch_fields(rx.take(n as int).skip(4))->Some_0) {
            match rfc_next_message(rx.skip(n as int), HT_CLIENT_HELLO) {
                Ok(Some(n2)) => n + n2,
                _ => n,
            }
        } else {
            n
        },
        _ => 0,
    }
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-5.1
//# Implementations MUST verify that all messages
//# immediately preceding a key change align with a record boundary; if
//# not, then they MUST terminate the connection with an
//# "unexpected_message" alert.
//= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.3
//# When TLS
//# provides keys for a higher encryption level, if there is data from
//# a previous encryption level that TLS has not consumed, this MUST
//# be treated as a connection error of type PROTOCOL_VIOLATION.
// scope: When an endpoint receives a QUIC packet containing a CRYPTO frame from the network: the bytes TLS was given came in such frames.
/// Every level that has ended ended with its last message: no byte came after the ClientHello the flight answers, nor after
/// the client's Finished. QUIC has no records: an open connection stands for the check (`quictls`), and RFC 9001 gives the
/// error its code.
pub open spec fn rfc_levels_read(w: SpecHsWire) -> bool {
    &&& w.hs is Some ==> w.rx_i.len() == rfc_hellos_len(w.rx_i)
    &&& w.out is Done ==> rfc_next_message(w.rx_h, HT_FINISHED) == Ok::<Option<nat>, u64>(Some(w.rx_h.len()))
}

/// Clause C: everything received, sent and derived is what RFC 8446 asks of a server with configuration `cfg` and
/// transport parameters `tp`. The ClientHello is framed from the bytes received; it is refused exactly when a rule
/// refuses it; else a HelloRetryRequest or the flight answers it, over the transcript as RFC 8446 §4.4.1 defines it
/// from the bytes themselves; and the handshake completes only on the Finished that transcript asks for.
#[verifier::opaque]
pub open spec fn rfc8446_server(cfg: Seq<SpecCertChain>, tp: Seq<u8>, w: SpecHsWire) -> bool {
    let quiet = rfc_no_flight(w) && w.tx_i.len() == 0;
    // Nothing twice or out of order; and no TLS message at 1-RTT: no KeyUpdate (RFC 9001 §6), no NewSessionTicket, no
    // post-handshake CertificateRequest (RFC 9001 §4.4).
    &&& !w.bad
    &&& w.tx_1.len() == 0
    &&& match rfc_next_message(w.rx_i, HT_CLIENT_HELLO) {
        Err(e) => quiet && w.out == SpecHsOut::Alert(e),
        Ok(None) => quiet && rfc_awaits_hello(w),
        Ok(Some(n)) => {
            let m1 = w.rx_i.take(n as int);
            let rest = w.rx_i.skip(n as int);
            if exists|e: u64| rfc_hello_refused(cfg, m1.skip(4), false, e) {
                quiet && (w.out matches SpecHsOut::Alert(e) && rfc_hello_refused(cfg, m1.skip(4), false, e))
            } else {
                let f1 = rfc_ch_fields(m1.skip(4))->Some_0;
                if rfc_needs_retry(f1) {
                    rfc_after_retry(cfg, tp, w, m1, f1, rest)
                } else {
                    ||| quiet && rfc_unanswerable(cfg, tp, w, m1, f1)
                    ||| rfc_answered(cfg, tp, w, w.tx_i, m1, f1, n)
                }
            }
        },
    }
}

} // verus!
