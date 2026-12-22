//! The server flight (RFC 8446 §2, §4.1.3, §4.3.1, §4.4.2, §4.4.3, §4.4.4): ServerHello at the
//! Initial level, then EncryptedExtensions, Certificate, CertificateVerify and Finished at the
//! Handshake level, with the handshake and 1-RTT traffic secrets as events. Its spec, the events and the lemmas of its
//! cases; `flight_s::build_flight_s_b` builds it.
//!
//! There is no 0-RTT level: 0-RTT is never accepted (RFC 9114 §7.2.4.2).
use byteq::budget::{tick, Budget};
use byteq::wipe::*;
#[allow(unused_imports)] // spec-only under plain cargo
use crate::client_hello::*;
use crate::codes::*;
#[allow(unused_imports)] // spec-only under plain cargo
use crate::config::*;
#[allow(unused_imports)] // spec-only under plain cargo
use crate::ext::*;
#[allow(unused_imports)]
use crate::handshake::*;
#[allow(unused_imports)]
use crate::hkdf_label::*;
#[allow(unused_imports)]
use crate::pl::*;
#[allow(unused_imports)] // spec-only under plain cargo
use crate::schedule::*;
#[allow(unused_imports)] // spec-only under plain cargo
use crate::server_msgs::*;
#[allow(unused_imports)] // spec-only under plain cargo
use crate::sign::*;
#[allow(unused_imports)]
use crypto::hmac::*;
#[allow(unused_imports)] // spec-only under plain cargo
use crypto::p256::*;
#[allow(unused_imports)] // spec-only under plain cargo
use crypto::sha256::*;
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy)]
#[cfg_attr(feature = "test-support", derive(Debug, PartialEq, Eq))]
pub enum Level {
    Initial,
    Handshake,
    OneRtt,
}

/// `Debug` is hand-written below (outside `verus!`): it never prints the traffic secrets.
#[cfg_attr(feature = "test-support", derive(PartialEq, Eq))]
pub enum TlsEvent {
    Send { level: Level, data: Vec<u8> },
    Secrets { level: Level, client: [u8; 32], server: [u8; 32] },
    PeerParams(Vec<u8>),
    Complete,
}

/// The traffic secrets an event carries, zeroed when it goes (RFC 8446 §6, tr-43).
impl Drop for TlsEvent {
    fn drop(&mut self)
        opens_invariants none
        no_unwind
    {
        if let TlsEvent::Secrets { client, server, .. } = self {
            wipe32(client);
            wipe32(server);
            assert(client@ == zeroed(32) && server@ == zeroed(32));
        }
    }
}

pub enum SpecTlsEvent {
    Send { level: Level, data: Seq<u8> },
    Secrets { level: Level, client: Seq<u8>, server: Seq<u8> },
    PeerParams(Seq<u8>),
    Complete,
}

impl DeepView for TlsEvent {
    type V = SpecTlsEvent;

    open spec fn deep_view(&self) -> SpecTlsEvent {
        match self {
            TlsEvent::Send { level, data } => SpecTlsEvent::Send { level: *level, data: data@ },
            TlsEvent::Secrets { level, client, server } => SpecTlsEvent::Secrets {
                level: *level,
                client: client@,
                server: server@,
            },
            TlsEvent::PeerParams(p) => SpecTlsEvent::PeerParams(p@),
            TlsEvent::Complete => SpecTlsEvent::Complete,
        }
    }
}

pub struct SpecFlight {
    pub events: Seq<SpecTlsEvent>,
    pub client_vd: Seq<u8>,
}

/// `t0` is the transcript up to and including the ClientHello being answered: `CH`, or
/// `message_hash(CH1) || HRR || CH2`. `rand` is `TLS_RAND_LEN` bytes: [0..32] the ServerHello
/// random, [32..64] the ECDHE scalar, [64..96] the PSS salt. The order is the requirement.
/// Opaque (C11 PROOF-BUDGET FRAGILITY): its crypto specs, unfolded wherever a `spec_step` term appears, cost
/// `spec_drain`'s termination check up to 25x (0.45M to over 12M when byteq's items reordered the crate's SMT
/// declarations). Revealed only where its body is needed: theorem_flight_order and the `lemma_flight_*` case lemmas here,
/// `lemma_flight_shape` in server.rs. A fn that needs it calls `reveal(spec_flight)` after its `hide`s; never `hide` it
/// (Verus emits ill-typed AIR for a hidden opaque fn).
#[verifier::opaque]
pub open spec fn spec_flight(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    t0: Seq<u8>,
    ch: SpecClientHello,
    chain: nat,
    scheme: u16,
    share: nat,
    rand: Seq<u8>,
) -> Result<SpecFlight, u64> {
    let d = rand.subrange(32, 64);
    let peer = ch.key_shares.unwrap()[share as int].key_exchange;
    // A ServerHello whose random is the HelloRetryRequest's would read as a HelloRetryRequest (RFC 8446 §4.1.3), so
    // that draw is refused with internal_error (RFC 8446 §6.2: an internal error unrelated to the peer).
    if rand.subrange(0, 32) == HRR_RANDOM@ {
        Err(ALERT_INTERNAL_ERROR)
    } else {
        match spec_p256_public_key(d) {
            // Our scalar outside [1, n-1] (one draw; RFC 8446 §6.2 internal_error, as ring and BoringSSL end after theirs)
            None => Err(ALERT_INTERNAL_ERROR),
            Some(pk) => match spec_p256_ecdh(d, peer) {
                None => Err(ALERT_ILLEGAL_PARAMETER),
                // RFC 8446 §7.4.2's all-zero check is for X25519 and X448 only; for secp256r1 every x-coordinate,
                // zero included, is a valid secret
                Some(z) => {
                    let sh = spec_server_hello_bytes(
                        rand.subrange(0, 32),
                        ch.legacy_session_id,
                        SECP256R1,
                        pk,
                    );
                    let t1 = t0 + sh;
                    let hs = spec_handshake_secret(z);
                    let c_hs = spec_derive_secret(hs, LABEL_C_HS@, t1);
                    let s_hs = spec_derive_secret(hs, LABEL_S_HS@, t1);
                    let ee = spec_encrypted_extensions_bytes(tp);
                    let cert = spec_certificate_bytes(cfg[chain as int].der);
                    let t2 = t1 + ee + cert;
                    match spec_cv_signature(
                        cfg[chain as int].key,
                        spec_sha256(t2),
                        rand.subrange(64, 96),
                    ) {
                        None => Err(ALERT_INTERNAL_ERROR),
                        Some(sig) => {
                            let cv = spec_certificate_verify_bytes(scheme, sig);
                            let t3 = t2 + cv;
                            let fin = spec_finished_bytes(spec_verify_data(s_hs, t3));
                            let t4 = t3 + fin;
                            let m = spec_master_secret(hs);
                            Ok(
                                SpecFlight {
                                    events: seq![
                                        SpecTlsEvent::PeerParams(ch.transport_params),
                                        SpecTlsEvent::Send { level: Level::Initial, data: sh },
                                        SpecTlsEvent::Secrets {
                                            level: Level::Handshake,
                                            client: c_hs,
                                            server: s_hs,
                                        },
                                        SpecTlsEvent::Send {
                                            level: Level::Handshake,
                                            data: ee + cert + cv + fin,
                                        },
                                        SpecTlsEvent::Secrets {
                                            level: Level::OneRtt,
                                            client: spec_derive_secret(m, LABEL_C_AP@, t4),
                                            server: spec_derive_secret(m, LABEL_S_AP@, t4),
                                        },
                                    ],
                                    client_vd: spec_verify_data(c_hs, t4),
                                },
                            )
                        },
                    }
                },
            },
        }
    }
}

// =============================================================================
// Theorems
// =============================================================================

/// The flight's shape. No `Send { OneRtt }` exists, and `Secrets { Handshake }` precedes the
/// only `Send { Handshake }`: the server handshake traffic secret is derived before
/// EncryptedExtensions is sent.
#[verifier::spinoff_prover]
pub proof fn theorem_flight_order(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    t0: Seq<u8>,
    ch: SpecClientHello,
    chain: nat,
    scheme: u16,
    share: nat,
    rand: Seq<u8>,
)
    requires
        spec_flight(cfg, tp, t0, ch, chain, scheme, share, rand) is Ok,
        rand.len() == TLS_RAND_LEN,
        ch.key_shares matches Some(ks) && share < ks.len() && ks[share as int].group == SECP256R1,
    ensures
        ({
            let f = spec_flight(cfg, tp, t0, ch, chain, scheme, share, rand)->Ok_0;
            &&& rand.subrange(0, 32) != HRR_RANDOM@
            &&& f.events.len() == 5
            &&& f.events[0] == SpecTlsEvent::PeerParams(ch.transport_params)
            &&& f.events[1] matches SpecTlsEvent::Send { level: Level::Initial, data }
                && data.subrange(6, 38) == rand.subrange(0, 32) && exists|pk: Seq<u8>|
                data == spec_server_hello_bytes(
                    rand.subrange(0, 32),
                    ch.legacy_session_id,
                    SECP256R1,
                    pk,
                )
            &&& f.events[2] matches SpecTlsEvent::Secrets { level: Level::Handshake, .. }
            &&& f.events[3] matches SpecTlsEvent::Send { level: Level::Handshake, .. }
            &&& f.events[4] matches SpecTlsEvent::Secrets { level: Level::OneRtt, .. }
            &&& forall|i: int|
                0 <= i < 5 ==> !(#[trigger] f.events[i] matches SpecTlsEvent::Send { level: Level::OneRtt, .. })
            &&& forall|i: int|
                0 <= i < 5 && (#[trigger] f.events[i] matches SpecTlsEvent::Send { level: Level::Handshake, .. })
                    ==> i == 3
        }),
{
    hide(spec_sha256);
    hide(spec_hkdf_expand_label);
    hide(spec_hmac_sha256);
    hide(spec_finished_key);
    hide(spec_handshake_secret);
    hide(spec_master_secret);
    hide(spec_p256_public_key);
    hide(spec_p256_ecdh);
    hide(spec_encrypted_extensions_bytes);
    hide(spec_certificate_bytes);
    hide(spec_certificate_verify_bytes);
    hide(spec_finished_bytes);
    hide(spec_cv_signature);
    hide(spec_server_hello_bytes);
    reveal(spec_flight);
    let d = rand.subrange(32, 64);
    let pk = spec_p256_public_key(d).unwrap();
    let random = rand.subrange(0, 32);
    lemma_sh_random(random, ch.legacy_session_id, pk);
}

/// The ServerHello random sits at [6..38], after the 4-byte header and legacy_version.
proof fn lemma_sh_random(random: Seq<u8>, sid: Seq<u8>, pk: Seq<u8>)
    requires
        random.len() == 32,
    ensures
        spec_server_hello_bytes(random, sid, SECP256R1, pk).subrange(6, 38) == random,
{
    hide(spec_hello_body_bytes);
    let sh = spec_server_hello_bytes(random, sid, SECP256R1, pk);
    let exts = spec_sh_key_share_bytes(SECP256R1, pk) + spec_sh_versions_bytes();
    let body = spec_hello_body_bytes(random, sid, exts);
    lemma_body_random(random, sid, exts);
    assert(spec_be_bytes(body.len(), 3).len() == 3);
    assert(sh =~= seq![HT_SERVER_HELLO] + (spec_be_bytes(body.len(), 3) + body));
    assert(sh.subrange(6, 38) =~= body.subrange(2, 34));
}

/// The random sits at [2..34] of the hello body, after legacy_version.
proof fn lemma_body_random(random: Seq<u8>, sid: Seq<u8>, exts: Seq<u8>)
    requires
        random.len() == 32,
    ensures
        spec_hello_body_bytes(random, sid, exts).len() >= 34,
        spec_hello_body_bytes(random, sid, exts).subrange(2, 34) == random,
{
    hide(spec_vec_bytes);
    let body = spec_hello_body_bytes(random, sid, exts);
    assert(spec_be_bytes(LEGACY_VERSION as nat, 2).len() == 2);
    assert(body.subrange(2, 34) =~= random);
}

// =============================================================================
// Lengths
// =============================================================================

pub(crate) proof fn lemma_sig_len(key: SpecSigningKey, th: Seq<u8>, salt: Seq<u8>, sig: Seq<u8>)
    requires
        key_wf(key),
        spec_cv_signature(key, th, salt) == Some(sig),
    ensures
        sig.len() <= CV_SIG_MAX,
{
    lemma_cv_sig_len(key, th, salt);
}

// The signature's length bound and the two schemes build_flight_s_b signs with are not reserved (split out for the rlimit).
// =============================================================================
// spec_flight's cases (build_flight_s_b's proof, split out of its body for C11 PROOF-BUDGET FRAGILITY; build_flight_s_b sees
// spec_flight only through these, it being opaque)
// =============================================================================

/// The key-exchange errors.
pub(crate) proof fn lemma_flight_kx_err(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    t0: Seq<u8>,
    ch: SpecClientHello,
    chain: nat,
    scheme: u16,
    share: nat,
    rand: Seq<u8>,
)
    ensures
        ({
            let d = rand.subrange(32, 64);
            let peer = ch.key_shares.unwrap()[share as int].key_exchange;
            let f = spec_flight(cfg, tp, t0, ch, chain, scheme, share, rand);
            let hrr = rand.subrange(0, 32) == HRR_RANDOM@;
            &&& hrr ==> f == Err::<SpecFlight, u64>(ALERT_INTERNAL_ERROR)
            &&& !hrr && spec_p256_public_key(d) is None ==> f == Err::<SpecFlight, u64>(ALERT_INTERNAL_ERROR)
            &&& !hrr && spec_p256_public_key(d) is Some && spec_p256_ecdh(d, peer) is None ==> f == Err::<
                SpecFlight,
                u64,
            >(ALERT_ILLEGAL_PARAMETER)
        }),
{
    hide(spec_sha256);
    hide(spec_hkdf_expand_label);
    hide(spec_hmac_sha256);
    hide(spec_finished_key);
    hide(spec_handshake_secret);
    hide(spec_master_secret);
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

/// The CertificateVerify signature fails.
pub(crate) proof fn lemma_flight_sig_err(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    t0: Seq<u8>,
    ch: SpecClientHello,
    chain: nat,
    scheme: u16,
    share: nat,
    rand: Seq<u8>,
    pk: Seq<u8>,
    z: Seq<u8>,
    t2: Seq<u8>,
)
    requires
        rand.subrange(0, 32) != HRR_RANDOM@,
        spec_p256_public_key(rand.subrange(32, 64)) == Some(pk),
        spec_p256_ecdh(rand.subrange(32, 64), ch.key_shares.unwrap()[share as int].key_exchange) == Some(z),
        t2 == t0 + spec_server_hello_bytes(rand.subrange(0, 32), ch.legacy_session_id, SECP256R1, pk)
            + spec_encrypted_extensions_bytes(tp) + spec_certificate_bytes(cfg[chain as int].der),
        spec_cv_signature(cfg[chain as int].key, spec_sha256(t2), rand.subrange(64, 96)) is None,
    ensures
        spec_flight(cfg, tp, t0, ch, chain, scheme, share, rand) == Err::<SpecFlight, u64>(ALERT_INTERNAL_ERROR),
{
    hide(spec_sha256);
    hide(spec_hkdf_expand_label);
    hide(spec_hmac_sha256);
    hide(spec_finished_key);
    hide(spec_handshake_secret);
    hide(spec_master_secret);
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

/// The flight, from the values build_flight_s_b computes (each stated as its callee's ensures states it).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_flight_ok(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    t0: Seq<u8>,
    ch: SpecClientHello,
    chain: nat,
    scheme: u16,
    share: nat,
    rand: Seq<u8>,
    pk: Seq<u8>,
    z: Seq<u8>,
    sig: Seq<u8>,
    hs: SpecHsSecrets,
    sfin: Seq<u8>,
    master: Seq<u8>,
    c_ap: Seq<u8>,
    s_ap: Seq<u8>,
    cfin: Seq<u8>,
)
    requires
        rand.subrange(0, 32) != HRR_RANDOM@,
        spec_p256_public_key(rand.subrange(32, 64)) == Some(pk),
        spec_p256_ecdh(rand.subrange(32, 64), ch.key_shares.unwrap()[share as int].key_exchange) == Some(z),
        ({
            let sh = spec_server_hello_bytes(rand.subrange(0, 32), ch.legacy_session_id, SECP256R1, pk);
            let t1 = t0 + sh;
            let t2 = t1 + spec_encrypted_extensions_bytes(tp) + spec_certificate_bytes(cfg[chain as int].der);
            let t3 = t2 + spec_certificate_verify_bytes(scheme, sig);
            let t4 = t3 + spec_finished_bytes(sfin);
            &&& hs.hs == spec_handshake_secret(z)
            &&& hs.client == spec_hkdf_expand_label(hs.hs, LABEL_C_HS@, spec_sha256(t1), 32)
            &&& hs.server == spec_hkdf_expand_label(hs.hs, LABEL_S_HS@, spec_sha256(t1), 32)
            &&& spec_cv_signature(cfg[chain as int].key, spec_sha256(t2), rand.subrange(64, 96)) == Some(sig)
            &&& sfin == spec_hmac_sha256(spec_finished_key(hs.server), spec_sha256(t3))
            &&& master == spec_master_secret(hs.hs)
            &&& c_ap == spec_hkdf_expand_label(master, LABEL_C_AP@, spec_sha256(t4), 32)
            &&& s_ap == spec_hkdf_expand_label(master, LABEL_S_AP@, spec_sha256(t4), 32)
            &&& cfin == spec_hmac_sha256(spec_finished_key(hs.client), spec_sha256(t4))
        }),
    ensures
        spec_flight(cfg, tp, t0, ch, chain, scheme, share, rand) == Ok::<SpecFlight, u64>(
            SpecFlight {
                events: seq![
                    SpecTlsEvent::PeerParams(ch.transport_params),
                    SpecTlsEvent::Send {
                        level: Level::Initial,
                        data: spec_server_hello_bytes(rand.subrange(0, 32), ch.legacy_session_id, SECP256R1, pk),
                    },
                    SpecTlsEvent::Secrets { level: Level::Handshake, client: hs.client, server: hs.server },
                    SpecTlsEvent::Send {
                        level: Level::Handshake,
                        data: spec_encrypted_extensions_bytes(tp) + spec_certificate_bytes(cfg[chain as int].der)
                            + spec_certificate_verify_bytes(scheme, sig) + spec_finished_bytes(sfin),
                    },
                    SpecTlsEvent::Secrets { level: Level::OneRtt, client: c_ap, server: s_ap },
                ],
                client_vd: cfin,
            },
        ),
{
    hide(spec_sha256);
    hide(spec_hkdf_expand_label);
    hide(spec_hmac_sha256);
    hide(spec_finished_key);
    hide(spec_handshake_secret);
    hide(spec_master_secret);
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

// =============================================================================
// Exec
// =============================================================================

/// `rand[0..32]`, the ServerHello random, is the HelloRetryRequest's special random (RFC 8446 §4.1.3). That random
/// is public (sent in the clear), so the early exit leaks nothing.
pub fn is_hrr_random_at(rand: &[u8; TLS_RAND_LEN], Tracked(bud): Tracked<&mut Budget>) -> (b: bool)
    requires
        old(bud).n() >= 32,
    ensures
        b == (rand@.subrange(0, 32) == HRR_RANDOM@),
        old(bud).n() - final(bud).n() <= 32,
{
    let mut i: usize = 0;
    while i < 32
        invariant
            i <= 32,
            old(bud).n() >= 32,
            bud.n() + i == old(bud).n(),
            rand@.len() == TLS_RAND_LEN,
            forall|j: int| 0 <= j < i ==> rand@[j] == HRR_RANDOM@[j],
        decreases 32 - i,
    {
        tick(Tracked(bud), 1);
        if rand[i] != HRR_RANDOM[i] {
            assert(rand@.subrange(0, 32)[i as int] != HRR_RANDOM@[i as int]);
            return false;
        }
        i += 1;
    }
    assert(rand@.subrange(0, 32) =~= HRR_RANDOM@);
    true
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-7.4.2
//= type=exception
//= reason=X25519/X448 not offered: this server negotiates only secp256r1; the model keeps the rule's scope so no acceptance clause can apply it to secp256r1
//# For these curves, implementations SHOULD use the approach specified
//# in [RFC7748] to calculate the Diffie-Hellman shared secret.
//# Implementations MUST check whether the computed Diffie-Hellman shared
//# secret is the all-zero value and abort if so, as described in
//# Section 6 of [RFC7748].
/// RFC 8446 §7.4.2's all-zero abort with its scope as written: "these curves" are X25519 and X448
/// (the paragraph opens "For X25519 and X448"); the secp256r1 paragraph has no such check, and a
/// zero x-coordinate is a valid P-256 secret. An acceptance clause allows a zero-secret rejection
/// only through this model, so a rejection on another curve fails its proof.
pub open spec fn rfc_dh_zero_abort(group: u16, z: Seq<u8>) -> bool {
    (group == X25519 || group == X448) && forall|i: int| 0 <= i < z.len() ==> z[i] == 0
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.8.2
//# For the curves secp256r1, secp384r1, and secp521r1, peers MUST
//# validate each other's public value Q by ensuring that the point is a
//# valid point on the elliptic curve.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.3
//# For reasons of backward compatibility with middleboxes (see
//# Appendix D.4), the HelloRetryRequest message uses the same structure
//# as the ServerHello, but with Random set to the special value of the
//# SHA-256 of "HelloRetryRequest":
/// The key-exchange and ServerHello failures `flight_kx_b` may report, each with the alert RFC 8446 gives it: a drawn
/// ServerHello `random` equal to the HelloRetryRequest's special value (§4.1.3: the ServerHello would read as a
/// HelloRetryRequest) is internal_error (§6.2, an error unrelated to the peer), as is our own
/// ephemeral scalar `d` out of range; the
/// peer's key share not a valid P-256 point is illegal_parameter (§4.2.8.2 requires the check and
/// names no alert; §6.2's illegal_parameter is "a field in the handshake was incorrect"). An all-zero
/// secret is allowed only where `rfc_dh_zero_abort` says so for the key share's own `group`, never for
/// secp256r1.
pub open spec fn flight_kx_allowed_err(group: u16, random: Seq<u8>, d: Seq<u8>, peer: Seq<u8>, e: u64) -> bool {
    if random == HRR_RANDOM@ {  // rfc-quantity: random: the ServerHello.random the server drew (RFC 8446 §4.1.3), compared with the HelloRetryRequest's special value (RFC 8446 §4.1.3)
        e == ALERT_INTERNAL_ERROR
    } else {
        // rfc-quantity on the two lines below: crypto's specs are outside this gate's scan
        match spec_p256_public_key(d) {  // rfc-quantity: spec_p256_public_key(..): the server's key_exchange for its ephemeral scalar d, a secp256r1 KeyShareEntry value (RFC 8446 §4.2.8, §4.2.8.2), None when d is not a valid scalar
            None => e == ALERT_INTERNAL_ERROR,
            Some(_) => match spec_p256_ecdh(d, peer) {  // rfc-quantity: spec_p256_ecdh(..): the (EC)DHE shared secret of RFC 8446 §7.4.2, None when the peer's share is not a valid point (RFC 8446 §4.2.8.2)
                None => e == ALERT_ILLEGAL_PARAMETER,
                Some(z) => rfc_dh_zero_abort(group, z) && e == ALERT_ILLEGAL_PARAMETER,
            },
        }
    }
}

/// `flight_kx_allowed_err` is not vacuous. Concretely, the HelloRetryRequest random allows internal_error only; with
/// any other random (the empty string here), an invalid scalar (the empty string) allows internal_error and refuses
/// illegal_parameter, and a valid scalar with a valid peer share allows no code (in particular no zero-secret
/// rejection on secp256r1), with an invalid share only illegal_parameter.
proof fn lemma_flight_kx_allowed_err_rejects(d: Seq<u8>, peer: Seq<u8>, e: u64)
    ensures
        flight_kx_allowed_err(SECP256R1, HRR_RANDOM@, d, peer, ALERT_INTERNAL_ERROR),
        !flight_kx_allowed_err(SECP256R1, HRR_RANDOM@, d, peer, ALERT_ILLEGAL_PARAMETER),
        flight_kx_allowed_err(SECP256R1, Seq::empty(), Seq::empty(), Seq::empty(), ALERT_INTERNAL_ERROR),
        !flight_kx_allowed_err(SECP256R1, Seq::empty(), Seq::empty(), Seq::empty(), ALERT_ILLEGAL_PARAMETER),
        spec_p256_public_key(d) is Some && spec_p256_ecdh(d, peer) is Some ==> !flight_kx_allowed_err(
            SECP256R1,
            Seq::empty(),
            d,
            peer,
            e,
        ),
        spec_p256_public_key(d) is Some && spec_p256_ecdh(d, peer) is None && e != ALERT_ILLEGAL_PARAMETER
            ==> !flight_kx_allowed_err(SECP256R1, Seq::empty(), d, peer, e),
{
    assert(Seq::<u8>::empty() != HRR_RANDOM@) by {
        assert(Seq::<u8>::empty().len() != HRR_RANDOM@.len());
    }
}

} // verus!

#[cfg(feature = "test-support")]
impl core::fmt::Debug for TlsEvent {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            TlsEvent::Send { level, data } => {
                f.debug_struct("Send").field("level", level).field("data", data).finish()
            },
            TlsEvent::Secrets { level, client, server } => f
                .debug_struct("Secrets")
                .field("level", level)
                .field("client", &format_args!("<{} bytes redacted>", client.len()))
                .field("server", &format_args!("<{} bytes redacted>", server.len()))
                .finish(),
            TlsEvent::PeerParams(p) => f.debug_tuple("PeerParams").field(p).finish(),
            TlsEvent::Complete => f.write_str("Complete"),
        }
    }
}
