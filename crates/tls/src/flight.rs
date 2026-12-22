//! The server flight (RFC 8446 §2, §4.1.3, §4.3.1, §4.4.2, §4.4.3, §4.4.4): ServerHello at the
//! Initial level, then EncryptedExtensions, Certificate, CertificateVerify and Finished at the
//! Handshake level, with the handshake and 1-RTT traffic secrets as events.
//!
//! There is no 0-RTT level: 0-RTT is never accepted (RFC 9114 §7.2.4.2).
use byteq::budget::{tick, Budget};
use byteq::capvec::CapVec;
use byteq::wipe::*;
use crate::client_hello::*;
use crate::codes::*;
use crate::config::*;
#[allow(unused_imports)] // spec-only under plain cargo
use crate::ext::*;
#[cfg(verus_keep_ghost)]  // spec fn: erased in a plain build
use crate::flight_s::allowed_flight_err;
#[allow(unused_imports)]
use crate::handshake::*;
#[allow(unused_imports)]
use crate::hkdf_label::*;
#[allow(unused_imports)]
use crate::pl::*;
use crate::schedule::*;
use crate::server_msgs::*;
use crate::sign::*;
#[allow(unused_imports)]
use crypto::hmac::*;
use crypto::p256::*;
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
// Lengths (the MAX_INPUT_LEN bound on every transcript hash)
// =============================================================================

pub(crate) proof fn lemma_vlen(ceiling: nat, c: Seq<u8>)
    ensures
        spec_vec_bytes(ceiling, c).len() == len_width(ceiling) + c.len(),
        len_width(ceiling) <= 3,
{
    assert(spec_be_bytes(c.len(), len_width(ceiling)).len() == len_width(ceiling));
}

pub(crate) proof fn lemma_hs_len(ty: u8, body: Seq<u8>)
    ensures
        spec_hs_bytes(ty, body).len() == 4 + body.len(),
{
    lemma_vlen(0xff_ffff, body);
}

pub(crate) proof fn lemma_ext_len(ty: u16, data: Seq<u8>)
    ensures
        spec_ext_bytes(ty, data).len() == 4 + data.len(),
{
    assert(spec_be_bytes(ty as nat, 2).len() == 2);
    lemma_vlen(0xffff, data);
}

proof fn lemma_sh_len(random: Seq<u8>, sid: Seq<u8>, kx: Seq<u8>)
    requires
        random.len() == 32,
        sid.len() <= 32,
        kx.len() <= 256,
    ensures
        spec_server_hello_bytes(random, sid, SECP256R1, kx).len() <= 0x1000,
{
    assert(spec_be_bytes(SECP256R1 as nat, 2).len() == 2);
    lemma_vlen(0xffff, kx);
    lemma_ext_len(EXT_KEY_SHARE, spec_be_bytes(SECP256R1 as nat, 2) + spec_vec_bytes(0xffff, kx));
    lemma_ext_len(EXT_SUPPORTED_VERSIONS, spec_be_bytes(TLS13 as nat, 2));
    assert(spec_be_bytes(TLS13 as nat, 2).len() == 2);
    let exts = spec_sh_key_share_bytes(SECP256R1, kx) + spec_sh_versions_bytes();
    assert(spec_be_bytes(LEGACY_VERSION as nat, 2).len() == 2);
    assert(spec_be_bytes(TLS_AES_128_GCM_SHA256 as nat, 2).len() == 2);
    lemma_vlen(32, sid);
    lemma_vlen(0xffff, exts);
    lemma_hs_len(HT_SERVER_HELLO, spec_hello_body_bytes(random, sid, exts));
}

proof fn lemma_ee_len(tp: Seq<u8>)
    requires
        tp.len() <= 1024,
    ensures
        spec_encrypted_extensions_bytes(tp).len() <= 0x1000,
{
    let names = spec_vec_bytes(255, H3_ALPN@);
    lemma_vlen(255, H3_ALPN@);
    lemma_vlen(0xffff, names);
    lemma_ext_len(EXT_ALPN, spec_vec_bytes(0xffff, names));
    lemma_ext_len(EXT_QUIC_TRANSPORT_PARAMETERS, tp);
    let exts = spec_ext_bytes(EXT_ALPN, spec_vec_bytes(0xffff, names)) + spec_ext_bytes(
        EXT_QUIC_TRANSPORT_PARAMETERS,
        tp,
    );
    lemma_vlen(0xffff, exts);
    lemma_hs_len(HT_ENCRYPTED_EXTENSIONS, spec_vec_bytes(0xffff, exts));
}

proof fn lemma_cert_len(chain: Seq<Seq<u8>>)
    requires
        cert_chain_ok(chain),
    ensures
        spec_certificate_bytes(chain).len() <= 0x100_0004,
{
    let entries = spec_cert_entries_bytes(chain);
    lemma_vlen(255, seq![]);
    lemma_vlen(0xff_ffff, entries);
    lemma_hs_len(HT_CERTIFICATE, spec_vec_bytes(255, seq![]) + spec_vec_bytes(0xff_ffff, entries));
}

proof fn lemma_fin_len(vd: Seq<u8>)
    ensures
        spec_finished_bytes(vd).len() == 4 + vd.len(),
{
    lemma_hs_len(HT_FINISHED, vd);
}

pub(crate) proof fn lemma_sig_len(key: SpecSigningKey, th: Seq<u8>, salt: Seq<u8>, sig: Seq<u8>)
    requires
        key_wf(key),
        spec_cv_signature(key, th, salt) == Some(sig),
    ensures
        sig.len() <= CV_SIG_MAX,
{
    lemma_cv_sig_len(key, th, salt);
}

// The signature's length bound and the two schemes build_flight signs with are not reserved (split out for the rlimit).
proof fn lemma_sig_facts(key: SpecSigningKey, th: Seq<u8>, salt: Seq<u8>, sig: Seq<u8>)
    requires
        key_wf(key),
        spec_cv_signature(key, th, salt) == Some(sig),
    ensures
        sig.len() <= 0xffff,
        !spec_reserved_scheme(ECDSA_SECP256R1_SHA256),
        !spec_reserved_scheme(RSA_PSS_RSAE_SHA256),
{
    lemma_sig_len(key, th, salt, sig);
    assert(!spec_reserved_scheme(ECDSA_SECP256R1_SHA256)) by (compute);
    assert(!spec_reserved_scheme(RSA_PSS_RSAE_SHA256)) by (compute);
}

proof fn lemma_cv_len(scheme: u16, sig: Seq<u8>)
    requires
        sig.len() <= 0xffff,
    ensures
        spec_certificate_verify_bytes(scheme, sig).len() <= 0x1_0008,
{
    assert(spec_be_bytes(scheme as nat, 2).len() == 2);
    lemma_vlen(0xffff, sig);
    lemma_hs_len(
        HT_CERTIFICATE_VERIFY,
        spec_be_bytes(scheme as nat, 2) + spec_vec_bytes(0xffff, sig),
    );
}

// =============================================================================
// spec_flight's cases (build_flight's proof, split out of its body for C11 PROOF-BUDGET FRAGILITY; build_flight sees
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

/// The flight, from the values build_flight computes (each stated as its callee's ensures states it).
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

fn take32(b: &[u8; TLS_RAND_LEN], off: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: [u8; 32])
    requires
        old(bud).n() >= 32,
        off + 32 <= TLS_RAND_LEN,
    ensures
        r@ == b@.subrange(off as int, off + 32),
        final(bud).n() == old(bud).n() - 32,
{
    let mut r = [0u8; 32];
    let mut i: usize = 0;
    while i < 32
        invariant
            i <= 32,
            old(bud).n() >= 32,
            bud.n() + i == old(bud).n(),
            off + 32 <= TLS_RAND_LEN,
            b@.len() == TLS_RAND_LEN,
            forall|j: int| 0 <= j < i ==> r@[j] == b@[off + j],
        decreases 32 - i,
    {
        tick(Tracked(bud), 1);
        r[i] = b[off + i];
        i += 1;
    }
    assert(r@ =~= b@.subrange(off as int, off + 32));
    r
}

/// The flight's five events, in spec_flight's order (split from build_flight: C11).
fn flight_events(tp: &Vec<u8>, sh: Vec<u8>, hs: &HsSecrets, data: Vec<u8>, c_ap: [u8; 32], s_ap: [u8; 32]) -> (evs: Vec<
    TlsEvent,
>)
    ensures
        evs.deep_view() == seq![
            SpecTlsEvent::PeerParams(tp@),
            SpecTlsEvent::Send { level: Level::Initial, data: sh@ },
            SpecTlsEvent::Secrets { level: Level::Handshake, client: hs.client@, server: hs.server@ },
            SpecTlsEvent::Send { level: Level::Handshake, data: data@ },
            SpecTlsEvent::Secrets { level: Level::OneRtt, client: c_ap@, server: s_ap@ },
        ],
{
    //= https://www.rfc-editor.org/rfc/rfc8446#section-4
    //# Protocol messages MUST be sent in the order defined in Section 4.4.1
    //# and shown in the diagrams in Section 2.
    // by construction: SH, then EE, Certificate, CertificateVerify, Finished, in spec_flight's order (theorem_flight_order)
    // one exact allocation of the five, no push
    let evs = vec![
        TlsEvent::PeerParams(tp.clone()),
        TlsEvent::Send { level: Level::Initial, data: sh },
        TlsEvent::Secrets { level: Level::Handshake, client: hs.client, server: hs.server },
        TlsEvent::Send { level: Level::Handshake, data },
        //= https://www.rfc-editor.org/rfc/rfc8446#section-2
        //# Application Data MUST NOT be sent prior to sending the Finished
        //# message, except as specified in Section 2.3.
        // The 1-RTT secrets are the last event, after the Finished; 3d sends no 1-RTT packet before
        // on_handshake_complete.
        TlsEvent::Secrets { level: Level::OneRtt, client: c_ap, server: s_ap },
    ];
    assert(evs.deep_view() =~= seq![
        SpecTlsEvent::PeerParams(tp@),
        SpecTlsEvent::Send { level: Level::Initial, data: sh@ },
        SpecTlsEvent::Secrets { level: Level::Handshake, client: hs.client@, server: hs.server@ },
        SpecTlsEvent::Send { level: Level::Handshake, data: data@ },
        SpecTlsEvent::Secrets { level: Level::OneRtt, client: c_ap@, server: s_ap@ },
    ]);
    evs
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
/// The key-exchange and ServerHello failures `flight_kx` may report, each with the alert RFC 8446 gives it: a drawn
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

/// `sha256`'s work on a transcript of this flight, or more.
spec fn c_flight_sha() -> nat {
    3 * 0x202_0000 + 0x400
}

proof fn lemma_flight_sha(l: nat)
    requires
        l <= 0x202_0000,
    ensures
        c_sha256(l) <= c_flight_sha(),
{
}

/// `flight_kx`'s cost bound: the four 32-octet pieces of `rand` and the two P-256 calls.
spec fn c_flight_kx() -> nat {
    0x80 + c_p256_public_key() + c_p256_ecdh()
}

/// `flight_tail`'s: two transcript hashes and the key schedule's last steps.
spec fn c_flight_tail() -> nat {
    2 * c_flight_sha() + 2 * c_verify_data() + c_master_secret() + c_app_secrets()
}

/// `build_flight`'s: its parts, two transcript hashes and the handshake secrets.
pub closed spec fn c_build_flight() -> nat {
    c_flight_kx() + 2 * c_flight_sha() + c_handshake_secrets() + c_sign_pk() + c_flight_tail()
}

/// `sign_cv`'s result without its work (this path's callers use none), in the shape `build_flight` was proved against.
fn sign_cv_r(key: &SigningKey, th: &[u8; 32], salt: &[u8; 32], Tracked(bud): Tracked<&mut Budget>) -> (r: Result<Vec<u8>, u64>)
    requires
        old(bud).n() >= c_sign_pk(),
        key_wf(key@),
    ensures
        r matches Ok(s) ==> spec_cv_signature(key@, th@, salt@) == Some(s@),
        r matches Err(e) ==> e == ALERT_INTERNAL_ERROR,
        r is Ok <==> spec_cv_signature(key@, th@, salt@) is Some,
        r matches Err(e) ==> allowed_sign_err(key@, th@, salt@, e),
        old(bud).n() - final(bud).n() <= c_sign_pk(),
{
    sign_cv(key, th, salt, Tracked(bud)).0
}

/// `p256_ecdh`'s result without its work (this path's callers use none), in the shape `flight_kx` was proved against.
fn ecdh_z(d: &[u8], peer: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: Option<[u8; 32]>)
    requires
        old(bud).n() >= c_p256_ecdh(),
        d@.len() == 32,
    ensures
        r.deep_view() == spec_p256_ecdh(d@, peer@),
        old(bud).n() - final(bud).n() <= c_p256_ecdh(),
{
    p256_ecdh(d, peer, Tracked(bud)).0
}

/// build_flight's key exchange and its first three messages (ServerHello, EncryptedExtensions,
/// Certificate), none of which depends on a transcript hash. Err is the key-exchange alert
/// `lemma_flight_kx_err` gives `spec_flight`; Ok carries what `lemma_flight_ok` requires of them.
#[verifier::spinoff_prover]
fn flight_kx(
    cfg: &ServerConfig,
    local_tp: &[u8],
    ch: &ClientHello,
    chain: usize,
    share: usize,
    rand: &[u8; TLS_RAND_LEN],
    Tracked(bud): Tracked<&mut Budget>,
) -> (r: Result<(Vec<u8>, Vec<u8>, Vec<u8>, [u8; 32], [u8; 32], Ghost<Seq<u8>>), u64>)
    requires
        old(bud).n() >= c_flight_kx(),
        cfg.wf(),
        local_tp@.len() <= 1024,
        exists|b: Seq<u8>| rfc_client_hello(b) == Ok::<SpecClientHello, u64>(ch@),
        chain < cfg@.len(),
        ch@.key_shares matches Some(ks) && share < ks.len() && ks[share as int].group == SECP256R1,
    ensures
        ({
            let d = rand@.subrange(32, 64);
            let peer = ch@.key_shares.unwrap()[share as int].key_exchange;
            match r {
                Err(e) => flight_kx_allowed_err(ch@.key_shares.unwrap()[share as int].group, rand@.subrange(0, 32), d, peer, e),
                Ok((sh, ee, cert, z, salt, pk)) => {
                    &&& rand@.subrange(0, 32) != HRR_RANDOM@
                    &&& spec_p256_public_key(d) == Some(pk@)
                    &&& spec_p256_ecdh(d, peer) == Some(z@)
                    &&& sh@ == spec_server_hello_bytes(rand@.subrange(0, 32), ch@.legacy_session_id, SECP256R1, pk@)
                    &&& ee@ == spec_encrypted_extensions_bytes(local_tp@)
                    &&& cert@ == spec_certificate_bytes(cfg@[chain as int].der)
                    &&& sh@.len() <= 0x1000 && ee@.len() <= 0x1000 && cert@.len() <= 0x100_0004
                    &&& salt@ == rand@.subrange(64, 96)
                },
            }
        }),
        old(bud).n() - final(bud).n() <= c_flight_kx(),
{
    hide(spec_server_hello_bytes);
    hide(rfc_client_hello);
    hide(spec_p256_public_key);
    hide(spec_p256_ecdh);
    hide(spec_encrypted_extensions_bytes);
    hide(spec_certificate_bytes);
    let ghost b = choose|b: Seq<u8>| rfc_client_hello(b) == Ok::<SpecClientHello, u64>(ch@);
    proof {
        lemma_client_hello_ok(b);
    }
    let ks = match &ch.key_shares {
        Some(ks) => ks,
        None => {
            assert(false);
            return Err(ALERT_INTERNAL_ERROR);
        },
    };
    let peer = &ks[share].key_exchange;
    assert(ks.deep_view()[share as int] == ks@[share as int]@);
    let c = &cfg.chains[chain];
    assert(cfg@[chain as int] == c@);

    //= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.3
    //= type=exception
    //= reason=client-only
    //# Upon receiving a message with type server_hello, implementations MUST
    //# first examine the Random value and, if it matches this value, process
    //# it as described in Section 4.1.4).
    //= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.3
    //= type=exception
    //= reason=client-only
    //# A legacy TLS client performing renegotiation with TLS 1.2 or prior
    //# and which receives a TLS 1.3 ServerHello during renegotiation MUST
    //# abort the handshake with a "protocol_version" alert.
    //= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.3
    //# This structure is
    //# generated by the server and MUST be generated independently of the
    //# ClientHello.random.
    //= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.3
    //# The last 8 bytes MUST be overwritten as described below if negotiating
    //# TLS 1.2 or TLS 1.1, but the remaining bytes MUST be random.
    // The ServerHello random is rand[0..32]; ch.random is never read.
    //= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.3
    //= type=exception
    //= reason=Vacuous: 4a rejects every ClientHello without 0x0304 (protocol_version), so we never negotiate ≤ 1.2
    //# TLS 1.3 servers which negotiate TLS 1.2 or below in
    //# response to a ClientHello MUST set the last 8 bytes of their Random
    //# value specially in their ServerHello.
    //= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.3
    //= type=exception
    //= reason=Vacuous: 4a rejects every ClientHello without 0x0304 (protocol_version), so we never negotiate ≤ 1.2
    //# If negotiating TLS 1.2, TLS 1.3 servers MUST set the last 8 bytes of
    //# their Random value to the bytes:
    //= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.3
    //= type=exception
    //= reason=Vacuous: 4a rejects every ClientHello without 0x0304 (protocol_version), so we never negotiate ≤ 1.2
    //# If negotiating TLS 1.1 or below, TLS 1.3 servers MUST, and TLS 1.2
    //# servers SHOULD, set the last 8 bytes of their ServerHello.Random
    //# value to the bytes:
    let random = take32(rand, 0, Tracked(bud));
    let d = take32(rand, 32, Tracked(bud));
    let salt = take32(rand, 64, Tracked(bud));
    if is_hrr_random_at(rand, Tracked(bud)) {
        return Err(ALERT_INTERNAL_ERROR);
    }

    let pk = match p256_public_key(d.as_slice(), Tracked(bud)).0 {
        Some(pk) => pk,
        None => return Err(ALERT_INTERNAL_ERROR),
    };
    assert(pk.deep_view() =~= pk@);
    // §4.2.8.2 "peers MUST validate": p256_ecdh is None for an invalid peer point.
    //= https://www.rfc-editor.org/rfc/rfc8446#section-7.4.2
    //# Note that this octet string ("Z" in IEEE 1363 terminology) as output
    //# by FE2OSP (the Field Element to Octet String Conversion Primitive) has
    //# constant length for any given field; leading zeros found in this octet
    //# string MUST NOT be truncated.
    // The shared secret is the full 32-octet x-coordinate, a [u8; 32].
    let z = match ecdh_z(d.as_slice(), peer.as_slice(), Tracked(bud)) {
        Some(z) => z,
        None => return Err(ALERT_ILLEGAL_PARAMETER),
    };
    assert(z.deep_view() =~= z@);
    // No all-zero check: RFC 8446 §7.4.2's is for X25519 and X448 only (rfc_dh_zero_abort), and this
    // server negotiates only secp256r1, whose zero x-coordinate is a valid secret.

    // D9: ServerHello, EncryptedExtensions and Certificate first (none depends on a transcript hash), then one exact
    // transcript buffer, `lemma_cv_len`'s bound as the CertificateVerify's slack (freed when the call returns).
    // ServerHello. legacy_session_id_echo is ch.legacy_session_id (empty, 4a).
    //= https://www.rfc-editor.org/rfc/rfc8446#section-2
    //# If (EC)DHE key establishment is in use, then the ServerHello contains
    //# a "key_share" extension with the server's ephemeral Diffie-Hellman
    //# share; the server's share MUST be in the same group as one of the
    //# client's shares.
    // `share` indexes a secp256r1 KeyShareEntry (the requires), and ours is secp256r1.
    let mut sh: Vec<u8> = Vec::new();
    assert(!spec_reserved_group(SECP256R1)) by (compute);
    serialize_server_hello(&random, ch.legacy_session_id.as_slice(), SECP256R1, pk.as_slice(), &mut sh);
    proof {
        lemma_sh_len(random@, ch@.legacy_session_id, pk@);
    }
    //= https://www.rfc-editor.org/rfc/rfc8446#section-4.3.1
    //# In all handshakes, the server MUST send the EncryptedExtensions
    //# message immediately after the ServerHello message.
    //= https://www.rfc-editor.org/rfc/rfc8446#section-4.3.1
    //= type=exception
    //= reason=client-only
    //# The client MUST check EncryptedExtensions for the
    //# presence of any forbidden extensions and if any are found MUST abort
    //# the handshake with an "illegal_parameter" alert.
    let mut ee: Vec<u8> = Vec::new();
    serialize_encrypted_extensions(local_tp, &mut ee);
    proof {
        lemma_ee_len(local_tp@);
    }
    //= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2
    //# The server MUST send a Certificate message whenever the agreed-upon
    //# key exchange method uses certificates for authentication (this
    //# includes all key exchange methods defined in this document except
    //# PSK).
    //= https://www.rfc-editor.org/rfc/rfc8446#appendix-C.5
    //# If no such mechanism is used, then the connection has no protection
    //# against active man-in-the-middle attack; applications MUST NOT use TLS
    //# in such a way absent explicit configuration or a specific application
    //# profile.
    // Every flight carries Certificate and CertificateVerify.
    //= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2
    //# The sender's certificate MUST come in the first
    //# CertificateEntry in the list.
    //= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2
    //# with the exception of the end-entity certificate which
    //# MUST be first.
    // trusted config: der[0] is the end-entity certificate (TRUSTED.md, config row); serialize_certificate keeps the order
    let mut cert: Vec<u8> = Vec::new();
    serialize_certificate(&c.der, &mut cert);
    proof {
        lemma_cert_len(c.der.deep_view());
    }
    Ok((sh, ee, cert, z, salt, Ghost(pk@)))
}

/// build_flight after the signature: CertificateVerify and the server Finished on the transcript
/// `t` (ClientHello..Certificate), the handshake data, and the 1-RTT secrets and client Finished
/// over the full transcript, each as `lemma_flight_ok` requires it.
#[verifier::spinoff_prover]
fn flight_tail(
    t: CapVec<u8>,
    ee: &Vec<u8>,
    cert: &Vec<u8>,
    scheme: u16,
    sig: &Vec<u8>,
    hs: &HsSecrets,
    Tracked(bud): Tracked<&mut Budget>,
) -> (r: (Vec<u8>, [u8; 32], [u8; 32], [u8; 32], Ghost<Seq<u8>>, Ghost<Seq<u8>>))
    requires
        old(bud).n() >= c_flight_tail(),
        t.wf(),
        t@.len() <= 0x200_0000,
        t@.len() + 0x1_0008 + 36 <= t.cap(),
        !spec_reserved_scheme(scheme),
        sig@.len() <= 0xffff,
        ee@.len() <= 0x1000,
        cert@.len() <= 0x100_0004,
    ensures
        ({
            let (data, cfin, c_ap, s_ap, sfin, master) = r;
            let t3 = t@ + spec_certificate_verify_bytes(scheme, sig@);
            let t4 = t3 + spec_finished_bytes(sfin@);
            &&& sfin@ == spec_hmac_sha256(spec_finished_key(hs.server@), spec_sha256(t3))
            &&& master@ == spec_master_secret(hs.hs@)
            &&& c_ap@ == spec_hkdf_expand_label(master@, LABEL_C_AP@, spec_sha256(t4), 32)
            &&& s_ap@ == spec_hkdf_expand_label(master@, LABEL_S_AP@, spec_sha256(t4), 32)
            &&& cfin@ == spec_hmac_sha256(spec_finished_key(hs.client@), spec_sha256(t4))
            &&& data@ == ee@ + cert@ + spec_certificate_verify_bytes(scheme, sig@) + spec_finished_bytes(sfin@)
        }),
        old(bud).n() - final(bud).n() <= c_flight_tail(),
{
    hide(zeros32);
    hide(spec_sha256);
    hide(spec_hkdf_expand_label);
    hide(spec_hmac_sha256);
    hide(spec_finished_key);
    hide(spec_master_secret);
    hide(spec_certificate_verify_bytes);
    hide(spec_finished_bytes);
    let mut t = t;
    //= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.3
    //# When sent, this message MUST appear immediately after
    //# the Certificate message and immediately prior to the Finished
    //# message.
    // by construction: CV goes into `data` right after the Certificate and right before the Finished
    let mut cv: Vec<u8> = Vec::new();
    serialize_certificate_verify(scheme, sig.as_slice(), &mut cv);
    proof {
        lemma_cv_len(scheme, sig@);
    }
    let _ = t.push_slice(cv.as_slice());
    let ghost t3 = t@;
    proof {
        lemma_flight_sha(t3.len());
    }
    let th3 = sha256(t.as_slice(), Tracked(bud));
    let sfin = verify_data(&hs.server, &th3, Tracked(bud));
    let mut fin: Vec<u8> = Vec::new();
    serialize_finished(&sfin, &mut fin);
    proof {
        lemma_fin_len(sfin@);
    }
    let _ = t.push_slice(fin.as_slice());
    let mut dc: CapVec<u8> = CapVec::new(ee.len() + cert.len() + cv.len() + fin.len());
    let _ = dc.push_slice(ee.as_slice());
    let _ = dc.push_slice(cert.as_slice());
    let _ = dc.push_slice(cv.as_slice());
    let _ = dc.push_slice(fin.as_slice());
    let data = dc.into_vec();
    proof {
        lemma_flight_sha(t@.len());
    }
    let th4 = sha256(t.as_slice(), Tracked(bud));
    let master = master_secret(&hs.hs, Tracked(bud));
    let (c_ap, s_ap) = app_secrets(&master, &th4, Tracked(bud));
    let cfin = verify_data(&hs.client, &th4, Tracked(bud));
    (data, cfin, c_ap, s_ap, Ghost(sfin@), Ghost(master@))
}

/// `build_flight` once the key exchange, the transcript up to the signature (`t`, its hash `th2`) and the handshake
/// secrets are done: the signature, the tail and the events.
#[verifier::spinoff_prover]
fn flight_rest(
    c: &CertChain,
    Ghost(cfgv): Ghost<Seq<SpecCertChain>>,
    Ghost(ci): Ghost<nat>,
    local_tp: &[u8],
    Ghost(t0v): Ghost<Seq<u8>>,
    ch: &ClientHello,
    scheme: u16,
    share: usize,
    rand: &[u8; TLS_RAND_LEN],
    sh: Vec<u8>,
    ee: Vec<u8>,
    cert: Vec<u8>,
    z: [u8; 32],
    salt: [u8; 32],
    Ghost(pk): Ghost<Seq<u8>>,
    t: CapVec<u8>,
    Ghost(t2): Ghost<Seq<u8>>,
    th2: [u8; 32],
    hs: HsSecrets,
    Tracked(bud): Tracked<&mut Budget>,
) -> (r: Result<(Vec<TlsEvent>, [u8; 32]), u64>)
    requires
        old(bud).n() >= c_sign_pk() + c_flight_tail(),
        chain_wf(c@),
        ci < cfgv.len(),
        cfgv[ci as int] == c@,
        local_tp@.len() <= 1024,
        scheme == key_scheme(c@.key),
        ch@.key_shares matches Some(ks) && share < ks.len() && ks[share as int].group == SECP256R1,
        rand@.subrange(0, 32) != HRR_RANDOM@,
        spec_p256_public_key(rand@.subrange(32, 64)) == Some(pk),
        spec_p256_ecdh(rand@.subrange(32, 64), ch@.key_shares.unwrap()[share as int].key_exchange) == Some(z@),
        sh@ == spec_server_hello_bytes(rand@.subrange(0, 32), ch@.legacy_session_id, SECP256R1, pk),
        ee@ == spec_encrypted_extensions_bytes(local_tp@),
        cert@ == spec_certificate_bytes(c@.der),
        sh@.len() <= 0x1000,
        ee@.len() <= 0x1000,
        cert@.len() <= 0x100_0004,
        salt@ == rand@.subrange(64, 96),
        t.wf(),
        t@ == t2,
        t2 == t0v + sh@ + ee@ + cert@,
        t@.len() <= 0x200_0000,
        t@.len() + 0x1_0008 + 36 <= t.cap(),
        th2@ == spec_sha256(t2),
        hs.hs@ == spec_handshake_secret(z@),
        hs.client@ == spec_hkdf_expand_label(hs.hs@, LABEL_C_HS@, spec_sha256(t0v + sh@), 32),
        hs.server@ == spec_hkdf_expand_label(hs.hs@, LABEL_S_HS@, spec_sha256(t0v + sh@), 32),
    ensures
        match spec_flight(cfgv, local_tp@, t0v, ch@, ci, scheme, share as nat, rand@) {
            Err(e) => r == Err::<(Vec<TlsEvent>, [u8; 32]), u64>(e),
            Ok(f) => (r matches Ok((evs, vd)) ==> evs.deep_view() == f.events && vd@ == f.client_vd)
                && (r matches Err(e) ==> e == ALERT_INTERNAL_ERROR),
        },
        // Rule 5: the flight's key exchange or signature error (RFC 8446 §4.2.8.2, §6.2).
        r matches Err(e) ==> allowed_flight_err(cfgv, local_tp@, t0v, ch@, ci, scheme, share as nat, rand@, e),
        r is Ok <==> spec_flight(
            cfgv,
            local_tp@,
            t0v,
            ch@,
            ci,
            scheme,
            share as nat,
            rand@,
        ) is Ok,
        old(bud).n() - final(bud).n() <= c_sign_pk() + c_flight_tail(),
{
    hide(spec_sha256);
    hide(spec_hkdf_expand_label);
    hide(spec_hmac_sha256);
    hide(spec_finished_key);
    hide(spec_handshake_secret);
    hide(spec_master_secret);
    hide(spec_certificate_verify_bytes);
    hide(spec_finished_bytes);
    hide(spec_cv_signature);
    //= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.3
    //# Servers MUST send this message when authenticating
    //# via a certificate.
    let sig = match sign_cv_r(&c.key, &th2, &salt, Tracked(bud)) {
        Ok(s) => s,
        Err(e) => {
            proof {
                lemma_flight_sig_err(cfgv, local_tp@, t0v, ch@, ci, scheme, share as nat, rand@, pk, z@, t2);
            }
            return Err(e);
        },
    };
    proof {
        lemma_sig_facts(c.key@, th2@, salt@, sig@);
    }
    let (data, cfin, c_ap, s_ap, Ghost(sfin), Ghost(master)) = flight_tail(t, &ee, &cert, scheme, &sig, &hs, Tracked(bud));
    proof {
        lemma_flight_ok(
            cfgv,
            local_tp@,
            t0v,
            ch@,
            ci,
            scheme,
            share as nat,
            rand@,
            pk,
            z@,
            sig@,
            hs@,
            sfin,
            master,
            c_ap@,
            s_ap@,
            cfin@,
        );
    }

    let evs = flight_events(&ch.transport_params, sh, &hs, data, c_ap, s_ap);
    Ok((evs, cfin))
}

/// `(chain, scheme, share)` is a `Choice::Proceed` from `negotiate` (the facts of
/// `theorem_proceed_facts`). Returns the events and the client Finished verify_data to expect.
#[verifier::spinoff_prover]
pub fn build_flight(
    cfg: &ServerConfig,
    local_tp: &[u8],
    t0: Vec<u8>,
    ch: &ClientHello,
    chain: usize,
    scheme: u16,
    share: usize,
    rand: &[u8; TLS_RAND_LEN],
    Tracked(bud): Tracked<&mut Budget>,
) -> (r: Result<(Vec<TlsEvent>, [u8; 32]), u64>)
    requires
        old(bud).n() >= c_build_flight(),
        cfg.wf(),
        local_tp@.len() <= 1024,
        t0@.len() <= 0x2_0000,
        exists|b: Seq<u8>| rfc_client_hello(b) == Ok::<SpecClientHello, u64>(ch@),
        chain < cfg@.len(),
        scheme == key_scheme(cfg@[chain as int].key),
        ch@.sig_algs.contains(scheme),
        ch@.key_shares matches Some(ks) && share < ks.len() && ks[share as int].group == SECP256R1,
        ch@.alpn matches Some(a) && a.contains(H3_ALPN@),
    ensures
        match spec_flight(cfg@, local_tp@, t0@, ch@, chain as nat, scheme, share as nat, rand@) {
            Err(e) => r == Err::<(Vec<TlsEvent>, [u8; 32]), u64>(e),
            Ok(f) => (r matches Ok((evs, vd)) ==> evs.deep_view() == f.events && vd@ == f.client_vd)
                && (r matches Err(e) ==> e == ALERT_INTERNAL_ERROR),
        },
        // Rule 5: the flight's key exchange or signature error (RFC 8446 §4.2.8.2, §6.2).
        r matches Err(e) ==> allowed_flight_err(cfg@, local_tp@, t0@, ch@, chain as nat, scheme, share as nat, rand@, e),
        r is Ok <==> spec_flight(
            cfg@,
            local_tp@,
            t0@,
            ch@,
            chain as nat,
            scheme,
            share as nat,
            rand@,
        ) is Ok,
        old(bud).n() - final(bud).n() <= c_build_flight(),
{
    hide(spec_server_hello_bytes);
    hide(rfc_client_hello);
    hide(zeros32);
    hide(spec_sha256);
    hide(spec_hkdf_expand_label);
    hide(spec_hmac_sha256);
    hide(spec_handshake_secret);
    hide(spec_p256_public_key);
    hide(spec_p256_ecdh);
    hide(spec_encrypted_extensions_bytes);
    hide(spec_certificate_bytes);
    let ghost t0v = t0@;
    let c = &cfg.chains[chain];
    assert(cfg@[chain as int] == c@);
    assert(chain_wf(cfg@[chain as int]));
    proof {
        lemma_flight_kx_err(cfg@, local_tp@, t0v, ch@, chain as nat, scheme, share as nat, rand@);
    }
    let (sh, ee, cert, z, salt, Ghost(pk)) = match flight_kx(cfg, local_tp, ch, chain, share, rand, Tracked(bud)) {
        Ok(k) => k,
        Err(e) => return Err(e),
    };
    // Sized from bounds, not from the transcript's length: `t0` (<= 0x2_0000) and the ServerHello (<= 0x1000) by their
    // bounds, EncryptedExtensions and Certificate by the config (`local_tp`, the chain), then room for the largest
    // CertificateVerify and Finished; its zero-fill (ruling R8), once per handshake, is constant in the state. No entry
    // point calls this path (the server's flight is `flight_s::build_flight_s_b`): its budget covers the hashes, the key
    // schedule and the signature, not the copies.
    let mut t: CapVec<u8> = CapVec::new(0x2_0000 + 0x1000 + ee.len() + cert.len() + 0x1_0008 + 36);
    let _ = t.push_slice(t0.as_slice());
    let _ = t.push_slice(sh.as_slice());
    let ghost t1 = t@;
    proof {
        lemma_flight_sha(t1.len());
    }
    let th1 = sha256(t.as_slice(), Tracked(bud));
    let hs = handshake_secrets(&z, &th1, Tracked(bud));
    let _ = t.push_slice(ee.as_slice());
    let _ = t.push_slice(cert.as_slice());
    let ghost t2 = t@;
    proof {
        lemma_flight_sha(t2.len());
    }
    let th2 = sha256(t.as_slice(), Tracked(bud));

    flight_rest(c, Ghost(cfg@), Ghost(chain as nat), local_tp, Ghost(t0v), ch, scheme, share, rand, sh, ee, cert, z, salt, Ghost(pk), t, Ghost(t2), th2, hs, Tracked(bud))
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
