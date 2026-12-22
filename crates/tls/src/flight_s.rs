//! The server flight on the streaming transcript (9b5 Task 16, fills TLS-3 and TLS-7's T8/T11): every message is
//! written into one exact `CapVec` (no `Vec` growth), absorbed into the `Sha256Stream` that holds the transcript, and
//! the four transcript hashes are snapshots.
//!
//! Cost convention (transcript.rs's): one unit per element written (a `CapVec`'s zero-fill at creation included,
//! ruling R8) and per byte absorbed; each crypto call (P-256, ECDSA/RSA, HKDF/HMAC) is a fixed-size computation with no
//! input-dependent loop and is charged a documented constant just before it (`snapshot_b`'s convention for
//! `sha256_block`; carryover sc-budget-unticked, ctmir's `cost_rel_mir`, owns checking such constants).
use crate::codes::*;
use crate::config::*;
use crate::flight::*;
use crate::schedule::*;
use crate::server_msgs::*;
use crate::sign::*;
use crate::transcript::*;
#[allow(unused_imports)]
use crate::client_hello::*;
#[allow(unused_imports)]
use crate::ext::*;
#[allow(unused_imports)]
use crate::handshake::*;
#[allow(unused_imports)]
use crate::hkdf_label::*;
#[allow(unused_imports)]
use crate::pl::*;
#[allow(unused_imports)]
use crypto::hmac::*;
use crypto::p256::*;
#[allow(unused_imports)]
use crypto::sha256::*;
use byteq::budget::{tick, Budget};
use byteq::capvec::CapVec;
use byteq::wipe::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

// =============================================================================
// Constants
// =============================================================================

/// A P-256 scalar multiplication: `c_p256_public_key()` (147,776), which `c_p256_ecdh()` (147,744) is under.
pub const K_P256: u64 = 0x2_4140;

/// A CertificateVerify signature: `c_sign_pk()`, `sign_cv`'s stated work at the largest RSA key `rsa_key_wf` admits
/// (RSA-4096, `c_rsa_sign_max()` 0x680_0000) plus `cv_content`'s 260: the sum of the parts, no allowance.
pub const K_SIGN: u64 = 0x680_0104;

/// One key-schedule step (an HKDF-Extract or Expand-Label, an HMAC: a few SHA-256 blocks).
pub const K_KDF: u64 = 0x400;

/// ServerHello with an empty legacy_session_id_echo and a 65-byte secp256r1 share.
pub const SH_LEN: usize = 123;

/// HelloRetryRequest with an empty legacy_session_id_echo.
pub const HRR_LEN: usize = 56;

// =============================================================================
// CapVec writers (O(1) each, no loop)
// =============================================================================

pub open spec fn room(out: CapVec<u8>, k: nat) -> bool {
    out.wf() && out@.len() + k <= out.cap()
}

fn c_u8(out: &mut CapVec<u8>, x: u8)
    requires
        room(*old(out), 1),
    ensures
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@ == old(out)@.push(x),
{
    out.push(x);
}

fn c_u16(out: &mut CapVec<u8>, x: u16)
    requires
        room(*old(out), 2),
    ensures
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@ == old(out)@ + spec_be_bytes(x as nat, 2),
{
    out.push((x / 256) as u8);
    out.push((x % 256) as u8);
    assert(final(out)@ =~= old(out)@ + spec_be_bytes(x as nat, 2));
}

/// A vector's length header.
fn c_len(out: &mut CapVec<u8>, ceiling: usize, n: usize)
    requires
        n <= ceiling < 0x100_0000,
        room(*old(out), len_width(ceiling as nat)),
    ensures
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@ == old(out)@ + spec_be_bytes(n as nat, len_width(ceiling as nat)),
{
    if ceiling >= 0x1_0000 {
        out.push((n / 65536) as u8);
    }
    if ceiling >= 0x100 {
        out.push(((n / 256) % 256) as u8);
    }
    out.push((n % 256) as u8);
    proof {
        if ceiling >= 0x1_0000 {
            assert(n / 65536 < 256) by (nonlinear_arith)
                requires
                    n < 0x100_0000,
            ;
        }
    }
    assert(final(out)@ =~= old(out)@ + spec_be_bytes(n as nat, len_width(ceiling as nat)));
}

/// HelloRetryRequest's extensions for secp256r1: key_share's selected_group, then supported_versions (12 bytes).
fn c_hrr_exts(out: &mut CapVec<u8>)
    requires
        room(*old(out), 12),
    ensures
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@ == old(out)@ + spec_ext_bytes(EXT_KEY_SHARE, spec_be_bytes(SECP256R1 as nat, 2))
            + spec_sh_versions_bytes(),
{
    let ghost m1 = out@;
    c_u16(out, EXT_KEY_SHARE);
    c_len(out, 0xffff, 2);
    c_u16(out, SECP256R1);
    c_u16(out, EXT_SUPPORTED_VERSIONS);
    c_len(out, 0xffff, 2);
    c_u16(out, TLS13);
    proof {
        assert(spec_be_bytes(SECP256R1 as nat, 2).len() == 2);
        assert(spec_be_bytes(TLS13 as nat, 2).len() == 2);
        assert(out@ =~= m1 + spec_ext_bytes(EXT_KEY_SHARE, spec_be_bytes(SECP256R1 as nat, 2))
            + spec_sh_versions_bytes());
    }
}

/// EncryptedExtensions' ALPN extension (`h3`): 9 bytes.
fn c_alpn(out: &mut CapVec<u8>)
    requires
        room(*old(out), 9),
    ensures
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@ == old(out)@ + spec_ext_bytes(EXT_ALPN, spec_vec_bytes(0xffff, spec_vec_bytes(255, H3_ALPN@))),
{
    let ghost m1 = out@;
    c_u16(out, EXT_ALPN);
    c_len(out, 0xffff, 5);
    c_len(out, 0xffff, 3);
    c_len(out, 255, 2);
    c_u8(out, H3_ALPN[0]);
    c_u8(out, H3_ALPN[1]);
    proof {
        lemma_vl(255, H3_ALPN@);
        lemma_vl(0xffff, spec_vec_bytes(255, H3_ALPN@));
        assert(H3_ALPN@ =~= seq![H3_ALPN[0], H3_ALPN[1]]);
        assert(final(out)@ =~= m1 + spec_ext_bytes(EXT_ALPN, spec_vec_bytes(0xffff, spec_vec_bytes(255, H3_ALPN@))));
    }
}

/// `lemma_vlen` for callers here.
proof fn lemma_vl(ceiling: nat, c: Seq<u8>)
    ensures
        spec_vec_bytes(ceiling, c).len() == len_width(ceiling) + c.len(),
        spec_be_bytes(c.len(), len_width(ceiling)).len() == len_width(ceiling),
{
    assert(spec_be_bytes(c.len(), len_width(ceiling)).len() == len_width(ceiling));
}

// =============================================================================
// Spec lengths
// =============================================================================

proof fn lemma_sh_bytes_len(random: Seq<u8>, pk: Seq<u8>)
    requires
        random.len() == 32,
        pk.len() == 65,
    ensures
        spec_server_hello_bytes(random, seq![], SECP256R1, pk).len() == SH_LEN,
{
    assert(spec_be_bytes(SECP256R1 as nat, 2).len() == 2);
    lemma_vl(0xffff, pk);
    let ks = spec_be_bytes(SECP256R1 as nat, 2) + spec_vec_bytes(0xffff, pk);
    lemma_vl(0xffff, ks);
    assert(spec_be_bytes(EXT_KEY_SHARE as nat, 2).len() == 2);
    assert(spec_be_bytes(EXT_SUPPORTED_VERSIONS as nat, 2).len() == 2);
    assert(spec_be_bytes(TLS13 as nat, 2).len() == 2);
    lemma_vl(0xffff, spec_be_bytes(TLS13 as nat, 2));
    let exts = spec_sh_key_share_bytes(SECP256R1, pk) + spec_sh_versions_bytes();
    assert(exts.len() == 79);
    assert(spec_be_bytes(LEGACY_VERSION as nat, 2).len() == 2);
    assert(spec_be_bytes(TLS_AES_128_GCM_SHA256 as nat, 2).len() == 2);
    lemma_vl(32, seq![]);
    lemma_vl(0xffff, exts);
    lemma_vl(0xff_ffff, spec_hello_body_bytes(random, seq![], exts));
}

proof fn lemma_ee_bytes_len(tp: Seq<u8>)
    requires
        tp.len() <= 1024,
    ensures
        spec_encrypted_extensions_bytes(tp).len() == 19 + tp.len(),
{
    let names = spec_vec_bytes(255, H3_ALPN@);
    lemma_vl(255, H3_ALPN@);
    lemma_vl(0xffff, names);
    assert(spec_be_bytes(EXT_ALPN as nat, 2).len() == 2);
    assert(spec_be_bytes(EXT_QUIC_TRANSPORT_PARAMETERS as nat, 2).len() == 2);
    lemma_vl(0xffff, spec_vec_bytes(0xffff, names));
    lemma_vl(0xffff, tp);
    let exts = spec_ext_bytes(EXT_ALPN, spec_vec_bytes(0xffff, names)) + spec_ext_bytes(
        EXT_QUIC_TRANSPORT_PARAMETERS,
        tp,
    );
    lemma_vl(0xffff, exts);
    lemma_vl(0xff_ffff, spec_vec_bytes(0xffff, exts));
}

proof fn lemma_cv_bytes_len(scheme: u16, sig: Seq<u8>)
    requires
        sig.len() <= 0xffff,
    ensures
        spec_certificate_verify_bytes(scheme, sig).len() == 8 + sig.len(),
{
    assert(spec_be_bytes(scheme as nat, 2).len() == 2);
    lemma_vl(0xffff, sig);
    lemma_vl(0xff_ffff, spec_be_bytes(scheme as nat, 2) + spec_vec_bytes(0xffff, sig));
}

proof fn lemma_fin_bytes_len(vd: Seq<u8>)
    requires
        vd.len() == 32,
    ensures
        spec_finished_bytes(vd).len() == 36,
{
    lemma_vl(0xff_ffff, vd);
}

/// A capped chain's Certificate message.
pub proof fn lemma_cert_capped(chain: Seq<Seq<u8>>)
    requires
        cert_chain_ok(chain),
        chain_capped(chain),
    ensures
        spec_certificate_bytes(chain).len() <= MAX_CERT_CHAIN + 8,
{
    lemma_vl(255, seq![]);
    lemma_vl(0xff_ffff, spec_cert_entries_bytes(chain));
    lemma_vl(0xff_ffff, spec_vec_bytes(255, seq![]) + spec_vec_bytes(0xff_ffff, spec_cert_entries_bytes(chain)));
}

/// Finished and message_hash are both the 4-byte header and 32 bytes.
pub proof fn lemma_36(vd: Seq<u8>)
    requires
        vd.len() == 32,
    ensures
        spec_finished_bytes(vd) == seq![HT_FINISHED, 0u8, 0u8, 32u8] + vd,
{
    assert(spec_be_bytes(32, 3) =~= seq![0u8, 0u8, 32u8]);
    assert(spec_finished_bytes(vd) =~= seq![HT_FINISHED, 0u8, 0u8, 32u8] + vd);
}

pub proof fn lemma_hrr_bytes_len()
    ensures
        spec_hello_retry_request_bytes(seq![], SECP256R1).len() == HRR_LEN,
{
    assert(spec_be_bytes(SECP256R1 as nat, 2).len() == 2);
    assert(spec_be_bytes(EXT_KEY_SHARE as nat, 2).len() == 2);
    assert(spec_be_bytes(EXT_SUPPORTED_VERSIONS as nat, 2).len() == 2);
    assert(spec_be_bytes(TLS13 as nat, 2).len() == 2);
    lemma_vl(0xffff, spec_be_bytes(SECP256R1 as nat, 2));
    lemma_vl(0xffff, spec_be_bytes(TLS13 as nat, 2));
    let exts = spec_ext_bytes(EXT_KEY_SHARE, spec_be_bytes(SECP256R1 as nat, 2)) + spec_sh_versions_bytes();
    assert(exts.len() == 12);
    assert(spec_be_bytes(LEGACY_VERSION as nat, 2).len() == 2);
    assert(spec_be_bytes(TLS_AES_128_GCM_SHA256 as nat, 2).len() == 2);
    lemma_vl(32, seq![]);
    lemma_vl(0xffff, exts);
    lemma_vl(0xff_ffff, spec_hello_body_bytes(HRR_RANDOM@, seq![], exts));
}

/// The parser's key share: the share itself, or, for a share that is not 65 bytes (no secp256r1 point, so
/// `sec1_decode` refuses it and ECDH with it fails), the empty string, which ECDH refuses the same way.
pub open spec fn peer_ok(rpeer: Seq<u8>, peer: Seq<u8>) -> bool {
    peer == rpeer || (rpeer.len() != 65 && peer.len() == 0)
}

proof fn lemma_peer_ecdh(d: Seq<u8>, rpeer: Seq<u8>, peer: Seq<u8>)
    requires
        peer_ok(rpeer, peer),
    ensures
        spec_p256_ecdh(d, peer) == spec_p256_ecdh(d, rpeer),
{
    if peer != rpeer {
        assert(sec1_decode(peer) is None);
        assert(sec1_decode(rpeer) is None);
    }
}

/// The flight's ClientHello facts (`build_flight_s_b`'s requires, `theorem_proceed_facts`), with QUIC's empty session id.
pub open spec fn flight_ch_ok(cfg: Seq<SpecCertChain>, ch: SpecClientHello, chain: nat, scheme: u16, share: nat) -> bool {
    &&& exists|b: Seq<u8>| rfc_client_hello(b) == Ok::<SpecClientHello, u64>(ch)
    &&& chain < cfg.len()
    &&& scheme == key_scheme(cfg[chain as int].key)
    &&& ch.sig_algs.contains(scheme)
    &&& ch.key_shares matches Some(ks) && share < ks.len() && ks[share as int].group == SECP256R1
    &&& ch.alpn matches Some(a) && a.contains(H3_ALPN@)
    &&& ch.legacy_session_id == Seq::<u8>::empty()
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.8.2
//# For the curves secp256r1, secp384r1, and secp521r1, peers MUST
//# validate each other's public value Q by ensuring that the point is a
//# valid point on the elliptic curve.
//= https://www.rfc-editor.org/rfc/rfc8446#section-6.2
//# internal_error:  An internal error unrelated to the peer or the
//# correctness of the protocol (such as a memory allocation failure)
//# makes it impossible to continue.
/// Rule 5: the server flight's error is `spec_flight`'s (its key exchange or its signature, above).
pub open spec fn allowed_flight_err(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    t0: Seq<u8>,
    ch: SpecClientHello,
    chain: nat,
    scheme: u16,
    share: nat,
    rand: Seq<u8>,
    e: u64,
) -> bool {
    spec_flight(cfg, tp, t0, ch, chain, scheme, share, rand) == Err::<SpecFlight, u64>(e)
}

/// `allowed_flight_err` is not vacuous: when our ephemeral key fails, the flight's only error is internal_error.
proof fn lemma_allowed_flight_err_rejects(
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
        spec_p256_public_key(rand.subrange(32, 64)) is None,
    ensures
        !allowed_flight_err(cfg, tp, t0, ch, chain, scheme, share, rand, ALERT_ILLEGAL_PARAMETER),
        allowed_flight_err(cfg, tp, t0, ch, chain, scheme, share, rand, ALERT_INTERNAL_ERROR),
{
    lemma_flight_kx_err(cfg, tp, t0, ch, chain, scheme, share, rand);
}

pub open spec fn ch_peer(ch: SpecClientHello, share: nat) -> Seq<u8> {
    ch.key_shares.unwrap()[share as int].key_exchange
}

/// Each part's cost bound.
pub open spec fn x_kx() -> nat {
    2 * K_P256 as nat + 0x200
}

pub open spec fn x_mid() -> nat {
    0x4_4000
}

pub open spec fn x_tail() -> nat {
    0xA_4000
}

pub open spec fn x_ev() -> nat {
    0x2_0100
}

/// The flight's cost: the parts and the signature.
pub open spec fn x_flight() -> nat {
    x_kx() + x_mid() + K_SIGN as nat + x_tail() + x_ev()
}

/// A transcript hash (`snapshot` on the budget, its result alone).
pub(crate) fn snap_b(h: &Sha256Stream, Tracked(b): Tracked<&mut Budget>) -> (r: [u8; 32])
    requires
        h.wf(),
        old(b).n() >= c_snap(),
    ensures
        r@ == spec_sha256(h@),
        old(b).n() - final(b).n() <= c_snap(),
{
    h.snapshot_b(Tracked(b))
}

/// The events' views.
pub open spec fn evs_view(v: Seq<TlsEvent>) -> Seq<SpecTlsEvent> {
    v.map_values(|e: TlsEvent| e.deep_view())
}

/// Appending to a `CapVec<TlsEvent>`, in views.
pub proof fn lemma_evs_push(v: Seq<TlsEvent>, e: TlsEvent)
    ensures
        evs_view(v.push(e)) == evs_view(v) + seq![e.deep_view()],
{
    assert(evs_view(v.push(e)) =~= evs_view(v) + seq![e.deep_view()]);
}

// =============================================================================
// The flight's send bytes (TlsApi::on_crypto's per-call bound, crate::send_bound)
// =============================================================================

/// The most bytes one flight sends (`Send` data at both levels): the ServerHello (`SH_LEN`, QUIC's empty session id),
/// then EncryptedExtensions (19 + our transport parameters, at most 1024), Certificate (`MAX_CERT_CHAIN` + 8),
/// CertificateVerify (8 + a signature, at most `CV_SIG_MAX` bytes: `lemma_cv_sig_len`) and Finished (36).
pub const FLIGHT_SEND_MAX: usize = SH_LEN + (19 + 1024) + (MAX_CERT_CHAIN + 8) + (8 + CV_SIG_MAX) + 36;

/// Our public key's encoding: 65 bytes, or 1 for the point at infinity.
proof fn lemma_pk_len(d: Seq<u8>)
    requires
        spec_p256_public_key(d) is Some,
    ensures
        spec_p256_public_key(d)->Some_0.len() <= 65,
{
    match scalar_mult(crypto::bytes::os2ip(d), p256_g()) {
        SpecPoint::Infinity => {},
        SpecPoint::Affine(x, y) => {
            crypto::bytes::lemma_i2osp_len(x as nat, 32);
            crypto::bytes::lemma_i2osp_len(y as nat, 32);
        },
    }
}

/// A ServerHello with an empty session id and a key share of at most 65 bytes.
proof fn lemma_sh_len_pk(random: Seq<u8>, pk: Seq<u8>)
    requires
        random.len() == 32,
        pk.len() <= 65,
    ensures
        spec_server_hello_bytes(random, seq![], SECP256R1, pk).len() == 58 + pk.len(),
{
    assert(spec_be_bytes(SECP256R1 as nat, 2).len() == 2);
    lemma_vl(0xffff, pk);
    let ks = spec_be_bytes(SECP256R1 as nat, 2) + spec_vec_bytes(0xffff, pk);
    lemma_vl(0xffff, ks);
    assert(spec_be_bytes(EXT_KEY_SHARE as nat, 2).len() == 2);
    assert(spec_be_bytes(EXT_SUPPORTED_VERSIONS as nat, 2).len() == 2);
    assert(spec_be_bytes(TLS13 as nat, 2).len() == 2);
    lemma_vl(0xffff, spec_be_bytes(TLS13 as nat, 2));
    let exts = spec_sh_key_share_bytes(SECP256R1, pk) + spec_sh_versions_bytes();
    assert(exts.len() == 14 + pk.len());
    assert(spec_be_bytes(LEGACY_VERSION as nat, 2).len() == 2);
    assert(spec_be_bytes(TLS_AES_128_GCM_SHA256 as nat, 2).len() == 2);
    lemma_vl(32, seq![]);
    lemma_vl(0xffff, exts);
    lemma_vl(0xff_ffff, spec_hello_body_bytes(random, seq![], exts));
}

/// Finished's verify_data is an HMAC-SHA256 output: 32 bytes.
proof fn lemma_vd_len(base: Seq<u8>, msgs: Seq<u8>)
    ensures
        spec_verify_data(base, msgs).len() == 32,
{
    let k0 = hmac_k0(spec_finished_key(base));
    let ipad = Seq::new(64, |i: int| 0x36u8);
    let opad = Seq::new(64, |i: int| 0x5cu8);
    lemma_spec_sha256_len(
        crypto::bytes::xor_bytes(k0, opad) + spec_sha256(crypto::bytes::xor_bytes(k0, ipad) + spec_sha256(msgs)),
    );
}

/// Five events, two of them `Send`s: the send bytes are the two data lengths.
proof fn lemma_send5(e: Seq<SpecTlsEvent>, a: Seq<u8>, b: Seq<u8>)
    requires
        e.len() == 5,
        e[0] is PeerParams,
        e[1] matches SpecTlsEvent::Send { data, .. } && data == a,
        e[2] is Secrets,
        e[3] matches SpecTlsEvent::Send { data, .. } && data == b,
        e[4] is Secrets,
    ensures
        crate::api::tls_send_bytes(e) == a.len() + b.len(),
{
    reveal_with_fuel(crate::api::tls_send_bytes, 6);
    let e4 = e.drop_last();
    let e3 = e4.drop_last();
    let e2 = e3.drop_last();
    let e1 = e2.drop_last();
    let e0 = e1.drop_last();
    assert(e4.last() == e[3]);
    assert(e3.last() == e[2]);
    assert(e2.last() == e[1]);
    assert(e1.last() == e[0]);
    assert(e0.len() == 0);
}

/// A flight sends at most `FLIGHT_SEND_MAX` bytes, for a chain within the configuration's caps and our parameters'
/// 1024 bytes.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_flight_send(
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
        chain < cfg.len(),
        chain_wf(cfg[chain as int]),
        chain_capped(cfg[chain as int].der),
        tp.len() <= 1024,
        ch.legacy_session_id.len() == 0,
        rand.len() == TLS_RAND_LEN,
    ensures
        crate::api::tls_send_bytes(spec_flight(cfg, tp, t0, ch, chain, scheme, share, rand)->Ok_0.events)
            <= FLIGHT_SEND_MAX,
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
    hide(spec_verify_data);
    reveal(spec_flight);
    let d = rand.subrange(32, 64);
    let random = rand.subrange(0, 32);
    let pk = spec_p256_public_key(d)->Some_0;
    let peer = ch.key_shares.unwrap()[share as int].key_exchange;
    let z = spec_p256_ecdh(d, peer)->Some_0;
    let sh = spec_server_hello_bytes(random, ch.legacy_session_id, SECP256R1, pk);
    let t1 = t0 + sh;
    let hs = spec_handshake_secret(z);
    let s_hs = spec_derive_secret(hs, LABEL_S_HS@, t1);
    let ee = spec_encrypted_extensions_bytes(tp);
    let cert = spec_certificate_bytes(cfg[chain as int].der);
    let t2 = t1 + ee + cert;
    let sig = spec_cv_signature(cfg[chain as int].key, spec_sha256(t2), rand.subrange(64, 96))->Some_0;
    let cv = spec_certificate_verify_bytes(scheme, sig);
    let t3 = t2 + cv;
    let vd = spec_verify_data(s_hs, t3);
    let fin = spec_finished_bytes(vd);
    lemma_pk_len(d);
    assert(ch.legacy_session_id =~= Seq::<u8>::empty());
    lemma_sh_len_pk(random, pk);
    lemma_ee_bytes_len(tp);
    lemma_cert_capped(cfg[chain as int].der);
    crate::flight::lemma_sig_len(cfg[chain as int].key, spec_sha256(t2), rand.subrange(64, 96), sig);
    lemma_cv_bytes_len(scheme, sig);
    lemma_vd_len(s_hs, t3);
    lemma_fin_bytes_len(vd);
    let f = spec_flight(cfg, tp, t0, ch, chain, scheme, share, rand)->Ok_0;
    lemma_send5(f.events, sh, ee + cert + cv + fin);
}

/// EncryptedExtensions from its pieces as `ser_ee_b` writes them (apart for the rlimit).
proof fn lemma_ee_out(tp: Seq<u8>, m1: Seq<u8>, out: Seq<u8>)
    requires
        tp.len() <= 1024,
        m1 == seq![HT_ENCRYPTED_EXTENSIONS] + spec_be_bytes((15 + tp.len()) as nat, len_width(0xff_ffff))
            + spec_be_bytes((13 + tp.len()) as nat, len_width(0xffff)),
        out == m1 + spec_ext_bytes(EXT_ALPN, spec_vec_bytes(0xffff, spec_vec_bytes(255, H3_ALPN@))) + spec_be_bytes(
            EXT_QUIC_TRANSPORT_PARAMETERS as nat,
            2,
        ) + spec_vec_bytes(0xffff, tp),
    ensures
        out == spec_encrypted_extensions_bytes(tp),
{
    let names = spec_vec_bytes(255, H3_ALPN@);
    let exts = spec_ext_bytes(EXT_ALPN, spec_vec_bytes(0xffff, names)) + spec_ext_bytes(
        EXT_QUIC_TRANSPORT_PARAMETERS,
        tp,
    );
    lemma_ee_bytes_len(tp);
    lemma_vl(255, H3_ALPN@);
    lemma_vl(0xffff, names);
    lemma_vl(0xffff, tp);
    assert(out =~= m1 + exts);
    lemma_vl(0xffff, exts);
    lemma_vl(0xff_ffff, spec_vec_bytes(0xffff, exts));
    assert(out =~= spec_encrypted_extensions_bytes(tp));
}


/// A vector: its header and `c`, one unit per byte.
fn c_vec_b(out: &mut CapVec<u8>, ceiling: usize, c: &[u8], Tracked(b): Tracked<&mut Budget>)
    requires
        c@.len() <= ceiling < 0x100_0000,
        room(*old(out), len_width(ceiling as nat) + c@.len()),
        old(b).n() >= c@.len(),
    ensures
        final(out).wf(),
        final(out).cap() == old(out).cap(),
        final(out)@ == old(out)@ + spec_vec_bytes(ceiling as nat, c@),
        old(b).n() - final(b).n() <= c@.len(),
{
    c_len(out, ceiling, c.len());
    let _ = out.push_slice_b(c, Tracked(b));
    assert(final(out)@ =~= old(out)@ + spec_vec_bytes(ceiling as nat, c@));
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.3
//# legacy_version:  In previous versions of TLS, this field was used for
//# version negotiation and represented the selected version number
//# for the connection.  Unfortunately, some middleboxes fail when
//# presented with new values.  In TLS 1.3, the TLS server indicates
//# its version using the "supported_versions" extension
//# (Section 4.2.1), and the legacy_version field MUST be set to
//# 0x0303, which is the version number for TLS 1.2.  (See Appendix D
//# for details about backward compatibility.)
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.1
//# It MUST set the ServerHello.legacy_version field to
//# 0x0303 (TLS 1.2).
//= https://www.rfc-editor.org/rfc/rfc8446#appendix-D.5
//# Implementations MUST NOT send a ClientHello.legacy_version or
//# ServerHello.legacy_version set to 0x0300 or less.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.3
//# legacy_compression_method:  A single byte which MUST have the
//# value 0.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.1
//# A server which negotiates TLS 1.3 MUST respond by sending
//# a "supported_versions" extension containing the selected version
//# value (0x0304).
//= https://www.rfc-editor.org/rfc/rfc8446#appendix-D.5
//# The security of SSL 3.0 [RFC6101] is considered insufficient for the
//# reasons enumerated in [RFC7568], and it MUST NOT be negotiated for
//# any reason.
//= https://www.rfc-editor.org/rfc/rfc8446#appendix-D.5
//# The security of SSL 2.0 [SSL2] is considered insufficient for the
//# reasons enumerated in [RFC6176], and it MUST NOT be negotiated for
//# any reason.
//= https://www.rfc-editor.org/rfc/rfc9001#section-4.2
//# An endpoint MUST terminate the connection if a
//# version of TLS older than 1.3 is negotiated.
// The only version ever sent is 0x0304.
//= https://www.rfc-editor.org/rfc/rfc8446#appendix-D.5
//# Implementations MUST NOT offer or
//# negotiate RC4 cipher suites for any version of TLS for any reason.
//= https://www.rfc-editor.org/rfc/rfc8446#appendix-D.5
//# Ciphers with a strength less than 112 bits MUST NOT be offered or
//# negotiated for any version of TLS for any reason.
// The only suite ever sent is TLS_AES_128_GCM_SHA256 (128-bit AEAD).
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.3
//# The ServerHello MUST only include
//# extensions which are required to establish the cryptographic
//# context and negotiate the protocol version.  All TLS 1.3
//# ServerHello messages MUST contain the "supported_versions"
//# extension.
//= https://www.rfc-editor.org/rfc/rfc8446#section-9.2
//# All implementations MUST send and use these extensions when offering
//# applicable features:
//= https://www.rfc-editor.org/rfc/rfc8446#appendix-B.3.1.4
//# Values within "obsolete_RESERVED" ranges are used in previous versions
//# of TLS and MUST NOT be offered or negotiated by TLS 1.3
//# implementations.
// The two extensions are key_share, for secp256r1, and supported_versions.
/// ServerHello (empty legacy_session_id_echo, the secp256r1 share `pk`) in an exact buffer: `SH_LEN + 1` for the
/// buffer, 98 for the random and share, 32 for the rest.
pub fn ser_server_hello_b(random: &[u8], pk: &[u8], Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<u8>)
    requires
        random@.len() == 32,
        pk@.len() == 65,
        old(b).n() >= 3 * SH_LEN,
    ensures
        r.wf(),
        r@ == spec_server_hello_bytes(random@, seq![], SECP256R1, pk@),
        r.cap() == SH_LEN,
        old(b).n() - final(b).n() <= 3 * SH_LEN,
{
    proof {
        lemma_sh_bytes_len(random@, pk@);
    }
    let mut out: CapVec<u8> = CapVec::with_slots_b(SH_LEN, Tracked(b));
    tick(Tracked(b), 32);
    let ghost ks = spec_be_bytes(SECP256R1 as nat, 2) + spec_vec_bytes(0xffff, pk@);
    let ghost exts = spec_sh_key_share_bytes(SECP256R1, pk@) + spec_sh_versions_bytes();
    let ghost body = spec_hello_body_bytes(random@, seq![], exts);
    c_u8(&mut out, HT_SERVER_HELLO);
    c_len(&mut out, 0xff_ffff, 119);
    let ghost m0 = out@;
    c_u16(&mut out, LEGACY_VERSION);
    let _ = out.push_slice_b(random, Tracked(b));
    c_len(&mut out, 32, 0);
    c_u16(&mut out, TLS_AES_128_GCM_SHA256);
    c_u8(&mut out, 0);
    c_len(&mut out, 0xffff, 79);
    let ghost m1 = out@;
    c_u16(&mut out, EXT_KEY_SHARE);
    c_len(&mut out, 0xffff, 69);
    c_u16(&mut out, SECP256R1);
    c_vec_b(&mut out, 0xffff, pk, Tracked(b));
    let ghost m2 = out@;
    c_u16(&mut out, EXT_SUPPORTED_VERSIONS);
    c_len(&mut out, 0xffff, 2);
    c_u16(&mut out, TLS13);
    proof {
        lemma_vl(0xffff, pk@);
        assert(ks.len() == 69) by {
            assert(spec_be_bytes(SECP256R1 as nat, 2).len() == 2);
        }
        assert(m2 =~= m1 + spec_sh_key_share_bytes(SECP256R1, pk@));
        assert(out@ =~= m1 + exts);
        assert(exts.len() == 79) by {
            lemma_sh_bytes_len(random@, pk@);
            lemma_vl(0xffff, ks);
            lemma_vl(0xffff, spec_be_bytes(TLS13 as nat, 2));
            assert(spec_be_bytes(EXT_KEY_SHARE as nat, 2).len() == 2);
            assert(spec_be_bytes(EXT_SUPPORTED_VERSIONS as nat, 2).len() == 2);
            assert(spec_be_bytes(TLS13 as nat, 2).len() == 2);
        }
        assert(m1 =~= m0 + spec_be_bytes(LEGACY_VERSION as nat, 2) + random@ + spec_vec_bytes(32, seq![])
            + spec_be_bytes(TLS_AES_128_GCM_SHA256 as nat, 2) + seq![0u8] + spec_be_bytes(79, 2));
        assert(out@.skip(4) =~= body);
        assert(body.len() == 119) by {
            lemma_vl(0xff_ffff, body);
        }
        assert(out@ =~= spec_server_hello_bytes(random@, seq![], SECP256R1, pk@));
    }
    out
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.4
//# The server's extensions MUST contain "supported_versions".
/// HelloRetryRequest for secp256r1 (empty legacy_session_id_echo) in an exact buffer.
pub fn ser_hrr_b(Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<u8>)
    requires
        old(b).n() >= 3 * HRR_LEN,
    ensures
        r.wf(),
        r@ == spec_hello_retry_request_bytes(seq![], SECP256R1),
        r.cap() == HRR_LEN,
        old(b).n() - final(b).n() <= 3 * HRR_LEN,
{
    proof {
        lemma_hrr_bytes_len();
    }
    let mut out: CapVec<u8> = CapVec::with_slots_b(HRR_LEN, Tracked(b));
    tick(Tracked(b), 32);
    let ghost exts = spec_ext_bytes(EXT_KEY_SHARE, spec_be_bytes(SECP256R1 as nat, 2)) + spec_sh_versions_bytes();
    let ghost body = spec_hello_body_bytes(HRR_RANDOM@, seq![], exts);
    c_u8(&mut out, HT_SERVER_HELLO);
    c_len(&mut out, 0xff_ffff, 52);
    let ghost m0 = out@;
    c_u16(&mut out, LEGACY_VERSION);
    let _ = out.push_slice_b(&HRR_RANDOM, Tracked(b));
    c_len(&mut out, 32, 0);
    c_u16(&mut out, TLS_AES_128_GCM_SHA256);
    c_u8(&mut out, 0);
    c_len(&mut out, 0xffff, 12);
    let ghost m1 = out@;
    c_hrr_exts(&mut out);
    proof {
        assert(out@ =~= m1 + exts);
        assert(exts.len() == 12) by {
            lemma_hrr_bytes_len();
        }
        assert(m1 =~= m0 + spec_be_bytes(LEGACY_VERSION as nat, 2) + HRR_RANDOM@ + spec_vec_bytes(32, seq![])
            + spec_be_bytes(TLS_AES_128_GCM_SHA256 as nat, 2) + seq![0u8] + spec_be_bytes(12, 2));
        assert(out@.skip(4) =~= body);
        assert(body.len() == 52) by {
            lemma_vl(0xff_ffff, body);
        }
        assert(out@ =~= spec_hello_retry_request_bytes(seq![], SECP256R1));
    }
    out
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.3.1
//= type=exception
//= reason=client-only
//# The client MUST check EncryptedExtensions for the
//# presence of any forbidden extensions and if any are found MUST abort
//# the handshake with an "illegal_parameter" alert.
//= https://www.rfc-editor.org/rfc/rfc9001#section-8.2
//# Endpoints MUST send the quic_transport_parameters extension; endpoints
//# that receive ClientHello or EncryptedExtensions messages without the
//# quic_transport_parameters extension MUST close the connection with an
//# error of type 0x016d (equivalent to a fatal TLS missing_extension
//# alert, see Section 4.8).
// The first half here; the second is `rfc_client_hello`'s step 9.
//= https://www.rfc-editor.org/rfc/rfc9001#section-8.2
//# Endpoints MUST NOT send this extension in a TLS connection that does
//# not use QUIC (such as the use of TLS with TCP defined in [TLS13]).
// by construction: this crate has no record layer; its messages travel only in QUIC CRYPTO frames.
/// EncryptedExtensions (ALPN h3, our transport parameters) in an exact buffer.
pub fn ser_ee_b(tp: &[u8], Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<u8>)
    requires
        tp@.len() <= 1024,
        old(b).n() >= 2 * tp@.len() + 64,
    ensures
        r.wf(),
        r@ == spec_encrypted_extensions_bytes(tp@),
        r.cap() == 19 + tp@.len(),
        old(b).n() - final(b).n() <= 2 * tp@.len() + 64,
{
    proof {
        lemma_ee_bytes_len(tp@);
    }
    let n = 19 + tp.len();
    let mut out: CapVec<u8> = CapVec::with_slots_b(n, Tracked(b));
    tick(Tracked(b), 24);
    c_u8(&mut out, HT_ENCRYPTED_EXTENSIONS);
    c_len(&mut out, 0xff_ffff, 15 + tp.len());
    c_len(&mut out, 0xffff, 13 + tp.len());
    let ghost m1 = out@;
    c_alpn(&mut out);
    c_u16(&mut out, EXT_QUIC_TRANSPORT_PARAMETERS);
    c_vec_b(&mut out, 0xffff, tp, Tracked(b));
    proof {
        lemma_ee_out(tp@, m1, out@);
    }
    out
}

/// CertificateVerify in an exact buffer.
pub fn ser_cv_b(scheme: u16, sig: &[u8], Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<u8>)
    requires
        sig@.len() <= 0xffff,
        old(b).n() >= 2 * sig@.len() + 32,
    ensures
        r.wf(),
        r@ == spec_certificate_verify_bytes(scheme, sig@),
        r.cap() == 8 + sig@.len(),
        old(b).n() - final(b).n() <= 2 * sig@.len() + 32,
{
    proof {
        lemma_cv_bytes_len(scheme, sig@);
    }
    let n = 8 + sig.len();
    let mut out: CapVec<u8> = CapVec::with_slots_b(n, Tracked(b));
    tick(Tracked(b), 8);
    c_u8(&mut out, HT_CERTIFICATE_VERIFY);
    c_len(&mut out, 0xff_ffff, 4 + sig.len());
    let ghost m1 = out@;
    c_u16(&mut out, scheme);
    c_vec_b(&mut out, 0xffff, sig, Tracked(b));
    proof {
        lemma_vl(0xffff, sig@);
        assert(spec_be_bytes(scheme as nat, 2).len() == 2);
        assert(out@ =~= m1 + spec_be_bytes(scheme as nat, 2) + spec_vec_bytes(0xffff, sig@));
        assert(out@ =~= spec_certificate_verify_bytes(scheme, sig@));
    }
    out
}

/// A 36-byte message `ty`, 0, 0, 32, `v`: Finished and message_hash.
pub fn ser_36_b(ty: u8, v: &[u8; 32], Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<u8>)
    requires
        old(b).n() >= 80,
    ensures
        r.wf(),
        r@ == seq![ty, 0u8, 0u8, 32u8] + v@,
        r.cap() == 36,
        old(b).n() - final(b).n() <= 80,
{
    let mut out: CapVec<u8> = CapVec::with_slots_b(36, Tracked(b));
    tick(Tracked(b), 4);
    c_u8(&mut out, ty);
    c_u8(&mut out, 0);
    c_u8(&mut out, 0);
    c_u8(&mut out, 32);
    let _ = out.push_slice_b(v.as_slice(), Tracked(b));
    assert(out@ =~= seq![ty, 0u8, 0u8, 32u8] + v@);
    out
}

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
// The ServerHello random is rand[0..32], drawn for this call; no argument holds the ClientHello's.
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
//= https://www.rfc-editor.org/rfc/rfc8446#section-7.4.2
//# Note that this octet string ("Z" in IEEE 1363 terminology) as output
//# by FE2OSP (the Field Element to Octet String Conversion Primitive) has
//# constant length for any given field; leading zeros found in this octet
//# string MUST NOT be truncated.
// The shared secret `z` is the full 32-octet x-coordinate, a [u8; 32].
/// The key exchange and the ServerHello (none depends on a transcript hash).
fn flight_kx_b(
    rand: &[u8; TLS_RAND_LEN],
    peer: &[u8],
    Ghost(rpeer): Ghost<Seq<u8>>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: Result<(CapVec<u8>, [u8; 32], Ghost<Seq<u8>>), u64>)
    requires
        peer_ok(rpeer, peer@),
        old(b).n() >= x_kx(),
    ensures
        ({
            let d = rand@.subrange(32, 64);
            match r {
                Err(e) => flight_kx_allowed_err(SECP256R1, rand@.subrange(0, 32), d, rpeer, e),
                Ok((sh, z, pk)) => {
                    &&& rand@.subrange(0, 32) != HRR_RANDOM@
                    &&& spec_p256_public_key(d) == Some(pk@)
                    &&& spec_p256_ecdh(d, rpeer) == Some(z@)
                    &&& sh.wf()
                    &&& sh@ == spec_server_hello_bytes(rand@.subrange(0, 32), seq![], SECP256R1, pk@)
                    &&& sh@.len() == SH_LEN
                },
            }
        }),
        old(b).n() - final(b).n() <= x_kx(),
{
    tick(Tracked(b), 32);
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
    // The ServerHello random is rand[0..32]; the ClientHello's random is not among this fn's inputs.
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
    if is_hrr_random_at(rand) {
        return Err(ALERT_INTERNAL_ERROR);
    }
    let d = slice_subrange(rand.as_slice(), 32, 64);
    tick(Tracked(b), K_P256);
    let (pk, Ghost(w1)) = p256_public_key(d);
    proof {
        assert(c_p256_public_key() <= K_P256) by (compute);
        assert(w1 <= K_P256);
    }
    let pk = match pk {
        Some(pk) => pk,
        None => return Err(ALERT_INTERNAL_ERROR),
    };
    assert(pk.deep_view() =~= pk@);
    proof {
        lemma_peer_ecdh(d@, rpeer, peer@);
    }
    tick(Tracked(b), K_P256);
    //= https://www.rfc-editor.org/rfc/rfc8446#section-7.4.2
    //# Note that this octet string ("Z" in IEEE 1363 terminology) as output
    //# by FE2OSP (the Field Element to Octet String Conversion Primitive) has
    //# constant length for any given field; leading zeros found in this octet
    //# string MUST NOT be truncated.
    // The shared secret is the full 32-octet x-coordinate, a [u8; 32].
    let (z, Ghost(w2)) = p256_ecdh(d, peer);
    proof {
        assert(c_p256_ecdh() <= K_P256) by (compute);
        assert(w2 <= K_P256);
    }
    let z = match z {
        Some(z) => z,
        None => return Err(ALERT_ILLEGAL_PARAMETER),
    };
    assert(z.deep_view() =~= z@);
    //= https://www.rfc-editor.org/rfc/rfc8446#section-2
    //# If (EC)DHE key establishment is in use, then the ServerHello contains
    //# a "key_share" extension with the server's ephemeral Diffie-Hellman
    //# share; the server's share MUST be in the same group as one of the
    //# client's shares.
    // `peer` is the client's secp256r1 share (`ch_peer`, `flight_ch_ok`), and ours is secp256r1.
    let random = slice_subrange(rand.as_slice(), 0, 32);
    let sh = ser_server_hello_b(random, pk.as_slice(), Tracked(b));
    Ok((sh, z, Ghost(pk@)))
}

/// From the ServerHello to the transcript hash the signature covers: ServerHello absorbed, the handshake secrets,
/// EncryptedExtensions and the chain's Certificate absorbed.
fn flight_mid_b(
    cfg: &ServerConfig,
    local_tp: &[u8],
    hash: &mut Sha256Stream,
    sh: &CapVec<u8>,
    z: &[u8; 32],
    chain: usize,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: (HsSecrets, CapVec<u8>, [u8; 32]))
    requires
        cfg.wf(),
        chain < cfg@.len(),
        local_tp@.len() <= 1024,
        old(hash).wf(),
        old(hash)@.len() <= 0x2_0000,
        sh.wf(),
        sh@.len() == SH_LEN,
        old(b).n() >= x_mid(),
    ensures
        final(hash).wf(),
        ({
            let t1 = old(hash)@ + sh@;
            let t2 = t1 + spec_encrypted_extensions_bytes(local_tp@) + spec_certificate_bytes(cfg@[chain as int].der);
            &&& final(hash)@ == t2
            &&& r.0.hs@ == spec_handshake_secret(z@)
            &&& r.0.client@ == spec_hkdf_expand_label(r.0.hs@, LABEL_C_HS@, spec_sha256(t1), 32)
            &&& r.0.server@ == spec_hkdf_expand_label(r.0.hs@, LABEL_S_HS@, spec_sha256(t1), 32)
            &&& r.1.wf()
            &&& r.1@ == spec_encrypted_extensions_bytes(local_tp@)
            &&& r.2@ == spec_sha256(t2)
            &&& t2.len() <= 0x2_0000 + SH_LEN + 1043 + MAX_CERT_CHAIN + 8
        }),
        old(b).n() - final(b).n() <= x_mid(),
{
    hide(spec_sha256);
    hide(spec_hkdf_expand_label);
    hide(spec_handshake_secret);
    hide(spec_encrypted_extensions_bytes);
    hide(spec_certificate_bytes);
    proof {
        cfg.lemma_caps();
        assert(chain_wf(cfg@[chain as int]));
        lemma_cert_capped(cfg@[chain as int].der);
    }
    let _ = hash.absorb_b(sh.as_slice(), Tracked(b));
    let th1 = snap_b(hash, Tracked(b));
    tick(Tracked(b), 6 * K_KDF);
    let hs = handshake_secrets(z, &th1);
    //= https://www.rfc-editor.org/rfc/rfc8446#section-4.3.1
    //# In all handshakes, the server MUST send the EncryptedExtensions
    //# message immediately after the ServerHello message.
    //= https://www.rfc-editor.org/rfc/rfc8446#section-4.3.1
    //= type=exception
    //= reason=client-only
    //# The client MUST check EncryptedExtensions for the
    //# presence of any forbidden extensions and if any are found MUST abort
    //# the handshake with an "illegal_parameter" alert.
    let ee = ser_ee_b(local_tp, Tracked(b));
    proof {
        reveal(spec_encrypted_extensions_bytes);
        lemma_ee_bytes_len(local_tp@);
    }
    let _ = hash.absorb_b(ee.as_slice(), Tracked(b));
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
    let cert = cfg.cert_msg(chain);
    let _ = hash.absorb_b(cert, Tracked(b));
    let th2 = snap_b(hash, Tracked(b));
    (hs, ee, th2)
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.3
//# When sent, this message MUST appear immediately after
//# the Certificate message and immediately prior to the Finished
//# message.
// `data` is EncryptedExtensions, Certificate, CertificateVerify, Finished.
/// After the signature: CertificateVerify, the server Finished, the 1-RTT secrets and the client Finished to expect,
/// and the Handshake data (EncryptedExtensions, Certificate, CertificateVerify, Finished) in one exact buffer.
fn flight_tail_b(
    hash: &mut Sha256Stream,
    ee: &CapVec<u8>,
    cert: &[u8],
    scheme: u16,
    sig: &[u8],
    hs: &HsSecrets,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: (CapVec<u8>, [u8; 32], [u8; 32], [u8; 32], Ghost<Seq<u8>>, Ghost<Seq<u8>>))
    requires
        old(hash).wf(),
        old(hash)@.len() <= 0x4_0000,
        ee.wf(),
        ee@.len() <= 1043,
        cert@.len() <= MAX_CERT_CHAIN + 8,
        sig@.len() <= 0xffff,
        old(b).n() >= x_tail(),
    ensures
        final(hash).wf(),
        ({
            let (data, cfin, c_ap, s_ap, sfin, master) = r;
            let t3 = old(hash)@ + spec_certificate_verify_bytes(scheme, sig@);
            let t4 = t3 + spec_finished_bytes(sfin@);
            &&& sfin@ == spec_hmac_sha256(spec_finished_key(hs.server@), spec_sha256(t3))
            &&& master@ == spec_master_secret(hs.hs@)
            &&& c_ap@ == spec_hkdf_expand_label(master@, LABEL_C_AP@, spec_sha256(t4), 32)
            &&& s_ap@ == spec_hkdf_expand_label(master@, LABEL_S_AP@, spec_sha256(t4), 32)
            &&& cfin@ == spec_hmac_sha256(spec_finished_key(hs.client@), spec_sha256(t4))
            &&& data.wf()
            &&& data@ == ee@ + cert@ + spec_certificate_verify_bytes(scheme, sig@) + spec_finished_bytes(sfin@)
        }),
        old(b).n() - final(b).n() <= x_tail(),
{
    hide(spec_sha256);
    hide(spec_hkdf_expand_label);
    hide(spec_hmac_sha256);
    hide(spec_finished_key);
    hide(spec_master_secret);
    hide(spec_certificate_verify_bytes);
    hide(spec_finished_bytes);
    let cv = ser_cv_b(scheme, sig, Tracked(b));
    proof {
        reveal(spec_certificate_verify_bytes);
        lemma_cv_bytes_len(scheme, sig@);
    }
    let _ = hash.absorb_b(cv.as_slice(), Tracked(b));
    let th3 = snap_b(hash, Tracked(b));
    tick(Tracked(b), 3 * K_KDF);
    let sfin = verify_data(&hs.server, &th3);
    let fin = ser_36_b(HT_FINISHED, &sfin, Tracked(b));
    proof {
        reveal(spec_finished_bytes);
        lemma_36(sfin@);
    }
    let _ = hash.absorb_b(fin.as_slice(), Tracked(b));
    let th4 = snap_b(hash, Tracked(b));
    tick(Tracked(b), 7 * K_KDF);
    let mut master = master_secret(&hs.hs);
    let ghost master_v = master@;
    let (c_ap, s_ap) = app_secrets(&master, &th4);
    let cfin = verify_data(&hs.client, &th4);
    //= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.3
    //# When sent, this message MUST appear immediately after
    //# the Certificate message and immediately prior to the Finished
    //# message.
    // by construction: CV goes into `data` right after the Certificate and right before the Finished
    let data = concat4_b(ee.as_slice(), cert, cv.as_slice(), fin.as_slice(), Tracked(b));
    wipe32(&mut master);
    assert(master@ == zeroed(32));
    (data, cfin, c_ap, s_ap, Ghost(sfin@), Ghost(master_v))
}

/// Four byte strings in one exact buffer.
fn concat4_b(a: &[u8], c: &[u8], d: &[u8], e: &[u8], Tracked(b): Tracked<&mut Budget>) -> (r: CapVec<u8>)
    requires
        a@.len() + c@.len() + d@.len() + e@.len() <= 0x4_0000,
        old(b).n() >= 2 * (a@.len() + c@.len() + d@.len() + e@.len()) + 1,
    ensures
        r.wf(),
        r@ == a@ + c@ + d@ + e@,
        old(b).n() - final(b).n() <= 2 * (a@.len() + c@.len() + d@.len() + e@.len()) + 1,
{
    let n = a.len() + c.len() + d.len() + e.len();
    let mut out: CapVec<u8> = CapVec::with_slots_b(n, Tracked(b));
    let _ = out.push_slice_b(a, Tracked(b));
    let _ = out.push_slice_b(c, Tracked(b));
    let _ = out.push_slice_b(d, Tracked(b));
    let _ = out.push_slice_b(e, Tracked(b));
    assert(out@ =~= a@ + c@ + d@ + e@);
    out
}

/// The CertificateVerify signature over `th2` with chain `chain`'s key (salt `rand[64..96]`).
fn flight_sig_b(cfg: &ServerConfig, chain: usize, th2: &[u8; 32], rand: &[u8; TLS_RAND_LEN], Tracked(b): Tracked<&mut Budget>) -> (r: Option<Vec<u8>>)
    requires
        cfg.wf(),
        chain < cfg@.len(),
        old(b).n() >= K_SIGN,
    ensures
        match r {
            Some(s) => spec_cv_signature(cfg@[chain as int].key, th2@, rand@.subrange(64, 96)) == Some(s@)
                && s@.len() <= 0xffff,
            None => spec_cv_signature(cfg@[chain as int].key, th2@, rand@.subrange(64, 96)) is None,
        },
        old(b).n() - final(b).n() <= K_SIGN,
{
    hide(spec_cv_signature);
    let salt: [u8; 32] = [rand[64], rand[65], rand[66], rand[67], rand[68], rand[69], rand[70], rand[71], rand[72], rand[73], rand[74], rand[75], rand[76], rand[77], rand[78], rand[79], rand[80], rand[81], rand[82], rand[83], rand[84], rand[85], rand[86], rand[87], rand[88], rand[89], rand[90], rand[91], rand[92], rand[93], rand[94], rand[95]];
    assert(salt@ =~= rand@.subrange(64, 96));
    proof {
        cfg.lemma_caps();
        assert(chain_wf(cfg@[chain as int]));
    }
    tick(Tracked(b), K_SIGN);
    // the signing key's failure becomes internal_error at the caller (flight_rest_b, allowed_flight_err)
    let (sg, Ghost(w)) = sign_cv(cfg.key_at(chain), th2, &salt);
    proof {
        assert(c_sign_pk() <= K_SIGN) by (compute);
        assert(w <= K_SIGN);
    }
    match sg {
        Ok(s) => {
            proof {
                lemma_sig_len(cfg@[chain as int].key, th2@, salt@, s@);
            }
            Some(s)
        },
        Err(_) => None,
    }
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4
//# Protocol messages MUST be sent in the order defined in Section 4.4.1
//# and shown in the diagrams in Section 2.
// `data` is EncryptedExtensions, Certificate, CertificateVerify, Finished (`flight_tail_b`).
//= https://www.rfc-editor.org/rfc/rfc8446#section-2
//# Application Data MUST NOT be sent prior to sending the Finished
//# message, except as specified in Section 2.3.
// The 1-RTT secrets are the last event, after the Finished; the connection seals no 1-RTT packet before
// on_handshake_complete.
/// The flight's five events, in `spec_flight`'s order (9b4 T8: into the caller's exact event buffer).
fn flight_events_b(
    peer_tp: &[u8],
    sh: CapVec<u8>,
    hs: &HsSecrets,
    data: CapVec<u8>,
    c_ap: &[u8; 32],
    s_ap: &[u8; 32],
    evs: &mut CapVec<TlsEvent>,
    Tracked(b): Tracked<&mut Budget>,
)
    requires
        sh.wf(),
        data.wf(),
        peer_tp@.len() <= 0x1_0000,
        old(evs).wf(),
        old(evs)@.len() + 5 <= old(evs).cap(),
        old(b).n() >= x_ev(),
    ensures
        final(evs).wf(),
        final(evs).cap() == old(evs).cap(),
        evs_view(final(evs)@) == evs_view(old(evs)@) + seq![
            SpecTlsEvent::PeerParams(peer_tp@),
            SpecTlsEvent::Send { level: Level::Initial, data: sh@ },
            SpecTlsEvent::Secrets { level: Level::Handshake, client: hs.client@, server: hs.server@ },
            SpecTlsEvent::Send { level: Level::Handshake, data: data@ },
            SpecTlsEvent::Secrets { level: Level::OneRtt, client: c_ap@, server: s_ap@ },
        ],
        old(b).n() - final(b).n() <= x_ev(),
{
    let mut tpv: CapVec<u8> = CapVec::with_slots_b(peer_tp.len(), Tracked(b));
    let _ = tpv.push_slice_b(peer_tp, Tracked(b));
    let tpv = tpv.into_vec();
    let ghost v0 = evs@;
    tick(Tracked(b), 5);
    let e0 = TlsEvent::PeerParams(tpv);
    let e1 = TlsEvent::Send { level: Level::Initial, data: sh.into_vec() };
    let e2 = TlsEvent::Secrets { level: Level::Handshake, client: hs.client, server: hs.server };
    let e3 = TlsEvent::Send { level: Level::Handshake, data: data.into_vec() };
    let e4 = TlsEvent::Secrets { level: Level::OneRtt, client: *c_ap, server: *s_ap };
    let ghost (s0, s1, s2, s3, s4) = (e0.deep_view(), e1.deep_view(), e2.deep_view(), e3.deep_view(), e4.deep_view());
    evs.push(e0);
    evs.push(e1);
    evs.push(e2);
    evs.push(e3);
    evs.push(e4);
    proof {
        assert(evs@ =~= v0.push(e0).push(e1).push(e2).push(e3).push(e4));
        lemma_evs_push(v0, e0);
        lemma_evs_push(v0.push(e0), e1);
        lemma_evs_push(v0.push(e0).push(e1), e2);
        lemma_evs_push(v0.push(e0).push(e1).push(e2), e3);
        lemma_evs_push(v0.push(e0).push(e1).push(e2).push(e3), e4);
        assert(evs_view(evs@) =~= evs_view(v0) + seq![s0, s1, s2, s3, s4]);
    }
}

/// Forgets the handshake secrets and the ECDHE shared secret `z` (RFC 8446 §6; tr-43).
fn wipe_kx_b(hs: &mut HsSecrets, z: &mut [u8; 32])
    ensures
        final(hs).hs@ == zeroed(32),
        final(hs).client@ == zeroed(32),
        final(hs).server@ == zeroed(32),
        final(z)@ == zeroed(32),
{
    wipe32(&mut hs.hs);
    wipe32(&mut hs.client);
    wipe32(&mut hs.server);
    wipe32(z);
}

/// `build_flight_s_b` once the key exchange succeeded: the transcript up to the signature, the signature, the tail and
/// the events.
fn flight_rest_b(
    cfg: &ServerConfig,
    local_tp: &[u8],
    hash: &mut Sha256Stream,
    Ghost(ch): Ghost<SpecClientHello>,
    peer_tp: &[u8],
    chain: usize,
    scheme: u16,
    share: usize,
    rand: &[u8; TLS_RAND_LEN],
    evs: &mut CapVec<TlsEvent>,
    sh: CapVec<u8>,
    mut z: [u8; 32],
    Ghost(pk): Ghost<Seq<u8>>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: Result<[u8; 32], u64>)
    requires
        cfg.wf(),
        local_tp@.len() <= 1024,
        old(hash).wf(),
        old(hash)@.len() <= 0x2_0000,
        flight_ch_ok(cfg@, ch, chain as nat, scheme, share as nat),
        peer_tp@ == ch.transport_params,
        peer_tp@.len() <= 0x1_0000,
        old(evs).wf(),
        old(evs)@.len() + 5 <= old(evs).cap(),
        rand@.subrange(0, 32) != HRR_RANDOM@,
        spec_p256_public_key(rand@.subrange(32, 64)) == Some(pk),
        spec_p256_ecdh(rand@.subrange(32, 64), ch_peer(ch, share as nat)) == Some(z@),
        sh.wf(),
        sh@ == spec_server_hello_bytes(rand@.subrange(0, 32), seq![], SECP256R1, pk),
        sh@.len() == SH_LEN,
        old(b).n() >= x_flight() - x_kx(),
    ensures
        final(hash).wf(),
        final(evs).wf(),
        final(evs).cap() == old(evs).cap(),
        r matches Err(e) ==> allowed_flight_err(cfg@, local_tp@, old(hash)@, ch, chain as nat, scheme, share as nat, rand@, e),
        match spec_flight(cfg@, local_tp@, old(hash)@, ch, chain as nat, scheme, share as nat, rand@) {
            Err(e) => r == Err::<[u8; 32], u64>(e) && final(evs)@ == old(evs)@,
            Ok(f) => r matches Ok(vd) && vd@ == f.client_vd && evs_view(final(evs)@) == evs_view(old(evs)@)
                + f.events,
        },
        old(b).n() - final(b).n() <= x_flight() - x_kx(),
{
    hide(spec_server_hello_bytes);
    hide(rfc_client_hello);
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
    let ghost t0 = hash@;
    let (mut hs, ee, th2) = flight_mid_b(cfg, local_tp, hash, &sh, &z, chain, Tracked(b));
    let ghost t2 = hash@;
    //= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.3
    //# Servers MUST send this message when authenticating
    //# via a certificate.
    let sig = match flight_sig_b(cfg, chain, &th2, rand, Tracked(b)) {
        Some(s) => s,
        None => {
            proof {
                lemma_flight_sig_err(cfg@, local_tp@, t0, ch, chain as nat, scheme, share as nat, rand@, pk, z@, t2);
            }
            wipe_kx_b(&mut hs, &mut z);
            return Err(ALERT_INTERNAL_ERROR);
        },
    };
    let (data, cfin, mut c_ap, mut s_ap) = flight_end_b(cfg, local_tp, hash, Ghost(ch), chain, scheme, share, rand, &sh, Ghost(z@),
        Ghost(pk), &hs, ee, sig, Ghost(t0), Tracked(b));
    flight_events_b(peer_tp, sh, &hs, data, &c_ap, &s_ap, evs, Tracked(b));
    // The events own copies of the secrets they carry; the schedule's and the key exchange's are forgotten here.
    wipe32(&mut c_ap);
    wipe32(&mut s_ap);
    wipe_kx_b(&mut hs, &mut z);
    assert(c_ap@ == zeroed(32) && s_ap@ == zeroed(32) && z@ == zeroed(32) && hs.hs@ == zeroed(32));
    Ok(cfin)
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-2
//# If (EC)DHE key establishment is in use, then the ServerHello contains
//# a "key_share" extension with the server's ephemeral Diffie-Hellman
//# share; the server's share MUST be in the same group as one of the
//# client's shares.
// `flight_ch_ok`: `share` names a secp256r1 KeyShareEntry of the client; ours is secp256r1 (`spec_flight`).
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.3.1
//# In all handshakes, the server MUST send the EncryptedExtensions
//# message immediately after the ServerHello message.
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
// Every flight carries Certificate and CertificateVerify (`spec_flight`).
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2
//# The sender's certificate MUST come in the first
//# CertificateEntry in the list.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2
//# with the exception of the end-entity certificate which
//# MUST be first.
// The Certificate keeps the configured order; the loader puts the end-entity certificate first (`load::spec_chain`).
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.3
//# Servers MUST send this message when authenticating
//# via a certificate.
/// The server flight for a `Choice::Proceed`, on the transcript stream `hash` (which holds `t0`: the ClientHello, or
/// message_hash(CH1), HelloRetryRequest and ClientHello2). Exact: Ok iff `spec_flight` is, for every key kind.
pub fn build_flight_s_b(
    cfg: &ServerConfig,
    local_tp: &[u8],
    hash: &mut Sha256Stream,
    Ghost(ch): Ghost<SpecClientHello>,
    peer: &[u8],
    peer_tp: &[u8],
    chain: usize,
    scheme: u16,
    share: usize,
    rand: &[u8; TLS_RAND_LEN],
    evs: &mut CapVec<TlsEvent>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: Result<[u8; 32], u64>)
    requires
        cfg.wf(),
        local_tp@.len() <= 1024,
        old(hash).wf(),
        old(hash)@.len() <= 0x2_0000,
        flight_ch_ok(cfg@, ch, chain as nat, scheme, share as nat),
        peer_ok(ch_peer(ch, share as nat), peer@),
        peer_tp@ == ch.transport_params,
        peer_tp@.len() <= 0x1_0000,
        old(evs).wf(),
        old(evs)@.len() + 5 <= old(evs).cap(),
        old(b).n() >= x_flight(),
    ensures
        final(hash).wf(),
        final(evs).wf(),
        final(evs).cap() == old(evs).cap(),
        r matches Err(e) ==> allowed_flight_err(cfg@, local_tp@, old(hash)@, ch, chain as nat, scheme, share as nat, rand@, e),
        match spec_flight(cfg@, local_tp@, old(hash)@, ch, chain as nat, scheme, share as nat, rand@) {
            Err(e) => r == Err::<[u8; 32], u64>(e) && final(evs)@ == old(evs)@,
            Ok(f) => r matches Ok(vd) && vd@ == f.client_vd && evs_view(final(evs)@) == evs_view(old(evs)@)
                + f.events,
        },
        old(b).n() - final(b).n() <= x_flight(),
{
    hide(spec_p256_public_key);
    hide(spec_p256_ecdh);
    proof {
        lemma_flight_kx_err(cfg@, local_tp@, hash@, ch, chain as nat, scheme, share as nat, rand@);
    }
    let (sh, z, pk) = match flight_kx_b(rand, peer, Ghost(ch_peer(ch, share as nat)), Tracked(b)) {
        Ok(k) => k,
        Err(e) => return Err(e),
    };
    flight_rest_b(cfg, local_tp, hash, Ghost(ch), peer_tp, chain, scheme, share, rand, evs, sh, z, pk, Tracked(b))
}

/// `flight_rest_b` once signed: the tail, with `spec_flight`'s Ok case.
fn flight_end_b(
    cfg: &ServerConfig,
    local_tp: &[u8],
    hash: &mut Sha256Stream,
    Ghost(ch): Ghost<SpecClientHello>,
    chain: usize,
    scheme: u16,
    share: usize,
    rand: &[u8; TLS_RAND_LEN],
    sh: &CapVec<u8>,
    Ghost(z): Ghost<Seq<u8>>,
    Ghost(pk): Ghost<Seq<u8>>,
    hs: &HsSecrets,
    ee: CapVec<u8>,
    sig: Vec<u8>,
    Ghost(t0): Ghost<Seq<u8>>,
    Tracked(b): Tracked<&mut Budget>,
) -> (r: (CapVec<u8>, [u8; 32], [u8; 32], [u8; 32]))
    requires
        cfg.wf(),
        local_tp@.len() <= 1024,
        flight_ch_ok(cfg@, ch, chain as nat, scheme, share as nat),
        rand@.subrange(0, 32) != HRR_RANDOM@,
        spec_p256_public_key(rand@.subrange(32, 64)) == Some(pk),
        spec_p256_ecdh(rand@.subrange(32, 64), ch_peer(ch, share as nat)) == Some(z),
        sh.wf(),
        sh@ == spec_server_hello_bytes(rand@.subrange(0, 32), seq![], SECP256R1, pk),
        old(hash).wf(),
        ({
            let t1 = t0 + sh@;
            let t2 = t1 + spec_encrypted_extensions_bytes(local_tp@) + spec_certificate_bytes(cfg@[chain as int].der);
            &&& old(hash)@ == t2
            &&& hs.hs@ == spec_handshake_secret(z)
            &&& hs.client@ == spec_hkdf_expand_label(hs.hs@, LABEL_C_HS@, spec_sha256(t1), 32)
            &&& hs.server@ == spec_hkdf_expand_label(hs.hs@, LABEL_S_HS@, spec_sha256(t1), 32)
            &&& t2.len() <= 0x2_0000 + SH_LEN + 1043 + MAX_CERT_CHAIN + 8
            &&& spec_cv_signature(cfg@[chain as int].key, spec_sha256(t2), rand@.subrange(64, 96)) == Some(sig@)
        }),
        ee.wf(),
        ee@ == spec_encrypted_extensions_bytes(local_tp@),
        sig@.len() <= 0xffff,
        old(b).n() >= x_tail(),
    ensures
        final(hash).wf(),
        r.0.wf(),
        spec_flight(cfg@, local_tp@, t0, ch, chain as nat, scheme, share as nat, rand@) == Ok::<SpecFlight, u64>(
            SpecFlight {
                events: seq![
                    SpecTlsEvent::PeerParams(ch.transport_params),
                    SpecTlsEvent::Send { level: Level::Initial, data: sh@ },
                    SpecTlsEvent::Secrets { level: Level::Handshake, client: hs.client@, server: hs.server@ },
                    SpecTlsEvent::Send { level: Level::Handshake, data: r.0@ },
                    SpecTlsEvent::Secrets { level: Level::OneRtt, client: r.2@, server: r.3@ },
                ],
                client_vd: r.1@,
            },
        ),
        old(b).n() - final(b).n() <= x_tail(),
{
    hide(spec_server_hello_bytes);
    hide(rfc_client_hello);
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
    proof {
        cfg.lemma_caps();
        assert(chain_wf(cfg@[chain as int]));
        lemma_cert_capped(cfg@[chain as int].der);
        reveal(spec_encrypted_extensions_bytes);
        lemma_ee_bytes_len(local_tp@);
    }
    let cert = cfg.cert_msg(chain);
    let (data, cfin, c_ap, s_ap, Ghost(sfin), Ghost(master)) = flight_tail_b(
        hash,
        &ee,
        cert,
        scheme,
        sig.as_slice(),
        hs,
        Tracked(b),
    );
    proof {
        lemma_flight_ok(
            cfg@,
            local_tp@,
            t0,
            ch,
            chain as nat,
            scheme,
            share as nat,
            rand@,
            pk,
            z,
            sig@,
            hs@,
            sfin,
            master,
            c_ap@,
            s_ap@,
            cfin@,
        );
    }
    (data, cfin, c_ap, s_ap)
}



} // verus!
