//! The TLS 1.3 key schedule (RFC 8446 §7.1, PSK absent) and the HRR `message_hash` (§4.4.1).
//!
//! No exporter or resumption secret is derived.
//
//= https://www.rfc-editor.org/rfc/rfc8446#section-7.5
//= type=exception
//= reason=Vacuous: no exporter is offered; QUIC (RFC 9001) uses none
//# Implementations MUST use the
//# exporter_master_secret unless explicitly specified by the
//# application.
//
//= https://www.rfc-editor.org/rfc/rfc8446#section-7.5
//= type=exception
//= reason=binds authors of future specifications, not an implementation
//# Future
//# specifications MUST NOT define a use of exporters that permit both an
//# empty context and no context with the same label.
//
// RFC 8446 §4.4.1: "when the server responds to a ClientHello with a HelloRetryRequest, the
// value of ClientHello1 is replaced with a special synthetic handshake message of handshake type
// "message_hash" containing Hash(ClientHello1). I.e.,
//   Transcript-Hash(ClientHello1, HelloRetryRequest, ... Mn) =
//       Hash(message_hash ||        /* Handshake type */
//            00 00 Hash.length  ||  /* Handshake message length (bytes) */
//            Hash(ClientHello1) ||  /* Hash of ClientHello1 */
//            HelloRetryRequest  || ... || Mn)"
//
// RFC 8446 §7.1 diagram, PSK-absent subset (PSK = 0; binder, early, exporter and resumption
// branches and the secret names elided, lines reflowed):
//                 0
//                 |
//                 v
//   PSK ->  HKDF-Extract = Early Secret
//                 |
//                 v
//           Derive-Secret(., "derived", "")
//                 |
//                 v
//   (EC)DHE -> HKDF-Extract = Handshake Secret
//                 |
//                 +-----> Derive-Secret(., "c hs traffic", ClientHello...ServerHello)
//                 +-----> Derive-Secret(., "s hs traffic", ClientHello...ServerHello)
//                 v
//           Derive-Secret(., "derived", "")
//                 |
//                 v
//      0 -> HKDF-Extract = Master Secret
//                 |
//                 +-----> Derive-Secret(., "c ap traffic", ClientHello...server Finished)
//                 +-----> Derive-Secret(., "s ap traffic", ClientHello...server Finished)
// "0" is "the 0-value consisting of a string of Hash.length bytes set to zeros".
use byteq::budget::Budget;
use byteq::capvec::CapVec;
use byteq::wipe::*;
use crate::codes::*;
use crate::hkdf_label::*;
use crate::label_block::*;
#[allow(unused_imports)]
use crypto::hkdf::*;
#[allow(unused_imports)]
use crypto::hmac::*;
use crypto::sha256::*;
use vstd::prelude::*;

verus! {

pub open spec fn zeros32() -> Seq<u8> {
    Seq::new(32, |_i| 0u8)
}

/// `ch1` is the full ClientHello1 message, header included.
pub open spec fn spec_message_hash(ch1: Seq<u8>) -> Seq<u8> {
    seq![HT_MESSAGE_HASH, 0, 0, 32] + spec_sha256(ch1)
}

pub open spec fn spec_early_secret() -> Seq<u8> {
    spec_hkdf_extract(zeros32(), zeros32())
}

pub open spec fn spec_handshake_secret(ecdhe: Seq<u8>) -> Seq<u8> {
    spec_hkdf_extract(spec_derive_secret(spec_early_secret(), LABEL_DERIVED@, seq![]), ecdhe)
}

pub open spec fn spec_master_secret(hs: Seq<u8>) -> Seq<u8> {
    spec_hkdf_extract(spec_derive_secret(hs, LABEL_DERIVED@, seq![]), zeros32())
}

/// §4.4.4: finished_key = HKDF-Expand-Label(BaseKey, "finished", "", Hash.length).
pub open spec fn spec_finished_key(base: Seq<u8>) -> Seq<u8> {
    spec_hkdf_expand_label(base, LABEL_FINISHED@, seq![], 32)
}

/// §4.4.4: verify_data = HMAC(finished_key, Transcript-Hash(Handshake Context, Certificate*,
/// CertificateVerify*)).
pub open spec fn spec_verify_data(base: Seq<u8>, messages: Seq<u8>) -> Seq<u8> {
    spec_hmac_sha256(spec_finished_key(base), spec_sha256(messages))
}

/// Built in an exact `CapVec` (D9): 36 pushes, no realloc.
pub fn message_hash(ch1: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: CapVec<u8>)
    requires
        old(bud).n() >= c_sha256(ch1@.len()),
        ch1@.len() <= crypto::bytes::MAX_INPUT_LEN,
    ensures
        r.wf(),
        r@ == spec_message_hash(ch1@),
        r@.len() == 36,
        r.cap() == 36,
        final(bud).n() == old(bud).n() - c_sha256(ch1@.len()),
{
    let h = sha256(ch1, Tracked(bud));
    let mut r: CapVec<u8> = CapVec::new(36);
    r.push(HT_MESSAGE_HASH);
    r.push(0);
    r.push(0);
    r.push(32);
    let _ = r.push_slice(h.as_slice());
    assert(r@ =~= seq![HT_MESSAGE_HASH, 0, 0, 32] + h@);
    r
}

pub struct HsSecrets {
    pub hs: [u8; 32],
    pub client: [u8; 32],
    pub server: [u8; 32],
}

pub struct SpecHsSecrets {
    pub hs: Seq<u8>,
    pub client: Seq<u8>,
    pub server: Seq<u8>,
}

impl View for HsSecrets {
    type V = SpecHsSecrets;

    open spec fn view(&self) -> SpecHsSecrets {
        SpecHsSecrets { hs: self.hs@, client: self.client@, server: self.server@ }
    }
}

// Each step's work: its Expand-Labels (`c_label_1`), HMACs (`c_hmac_1`) and the hash of the empty transcript.

/// `derived`'s work.
pub open spec fn c_derived() -> nat {
    c_sha256_empty() + c_label_1()
}

/// `handshake_secrets`'s work.
pub open spec fn c_handshake_secrets() -> nat {
    2 * c_hmac_1() + c_derived() + 2 * c_label_1()
}

/// `master_secret`'s work.
pub open spec fn c_master_secret() -> nat {
    c_derived() + c_hmac_1()
}

/// `app_secrets`'s work.
pub open spec fn c_app_secrets() -> nat {
    2 * c_label_1()
}

/// `verify_data`'s work.
pub open spec fn c_verify_data() -> nat {
    c_label_1() + c_hmac_1()
}

/// `Derive-Secret(secret, "derived", "")`.
#[ct::secret(secret)]
fn derived(secret: &[u8; 32], Tracked(bud): Tracked<&mut Budget>) -> (r: [u8; 32])
    requires
        old(bud).n() >= c_derived(),
    ensures
        r@ == spec_derive_secret(secret@, LABEL_DERIVED@, seq![]),
        final(bud).n() == old(bud).n() - c_derived(),
{
    let h = sha256_empty(Tracked(bud));
    derive_secret(secret, &LABEL_DERIVED, &h, Tracked(bud))
}

fn zeros() -> (r: [u8; 32])
    ensures
        r@ == zeros32(),
{
    let r = [0u8; 32];
    assert(r@ =~= zeros32());
    r
}

/// `th` is Transcript-Hash(ClientHello...ServerHello).
#[ct::secret(ecdhe)] #[ct::public(th)]
pub fn handshake_secrets(ecdhe: &[u8; 32], th: &[u8; 32], Tracked(bud): Tracked<&mut Budget>) -> (r: HsSecrets)
    requires
        old(bud).n() >= c_handshake_secrets(),
    ensures
        r.hs@ == spec_handshake_secret(ecdhe@),
        r.client@ == spec_hkdf_expand_label(r.hs@, LABEL_C_HS@, th@, 32),
        r.server@ == spec_hkdf_expand_label(r.hs@, LABEL_S_HS@, th@, 32),
        final(bud).n() == old(bud).n() - c_handshake_secrets(),
{
    let z = zeros();
    let (mut early, _) = extract_1(z.as_slice(), z.as_slice(), Tracked(bud));
    let mut salt = derived(&early, Tracked(bud));
    let (hs, _) = extract_1(salt.as_slice(), ecdhe.as_slice(), Tracked(bud));
    let client = derive_secret(&hs, &LABEL_C_HS, th, Tracked(bud));
    let server = derive_secret(&hs, &LABEL_S_HS, th, Tracked(bud));
    wipe32(&mut early);
    wipe32(&mut salt);
    assert(early@ == zeroed(32) && salt@ == zeroed(32));
    HsSecrets { hs, client, server }
}

#[ct::secret(hs)]
pub fn master_secret(hs: &[u8; 32], Tracked(bud): Tracked<&mut Budget>) -> (r: [u8; 32])
    requires
        old(bud).n() >= c_master_secret(),
    ensures
        r@ == spec_master_secret(hs@),
        final(bud).n() == old(bud).n() - c_master_secret(),
{
    let z = zeros();
    let mut salt = derived(hs, Tracked(bud));
    let (r, _) = extract_1(salt.as_slice(), z.as_slice(), Tracked(bud));
    wipe32(&mut salt);
    assert(salt@ == zeroed(32));
    r
}

/// `th` is Transcript-Hash(ClientHello...server Finished); returns (client, server).
#[ct::secret(master)] #[ct::public(th)]
pub fn app_secrets(master: &[u8; 32], th: &[u8; 32], Tracked(bud): Tracked<&mut Budget>) -> (r: ([u8; 32], [u8; 32]))
    requires
        old(bud).n() >= c_app_secrets(),
    ensures
        r.0@ == spec_hkdf_expand_label(master@, LABEL_C_AP@, th@, 32),
        r.1@ == spec_hkdf_expand_label(master@, LABEL_S_AP@, th@, 32),
        final(bud).n() == old(bud).n() - c_app_secrets(),
{
    (derive_secret(master, &LABEL_C_AP, th, Tracked(bud)), derive_secret(master, &LABEL_S_AP, th, Tracked(bud)))
}

#[ct::secret(base)]
pub fn finished_key(base: &[u8; 32], Tracked(bud): Tracked<&mut Budget>) -> (r: [u8; 32])
    requires
        old(bud).n() >= c_label_1(),
    ensures
        r@ == spec_finished_key(base@),
        final(bud).n() == old(bud).n() - c_label_1(),
{
    hide(spec_hkdf_expand_label);
    let (r, _) = label_1(base, &LABEL_FINISHED, 32, Tracked(bud));
    assert(r@ =~= r@.take(32));
    r
}

/// `th` is Transcript-Hash(Handshake Context, Certificate*, CertificateVerify*).
#[ct::secret(base)] #[ct::public(th)]
pub fn verify_data(base: &[u8; 32], th: &[u8; 32], Tracked(bud): Tracked<&mut Budget>) -> (r: [u8; 32])
    requires
        old(bud).n() >= c_verify_data(),
    ensures
        r@ == spec_hmac_sha256(spec_finished_key(base@), th@),
        final(bud).n() == old(bud).n() - c_verify_data(),
{
    let mut k = finished_key(base, Tracked(bud));
    let (r, _) = hmac_1(k.as_slice(), th.as_slice(), Tracked(bud));
    wipe32(&mut k);
    assert(k@ == zeroed(32));
    r
}

} // verus!
