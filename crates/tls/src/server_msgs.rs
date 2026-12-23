//! Server-sent handshake messages: the bytes of ServerHello (RFC 8446 §4.1.3), HelloRetryRequest
//! (§4.1.4), EncryptedExtensions (§4.3.1), Certificate (§4.4.2), CertificateVerify (§4.4.3) and
//! Finished (§4.4.4) as `spec_*_bytes`, and Certificate's serializer; `flight_s`'s `ser_*_b`,
//! each proven equal to its spec, write the others. There is no EndOfEarlyData serializer, no
//! cookie in the HRR, and no `early_data`, `post_handshake_auth`, `psk_key_exchange_modes`,
//! `pre_shared_key` or `status_request_v2` extension in any message.
//!
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.5
//# Servers MUST NOT send this message, and clients receiving it MUST
//# terminate the connection with an "unexpected_message" alert.
//
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.6
//# Servers MUST NOT send this
//# extension.
//
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.9
//# The server MUST NOT send a "psk_key_exchange_modes" extension.
//
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.2.9
//# Servers MUST NOT select a key
//# exchange mode that is not listed by the client.
// by construction: PSK is declined, so no mode is ever selected and no pre_shared_key is sent.
//
//= https://www.rfc-editor.org/rfc/rfc9001#section-4.4
//# A server MUST NOT use post-handshake client authentication (as
//# defined in Section 4.6.2 of [TLS13]) because the multiplexing offered
//# by QUIC prevents clients from correlating the certificate request
//# with the application-level event that triggered it (see
//# [HTTP2-TLS13]).
// by construction: there is no CertificateRequest serializer, so none is ever sent.
use byteq::budget::{tick, Budget};
use vstd::prelude::*;
use crate::codes::*;
#[allow(unused_imports)] // spec-only under plain cargo
use crate::ext::*;
#[allow(unused_imports)]
use crate::handshake::*;
use crate::pl::*;

verus! {

// =============================================================================
// Serialization specs
// =============================================================================

/// `key_share` in a ServerHello: `KeyShareEntry server_share`.
pub open spec fn spec_sh_key_share_bytes(group: u16, kx: Seq<u8>) -> Seq<u8> {
    spec_ext_bytes(EXT_KEY_SHARE, spec_be_bytes(group as nat, 2) + spec_vec_bytes(0xffff, kx))
}

/// `supported_versions` in a ServerHello or HelloRetryRequest: the selected version.
pub open spec fn spec_sh_versions_bytes() -> Seq<u8> {
    spec_ext_bytes(EXT_SUPPORTED_VERSIONS, spec_be_bytes(TLS13 as nat, 2))
}

/// The ServerHello / HelloRetryRequest body around its extension block.
pub open spec fn spec_hello_body_bytes(random: Seq<u8>, sid: Seq<u8>, exts: Seq<u8>) -> Seq<u8> {
    spec_be_bytes(LEGACY_VERSION as nat, 2) + random + spec_vec_bytes(32, sid) + spec_be_bytes(
        TLS_AES_128_GCM_SHA256 as nat,
        2,
    ) + seq![0u8] + spec_vec_bytes(0xffff, exts)
}

pub open spec fn spec_server_hello_bytes(
    random: Seq<u8>,
    sid: Seq<u8>,
    group: u16,
    kx: Seq<u8>,
) -> Seq<u8> {
    spec_hs_bytes(
        HT_SERVER_HELLO,
        spec_hello_body_bytes(random, sid, spec_sh_key_share_bytes(group, kx) + spec_sh_versions_bytes()),
    )
}

pub open spec fn spec_hello_retry_request_bytes(sid: Seq<u8>, selected_group: u16) -> Seq<u8> {
    spec_hs_bytes(
        HT_SERVER_HELLO,
        spec_hello_body_bytes(
            HRR_RANDOM@,
            sid,
            spec_ext_bytes(EXT_KEY_SHARE, spec_be_bytes(selected_group as nat, 2))
                + spec_sh_versions_bytes(),
        ),
    )
}

pub open spec fn spec_encrypted_extensions_bytes(tp: Seq<u8>) -> Seq<u8> {
    spec_hs_bytes(
        HT_ENCRYPTED_EXTENSIONS,
        spec_vec_bytes(
            0xffff,
            spec_ext_bytes(EXT_ALPN, spec_vec_bytes(0xffff, spec_vec_bytes(255, H3_ALPN@)))
                + spec_ext_bytes(EXT_QUIC_TRANSPORT_PARAMETERS, tp),
        ),
    )
}

/// The `CertificateEntry` list: each is `cert_data<1..2^24-1>` and an empty
/// `extensions<0..2^16-1>`.
pub open spec fn spec_cert_entries_bytes(chain: Seq<Seq<u8>>) -> Seq<u8>
    decreases chain.len(),
{
    if chain.len() == 0 {
        seq![]
    } else {
        spec_cert_entries_bytes(chain.drop_last()) + spec_vec_bytes(0xff_ffff, chain.last())
            + spec_vec_bytes(0xffff, seq![])
    }
}

pub open spec fn spec_certificate_bytes(chain: Seq<Seq<u8>>) -> Seq<u8> {
    spec_hs_bytes(
        HT_CERTIFICATE,
        spec_vec_bytes(255, seq![]) + spec_vec_bytes(0xff_ffff, spec_cert_entries_bytes(chain)),
    )
}

pub open spec fn cert_chain_ok(chain: Seq<Seq<u8>>) -> bool {
    chain.len() >= 1 && (forall|i: int| 0 <= i < chain.len() ==> 1 <= #[trigger] chain[i].len()
        <= 0xff_ffff) && spec_cert_entries_bytes(chain).len() + 4 <= 0xff_ffff
}

pub open spec fn spec_certificate_verify_bytes(scheme: u16, sig: Seq<u8>) -> Seq<u8> {
    spec_hs_bytes(HT_CERTIFICATE_VERIFY, spec_be_bytes(scheme as nat, 2) + spec_vec_bytes(0xffff, sig))
}

pub open spec fn spec_finished_bytes(vd: Seq<u8>) -> Seq<u8> {
    spec_hs_bytes(HT_FINISHED, vd)
}

/// `Finished.verify_data` is exactly `Hash.length` (32 for SHA-256) bytes.
pub open spec fn rfc_finished(body: Seq<u8>) -> Result<Seq<u8>, u64> {
    if body.len() == 32 {
        Ok(body)
    } else {
        Err(ALERT_DECODE_ERROR)
    }
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-6
//# Peers which receive a message which
//# cannot be parsed according to the syntax (e.g., have a length
//# extending beyond the message boundary or contain an out-of-range
//# length) MUST terminate the connection with a "decode_error" alert.
/// Rule 5: a Finished body's error is `rfc_finished`'s.
pub open spec fn allowed_finished_err(body: Seq<u8>, e: u64) -> bool {
    rfc_finished(body) == Err::<Seq<u8>, u64>(e)
}

/// The lemma P3 asks for: only a verify_data that is not `Hash.length` bytes is rejected, with decode_error.
pub proof fn lemma_finished_err_rule(body: Seq<u8>, e: u64)
    requires
        allowed_finished_err(body, e),
    ensures
        e == ALERT_DECODE_ERROR && body.len() != 32,
{
}

/// `allowed_finished_err` is not vacuous: 32 bytes are never rejected.
proof fn lemma_allowed_finished_err_rejects(body: Seq<u8>)
    requires
        body.len() == 32,
    ensures
        !allowed_finished_err(body, ALERT_DECODE_ERROR),
{
}

pub(crate) proof fn lemma_vec_len(ceiling: nat, c: Seq<u8>)
    ensures
        spec_vec_bytes(ceiling, c).len() == len_width(ceiling) + c.len(),
{
    assert(spec_be_bytes(c.len(), len_width(ceiling)).len() == len_width(ceiling));
}

/// An entry's octets: a three-octet length, the certificate, and the empty extensions' two.
pub proof fn lemma_entry_len(c: Seq<u8>)
    ensures
        spec_vec_bytes(0xff_ffff, c).len() == 3 + c.len(),
        spec_vec_bytes(0xffff, seq![]).len() == 2,
{
    lemma_vec_len(0xff_ffff, c);
    lemma_vec_len(0xffff, seq![]);
}

/// The entries list only grows as certificates are added.
proof fn lemma_entries_mono(chain: Seq<Seq<u8>>, i: int)
    requires
        0 <= i <= chain.len(),
    ensures
        spec_cert_entries_bytes(chain.take(i)).len() <= spec_cert_entries_bytes(chain).len(),
    decreases chain.len() - i,
{
    if i < chain.len() {
        let t = chain.take(i + 1);
        assert(t.drop_last() =~= chain.take(i));
        assert(t.last() == chain[i]);
        lemma_vec_len(0xff_ffff, chain[i]);
        lemma_vec_len(0xffff, seq![]);
        lemma_entries_mono(chain, i + 1);
    } else {
        assert(chain.take(i) =~= chain);
    }
}

// RFC 8446 Appendix B.3.1.3, SignatureScheme "Reserved Code Points" (the `_RESERVED` entries).
pub open spec fn spec_reserved_scheme(s: u16) -> bool {
    s <= 0x0200 || s == 0x0202 || (0x0204 <= s <= 0x0400) || s == 0x0402 || (0x0404 <= s
        <= 0x0500) || s == 0x0502 || (0x0504 <= s <= 0x0600) || s == 0x0602 || (0x0604 <= s
        <= 0x06FF)
}

// RFC 8446 Appendix B.3.1.4, NamedGroup: unallocated_RESERVED(0x0000) and the
// `obsolete_RESERVED` ranges.
pub open spec fn spec_reserved_group(g: u16) -> bool {
    g <= 0x0016 || (0x001A <= g <= 0x001C) || (0xFF01 <= g <= 0xFF02)
}

pub fn is_reserved_scheme(s: u16) -> (r: bool)
    ensures
        r == spec_reserved_scheme(s),
{
    s <= 0x0200 || s == 0x0202 || (0x0204 <= s && s <= 0x0400) || s == 0x0402 || (0x0404 <= s
        && s <= 0x0500) || s == 0x0502 || (0x0504 <= s && s <= 0x0600) || s == 0x0602 || (0x0604
        <= s && s <= 0x06FF)
}

pub fn is_reserved_group(g: u16) -> (r: bool)
    ensures
        r == spec_reserved_group(g),
{
    g <= 0x0016 || (0x001A <= g && g <= 0x001C) || (0xFF01 <= g && g <= 0xFF02)
}

// =============================================================================
// Exec
// =============================================================================

/// A complete handshake message.
fn put_hs(out: &mut Vec<u8>, ty: u8, body: &[u8], Tracked(b): Tracked<&mut Budget>)
    requires
        old(b).n() >= body@.len(),
        body@.len() <= 0xff_ffff,
    ensures
        final(out)@ == old(out)@ + spec_hs_bytes(ty, body@),
        old(b).n() - final(b).n() == body@.len(),
{
    out.push(ty);
    put_vec(out, 0xff_ffff, body, Tracked(b));
    assert(final(out)@ =~= old(out)@ + spec_hs_bytes(ty, body@));
}

// RFC 8446 §4.4.2: X509 entries only (`server_certificate_type` is never negotiated), no
// OpenPGP, no extensions in any entry, and a zero-length context.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2
//# Otherwise (in the case of server authentication),
//# this field SHALL be zero length.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2
//# The server's certificate_list MUST always be non-empty.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2
//# The sender's certificate MUST come in the first
//# CertificateEntry in the list.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2
//# with the exception of the end-entity certificate which
//# MUST be first.
// trusted config: chain[0] is the end-entity certificate (TRUSTED.md, config row); the entries keep the chain's order.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2
//# The OpenPGP certificate type [RFC6091] MUST NOT be used with TLS 1.3.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2
//# Extensions in the Certificate message from the server MUST
//# correspond to ones from the ClientHello message.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2
//# If the RawPublicKey certificate type was negotiated, then the
//# certificate_list MUST contain no more than one CertificateEntry,
//# which contains an ASN1_subjectPublicKeyInfo value as defined in
//# [RFC7250], Section 3.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2.1
//# TLS 1.3 servers MUST NOT act upon its presence or information in it
//# when processing ClientHello messages; in particular, they MUST NOT
//# send the status_request_v2 extension in the EncryptedExtensions,
//# CertificateRequest, or Certificate messages.
//= https://www.rfc-editor.org/rfc/rfc8446#appendix-B
//# TLS 1.3 implementations MUST NOT send them but might receive them
//# from older TLS implementations.
//= https://www.rfc-editor.org/rfc/rfc9001#section-4.4
//# More specifically, servers MUST NOT send post-
//# handshake TLS CertificateRequest messages, and clients MUST treat
//# receipt of such messages as a connection error of type
//# PROTOCOL_VIOLATION.
// The chain is opaque DER; `build_config` passes the config's chain unchanged.
pub fn serialize_certificate(chain: &Vec<Vec<u8>>, out: &mut Vec<u8>, Tracked(b): Tracked<&mut Budget>)
    requires
        old(b).n() >= c_ser_cert(chain.deep_view()),
        cert_chain_ok(chain.deep_view()),
    ensures
        final(out)@ == old(out)@ + spec_certificate_bytes(chain.deep_view()),
        old(b).n() - final(b).n() == c_ser_cert(chain.deep_view()),
{
    let ghost cs = chain.deep_view();
    let ghost b0 = b.n();
    proof {
        lemma_entries_ge(cs);
    }
    let mut entries: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < chain.len()
        invariant
            i <= chain.len(),
            cs == chain.deep_view(),
            cert_chain_ok(cs),
            entries@ == spec_cert_entries_bytes(cs.take(i as int)),
            b0 == old(b).n(),
            b0 >= c_ser_cert(cs),
            spec_cert_entries_bytes(cs).len() >= 5 * cs.len(),
            b0 - b.n() + 4 * i == entries@.len(),
        decreases chain.len() - i,
    {
        proof {
            assert(chain.deep_view()[i as int] == chain[i as int]@);
            assert(cs[i as int].len() <= 0xff_ffff);
            lemma_vec_len(0xff_ffff, cs[i as int]);
            lemma_vec_len(0xffff, seq![]);
            lemma_entries_mono(cs, i as int + 1);
            assert(cs.take(i as int + 1).drop_last() =~= cs.take(i as int));
            assert(cs.take(i as int + 1).last() == cs[i as int]);
        }
        let ghost before = entries@;
        tick(Tracked(b), 1);
        put_vec(&mut entries, 0xff_ffff, &chain[i], Tracked(b));
        let empty: Vec<u8> = Vec::new();
        put_vec(&mut entries, 0xffff, &empty, Tracked(b));
        proof {
            let t = cs.take(i as int + 1);
            assert(t.drop_last() =~= cs.take(i as int));
            assert(t.last() == cs[i as int]);
            assert(empty@ =~= Seq::<u8>::empty());
            assert(entries@ =~= before + spec_vec_bytes(0xff_ffff, cs[i as int])
                + spec_vec_bytes(0xffff, seq![]));
        }
        i += 1;
    }
    proof {
        assert(cs.take(i as int) =~= cs);
    }
    let empty: Vec<u8> = Vec::new();
    let mut body: Vec<u8> = Vec::new();
    put_vec(&mut body, 255, &empty, Tracked(b));
    put_vec(&mut body, 0xff_ffff, &entries, Tracked(b));
    proof {
        assert(empty@ =~= Seq::<u8>::empty());
        assert(body@ =~= spec_vec_bytes(255, seq![]) + spec_vec_bytes(
            0xff_ffff,
            spec_cert_entries_bytes(cs),
        ));
        lemma_vec_len(255, seq![]);
        lemma_vec_len(0xff_ffff, spec_cert_entries_bytes(cs));
    }
    put_hs(out, HT_CERTIFICATE, &body, Tracked(b));
}

/// `serialize_certificate`'s work (SH-COST: one unit per loop iteration and per octet put): the entries' loop, then
/// the entries and the message body copied once each. Linear in the entries' length E: 3 E + 4 - 4 n.
pub open spec fn c_ser_cert(cs: Seq<Seq<u8>>) -> nat {
    (3 * spec_cert_entries_bytes(cs).len() + 4 - 4 * cs.len()) as nat
}

/// Each entry takes at least its two length fields.
proof fn lemma_entries_ge(cs: Seq<Seq<u8>>)
    ensures
        spec_cert_entries_bytes(cs).len() >= 5 * cs.len(),
    decreases cs.len(),
{
    if cs.len() > 0 {
        lemma_entries_ge(cs.drop_last());
        lemma_vec_len(0xff_ffff, cs.last());
        lemma_vec_len(0xffff, seq![]);
    }
}

/// Decides `serialize_certificate`'s precondition for a runtime chain. Each length is checked
/// before it is added, so the running total stays below 2^25 and cannot overflow.
pub fn cert_chain_fits(chain: &Vec<Vec<u8>>, Tracked(b): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(b).n() >= chain@.len(),
    ensures
        r == cert_chain_ok(chain.deep_view()),
        0 <= old(b).n() - final(b).n() <= chain@.len(),
        r ==> old(b).n() - final(b).n() == chain@.len(),
{
    let ghost cs = chain.deep_view();
    let ghost b0 = b.n();
    if chain.len() == 0 {
        return false;
    }
    let mut total: usize = 0;
    let mut i: usize = 0;
    assert(cs.take(0) =~= Seq::<Seq<u8>>::empty());
    while i < chain.len()
        invariant
            i <= chain.len(),
            cs == chain.deep_view(),
            cs.len() >= 1,
            forall|k: int| 0 <= k < i ==> 1 <= #[trigger] cs[k].len() <= 0xff_ffff,
            total == spec_cert_entries_bytes(cs.take(i as int)).len(),
            total + 4 <= 0xff_ffff,
            b0 == old(b).n(),
            b0 >= cs.len(),
            b.n() == b0 - i,
        decreases chain.len() - i,
    {
        assert(chain.deep_view()[i as int] == chain[i as int]@);
        let n = chain[i].len();
        if n == 0 || n > 0xff_ffff {
            assert(!(1 <= cs[i as int].len() <= 0xff_ffff));
            return false;
        }
        proof {
            let t = cs.take(i as int + 1);
            assert(t.drop_last() =~= cs.take(i as int));
            assert(t.last() == cs[i as int]);
            lemma_vec_len(0xff_ffff, cs[i as int]);
            lemma_vec_len(0xffff, seq![]);
            lemma_entries_mono(cs, i as int + 1);
        }
        if total + n + 5 + 4 > 0xff_ffff {
            return false;
        }
        total = total + n + 5;
        i += 1;
        tick(Tracked(b), 1);
    }
    assert(cs.take(i as int) =~= cs);
    true
}

/// The encoded certificate entries' length (`chain_capped`'s measure), for a chain that fits.
pub fn cert_entries_len(chain: &Vec<Vec<u8>>, Tracked(b): Tracked<&mut Budget>) -> (r: usize)
    requires
        old(b).n() >= chain@.len(),
        cert_chain_ok(chain.deep_view()),
    ensures
        r == spec_cert_entries_bytes(chain.deep_view()).len(),
        old(b).n() - final(b).n() == chain@.len(),
{
    let ghost cs = chain.deep_view();
    let ghost b0 = b.n();
    let mut total: usize = 0;
    let mut i: usize = 0;
    assert(cs.take(0) =~= Seq::<Seq<u8>>::empty());
    while i < chain.len()
        invariant
            i <= chain.len(),
            cs == chain.deep_view(),
            cert_chain_ok(cs),
            total == spec_cert_entries_bytes(cs.take(i as int)).len(),
            b0 == old(b).n(),
            b0 >= cs.len(),
            b.n() == b0 - i,
        decreases chain.len() - i,
    {
        assert(chain.deep_view()[i as int] == chain[i as int]@);
        proof {
            let t = cs.take(i as int + 1);
            assert(t.drop_last() =~= cs.take(i as int));
            assert(t.last() == cs[i as int]);
            lemma_vec_len(0xff_ffff, cs[i as int]);
            lemma_vec_len(0xffff, seq![]);
            lemma_entries_mono(cs, i as int + 1);
        }
        total = total + chain[i].len() + 5;
        i += 1;
        tick(Tracked(b), 1);
    }
    assert(cs.take(i as int) =~= cs);
    total
}

pub fn parse_finished(body: &[u8]) -> (r: Result<[u8; 32], u64>)
    ensures
        match r {
            Ok(a) => rfc_finished(body@) == Ok::<Seq<u8>, u64>(a@),
            Err(e) => rfc_finished(body@) == Err::<Seq<u8>, u64>(e),
        },
        // P3: only a verify_data that is not `Hash.length` bytes is refused, with decode_error.
        r matches Err(e) ==> e == ALERT_DECODE_ERROR && body@.len() != 32,
        r matches Err(e) ==> allowed_finished_err(body@, e),
{
    if body.len() != 32 {
        proof {
            lemma_finished_err_rule(body@, ALERT_DECODE_ERROR);
        }
        return Err(ALERT_DECODE_ERROR);
    }
    let mut a = [0u8; 32];
    let mut i: usize = 0;
    while i < 32
        invariant
            i <= 32,
            body@.len() == 32,
            forall|k: int| 0 <= k < i ==> a[k] == body@[k],
        decreases 32 - i,
    {
        a[i] = body[i];
        i += 1;
    }
    assert(a@ =~= body@);
    Ok(a)
}

} // verus!
