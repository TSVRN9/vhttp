//! What a TLS 1.3 server sends, read back from the bytes by RFC 8446's own structures: the `Handshake` header, ServerHello
//! and HelloRetryRequest (§4.1.3, §4.1.4), EncryptedExtensions (§4.3.1), Certificate (§4.4.2), CertificateVerify (§4.4.3)
//! and Finished (§4.4.4). A reader compares these grammars with the RFC; the lemmas show that our serializers'
//! messages (`spec_*_bytes`) parse to the fields they were given. Spec and proof only.
#[allow(unused_imports)]
use crate::codes::*;
#[allow(unused_imports)]
use crate::ch_ext::*;
#[allow(unused_imports)]
use crate::ext::*;
#[allow(unused_imports)]
use crate::handshake::*;
#[allow(unused_imports)]
use crate::pl::*;
#[allow(unused_imports)]
use crate::server_msgs::*;
use vstd::prelude::*;

verus! {

// =============================================================================
// Grammars
// =============================================================================

//= https://www.rfc-editor.org/rfc/rfc8446#section-4
//# HandshakeType msg_type;    /* handshake type */
//# uint24 length;             /* remaining bytes in message */
/// The message of type `ty` at the front of `b`: its body and what follows it.
pub open spec fn rfc_hs_msg(b: Seq<u8>, ty: u8) -> Option<(Seq<u8>, Seq<u8>)> {
    if b.len() >= 1 && b[0] == ty {
        rfc_vec(b.skip(1), 0, 0xff_ffff)
    } else {
        None
    }
}

/// §4.1.3 `ServerHello`, which is a HelloRetryRequest too (§4.1.4).
pub struct SpecServerHello {
    pub legacy_version: u16,
    pub random: Seq<u8>,
    pub legacy_session_id_echo: Seq<u8>,
    pub cipher_suite: u16,
    pub legacy_compression_method: u8,
    pub extensions: Seq<SpecExt>,
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.1.3
//# ProtocolVersion legacy_version = 0x0303;    /* TLS v1.2 */
//# Random random;
//# opaque legacy_session_id_echo<0..32>;
//# CipherSuite cipher_suite;
//# uint8 legacy_compression_method = 0;
//# Extension extensions<6..2^16-1>;
pub open spec fn rfc_server_hello(body: Seq<u8>) -> Option<SpecServerHello> {
    if body.len() < 34 {
        None
    } else {
        match rfc_vec(body.skip(34), 0, 32) {
            None => None,
            Some((sid, r)) => if r.len() < 3 {
                None
            } else {
                match rfc_vec_exact(r.skip(3), 6, 0xffff) {
                    None => None,
                    Some(c) => match rfc_ext_list(c) {
                        None => None,
                        Some(x) => Some(
                            SpecServerHello {
                                legacy_version: be(body, 2) as u16,
                                random: body.subrange(2, 34),
                                legacy_session_id_echo: sid,
                                cipher_suite: be(r, 2) as u16,
                                legacy_compression_method: r[2],
                                extensions: x,
                            },
                        ),
                    },
                }
            },
        }
    }
}

/// §4.2.8 `KeyShareServerHello`: one KeyShareEntry.
pub open spec fn rfc_sh_key_share(d: Seq<u8>) -> Option<SpecKeyShare> {
    if d.len() < 2 {
        None
    } else {
        match rfc_vec_exact(d.skip(2), 1, 0xffff) {
            None => None,
            Some(kx) => Some(SpecKeyShare { group: be(d, 2) as u16, key_exchange: kx }),
        }
    }
}

/// A `uint16` that is all of `d`: §4.2.1 `selected_version`, §4.2.8 `selected_group`.
pub open spec fn rfc_u16_exact(d: Seq<u8>) -> Option<u16> {
    if d.len() == 2 {
        Some(be(d, 2) as u16)
    } else {
        None
    }
}

/// §4.3.1 `Extension extensions<0..2^16-1>`.
pub open spec fn rfc_encrypted_extensions(body: Seq<u8>) -> Option<Seq<SpecExt>> {
    match rfc_vec_exact(body, 0, 0xffff) {
        None => None,
        Some(c) => rfc_ext_list(c),
    }
}

/// §4.4.2 `CertificateEntry`s filling `b`: each `cert_data<1..2^24-1>` and the content of its `extensions<0..2^16-1>`.
pub open spec fn rfc_cert_list(b: Seq<u8>) -> Option<Seq<(Seq<u8>, Seq<u8>)>>
    decreases b.len(),
{
    if b.len() == 0 {
        Some(seq![])
    } else {
        match rfc_vec(b, 1, 0xff_ffff) {
            None => None,
            Some((cert, r)) => match rfc_vec(r, 0, 0xffff) {
                None => None,
                Some((x, rest)) => match rfc_cert_list(rest) {
                    None => None,
                    Some(t) => Some(seq![(cert, x)] + t),
                },
            },
        }
    }
}

/// §4.4.2 `Certificate`: `certificate_request_context<0..2^8-1>` and `certificate_list<0..2^24-1>`.
pub open spec fn rfc_certificate(body: Seq<u8>) -> Option<(Seq<u8>, Seq<(Seq<u8>, Seq<u8>)>)> {
    match rfc_vec(body, 0, 255) {
        None => None,
        Some((ctx, r)) => match rfc_vec_exact(r, 0, 0xff_ffff) {
            None => None,
            Some(c) => match rfc_cert_list(c) {
                None => None,
                Some(l) => Some((ctx, l)),
            },
        },
    }
}

/// §4.4.3 `CertificateVerify`: `SignatureScheme algorithm` and `signature<0..2^16-1>`.
pub open spec fn rfc_certificate_verify(body: Seq<u8>) -> Option<(u16, Seq<u8>)> {
    if body.len() < 2 {
        None
    } else {
        match rfc_vec_exact(body.skip(2), 0, 0xffff) {
            None => None,
            Some(sig) => Some((be(body, 2) as u16, sig)),
        }
    }
}

// =============================================================================
// Our messages parse to what they were given
// =============================================================================

pub proof fn lemma_hs_msg_parse(ty: u8, body: Seq<u8>, rest: Seq<u8>)
    requires
        body.len() <= 0xff_ffff,
    ensures
        rfc_hs_msg(spec_hs_bytes(ty, body) + rest, ty) == Some((body, rest)),
{
    lemma_vec_roundtrip(body, rest, 0, 0xff_ffff);
    assert((spec_hs_bytes(ty, body) + rest).skip(1) =~= spec_vec_bytes(0xff_ffff, body) + rest);
}

proof fn lemma_u16_parse(x: u16, r: Seq<u8>)
    ensures
        be(spec_be_bytes(x as nat, 2) + r, 2) as u16 == x,
        spec_be_bytes(x as nat, 2).len() == 2,
        (spec_be_bytes(x as nat, 2) + r).skip(2) == r,
{
    lemma_be_roundtrip(x as nat, 2, r);
    assert((spec_be_bytes(x as nat, 2) + r).skip(2) =~= r);
}

pub proof fn lemma_u16_exact_parse(x: u16)
    ensures
        rfc_u16_exact(spec_be_bytes(x as nat, 2)) == Some(x),
{
    lemma_u16_parse(x, seq![]);
    assert(spec_be_bytes(x as nat, 2) + seq![] =~= spec_be_bytes(x as nat, 2));
}

proof fn lemma_exact_parse(x: Seq<u8>, floor: nat, ceiling: nat)
    requires
        floor <= x.len() <= ceiling < 0x100_0000,
    ensures
        rfc_vec_exact(spec_vec_bytes(ceiling, x), floor, ceiling) == Some(x),
{
    lemma_vec_roundtrip(x, seq![], floor, ceiling);
    assert(spec_vec_bytes(ceiling, x) + seq![] =~= spec_vec_bytes(ceiling, x));
}

proof fn lemma_ext_cons(ty: u16, d: Seq<u8>, rest: Seq<u8>)
    requires
        d.len() <= 0xffff,
        rfc_ext_list(rest) is Some,
    ensures
        rfc_ext_list(spec_ext_bytes(ty, d) + rest) == Some(
            seq![SpecExt { ty, data: d }] + rfc_ext_list(rest)->Some_0,
        ),
{
    let v = spec_vec_bytes(0xffff, d) + rest;
    let b = spec_ext_bytes(ty, d) + rest;
    lemma_u16_parse(ty, v);
    assert(b =~= spec_be_bytes(ty as nat, 2) + v);
    lemma_vec_roundtrip(d, rest, 0, 0xffff);
}

/// A block of two extensions.
pub proof fn lemma_ext_two(t1: u16, d1: Seq<u8>, t2: u16, d2: Seq<u8>)
    requires
        d1.len() <= 0xffff,
        d2.len() <= 0xffff,
    ensures
        rfc_ext_list(spec_ext_bytes(t1, d1) + spec_ext_bytes(t2, d2)) == Some(
            seq![SpecExt { ty: t1, data: d1 }, SpecExt { ty: t2, data: d2 }],
        ),
{
    let e = Seq::<u8>::empty();
    assert(rfc_ext_list(e) == Some(Seq::<SpecExt>::empty()));
    lemma_ext_cons(t2, d2, e);
    assert(spec_ext_bytes(t2, d2) + e =~= spec_ext_bytes(t2, d2));
    lemma_ext_cons(t1, d1, spec_ext_bytes(t2, d2));
    assert(seq![SpecExt { ty: t2, data: d2 }] + Seq::<SpecExt>::empty() =~= seq![SpecExt { ty: t2, data: d2 }]);
    assert(seq![SpecExt { ty: t1, data: d1 }] + seq![SpecExt { ty: t2, data: d2 }] =~= seq![
        SpecExt { ty: t1, data: d1 },
        SpecExt { ty: t2, data: d2 },
    ]);
}

pub proof fn lemma_sh_key_share_parse(group: u16, kx: Seq<u8>)
    requires
        1 <= kx.len() <= 0xffff,
    ensures
        rfc_sh_key_share(spec_be_bytes(group as nat, 2) + spec_vec_bytes(0xffff, kx)) == Some(
            SpecKeyShare { group, key_exchange: kx },
        ),
{
    lemma_u16_parse(group, spec_vec_bytes(0xffff, kx));
    lemma_exact_parse(kx, 1, 0xffff);
}

/// The hello body around the extension block `exts`, whose content parses to `x`.
#[verifier::spinoff_prover]
pub proof fn lemma_hello_parse(random: Seq<u8>, sid: Seq<u8>, exts: Seq<u8>, x: Seq<SpecExt>)
    requires
        random.len() == 32,
        sid.len() <= 32,
        6 <= exts.len() <= 0xffff,
        rfc_ext_list(exts) == Some(x),
    ensures
        rfc_server_hello(spec_hello_body_bytes(random, sid, exts)) == Some(
            SpecServerHello {
                legacy_version: 0x0303,
                random,
                legacy_session_id_echo: sid,
                cipher_suite: TLS_AES_128_GCM_SHA256,
                legacy_compression_method: 0,
                extensions: x,
            },
        ),
{
    hide(rfc_ext_list);
    let body = spec_hello_body_bytes(random, sid, exts);
    let ev = spec_vec_bytes(0xffff, exts);
    let r = spec_be_bytes(TLS_AES_128_GCM_SHA256 as nat, 2) + (seq![0u8] + ev);
    let tail = random + (spec_vec_bytes(32, sid) + r);
    lemma_u16_parse(LEGACY_VERSION, tail);
    lemma_u16_parse(TLS_AES_128_GCM_SHA256, seq![0u8] + ev);
    assert(body =~= spec_be_bytes(LEGACY_VERSION as nat, 2) + tail);
    assert(body.subrange(2, 34) =~= random);
    assert(body.skip(34) =~= spec_vec_bytes(32, sid) + r);
    lemma_vec_roundtrip(sid, r, 0, 32);
    assert(r.skip(3) =~= ev);
    assert(r[2] == 0u8);
    lemma_exact_parse(exts, 6, 0xffff);
}

pub proof fn lemma_ee_parse(t1: u16, d1: Seq<u8>, t2: u16, d2: Seq<u8>)
    requires
        d1.len() + d2.len() + 8 <= 0xffff,
    ensures
        rfc_encrypted_extensions(spec_vec_bytes(0xffff, spec_ext_bytes(t1, d1) + spec_ext_bytes(t2, d2))) == Some(
            seq![SpecExt { ty: t1, data: d1 }, SpecExt { ty: t2, data: d2 }],
        ),
{
    lemma_ext_two(t1, d1, t2, d2);
    lemma_exact_parse(spec_ext_bytes(t1, d1) + spec_ext_bytes(t2, d2), 0, 0xffff);
}

/// Our ALPN answer is a one-name ProtocolNameList.
pub proof fn lemma_alpn_parse(name: Seq<u8>)
    requires
        1 <= name.len() <= 255,
    ensures
        rfc_alpn(spec_vec_bytes(0xffff, spec_vec_bytes(255, name))) == Some(seq![name]),
{
    let e = Seq::<u8>::empty();
    let n = spec_vec_bytes(255, name);
    lemma_exact_parse(n, 2, 0xffff);
    lemma_vec_roundtrip(name, e, 1, 255);
    assert(n + e =~= n);
    assert(rfc_vec_list(e, 1, 255) == Some(Seq::<Seq<u8>>::empty()));
    assert(seq![name] + Seq::<Seq<u8>>::empty() =~= seq![name]);
}

/// The chain's certificates, each with no extension.
pub open spec fn plain_entries(chain: Seq<Seq<u8>>) -> Seq<(Seq<u8>, Seq<u8>)> {
    chain.map_values(|c: Seq<u8>| (c, Seq::<u8>::empty()))
}

/// The entries' encoding from its front.
proof fn lemma_entries_front(chain: Seq<Seq<u8>>)
    requires
        chain.len() > 0,
    ensures
        spec_cert_entries_bytes(chain) == spec_vec_bytes(0xff_ffff, chain[0]) + (spec_vec_bytes(0xffff, seq![])
            + spec_cert_entries_bytes(chain.skip(1))),
    decreases chain.len(),
{
    let p = chain.drop_last();
    let x = spec_vec_bytes(0xffff, Seq::<u8>::empty());
    if p.len() == 0 {
        assert(chain.skip(1) =~= Seq::<Seq<u8>>::empty());
        assert(spec_cert_entries_bytes(p) =~= Seq::<u8>::empty());
        assert(spec_cert_entries_bytes(chain) =~= spec_vec_bytes(0xff_ffff, chain[0]) + (x + spec_cert_entries_bytes(
            chain.skip(1),
        )));
    } else {
        lemma_entries_front(p);
        let t = chain.skip(1);
        assert(t.drop_last() =~= p.skip(1));
        assert(t.last() == chain.last());
        assert(spec_cert_entries_bytes(chain) =~= spec_vec_bytes(0xff_ffff, chain[0]) + (x + spec_cert_entries_bytes(t)));
    }
}

/// One entry with no extension, then entries that parse.
proof fn lemma_cert_cons(cert: Seq<u8>, rest: Seq<u8>)
    requires
        1 <= cert.len() <= 0xff_ffff,
        rfc_cert_list(rest) is Some,
    ensures
        rfc_cert_list(spec_vec_bytes(0xff_ffff, cert) + (spec_vec_bytes(0xffff, seq![]) + rest)) == Some(
            seq![(cert, Seq::<u8>::empty())] + rfc_cert_list(rest)->Some_0,
        ),
{
    hide(rfc_vec);
    hide(spec_vec_bytes);
    let e = Seq::<u8>::empty();
    let r = spec_vec_bytes(0xffff, e) + rest;
    let b = spec_vec_bytes(0xff_ffff, cert) + r;
    crate::server_msgs::lemma_vec_len(0xff_ffff, cert);
    lemma_vec_roundtrip(cert, r, 1, 0xff_ffff);
    lemma_vec_roundtrip(e, rest, 0, 0xffff);
    reveal_with_fuel(rfc_cert_list, 1);
    assert(b.len() > 0);
}

pub proof fn lemma_cert_list_parse(chain: Seq<Seq<u8>>)
    requires
        forall|i: int| 0 <= i < chain.len() ==> 1 <= #[trigger] chain[i].len() <= 0xff_ffff,
    ensures
        rfc_cert_list(spec_cert_entries_bytes(chain)) == Some(plain_entries(chain)),
    decreases chain.len(),
{
    hide(rfc_vec);
    hide(spec_vec_bytes);
    if chain.len() == 0 {
        assert(plain_entries(chain) =~= seq![]);
    } else {
        let t = chain.skip(1);
        lemma_entries_front(chain);
        assert forall|i: int| 0 <= i < t.len() implies 1 <= #[trigger] t[i].len() <= 0xff_ffff by {
            assert(t[i] == chain[i + 1]);
        }
        lemma_cert_list_parse(t);
        lemma_cert_cons(chain[0], spec_cert_entries_bytes(t));
        assert(seq![(chain[0], Seq::<u8>::empty())] + plain_entries(t) =~= plain_entries(chain));
    }
}

pub proof fn lemma_certificate_parse(chain: Seq<Seq<u8>>)
    requires
        cert_chain_ok(chain),
    ensures
        rfc_certificate(
            spec_vec_bytes(255, seq![]) + spec_vec_bytes(0xff_ffff, spec_cert_entries_bytes(chain)),
        ) == Some((Seq::<u8>::empty(), plain_entries(chain))),
{
    let c = spec_cert_entries_bytes(chain);
    lemma_cert_list_parse(chain);
    lemma_exact_parse(c, 0, 0xff_ffff);
    lemma_vec_roundtrip(seq![], spec_vec_bytes(0xff_ffff, c), 0, 255);
}

pub proof fn lemma_certificate_verify_parse(scheme: u16, sig: Seq<u8>)
    requires
        sig.len() <= 0xffff,
    ensures
        rfc_certificate_verify(spec_be_bytes(scheme as nat, 2) + spec_vec_bytes(0xffff, sig)) == Some((scheme, sig)),
{
    lemma_u16_parse(scheme, spec_vec_bytes(0xffff, sig));
    lemma_exact_parse(sig, 0, 0xffff);
}

} // verus!
