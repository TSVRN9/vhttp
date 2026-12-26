//! `rfc8446_server` holds of every handshake: `wire_inv` ties the machine's state (`SpecServerHs`) to the wire record,
//! `theorem_wire_step` keeps it over `spec_on_crypto`, and `lemma_wire_rfc` reads the statement from it. Proof only.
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
use crate::pl::*;
#[allow(unused_imports)]
use crate::rfc8446::*;
#[allow(unused_imports)]
use crate::rfc8446_hello::*;
#[allow(unused_imports)]
use crate::rfc8446_sent::*;
#[allow(unused_imports)]
use crate::rfc_scope::*;
#[allow(unused_imports)]
use crate::schedule::*;
#[allow(unused_imports)]
use crate::send_bound::*;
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
// The flight
// =============================================================================

proof fn lemma_cat4(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>, d: Seq<u8>)
    ensures
        a + b + c + d == a + (b + c + d),
        b + c + d == b + (c + d),
        d + Seq::<u8>::empty() == d,
        upto(a + b + c + d, c + d) == a + b,
        upto(a + b + c + d, d) == a + b + c,
{
    assert(a + b + c + d =~= a + (b + c + d));
    assert(b + c + d =~= b + (c + d));
    assert(d + Seq::<u8>::empty() =~= d);
    assert(upto(a + b + c + d, c + d) =~= a + b);
    assert(upto(a + b + c + d, d) =~= a + b + c);
}

proof fn lemma_cat_t(t: Seq<u8>, a: Seq<u8>, b: Seq<u8>, c: Seq<u8>, d: Seq<u8>)
    ensures
        t + a + b == t + (a + b),
        t + a + b + c == t + (a + b + c),
        t + a + b + c + d == t + (a + b + c + d),
{
    assert(t + a + b =~= t + (a + b));
    assert(t + a + b + c =~= t + (a + b + c));
    assert(t + a + b + c + d =~= t + (a + b + c + d));
}

/// The Handshake-level messages read back in order.
proof fn lemma_msgs(ee: Seq<u8>, cert: Seq<u8>, cv: Seq<u8>, fin: Seq<u8>)
    requires
        ee.len() <= 0xff_ffff,
        cert.len() <= 0xff_ffff,
        cv.len() <= 0xff_ffff,
        fin.len() <= 0xff_ffff,
    ensures
        ({
            let a = spec_hs_bytes(HT_ENCRYPTED_EXTENSIONS, ee);
            let b = spec_hs_bytes(HT_CERTIFICATE, cert);
            let c = spec_hs_bytes(HT_CERTIFICATE_VERIFY, cv);
            let d = spec_hs_bytes(HT_FINISHED, fin);
            rfc_handshake_msgs(
                a + b + c + d,
                SpecHsMsgs { ee, after_ee: b + c + d, cert, after_cert: c + d, cv, after_cv: d, fin },
            )
        }),
{
    hide(rfc_hs_msg);
    hide(spec_hs_bytes);
    let a = spec_hs_bytes(HT_ENCRYPTED_EXTENSIONS, ee);
    let b = spec_hs_bytes(HT_CERTIFICATE, cert);
    let c = spec_hs_bytes(HT_CERTIFICATE_VERIFY, cv);
    let d = spec_hs_bytes(HT_FINISHED, fin);
    lemma_cat4(a, b, c, d);
    lemma_hs_msg_parse(HT_ENCRYPTED_EXTENSIONS, ee, b + c + d);
    lemma_hs_msg_parse(HT_CERTIFICATE, cert, c + d);
    lemma_hs_msg_parse(HT_CERTIFICATE_VERIFY, cv, d);
    lemma_hs_msg_parse(HT_FINISHED, fin, Seq::<u8>::empty());
}

/// The record after the five events of a flight.
proof fn lemma_flight_events(w: SpecHsWire, p: Seq<u8>, sh: Seq<u8>, hs: (Seq<u8>, Seq<u8>), t: Seq<u8>, ap: (Seq<u8>, Seq<u8>))
    requires
        rfc_no_flight(w),
        w.out is Open,
        sh.len() > 0,
        t.len() > 0,
    ensures
        wire_events(
            w,
            seq![
                SpecTlsEvent::PeerParams(p),
                SpecTlsEvent::Send { level: Level::Initial, data: sh },
                SpecTlsEvent::Secrets { level: Level::Handshake, client: hs.0, server: hs.1 },
                SpecTlsEvent::Send { level: Level::Handshake, data: t },
                SpecTlsEvent::Secrets { level: Level::OneRtt, client: ap.0, server: ap.1 },
            ],
        ) == (SpecHsWire { peer_tp: Some(p), tx_i: w.tx_i + sh, hs: Some(hs), end_i: w.rx_i.len(), tx_h: t, ap: Some(ap), ..w }),
{
    let e0 = SpecTlsEvent::PeerParams(p);
    let e1 = SpecTlsEvent::Send { level: Level::Initial, data: sh };
    let e2 = SpecTlsEvent::Secrets { level: Level::Handshake, client: hs.0, server: hs.1 };
    let e3 = SpecTlsEvent::Send { level: Level::Handshake, data: t };
    let e4 = SpecTlsEvent::Secrets { level: Level::OneRtt, client: ap.0, server: ap.1 };
    assert(seq![e0, e1, e2, e3, e4].drop_last() =~= seq![e0, e1, e2, e3]);
    assert(seq![e0, e1, e2, e3].drop_last() =~= seq![e0, e1, e2]);
    assert(seq![e0, e1, e2].drop_last() =~= seq![e0, e1]);
    assert(seq![e0, e1].drop_last() =~= seq![e0]);
    assert(seq![e0].drop_last() =~= Seq::<SpecTlsEvent>::empty());
    assert(w.tx_h + t =~= t);
    reveal_with_fuel(wire_events, 6);
}

/// The CertificateVerify body is the grammar's, for the scheme and signature `spec_flight` gives it.
proof fn lemma_cv_msg(f: SpecChFields, c: SpecCertChain, t: Seq<u8>, salt: Seq<u8>, sig: Seq<u8>)
    requires
        key_wf(c.key),
        rfc_ch_sig_algs(rfc_ch_exts(f)).contains(key_scheme(c.key)),
        spec_cv_signature(c.key, spec_sha256(t), salt) == Some(sig),
    ensures
        rfc_cv_content(spec_be_bytes(key_scheme(c.key) as nat, 2) + spec_vec_bytes(0xffff, sig), f, c, t, salt),
        sig.len() <= 0xffff,
{
    hide(rfc_certificate_verify);
    hide(spec_cv_signature);
    hide(rfc_ch_sig_algs);
    lemma_sig_len(c.key, spec_sha256(t), salt, sig);
    lemma_certificate_verify_parse(key_scheme(c.key), sig);
}

/// The bodies of the Handshake-level messages, as our serializers build them.
pub open spec fn our_msgs(c: SpecCertChain, tp: Seq<u8>, sig: Seq<u8>, vd: Seq<u8>) -> SpecHsMsgs {
    let cert = spec_certificate_bytes(c.der);
    let cv = spec_certificate_verify_bytes(key_scheme(c.key), sig);
    let fin = spec_finished_bytes(vd);
    SpecHsMsgs {
        ee: spec_vec_bytes(
            0xffff,
            spec_ext_bytes(EXT_ALPN, spec_vec_bytes(0xffff, spec_vec_bytes(255, H3_ALPN@))) + spec_ext_bytes(
                EXT_QUIC_TRANSPORT_PARAMETERS,
                tp,
            ),
        ),
        after_ee: cert + cv + fin,
        cert: spec_vec_bytes(255, seq![]) + spec_vec_bytes(0xff_ffff, spec_cert_entries_bytes(c.der)),
        after_cert: cv + fin,
        cv: spec_be_bytes(key_scheme(c.key) as nat, 2) + spec_vec_bytes(0xffff, sig),
        after_cv: fin,
        fin: vd,
    }
}

/// The Handshake-level messages over the transcript `t1`, each read back with the content asked for.
#[verifier::spinoff_prover]
proof fn lemma_our_msgs(c: SpecCertChain, tp: Seq<u8>, f: SpecChFields, t1: Seq<u8>, salt: Seq<u8>, sig: Seq<u8>, base: Seq<u8>)
    requires
        tp.len() <= 1024,
        chain_wf(c),
        spec_find(rfc_ch_exts(f), EXT_ALPN) is Some,
        spec_find(rfc_ch_exts(f), EXT_QUIC_TRANSPORT_PARAMETERS) is Some,
        rfc_ch_sig_algs(rfc_ch_exts(f)).contains(key_scheme(c.key)),
        spec_cv_signature(
            c.key,
            spec_sha256(t1 + spec_encrypted_extensions_bytes(tp) + spec_certificate_bytes(c.der)),
            salt,
        ) == Some(sig),
    ensures
        ({
            let ee = spec_encrypted_extensions_bytes(tp);
            let cert = spec_certificate_bytes(c.der);
            let cv = spec_certificate_verify_bytes(key_scheme(c.key), sig);
            let t3 = t1 + ee + cert + cv;
            let vd = spec_verify_data(base, t3);
            let fin = spec_finished_bytes(vd);
            let tx = ee + cert + cv + fin;
            let m = our_msgs(c, tp, sig, vd);
            &&& m.fin == vd
            &&& rfc_handshake_msgs(tx, m)
            &&& rfc_ee_content(m.ee, f, tp)
            &&& rfc_cert_content(m.cert, c)
            &&& rfc_cv_content(m.cv, f, c, t1 + upto(tx, m.after_cert), salt)
            &&& t1 + upto(tx, m.after_cv) == t3
            &&& t3 + fin == t1 + tx
        }),
{
    hide(spec_find);
    hide(spec_sha256);
    hide(spec_verify_data);
    hide(spec_cv_signature);
    hide(spec_hs_bytes);
    hide(spec_vec_bytes);
    hide(spec_ext_bytes);
    hide(spec_cert_entries_bytes);
    hide(rfc_handshake_msgs);
    hide(rfc_ee_content);
    hide(rfc_cert_content);
    hide(rfc_cv_content);
    hide(rfc_ch_sig_algs);
    let ee = spec_encrypted_extensions_bytes(tp);
    let cert = spec_certificate_bytes(c.der);
    let cv = spec_certificate_verify_bytes(key_scheme(c.key), sig);
    let t3 = t1 + ee + cert + cv;
    let vd = spec_verify_data(base, t3);
    let fin = spec_finished_bytes(vd);
    let m = our_msgs(c, tp, sig, vd);
    lemma_cat4(ee, cert, cv, fin);
    lemma_cat_t(t1, ee, cert, cv, fin);
    lemma_ee_msg(tp, f);
    lemma_cert_msg(c);
    lemma_cv_msg(f, c, t1 + ee + cert, salt, sig);
    lemma_body_lens(tp, c.der, key_scheme(c.key), sig, base, t3);
    lemma_msgs(m.ee, m.cert, m.cv, m.fin);
}

/// `spec_flight`'s result, its values named as `rfc_flight` names them.
#[verifier::spinoff_prover]
proof fn lemma_flight_open(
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
    ensures
        rand.subrange(0, 32) != HRR_RANDOM@,
        ({
            let d = rand.subrange(32, 64);
            let salt = rand.subrange(64, 96);
            let c = cfg[chain as int];
            &&& spec_p256_public_key(d) is Some
            &&& spec_p256_ecdh(d, ch.key_shares.unwrap()[share as int].key_exchange) is Some
            &&& {
                let sh = spec_server_hello_bytes(
                    rand.subrange(0, 32),
                    ch.legacy_session_id,
                    SECP256R1,
                    spec_p256_public_key(d)->Some_0,
                );
                let hs = spec_handshake_secret(
                    spec_p256_ecdh(d, ch.key_shares.unwrap()[share as int].key_exchange)->Some_0,
                );
                let t1 = t0 + sh;
                let s = rfc_hs_secrets(hs, t1);
                let ee = spec_encrypted_extensions_bytes(tp);
                let cert = spec_certificate_bytes(c.der);
                let t2 = t1 + ee + cert;
                &&& spec_cv_signature(c.key, spec_sha256(t2), salt) is Some
                &&& {
                    let cv = spec_certificate_verify_bytes(
                        scheme,
                        spec_cv_signature(c.key, spec_sha256(t2), salt)->Some_0,
                    );
                    let fin = spec_finished_bytes(spec_verify_data(s.1, t2 + cv));
                    let t4 = t2 + cv + fin;
                    let a = rfc_ap_secrets(hs, t4);
                    spec_flight(cfg, tp, t0, ch, chain, scheme, share, rand)->Ok_0 == (SpecFlight {
                        events: seq![
                            SpecTlsEvent::PeerParams(ch.transport_params),
                            SpecTlsEvent::Send { level: Level::Initial, data: sh },
                            SpecTlsEvent::Secrets { level: Level::Handshake, client: s.0, server: s.1 },
                            SpecTlsEvent::Send { level: Level::Handshake, data: ee + cert + cv + fin },
                            SpecTlsEvent::Secrets { level: Level::OneRtt, client: a.0, server: a.1 },
                        ],
                        client_vd: spec_verify_data(s.0, t4),
                    })
                }
            }
        }),
{
    hide(spec_sha256);
    hide(spec_derive_secret);
    hide(spec_verify_data);
    hide(spec_handshake_secret);
    hide(spec_master_secret);
    hide(spec_p256_public_key);
    hide(spec_p256_ecdh);
    hide(spec_cv_signature);
    hide(spec_server_hello_bytes);
    hide(spec_encrypted_extensions_bytes);
    hide(spec_certificate_bytes);
    hide(spec_certificate_verify_bytes);
    hide(spec_finished_bytes);
    reveal(spec_flight);
}

/// The Handshake-level bytes of our flight over `t1`, `base` being the server's handshake secret.
pub open spec fn our_tx(c: SpecCertChain, tp: Seq<u8>, t1: Seq<u8>, sig: Seq<u8>, base: Seq<u8>) -> Seq<u8> {
    let ee = spec_encrypted_extensions_bytes(tp);
    let cert = spec_certificate_bytes(c.der);
    let cv = spec_certificate_verify_bytes(key_scheme(c.key), sig);
    ee + cert + cv + spec_finished_bytes(spec_verify_data(base, t1 + ee + cert + cv))
}

/// A record with our flight's bytes and secrets shows RFC 8446's flight.
#[verifier::spinoff_prover]
proof fn lemma_flight_built(
    c: SpecCertChain,
    tp: Seq<u8>,
    t0: Seq<u8>,
    f: SpecChFields,
    peer: Seq<u8>,
    sig: Seq<u8>,
    w: SpecHsWire,
)
    requires
        tp.len() <= 1024,
        chain_wf(c),
        w.draw.len() == TLS_RAND_LEN,
        w.draw.subrange(0, 32) != HRR_RANDOM@,
        spec_p256_public_key(w.draw.subrange(32, 64)) is Some,
        spec_p256_ecdh(w.draw.subrange(32, 64), peer) is Some,
        rfc_ch_sig_algs(rfc_ch_exts(f)).contains(key_scheme(c.key)),
        spec_find(rfc_ch_exts(f), EXT_QUIC_TRANSPORT_PARAMETERS) is Some,
        w.peer_tp == spec_find(rfc_ch_exts(f), EXT_QUIC_TRANSPORT_PARAMETERS),
        spec_find(rfc_ch_exts(f), EXT_SUPPORTED_VERSIONS) is Some,
        spec_find(rfc_ch_exts(f), EXT_KEY_SHARE) is Some,
        spec_find(rfc_ch_exts(f), EXT_ALPN) is Some,
        f.legacy_session_id.len() <= 32,
        f.cipher_suites.contains(TLS_AES_128_GCM_SHA256),
        ({
            let d = w.draw.subrange(32, 64);
            let sh = spec_server_hello_bytes(
                w.draw.subrange(0, 32),
                f.legacy_session_id,
                SECP256R1,
                spec_p256_public_key(d)->Some_0,
            );
            let t1 = t0 + sh;
            let hs = spec_handshake_secret(spec_p256_ecdh(d, peer)->Some_0);
            let s = rfc_hs_secrets(hs, t1);
            &&& spec_cv_signature(
                c.key,
                spec_sha256(t1 + spec_encrypted_extensions_bytes(tp) + spec_certificate_bytes(c.der)),
                w.draw.subrange(64, 96),
            ) == Some(sig)
            &&& w.hs == Some(s)
            &&& w.tx_h == our_tx(c, tp, t1, sig, s.1)
            &&& w.ap == Some(rfc_ap_secrets(hs, t1 + w.tx_h))
        }),
    ensures
        ({
            let d = w.draw.subrange(32, 64);
            let sh = spec_server_hello_bytes(
                w.draw.subrange(0, 32),
                f.legacy_session_id,
                SECP256R1,
                spec_p256_public_key(d)->Some_0,
            );
            let hs = spec_handshake_secret(spec_p256_ecdh(d, peer)->Some_0);
            exists|m: SpecHsMsgs| #[trigger]
                rfc_flight(
                    c,
                    tp,
                    w,
                    sh,
                    t0,
                    f,
                    peer,
                    m,
                    spec_verify_data(rfc_hs_secrets(hs, t0 + sh).0, t0 + sh + w.tx_h),
                )
        }),
{
    hide(spec_find);
    hide(spec_sha256);
    hide(spec_verify_data);
    hide(spec_handshake_secret);
    hide(rfc_hs_secrets);
    hide(rfc_ap_secrets);
    hide(spec_p256_public_key);
    hide(spec_p256_ecdh);
    hide(spec_cv_signature);
    hide(spec_server_hello_bytes);
    hide(spec_encrypted_extensions_bytes);
    hide(spec_certificate_bytes);
    hide(spec_certificate_verify_bytes);
    hide(spec_finished_bytes);
    hide(our_msgs);
    hide(upto);
    hide(chain_wf);
    hide(rfc_server_hello_msg);
    hide(rfc_handshake_msgs);
    hide(rfc_ee_content);
    hide(rfc_cert_content);
    hide(rfc_cv_content);
    hide(rfc_ch_sig_algs);
    let d = w.draw.subrange(32, 64);
    let pk = spec_p256_public_key(d)->Some_0;
    let sh = spec_server_hello_bytes(w.draw.subrange(0, 32), f.legacy_session_id, SECP256R1, pk);
    let t1 = t0 + sh;
    let hs = spec_handshake_secret(spec_p256_ecdh(d, peer)->Some_0);
    let base = rfc_hs_secrets(hs, t1).1;
    let t3 = t1 + spec_encrypted_extensions_bytes(tp) + spec_certificate_bytes(c.der)
        + spec_certificate_verify_bytes(key_scheme(c.key), sig);
    crate::flight_s::lemma_pk_len(d);
    lemma_sh_msg(w.draw.subrange(0, 32), pk, f);
    lemma_our_msgs(c, tp, f, t1, w.draw.subrange(64, 96), sig, base);
    let m = our_msgs(c, tp, sig, spec_verify_data(base, t3));
    let vd = spec_verify_data(rfc_hs_secrets(hs, t1).0, t1 + w.tx_h);
    assert(rfc_flight(c, tp, w, sh, t0, f, peer, m, vd));
}

/// `rfc_flight_sent` from its witnesses.
proof fn lemma_sent_intro(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    w: SpecHsWire,
    hello: Seq<u8>,
    t0: Seq<u8>,
    f: SpecChFields,
    vd: Seq<u8>,
    i: int,
    peer: Seq<u8>,
)
    requires
        rfc_flight_chain(cfg, f, i),
        rfc_p256_offer(f, peer),
        exists|m: SpecHsMsgs| #[trigger] rfc_flight(cfg[i], tp, w, hello, t0, f, peer, m, vd),
    ensures
        rfc_flight_sent(cfg, tp, w, hello, t0, f, vd),
{
    hide(rfc_flight_chain);
    hide(rfc_p256_offer);
    hide(rfc_flight);
    reveal(rfc_flight_sent);
}

/// `lemma_flight_built` for a chain RFC 8446 picks and a P-256 share offered: the flight was sent.
#[verifier::spinoff_prover]
proof fn lemma_flight_shown(
    cfg: Seq<SpecCertChain>,
    i: int,
    tp: Seq<u8>,
    t0: Seq<u8>,
    f: SpecChFields,
    peer: Seq<u8>,
    sig: Seq<u8>,
    w: SpecHsWire,
)
    requires
        rfc_flight_chain(cfg, f, i),
        send_cfg_ok(cfg, tp),
        rfc_p256_offer(f, peer),
        w.draw.len() == TLS_RAND_LEN,
        w.draw.subrange(0, 32) != HRR_RANDOM@,
        spec_p256_public_key(w.draw.subrange(32, 64)) is Some,
        spec_p256_ecdh(w.draw.subrange(32, 64), peer) is Some,
        spec_find(rfc_ch_exts(f), EXT_QUIC_TRANSPORT_PARAMETERS) is Some,
        w.peer_tp == spec_find(rfc_ch_exts(f), EXT_QUIC_TRANSPORT_PARAMETERS),
        spec_find(rfc_ch_exts(f), EXT_SUPPORTED_VERSIONS) is Some,
        spec_find(rfc_ch_exts(f), EXT_KEY_SHARE) is Some,
        spec_find(rfc_ch_exts(f), EXT_ALPN) is Some,
        f.legacy_session_id.len() <= 32,
        f.cipher_suites.contains(TLS_AES_128_GCM_SHA256),
        ({
            let d = w.draw.subrange(32, 64);
            let sh = spec_server_hello_bytes(
                w.draw.subrange(0, 32),
                f.legacy_session_id,
                SECP256R1,
                spec_p256_public_key(d)->Some_0,
            );
            let t1 = t0 + sh;
            let hs = spec_handshake_secret(spec_p256_ecdh(d, peer)->Some_0);
            let s = rfc_hs_secrets(hs, t1);
            &&& spec_cv_signature(
                cfg[i].key,
                spec_sha256(t1 + spec_encrypted_extensions_bytes(tp) + spec_certificate_bytes(cfg[i].der)),
                w.draw.subrange(64, 96),
            ) == Some(sig)
            &&& w.hs == Some(s)
            &&& w.tx_h == our_tx(cfg[i], tp, t1, sig, s.1)
            &&& w.ap == Some(rfc_ap_secrets(hs, t1 + w.tx_h))
        }),
    ensures
        ({
            let d = w.draw.subrange(32, 64);
            let sh = spec_server_hello_bytes(
                w.draw.subrange(0, 32),
                f.legacy_session_id,
                SECP256R1,
                spec_p256_public_key(d)->Some_0,
            );
            let hs = spec_handshake_secret(spec_p256_ecdh(d, peer)->Some_0);
            rfc_flight_sent(
                cfg,
                tp,
                w,
                sh,
                t0,
                f,
                spec_verify_data(rfc_hs_secrets(hs, t0 + sh).0, t0 + sh + w.tx_h),
            )
        }),
{
    hide(spec_find);
    hide(spec_sha256);
    hide(spec_verify_data);
    hide(spec_handshake_secret);
    hide(rfc_hs_secrets);
    hide(rfc_ap_secrets);
    hide(spec_p256_public_key);
    hide(spec_p256_ecdh);
    hide(spec_cv_signature);
    hide(spec_server_hello_bytes);
    hide(our_tx);
    hide(chain_wf);
    hide(rfc_flight);
    hide(rfc_flight_chain);
    hide(rfc_ch_sig_algs);
    hide(rfc_p256_offer);
    hide(send_cfg_ok);
    hide(rfc_ch_exts);
    hide(key_scheme);
    lemma_chain_facts(cfg, tp, f, i);
    lemma_flight_built(cfg[i], tp, t0, f, peer, sig, w);
    let d = w.draw.subrange(32, 64);
    let sh = spec_server_hello_bytes(
        w.draw.subrange(0, 32),
        f.legacy_session_id,
        SECP256R1,
        spec_p256_public_key(d)->Some_0,
    );
    let hs = spec_handshake_secret(spec_p256_ecdh(d, peer)->Some_0);
    let vd = spec_verify_data(rfc_hs_secrets(hs, t0 + sh).0, t0 + sh + w.tx_h);
    lemma_sent_intro(cfg, tp, w, sh, t0, f, vd, i, peer);
}

/// What RFC 8446's choice of a chain says of the chain chosen.
proof fn lemma_chain_facts(cfg: Seq<SpecCertChain>, tp: Seq<u8>, f: SpecChFields, i: int)
    requires
        rfc_flight_chain(cfg, f, i),
        send_cfg_ok(cfg, tp),
    ensures
        0 <= i < cfg.len(),
        chain_wf(cfg[i]),
        tp.len() <= 1024,
        rfc_ch_sig_algs(rfc_ch_exts(f)).contains(key_scheme(cfg[i].key)),
{
    hide(rfc_ch_sig_algs);
    hide(rfc_ch_cert_sig_algs);
    hide(chain_wf);
}

/// A ServerHello and a Finished are never empty.
proof fn lemma_msg_nonempty(random: Seq<u8>, sid: Seq<u8>, pk: Seq<u8>, vd: Seq<u8>)
    ensures
        spec_server_hello_bytes(random, sid, SECP256R1, pk).len() > 0,
        spec_finished_bytes(vd).len() > 0,
{
}

/// The record after `spec_flight`'s events: the bytes sent and the secrets, named as `lemma_flight_built` asks.
#[verifier::spinoff_prover]
proof fn lemma_flight_wire(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    t0: Seq<u8>,
    ch: SpecClientHello,
    chain: nat,
    share: nat,
    rand: Seq<u8>,
    w0: SpecHsWire,
)
    requires
        spec_flight(cfg, tp, t0, ch, chain, key_scheme(cfg[chain as int].key), share, rand) is Ok,
        rfc_no_flight(w0),
        w0.out is Open,
    ensures
        ({
            let c = cfg[chain as int];
            let fl = spec_flight(cfg, tp, t0, ch, chain, key_scheme(c.key), share, rand)->Ok_0;
            let w = wire_events(w0, fl.events);
            let d = rand.subrange(32, 64);
            let peer = ch.key_shares.unwrap()[share as int].key_exchange;
            let sh = spec_server_hello_bytes(
                rand.subrange(0, 32),
                ch.legacy_session_id,
                SECP256R1,
                spec_p256_public_key(d)->Some_0,
            );
            let t1 = t0 + sh;
            let hs = spec_handshake_secret(spec_p256_ecdh(d, peer)->Some_0);
            let s = rfc_hs_secrets(hs, t1);
            let sig = spec_cv_signature(
                c.key,
                spec_sha256(t1 + spec_encrypted_extensions_bytes(tp) + spec_certificate_bytes(c.der)),
                rand.subrange(64, 96),
            );
            let tx = our_tx(c, tp, t1, sig->Some_0, s.1);
            &&& rand.subrange(0, 32) != HRR_RANDOM@
            &&& spec_p256_public_key(d) is Some
            &&& spec_p256_ecdh(d, peer) is Some
            &&& sig is Some
            &&& fl.client_vd == spec_verify_data(s.0, t1 + tx)
            &&& w == (SpecHsWire {
                tx_i: w0.tx_i + sh,
                tx_h: tx,
                hs: Some(s),
                ap: Some(rfc_ap_secrets(hs, t1 + tx)),
                peer_tp: Some(ch.transport_params),
                end_i: w0.rx_i.len(),
                ..w0
            })
        }),
{
    hide(spec_sha256);
    hide(spec_derive_secret);
    hide(spec_verify_data);
    hide(spec_handshake_secret);
    hide(spec_master_secret);
    hide(spec_p256_public_key);
    hide(spec_p256_ecdh);
    hide(spec_cv_signature);
    hide(spec_server_hello_bytes);
    hide(spec_encrypted_extensions_bytes);
    hide(spec_certificate_bytes);
    hide(spec_certificate_verify_bytes);
    hide(spec_finished_bytes);
    hide(rfc_hs_secrets);
    hide(rfc_ap_secrets);
    hide(wire_events);
    let c = cfg[chain as int];
    let scheme = key_scheme(c.key);
    lemma_flight_open(cfg, tp, t0, ch, chain, scheme, share, rand);
    let d = rand.subrange(32, 64);
    let sh = spec_server_hello_bytes(
        rand.subrange(0, 32),
        ch.legacy_session_id,
        SECP256R1,
        spec_p256_public_key(d)->Some_0,
    );
    let t1 = t0 + sh;
    let hs = spec_handshake_secret(spec_p256_ecdh(d, ch.key_shares.unwrap()[share as int].key_exchange)->Some_0);
    let s = rfc_hs_secrets(hs, t1);
    let ee = spec_encrypted_extensions_bytes(tp);
    let cert = spec_certificate_bytes(c.der);
    let sig = spec_cv_signature(c.key, spec_sha256(t1 + ee + cert), rand.subrange(64, 96))->Some_0;
    let cv = spec_certificate_verify_bytes(scheme, sig);
    let fin = spec_finished_bytes(spec_verify_data(s.1, t1 + ee + cert + cv));
    lemma_cat_t(t1, ee, cert, cv, fin);
    let tx = ee + cert + cv + fin;
    lemma_msg_nonempty(
        rand.subrange(0, 32),
        ch.legacy_session_id,
        spec_p256_public_key(d)->Some_0,
        spec_verify_data(s.1, t1 + ee + cert + cv),
    );
    lemma_flight_events(w0, ch.transport_params, sh, s, tx, rfc_ap_secrets(hs, t1 + tx));
}

/// The flight `spec_flight` computes is RFC 8446's, whatever was received besides the ClientHello `f`.
#[verifier::spinoff_prover]
proof fn lemma_flight_rfc(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    t0: Seq<u8>,
    ch: SpecClientHello,
    chain: nat,
    scheme: u16,
    share: nat,
    rand: Seq<u8>,
    f: SpecChFields,
    w0: SpecHsWire,
)
    requires
        spec_flight(cfg, tp, t0, ch, chain, scheme, share, rand) is Ok,
        send_cfg_ok(cfg, tp),
        rand.len() == TLS_RAND_LEN,
        rfc_no_flight(w0),
        w0.out is Open,
        w0.draw == rand,
        rfc_flight_chain(cfg, f, chain as int),
        scheme == key_scheme(cfg[chain as int].key),
        ch.key_shares matches Some(ks) && rfc_p256_offer(f, ks[share as int].key_exchange),
        ch.legacy_session_id == f.legacy_session_id,
        spec_find(rfc_ch_exts(f), EXT_QUIC_TRANSPORT_PARAMETERS) == Some(ch.transport_params),
        spec_find(rfc_ch_exts(f), EXT_SUPPORTED_VERSIONS) is Some,
        spec_find(rfc_ch_exts(f), EXT_KEY_SHARE) is Some,
        spec_find(rfc_ch_exts(f), EXT_ALPN) is Some,
        f.legacy_session_id.len() <= 32,
        f.cipher_suites.contains(TLS_AES_128_GCM_SHA256),
    ensures
        ({
            let fl = spec_flight(cfg, tp, t0, ch, chain, scheme, share, rand)->Ok_0;
            let w = wire_events(w0, fl.events);
            exists|hello: Seq<u8>| #[trigger] (w0.tx_i + hello) == w.tx_i && rfc_flight_sent(
                cfg,
                tp,
                w,
                hello,
                t0,
                f,
                fl.client_vd,
            ) && w == (SpecHsWire { tx_i: w.tx_i, tx_h: w.tx_h, hs: w.hs, ap: w.ap, peer_tp: w.peer_tp, end_i: w0.rx_i.len(), ..w0 })
        }),
{
    hide(send_cfg_ok);
    hide(rfc_ch_exts);
    hide(spec_find);
    hide(spec_sha256);
    hide(spec_derive_secret);
    hide(spec_verify_data);
    hide(spec_handshake_secret);
    hide(spec_master_secret);
    hide(spec_p256_public_key);
    hide(spec_p256_ecdh);
    hide(spec_cv_signature);
    hide(spec_server_hello_bytes);
    hide(spec_encrypted_extensions_bytes);
    hide(spec_certificate_bytes);
    hide(spec_certificate_verify_bytes);
    hide(spec_finished_bytes);
    hide(rfc_hs_secrets);
    hide(rfc_ap_secrets);
    hide(wire_events);
    hide(our_tx);
    hide(chain_wf);
    hide(key_scheme);
    hide(rfc_flight_chain);
    hide(rfc_ch_sig_algs);
    hide(rfc_p256_offer);
    lemma_chain_facts(cfg, tp, f, chain as int);
    lemma_flight_wire(cfg, tp, t0, ch, chain, share, rand, w0);
    let c = cfg[chain as int];
    let fl = spec_flight(cfg, tp, t0, ch, chain, scheme, share, rand)->Ok_0;
    let w = wire_events(w0, fl.events);
    let peer = ch.key_shares.unwrap()[share as int].key_exchange;
    let d = rand.subrange(32, 64);
    let sh = spec_server_hello_bytes(
        rand.subrange(0, 32),
        ch.legacy_session_id,
        SECP256R1,
        spec_p256_public_key(d)->Some_0,
    );
    let sig = spec_cv_signature(
        c.key,
        spec_sha256(t0 + sh + spec_encrypted_extensions_bytes(tp) + spec_certificate_bytes(c.der)),
        rand.subrange(64, 96),
    )->Some_0;
    lemma_flight_shown(cfg, chain as int, tp, t0, f, peer, sig, w);
    assert(w0.tx_i + sh == w.tx_i);
}

/// Our key does not sign: over the transcript of the flight RFC 8446 asks for.
#[verifier::spinoff_prover]
proof fn lemma_unsigned(c: SpecCertChain, tp: Seq<u8>, t0: Seq<u8>, f: SpecChFields, w: SpecHsWire)
    requires
        tp.len() <= 1024,
        chain_wf(c),
        w.draw.len() == TLS_RAND_LEN,
        w.draw.subrange(0, 32) != HRR_RANDOM@,
        spec_p256_public_key(w.draw.subrange(32, 64)) is Some,
        spec_find(rfc_ch_exts(f), EXT_QUIC_TRANSPORT_PARAMETERS) is Some,
        spec_find(rfc_ch_exts(f), EXT_SUPPORTED_VERSIONS) is Some,
        spec_find(rfc_ch_exts(f), EXT_KEY_SHARE) is Some,
        spec_find(rfc_ch_exts(f), EXT_ALPN) is Some,
        f.legacy_session_id.len() <= 32,
        f.cipher_suites.contains(TLS_AES_128_GCM_SHA256),
        spec_cv_signature(
            c.key,
            spec_sha256(
                t0 + spec_server_hello_bytes(
                    w.draw.subrange(0, 32),
                    f.legacy_session_id,
                    SECP256R1,
                    spec_p256_public_key(w.draw.subrange(32, 64))->Some_0,
                ) + spec_encrypted_extensions_bytes(tp) + spec_certificate_bytes(c.der),
            ),
            w.draw.subrange(64, 96),
        ) is None,
    ensures
        rfc_flight_unsigned(c, tp, w, t0, f),
{
    hide(spec_find);
    hide(spec_sha256);
    hide(spec_p256_public_key);
    hide(spec_cv_signature);
    hide(spec_server_hello_bytes);
    hide(spec_cert_entries_bytes);
    hide(spec_vec_bytes);
    hide(spec_ext_bytes);
    hide(rfc_server_hello_msg);
    hide(rfc_ee_content);
    hide(rfc_cert_content);
    hide(rfc_hs_msg);
    hide(rfc_ch_exts);
    hide(spec_hs_bytes);
    let d = w.draw.subrange(32, 64);
    let pk = spec_p256_public_key(d)->Some_0;
    let sh = spec_server_hello_bytes(w.draw.subrange(0, 32), f.legacy_session_id, SECP256R1, pk);
    let ee = spec_encrypted_extensions_bytes(tp);
    let cert = spec_certificate_bytes(c.der);
    let none = Seq::<u8>::empty();
    crate::flight_s::lemma_pk_len(d);
    lemma_sh_msg(w.draw.subrange(0, 32), pk, f);
    lemma_ee_msg(tp, f);
    lemma_cert_msg(c);
    lemma_body_lens(tp, c.der, 0, none, none, none);
    let m = our_msgs(c, tp, none, none);
    lemma_hs_msg_parse(HT_ENCRYPTED_EXTENSIONS, m.ee, none);
    lemma_hs_msg_parse(HT_CERTIFICATE, m.cert, none);
    assert(ee + none =~= ee);
    assert(cert + none =~= cert);
    assert(rfc_flight_begun(c, tp, w, f, sh, ee, cert));
}

/// `spec_flight` fails only for a reason RFC 8446 gives, with its alert.
#[verifier::spinoff_prover]
proof fn lemma_flight_refused(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    t0: Seq<u8>,
    ch: SpecClientHello,
    chain: nat,
    scheme: u16,
    share: nat,
    f: SpecChFields,
    w: SpecHsWire,
    e: u64,
)
    requires
        spec_flight(cfg, tp, t0, ch, chain, scheme, share, w.draw) == Err::<SpecFlight, u64>(e),
        send_cfg_ok(cfg, tp),
        w.draw.len() == TLS_RAND_LEN,
        rfc_flight_chain(cfg, f, chain as int),
        ch.key_shares matches Some(ks) && rfc_p256_offer(f, ks[share as int].key_exchange),
        ch.legacy_session_id == f.legacy_session_id,
        spec_find(rfc_ch_exts(f), EXT_QUIC_TRANSPORT_PARAMETERS) is Some,
        spec_find(rfc_ch_exts(f), EXT_SUPPORTED_VERSIONS) is Some,
        spec_find(rfc_ch_exts(f), EXT_KEY_SHARE) is Some,
        spec_find(rfc_ch_exts(f), EXT_ALPN) is Some,
        f.legacy_session_id.len() <= 32,
        f.cipher_suites.contains(TLS_AES_128_GCM_SHA256),
    ensures
        rfc_flight_refused(cfg, tp, w, t0, f, e),
{
    hide(send_cfg_ok);
    hide(rfc_ch_exts);
    hide(spec_find);
    hide(spec_sha256);
    hide(spec_p256_public_key);
    hide(spec_p256_ecdh);
    hide(spec_cv_signature);
    hide(spec_server_hello_bytes);
    hide(spec_encrypted_extensions_bytes);
    hide(spec_certificate_bytes);
    hide(spec_certificate_verify_bytes);
    hide(spec_finished_bytes);
    hide(chain_wf);
    hide(rfc_flight_chain);
    hide(rfc_ch_sig_algs);
    hide(rfc_p256_offer);
    hide(rfc_flight_unsigned);
    reveal(spec_flight);
    reveal(rfc_flight_refused);
    lemma_chain_facts(cfg, tp, f, chain as int);
    let c = cfg[chain as int];
    let peer = ch.key_shares.unwrap()[share as int].key_exchange;
    let d = w.draw.subrange(32, 64);
    if w.draw.subrange(0, 32) != HRR_RANDOM@ && spec_p256_public_key(d) is Some && spec_p256_ecdh(d, peer) is Some {
        lemma_unsigned(c, tp, t0, f, w);
    }
    assert(rfc_flight_chain(cfg, f, chain as int) && rfc_p256_offer(f, peer));
}

proof fn lemma_body_lens(tp: Seq<u8>, der: Seq<Seq<u8>>, scheme: u16, sig: Seq<u8>, base: Seq<u8>, t: Seq<u8>)
    requires
        tp.len() <= 1024,
        cert_chain_ok(der),
        sig.len() <= 0xffff,
    ensures
        spec_vec_bytes(
            0xffff,
            spec_ext_bytes(EXT_ALPN, spec_vec_bytes(0xffff, spec_vec_bytes(255, H3_ALPN@))) + spec_ext_bytes(
                EXT_QUIC_TRANSPORT_PARAMETERS,
                tp,
            ),
        ).len() <= 0xff_ffff,
        (spec_vec_bytes(255, seq![]) + spec_vec_bytes(0xff_ffff, spec_cert_entries_bytes(der))).len() <= 0xff_ffff,
        (spec_be_bytes(scheme as nat, 2) + spec_vec_bytes(0xffff, sig)).len() <= 0xff_ffff,
        spec_verify_data(base, t).len() == 32,
{
    hide(spec_cert_entries_bytes);
    let n = spec_vec_bytes(255, H3_ALPN@);
    let a = spec_vec_bytes(0xffff, n);
    crate::server_msgs::lemma_vec_len(255, H3_ALPN@);
    crate::server_msgs::lemma_vec_len(0xffff, n);
    crate::server_msgs::lemma_ext_len(EXT_ALPN, a);
    crate::server_msgs::lemma_ext_len(EXT_QUIC_TRANSPORT_PARAMETERS, tp);
    crate::server_msgs::lemma_vec_len(0xffff, spec_ext_bytes(EXT_ALPN, a) + spec_ext_bytes(EXT_QUIC_TRANSPORT_PARAMETERS, tp));
    crate::server_msgs::lemma_vec_len(255, seq![]);
    crate::server_msgs::lemma_vec_len(0xff_ffff, spec_cert_entries_bytes(der));
    crate::server_msgs::lemma_vec_len(0xffff, sig);
    assert(spec_be_bytes(scheme as nat, 2).len() == 2);
    lemma_verify_data_len(base, t);
}

proof fn lemma_verify_data_len(base: Seq<u8>, t: Seq<u8>)
    ensures
        spec_verify_data(base, t).len() == 32,
{
    assert forall|m: Seq<u8>| (#[trigger] spec_sha256(m)).len() == 32 by {
        lemma_spec_sha256_len(m);
    }
}

// =============================================================================
// The invariant
// =============================================================================

/// A HelloRetryRequest answered the ClientHello of the first `n` bytes received at Initial.
pub open spec fn wire_retried(cfg: Seq<SpecCertChain>, s: SpecServerHs, w: SpecHsWire, n: nat) -> bool {
    let m1 = w.rx_i.take(n as int);
    let b1 = m1.skip(4);
    &&& rfc_next_message(w.rx_i, HT_CLIENT_HELLO) == Ok::<Option<nat>, u64>(Some(n))
    &&& n <= w.rx_i.len()
    &&& s.initial == w.rx_i.skip(n as int)
    &&& rfc_client_hello(b1) is Ok
    &&& s.ch1 == Some(rfc_client_hello(b1)->Ok_0)
    &&& s.ch1_exts == spec_ch_exts(b1)
    &&& rfc_negotiate(rfc_client_hello(b1)->Ok_0, cfg, false) == Ok::<Choice, u64>(Choice::Retry)
    &&& s.transcript == spec_message_hash(m1) + w.tx_i
    &&& rfc_hello_retry(w.tx_i, rfc_ch_fields(b1)->Some_0)
}

/// The first `used` bytes received at Initial were accepted and answered by a flight that asks for the Finished `vd`.
#[verifier::opaque]
pub open spec fn wire_answered(cfg: Seq<SpecCertChain>, tp: Seq<u8>, w: SpecHsWire, vd: Seq<u8>, used: nat) -> bool {
    &&& w.tx_h.len() > 0
    &&& used <= w.end_i <= w.rx_i.len()
    &&& !w.bad
    &&& w.tx_1.len() == 0
    &&& rfc_next_message(w.rx_i, HT_CLIENT_HELLO) matches Ok(Some(n)) && {
        let m1 = w.rx_i.take(n as int);
        let f1 = rfc_ch_fields(m1.skip(4))->Some_0;
        &&& n <= used
        &&& forall|e: u64| !rfc_hello_refused(cfg, m1.skip(4), false, e)
        &&& if rfc_needs_retry(f1) {
            let rest = w.rx_i.skip(n as int);
            rfc_next_message(rest, HT_CLIENT_HELLO) matches Ok(Some(n2)) && {
                let m2 = rest.take(n2 as int);
                let f2 = rfc_ch_fields(m2.skip(4))->Some_0;
                &&& used == n + n2
                &&& !(rfc_ch_fields(m2.skip(4)) matches Some(f2) && rfc_second_hello_changed(f1, f2))
                &&& forall|e: u64| !rfc_hello_refused(cfg, m2.skip(4), true, e)
                &&& exists|retry: Seq<u8>, hello: Seq<u8>| #[trigger]
                    (retry + hello) == w.tx_i && rfc_hello_retry(retry, f1) && rfc_flight_sent(
                        cfg,
                        tp,
                        w,
                        hello,
                        spec_message_hash(m1) + retry + m2,
                        f2,
                        vd,
                    )
            }
        } else {
            used == n && rfc_flight_sent(cfg, tp, w, w.tx_i, m1, f1, vd)
        }
    }
}

/// The client's Finished is in the first `end` bytes received at Handshake, and is `vd`.
pub open spec fn wire_finished(rx: Seq<u8>, vd: Seq<u8>, end: nat) -> bool {
    rfc_next_message(rx, HT_FINISHED) matches Ok(Some(n)) && rx.subrange(4, n as int) == vd && vd.len() == 32 && n <= end
        <= rx.len()
}

/// The machine's state against the wire, between two messages of one call.
pub open spec fn wire_mid(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, w: SpecHsWire) -> bool {
    &&& w.rx_1.len() == 0
    &&& w.tx_1.len() == 0
    &&& !w.bad
    &&& match s.phase {
        SpecPhase::Start => {
            &&& w.out is Open
            &&& rfc_no_flight(w)
            &&& w.tx_i.len() == 0
            &&& w.rx_i == s.initial
            &&& w.rx_h.len() == 0
            &&& s.handshake.len() == 0
        },
        SpecPhase::HrrSent => {
            &&& w.out is Open
            &&& rfc_no_flight(w)
            &&& w.rx_h.len() == 0
            &&& s.handshake.len() == 0
            &&& exists|n: nat| #[trigger] wire_retried(cfg, s, w, n)
        },
        SpecPhase::WaitFinished => {
            &&& w.out is Open
            &&& w.rx_h == s.handshake
            &&& w.end_i == w.rx_i.len()
            &&& w.ap is Some
            &&& w.hs is Some
            &&& s.initial.len() + rfc_hellos_len(w.rx_i) == w.rx_i.len()
            &&& exists|used: nat| #[trigger] wire_answered(cfg, tp, w, s.client_vd, used)
        },
        SpecPhase::Complete => {
            &&& w.out is Done
            &&& w.end_i == w.rx_i.len()
            &&& w.end_h == w.rx_h.len()
            &&& w.hs is Some
            &&& s.initial.len() + rfc_hellos_len(w.rx_i) == w.rx_i.len()
            &&& rfc_next_message(w.rx_h, HT_FINISHED) matches Ok(Some(n)) && s.handshake.len() + n == w.rx_h.len()
            &&& exists|vd: Seq<u8>, used: nat| #[trigger]
                wire_answered(cfg, tp, w, vd, used) && wire_finished(w.rx_h, vd, w.end_h)
        },
        SpecPhase::Failed => false,
    }
}

/// The message awaited has not wholly come.
pub open spec fn wire_waits(s: SpecServerHs) -> bool {
    spec_expected(s.phase) matches Some((l, ty)) ==> rfc_next_message(spec_reader(s, l), ty) == Ok::<Option<nat>, u64>(
        None,
    )
}

/// The invariant between calls.
pub open spec fn wire_inv(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, w: SpecHsWire) -> bool {
    if s.phase is Failed {
        w.out == SpecHsOut::Alert(s.err) && rfc8446_server(cfg, tp, w)
    } else {
        wire_mid(cfg, tp, s, w) && wire_waits(s)
    }
}

/// `wa` is `w` ended by the alert `e` before any flight; a HelloRetryRequest of the same call may not have been sent.
pub open spec fn wire_ended(w: SpecHsWire, wa: SpecHsWire, e: u64) -> bool {
    &&& wa.rx_i == w.rx_i
    &&& wa.rx_h == w.rx_h
    &&& wa.rx_1 == w.rx_1
    &&& wa.draw == w.draw
    &&& wa.tx_1 == w.tx_1
    &&& wa.bad == w.bad
    &&& wa.out == SpecHsOut::Alert(e)
    &&& rfc_no_flight(wa)
    &&& wa.tx_i == w.tx_i || wa.tx_i.len() == 0
}

/// Two records that show the same answer.
pub open spec fn same_sent(w: SpecHsWire, v: SpecHsWire) -> bool {
    &&& v.tx_i == w.tx_i
    &&& v.tx_h == w.tx_h
    &&& v.hs == w.hs
    &&& v.ap == w.ap
    &&& v.peer_tp == w.peer_tp
    &&& v.draw == w.draw
    &&& v.end_i == w.end_i
    &&& v.tx_1 == w.tx_1
    &&& v.bad == w.bad
}

/// `rfc_flight` reads of the record only what `same_sent` keeps.
#[verifier::spinoff_prover]
proof fn lemma_flight_same(
    c: SpecCertChain,
    tp: Seq<u8>,
    w: SpecHsWire,
    v: SpecHsWire,
    hello: Seq<u8>,
    t0: Seq<u8>,
    f: SpecChFields,
    peer: Seq<u8>,
    m: SpecHsMsgs,
    vd: Seq<u8>,
)
    requires
        same_sent(w, v),
        rfc_flight(c, tp, w, hello, t0, f, peer, m, vd),
    ensures
        rfc_flight(c, tp, v, hello, t0, f, peer, m, vd),
{
    hide(rfc_server_hello_msg);
    hide(rfc_handshake_msgs);
    hide(rfc_ee_content);
    hide(rfc_cert_content);
    hide(rfc_cv_content);
    hide(rfc_hs_secrets);
    hide(rfc_ap_secrets);
    hide(spec_p256_public_key);
    hide(spec_p256_ecdh);
    hide(spec_handshake_secret);
    hide(spec_verify_data);
    hide(spec_find);
}

proof fn lemma_flight_sent_same(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    w: SpecHsWire,
    v: SpecHsWire,
    hello: Seq<u8>,
    t0: Seq<u8>,
    f: SpecChFields,
    vd: Seq<u8>,
)
    requires
        rfc_flight_sent(cfg, tp, w, hello, t0, f, vd),
        same_sent(w, v),
    ensures
        rfc_flight_sent(cfg, tp, v, hello, t0, f, vd),
{
    hide(rfc_flight_chain);
    hide(rfc_p256_offer);
    hide(rfc_flight);
    reveal(rfc_flight_sent);
    let (i, peer, m) = choose|i: int, peer: Seq<u8>, m: SpecHsMsgs| #[trigger]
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
        );
    lemma_flight_same(cfg[i], tp, w, v, hello, t0, f, peer, m, vd);
}

/// More bytes at Initial change nothing of the answer.
proof fn lemma_answered_more(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    w: SpecHsWire,
    v: SpecHsWire,
    vd: Seq<u8>,
    used: nat,
    data: Seq<u8>,
)
    requires
        wire_answered(cfg, tp, w, vd, used),
        same_sent(w, v),
        v.rx_i == w.rx_i + data,
    ensures
        wire_answered(cfg, tp, v, vd, used),
{
    hide(rfc_hello_refused);
    hide(rfc_needs_retry);
    hide(rfc_ch_fields);
    hide(rfc_second_hello_changed);
    hide(rfc_hello_retry);
    hide(spec_message_hash);
    reveal(wire_answered);
    theorem_next_message_extend(w.rx_i, data, HT_CLIENT_HELLO);
    let n = rfc_next_message(w.rx_i, HT_CLIENT_HELLO)->Ok_0->Some_0;
    let m1 = w.rx_i.take(n as int);
    let f1 = rfc_ch_fields(m1.skip(4))->Some_0;
    assert(v.rx_i.take(n as int) =~= m1);
    if rfc_needs_retry(f1) {
        let rest = w.rx_i.skip(n as int);
        assert(v.rx_i.skip(n as int) =~= rest + data);
        theorem_next_message_extend(rest, data, HT_CLIENT_HELLO);
        let n2 = rfc_next_message(rest, HT_CLIENT_HELLO)->Ok_0->Some_0;
        let m2 = rest.take(n2 as int);
        assert((rest + data).take(n2 as int) =~= m2);
        let f2 = rfc_ch_fields(m2.skip(4))->Some_0;
        let (retry, hello) = choose|retry: Seq<u8>, hello: Seq<u8>| #[trigger]
            (retry + hello) == w.tx_i && rfc_hello_retry(retry, f1) && rfc_flight_sent(
                cfg,
                tp,
                w,
                hello,
                spec_message_hash(m1) + retry + m2,
                f2,
                vd,
            );
        lemma_flight_sent_same(cfg, tp, w, v, hello, spec_message_hash(m1) + retry + m2, f2, vd);
        assert(retry + hello == v.tx_i);
    } else {
        lemma_flight_sent_same(cfg, tp, w, v, w.tx_i, m1, f1, vd);
    }
}

/// `lemma_answered_rfc` for a first ClientHello answered outright.
#[verifier::spinoff_prover]
proof fn lemma_answered_first(cfg: Seq<SpecCertChain>, tp: Seq<u8>, w: SpecHsWire, vd: Seq<u8>, used: nat)
    requires
        wire_answered(cfg, tp, w, vd, used),
        rfc_client_finished(w, vd),
        !rfc_needs_retry(rfc_ch_fields(w.rx_i.take(rfc_next_message(w.rx_i, HT_CLIENT_HELLO)->Ok_0->Some_0 as int).skip(4))->Some_0),
    ensures
        rfc8446_server(cfg, tp, w),
{
    hide(rfc_next_message);
    hide(rfc_hello_refused);
    hide(rfc_needs_retry);
    hide(rfc_ch_fields);
    hide(rfc_second_hello_changed);
    hide(rfc_hello_retry);
    hide(rfc_client_finished);
    hide(rfc_awaits_hello);
    hide(rfc_no_flight);
    hide(spec_message_hash);
    reveal(wire_answered);
    reveal(rfc8446_server);
}

/// `lemma_answered_rfc` for a second ClientHello.
#[verifier::spinoff_prover]
proof fn lemma_answered_second(cfg: Seq<SpecCertChain>, tp: Seq<u8>, w: SpecHsWire, vd: Seq<u8>, used: nat)
    requires
        wire_answered(cfg, tp, w, vd, used),
        rfc_client_finished(w, vd),
        rfc_needs_retry(rfc_ch_fields(w.rx_i.take(rfc_next_message(w.rx_i, HT_CLIENT_HELLO)->Ok_0->Some_0 as int).skip(4))->Some_0),
    ensures
        rfc8446_server(cfg, tp, w),
{
    hide(rfc_next_message);
    hide(rfc_hello_refused);
    hide(rfc_needs_retry);
    hide(rfc_ch_fields);
    hide(rfc_second_hello_changed);
    hide(rfc_hello_retry);
    hide(rfc_client_finished);
    hide(rfc_awaits_hello);
    hide(rfc_no_flight);
    hide(spec_message_hash);
    reveal(wire_answered);
    reveal(rfc8446_server);
}

/// An answered handshake whose Finished part holds is RFC 8446's.
proof fn lemma_answered_rfc(cfg: Seq<SpecCertChain>, tp: Seq<u8>, w: SpecHsWire, vd: Seq<u8>, used: nat)
    requires
        wire_answered(cfg, tp, w, vd, used),
        rfc_client_finished(w, vd),
    ensures
        rfc8446_server(cfg, tp, w),
{
    let n = rfc_next_message(w.rx_i, HT_CLIENT_HELLO)->Ok_0->Some_0;
    if rfc_needs_retry(rfc_ch_fields(w.rx_i.take(n as int).skip(4))->Some_0) {
        lemma_answered_second(cfg, tp, w, vd, used);
    } else {
        lemma_answered_first(cfg, tp, w, vd, used);
    }
}

// =============================================================================
// One message
// =============================================================================

/// The first ClientHello is not answered.
#[verifier::spinoff_prover]
proof fn lemma_first_refused(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    w: SpecHsWire,
    wa: SpecHsWire,
    n: nat,
    e: u64,
)
    requires
        s.phase is Start,
        send_cfg_ok(cfg, tp),
        w.draw.len() == TLS_RAND_LEN,
        rfc_next_message(w.rx_i, HT_CLIENT_HELLO) == Ok::<Option<nat>, u64>(Some(n)),
        spec_step(cfg, tp, s, w.rx_i.take(n as int), w.draw) == Err::<(SpecServerHs, Seq<SpecTlsEvent>), u64>(e),
        wire_ended(w, wa, e),
        w.tx_i.len() == 0,
        w.tx_1.len() == 0,
        !w.bad,
    ensures
        rfc8446_server(cfg, tp, wa),
{
    hide(rfc_client_hello);
    hide(rfc_negotiate);
    hide(rfc_hello_refused);
    hide(rfc_needs_retry);
    hide(rfc_ch_fields);
    hide(spec_find);
    hide(rfc_flight_chain);
    hide(rfc_p256_offer);
    hide(spec_hello_retry_request_bytes);
    hide(spec_message_hash);
    reveal(rfc8446_server);
    let m = w.rx_i.take(n as int);
    let b = m.skip(4);
    lemma_hello_exact(cfg, b, false);
    if let Ok(ch) = rfc_client_hello(b) {
        if let Ok(c) = rfc_negotiate(ch, cfg, false) {
            lemma_shares_len(b, ch);
            lemma_choice_exact(cfg, b, ch, false);
            if let Choice::Proceed { chain, scheme, share } = c {
                lemma_asked(b, ch, cfg, false);
                lemma_hello_tp(b, ch);
                lemma_flight_refused(
                    cfg,
                    tp,
                    m,
                    ch,
                    chain as nat,
                    scheme,
                    share as nat,
                    rfc_ch_fields(b)->Some_0,
                    wa,
                    e,
                );
            }
        }
    }
}

/// The first ClientHello gets a HelloRetryRequest.
#[verifier::spinoff_prover]
proof fn lemma_first_retry(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    s2: SpecServerHs,
    w: SpecHsWire,
    n: nat,
    evs: Seq<SpecTlsEvent>,
)
    requires
        s.phase is Start,
        send_cfg_ok(cfg, tp),
        rfc_next_message(w.rx_i, HT_CLIENT_HELLO) == Ok::<Option<nat>, u64>(Some(n)),
        s.initial == w.rx_i.skip(n as int),
        s.handshake.len() == 0,
        spec_step(cfg, tp, s, w.rx_i.take(n as int), w.draw) == Ok::<(SpecServerHs, Seq<SpecTlsEvent>), u64>((s2, evs)),
        s2.phase is HrrSent,
        w.out is Open,
        rfc_no_flight(w),
        w.tx_i.len() == 0,
        w.rx_h.len() == 0,
        w.rx_1.len() == 0,
        w.tx_1.len() == 0,
        !w.bad,
    ensures
        wire_mid(cfg, tp, s2, wire_events(w, evs)),
        wire_events(w, evs) == (SpecHsWire { tx_i: wire_events(w, evs).tx_i, ..w }),
{
    hide(rfc_client_hello);
    hide(rfc_negotiate);
    hide(rfc_ch_fields);
    hide(spec_find);
    hide(rfc_hello_retry);
    hide(spec_hello_retry_request_bytes);
    hide(spec_message_hash);
    let m = w.rx_i.take(n as int);
    let b = m.skip(4);
    let ch = rfc_client_hello(b)->Ok_0;
    let f = rfc_ch_fields(b)->Some_0;
    lemma_asked(b, ch, cfg, false);
    lemma_hello_tp(b, ch);
    lemma_retry_msg(f);
    let hrr = spec_hello_retry_request_bytes(ch.legacy_session_id, SECP256R1);
    assert(evs =~= seq![SpecTlsEvent::Send { level: Level::Initial, data: hrr }]);
    assert(evs.drop_last() =~= Seq::<SpecTlsEvent>::empty());
    reveal_with_fuel(wire_events, 2);
    let w2 = wire_events(w, evs);
    assert(w2.tx_i =~= hrr);
    assert(wire_retried(cfg, s2, w2, n));
}

/// The first ClientHello gets the flight.
#[verifier::spinoff_prover]
proof fn lemma_first_flight(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    s2: SpecServerHs,
    w: SpecHsWire,
    n: nat,
    evs: Seq<SpecTlsEvent>,
)
    requires
        s.phase is Start,
        send_cfg_ok(cfg, tp),
        w.draw.len() == TLS_RAND_LEN,
        rfc_next_message(w.rx_i, HT_CLIENT_HELLO) == Ok::<Option<nat>, u64>(Some(n)),
        n <= w.rx_i.len(),
        s.initial == w.rx_i.skip(n as int),
        s.handshake.len() == 0,
        spec_step(cfg, tp, s, w.rx_i.take(n as int), w.draw) == Ok::<(SpecServerHs, Seq<SpecTlsEvent>), u64>((s2, evs)),
        s2.phase is WaitFinished,
        w.out is Open,
        rfc_no_flight(w),
        w.tx_i.len() == 0,
        w.rx_h.len() == 0,
        w.rx_1.len() == 0,
        w.tx_1.len() == 0,
        !w.bad,
    ensures
        wire_mid(cfg, tp, s2, wire_events(w, evs)),
{
    hide(rfc_client_hello);
    hide(rfc_negotiate);
    hide(rfc_hello_refused);
    hide(rfc_needs_retry);
    hide(rfc_ch_fields);
    hide(rfc_flight_chain);
    hide(rfc_p256_offer);
    hide(spec_find);
    hide(wire_events);
    hide(spec_hello_retry_request_bytes);
    hide(spec_message_hash);
    let m = w.rx_i.take(n as int);
    let b = m.skip(4);
    let ch = rfc_client_hello(b)->Ok_0;
    let f = rfc_ch_fields(b)->Some_0;
    let w2 = wire_events(w, evs);
    lemma_hello_exact(cfg, b, false);
    lemma_shares_len(b, ch);
    lemma_choice_exact(cfg, b, ch, false);
    lemma_asked(b, ch, cfg, false);
    lemma_hello_tp(b, ch);
    if let Ok(Choice::Proceed { chain, scheme, share }) = rfc_negotiate(ch, cfg, false) {
        lemma_flight_rfc(cfg, tp, m, ch, chain as nat, scheme, share as nat, w.draw, f, w);
        let hello = choose|hello: Seq<u8>| #[trigger]
            (w.tx_i + hello) == w2.tx_i && rfc_flight_sent(cfg, tp, w2, hello, m, f, s2.client_vd);
        assert(w.tx_i + hello =~= hello);
        lemma_sent_nonempty(cfg, tp, w2, hello, m, f, s2.client_vd);
        reveal(wire_answered);
        assert(wire_answered(cfg, tp, w2, s2.client_vd, n));
        assert(w2.rx_h =~= s2.handshake);
    }
}

proof fn lemma_sent_nonempty(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    w: SpecHsWire,
    hello: Seq<u8>,
    t0: Seq<u8>,
    f: SpecChFields,
    vd: Seq<u8>,
)
    requires
        rfc_flight_sent(cfg, tp, w, hello, t0, f, vd),
    ensures
        w.tx_h.len() > 0,
        w.ap is Some,
        w.hs is Some,
{
    reveal(rfc_flight_sent);
}

/// The statement from its part after the HelloRetryRequest.
#[verifier::spinoff_prover]
proof fn lemma_retried_intro(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, w: SpecHsWire, v: SpecHsWire, n: nat)
    requires
        wire_retried(cfg, s, w, n),
        send_cfg_ok(cfg, tp),
        v.rx_i == w.rx_i,
        v.tx_1.len() == 0,
        !v.bad,
        ({
            let m1 = w.rx_i.take(n as int);
            rfc_after_retry(cfg, tp, v, m1, rfc_ch_fields(m1.skip(4))->Some_0, s.initial)
        }),
    ensures
        rfc8446_server(cfg, tp, v),
{
    hide(rfc_client_hello);
    hide(rfc_negotiate);
    hide(rfc_hello_refused);
    hide(rfc_needs_retry);
    hide(rfc_ch_fields);
    hide(rfc_hello_retry);
    hide(rfc_after_retry);
    hide(rfc_next_message);
    hide(spec_ch_exts);
    hide(spec_message_hash);
    reveal(rfc8446_server);
    let b1 = w.rx_i.take(n as int).skip(4);
    let c1 = rfc_client_hello(b1)->Ok_0;
    lemma_hello_exact(cfg, b1, false);
    lemma_shares_len(b1, c1);
    lemma_choice_exact(cfg, b1, c1, false);
}

/// Why a second ClientHello `m2` whose step ends in `e` is refused, as `rfc_after_retry` asks it.
pub open spec fn second_refusal(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    t0: Seq<u8>,
    b1: Seq<u8>,
    b2: Seq<u8>,
    w: SpecHsWire,
    e: u64,
) -> bool {
    let f1 = rfc_ch_fields(b1)->Some_0;
    let changed = rfc_ch_fields(b2) matches Some(f2) && rfc_second_hello_changed(f1, f2);
    if changed || exists|e2: u64| rfc_hello_refused(cfg, b2, true, e2) {
        rfc_hello_refused(cfg, b2, true, e) || (changed && e == ALERT_ILLEGAL_PARAMETER)
    } else {
        rfc_ch_fields(b2) is Some && rfc_flight_refused(cfg, tp, w, t0, rfc_ch_fields(b2)->Some_0, e)
    }
}

/// The step on a second ClientHello ends in `e` only for a reason RFC 8446 gives.
#[verifier::spinoff_prover]
proof fn lemma_second_why(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s1: SpecServerHs,
    b1: Seq<u8>,
    m2: Seq<u8>,
    w: SpecHsWire,
    e: u64,
)
    requires
        s1.phase is HrrSent,
        send_cfg_ok(cfg, tp),
        w.draw.len() == TLS_RAND_LEN,
        rfc_client_hello(b1) is Ok,
        s1.ch1 == Some(rfc_client_hello(b1)->Ok_0),
        s1.ch1_exts == spec_ch_exts(b1),
        spec_step(cfg, tp, s1, m2, w.draw) == Err::<(SpecServerHs, Seq<SpecTlsEvent>), u64>(e),
    ensures
        second_refusal(cfg, tp, s1.transcript + m2, b1, m2.skip(4), w, e),
{
    hide(rfc_client_hello);
    hide(rfc_negotiate);
    hide(rfc_hello_refused);
    hide(rfc_ch_fields);
    hide(spec_find);
    hide(rfc_flight_chain);
    hide(rfc_p256_offer);
    hide(rfc_second_hello_changed);
    hide(spec_hello_retry_request_bytes);
    hide(spec_ch2_same);
    hide(spec_ch_exts);
    let c1 = rfc_client_hello(b1)->Ok_0;
    let b2 = m2.skip(4);
    lemma_hello_exact(cfg, b2, true);
    if let Ok(ch) = rfc_client_hello(b2) {
        lemma_changed_exact(b1, c1, b2, ch);
        theorem_no_second_hrr(ch, cfg);
        if let Ok(c) = rfc_negotiate(ch, cfg, true) {
            lemma_shares_len(b2, ch);
            lemma_choice_exact(cfg, b2, ch, true);
            if let Choice::Proceed { chain, scheme, share } = c {
                if spec_ch2_same(c1, spec_ch_exts(b1), ch, spec_ch_exts(b2)) {
                    lemma_asked(b2, ch, cfg, true);
                    lemma_hello_tp(b2, ch);
                    lemma_flight_refused(
                        cfg,
                        tp,
                        s1.transcript + m2,
                        ch,
                        chain as nat,
                        scheme,
                        share as nat,
                        rfc_ch_fields(b2)->Some_0,
                        w,
                        e,
                    );
                }
            }
        }
    }
}

/// The second ClientHello's framing or content is refused.
#[verifier::spinoff_prover]
proof fn lemma_second_refused(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    s1: SpecServerHs,
    w: SpecHsWire,
    wa: SpecHsWire,
    n1: nat,
    e: u64,
)
    requires
        s.phase is HrrSent,
        send_cfg_ok(cfg, tp),
        w.draw.len() == TLS_RAND_LEN,
        w.tx_1.len() == 0,
        !w.bad,
        wire_retried(cfg, s, w, n1),
        s1 == (SpecServerHs { initial: s1.initial, ..s }),
        match rfc_next_message(s.initial, HT_CLIENT_HELLO) {
            Err(e1) => e1 == e,
            Ok(None) => false,
            Ok(Some(n)) => spec_step(cfg, tp, s1, s.initial.take(n as int), w.draw) == Err::<
                (SpecServerHs, Seq<SpecTlsEvent>),
                u64,
            >(e),
        },
        wire_ended(w, wa, e),
    ensures
        rfc8446_server(cfg, tp, wa),
{
    hide(rfc_next_message);
    hide(rfc_client_hello);
    hide(rfc_negotiate);
    hide(rfc_hello_refused);
    hide(rfc_ch_fields);
    hide(rfc_second_hello_changed);
    hide(rfc_hello_retry);
    hide(rfc_answered);
    hide(spec_ch_exts);
    hide(spec_message_hash);
    hide(spec_step);
    let b1 = w.rx_i.take(n1 as int).skip(4);
    if let Ok(Some(n)) = rfc_next_message(s.initial, HT_CLIENT_HELLO) {
        lemma_second_why(cfg, tp, s1, b1, s.initial.take(n as int), wa, e);
    }
    lemma_retried_intro(cfg, tp, s, w, wa, n1);
}

/// The second ClientHello gets the flight.
#[verifier::spinoff_prover]
proof fn lemma_second_flight(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    s1: SpecServerHs,
    s2: SpecServerHs,
    w: SpecHsWire,
    n1: nat,
    n: nat,
    evs: Seq<SpecTlsEvent>,
)
    requires
        s.phase is HrrSent,
        send_cfg_ok(cfg, tp),
        w.draw.len() == TLS_RAND_LEN,
        wire_retried(cfg, s, w, n1),
        s1 == (SpecServerHs { initial: s1.initial, ..s }),
        s1.initial == s.initial.skip(n as int),
        s.handshake.len() == 0,
        rfc_next_message(s.initial, HT_CLIENT_HELLO) == Ok::<Option<nat>, u64>(Some(n)),
        n <= s.initial.len(),
        spec_step(cfg, tp, s1, s.initial.take(n as int), w.draw) == Ok::<(SpecServerHs, Seq<SpecTlsEvent>), u64>(
            (s2, evs),
        ),
        w.out is Open,
        rfc_no_flight(w),
        w.rx_h.len() == 0,
        w.rx_1.len() == 0,
        w.tx_1.len() == 0,
        !w.bad,
    ensures
        s2.phase is WaitFinished,
        wire_mid(cfg, tp, s2, wire_events(w, evs)),
{
    hide(rfc_client_hello);
    hide(rfc_negotiate);
    hide(rfc_hello_refused);
    hide(rfc_needs_retry);
    hide(rfc_ch_fields);
    hide(rfc_flight_chain);
    hide(rfc_p256_offer);
    hide(rfc_second_hello_changed);
    hide(rfc_hello_retry);
    hide(spec_ch2_same);
    hide(spec_ch_exts);
    hide(spec_message_hash);
    hide(spec_find);
    hide(wire_events);
    let m1 = w.rx_i.take(n1 as int);
    let b1 = m1.skip(4);
    let c1 = rfc_client_hello(b1)->Ok_0;
    lemma_hello_exact(cfg, b1, false);
    lemma_shares_len(b1, c1);
    lemma_choice_exact(cfg, b1, c1, false);
    let m2 = s.initial.take(n as int);
    let b2 = m2.skip(4);
    let ch = rfc_client_hello(b2)->Ok_0;
    let f2 = rfc_ch_fields(b2)->Some_0;
    let w2 = wire_events(w, evs);
    lemma_hello_exact(cfg, b2, true);
    lemma_changed_exact(b1, c1, b2, ch);
    theorem_no_second_hrr(ch, cfg);
    lemma_shares_len(b2, ch);
    lemma_choice_exact(cfg, b2, ch, true);
    lemma_asked(b2, ch, cfg, true);
    lemma_hello_tp(b2, ch);
    if let Ok(Choice::Proceed { chain, scheme, share }) = rfc_negotiate(ch, cfg, true) {
        let t0 = spec_message_hash(m1) + w.tx_i + m2;
        lemma_flight_rfc(cfg, tp, t0, ch, chain as nat, scheme, share as nat, w.draw, f2, w);
        let hello = choose|hello: Seq<u8>| #[trigger]
            (w.tx_i + hello) == w2.tx_i && rfc_flight_sent(cfg, tp, w2, hello, t0, f2, s2.client_vd);
        lemma_sent_nonempty(cfg, tp, w2, hello, t0, f2, s2.client_vd);
        reveal(wire_answered);
        assert(wire_answered(cfg, tp, w2, s2.client_vd, n1 + n));
        assert(w2.rx_h =~= s2.handshake);
    }
}

/// The client's Finished, right or wrong.
#[verifier::spinoff_prover]
proof fn lemma_finished(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    s1: SpecServerHs,
    w: SpecHsWire,
)
    requires
        s.phase is WaitFinished,
        wire_mid(cfg, tp, s, w),
        s1 == (SpecServerHs { handshake: s1.handshake, ..s }),
        rfc_next_message(s.handshake, HT_FINISHED) matches Ok(Some(n)) ==> s1.handshake == s.handshake.skip(n as int),
    ensures
        match rfc_next_message(s.handshake, HT_FINISHED) {
            Err(e) => rfc8446_server(cfg, tp, SpecHsWire { out: SpecHsOut::Alert(e), ..w }),
            Ok(None) => true,
            Ok(Some(n)) => match spec_step(cfg, tp, s1, s.handshake.take(n as int), w.draw) {
                Err(e) => rfc8446_server(cfg, tp, SpecHsWire { out: SpecHsOut::Alert(e), ..w }),
                Ok((s2, evs)) => s2.phase is Complete && wire_mid(cfg, tp, s2, wire_events(w, evs)),
            },
        },
{
    let vd = s.client_vd;
    let used = choose|used: nat| #[trigger] wire_answered(cfg, tp, w, vd, used);
    let none = Seq::<u8>::empty();
    assert(w.rx_i + none =~= w.rx_i);
    match rfc_next_message(s.handshake, HT_FINISHED) {
        Err(e) => {
            let wa = SpecHsWire { out: SpecHsOut::Alert(e), ..w };
            lemma_answered_more(cfg, tp, w, wa, vd, used, none);
            lemma_answered_rfc(cfg, tp, wa, vd, used);
        },
        Ok(None) => {},
        Ok(Some(n)) => {
            let m = s.handshake.take(n as int);
            assert(m.skip(4) =~= w.rx_h.subrange(4, n as int));
            match spec_step(cfg, tp, s1, m, w.draw) {
                Err(e) => {
                    let wa = SpecHsWire { out: SpecHsOut::Alert(e), ..w };
                    lemma_answered_more(cfg, tp, w, wa, vd, used, none);
                    lemma_answered_rfc(cfg, tp, wa, vd, used);
                },
                Ok((s2, evs)) => {
                    assert(evs =~= seq![SpecTlsEvent::Complete]);
                    assert(evs.drop_last() =~= Seq::<SpecTlsEvent>::empty());
                    reveal_with_fuel(wire_events, 2);
                    let w2 = wire_events(w, evs);
                    lemma_answered_more(cfg, tp, w, w2, vd, used, none);
                },
            }
        },
    }
}

// =============================================================================
// One call
// =============================================================================

proof fn lemma_wire_events_add(w: SpecHsWire, a: Seq<SpecTlsEvent>, b: Seq<SpecTlsEvent>)
    ensures
        wire_events(w, a + b) == wire_events(wire_events(w, a), b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_wire_events_add(w, a, b.drop_last());
    }
}

/// The invariant gives the statement.
#[verifier::spinoff_prover]
pub proof fn lemma_wire_rfc(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, w: SpecHsWire)
    requires
        wire_inv(cfg, tp, s, w),
        send_cfg_ok(cfg, tp),
    ensures
        rfc8446_server(cfg, tp, w),
{
    hide(rfc_client_hello);
    hide(rfc_negotiate);
    hide(rfc_hello_refused);
    hide(rfc_needs_retry);
    hide(rfc_ch_fields);
    hide(rfc_hello_retry);
    hide(spec_ch_exts);
    hide(spec_message_hash);
    match s.phase {
        SpecPhase::Start => {
            reveal(rfc8446_server);
        },
        SpecPhase::HrrSent => {
            let n = choose|n: nat| #[trigger] wire_retried(cfg, s, w, n);
            lemma_retried_rfc(cfg, tp, s, w, w, n);
        },
        SpecPhase::WaitFinished => {
            let used = choose|used: nat| #[trigger] wire_answered(cfg, tp, w, s.client_vd, used);
            lemma_answered_rfc(cfg, tp, w, s.client_vd, used);
        },
        SpecPhase::Complete => {
            let (vd, used) = choose|vd: Seq<u8>, used: nat| #[trigger]
                wire_answered(cfg, tp, w, vd, used) && wire_finished(w.rx_h, vd, w.end_h);
            lemma_answered_rfc(cfg, tp, w, vd, used);
        },
        SpecPhase::Failed => {},
    }
}

/// While the second ClientHello is awaited, `v` being `w` or `w` ended by bytes at another level.
#[verifier::spinoff_prover]
proof fn lemma_retried_rfc(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, w: SpecHsWire, v: SpecHsWire, n: nat)
    requires
        wire_retried(cfg, s, w, n),
        send_cfg_ok(cfg, tp),
        rfc_next_message(s.initial, HT_CLIENT_HELLO) == Ok::<Option<nat>, u64>(None),
        v.rx_i == w.rx_i,
        v.tx_1.len() == 0,
        !v.bad,
        v.tx_i == w.tx_i,
        rfc_no_flight(v),
        rfc_awaits_hello(v),
    ensures
        rfc8446_server(cfg, tp, v),
{
    hide(rfc_next_message);
    hide(send_cfg_ok);
    hide(rfc_client_hello);
    hide(rfc_negotiate);
    hide(rfc_hello_refused);
    hide(rfc_ch_fields);
    hide(rfc_hello_retry);
    hide(spec_ch_exts);
    hide(spec_message_hash);
    hide(rfc_answered);
    hide(rfc_unanswerable);
    hide(rfc_second_hello_changed);
    hide(rfc_client_finished);
    lemma_retried_intro(cfg, tp, s, w, v, n);
}

/// Bytes at a level that awaits none.
#[verifier::spinoff_prover]
proof fn lemma_stray(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    w: SpecHsWire,
    level: Level,
    data: Seq<u8>,
    rand: Seq<u8>,
)
    requires
        wire_inv(cfg, tp, s, w),
        send_cfg_ok(cfg, tp),
        !(s.phase is Failed),
        data.len() > 0,
        !(spec_expected(s.phase) matches Some((l, _)) && l == level),
    ensures
        rfc8446_server(
            cfg,
            tp,
            SpecHsWire { out: SpecHsOut::Alert(ALERT_UNEXPECTED_MESSAGE), ..wire_rx(w, level, data, rand) },
        ),
{
    hide(rfc_client_hello);
    hide(rfc_negotiate);
    hide(rfc_ch_fields);
    let v = SpecHsWire { out: SpecHsOut::Alert(ALERT_UNEXPECTED_MESSAGE), ..wire_rx(w, level, data, rand) };
    let none = Seq::<u8>::empty();
    match s.phase {
        SpecPhase::Start => {
            reveal(rfc8446_server);
        },
        SpecPhase::HrrSent => {
            let n = choose|n: nat| #[trigger] wire_retried(cfg, s, w, n);
            lemma_retried_rfc(cfg, tp, s, w, v, n);
        },
        _ => {
            let (vd, used) = if s.phase is WaitFinished {
                (s.client_vd, choose|used: nat| #[trigger] wire_answered(cfg, tp, w, s.client_vd, used))
            } else {
                choose|vd: Seq<u8>, used: nat| #[trigger]
                    wire_answered(cfg, tp, w, vd, used) && wire_finished(w.rx_h, vd, w.end_h)
            };
            assert(w.tx_h.len() > 0 && used <= w.rx_i.len()) by {
                reveal(wire_answered);
            }
            let more = if level is Initial { data } else { none };
            assert(w.rx_i + none =~= w.rx_i);
            if s.phase is Complete && level is Handshake {
                theorem_next_message_extend(w.rx_h, data, HT_FINISHED);
                let n = rfc_next_message(w.rx_h, HT_FINISHED)->Ok_0->Some_0;
                assert((w.rx_h + data).subrange(4, n as int) =~= w.rx_h.subrange(4, n as int));
            }
            lemma_answered_more(cfg, tp, w, v, vd, used, more);
            lemma_answered_rfc(cfg, tp, v, vd, used);
        },
    }
}

/// The record a call leaves.
pub open spec fn wire_after(w0: SpecHsWire, r: Result<Seq<SpecTlsEvent>, u64>) -> SpecHsWire {
    match r {
        Ok(evs) => wire_events(w0, evs),
        Err(e) => SpecHsWire { out: SpecHsOut::Alert(e), ..w0 },
    }
}

/// The drain keeps the invariant: `w0` is the record with the call's bytes, `acc` the events so far.
#[verifier::spinoff_prover]
proof fn lemma_drain_wire(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    level: Level,
    rand: Seq<u8>,
    acc: Seq<SpecTlsEvent>,
    w0: SpecHsWire,
)
    requires
        send_cfg_ok(cfg, tp),
        rand.len() == TLS_RAND_LEN,
        wire_mid(cfg, tp, s, wire_events(w0, acc)),
        s.phase is Start || s.phase is HrrSent ==> wire_events(w0, acc).draw == rand && rfc_no_flight(w0) && {
            ||| acc.len() == 0
            ||| w0.tx_i.len() == 0 && wire_events(w0, acc) == (SpecHsWire { tx_i: wire_events(w0, acc).tx_i, ..w0 })
        },
        s.phase is WaitFinished ==> acc.len() == 0 || level is Initial,
        spec_expected(s.phase) matches Some((l, ty)) ==> l != level ==> rfc_next_message(spec_reader(s, l), ty) == Ok::<
            Option<nat>,
            u64,
        >(None),
    ensures
        ({
            let (s2, r) = spec_drain(cfg, tp, s, level, rand, acc);
            wire_inv(cfg, tp, s2, wire_after(w0, r))
        }),
    decreases spec_rank(s.phase),
{
    hide(spec_step);
    hide(wire_retried);
    hide(rfc_no_flight);
    let w = wire_events(w0, acc);
    assert(acc.len() == 0 ==> w == w0) by {
        reveal_with_fuel(wire_events, 1);
    }
    if let Some((l, ty)) = spec_expected(s.phase) {
        if l == level {
            let buf = spec_reader(s, level);
            match rfc_next_message(buf, ty) {
                Ok(None) => {},
                Err(e) => {
                    let wa = SpecHsWire { out: SpecHsOut::Alert(e), ..w0 };
                    if s.phase is Start {
                        reveal(rfc8446_server);
                        reveal(rfc_no_flight);
                    } else if s.phase is HrrSent {
                        let n = choose|n: nat| #[trigger] wire_retried(cfg, s, w, n);
                        reveal(rfc_no_flight);
                        lemma_second_refused(cfg, tp, s, s, w, wa, n, e);
                    } else {
                        lemma_finished(cfg, tp, s, s, w);
                    }
                },
                Ok(Some(n)) => {
                    let s1 = spec_with_reader(s, level, buf.skip(n as int));
                    let m = buf.take(n as int);
                    lemma_step_facts(cfg, tp, s1, m, rand);
                    let step = spec_step(cfg, tp, s1, m, rand);
                    if s.phase is WaitFinished {
                        lemma_finished(cfg, tp, s, s1, w);
                        lemma_step_rand(cfg, tp, s1, m, rand, w.draw);
                    }
                    match step {
                        Err(e) => {
                            let wa = SpecHsWire { out: SpecHsOut::Alert(e), ..w0 };
                            reveal(rfc_no_flight);
                            if s.phase is Start {
                                lemma_first_refused(cfg, tp, s1, w, wa, n, e);
                            } else if s.phase is HrrSent {
                                let n1 = choose|n: nat| #[trigger] wire_retried(cfg, s, w, n);
                                lemma_second_refused(cfg, tp, s, s1, w, wa, n1, e);
                            }
                        },
                        Ok((s2, evs)) => {
                            reveal(rfc_no_flight);
                            if s.phase is Start {
                                if s2.phase is HrrSent {
                                    lemma_first_retry(cfg, tp, s1, s2, w, n, evs);
                                } else {
                                    lemma_step_events(cfg, tp, s1, m, rand);
                                    lemma_first_flight(cfg, tp, s1, s2, w, n, evs);
                                }
                            } else if s.phase is HrrSent {
                                let n1 = choose|n: nat| #[trigger] wire_retried(cfg, s, w, n);
                                lemma_second_flight(cfg, tp, s, s1, s2, w, n1, n, evs);
                            }
                            lemma_wire_events_add(w0, acc, evs);
                            lemma_step_events(cfg, tp, s1, m, rand);
                            lemma_drain_wire(cfg, tp, s2, level, rand, acc + evs, w0);
                        },
                    }
                },
            }
        }
    }
}

/// The Finished step reads no random bytes.
proof fn lemma_step_rand(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, m: Seq<u8>, r1: Seq<u8>, r2: Seq<u8>)
    requires
        s.phase is WaitFinished,
    ensures
        spec_step(cfg, tp, s, m, r1) == spec_step(cfg, tp, s, m, r2),
{
}

/// A new handshake meets the invariant.
pub proof fn lemma_wire_start(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs)
    requires
        s.phase is Start,
        s.initial.len() == 0,
        s.handshake.len() == 0,
    ensures
        wire_inv(cfg, tp, s, wire_start()),
{
    assert(s.initial =~= seq![]);
}

/// What the invariant says of the readers.
pub proof fn lemma_wire_left(v: SpecTls)
    requires
        wire_inv(v.cfg, v.tp, v.hs, v.wire),
    ensures
        tls_left_ok(v),
{
    hide(wire_retried);
    hide(rfc_hellos_len);
    hide(rfc_next_message);
    if v.hs.phase is WaitFinished || v.hs.phase is Complete {
        let used = choose|used: nat| #[trigger] wire_answered(v.cfg, v.tp, v.wire, v.hs.client_vd, used);
        assert(v.wire.tx_h.len() > 0) by {
            reveal(wire_answered);
        }
    }
}

/// Every call keeps the invariant.
#[verifier::spinoff_prover]
pub proof fn theorem_wire_step(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    w: SpecHsWire,
    level: Level,
    data: Seq<u8>,
    rand: Seq<u8>,
)
    requires
        wire_inv(cfg, tp, s, w),
        send_cfg_ok(cfg, tp),
        rand.len() == TLS_RAND_LEN,
    ensures
        ({
            let (s2, r) = spec_on_crypto(cfg, tp, s, level, data, rand);
            wire_inv(cfg, tp, s2, wire_step(w, level, data, rand, r))
        }),
{
    hide(spec_drain);
    if !(s.phase is Failed) {
        let w1 = wire_rx(w, level, data, rand);
        let stray = !(spec_expected(s.phase) matches Some((l, _)) && l == level);
        if data.len() > 0 && stray {
            lemma_stray(cfg, tp, s, w, level, data, rand);
        } else {
            let s1 = spec_with_reader(s, level, spec_reader(s, level) + data);
            lemma_rx_mid(cfg, tp, s, w, level, data, rand);
            reveal_with_fuel(wire_events, 1);
            lemma_drain_wire(cfg, tp, s1, level, rand, seq![], w1);
        }
    } else {
        theorem_failed_absorbing(cfg, tp, s, level, data, rand);
    }
}

/// The bytes of a call that a message is awaited for, or no bytes, keep `wire_mid`.
#[verifier::spinoff_prover]
proof fn lemma_rx_mid(
    cfg: Seq<SpecCertChain>,
    tp: Seq<u8>,
    s: SpecServerHs,
    w: SpecHsWire,
    level: Level,
    data: Seq<u8>,
    rand: Seq<u8>,
)
    requires
        wire_mid(cfg, tp, s, w),
        data.len() == 0 || (spec_expected(s.phase) matches Some((l, _)) && l == level),
    ensures
        wire_mid(cfg, tp, spec_with_reader(s, level, spec_reader(s, level) + data), wire_rx(w, level, data, rand)),
        w.tx_h.len() > 0 <==> !(s.phase is Start || s.phase is HrrSent),
{
    hide(rfc_client_hello);
    hide(rfc_negotiate);
    hide(rfc_ch_fields);
    hide(rfc_hello_retry);
    hide(spec_ch_exts);
    hide(spec_message_hash);
    let s1 = spec_with_reader(s, level, spec_reader(s, level) + data);
    let v = wire_rx(w, level, data, rand);
    let none = Seq::<u8>::empty();
    assert(w.rx_i + none =~= w.rx_i);
    if data.len() == 0 {
        assert(data =~= none);
        assert(s.initial + none =~= s.initial);
        assert(s.handshake + none =~= s.handshake);
        assert(w.rx_h + none =~= w.rx_h);
    }
    match s.phase {
        SpecPhase::HrrSent => {
            let n = choose|n: nat| #[trigger] wire_retried(cfg, s, w, n);
            if level is Initial {
                theorem_next_message_extend(w.rx_i, data, HT_CLIENT_HELLO);
                assert((w.rx_i + data).take(n as int) =~= w.rx_i.take(n as int));
                assert((w.rx_i + data).skip(n as int) =~= w.rx_i.skip(n as int) + data);
            }
            assert(wire_retried(cfg, s1, v, n));
            assert(wire_mid(cfg, tp, s1, v));
        },
        SpecPhase::WaitFinished => {
            let used = choose|used: nat| #[trigger] wire_answered(cfg, tp, w, s.client_vd, used);
            assert(w.tx_h.len() > 0) by {
                reveal(wire_answered);
            }
            lemma_answered_more(cfg, tp, w, v, s.client_vd, used, none);
            assert(s1.phase == s.phase && s1.client_vd == s.client_vd);
            assert(wire_answered(cfg, tp, v, s1.client_vd, used));
            assert(v.rx_1.len() == 0);
            assert(v.out is Open);
            assert(v.rx_h == s1.handshake);
        },
        SpecPhase::Complete => {
            let (vd, used) = choose|vd: Seq<u8>, used: nat| #[trigger]
                wire_answered(cfg, tp, w, vd, used) && wire_finished(w.rx_h, vd, w.end_h);
            assert(w.tx_h.len() > 0) by {
                reveal(wire_answered);
            }
            lemma_answered_more(cfg, tp, w, v, vd, used, none);
            assert(wire_mid(cfg, tp, s1, v));
        },
        SpecPhase::Start => {
            assert(wire_mid(cfg, tp, s1, v));
        },
        _ => {},
    }
}

} // verus!
