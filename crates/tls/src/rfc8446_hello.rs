//! The ClientHello's side of `rfc8446_server`: the checks our handshake makes (`rfc_client_hello`, `spec_ch2_same`,
//! `rfc_negotiate`) refuse a ClientHello exactly when a rule of rfc_scope.rs does, and ask for a HelloRetryRequest exactly
//! when RFC 8446 §4.1.1 does. Proof only.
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
use crate::handshake::*;
#[allow(unused_imports)]
use crate::negotiate::*;
#[allow(unused_imports)]
use crate::pl::*;
#[allow(unused_imports)]
use crate::rfc8446::*;
#[allow(unused_imports)]
use crate::rfc8446_sent::*;
#[allow(unused_imports)]
use crate::rfc_scope::*;
#[allow(unused_imports)]
use crate::server::*;
#[allow(unused_imports)]
use crate::server_msgs::*;
use vstd::prelude::*;

verus! {

/// An accepted ClientHello breaks no rule on its own content.
#[verifier::spinoff_prover]
proof fn lemma_fields_accepted(body: Seq<u8>, e: u64)
    requires
        rfc_client_hello(body) is Ok,
    ensures
        rfc_ch_fields(body) matches Some(f) && !rfc_server_ch_fields_abort(f, e),
{
    hide(rfc_ch_fields);
}

/// A negotiated ClientHello breaks no negotiation rule.
#[verifier::spinoff_prover]
proof fn lemma_negotiate_accepted(body: Seq<u8>, ch: SpecClientHello, cfg: Seq<SpecCertChain>, h: bool, e: u64)
    requires
        rfc_client_hello(body) == Ok::<SpecClientHello, u64>(ch),
        rfc_negotiate(ch, cfg, h) is Ok,
    ensures
        rfc_ch_fields(body) matches Some(f) && !rfc_server_negotiate_abort(cfg, f, h, e),
{
    hide(rfc_client_hello);
    hide(rfc_ch_fields);
    hide(rfc_ch_groups);
    hide(rfc_ch_shares);
    hide(rfc_ch_sig_algs);
    hide(rfc_ch_cert_sig_algs);
    hide(rfc_quic_h3_server_alpn_abort);
    hide(rfc_select_chain);
    lemma_ch_wire(body, ch);
    theorem_select_chain(cfg, ch);
    let x = rfc_ch_exts(rfc_ch_fields(body)->Some_0);
    let i = rfc_select_chain(cfg, ch)->Some_0 as int;
    assert(rfc_server_chain_sendable(cfg[i], x));
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.2
//# An endpoint MUST terminate the connection if a
//# version of TLS older than 1.3 is negotiated.
//= https://www.rfc-editor.org/rfc/rfc9001#section-8.2
//# endpoints that
//# receive ClientHello or EncryptedExtensions messages without the
//# quic_transport_parameters extension MUST close the connection with an
//# error of type 0x016d (equivalent to a fatal TLS missing_extension
//# alert, see Section 4.8).
// scope: Endpoints MUST send the quic_transport_parameters extension;: what is sent is EncryptedExtensions' own spec; this is about a ClientHello received.
/// No ClientHello gets by without TLS 1.3 or without transport parameters: one that does not offer TLS 1.3 has the alert
/// protocol_version (RFC 8446 §4.2.1, §D.2), or decode_error where its supported_versions does not parse (§6), whatever
/// else it holds or lacks; one that offers it without the parameters has missing_extension.
pub open spec fn rfc_quic_hello_ends(f: SpecChFields) -> bool {
    let x = rfc_ch_exts(f);
    &&& !rfc_tls13_offered(x) ==> rfc_server_ch_fields_abort(f, ALERT_PROTOCOL_VERSION) || rfc_server_ch_fields_abort(
        f,
        ALERT_DECODE_ERROR,
    )
    &&& !rfc_tls13_offered(x) && !ch_ext_body_bad(x) ==> rfc_server_ch_fields_abort(f, ALERT_PROTOCOL_VERSION)
    &&& rfc_tls13_offered(x) && spec_find(x, EXT_QUIC_TRANSPORT_PARAMETERS) is None ==> rfc_server_ch_fields_abort(
        f,
        ALERT_MISSING_EXTENSION,
    )
}

#[verifier::spinoff_prover]
proof fn lemma_quic_hello_ends(f: SpecChFields)
    ensures
        rfc_quic_hello_ends(f),
{
    hide(spec_find);
    hide(rfc_versions);
}

/// `rfc_client_hello` and `rfc_negotiate` accept exactly what no rule refuses, and refuse with a rule's alert. What they
/// accept offers TLS 1.3 and carries transport parameters (`rfc_quic_hello_ends`).
pub proof fn lemma_hello_exact(cfg: Seq<SpecCertChain>, body: Seq<u8>, h: bool)
    ensures
        rfc_ch_fields(body) matches Some(f) ==> rfc_quic_hello_ends(f) && (rfc_client_hello(body) is Ok ==> {
            &&& rfc_tls13_offered(rfc_ch_exts(f))
            &&& spec_find(rfc_ch_exts(f), EXT_QUIC_TRANSPORT_PARAMETERS) is Some
        }),
        match rfc_client_hello(body) {
            Err(e) => rfc_hello_refused(cfg, body, h, e),
            Ok(ch) => rfc_ch_fields(body) is Some && match rfc_negotiate(ch, cfg, h) {
                Err(e) => rfc_hello_refused(cfg, body, h, e),
                Ok(_) => forall|e: u64| !rfc_hello_refused(cfg, body, h, e),
            },
        },
{
    hide(rfc_client_hello);
    hide(rfc_ch_fields);
    hide(rfc_negotiate);
    hide(rfc_server_ch_fields_abort);
    hide(rfc_server_negotiate_abort);
    if let Some(f) = rfc_ch_fields(body) {
        lemma_quic_hello_ends(f);
    }
    match rfc_client_hello(body) {
        Err(e) => {
            lemma_ch_fields_scope(body, e);
        },
        Ok(ch) => {
            lemma_fields_accepted(body, 0);
            lemma_fields_accepted(body, ALERT_PROTOCOL_VERSION);
            lemma_fields_accepted(body, ALERT_DECODE_ERROR);
            lemma_fields_accepted(body, ALERT_MISSING_EXTENSION);
            match rfc_negotiate(ch, cfg, h) {
                Err(e) => {
                    lemma_negotiate_scope(body, ch, cfg, h, e);
                    assert forall|d: u64| !rfc_server_ch_fields_abort(rfc_ch_fields(body)->Some_0, d) by {
                        lemma_fields_accepted(body, d);
                    }
                },
                Ok(_) => {
                    assert forall|e: u64| !rfc_hello_refused(cfg, body, h, e) by {
                        lemma_fields_accepted(body, e);
                        lemma_negotiate_accepted(body, ch, cfg, h, e);
                    }
                },
            }
        },
    }
}

/// An acceptable first ClientHello gets a HelloRetryRequest exactly when it has no secp256r1 share; a flight uses one.
#[verifier::spinoff_prover]
pub proof fn lemma_choice_exact(cfg: Seq<SpecCertChain>, body: Seq<u8>, ch: SpecClientHello, h: bool)
    requires
        rfc_client_hello(body) == Ok::<SpecClientHello, u64>(ch),
        rfc_negotiate(ch, cfg, h) is Ok,
        cfg.len() <= usize::MAX,
        ch.key_shares matches Some(ks) ==> ks.len() <= usize::MAX,
    ensures
        rfc_ch_fields(body) matches Some(f) && match rfc_negotiate(ch, cfg, h)->Ok_0 {
            Choice::Retry => !h && rfc_needs_retry(f),
            Choice::Proceed { chain, scheme, share } => {
                &&& !rfc_needs_retry(f)
                &&& rfc_flight_chain(cfg, f, chain as int)
                &&& scheme == key_scheme(cfg[chain as int].key)
                &&& ch.key_shares matches Some(ks) && share < ks.len() && ks[share as int].group == SECP256R1
                    && rfc_p256_offer(f, ks[share as int].key_exchange)
            },
        },
{
    hide(rfc_client_hello);
    hide(rfc_ch_fields);
    hide(rfc_ch_groups);
    hide(rfc_ch_sig_algs);
    hide(rfc_ch_cert_sig_algs);
    hide(rfc_quic_h3_server_alpn_abort);
    hide(rfc_select_chain);
    hide(rfc_ch_shares);
    lemma_ch_wire(body, ch);
    theorem_select_chain(cfg, ch);
    theorem_proceed_facts(ch, cfg, h);
    let f = rfc_ch_fields(body)->Some_0;
    let ks = rfc_ch_shares(rfc_ch_exts(f));
    match rfc_negotiate(ch, cfg, h)->Ok_0 {
        Choice::Retry => {
            assert forall|peer: Seq<u8>| !rfc_p256_offer(f, peer) by {
                let t = SpecKeyShare { group: SECP256R1, key_exchange: peer };
                if ks.contains(t) {
                    let j = choose|j: int| 0 <= j < ks.len() && ks[j] == t;
                    lemma_scan_share_none(ks, 0, j);
                }
            }
        },
        Choice::Proceed { share, .. } => {
            let t = ks[share as int];
            assert(t == SpecKeyShare { group: SECP256R1, key_exchange: t.key_exchange });
            assert(ks.contains(t));
            assert(rfc_p256_offer(f, t.key_exchange));
        },
    }
}

proof fn lemma_scan_share_none(ks: Seq<SpecKeyShare>, k: nat, j: int)
    requires
        scan_share(ks, k) is None,
        k <= j < ks.len(),
    ensures
        ks[j].group != SECP256R1,
    decreases ks.len() - k,
{
    if k < j {
        lemma_scan_share_none(ks, k + 1, j);
    }
}

/// §4.1.2's exceptions do not move what is found of any other type.
proof fn lemma_fixed_find(x: Seq<SpecExt>, t: u16)
    requires
        !rfc_ch2_exempt_ext(t),
    ensures
        spec_find(rfc_ch2_fixed_exts(x), t) == spec_find(x, t),
    decreases x.len(),
{
    reveal_with_fuel(Seq::filter, 2);
    let p = |t: SpecExt| !rfc_ch2_exempt_ext(t.ty);
    if x.len() > 0 {
        let a = seq![x[0]];
        let b = x.skip(1);
        assert(x =~= a + b);
        Seq::filter_distributes_over_add(a, b, p);
        assert(a.drop_last() =~= Seq::<SpecExt>::empty());
        lemma_fixed_find(b, t);
        let fx = rfc_ch2_fixed_exts(x);
        let fb = rfc_ch2_fixed_exts(b);
        if p(x[0]) {
            assert(a.filter(p) =~= a);
            assert(fx =~= a + fb);
            assert(fx.skip(1) =~= fb);
        } else {
            assert(a.filter(p) =~= Seq::<SpecExt>::empty());
            assert(fx =~= fb);
        }
    }
}

/// An accepted ClientHello's typed fields that a second ClientHello must repeat, read from its extensions.
#[verifier::spinoff_prover]
proof fn lemma_kept_fields(body: Seq<u8>, ch: SpecClientHello)
    requires
        rfc_client_hello(body) == Ok::<SpecClientHello, u64>(ch),
    ensures
        rfc_ch_fields(body) matches Some(f) && {
            let x = rfc_ch_exts(f);
            &&& ch.random == f.random
            &&& ch.legacy_session_id == f.legacy_session_id
            &&& ch.cipher_suites == f.cipher_suites
            &&& ch.versions == rfc_versions(spec_find(x, EXT_SUPPORTED_VERSIONS).unwrap()).unwrap()
            &&& ch.groups == (match spec_find(x, EXT_SUPPORTED_GROUPS) {
                Some(d) => rfc_groups(d),
                None => None,
            })
            &&& ch.sig_algs == rfc_sig_schemes(spec_find(x, EXT_SIGNATURE_ALGORITHMS).unwrap()).unwrap()
            &&& ch.sig_algs_cert == (match spec_find(x, EXT_SIGNATURE_ALGORITHMS_CERT) {
                Some(d) => rfc_sig_schemes(d),
                None => None,
            })
            &&& ch.alpn == (match spec_find(x, EXT_ALPN) {
                Some(d) => rfc_alpn(d),
                None => None,
            })
            &&& ch.server_name == (match spec_find(x, EXT_SERVER_NAME) {
                Some(d) => rfc_server_name(d).unwrap(),
                None => None,
            })
            &&& spec_find(x, EXT_QUIC_TRANSPORT_PARAMETERS) == Some(ch.transport_params)
        },
{
    hide(rfc_ch_fields);
}

/// The transport parameters handed to QUIC are the extension's.
pub proof fn lemma_hello_tp(body: Seq<u8>, ch: SpecClientHello)
    requires
        rfc_client_hello(body) == Ok::<SpecClientHello, u64>(ch),
    ensures
        rfc_ch_fields(body) matches Some(f) && ch.legacy_session_id == f.legacy_session_id && spec_find(
            rfc_ch_exts(f),
            EXT_QUIC_TRANSPORT_PARAMETERS,
        ) == Some(ch.transport_params),
{
    hide(rfc_client_hello);
    hide(rfc_ch_fields);
    lemma_kept_fields(body, ch);
}

/// Our comparison of the two ClientHellos is §4.1.2's on the wire.
#[verifier::spinoff_prover]
pub proof fn lemma_changed_exact(b1: Seq<u8>, c1: SpecClientHello, b2: Seq<u8>, c2: SpecClientHello)
    requires
        rfc_client_hello(b1) == Ok::<SpecClientHello, u64>(c1),
        rfc_client_hello(b2) == Ok::<SpecClientHello, u64>(c2),
    ensures
        rfc_ch_fields(b1) is Some,
        rfc_ch_fields(b2) is Some,
        spec_ch2_same(c1, spec_ch_exts(b1), c2, spec_ch_exts(b2)) == !rfc_second_hello_changed(
            rfc_ch_fields(b1)->Some_0,
            rfc_ch_fields(b2)->Some_0,
        ),
{
    hide(rfc_client_hello);
    hide(rfc_ch_fields);
    hide(rfc_ch2_fixed_exts);
    hide(ch2_kept);
    lemma_kept_fields(b1, c1);
    lemma_kept_fields(b2, c2);
    let x1 = spec_ch_exts(b1);
    let x2 = spec_ch_exts(b2);
    lemma_kept_is_fixed(x1);
    lemma_kept_is_fixed(x2);
    if rfc_ch2_fixed_exts(x1) == rfc_ch2_fixed_exts(x2) {
        assert forall|t: u16| !rfc_ch2_exempt_ext(t) implies #[trigger] spec_find(x1, t) == spec_find(x2, t) by {
            lemma_fixed_find(x1, t);
            lemma_fixed_find(x2, t);
        }
    }
}

/// The extension types an acceptable ClientHello holds, which our answers' extensions answer.
#[verifier::spinoff_prover]
pub proof fn lemma_asked(body: Seq<u8>, ch: SpecClientHello, cfg: Seq<SpecCertChain>, h: bool)
    requires
        rfc_client_hello(body) == Ok::<SpecClientHello, u64>(ch),
        rfc_negotiate(ch, cfg, h) is Ok,
    ensures
        rfc_ch_fields(body) matches Some(f) && {
            let x = rfc_ch_exts(f);
            &&& spec_find(x, EXT_SUPPORTED_VERSIONS) is Some
            &&& spec_find(x, EXT_KEY_SHARE) is Some
            &&& spec_find(x, EXT_ALPN) is Some
            &&& spec_find(x, EXT_QUIC_TRANSPORT_PARAMETERS) is Some
            &&& f.legacy_session_id.len() <= 32
            &&& f.cipher_suites.contains(TLS_AES_128_GCM_SHA256)
        },
{
    hide(rfc_ch_fields);
    hide(rfc_select_chain);
}

/// A ClientHello's extensions hold at most 0xffff bytes each, so its KeyShareEntry count fits a usize.
pub proof fn lemma_shares_len(body: Seq<u8>, ch: SpecClientHello)
    requires
        rfc_client_hello(body) == Ok::<SpecClientHello, u64>(ch),
    ensures
        ch.key_shares matches Some(ks) ==> ks.len() <= 0xffff,
{
    hide(rfc_client_hello);
    lemma_ch_wire(body, ch);
    lemma_ch_ext_data(body);
    let x = rfc_ch_exts(rfc_ch_fields(body)->Some_0);
    if let Some(d) = spec_find(x, EXT_KEY_SHARE) {
        lemma_find_len(x, EXT_KEY_SHARE);
        if d.len() >= 2 {
            lemma_share_list_len(d.skip(2));
        }
    }
}

proof fn lemma_share_list_len(b: Seq<u8>)
    ensures
        rfc_key_share_list(b) matches Some(ks) ==> ks.len() <= b.len(),
    decreases b.len(),
{
    if b.len() >= 2 {
        if let Some((_, rest)) = rfc_vec(b.skip(2), 1, 0xffff) {
            lemma_share_list_len(rest);
        }
    }
}

proof fn lemma_ch_ext_data(body: Seq<u8>)
    ensures
        rfc_ch_fields(body) matches Some(f) ==> forall|i: int|
            0 <= i < rfc_ch_exts(f).len() ==> (#[trigger] rfc_ch_exts(f)[i]).data.len() <= 0xffff,
{
    assert forall|b: Seq<u8>, i: int|
        rfc_ext_list(b) is Some && 0 <= i < rfc_ext_list(b)->Some_0.len() implies (
    #[trigger] rfc_ext_list(b)->Some_0[i]).data.len() <= 0xffff by {
        lemma_ext_list_data(b);
    }
}

proof fn lemma_find_len(x: Seq<SpecExt>, t: u16)
    requires
        forall|i: int| 0 <= i < x.len() ==> (#[trigger] x[i]).data.len() <= 0xffff,
    ensures
        spec_find(x, t) matches Some(d) ==> d.len() <= 0xffff,
    decreases x.len(),
{
    if x.len() > 0 && x[0].ty != t {
        assert forall|i: int| 0 <= i < x.skip(1).len() implies (#[trigger] x.skip(1)[i]).data.len() <= 0xffff by {
            assert(x.skip(1)[i] == x[i + 1]);
        }
        lemma_find_len(x.skip(1), t);
    }
}

/// Two extensions of different types, both asked for.
proof fn lemma_two_answers(t1: u16, d1: Seq<u8>, t2: u16, d2: Seq<u8>, asked: Seq<SpecExt>)
    requires
        t1 != t2,
        spec_find(asked, t1) is Some,
        spec_find(asked, t2) is Some,
    ensures
        ({
            let x = seq![SpecExt { ty: t1, data: d1 }, SpecExt { ty: t2, data: d2 }];
            &&& rfc_answers(x, asked)
            &&& rfc_ext_is(x, t1, d1)
            &&& rfc_ext_is(x, t2, d2)
        }),
{
    let x = seq![SpecExt { ty: t1, data: d1 }, SpecExt { ty: t2, data: d2 }];
    assert(x[0] == SpecExt { ty: t1, data: d1 });
    assert(x[1] == SpecExt { ty: t2, data: d2 });
}

/// The hello of `random` with key_share content `share` reads back as RFC 8446's.
proof fn lemma_hello_msg(random: Seq<u8>, share: Seq<u8>, f: SpecChFields)
    requires
        random.len() == 32,
        2 <= share.len() <= 0x1000,
        f.legacy_session_id.len() <= 32,
        f.cipher_suites.contains(TLS_AES_128_GCM_SHA256),
        spec_find(rfc_ch_exts(f), EXT_SUPPORTED_VERSIONS) is Some,
        spec_find(rfc_ch_exts(f), EXT_KEY_SHARE) is Some,
    ensures
        ({
            let exts = spec_ext_bytes(EXT_KEY_SHARE, share) + spec_sh_versions_bytes();
            let body = spec_hello_body_bytes(random, f.legacy_session_id, exts);
            &&& rfc_hs_msg(spec_hs_bytes(HT_SERVER_HELLO, body), HT_SERVER_HELLO) == Some((body, Seq::<u8>::empty()))
            &&& rfc_server_hello(body) matches Some(h) && h.random == random && rfc_hello_common(h, f, share)
        }),
{
    hide(spec_find);
    hide(rfc_server_hello);
    let v = spec_be_bytes(TLS13 as nat, 2);
    let sid = f.legacy_session_id;
    let exts = spec_ext_bytes(EXT_KEY_SHARE, share) + spec_sh_versions_bytes();
    let body = spec_hello_body_bytes(random, sid, exts);
    let x = seq![SpecExt { ty: EXT_KEY_SHARE, data: share }, SpecExt { ty: EXT_SUPPORTED_VERSIONS, data: v }];
    lemma_u16_exact_parse(TLS13);
    crate::server_msgs::lemma_ext_len(EXT_KEY_SHARE, share);
    crate::server_msgs::lemma_ext_len(EXT_SUPPORTED_VERSIONS, v);
    lemma_ext_two(EXT_KEY_SHARE, share, EXT_SUPPORTED_VERSIONS, v);
    lemma_hello_parse(random, sid, exts, x);
    lemma_two_answers(EXT_KEY_SHARE, share, EXT_SUPPORTED_VERSIONS, v, rfc_ch_exts(f));
    crate::server_msgs::lemma_vec_len(32, sid);
    crate::server_msgs::lemma_vec_len(0xffff, exts);
    assert(spec_be_bytes(LEGACY_VERSION as nat, 2).len() == 2);
    assert(spec_be_bytes(TLS_AES_128_GCM_SHA256 as nat, 2).len() == 2);
    lemma_hs_msg_parse(HT_SERVER_HELLO, body, Seq::<u8>::empty());
    assert(spec_hs_bytes(HT_SERVER_HELLO, body) + Seq::<u8>::empty() =~= spec_hs_bytes(HT_SERVER_HELLO, body));
}

/// Our HelloRetryRequest is RFC 8446's.
pub proof fn lemma_retry_msg(f: SpecChFields)
    requires
        f.legacy_session_id.len() <= 32,
        f.cipher_suites.contains(TLS_AES_128_GCM_SHA256),
        spec_find(rfc_ch_exts(f), EXT_SUPPORTED_VERSIONS) is Some,
        spec_find(rfc_ch_exts(f), EXT_KEY_SHARE) is Some,
    ensures
        rfc_hello_retry(spec_hello_retry_request_bytes(f.legacy_session_id, SECP256R1), f),
{
    hide(spec_find);
    hide(rfc_server_hello);
    hide(rfc_hello_common);
    let share = spec_be_bytes(SECP256R1 as nat, 2);
    lemma_u16_exact_parse(SECP256R1);
    lemma_hello_msg(HRR_RANDOM@, share, f);
}

/// Our ServerHello is RFC 8446's.
pub proof fn lemma_sh_msg(random: Seq<u8>, pk: Seq<u8>, f: SpecChFields)
    requires
        random.len() == 32,
        random != HRR_RANDOM@,
        1 <= pk.len() <= 256,
        f.legacy_session_id.len() <= 32,
        f.cipher_suites.contains(TLS_AES_128_GCM_SHA256),
        spec_find(rfc_ch_exts(f), EXT_SUPPORTED_VERSIONS) is Some,
        spec_find(rfc_ch_exts(f), EXT_KEY_SHARE) is Some,
    ensures
        rfc_server_hello_msg(spec_server_hello_bytes(random, f.legacy_session_id, SECP256R1, pk), f, random, pk),
{
    hide(spec_find);
    hide(rfc_server_hello);
    hide(rfc_hello_common);
    let share = spec_be_bytes(SECP256R1 as nat, 2) + spec_vec_bytes(0xffff, pk);
    crate::server_msgs::lemma_vec_len(0xffff, pk);
    assert(spec_be_bytes(SECP256R1 as nat, 2).len() == 2);
    lemma_sh_key_share_parse(SECP256R1, pk);
    lemma_hello_msg(random, share, f);
}

/// Our EncryptedExtensions body is RFC 8446's.
pub proof fn lemma_ee_msg(tp: Seq<u8>, f: SpecChFields)
    requires
        tp.len() <= 1024,
        spec_find(rfc_ch_exts(f), EXT_ALPN) is Some,
        spec_find(rfc_ch_exts(f), EXT_QUIC_TRANSPORT_PARAMETERS) is Some,
    ensures
        rfc_ee_content(
            spec_vec_bytes(
                0xffff,
                spec_ext_bytes(EXT_ALPN, spec_vec_bytes(0xffff, spec_vec_bytes(255, H3_ALPN@))) + spec_ext_bytes(
                    EXT_QUIC_TRANSPORT_PARAMETERS,
                    tp,
                ),
            ),
            f,
            tp,
        ),
{
    hide(spec_find);
    hide(rfc_encrypted_extensions);
    hide(rfc_alpn);
    let n = spec_vec_bytes(255, H3_ALPN@);
    let a = spec_vec_bytes(0xffff, n);
    crate::server_msgs::lemma_vec_len(255, H3_ALPN@);
    crate::server_msgs::lemma_vec_len(0xffff, n);
    lemma_alpn_parse(H3_ALPN@);
    lemma_ee_parse(EXT_ALPN, a, EXT_QUIC_TRANSPORT_PARAMETERS, tp);
    lemma_two_answers(EXT_ALPN, a, EXT_QUIC_TRANSPORT_PARAMETERS, tp, rfc_ch_exts(f));
}

/// Our Certificate body is RFC 8446's.
pub proof fn lemma_cert_msg(c: SpecCertChain)
    requires
        cert_chain_ok(c.der),
    ensures
        rfc_cert_content(
            spec_vec_bytes(255, seq![]) + spec_vec_bytes(0xff_ffff, spec_cert_entries_bytes(c.der)),
            c,
        ),
{
    hide(rfc_certificate);
    lemma_certificate_parse(c.der);
}

} // verus!
