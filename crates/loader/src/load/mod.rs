//! The verified startup loader (design §5.2, §9.2; fills SH-6, SH-7, SH-8): from the operator's arguments and the
//! files they name to the server's certificate chains, keys and listen address. `config_of` is the loader's spec;
//! `load` equals it, with every reject an `Err` naming its reason.
//! - SH-6: `args` (the argument grammar), `addr` (the listen address), `pem` and `b64` (RFC 7468 and RFC 4648),
//!   `der` (X.690) and `pkcs8` (RFC 5208 with RFC 5915 and RFC 8017 keys);
//! - SH-7: `big` (the integer arithmetic), `pratt` (primality by a checked certificate) and `rsakey` (`rsa_key_wf`);
//! - SH-8: `x509` (RFC 5280: the fields the end-entity checks and `chain_schemes` read).
pub mod addr;
pub mod args;
pub mod b64;
pub mod big;
pub mod boot_mem;
pub mod der;
pub mod dershape;
pub mod fixw;
pub mod names;
pub mod pem;
pub mod pemshape;
pub mod pkcs8;
pub mod pratt;
pub mod rsakey;
pub mod trie;
pub mod x509;

use crate::load::addr::*;
use crate::load::args::*;
#[allow(unused_imports)]
use crate::load::big::*;
use crate::load::der::*;
use crate::load::names::{names_on, Names, NAMES_MEM};
#[cfg(verus_keep_ghost)]  // spec fn: erased in a plain build
use crate::load::names::spec_names;
use crate::load::pem::*;
use crate::load::pkcs8::*;
use crate::load::pratt::*;
use crate::load::rsakey::*;
use crate::load::x509::*;
use crate::Addr;
#[allow(unused_imports)]
use crypto::bytes::*;
#[allow(unused_imports)]
use crypto::p256::*;
use crypto::rsa::RsaPrivateKey;
#[allow(unused_imports)]
use crypto::rsa::*;
use tls::config::*;
#[allow(unused_imports)]
use tls::server_msgs::*;
use byteq::budget::Budget;
#[cfg(verus_keep_ghost)]
use byteq::live::within;
use byteq::live::{copy, room, Live};
#[cfg(verus_keep_ghost)]
use crate::load::boot_mem::*;
use byteq::wipe::*;
use vstd::prelude::*;

verus! {

/// Why the loader refused the operator's inputs. Each reason names the requirement the input missed.
pub enum LoadErr {
    /// The arguments are not `--cert FILE --key FILE [ADDRESS]` (`load::args`).
    Usage,
    /// ADDRESS is not `A.B.C.D:PORT` or `[V6]:PORT` (RFC 4291 §2.2; `load::addr`).
    Address,
    /// The certificate file is not PEM (RFC 7468) holding one or more CERTIFICATE blocks and nothing else.
    CertFile,
    /// The key file is not PEM holding one PRIVATE KEY block, then, for an RSA key, one RSA KEY CERTIFICATE block.
    KeyFile,
    /// The PRIVATE KEY is not a PKCS#8 PrivateKeyInfo (RFC 5208 §5) holding an RFC 5915 §3 ECPrivateKey or an
    /// RFC 8017 A.1.2 two-prime RSAPrivateKey.
    KeyFormat,
    /// The key is neither P-256 (RFC 5480 §2.1.1.1, prime256v1) nor rsaEncryption: no SignatureScheme of ours signs
    /// with it (RFC 8446 §4.2.3).
    KeyAlgorithm,
    /// The P-256 private key is not in [1, n - 1] (SEC 1 §3.2.1).
    KeyRange,
    /// The RSA key misses a clause of RFC 8017 §3.1-3.2 (n = p q, 3 <= e < n, 0 < d < n, e d = 1 mod p - 1 and
    /// q - 1) or is not 2048 to 4096 bits, as the RSA KEY CERTIFICATE's quotients witness it (`rsa_arith`).
    RsaKey,
    /// The RSA KEY CERTIFICATE does not parse, or its Pratt certificates do not prove p and q prime.
    RsaPrimality,
    /// A certificate is not a DER X.509 Certificate (RFC 5280 §4.1; `load::x509`).
    CertFormat,
    /// The end-entity certificate is not X.509v3 (RFC 8446 §4.4.2.2: "MUST be X.509v3").
    CertVersion,
    /// The end-entity certificate has keyUsage without digitalSignature (RFC 8446 §4.4.2.2: "the digitalSignature
    /// bit MUST be set if the Key Usage extension is present").
    CertKeyUsage,
    /// The end-entity certificate (the first, RFC 8446 §4.4.2: "The sender's certificate MUST come in the first
    /// CertificateEntry") does not hold the private key's public key.
    CertKeyMismatch,
    /// A certificate after the first does not certify the one before it, by Name (RFC 8446 §4.4.2: "Each following
    /// certificate SHOULD directly certify the one immediately preceding it"; RFC 5280 §4.1.2.4).
    ChainOrder,
    /// A non-anchor certificate's signature algorithm has no TLS 1.3 SignatureScheme (RFC 8446 §4.2.3,
    /// §4.4.2.2), so `chain_schemes` could not name it.
    CertSignature,
    /// The chain does not fit a Certificate message (RFC 8446 §4.4.2: entries of at most 2^24 - 1 octets), or exceeds
    /// the server's configuration limits (`tls::config`: `MAX_CERT_CHAIN` octets of entries, `MAX_SCHEMES` schemes).
    ChainSize,
    /// The end-entity certificate has no usable name: no subjectAltName dNSName or iPAddress (RFC 5280 §4.2.1.6) that a
    /// request's authority could match, so the server would have to refuse every request (RFC 9110 §7.4; `load::names`).
    CertName,
}

/// What the loader produces: the one certificate chain with its key, and the listen address.
pub struct SpecLoad {
    pub chains: Seq<SpecCertChain>,
    pub listen: Addr,
    /// The names the end-entity certificate is valid for (`load::names`'s keys).
    pub names: Seq<Seq<u8>>,
}

pub struct Loaded {
    pub cfg: ServerConfig,
    pub listen: Addr,
    pub names: Names,
}

// =====================================================================================================================
// The spec: `config_of`
// =====================================================================================================================

/// "CERTIFICATE", "PRIVATE KEY" and "RSA KEY CERTIFICATE" (RFC 7468 §5.1, §10; the last is ours, `load::pratt`).
pub open spec fn l_cert() -> Seq<u8> {
    seq![0x43u8, 0x45, 0x52, 0x54, 0x49, 0x46, 0x49, 0x43, 0x41, 0x54, 0x45]
}

pub open spec fn l_key() -> Seq<u8> {
    seq![0x50u8, 0x52, 0x49, 0x56, 0x41, 0x54, 0x45, 0x20, 0x4b, 0x45, 0x59]
}

pub open spec fn l_rsa() -> Seq<u8> {
    seq![0x52u8, 0x53, 0x41, 0x20, 0x4b, 0x45, 0x59, 0x20] + l_cert()
}

/// The listen address: the positional argument, else 127.0.0.1:4433.
#[verifier::opaque]
pub open spec fn spec_listen(args: Seq<Seq<u8>>, a: SpecArgs) -> Option<Addr> {
    match a.addr {
        None => Some(default_addr()),
        Some(i) => if 0 <= i < args.len() {
            spec_addr(args[i])
        } else {
            None
        },
    }
}

/// The certificate file's chain: its CERTIFICATE blocks' DER, at least one, in file order.
#[verifier::opaque]
pub open spec fn spec_certs(f: Seq<u8>) -> Option<Seq<Seq<u8>>> {
    match spec_pem(f) {
        None => None,
        Some(bs) => if bs.len() >= 1 && forall|i: int| 0 <= i < bs.len() ==> (#[trigger] bs[i]).label == l_cert() {
            Some(bs.map_values(|b: SpecPemBlock| b.der))
        } else {
            None
        },
    }
}

/// The key file's PRIVATE KEY DER and its RSA KEY CERTIFICATE DER, if any.
#[verifier::opaque]
pub open spec fn spec_keyfile(f: Seq<u8>) -> Option<(Seq<u8>, Option<Seq<u8>>)> {
    match spec_pem(f) {
        None => None,
        Some(bs) => if bs.len() == 1 && bs[0].label == l_key() {
            Some((bs[0].der, None))
        } else if bs.len() == 2 && bs[0].label == l_key() && bs[1].label == l_rsa() {
            Some((bs[0].der, Some(bs[1].der)))
        } else {
            None
        },
    }
}

/// The signing key and the public key its certificate must hold.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2.2
//# The server's end-entity certificate's public key (and associated
//# restrictions) MUST be compatible with the selected authentication
//# algorithm from the client's "signature_algorithms" extension
//# (currently RSA, ECDSA, or EdDSA).
#[verifier::opaque]
pub open spec fn spec_key(kd: Seq<u8>, kc: Option<Seq<u8>>) -> Result<(SpecSigningKey, SpecSpki), LoadErr> {
    match spec_pkcs8(kd) {
        None => Err(LoadErr::KeyFormat),
        Some(SpecKeyDer::Other) => Err(LoadErr::KeyAlgorithm),
        Some(SpecKeyDer::P256 { d }) => if kc is Some {
            Err(LoadErr::KeyFile)
        } else if !scalar_valid(d) {
            Err(LoadErr::KeyRange)
        } else {
            Ok((SpecSigningKey::EcdsaP256(d), SpecSpki::P256 { point: spec_p256_public_key(d)->Some_0 }))
        },
        Some(SpecKeyDer::Rsa { n, e, d, p, q }) => match kc {
            None => Err(LoadErr::KeyFile),
            Some(c) => match spec_key_cert(c) {
                None => Err(LoadErr::RsaPrimality),
                Some(k) => if !rsa_arith(n, e, d, p, q, k.kp, k.kq) {
                    Err(LoadErr::RsaKey)
                } else if !rsa_primes(k.nodes, p, q) {
                    Err(LoadErr::RsaPrimality)
                } else {
                    Ok((SpecSigningKey::Rsa(SpecRsaKey(key_spec(n, e, d, p, q))), SpecSpki::Rsa { n, e }))
                },
            },
        },
    }
}

/// The key file's refusals: each is `spec_key`'s, the reason it names (`LoadErr`).
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2.2
//# The server's end-entity certificate's public key (and associated
//# restrictions) MUST be compatible with the selected authentication
//# algorithm from the client's "signature_algorithms" extension
//# (currently RSA, ECDSA, or EdDSA).
pub open spec fn allowed_key_err(kd: Seq<u8>, kc: Option<Seq<u8>>, e: LoadErr) -> bool {
    spec_key(kd, kc) == Err::<(SpecSigningKey, SpecSpki), LoadErr>(e)
}

/// The fields of every certificate (`all_parse` first).
#[verifier::opaque]
pub open spec fn infos(chain: Seq<Seq<u8>>) -> Seq<SpecCertInfo> {
    Seq::new(chain.len(), |i: int| spec_cert(chain[i])->Some_0)
}

#[verifier::opaque]
pub open spec fn all_parse(chain: Seq<Seq<u8>>) -> bool {
    forall|i: int| 0 <= i < chain.len() ==> (#[trigger] spec_cert(chain[i])) is Some
}

/// Each certificate's issuer is the next one's subject.
#[verifier::opaque]
pub open spec fn order_ok(c: Seq<SpecCertInfo>) -> bool {
    forall|i: int| 0 <= i < c.len() - 1 ==> (#[trigger] c[i]).issuer == c[i + 1].subject
}

/// The certificate is self-signed (RFC 5280 §3.2: a self-issued one whose signature its own public key verifies), as its
/// fields say it: issuer and subject are one name, and the authority key identifier names its own key or none
/// (`x509::own_key`). Self-issued alone is not enough: a CA that changes its key certifies the old one with the new, under
/// one name (RFC 5280 §3.2: "Self-issued certificates are generated to support changes in policy or operations"). The
/// signature itself is not verified here.
pub open spec fn self_signed(c: SpecCertInfo) -> bool {
    c.issuer == c.subject && c.own_key
}

/// The certificates `chain_schemes` covers: all but a last, self-signed one (the anchor, RFC 8446 §4.4.2.2:
/// "certificates that are self-signed ... MAY be signed with any algorithm").
pub open spec fn covered(c: Seq<SpecCertInfo>) -> int {
    if c.len() > 0 && self_signed(c.last()) {
        c.len() - 1
    } else {
        c.len() as int
    }
}

/// The certificate after `i` (its issuer, by `order_ok`) has an id-RSASSA-PSS key.
pub open spec fn pss_issuer(c: Seq<SpecCertInfo>, i: int) -> bool {
    i + 1 < c.len() && c[i + 1].spki is RsaPss
}

/// RFC 8446 §4.2.3's SignatureScheme for a certificate signature: ECDSA and PKCS#1 by hash, EdDSA, and RSASSA-PSS as
/// rsa_pss_pss_* under an id-RSASSA-PSS issuer key, else rsa_pss_rsae_*.
pub open spec fn scheme_of(s: SigAlg, pss: bool) -> Option<u16> {
    match s {
        SigAlg::EcdsaSha1 => Some(0x0203u16),
        SigAlg::EcdsaSha256 => Some(0x0403u16),
        SigAlg::EcdsaSha384 => Some(0x0503u16),
        SigAlg::EcdsaSha512 => Some(0x0603u16),
        SigAlg::RsaSha1 => Some(0x0201u16),
        SigAlg::RsaSha256 => Some(0x0401u16),
        SigAlg::RsaSha384 => Some(0x0501u16),
        SigAlg::RsaSha512 => Some(0x0601u16),
        SigAlg::PssSha256 => Some(if pss { 0x0809u16 } else { 0x0804u16 }),
        SigAlg::PssSha384 => Some(if pss { 0x080au16 } else { 0x0805u16 }),
        SigAlg::PssSha512 => Some(if pss { 0x080bu16 } else { 0x0806u16 }),
        SigAlg::Ed25519 => Some(0x0807u16),
        SigAlg::Ed448 => Some(0x0808u16),
        SigAlg::Other => None,
    }
}

#[verifier::opaque]
pub open spec fn schemes_ok(c: Seq<SpecCertInfo>) -> bool {
    forall|i: int| 0 <= i < covered(c) ==> (#[trigger] scheme_of(c[i].sig, pss_issuer(c, i))) is Some
}

#[verifier::opaque]
pub open spec fn schemes(c: Seq<SpecCertInfo>) -> Seq<u16> {
    Seq::new(covered(c) as nat, |i: int| scheme_of(c[i].sig, pss_issuer(c, i))->Some_0)
}

/// The chain's checks against the key's public key `pk`, and its `chain_schemes`.
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2.2
//# The certificate type MUST be X.509v3 [RFC5280], unless explicitly
//# negotiated otherwise (e.g., [RFC7250]).
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2.2
//# the digitalSignature bit MUST be set if the Key Usage extension is
//# present
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2
//# with the exception of the end-entity certificate which
//# MUST be first.
#[verifier::opaque]
pub open spec fn spec_chain(chain: Seq<Seq<u8>>, pk: SpecSpki) -> Result<Seq<u16>, LoadErr> {
    let c = infos(chain);
    if !all_parse(chain) {
        Err(LoadErr::CertFormat)
    } else if !c[0].v3 {
        Err(LoadErr::CertVersion)
    } else if c[0].digital_signature == Some(false) {
        Err(LoadErr::CertKeyUsage)
    } else if c[0].spki != pk {
        Err(LoadErr::CertKeyMismatch)
    } else if !order_ok(c) {
        Err(LoadErr::ChainOrder)
    } else if !schemes_ok(c) {
        Err(LoadErr::CertSignature)
    } else if !cert_chain_ok(chain) {
        Err(LoadErr::ChainSize)
    } else {
        Ok(schemes(c))
    }
}

/// The chain's refusals: each is `spec_chain`'s, the reason it names (`LoadErr`).
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2.2
//# The certificate type MUST be X.509v3 [RFC5280], unless explicitly
//# negotiated otherwise (e.g., [RFC7250]).
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2.2
//# the digitalSignature bit MUST be set if the Key Usage extension is
//# present
pub open spec fn allowed_chain_err(chain: Seq<Seq<u8>>, pk: SpecSpki, e: LoadErr) -> bool {
    spec_chain(chain, pk) == Err::<Seq<u16>, LoadErr>(e)
}

/// The loader's spec: `args` are the arguments after the program name, `files[i]` the contents of the file `args[i]`
/// names (empty when it names none; `crates/os`'s `inputs`).
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2
//# The sender's certificate MUST come in the first
//# CertificateEntry in the list.
pub open spec fn spec_load(args: Seq<Seq<u8>>, files: Seq<Seq<u8>>) -> Result<SpecLoad, LoadErr> {
    match spec_args(args) {
        None => Err(LoadErr::Usage),
        Some(a) => if files.len() != args.len() || !(0 <= a.cert < files.len()) || !(0 <= a.key < files.len()) {
            Err(LoadErr::Usage)
        } else {
            match spec_listen(args, a) {
                None => Err(LoadErr::Address),
                Some(listen) => match spec_certs(files[a.cert]) {
                    None => Err(LoadErr::CertFile),
                    Some(chain) => match spec_keyfile(files[a.key]) {
                        None => Err(LoadErr::KeyFile),
                        Some((kd, kc)) => match spec_key(kd, kc) {
                            Err(e) => Err(e),
                            Ok((key, pk)) => match spec_chain(chain, pk) {
                                Err(e) => Err(e),
                                Ok(cs) => {
                                    let cfg = seq![SpecCertChain { der: chain, chain_schemes: cs, key }];
                                    if !chain_capped(chain) || n_schemes(cfg) > MAX_SCHEMES {
                                        Err(LoadErr::ChainSize)
                                    } else if spec_names(chain[0]).len() == 0 {
                                        Err(LoadErr::CertName)
                                    } else {
                                        Ok(SpecLoad { chains: cfg, listen, names: spec_names(chain[0]) })
                                    }
                                },
                            },
                        },
                    },
                },
            }
        },
    }
}

/// The configuration the operator's bytes decide (design §9.2): `None` exactly when the loader refuses them.
pub open spec fn config_of(args: Seq<Seq<u8>>, files: Seq<Seq<u8>>) -> Option<SpecLoad> {
    match spec_load(args, files) {
        Ok(l) => Some(l),
        Err(_) => None,
    }
}

/// The loader's refusals: each is `spec_load`'s, the reason it names (`LoadErr`).
//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2
//# The sender's certificate MUST come in the first
//# CertificateEntry in the list.
pub open spec fn allowed_load_err(args: Seq<Seq<u8>>, files: Seq<Seq<u8>>, e: LoadErr) -> bool {
    spec_load(args, files) == Err::<SpecLoad, LoadErr>(e)
}

/// Every configuration `config_of` gives is one `build_config` accepts, so `ServerConfig::wf` holds of it.
pub proof fn lemma_config_wf(args: Seq<Seq<u8>>, files: Seq<Seq<u8>>)
    requires
        config_of(args, files) is Some,
    ensures
        config_of(args, files)->Some_0.chains.len() == 1,
        chain_wf(config_of(args, files)->Some_0.chains[0]),
{
    let a = spec_args(args)->Some_0;
    let chain = spec_certs(files[a.cert])->Some_0;
    let (kd, kc) = spec_keyfile(files[a.key])->Some_0;
    let (key, pk) = spec_key(kd, kc)->Ok_0;
    lemma_key_wf(kd, kc);
    lemma_chain_ok(chain, pk);
}

/// `spec_chain` accepts only chains that fit (`cert_chain_ok`).
pub proof fn lemma_chain_ok(chain: Seq<Seq<u8>>, pk: SpecSpki)
    requires
        spec_chain(chain, pk) is Ok,
    ensures
        cert_chain_ok(chain),
{
    reveal(spec_chain);
}

/// `spec_key`'s keys are well formed (`key_wf`; for RSA through the certificate, `lemma_rsa_wf`).
pub proof fn lemma_key_wf(kd: Seq<u8>, kc: Option<Seq<u8>>)
    requires
        spec_key(kd, kc) is Ok,
    ensures
        key_wf(spec_key(kd, kc)->Ok_0.0),
{
    reveal(spec_key);
    match spec_pkcs8(kd) {
        Some(SpecKeyDer::Rsa { n, e, d, p, q }) => {
            let k = spec_key_cert(kc->Some_0)->Some_0;
            lemma_rsa_wf(n, e, d, p, q, k.kp, k.kq, k.nodes);
        },
        _ => {},
    }
}

// =====================================================================================================================
// The loader: each fn equals its spec
// =====================================================================================================================

/// The parsed chain's fields, from the ranges `parse_all` found.
pub open spec fn cinfo(chain: Seq<Vec<u8>>, v: Seq<CertInfo>) -> Seq<SpecCertInfo> {
    Seq::new(v.len(), |j: int| v[j]@.info(chain[j]@))
}

/// The ranges lie in their certificates.
pub open spec fn ranges_wf(chain: Seq<Vec<u8>>, v: Seq<CertInfo>) -> bool {
    &&& v.len() == chain.len()
    &&& forall|j: int| 0 <= j < v.len() ==> cert_wf((#[trigger] v[j])@, chain[j]@.len() as int)
}

/// The public key a certificate must hold (`SpecSpki`'s P256 and Rsa forms).
pub enum PubKey {
    P256([u8; 65]),
    Rsa(Vec<u8>, Vec<u8>),
}

impl View for PubKey {
    type V = SpecSpki;

    open spec fn view(&self) -> SpecSpki {
        match self {
            PubKey::P256(q) => SpecSpki::P256 { point: q@ },
            PubKey::Rsa(n, e) => SpecSpki::Rsa { n: n@, e: e@ },
        }
    }
}

pub open spec fn opt_view(o: Option<Vec<u8>>) -> Option<Seq<u8>> {
    match o {
        None => None,
        Some(v) => Some(v@),
    }
}

// =====================================================================================================================
// The loader's work (SH-COST, ruling SHL-R1: a Ghost<nat> return, one unit per loop iteration, std linear ops charged
// their length). Boot time only, but linear in the operator's bytes apart from the RSA key checks and `build_config`.
// =====================================================================================================================

/// The octets of the byte strings.
pub open spec fn tot(s: Seq<Seq<u8>>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        tot(s.drop_last()) + s.last().len()
    }
}

pub proof fn lemma_tot_ge(s: Seq<Seq<u8>>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        s[i].len() <= tot(s),
    decreases s.len(),
{
    if i < s.len() - 1 {
        assert(s.drop_last()[i] == s[i]);
        lemma_tot_ge(s.drop_last(), i);
    }
}

/// A prefix of the strings has at most their octets.
pub proof fn lemma_tot_mono(s: Seq<Seq<u8>>, i: int)
    requires
        0 <= i <= s.len(),
    ensures
        tot(s.take(i)) <= tot(s),
    decreases s.len(),
{
    if i == s.len() {
        assert(s.take(i) =~= s);
    } else {
        lemma_tot_mono(s.drop_last(), i);
        assert(s.drop_last().take(i) =~= s.take(i));
    }
}

/// The first `i + 1` strings take the first `i`'s octets and string `i`'s.
pub proof fn lemma_tot_take(s: Seq<Seq<u8>>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        tot(s.take(i + 1)) == tot(s.take(i)) + s[i].len(),
{
    assert(s.take(i + 1).drop_last() =~= s.take(i));
    assert(s.take(i + 1).last() == s[i]);
}

/// The block list's octets: its derived strings and their count are within the PEM input's size.
/// A block labelled as a certificate is at least 12 of its file's octets.
proof fn lemma_labels(sb: Seq<SpecPemBlock>)
    requires
        forall|j: int| 0 <= j < sb.len() ==> (#[trigger] sb[j]).label == l_cert(),
    ensures
        12 * sb.len() <= pem_out_size(sb),
    decreases sb.len(),
{
    if sb.len() > 0 {
        assert forall|j: int| 0 <= j < sb.drop_last().len() implies (#[trigger] sb.drop_last()[j]).label == l_cert() by {
            assert(sb.drop_last()[j] == sb[j]);
        }
        lemma_labels(sb.drop_last());
        assert(sb.last().label.len() == 11);
    }
}

proof fn lemma_tot_der(sb: Seq<SpecPemBlock>)
    ensures
        tot(sb.map_values(|b: SpecPemBlock| b.der)) + sb.len() <= pem_out_size(sb),
    decreases sb.len(),
{
    if sb.len() > 0 {
        lemma_tot_der(sb.drop_last());
        assert(sb.drop_last().map_values(|b: SpecPemBlock| b.der) =~= sb.map_values(|b: SpecPemBlock| b.der).drop_last());
    }
}

/// A block's DER is within the blocks' size.
proof fn lemma_out_size_der(sb: Seq<SpecPemBlock>, i: int)
    requires
        0 <= i < sb.len(),
    ensures
        sb[i].der.len() + 1 <= pem_out_size(sb),
    decreases sb.len(),
{
    if i < sb.len() - 1 {
        assert(sb.drop_last()[i] == sb[i]);
        lemma_out_size_der(sb.drop_last(), i);
    }
}

/// A prefix of the blocks is within their size.
proof fn lemma_out_size_take(sb: Seq<SpecPemBlock>, i: int)
    requires
        0 <= i <= sb.len(),
    ensures
        pem_out_size(sb.take(i)) <= pem_out_size(sb),
    decreases sb.len(),
{
    if i == sb.len() {
        assert(sb.take(i) =~= sb);
    } else {
        lemma_out_size_take(sb.drop_last(), i);
        assert(sb.drop_last().take(i) =~= sb.take(i));
    }
}

/// One more block.
proof fn lemma_out_size_take_step(sb: Seq<SpecPemBlock>, i: int)
    requires
        0 <= i < sb.len(),
    ensures
        pem_out_size(sb.take(i + 1)) == pem_out_size(sb.take(i)) + 1 + sb[i].label.len() + sb[i].der.len(),
{
    assert(sb.take(i + 1).drop_last() =~= sb.take(i));
    assert(sb.take(i + 1).last() == sb[i]);
}

/// The octets of an optional string.
pub open spec fn opt_len(o: Option<Seq<u8>>) -> nat {
    match o {
        None => 0,
        Some(v) => v.len(),
    }
}

/// `check_nodes` (`lemma_c_check_nodes_der`): at most 2^38 L + 2^13 L^2 for a certificate of L octets.
pub open spec fn c_pratt(l: nat) -> nat {
    274877906944 * l + 8192 * l * l
}

/// `key_x`'s work on a key of m octets in the key file's two blocks: `pkcs8`, then P-256's public key, or the RSA
/// key's checks (`key_cert`, `rsa_arith_ok` at most 64 m^2, the Pratt certificates, the two listings, the copies).
pub open spec fn c_key(m: nat) -> nat {
    c_p256_public_key() + 79 * m + 24 + 84 * m * m + c_pratt(m)
}

/// The single chain the loader hands `build_config` (`spec_load`'s `cfg`), empty where an earlier check refused.
pub open spec fn cfg_cand(args: Seq<Seq<u8>>, files: Seq<Seq<u8>>) -> Seq<SpecCertChain> {
    match spec_args(args) {
        None => Seq::empty(),
        Some(a) => if files.len() != args.len() || !(0 <= a.cert < files.len()) || !(0 <= a.key < files.len()) {
            Seq::empty()
        } else {
            match spec_certs(files[a.cert]) {
                None => Seq::empty(),
                Some(chain) => match spec_keyfile(files[a.key]) {
                    None => Seq::empty(),
                    Some((kd, kc)) => match spec_key(kd, kc) {
                        Err(_) => Seq::empty(),
                        Ok((key, pk)) => match spec_chain(chain, pk) {
                            Err(_) => Seq::empty(),
                            Ok(cs) => seq![SpecCertChain { der: chain, chain_schemes: cs, key }],
                        },
                    },
                },
            }
        },
    }
}

/// `load`'s work on the operator's arguments and files: linear in their octets (each parser's linear constant, the
/// copies and the key's wipes), the RSA key's checks at `c_key` of the key file's octets, and `build_config` of the chain it builds.
pub open spec fn c_load(args: Seq<Seq<u8>>, files: Seq<Seq<u8>>) -> nat {
    12 * args.len() + 6 * tot(args) + 4 + 43 * tot(files) + 30 + c_key(2 * tot(files)) + 874 * tot(files) + 1
        + c_build_config(cfg_cand(args, files))
}

proof fn lemma_c_key_mono(m: nat, m2: nat)
    requires
        m <= m2,
    ensures
        c_key(m) <= c_key(m2),
{
    lemma_mul_le2(m, m, m2, m2);
    assert(84 * m * m == 84 * (m * m)) by (nonlinear_arith);
    assert(84 * m2 * m2 == 84 * (m2 * m2)) by (nonlinear_arith);
    assert(8192 * m * m == 8192 * (m * m)) by (nonlinear_arith);
    assert(8192 * m2 * m2 == 8192 * (m2 * m2)) by (nonlinear_arith);
}

proof fn lemma_c_key_lb(m: nat)
    ensures
        c_key(m) >= c_p256_public_key() + 79 * m + 24,
{
    assert(84 * m * m >= 0) by (nonlinear_arith);
    assert(8192 * m * m >= 0) by (nonlinear_arith);
}

/// `rsa_judged`'s work: the arithmetic, the Pratt certificates with the two listings, the certificate's wipe. `a` and `c`
/// are the octets of the key's DER and of its certificate's.
#[verifier::opaque]
spec fn c_judged(a: nat, c: nat) -> nat {
    c + 64 * (a + c) * (a + c) + c_pratt(c) + 2 * (11 * c + 10 * c * a)
}

proof fn lemma_c_judged(a: nat, c: nat, w2: nat, wp: nat, wk: nat)
    requires
        w2 <= 64 * (a + c) * (a + c),
        wp <= c_pratt(c) + 2 * (11 * c + 10 * c * a),
        wk <= c,
    ensures
        w2 + wp + wk <= c_judged(a, c),
{
    reveal(c_judged);
}

proof fn lemma_c_judged_arith(a: nat, c: nat, w2: nat, wk: nat)
    requires
        w2 <= 64 * (a + c) * (a + c),
        wk <= c,
    ensures
        w2 + wk <= c_judged(a, c),
{
    reveal(c_judged);
    assert(10 * c * a >= 0) by (nonlinear_arith);
    assert(8192 * c * c >= 0) by (nonlinear_arith);
}

/// `key_x`'s parts add up to `c_key`: `pkcs8`, `key_cert`, `rsa_judged`, the copies.
proof fn lemma_c_key_rsa(a: nat, c: nat, w0: nat, w1: nat, wp: nat, wx: nat)
    requires
        w0 <= 26 * a + 24,
        w1 <= 30 * c,
        wp <= c_judged(a, c),
        wx <= 3 * a,
    ensures
        w0 + w1 + wp + wx <= c_key(a + c),
{
    reveal(c_judged);
    let m = a + c;
    lemma_mul_le2(c, c, m, m);
    lemma_mul_le2(c, a, m, m);
    assert(64 * m * m == 64 * (m * m)) by (nonlinear_arith);
    assert(10 * c * a == 10 * (c * a)) by (nonlinear_arith);
    assert(84 * m * m == 84 * (m * m)) by (nonlinear_arith);
    assert(8192 * c * c == 8192 * (c * c)) by (nonlinear_arith);
    assert(8192 * m * m == 8192 * (m * m)) by (nonlinear_arith);
}

/// `rsa_arith_ok`'s work at the key file's octets (`a` in the PRIVATE KEY block, `cb` in the RSA KEY CERTIFICATE).
proof fn lemma_rsa_arith_bound(n: Seq<u8>, e: Seq<u8>, d: Seq<u8>, p: Seq<u8>, q: Seq<u8>, kc: &KeyCert, a: nat, cb: nat)
    requires
        n.len() + e.len() + d.len() + p.len() + q.len() <= a,
        kc_size(*kc) <= cb,
    ensures
        c_rsa_arith_ok(n.len(), e.len(), d.len(), p.len(), q.len(), kc.kp@.len(), kc.kq@.len()) <= 64 * (a + cb) * (a
            + cb),
{
    lemma_kc_pq_le(kc);
    lemma_c_rsa_arith_ok(n.len(), e.len(), d.len(), p.len(), q.len(), kc.kp@.len(), kc.kq@.len());
    let l = n.len() + e.len() + d.len() + p.len() + q.len() + kc.kp@.len() + kc.kq@.len();
    lemma_mul_le2(l, l, a + cb, a + cb);
    assert(64 * l * l == 64 * (l * l)) by (nonlinear_arith);
    assert(64 * (a + cb) * (a + cb) == 64 * ((a + cb) * (a + cb))) by (nonlinear_arith);
}

/// The Pratt certificates' checks' work against the RSA KEY CERTIFICATE's octets.
proof fn lemma_primes_bound(kc: &KeyCert, cb: Seq<u8>, lp: nat, lq: nat, a: nat)
    requires
        spec_key_cert(cb) == Some(kc@),
        kc.wf(),
        lp <= a,
        lq <= a,
    ensures
        c_check_nodes(shape(kc.nodes@, kc.fs@, kc.nf@)) + c_listed_in(q_lens(kc.nodes@), kc.nodes@.len(), lp)
            + c_listed_in(q_lens(kc.nodes@), kc.nodes@.len(), lq) <= c_pratt(cb.len()) + 2 * (11 * cb.len() + 10
            * cb.len() * a),
{
    lemma_c_check_nodes_der(kc.nodes@, kc.fs@, kc.nf@, cb);
    lemma_c_listed_der(kc.nodes@, kc.fs@, kc.nf@, cb, lp);
    lemma_c_listed_der(kc.nodes@, kc.fs@, kc.nf@, cb, lq);
    lemma_mul_le2(cb.len(), lp, cb.len(), a);
    lemma_mul_le2(cb.len(), lq, cb.len(), a);
    assert(10 * cb.len() * lp == 10 * (cb.len() * lp)) by (nonlinear_arith);
    assert(10 * cb.len() * lq == 10 * (cb.len() * lq)) by (nonlinear_arith);
    assert(10 * cb.len() * a == 10 * (cb.len() * a)) by (nonlinear_arith);
}

/// `a[s1..e1] == b[s2..e2]`, at most one unit per octet compared.
fn cross_eq(a: &[u8], s1: usize, e1: usize, b: &[u8], s2: usize, e2: usize) -> (r: (bool, Ghost<nat>))
    requires
        s1 <= e1 <= a@.len(),
        s2 <= e2 <= b@.len(),
    ensures
        r.0 == (a@.subrange(s1 as int, e1 as int) == b@.subrange(s2 as int, e2 as int)),
        r.1@ <= e1 - s1,
{
    if e1 - s1 != e2 - s2 {
        proof {
            assert(a@.subrange(s1 as int, e1 as int).len() != b@.subrange(s2 as int, e2 as int).len());
        }
        return (false, Ghost(0));
    }
    let ghost mut work: nat = 0;
    let mut k: usize = 0;
    while k < e1 - s1
        invariant
            s1 <= e1 <= a@.len(),
            s2 <= e2 <= b@.len(),
            e1 - s1 == e2 - s2,
            k <= e1 - s1,
            forall|j: int| 0 <= j < k ==> #[trigger] a@[s1 + j] == b@[s2 + j],
            work == k,
        decreases e1 - s1 - k,
    {
        if a[s1 + k] != b[s2 + k] {
            proof {
                assert(a@.subrange(s1 as int, e1 as int)[k as int] != b@.subrange(s2 as int, e2 as int)[k as int]);
                work = work + 1;
            }
            return (false, Ghost(work));
        }
        proof {
            work = work + 1;
        }
        k += 1;
    }
    proof {
        assert forall|j: int| 0 <= j < e1 - s1 implies a@.subrange(s1 as int, e1 as int)[j] == b@.subrange(
            s2 as int,
            e2 as int,
        )[j] by {
            assert(a@[s1 + j] == b@[s2 + j]);
        }
        assert(a@.subrange(s1 as int, e1 as int) =~= b@.subrange(s2 as int, e2 as int));
    }
    (true, Ghost(work))
}

/// `b == l` for a label constant, at most |l| units.
fn label_is(b: &Vec<u8>, l: &[u8]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == (b@ == l@),
        r.1@ <= l@.len(),
{
    let (r, Ghost(w)) = bytes_eq(b.as_slice(), 0, b.len(), l);
    proof {
        assert(b@.subrange(0, b@.len() as int) =~= b@);
    }
    (r, Ghost(w))
}

fn l_cert_x() -> (r: [u8; 11])
    ensures
        r@ == l_cert(),
{
    let r: [u8; 11] = [0x43, 0x45, 0x52, 0x54, 0x49, 0x46, 0x49, 0x43, 0x41, 0x54, 0x45];
    proof {
        assert(r@ =~= l_cert());
    }
    r
}

fn l_key_x() -> (r: [u8; 11])
    ensures
        r@ == l_key(),
{
    let r: [u8; 11] = [0x50, 0x52, 0x49, 0x56, 0x41, 0x54, 0x45, 0x20, 0x4b, 0x45, 0x59];
    proof {
        assert(r@ =~= l_key());
    }
    r
}

fn l_rsa_x() -> (r: [u8; 19])
    ensures
        r@ == l_rsa(),
{
    let r: [u8; 19] = [
        0x52, 0x53, 0x41, 0x20, 0x4b, 0x45, 0x59, 0x20, 0x43, 0x45, 0x52, 0x54, 0x49, 0x46, 0x49, 0x43, 0x41, 0x54, 0x45,
    ];
    proof {
        assert(r@ =~= l_rsa());
    }
    r
}

/// The listen address the arguments name (`spec_listen` after `spec_args`), or `None` when the loader would refuse
/// them for `Usage` or `Address`: what the adapter binds before `boot`. Its work: `args`' and `addr`'s.
pub fn listen(argv: &[Vec<u8>], Tracked(bu): Tracked<&mut Budget>) -> (r: (Option<Addr>, Ghost<nat>))
    requires
        old(bu).n() >= 6 * tot(argv@.map_values(|v: Vec<u8>| v@)) + 4,
    ensures
        r.0 == match spec_args(argv@.map_values(|v: Vec<u8>| v@)) {
            None => None,
            Some(a) => spec_listen(argv@.map_values(|v: Vec<u8>| v@), a),
        },
        0 <= old(bu).n() - final(bu).n() <= r.1@,
        r.1@ <= 12 * argv@.len() + 6 * tot(argv@.map_values(|v: Vec<u8>| v@)) + 4,
{
    let (a, Ghost(w0)) = args(argv);
    match a {
        None => (None, Ghost(w0)),
        Some(a) => {
            let x = listen_x(argv, &a, Tracked(bu));
            (x, Ghost((w0 + (old(bu).n() - bu.n())) as nat))
        },
    }
}

fn listen_x(argv: &[Vec<u8>], a: &Args, Tracked(bu): Tracked<&mut Budget>) -> (r: Option<Addr>)
    requires
        old(bu).n() >= 6 * tot(argv@.map_values(|v: Vec<u8>| v@)) + 4,
    ensures
        r == spec_listen(argv@.map_values(|v: Vec<u8>| v@), a@),
        0 <= old(bu).n() - final(bu).n() <= 6 * tot(argv@.map_values(|v: Vec<u8>| v@)) + 4,
{
    reveal(spec_listen);
    match a.addr {
        None => Some(default_listen()),
        Some(i) => if i < argv.len() {
            proof {
                assert(argv@.map_values(|v: Vec<u8>| v@)[i as int] == argv@[i as int]@);
                lemma_tot_ge(argv@.map_values(|v: Vec<u8>| v@), i as int);
            }
            addr(argv[i].as_slice(), Tracked(bu))
        } else {
            None
        },
    }
}

fn certs_x(f: &[u8], Tracked(lv): Tracked<&mut Live>) -> (r: (Option<Vec<Vec<u8>>>, Ghost<nat>))
    requires
        sized(),
    ensures
        match r.0 {
            None => spec_certs(f@) is None,
            Some(v) => spec_certs(f@) == Some(v.deep_view()) && v@.len() >= 1 && v@.len() <= f@.len() && tot(
                v.deep_view(),
            ) <= f@.len() && 12 * v@.len() <= f@.len(),
        },
        r.1@ <= 24 * f@.len(),
        within(*old(lv), *final(lv), m_pem(f@.len()) + 3 * f@.len(), m_pem(f@.len()) + 3 * f@.len()),
{
    reveal(spec_certs);
    // the certificate file is public: nothing here is wiped
    let mut bs: Vec<PemBlock> = Vec::new();
    let (ok, Ghost(w0)) = pem(f, &mut bs, Tracked(lv));
    if !ok {
        return (None, Ghost(w0));
    }
    let ghost sb = bs.deep_view();
    let ghost mut work: nat = w0;
    if bs.len() == 0 {
        proof {
            assert(sb.len() == 0);
        }
        return (None, Ghost(work));
    }
    let lc = l_cert_x();
    // a certificate's block is 12 of the file's octets (`lemma_labels`), so no push goes past this; and the list, which the
    // configuration keeps, has no more room than it has blocks (`ServerConfig::mem_len`)
    let most = f.len() / 12;
    let mut out: Vec<Vec<u8>> = room(if bs.len() < most { bs.len() } else { most }, Ghost(24), Tracked(lv));
    let mut i: usize = 0;
    proof {
        assert(sb.take(0) =~= Seq::<SpecPemBlock>::empty());
        lemma_out_size_take(sb, bs.len() as int);
    }
    while i < bs.len()
        invariant
            within(*old(lv), *lv, m_pem(f@.len()) + 2 * f@.len() + pem_out_size(sb.take(i as int)), m_pem(f@.len()) + 2 * f@.len() + pem_out_size(sb.take(i as int))),
            sb == bs.deep_view(),
            spec_pem(f@) == Some(sb),
            lc@ == l_cert(),
            i <= bs@.len(),
            out@.len() == i,
            forall|j: int| 0 <= j < i ==> (#[trigger] sb[j]).label == l_cert(),
            forall|j: int| 0 <= j < i ==> (#[trigger] out@[j])@ == sb[j].der,
            w0 <= 12 * f@.len(),
            pem_out_size(sb) <= f@.len(),
            work <= w0 + 12 * pem_out_size(sb.take(i as int)),
        decreases bs@.len() - i,
    {
        proof {
            assert(sb[i as int] == bs@[i as int]@);
            lemma_labels(sb.take(i as int));
            lemma_out_size_take_step(sb, i as int);
            lemma_out_size_take(sb, i as int + 1);
            lemma_out_size_take(sb, i as int);
        }
        let (is_c, Ghost(w1)) = label_is(&bs[i].label, &lc);
        if !is_c {
            proof {
                reveal(spec_certs);
                assert(sb[i as int].label != l_cert());
                work = work + 1 + w1;
            }
            return (None, Ghost(work));
        }
        out.push(copy(bs[i].der.as_slice(), Tracked(lv)));
        proof {
            work = work + 1 + w1 + bs@[i as int].der@.len();
            assert(bs@[i as int].der@ == sb[i as int].der);
        }
        i += 1;
    }
    proof {
        assert(out@.len() == sb.len());
        assert forall|j: int| 0 <= j < sb.len() implies out.deep_view()[j] == sb.map_values(|b: SpecPemBlock| b.der)[j] by {
            assert(out@[j]@ == sb[j].der);
        }
        assert(out.deep_view() =~= sb.map_values(|b: SpecPemBlock| b.der));
        assert(sb.take(bs@.len() as int) =~= sb);
        lemma_tot_der(sb);
        lemma_labels(sb);
    }
    (Some(out), Ghost(work))
}

/// The key file's octets as the loader holds them: the PEM blocks, the key's DER and its certificate's. They are `load`'s:
/// `load_back` leaves them zeroed however it ends. No field is an enum: the secret-reach check would take its tag for a
/// secret, and with it every branch on what is read from here. A file of one block holds no certificate (`lone`).
struct Held {
    bs: Vec<PemBlock>,
    kd: Vec<u8>,
    kc: Vec<u8>,
}

/// Nothing of the key file is left.
spec fn held_wiped(h: Held) -> bool {
    &&& blocks_wiped(h.bs@)
    &&& wiped(h.kd@)
    &&& wiped(h.kc@)
}

/// Nothing has been read yet.
spec fn held_new(h: Held) -> bool {
    h.bs@.len() == 0 && h.kd@.len() == 0 && h.kc@.len() == 0
}

/// An octet of the key's DER, or of its certificate's, is refused.
proof fn lemma_held_wiped_rejects(h: Held, i: int)
    requires
        0 <= i < h.kd@.len() && h.kd@[i] != 0 || 0 <= i < h.kc@.len() && h.kc@[i] != 0,
    ensures
        !held_wiped(h),
{
}

/// The key file's DER and its certificate's (`spec_keyfile`) into `h`. The blocks are zeroed however it ends, and a
/// refused file leaves nothing at all.
fn keyfile_x(f: &[u8], h: &mut Held, Tracked(lv): Tracked<&mut Live>) -> (r: (bool, Ghost<nat>))
    requires
        sized(),
        held_new(*old(h)),
    ensures
        r.0 ==> spec_keyfile(f@) == Some((final(h).kd@, cert_of(final(h).kc@, final(h).bs@.len() == 1)))
            && final(h).kd@.len() + final(h).kc@.len() <= 2 * f@.len(),
        !r.0 ==> spec_keyfile(f@) is None && held_wiped(*final(h)),
        blocks_wiped(final(h).bs@),
        r.0 && final(h).bs@.len() == 1 ==> final(h).kc@.len() == 0,
        r.1@ <= 15 * f@.len() + 30,
        within(*old(lv), *final(lv), m_pem(f@.len()) + 2 * f@.len(), m_pem(f@.len()) + 2 * f@.len()),
{
    reveal(spec_keyfile);
    let (ok, Ghost(w0)) = pem(f, &mut h.bs, Tracked(lv));
    if !ok {
        assert(h.kd@ =~= zeroed(0) && h.kc@ =~= zeroed(0));
        return (false, Ghost(w0));
    }
    let ghost sb = h.bs.deep_view();
    let lk = l_key_x();
    let lr = l_rsa_x();
    let ghost mut w1: nat = 0;
    let n = h.bs.len();
    let mut r = false;
    if n == 1 || n == 2 {
        proof {
            assert(sb[0] == h.bs@[0]@);
            lemma_out_size_der(sb, 0);
        }
        let (is_k, Ghost(w)) = label_is(&h.bs[0].label, &lk);
        proof {
            w1 = w;
        }
        if is_k && n == 1 {
            proof {
                w1 = w1 + h.bs[0].der@.len();
            }
            h.kd = copy(h.bs[0].der.as_slice(), Tracked(lv));
            r = true;
        } else if is_k {
            proof {
                assert(sb[1] == h.bs@[1]@);
                lemma_out_size_der(sb, 1);
            }
            let (is_r, Ghost(w)) = label_is(&h.bs[1].label, &lr);
            proof {
                w1 = w1 + w;
            }
            if is_r {
                proof {
                    w1 = w1 + h.bs[0].der@.len() + h.bs[1].der@.len();
                }
                h.kd = copy(h.bs[0].der.as_slice(), Tracked(lv));
                h.kc = copy(h.bs[1].der.as_slice(), Tracked(lv));
                r = true;
            }
        }
    }
    // the blocks' octets are the key's (tr-43): the copies picked are the caller's to forget
    let Ghost(w2) = forget_blocks(&mut h.bs);
    assert(!r ==> h.kd@ =~= zeroed(0) && h.kc@ =~= zeroed(0));
    (r, Ghost(w0 + w1 + w2))
}

proof fn lemma_rsa_err_prim(kd: Seq<u8>, n: Seq<u8>, e: Seq<u8>, d: Seq<u8>, p: Seq<u8>, q: Seq<u8>, c: Seq<u8>)
    requires
        spec_pkcs8(kd) == Some(SpecKeyDer::Rsa { n, e, d, p, q }),
        spec_key_cert(c) is None,
    ensures
        allowed_key_err(kd, Some(c), LoadErr::RsaPrimality),
{
    reveal(spec_key);
}

proof fn lemma_rsa_err_arith(kd: Seq<u8>, n: Seq<u8>, e: Seq<u8>, d: Seq<u8>, p: Seq<u8>, q: Seq<u8>, c: Seq<u8>, k: SpecKeyCert)
    requires
        spec_pkcs8(kd) == Some(SpecKeyDer::Rsa { n, e, d, p, q }),
        spec_key_cert(c) == Some(k),
        !rsa_arith(n, e, d, p, q, k.kp, k.kq),
    ensures
        allowed_key_err(kd, Some(c), LoadErr::RsaKey),
{
    reveal(spec_key);
}

proof fn lemma_rsa_err_primes(kd: Seq<u8>, n: Seq<u8>, e: Seq<u8>, d: Seq<u8>, p: Seq<u8>, q: Seq<u8>, c: Seq<u8>, k: SpecKeyCert)
    requires
        spec_pkcs8(kd) == Some(SpecKeyDer::Rsa { n, e, d, p, q }),
        spec_key_cert(c) == Some(k),
        rsa_arith(n, e, d, p, q, k.kp, k.kq),
        !rsa_primes(k.nodes, p, q),
    ensures
        allowed_key_err(kd, Some(c), LoadErr::RsaPrimality),
{
    reveal(spec_key);
}

/// The parts of a key `rsa_arith` takes: none longer than n, and n of at most `RSA_PART` octets.
#[verifier::opaque]
spec fn part_lens(n: Seq<u8>, e: Seq<u8>, d: Seq<u8>, p: Seq<u8>, q: Seq<u8>) -> bool {
    &&& d.len() <= n.len() <= RSA_PART
    &&& e.len() <= n.len()
    &&& p.len() <= n.len()
    &&& q.len() <= n.len()
}

/// `key_rsa`'s second part: the Pratt certificates check, and p and q are among their primes.
#[verifier::spinoff_prover]
fn rsa_primes_x(kcert: &KeyCert, p: &Vec<u8>, q: &Vec<u8>, Ghost(cb): Ghost<Seq<u8>>, Ghost(a): Ghost<nat>, Tracked(lv): Tracked<&mut Live>) -> (r: (
    bool,
    Ghost<nat>,
))
    requires
        forall|j: int| 0 <= j < kcert.nodes@.len() ==> (#[trigger] kcert.nodes@[j]).q@.len() <= cb.len(),
        spec_key_cert(cb) == Some(kcert@),
        kcert.wf(),
        p@.len() <= a,
        q@.len() <= a,
    ensures
        r.0 == rsa_primes(kcert@.nodes, p@, q@),
        r.1@ <= c_pratt(cb.len()) + 2 * (11 * cb.len() + 10 * cb.len() * a),
        within(*old(lv), *final(lv), 0nat, 3 * cb.len() + 3 * a + 12_000),
{
    // the key checks are CT roots: each runs whole, and only the combined verdict is branched on
    let (nodes, Ghost(w3)) = check_nodes(kcert.nodes.as_slice(), kcert.fs.as_slice(), kcert.nf.as_slice(), Ghost(cb.len()), Tracked(lv));
    let (p_in, Ghost(w4)) = prime_listed(kcert.nodes.as_slice(), p.as_slice(), Ghost(cb.len()), Tracked(lv));
    let (q_in, Ghost(w5)) = prime_listed(kcert.nodes.as_slice(), q.as_slice(), Ghost(cb.len()), Tracked(lv));
    proof {
        lemma_listed_view(kcert.nodes@, kcert.fs@, kcert.nf@, os2ip(p@));
        lemma_listed_view(kcert.nodes@, kcert.fs@, kcert.nf@, os2ip(q@));
        lemma_primes_bound(kcert, cb, p@.len(), q@.len(), a);
    }
    (nodes & p_in & q_in, Ghost(w3 + w4 + w5))
}

/// The certificate's judgement: the arithmetic clauses, then the primes. `kcert` is the caller's, and is zeroed however
/// this ends (tr-43): it names p and q.
#[verifier::spinoff_prover]
fn rsa_judged(kcert: &mut KeyCert, n: &Vec<u8>, e: &Vec<u8>, d: &Vec<u8>, p: &Vec<u8>, q: &Vec<u8>, Ghost(c): Ghost<Seq<u8>>, Ghost(kd): Ghost<Seq<u8>>, Tracked(lv): Tracked<&mut Live>) -> (r: (
    Result<(), LoadErr>,
    Ghost<nat>,
))
    requires
        forall|j: int| 0 <= j < old(kcert).nodes@.len() ==> (#[trigger] old(kcert).nodes@[j]).q@.len() <= c.len(),
        spec_pkcs8(kd) == Some(SpecKeyDer::Rsa { n: n@, e: e@, d: d@, p: p@, q: q@ }),
        n@.len() + e@.len() + d@.len() + p@.len() + q@.len() <= kd.len(),
        spec_key_cert(c) == Some(old(kcert)@),
        old(kcert).wf(),
        kc_size(*old(kcert)) <= c.len(),
    ensures
        cert_forgotten(*final(kcert), *old(kcert)),
        match r.0 {
            Ok(_) => rsa_arith(n@, e@, d@, p@, q@, old(kcert)@.kp, old(kcert)@.kq) && rsa_primes(old(kcert)@.nodes, p@, q@)
                && part_lens(n@, e@, d@, p@, q@),
            Err(x) => allowed_key_err(kd, Some(c), x),
        },
        r.1@ <= c_judged(kd.len(), c.len()),
        within(*old(lv), *final(lv), 0nat, 3 * c.len() + 3 * kd.len() + 14_100),
{
    hide(c_rsa_arith_ok);
    let (arith, Ghost(w2)) = rsa_arith_ok(n, e, d, p, q, &kcert.kp, &kcert.kq, Tracked(lv));
    proof {
        lemma_rsa_arith_bound(n@, e@, d@, p@, q@, kcert, kd.len(), c.len());
    }
    if !arith {
        proof {
            lemma_rsa_err_arith(kd, n@, e@, d@, p@, q@, c, kcert@);
        }
        let Ghost(wz) = forget_cert(kcert);
        proof {
            lemma_c_judged_arith(kd.len(), c.len(), w2, wz);
        }
        return (Err(LoadErr::RsaKey), Ghost(w2 + wz));
    }
    proof {
        reveal(part_lens);
    }
    let (primes, Ghost(wp)) = rsa_primes_x(kcert, p, q, Ghost(c), Ghost(kd.len()), Tracked(lv));
    let Ghost(wk) = forget_cert(kcert);
    proof {
        lemma_c_judged(kd.len(), c.len(), w2, wp, wk);
    }
    if !primes {
        proof {
            lemma_rsa_err_primes(kd, n@, e@, d@, p@, q@, c, old(kcert)@);
        }
        return (Err(LoadErr::RsaPrimality), Ghost(w2 + wp + wk));
    }
    (Ok(()), Ghost(w2 + wp + wk))
}

/// `key_rsa`'s last part: d at n's length, the copies. d, p and q are the caller's, and
/// are zeroed.
fn rsa_make(n: Vec<u8>, e: Vec<u8>, d: &mut Vec<u8>, p: &mut Vec<u8>, q: &mut Vec<u8>, Ghost(a): Ghost<nat>, Tracked(lv): Tracked<&mut Live>) -> (r: (
    SigningKey,
    PubKey,
    Ghost<nat>,
))
    requires
        n@.len() + e@.len() + old(d)@.len() + old(p)@.len() + old(q)@.len() <= a,
        part_lens(n@, e@, old(d)@, old(p)@, old(q)@),
    ensures
        final(d)@ == zeroed(old(d)@.len()),
        final(p)@ == zeroed(old(p)@.len()),
        final(q)@ == zeroed(old(q)@.len()),
        r.0.parts_small(),
        r.0@ == SpecSigningKey::Rsa(SpecRsaKey(key_spec(n@, e@, old(d)@, old(p)@, old(q)@))),
        r.1@ == (SpecSpki::Rsa { n: n@, e: e@ }),
        r.0.octets() <= a,
        r.2@ <= 3 * a,
        within(*old(lv), *final(lv), 2 * a, 2 * a),
{
    proof {
        reveal(part_lens);
    }
    let (dp, Ghost(w6)) = crate::load::big::pad(d, n.len(), Tracked(lv));
    let pk = PubKey::Rsa(copy(n.as_slice(), Tracked(lv)), copy(e.as_slice(), Tracked(lv)));
    let ghost wc = n@.len() + e@.len();
    let (kp, kq) = (copy(p.as_slice(), Tracked(lv)), copy(q.as_slice(), Tracked(lv)));
    let ghost wk = p@.len() + q@.len();
    // the key holds its own copies (tr-43)
    let Ghost(z0) = forget(d);
    let Ghost(z1) = forget(p);
    let Ghost(z2) = forget(q);
    (SigningKey::Rsa(RsaKey(RsaPrivateKey { n, e, d: dp, p: kp, q: kq })), pk, Ghost(w6 + wc + wk + z0 + z1 + z2))
}

/// The key file's certificate, if it holds one.
spec fn cert_of(c: Seq<u8>, lone: bool) -> Option<Seq<u8>> {
    if lone {
        None
    } else {
        Some(c)
    }
}

/// `key_rsa_in`'s judgement: the certificate read, then `rsa_judged`. Nothing of the key is copied. An accepted key is
/// what `spec_key` says of these parts. The work of the reading and of the judgement come apart, as `lemma_c_key_rsa`
/// takes them.
#[verifier::spinoff_prover]
fn key_rsa_judge(
    n: &Vec<u8>,
    e: &Vec<u8>,
    d: &Vec<u8>,
    p: &Vec<u8>,
    q: &Vec<u8>,
    c: &Vec<u8>,
    lone: bool,
    Ghost(kd): Ghost<Seq<u8>>,
    Tracked(lv): Tracked<&mut Live>,
) -> (r: (Result<(), LoadErr>, Ghost<nat>, Ghost<nat>))
    requires
        sized(),
        spec_pkcs8(kd) == Some(SpecKeyDer::Rsa { n: n@, e: e@, d: d@, p: p@, q: q@ }),
        n@.len() + e@.len() + d@.len() + p@.len() + q@.len() <= kd.len(),
    ensures
        match r.0 {
            Ok(_) => part_lens(n@, e@, d@, p@, q@) && spec_key(kd, cert_of(c@, lone)) == Ok::<(SpecSigningKey, SpecSpki), LoadErr>(
                (SpecSigningKey::Rsa(SpecRsaKey(key_spec(n@, e@, d@, p@, q@))), SpecSpki::Rsa { n: n@, e: e@ }),
            ),
            Err(x) => allowed_key_err(kd, cert_of(c@, lone), x),
        },
        r.1@ <= 30 * opt_len(cert_of(c@, lone)),
        r.2@ <= c_judged(kd.len(), opt_len(cert_of(c@, lone))),
        within(*old(lv), *final(lv), 157 * c@.len() + 3 * kd.len() + 14_100, 157 * c@.len() + 3 * kd.len() + 14_100),
{
    reveal(spec_key);
    if lone {
        return (Err(LoadErr::KeyFile), Ghost(0), Ghost(0));
    }
    let (kcr, Ghost(w1)) = key_cert(c.as_slice(), Tracked(lv));
    match kcr {
        None => {
            proof {
                lemma_rsa_err_prim(kd, n@, e@, d@, p@, q@, c@);
            }
            (Err(LoadErr::RsaPrimality), Ghost(w1), Ghost(0))
        },
        Some(mut kcert) => {
            let (j, Ghost(wj)) = rsa_judged(&mut kcert, n, e, d, p, q, Ghost(c@), Ghost(kd), Tracked(lv));
            (j, Ghost(w1), Ghost(wj))
        },
    }
}

/// `key_x`'s RSA key: `key_cert`, the arithmetic, the Pratt certificates, the copies. `w0` is `pkcs8`'s work. `lone`: the key
/// file holds no certificate, and `c` is not one. d, p and q are the caller's, and are zeroed however this ends: a key
/// holds its own copies.
#[verifier::spinoff_prover]
fn key_rsa_in(
    n: Vec<u8>,
    e: Vec<u8>,
    d: &mut Vec<u8>,
    p: &mut Vec<u8>,
    q: &mut Vec<u8>,
    c: &Vec<u8>,
    lone: bool,
    Ghost(kd): Ghost<Seq<u8>>,
    Ghost(w0): Ghost<nat>,
    Tracked(lv): Tracked<&mut Live>,
) -> (r: (Result<(SigningKey, PubKey), LoadErr>, Ghost<nat>))
    requires
        sized(),
        spec_pkcs8(kd) == Some(SpecKeyDer::Rsa { n: n@, e: e@, d: old(d)@, p: old(p)@, q: old(q)@ }),
        n@.len() + e@.len() + old(d)@.len() + old(p)@.len() + old(q)@.len() <= kd.len(),
        w0 <= 26 * kd.len() + 24,
    ensures
        final(d)@ == zeroed(old(d)@.len()),
        final(p)@ == zeroed(old(p)@.len()),
        final(q)@ == zeroed(old(q)@.len()),
        match r.0 {
            Ok((k, pk)) => spec_key(kd, cert_of(c@, lone)) == Ok::<(SpecSigningKey, SpecSpki), LoadErr>((k@, pk@)) && k.octets()
                <= kd.len() && k.parts_small(),
            Err(e) => allowed_key_err(kd, cert_of(c@, lone), e),
        },
        w0 + r.1@ <= c_key(kd.len() + opt_len(cert_of(c@, lone))),
        within(*old(lv), *final(lv), 157 * c@.len() + 5 * kd.len() + 14_100, 157 * c@.len() + 5 * kd.len() + 14_100),
{
    let ghost cl = opt_len(cert_of(c@, lone));
    let (r, Ghost(w1), Ghost(wj)) = key_rsa_judge(&n, &e, d, p, q, c, lone, Ghost(kd), Tracked(lv));
    if let Err(x) = r {
        let Ghost(z0) = forget(d);
        let Ghost(z1) = forget(p);
        let Ghost(z2) = forget(q);
        proof {
            lemma_c_key_rsa(kd.len(), cl, w0, w1, wj, z0 + z1 + z2);
        }
        return (Err(x), Ghost(w1 + wj + (z0 + z1 + z2)));
    }
    let (k, pk, Ghost(wm)) = rsa_make(n, e, d, p, q, Ghost(kd.len()), Tracked(lv));
    proof {
        lemma_c_key_rsa(kd.len(), cl, w0, w1, wj, wm);
    }
    (Ok((k, pk)), Ghost(w1 + wj + wm))
}

/// The owner of the RSA key's d, p and q, which does one thing with them: `key_rsa_in`, whose contract zeroes them. They
/// are moved in: a borrow of what `key_x` took out of the parsed key would carry the key's tag back to `pkcs8` in the
/// secret-reach check (tools/ct-driver/taint.txt).
fn key_rsa(
    n: Vec<u8>,
    e: Vec<u8>,
    mut d: Vec<u8>,
    mut p: Vec<u8>,
    mut q: Vec<u8>,
    c: &Vec<u8>,
    lone: bool,
    Ghost(kd): Ghost<Seq<u8>>,
    Ghost(w0): Ghost<nat>,
    Tracked(lv): Tracked<&mut Live>,
) -> (r: (Result<(SigningKey, PubKey), LoadErr>, Ghost<nat>))
    requires
        sized(),
        spec_pkcs8(kd) == Some(SpecKeyDer::Rsa { n: n@, e: e@, d: d@, p: p@, q: q@ }),
        n@.len() + e@.len() + d@.len() + p@.len() + q@.len() <= kd.len(),
        w0 <= 26 * kd.len() + 24,
    ensures
        match r.0 {
            Ok((k, pk)) => spec_key(kd, cert_of(c@, lone)) == Ok::<(SpecSigningKey, SpecSpki), LoadErr>((k@, pk@)) && k.octets()
                <= kd.len() && k.parts_small(),
            Err(e) => allowed_key_err(kd, cert_of(c@, lone), e),
        },
        w0 + r.1@ <= c_key(kd.len() + opt_len(cert_of(c@, lone))),
        within(*old(lv), *final(lv), 157 * c@.len() + 5 * kd.len() + 14_100, 157 * c@.len() + 5 * kd.len() + 14_100),
{
    key_rsa_in(n, e, &mut d, &mut p, &mut q, c, lone, Ghost(kd), Ghost(w0), Tracked(lv))
}

/// `key_x`'s P-256 key. `d` is the caller's and is zeroed however this ends: a key holds its own copy (tr-43).
fn key_p256(d: &mut [u8; 32], c: Ghost<Seq<u8>>, lone: bool, Ghost(kd): Ghost<Seq<u8>>, Tracked(lv): Tracked<&mut Live>) -> (r: (Result<(SigningKey, PubKey), LoadErr>, Ghost<nat>))
    requires
        spec_pkcs8(kd) == Some(SpecKeyDer::P256 { d: old(d)@ }),
    ensures
        final(d)@ == zeroed(32),
        match r.0 {
            Ok((k, p)) => spec_key(kd, cert_of(c@, lone)) == Ok::<(SpecSigningKey, SpecSpki), LoadErr>((k@, p@)) && k.octets() <= kd.len()
                && k.parts_small(),
            Err(e) => allowed_key_err(kd, cert_of(c@, lone), e),
        },
        r.1@ <= c_p256_public_key() + 32,
        within(*old(lv), *final(lv), 32nat, 32nat),
{
    reveal(spec_key);
    if !lone {
        wipe32(d);
        return (Err(LoadErr::KeyFile), Ghost(0));
    }
    let (sk, w) = p256_signing_key(d, Tracked(lv));
    wipe32(d);
    match sk {
        None => (Err(LoadErr::KeyRange), w),
        Some((k, q)) => (Ok((k, PubKey::P256(q))), w),
    }
}

/// A P-256 scalar is 32 of its key's octets.
proof fn lemma_p256_room(kd: Seq<u8>)
    ensures
        spec_pkcs8(kd) matches Some(SpecKeyDer::P256 { d }) ==> d.len() == 32 && 32 <= kd.len(),
{
}

/// The signing key and the public key its certificate must hold (`spec_key`). `lone`: the key file holds no certificate.
/// Its work is `c_key` of the key file's octets: `pkcs8`, then P-256's public key, or the RSA key's checks. It owns the
/// parsed key and does one thing with it: `key_p256` or `key_rsa`, whose contracts say that it is zeroed however they end.
fn key_x(kd: &[u8], kc: &Vec<u8>, lone: bool, Tracked(lv): Tracked<&mut Live>) -> (r: (Result<(SigningKey, PubKey), LoadErr>, Ghost<nat>))
    requires
        sized(),
    ensures
        match r.0 {
            Ok((k, p)) => spec_key(kd@, cert_of(kc@, lone)) == Ok::<(SpecSigningKey, SpecSpki), LoadErr>((k@, p@)) && k.octets()
                <= kd@.len() && k.parts_small(),
            Err(e) => allowed_key_err(kd@, cert_of(kc@, lone), e),
        },
        r.1@ <= c_key(kd@.len() + opt_len(cert_of(kc@, lone))),
        within(*old(lv), *final(lv), m_key(kd@.len(), kc@.len()), m_key(kd@.len(), kc@.len())),
{
    reveal(spec_key);
    let (kdr, Ghost(w0)) = pkcs8(kd, Tracked(lv));
    proof {
        lemma_c_key_lb(kd@.len() + opt_len(cert_of(kc@, lone)));
    }
    match kdr {
        None => (Err(LoadErr::KeyFormat), Ghost(w0)),
        Some(KeyDer::Other) => (Err(LoadErr::KeyAlgorithm), Ghost(w0)),
        Some(KeyDer::P256 { mut d }) => {
            proof {
                lemma_p256_room(kd@);
            }
            let (r, Ghost(w1)) = key_p256(&mut d, Ghost(kc@), lone, Ghost(kd@), Tracked(lv));
            (r, Ghost(w0 + w1))
        },
        Some(KeyDer::Rsa { n, e, d, p, q }) => {
            proof {
                assert(spec_pkcs8(kd@) == Some(SpecKeyDer::Rsa { n: n@, e: e@, d: d@, p: p@, q: q@ }));
            }
            let (r, Ghost(w1)) = key_rsa(n, e, d, p, q, kc, lone, Ghost(kd@), Ghost(w0), Tracked(lv));
            (r, Ghost(w0 + w1))
        },
    }
}

/// A signing key's secret parts are zeros.
pub open spec fn key_wiped(k: SigningKey) -> bool {
    match k {
        SigningKey::EcdsaP256(d) => wiped(d@),
        SigningKey::Rsa(k) => wiped(k.0.d@) && wiped(k.0.p@) && wiped(k.0.q@),
    }
}

/// No chain holds a key.
spec fn chains_wiped(v: Seq<CertChain>) -> bool {
    forall|i: int| 0 <= i < v.len() ==> key_wiped((#[trigger] v[i]).key)
}

/// A P-256 key with an octet left is refused, and so is an RSA key whose p has one.
proof fn lemma_chains_wiped_rejects(v: Seq<CertChain>, i: int, j: int)
    requires
        0 <= i < v.len(),
        match v[i].key {
            SigningKey::EcdsaP256(d) => 0 <= j < d@.len() && d@[j] != 0,
            SigningKey::Rsa(k) => 0 <= j < k.0.p@.len() && k.0.p@[j] != 0,
        },
    ensures
        !chains_wiped(v),
{
    assert(!key_wiped(v[i].key));
}

/// `parse_all`'s refusal: one certificate that does not parse.
proof fn lemma_parse_fail(cd: Seq<Seq<u8>>, i: int)
    requires
        0 <= i < cd.len(),
        spec_cert(cd[i]) is None,
    ensures
        !all_parse(cd),
{
    reveal(all_parse);
}

/// `parse_all`'s end: every certificate parsed, its fields at the ranges found.
proof fn lemma_parse_done(cd: Seq<Seq<u8>>, chain: Seq<Vec<u8>>, v: Seq<CertInfo>)
    requires
        cd.len() == chain.len(),
        v.len() == chain.len(),
        forall|j: int| 0 <= j < v.len() ==> spec_cert(cd[j]) == Some((#[trigger] v[j])@.info(chain[j]@)) && cert_wf(
            v[j]@,
            chain[j]@.len() as int,
        ),
    ensures
        all_parse(cd),
        ranges_wf(chain, v),
        infos(cd) == cinfo(chain, v),
{
    reveal(all_parse);
    reveal(infos);
    assert forall|j: int| 0 <= j < cd.len() implies (#[trigger] spec_cert(cd[j])) is Some by {
        assert(spec_cert(cd[j]) == Some(v[j]@.info(chain[j]@)));
    }
    assert forall|j: int| 0 <= j < v.len() implies #[trigger] infos(cd)[j] == cinfo(chain, v)[j] by {
        assert(spec_cert(cd[j]) == Some(v[j]@.info(chain[j]@)));
    }
    assert(infos(cd) =~= cinfo(chain, v));
}

/// `parse_all` into `v`, which has room for them. Every certificate's fields (`all_parse`, `infos`), at most 703 + 139 |c| units per certificate.
fn parse_into(chain: &Vec<Vec<u8>>, v: Vec<CertInfo>) -> (r: (Option<Vec<CertInfo>>, Ghost<nat>))
    requires
        v@.len() == 0,
    ensures
        match r.0 {
            None => !all_parse(chain.deep_view()),
            Some(v) => all_parse(chain.deep_view()) && ranges_wf(chain@, v@) && infos(chain.deep_view()) == cinfo(
                chain@,
                v@,
            ),
        },
        r.1@ <= 703 * chain@.len() + 139 * tot(chain.deep_view()),
{
    let ghost cd = chain.deep_view();
    let ghost mut work: nat = 0;
    let mut v = v;
    let mut i: usize = 0;
    proof {
        assert(cd.take(0) =~= Seq::<Seq<u8>>::empty());
    }
    while i < chain.len()
        invariant
            cd == chain.deep_view(),
            i <= chain@.len(),
            v@.len() == i,
            forall|j: int| 0 <= j < i ==> spec_cert(cd[j]) == Some((#[trigger] v@[j])@.info(chain@[j]@)) && cert_wf(
                v@[j]@,
                chain@[j]@.len() as int,
            ),
            work <= 703 * i + 139 * tot(cd.take(i as int)),
        decreases chain@.len() - i,
    {
        proof {
            assert(cd[i as int] == chain@[i as int]@);
            lemma_tot_take(cd, i as int);
            lemma_tot_ge(cd, i as int);
        }
        let (cr, Ghost(w)) = cert(chain[i].as_slice());
        proof {
            work = work + w;
        }
        match cr {
            None => {
                proof {
                    lemma_parse_fail(cd, i as int);
                    lemma_tot_take(cd, i as int);
                    assert(cd.take(chain@.len() as int) =~= cd);
                    lemma_tot_mono(cd, i as int + 1);
                }
                return (None, Ghost(work));
            },
            Some(c) => v.push(c),
        }
        i += 1;
    }
    proof {
        lemma_parse_done(cd, chain@, v@);
        assert(cd.take(chain@.len() as int) =~= cd);
    }
    (Some(v), Ghost(work))
}

/// Every certificate's fields (`all_parse`, `infos`), at most 703 + 139 |c| units per certificate.
fn parse_all(chain: &Vec<Vec<u8>>, Tracked(lv): Tracked<&mut Live>) -> (r: (Option<Vec<CertInfo>>, Ghost<nat>))
    requires
        sized(),
    ensures
        match r.0 {
            None => !all_parse(chain.deep_view()),
            Some(v) => all_parse(chain.deep_view()) && ranges_wf(chain@, v@) && infos(chain.deep_view()) == cinfo(
                chain@,
                v@,
            ),
        },
        r.1@ <= 703 * chain@.len() + 139 * tot(chain.deep_view()),
        within(*old(lv), *final(lv), 96 * chain@.len(), 96 * chain@.len()),
{
    parse_into(chain, room(chain.len(), Ghost(96), Tracked(lv)))
}

/// The end-entity certificate holds `pk`, at most 2 |b| units.
fn holds(b: &[u8], k: &Spki, pk: &PubKey) -> (r: (bool, Ghost<nat>))
    requires
        spki_wf(k@, b@.len() as int),
    ensures
        r.0 == (k@.spki(b@) == pk@),
        r.1@ <= 2 * b@.len(),
{
    match (k, pk) {
        (Spki::P256 { s, e }, PubKey::P256(q)) => bytes_eq(b, *s, *e, q),
        (Spki::Rsa { ns, ne, es, ee }, PubKey::Rsa(n, x)) => {
            let (r1, Ghost(w1)) = bytes_eq(b, *ns, *ne, n.as_slice());
            let (r2, Ghost(w2)) = bytes_eq(b, *es, *ee, x.as_slice());
            (r1 && r2, Ghost(w1 + w2))
        },
        _ => (false, Ghost(0)),
    }
}

fn scheme_x(s: &SigAlg, pss: bool) -> (r: Option<u16>)
    ensures
        r == scheme_of(*s, pss),
{
    match s {
        SigAlg::EcdsaSha1 => Some(0x0203),
        SigAlg::EcdsaSha256 => Some(0x0403),
        SigAlg::EcdsaSha384 => Some(0x0503),
        SigAlg::EcdsaSha512 => Some(0x0603),
        SigAlg::RsaSha1 => Some(0x0201),
        SigAlg::RsaSha256 => Some(0x0401),
        SigAlg::RsaSha384 => Some(0x0501),
        SigAlg::RsaSha512 => Some(0x0601),
        SigAlg::PssSha256 => Some(if pss { 0x0809 } else { 0x0804 }),
        SigAlg::PssSha384 => Some(if pss { 0x080a } else { 0x0805 }),
        SigAlg::PssSha512 => Some(if pss { 0x080b } else { 0x0806 }),
        SigAlg::Ed25519 => Some(0x0807),
        SigAlg::Ed448 => Some(0x0808),
        SigAlg::Other => None,
    }
}

/// Certificate `j`'s issuer octets equal certificate `j + 1`'s subject octets.
pub open spec fn link(chain: Seq<Vec<u8>>, v: Seq<CertInfo>, j: int) -> bool {
    chain[j]@.subrange(v[j]@.issuer_s, v[j]@.issuer_e) == chain[j + 1]@.subrange(v[j + 1]@.subject_s, v[j + 1]@.subject_e)
}

proof fn lemma_link(chain: Seq<Vec<u8>>, v: Seq<CertInfo>, j: int)
    requires
        ranges_wf(chain, v),
        0 <= j < v.len() - 1,
    ensures
        link(chain, v, j) == (cinfo(chain, v)[j].issuer == cinfo(chain, v)[j + 1].subject),
{
}

proof fn lemma_link_issuer(chain: Seq<Vec<u8>>, v: Seq<CertInfo>, j: int)
    requires
        0 <= j < v.len() - 1,
        v.len() == chain.len(),
        link(chain, v, j),
    ensures
        cinfo(chain, v)[j].issuer == cinfo(chain, v)[j + 1].subject,
{
}

#[verifier::spinoff_prover]
proof fn lemma_links_order(chain: Seq<Vec<u8>>, v: Seq<CertInfo>)
    requires
        v.len() == chain.len(),
        forall|j: int| 0 <= j < v.len() - 1 ==> #[trigger] link(chain, v, j),
    ensures
        order_ok(cinfo(chain, v)),
{
    hide(link);
    hide(cinfo);
    let c = cinfo(chain, v);
    assert(c.len() == v.len()) by {
        reveal(cinfo);
    }
    assert forall|j: int| 0 <= j < c.len() - 1 implies (#[trigger] c[j]).issuer == c[j + 1].subject by {
        assert(link(chain, v, j));
        lemma_link_issuer(chain, v, j);
    }
    reveal(order_ok);
}

proof fn lemma_break_order(chain: Seq<Vec<u8>>, v: Seq<CertInfo>, j: int)
    requires
        ranges_wf(chain, v),
        0 <= j < v.len() - 1,
        !link(chain, v, j),
    ensures
        !order_ok(cinfo(chain, v)),
{
    lemma_link(chain, v, j);
    let c = cinfo(chain, v);
    if order_ok(c) {
        lemma_order_at(c, j);
    }
}

proof fn lemma_order_at(c: Seq<SpecCertInfo>, j: int)
    requires
        order_ok(c),
        0 <= j < c.len() - 1,
    ensures
        c[j].issuer == c[j + 1].subject,
{
    reveal(order_ok);
}

/// `order_ok` of the parsed chain, at most one unit and one octet of the certificate per link.
fn order_x(chain: &Vec<Vec<u8>>, v: &Vec<CertInfo>) -> (r: (bool, Ghost<nat>))
    requires
        ranges_wf(chain@, v@),
        v@.len() >= 1,
    ensures
        r.0 == order_ok(cinfo(chain@, v@)),
        r.1@ <= chain@.len() + tot(chain.deep_view()),
{
    let last = v.len() - 1;
    let ghost cd = chain.deep_view();
    let ghost mut work: nat = 0;
    let mut i: usize = 0;
    proof {
        assert(cd.take(0) =~= Seq::<Seq<u8>>::empty());
    }
    while i < last
        invariant
            cd == chain.deep_view(),
            ranges_wf(chain@, v@),
            last == v@.len() - 1,
            i <= last,
            forall|j: int| 0 <= j < i ==> #[trigger] link(chain@, v@, j),
            work <= i + tot(cd.take(i as int)),
        decreases last - i,
    {
        let a = &v[i];
        let b = &v[i + 1];
        proof {
            assert(cert_wf(v@[i as int]@, chain@[i as int]@.len() as int));
            assert(cert_wf(v@[i + 1]@, chain@[i + 1]@.len() as int));
            assert(cd[i as int] == chain@[i as int]@);
            lemma_tot_take(cd, i as int);
            lemma_tot_mono(cd, i as int + 1);
        }
        let (eq, Ghost(w)) = cross_eq(chain[i].as_slice(), a.issuer_s, a.issuer_e, chain[i + 1].as_slice(), b.subject_s, b.subject_e);
        proof {
            work = work + 1 + w;
        }
        if !eq {
            proof {
                lemma_break_order(chain@, v@, i as int);
            }
            return (false, Ghost(work));
        }
        i += 1;
    }
    proof {
        lemma_links_order(chain@, v@);
        lemma_tot_mono(cd, i as int);
    }
    (true, Ghost(work))
}

/// `schemes` of the parsed chain, when `schemes_ok`: the last certificate's issuer/subject comparison, one unit per
/// scheme.
fn schemes_x(chain: &Vec<Vec<u8>>, v: &Vec<CertInfo>, Tracked(lv): Tracked<&mut Live>) -> (r: (Option<Vec<u16>>, Ghost<nat>))
    requires
        sized(),
        ranges_wf(chain@, v@),
        v@.len() >= 1,
    ensures
        match r.0 {
            None => !schemes_ok(cinfo(chain@, v@)),
            Some(s) => schemes_ok(cinfo(chain@, v@)) && s@ == schemes(cinfo(chain@, v@)),
        },
        r.1@ <= chain@.len() + tot(chain.deep_view()),
        within(*old(lv), *final(lv), 2 * chain@.len(), 2 * chain@.len()),
{
    reveal(schemes_ok);
    reveal(schemes);
    let ghost c = cinfo(chain@, v@);
    let ghost cd = chain.deep_view();
    let ghost mut work: nat = 0;
    let last = v.len() - 1;
    let l = &v[last];
    proof {
        assert(cert_wf(v@[last as int]@, chain@[last as int]@.len() as int));
        assert(c.last() == c[last as int]);
        assert(cd[last as int] == chain@[last as int]@);
        lemma_tot_ge(cd, last as int);
    }
    let (same, Ghost(w0)) = range_eq(chain[last].as_slice(), l.issuer_s, l.issuer_e, l.subject_s, l.subject_e);
    proof {
        work = work + w0;
        assert(w0 <= cd[last as int].len());
    }
    let m = if same && l.own_key {
        last
    } else {
        v.len()
    };
    let mut out: Vec<u16> = room(m, Ghost(2), Tracked(lv));
    let mut i: usize = 0;
    while i < m
        invariant
            within(*old(lv), *lv, 2 * m, 2 * m),
            v@.len() == chain@.len(),
            c == cinfo(chain@, v@),
            m == covered(c),
            m <= v@.len(),
            i <= m,
            out@.len() == i,
            forall|j: int| 0 <= j < i ==> (#[trigger] scheme_of(c[j].sig, pss_issuer(c, j))) == Some(out@[j]),
            work <= w0 + i,
            w0 <= tot(cd),
            cd == chain.deep_view(),
        decreases m - i,
    {
        proof {
            work = work + 1;
        }
        let pss = i + 1 < v.len() && match v[i + 1].spki {
            Spki::RsaPss => true,
            _ => false,
        };
        match scheme_x(&v[i].sig, pss) {
            None => {
                proof {
                    reveal(schemes_ok);
                    assert(scheme_of(c[i as int].sig, pss_issuer(c, i as int)) is None);
                }
                return (None, Ghost(work));
            },
            Some(x) => {
                proof {
                    assert(scheme_of(c[i as int].sig, pss_issuer(c, i as int)) == Some(x));
                }
                out.push(x);
            },
        }
        i += 1;
    }
    proof {
        assert(out@ =~= schemes(c));
    }
    (Some(out), Ghost(work))
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2
//# For maximum compatibility, all implementations SHOULD be prepared to
//# handle potentially extraneous certificates and arbitrary orderings
//# from any TLS version, with the exception of the end-entity certificate
//# which MUST be first.
/// The chain's checks and its `chain_schemes` (`spec_chain`), at most 710 units per certificate and 145 per octet.
pub fn chain_x(chain: &Vec<Vec<u8>>, pk: &PubKey, Tracked(lv): Tracked<&mut Live>) -> (r: (Result<Vec<u16>, LoadErr>, Ghost<nat>))
    requires
        sized(),
        chain@.len() >= 1,
    ensures
        match r.0 {
            Ok(s) => spec_chain(chain.deep_view(), pk@) == Ok::<Seq<u16>, LoadErr>(s@) && s@.len() <= chain@.len(),
            Err(e) => allowed_chain_err(chain.deep_view(), pk@, e),
        },
        r.1@ <= 710 * chain@.len() + 145 * tot(chain.deep_view()),
        within(*old(lv), *final(lv), 98 * chain@.len(), 98 * chain@.len()),
{
    reveal(spec_chain);
    let ghost cd = chain.deep_view();
    let ghost mut work: nat = 0;
    let (pa, Ghost(w0)) = parse_all(chain, Tracked(lv));
    proof {
        work = work + w0;
    }
    let v = match pa {
        None => return (Err(LoadErr::CertFormat), Ghost(work)),
        Some(v) => v,
    };
    proof {
        assert(cert_wf(v@[0]@, chain@[0]@.len() as int));
        assert(cinfo(chain@, v@)[0] == v@[0]@.info(chain@[0]@));
        assert(cd[0] == chain@[0]@);
        lemma_tot_ge(cd, 0);
    }
    let leaf = &v[0];
    if !leaf.v3 {
        return (Err(LoadErr::CertVersion), Ghost(work));
    }
    match leaf.ds {
        Some(false) => return (Err(LoadErr::CertKeyUsage), Ghost(work)),
        _ => {},
    }
    let (h, Ghost(w1)) = holds(chain[0].as_slice(), &leaf.spki, pk);
    proof {
        work = work + w1;
    }
    if !h {
        return (Err(LoadErr::CertKeyMismatch), Ghost(work));
    }
    let (o, Ghost(w2)) = order_x(chain, &v);
    proof {
        work = work + w2;
    }
    if !o {
        return (Err(LoadErr::ChainOrder), Ghost(work));
    }
    let (sr, Ghost(w3)) = schemes_x(chain, &v, Tracked(lv));
    proof {
        work = work + w3;
    }
    let s = match sr {
        None => return (Err(LoadErr::CertSignature), Ghost(work)),
        Some(s) => s,
    };
    let (fits, Ghost(w4)) = cert_chain_fits(chain);
    proof {
        work = work + w4;
    }
    if !fits {
        return (Err(LoadErr::ChainSize), Ghost(work));
    }
    proof {
        assert(s@ == schemes(infos(cd)));
        assert(infos(cd).len() == cd.len()) by {
            reveal(infos);
        }
        assert(cd.len() == chain@.len());
        lemma_schemes_len(infos(cd));
    }
    (Ok(s), Ghost(work))
}

/// At most a scheme a certificate.
proof fn lemma_schemes_len(c: Seq<SpecCertInfo>)
    ensures
        schemes(c).len() <= c.len(),
{
    reveal(schemes);
    assert(0 <= covered(c) <= c.len());
    assert(schemes(c).len() == covered(c) as nat);
}

/// `load`'s parts add up to `c_load`: `args` and `listen_x`, `certs_x`, `keyfile_x`, `key_x`, `chain_x`, `build_config`.
/// `c_load` minus the chain's checks and the configuration.
pub open spec fn c_pre(sa: Seq<Seq<u8>>, sf: Seq<Seq<u8>>, fc: nat, fk: nat) -> nat {
    12 * sa.len() + 6 * tot(sa) + 4 + 24 * fc + 17 * fk + 30 + c_key(2 * tot(sf))
}

proof fn lemma_c_load_end(sa: Seq<Seq<u8>>, sf: Seq<Seq<u8>>, fc: nat, fk: nat, n: nat, t: nat, wp: nat, w5: nat, w6: nat)
    requires
        wp <= c_pre(sa, sf, fc, fk),
        w5 <= 710 * n + 164 * t + 1,
        w6 <= c_build_config(cfg_cand(sa, sf)),
        fc <= tot(sf),
        fk <= tot(sf),
        n <= tot(sf),
        t <= tot(sf),
    ensures
        wp + w5 + w6 + 2 * fk <= c_load(sa, sf),
{
}

proof fn lemma_c_load(
    sa: Seq<Seq<u8>>,
    sf: Seq<Seq<u8>>,
    fc: nat,
    fk: nat,
    n: nat,
    t: nat,
    w0: nat,
    w1: nat,
    w2: nat,
    w3: nat,
    w4: nat,
    w5: nat,
    w6: nat,
)
    requires
        w0 + w1 <= 12 * sa.len() + 6 * tot(sa) + 4,
        w2 <= 24 * fc,
        w3 <= 17 * fk + 30,
        w4 <= c_key(2 * tot(sf)),
        w5 <= 710 * n + 164 * t + 1,
        w6 <= c_build_config(cfg_cand(sa, sf)),
        fc <= tot(sf),
        fk <= tot(sf),
        n <= tot(sf),
        t <= tot(sf),
    ensures
        w0 + w1 + w2 + w3 + w4 + w5 + w6 <= c_load(sa, sf),
{
}

/// `load`'s first part: the arguments, the listen address.
fn load_front(argv: &[Vec<u8>], Ghost(sf): Ghost<Seq<Seq<u8>>>, Tracked(bu): Tracked<&mut Budget>) -> (r: (Result<(Args, Addr), LoadErr>, Ghost<nat>))
    requires
        sf.len() == argv@.len(),
        old(bu).n() >= 6 * tot(argv@.map_values(|v: Vec<u8>| v@)) + 4,
    ensures
        0 <= old(bu).n() - final(bu).n() <= r.1@,
        match r.0 {
            Ok((a, listen)) => {
                &&& spec_args(argv@.map_values(|v: Vec<u8>| v@)) == Some(a@)
                &&& sf.len() == argv@.len()
                &&& a.cert < sf.len()
                &&& a.key < sf.len()
                &&& spec_listen(argv@.map_values(|v: Vec<u8>| v@), a@) == Some(listen)
            },
            Err(e) => allowed_load_err(argv@.map_values(|v: Vec<u8>| v@), sf, e),
        },
        r.1@ <= 12 * argv@.len() + 6 * tot(argv@.map_values(|v: Vec<u8>| v@)) + 4,
{
    let (ar, Ghost(w0)) = args(argv);
    let a = match ar {
        None => return (Err(LoadErr::Usage), Ghost(w0)),
        Some(a) => a,
    };
    proof {
        lemma_args_in(argv@.map_values(|v: Vec<u8>| v@));
    }
    let lr = listen_x(argv, &a, Tracked(bu));
    let ghost w1 = (old(bu).n() - bu.n()) as nat;
    match lr {
        None => (Err(LoadErr::Address), Ghost(w0 + w1)),
        Some(x) => (Ok((a, x)), Ghost(w0 + w1)),
    }
}

/// The loader (`spec_load`): the server's configuration and listen address from the operator's arguments, certificate file and key file.
/// Its work is `c_load`: linear in the octets, the RSA key's checks, and `build_config`'s.
pub fn load(argv: &[Vec<u8>], cert: &[u8], key: &[u8], Tracked(bu): Tracked<&mut Budget>, Tracked(lv): Tracked<&mut Live>) -> (r: (Result<Loaded, LoadErr>, Ghost<nat>))
    requires
        sized(),
        old(bu).n() >= c_load(argv@.map_values(|v: Vec<u8>| v@), files_of(argv@.map_values(|v: Vec<u8>| v@), cert@, key@)),
    ensures
        0 <= old(bu).n() - final(bu).n() <= r.1@,
        match r.0 {
            Ok(l) => spec_load(argv@.map_values(|v: Vec<u8>| v@), files_of(argv@.map_values(|v: Vec<u8>| v@), cert@, key@)) == Ok::<
                SpecLoad,
                LoadErr,
            >(SpecLoad { chains: l.cfg@, listen: l.listen, names: l.names@ }) && l.cfg@ == config_of(
                argv@.map_values(|v: Vec<u8>| v@),
                files_of(argv@.map_values(|v: Vec<u8>| v@), cert@, key@),
            )->Some_0.chains && l.cfg.wf() && l.cfg@.len() == 1 && l.names.wf() && l.names@ == spec_names(
                l.cfg@[0].der[0],
            ) && l.names.mem() <= NAMES_MEM && l.cfg.mem_len() <= CFG_MEM,
            Err(e) => allowed_load_err(argv@.map_values(|v: Vec<u8>| v@), files_of(argv@.map_values(|v: Vec<u8>| v@), cert@, key@), e),
        },
        r.1@ <= c_load(argv@.map_values(|v: Vec<u8>| v@), files_of(argv@.map_values(|v: Vec<u8>| v@), cert@, key@)),
        within(*old(lv), *final(lv), m_load(cert@.len(), key@.len()), m_load(cert@.len(), key@.len())),
{
    let ghost sa = argv@.map_values(|v: Vec<u8>| v@);
    let ghost sf = files_of(sa, cert@, key@);
    let ghost mut work: nat = 0;
    let (fr, Ghost(w0)) = load_front(argv, Ghost(sf), Tracked(bu));
    let (a, listen) = match fr {
        Err(e) => return (Err(e), Ghost(w0)),
        Ok(x) => x,
    };
    let ghost w1: nat = 0;
    proof {
        work = work + w0;
        lemma_args_in(sa);
        assert(sf[a.cert as int] == cert@ && sf[a.key as int] == key@);
        lemma_c_load(sa, sf, 0, 0, 0, 0, w0, 0, 0, 0, 0, 0, 0);
        lemma_tot_ge(sf, a.cert as int);
        lemma_tot_ge(sf, a.key as int);
    }
    let (cr, Ghost(w2)) = certs_x(cert, Tracked(lv));
    proof {
        work = work + w2;
        lemma_c_load(sa, sf, sf[a.cert as int].len(), 0, 0, 0, w0, w1, w2, 0, 0, 0, 0);
    }
    let chain = match cr {
        None => return (Err(LoadErr::CertFile), Ghost(work)),
        Some(c) => c,
    };
    load_own(argv, key, Ghost(sf), a, listen, chain, Ghost(w0), Ghost(w2), Tracked(bu), Tracked(lv))
}

/// The owner of the key file's octets and of the chain that holds the signing key: `load_back` leaves both zeroed, or the chain checked,
/// and then nothing refuses it: the configuration takes it, and the key in it stays where it is.
fn load_own(argv: &[Vec<u8>], kf: &[u8], Ghost(sf): Ghost<Seq<Seq<u8>>>, a: Args, listen: Addr, chain: Vec<Vec<u8>>, Ghost(w0): Ghost<nat>, Ghost(w2): Ghost<nat>, Tracked(bu): Tracked<&mut Budget>, Tracked(lv): Tracked<&mut Live>) -> (r: (Result<Loaded, LoadErr>, Ghost<nat>))
    requires
        sized(),
        12 * chain@.len() <= sf[a.cert as int].len(),
        spec_args(argv@.map_values(|v: Vec<u8>| v@)) == Some(a@),
        sf.len() == argv@.len(),
        a.cert < sf.len(),
        a.key < sf.len(),
        sf[a.key as int] == kf@,
        spec_listen(argv@.map_values(|v: Vec<u8>| v@), a@) == Some(listen),
        spec_certs(sf[a.cert as int]) == Some(chain.deep_view()),
        chain@.len() >= 1,
        chain@.len() <= sf[a.cert as int].len(),
        tot(chain.deep_view()) <= sf[a.cert as int].len(),
        w0 <= 12 * argv@.len() + 6 * tot(argv@.map_values(|v: Vec<u8>| v@)) + 4,
        w2 <= 24 * sf[a.cert as int].len(),
        old(bu).n() + (w0 + w2) >= c_load(argv@.map_values(|v: Vec<u8>| v@), sf),
    ensures
        0 <= old(bu).n() - final(bu).n() && w0 + w2 + (old(bu).n() - final(bu).n()) <= r.1@,
        match r.0 {
            Ok(l) => spec_load(argv@.map_values(|v: Vec<u8>| v@), sf) == Ok::<
                SpecLoad,
                LoadErr,
            >(SpecLoad { chains: l.cfg@, listen: l.listen, names: l.names@ }) && l.cfg@ == config_of(
                argv@.map_values(|v: Vec<u8>| v@),
                sf,
            )->Some_0.chains && l.cfg.wf() && l.cfg@.len() == 1 && l.names.wf() && l.names@ == spec_names(
                l.cfg@[0].der[0],
            ) && l.names.mem() <= NAMES_MEM && l.cfg.mem_len() <= CFG_MEM,
            Err(e) => allowed_load_err(argv@.map_values(|v: Vec<u8>| v@), sf, e),
        },
        r.1@ <= c_load(argv@.map_values(|v: Vec<u8>| v@), sf),
        within(*old(lv), *final(lv), m_pem(kf@.len()) + 2 * kf@.len() + m_key(2 * kf@.len(), 2 * kf@.len()) + m_end(sf[a.cert as int].len()) + 176, m_pem(kf@.len()) + 2 * kf@.len() + m_key(2 * kf@.len(), 2 * kf@.len()) + m_end(sf[a.cert as int].len()) + 176),
{
    let mut h = Held { bs: Vec::new(), kd: Vec::new(), kc: Vec::new() };
    let mut v: Vec<CertChain> = room(1, Ghost(176), Tracked(lv));
    let (br, Ghost(w)) = load_back(argv, kf, Ghost(sf), a, listen, chain, &mut h, &mut v, Ghost(w0), Ghost(w2), Tracked(bu), Tracked(lv));
    match br {
        Err(e) => (Err(e), Ghost(w)),
        Ok((t, names)) => (Ok(Loaded { cfg: ServerConfig::new(v, t), listen, names }), Ghost(w)),
    }
}

/// `load`'s second part, from the parsed certificate chain on: the key file, the key, the chain's checks, the
/// configuration's tables. The key file's octets are in `h` and the signing key in `v`, both the caller's: `h` is zeroed
/// however it ends, `v` holds the configuration's one chain on `Ok`, and a refusal leaves no key in it. `w0` and `w2` are the work of the arguments and the certificate file, already spent.
#[verifier::spinoff_prover]
fn load_back(argv: &[Vec<u8>], kf: &[u8], Ghost(sf): Ghost<Seq<Seq<u8>>>, a: Args, listen: Addr, chain: Vec<Vec<u8>>, h: &mut Held, v: &mut Vec<CertChain>, Ghost(w0): Ghost<nat>, Ghost(w2): Ghost<nat>, Tracked(bu): Tracked<&mut Budget>, Tracked(lv): Tracked<&mut Live>) -> (r: (Result<(ConfigTables, Names), LoadErr>, Ghost<nat>))
    requires
        sized(),
        12 * chain@.len() <= sf[a.cert as int].len(),
        spec_args(argv@.map_values(|v: Vec<u8>| v@)) == Some(a@),
        sf.len() == argv@.len(),
        a.cert < sf.len(),
        a.key < sf.len(),
        sf[a.key as int] == kf@,
        spec_listen(argv@.map_values(|v: Vec<u8>| v@), a@) == Some(listen),
        spec_certs(sf[a.cert as int]) == Some(chain.deep_view()),
        chain@.len() >= 1,
        chain@.len() <= sf[a.cert as int].len(),
        tot(chain.deep_view()) <= sf[a.cert as int].len(),
        held_new(*old(h)),
        old(v)@.len() == 0,
        w0 <= 12 * argv@.len() + 6 * tot(argv@.map_values(|v: Vec<u8>| v@)) + 4,
        w2 <= 24 * sf[a.cert as int].len(),
        old(bu).n() + (w0 + w2) >= c_load(argv@.map_values(|v: Vec<u8>| v@), sf),
    ensures
        held_wiped(*final(h)),
        r.0 is Err ==> chains_wiped(final(v)@),
        0 <= old(bu).n() - final(bu).n() && w0 + w2 + (old(bu).n() - final(bu).n()) <= r.1@,
        match r.0 {
            Ok((t, nm)) => spec_load(argv@.map_values(|v: Vec<u8>| v@), sf) == Ok::<
                SpecLoad,
                LoadErr,
            >(SpecLoad { chains: final(v).deep_view(), listen, names: nm@ }) && final(v).deep_view() == config_of(
                argv@.map_values(|v: Vec<u8>| v@),
                sf,
            )->Some_0.chains && t.serves(final(v).deep_view()) && final(v)@.len() == 1 && final(v)@[0].small() && nm.wf()
                && nm@ == spec_names(final(v).deep_view()[0].der[0]) && nm.mem() <= NAMES_MEM,
            Err(e) => allowed_load_err(argv@.map_values(|v: Vec<u8>| v@), sf, e),
        },
        r.1@ <= c_load(argv@.map_values(|v: Vec<u8>| v@), sf),
        within(*old(lv), *final(lv), m_pem(kf@.len()) + 2 * kf@.len() + m_key(2 * kf@.len(), 2 * kf@.len()) + m_end(sf[a.cert as int].len()), m_pem(kf@.len()) + 2 * kf@.len() + m_key(2 * kf@.len(), 2 * kf@.len()) + m_end(sf[a.cert as int].len())),
{
    // the bytes are a sum of the callees' named bounds
    hide(m_pem);
    hide(m_end);
    hide(m_key);
    hide(c_load);
    hide(cfg_cand);
    let ghost sa = argv@.map_values(|v: Vec<u8>| v@);
    let ghost mut work: nat = w0 + w2;
    let ghost w1: nat = 0;
    proof {
        lemma_tot_ge(sf, a.cert as int);
        lemma_tot_ge(sf, a.key as int);
        lemma_c_load(sa, sf, sf[a.cert as int].len(), 0, 0, 0, w0, w1, w2, 0, 0, 0, 0);
    }
    let ghost fc = sf[a.cert as int].len();
    let ghost cn = chain@.len();
    let ghost ct = tot(chain.deep_view());
    let (kr, Ghost(w3)) = keyfile_x(kf, h, Tracked(lv));
    let ghost fk = sf[a.key as int].len();
    proof {
        work = work + w3;
        lemma_c_load(sa, sf, fc, fk, 0, 0, w0, w1, w2, w3, 0, 0, 0);
    }
    if !kr {
        return (Err(LoadErr::KeyFile), Ghost(work));
    }
    let ghost kdv = h.kd@;
    let ghost (kd0, kc0) = (h.kd@.len(), h.kc@.len());
    let lone = h.bs.len() == 1;
    let ghost kcv = cert_of(h.kc@, lone);
    let (ky, Ghost(w4)) = key_x(h.kd.as_slice(), &h.kc, lone, Tracked(lv));
    // the key's DER and its certificate's are done with (tr-43)
    let Ghost(z0) = forget(&mut h.kd);
    let Ghost(z1) = forget(&mut h.kc);
    proof {
        work = work + w4 + z0 + z1;
        lemma_c_key_mono(kdv.len() + opt_len(kcv), 2 * tot(sf));
        crate::load::boot_mem::lemma_m_key(kd0, kc0, 2 * kf@.len(), 2 * kf@.len());
        lemma_c_load(sa, sf, fc, fk, 0, 0, w0, w1, w2, w3 + z0 + z1, w4, 0, 0);
    }
    let (key, pk) = match ky {
        Err(e) => return (Err(e), Ghost(work)),
        Ok(x) => x,
    };
    proof {
        assert(work == w0 + w2 + w3 + w4 + z0 + z1);
        assert(work <= c_pre(sa, sf, fc, fk));
    }
    v.push(CertChain { der: Vec::new(), chain_schemes: Vec::new(), key });
    load_end(argv, Ghost(sf), a, listen, chain, v, pk, Ghost(kdv), Ghost(kcv), Ghost(work), Tracked(bu), Tracked(lv))
}

/// `spec_load` and `cfg_cand` once the files are read and the key is checked: what is left is the chain.
proof fn lemma_load_tail(
    sa: Seq<Seq<u8>>,
    sf: Seq<Seq<u8>>,
    a: SpecArgs,
    listen: Addr,
    chain: Seq<Seq<u8>>,
    kd: Seq<u8>,
    kc: Option<Seq<u8>>,
    key: SpecSigningKey,
    pk: SpecSpki,
)
    requires
        spec_args(sa) == Some(a),
        sf.len() == sa.len(),
        0 <= a.cert < sf.len(),
        0 <= a.key < sf.len(),
        spec_listen(sa, a) == Some(listen),
        spec_certs(sf[a.cert]) == Some(chain),
        spec_keyfile(sf[a.key]) == Some((kd, kc)),
        spec_key(kd, kc) == Ok::<(SpecSigningKey, SpecSpki), LoadErr>((key, pk)),
    ensures
        spec_load(sa, sf) == match spec_chain(chain, pk) {
            Err(e) => Err::<SpecLoad, LoadErr>(e),
            Ok(cs) => {
                let cfg = seq![SpecCertChain { der: chain, chain_schemes: cs, key }];
                if !chain_capped(chain) || n_schemes(cfg) > MAX_SCHEMES {
                    Err(LoadErr::ChainSize)
                } else if spec_names(chain[0]).len() == 0 {
                    Err(LoadErr::CertName)
                } else {
                    Ok(SpecLoad { chains: cfg, listen, names: spec_names(chain[0]) })
                }
            },
        },
        cfg_cand(sa, sf) == match spec_chain(chain, pk) {
            Err(e) => Seq::empty(),
            Ok(cs) => seq![SpecCertChain { der: chain, chain_schemes: cs, key }],
        },
{
}

/// The end-entity certificate is within the chain's entries, so within `MAX_CERT_CHAIN` when they are (`chain_capped`).
proof fn lemma_first_len(chain: Seq<Seq<u8>>)
    requires
        chain.len() >= 1,
    ensures
        chain[0].len() <= spec_cert_entries_bytes(chain).len(),
    decreases chain.len(),
{
    if chain.len() > 1 {
        lemma_first_len(chain.drop_last());
    }
}

/// `load`'s last part, from the checked key on: the chain's checks and the configuration's tables. The
/// key is in `v`, the caller's, with no chain yet, and never leaves it: on `Ok` its chain is beside it, else it is zeroed.
/// `wp` is the work spent.
#[verifier::spinoff_prover]
fn load_end(argv: &[Vec<u8>], Ghost(sf): Ghost<Seq<Seq<u8>>>, a: Args, listen: Addr, chain: Vec<Vec<u8>>, v: &mut Vec<CertChain>, pk: PubKey, Ghost(kdv): Ghost<Seq<u8>>, Ghost(kcv): Ghost<Option<Seq<u8>>>, Ghost(wp): Ghost<nat>, Tracked(bu): Tracked<&mut Budget>, Tracked(lv): Tracked<&mut Live>) -> (r: (Result<(ConfigTables, Names), LoadErr>, Ghost<nat>))
    requires
        sized(),
        12 * chain@.len() <= sf[a.cert as int].len(),
        spec_args(argv@.map_values(|v: Vec<u8>| v@)) == Some(a@),
        sf.len() == argv@.len(),
        a.cert < sf.len(),
        a.key < sf.len(),
        spec_listen(argv@.map_values(|v: Vec<u8>| v@), a@) == Some(listen),
        old(v)@.len() == 1,
        spec_certs(sf[a.cert as int]) == Some(chain.deep_view()),
        chain@.len() >= 1,
        chain@.len() <= sf[a.cert as int].len(),
        tot(chain.deep_view()) <= sf[a.cert as int].len(),
        spec_keyfile(sf[a.key as int]) == Some((kdv, kcv)),
        spec_key(kdv, kcv) == Ok::<(SpecSigningKey, SpecSpki), LoadErr>((old(v)@[0].key@, pk@)),
        old(v)@[0].key.octets() <= 2 * sf[a.key as int].len(),
        old(v)@[0].key.parts_small(),
        wp <= c_pre(
            argv@.map_values(|v: Vec<u8>| v@),
            sf,
            sf[a.cert as int].len(),
            sf[a.key as int].len(),
        ),
        old(bu).n() + (wp) >= c_load(argv@.map_values(|v: Vec<u8>| v@), sf),
    ensures
        0 <= old(bu).n() - final(bu).n() && wp + (old(bu).n() - final(bu).n()) <= r.1@,
        match r.0 {
            Ok((t, nm)) => spec_load(argv@.map_values(|v: Vec<u8>| v@), sf) == Ok::<
                SpecLoad,
                LoadErr,
            >(SpecLoad { chains: final(v).deep_view(), listen, names: nm@ }) && final(v).deep_view() == config_of(
                argv@.map_values(|v: Vec<u8>| v@),
                sf,
            )->Some_0.chains && t.serves(final(v).deep_view()) && final(v)@.len() == 1 && final(v)@[0].small() && nm.wf()
                && nm@ == spec_names(final(v).deep_view()[0].der[0]) && nm.mem() <= NAMES_MEM,
            Err(e) => final(v)@.len() == 1 && chains_wiped(final(v)@) && allowed_load_err(argv@.map_values(|v: Vec<u8>| v@), sf, e),
        },
        r.1@ <= c_load(argv@.map_values(|v: Vec<u8>| v@), sf),
        within(*old(lv), *final(lv), m_end(sf[a.cert as int].len()), m_end(sf[a.cert as int].len())),
{
    hide(spec_load);
    hide(c_build_config);
    hide(cfg_cand);
    hide(c_load);
    hide(c_pre);
    let ghost sa = argv@.map_values(|v: Vec<u8>| v@);
    let ghost mut work: nat = wp;
    let ghost fc = sf[a.cert as int].len();
    let ghost fk = sf[a.key as int].len();
    let ghost key = v@[0].key;
    let ghost cn = chain@.len();
    let ghost ct = tot(chain.deep_view());
    proof {
        lemma_tot_ge(sf, a.cert as int);
        lemma_tot_ge(sf, a.key as int);
        lemma_load_tail(sa, sf, a@, listen, chain.deep_view(), kdv, kcv, key@, pk@);
    }
    let (cs_r, Ghost(w5)) = chain_x(&chain, &pk, Tracked(lv));
    proof {
        work = work + w5;
        lemma_c_load_end(sa, sf, fc, fk, cn, ct, wp, w5, 0);
        assert(work + 2 * fk <= c_load(sa, sf));
    }
    let r = match cs_r {
        Err(e) => Err(e),
        Ok(cs) => {
            proof {
                lemma_key_wf(kdv, kcv);
                lemma_chain_ok(chain.deep_view(), pk@);
                assert(chain.deep_view()[0] == chain@[0]@);
                assert(chain.deep_view()[0].len() <= 0xff_ffff);
                lemma_tot_ge(chain.deep_view(), 0);
                lemma_c_load_end(sa, sf, fc, fk, cn, ct, wp, w5 + 19 * chain.deep_view()[0].len() + 1, 0);
            }
            let ghost ccv = SpecCertChain { der: chain.deep_view(), chain_schemes: cs@, key: key@ };
            let nm = names_on(chain[0].as_slice(), Tracked(bu), Tracked(lv));
            let ghost w7 = (old(bu).n() - bu.n()) as nat;
            let ghost cv = chain.deep_view();
            v[0].der = chain;
            v[0].chain_schemes = cs;
            proof {
                assert(v@[0]@ == SpecCertChain { der: cv, chain_schemes: cs@, key: key@ });
                assert(v.deep_view() =~= seq![v@[0]@]);
                assert(v@.len() == 1 && v@[0].small());
                assert(v@[0].der.deep_view() == cv);
            }
            let (bc, Ghost(w6)) = build_config(&*v, Tracked(lv));
            let ghost vd = v.deep_view();
            proof {
                work = work + w7 + w6;
                assert(cfg_cand(sa, sf) == seq![ccv]);
                lemma_c_load_end(sa, sf, fc, fk, cn, ct, wp, w5 + w7, w6);
            }
            match bc {
                None => Err(LoadErr::ChainSize),
                Some(t) => match nm {
                    None => Err(LoadErr::CertName),
                    Some(names) => {
                        proof {
                            lemma_config_wf(sa, sf);
                            lemma_first_len(ccv.der);
                        }
                        Ok((t, names))
                    },
                },
            }
        },
    };
    assert(work + 2 * fk <= c_load(sa, sf));
    assert(r is Err ==> v@.len() == 1 && v@[0].key.octets() <= 2 * fk);
    assert(r matches Err(e) ==> allowed_load_err(sa, sf, e));
    if r.is_err() {
        // a refused key is not used: its secret parts are zeroed (tr-43)
        let Ghost(wz) = match &mut v[0].key {
            SigningKey::EcdsaP256(d) => forget(d),
            SigningKey::Rsa(k) => {
                let Ghost(z0) = forget(&mut k.0.d);
                let Ghost(z1) = forget(&mut k.0.p);
                let Ghost(z2) = forget(&mut k.0.q);
                Ghost(z0 + z1 + z2)
            },
        };
        proof {
            assert(key_wiped(v@[0].key));
            assert(chains_wiped(v@));
            work = work + wz;
        }
    }
    (r, Ghost(work))
}

// =====================================================================================================================
// Non-vacuity witnesses (rule 5)
// =====================================================================================================================

pub proof fn lemma_allowed_load_err_rejects()
    ensures
        !allowed_load_err(Seq::empty(), Seq::empty(), LoadErr::Address),
{
    reveal_with_fuel(spec_args_from, 2);
}

pub proof fn lemma_allowed_key_err_rejects()
    ensures
        !allowed_key_err(Seq::empty(), None, LoadErr::Address),
{
    reveal(spec_key);
}

/// `covered` tells a self-issued certificate from a self-signed one. With the authority's key identifier and none or
/// another of its own, a last certificate's signature scheme is in `chain_schemes`; with its own, or without extensions,
/// it is not.
pub proof fn lemma_covered_rejects(b: Seq<u8>, x: ExtsR, c: SpecCertInfo, s: int, e: int, p: int, q: int)
    requires
        c.issuer == c.subject,
        c.sig is EcdsaSha1,
        c.own_key == own_key(b, x),
    ensures
        x == (ExtsR { ku: None, ski: Some((p, q)), aki: Some(Some((s, e))) }) && b.subrange(s, e) != b.subrange(p, q)
            ==> covered(seq![c]) == 1 && schemes(seq![c]) == seq![0x0203u16],
        x == (ExtsR { ku: None, ski: None, aki: Some(Some((s, e))) }) ==> covered(seq![c]) == 1,
        x == (ExtsR { ku: None, ski: Some((s, e)), aki: Some(Some((s, e))) }) ==> covered(seq![c]) == 0,
        x == no_exts() ==> covered(seq![c]) == 0,
{
    let l = seq![c];
    assert(l.last() == c && l[0] == c);
    reveal(schemes);
    if !c.own_key {
        assert(schemes(l) =~= seq![0x0203u16]);
    }
}

pub proof fn lemma_allowed_chain_err_rejects()
    ensures
        !allowed_chain_err(seq![Seq::empty()], SpecSpki::Other, LoadErr::Address),
{
    let ch = seq![Seq::<u8>::empty()];
    reveal(spec_cert);
    reveal(all_parse);
    assert(spec_tlv(ch[0], 0) is None);
    assert(spec_cert_r(ch[0]) is None);
    assert(spec_cert(ch[0]) is None);
    assert(!all_parse(ch));
    reveal(spec_chain);
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::load::b64::{b64_dec, b64_pads};
    use crate::load::dershape::der_shape;
    use crate::load::pemshape::pem_shape;

    const CERT: &[u8] = include_bytes!("../../../os/tests/data/cert.pem");
    const KEY: &[u8] = include_bytes!("../../../os/tests/data/key.pem");
    // scripts/rsa-keygen.py 2048, then `openssl req -new -x509 -key rsa-key.pem -subj /CN=localhost -days 3650`; rsa-cert.pem
    // with `-addext subjectAltName=DNS:localhost,IP:127.0.0.1` too, rsa-nosan-cert.pem without
    const RSA_CERT: &[u8] = include_bytes!("../../tests/data/rsa-cert.pem");
    const RSA_NOSAN: &[u8] = include_bytes!("../../tests/data/rsa-nosan-cert.pem");
    // KEY, `-subj /CN=cn.test`, `subjectAltName=email:a@localhost,DNS:Example.com,URI:https://uri.test/,DNS:*.Wild.test,DNS:w*.bad.test,DNS:*,DNS:a.*.mid.test,IP:192.0.2.7,IP:2001:db8::1`
    const NAMES: &[u8] = include_bytes!("../../tests/data/names-cert.pem");
    // KEY's certificate (SHA-256) under "CN=test root", then that name's certificate: ANCHOR's is self-signed (SHA-384, no
    // authorityKeyIdentifier); ROLLOVER's holds the same key and is signed by the name's next key (SHA-384, that key's identifier)
    const ANCHOR: &[u8] = include_bytes!("../../tests/data/anchor-cert.pem");
    const ROLLOVER: &[u8] = include_bytes!("../../tests/data/rollover-cert.pem");
    const RSA_KEY: &[u8] = include_bytes!("../../tests/data/rsa-key.pem");

    fn budget() -> Tracked<&'static mut Budget> {
        Tracked::assume_new()
    }

    fn run(extra: &[&str], cert: &[u8], key: &[u8]) -> Result<Loaded, LoadErr> {
        let mut argv: Vec<Vec<u8>> = ["--cert", "c.pem", "--key", "k.pem"].iter().map(|a| a.as_bytes().to_vec()).collect();
        for a in extra {
            argv.push(a.as_bytes().to_vec());
        }
        load(&argv, cert, key, budget(), Tracked::assume_new()).0
    }

    fn unhex(h: &str) -> Vec<u8> {
        (0..h.len()).step_by(2).map(|i| u8::from_str_radix(&h[i..i + 2], 16).unwrap()).collect()
    }

    // RSA_KEY's integers as the loader parses them (minimal magnitudes), and kp = (e d - 1) / (p - 1), kq likewise, as
    // its certificate holds them: the shell:: rsa_arith_ok vectors of tools/ct-driver/selftest.txt
    const RSA_N: &str = "dbaf0901cf766bd0455b3cf0f6c7e72dbf171b18da1048d47108eb0a63f00f79df048c6192addfbf70d8de14b4e48432466f214859f3506ef7334c2c17567a0c6a3f9d7c4e6a70af29b7b1530bb1b0a1aff62bc5fee568711b608379f8ab2e685f9fab1ac02e4bf92e71d6e46bc1a15fa05c272ea59549e022629bfa96d2814e1f309ed0404b2df46ef60affe76d54fdea92c8f7f79d6b87a8068ebde9acfd38499139e14ed9e69ffda70156b432b2dc3872034f6df699044308c8ae07b647d4d7d753d20b532a3dafc44403cb56e63baa9a051ba7c4475e5657ae91ccdbc7af425642ac1f53e9c068bb3361e2e8e41426ee6235a40996aed976412818227543";
    const RSA_E: &str = "010001";
    const RSA_D: &str = "3cb362253e6a65c2f00f14492e9f30c90aa67b45c42740c0769534c0b3b986c53172c3c9482ac40ad5470f2220938dd58871b77c12e2b0c46088ab90f947db4467ed38fa3a7e9db140b1318d954b1d57a7d3b8e7a6154465105ffc242d2a3b91fa6e176cb652748a9f233471fc364dfd2ac59bcbff53bf4c6fa3d89e86a316b7f8abae0038c4422c2a12b109153e49b82357a23868767b96732ec7081199cc10025baa35508e42a2a8655ccac0bb7e7927a0f4793379321aaf1ecbe114a4e9d84ea1e805de3784a462f41181e39ee5b51427568f83d3973ab342384be65fa1278cd33467eca8d6ffd7649f8ce9251966a63b617b05eb2156d65870e428dd33f9";
    const RSA_P: &str = "e3b4b6885ce58e469abac6a393c5f3b7c89ec7195d0a97b3fa73a10c354404a4ea7f662155e9c54d02669bfe7c19c8555a06c09904294149c7177c15dbba21a11d2616321d65ba977d1b2a6f8fcbea81ec994f7a8831d3c3f836f7e7cdb43ddb62b3c6e1096fcfde0f099c48832b14a340630c5699a8447ce32ef353ae5130bb";
    const RSA_Q: &str = "f6fb23534ea3fd719db5053dfa4d7d871e9cec25bee66ed8e06a1ad7c618eafa85ee0803c3406cf8f141a32495576f230d941809ac87bebf1c606e22dea2685c325f8c3e6a7f51621b0b999e56b79dc3a77a0420901f5378f81bf4a56487cf9e976b54f33665348069238e77ce72bdfe1053663c7765412cb6ef0948f8286919";
    const RSA_KP: &str = "443e87944a583f0d2f481f394e93fe61e05cf31e33fe12fbec0e4177c40c2d998616b3f5ee28e2bc4f459770a145df44eb05fe1e584ca81c357ac31ea18d571f0da937b3d5143b004022160be8cd0f572a5c2e78f162afe40a6a557add45a8c5bdadd7c28df539e0454d23a329aae3705e09d35d502b99e0b7720f8c4a15c67df22c";
    const RSA_KQ: &str = "3eeb1479b0cf2bee914c00d7fdda6fe635aea35a899de7c7ea81882d6c0dd1da838d80bbd109ae94d5dc533572d16dc35976a2a2a7ced83abf4384b8d82d2fbfd11a609d0bf0766d50c10c1b407723c5b35ca29e86f6e89803ab4c42ec6e4021890755c1794805ab471eb34f67425cdd55cffe4e43c8272094141e9b0cc80e1b3cf5";

    /// tools/ct-driver/selftest.txt's shell:: vectors (the CT roots of load), on the compiled fns.
    #[test]
    fn ct_root_vectors() {
        // the Pratt certificate of 3 and 7: 3 - 1 = 2 (witness 2), 7 - 1 = 2 * 3 (witness 3)
        let f = |r: u8, e: u16, c: u8| Factor { r: vec![r], e, c: vec![c] };
        let ns = [Node { q: vec![3], a: vec![2] }, Node { q: vec![7], a: vec![3] }];
        let fs = [f(2, 1, 1), f(2, 1, 3), f(3, 1, 2)];
        let nf = [(0u64, 1u64), (1, 3)];
        assert!(check_nodes(&ns, &fs, &nf, Ghost::assume_new(), Tracked::assume_new()).0);
        // witness 2 for 7: 2^3 = 1 mod 7, so the factor 2's Lucas clause fails
        let ns_bad = [Node { q: vec![3], a: vec![2] }, Node { q: vec![7], a: vec![2] }];
        assert!(!check_nodes(&ns_bad, &fs, &nf, Ghost::assume_new(), Tracked::assume_new()).0);
        assert!(prime_listed(&ns, &[7], Ghost::assume_new(), Tracked::assume_new()).0);
        assert!(!prime_listed(&ns, &[5], Ghost::assume_new(), Tracked::assume_new()).0);
        // RSA_KEY's integers are the loader's
        let mut h = Held { bs: vec![], kd: vec![], kc: vec![] };
        assert!(keyfile_x(RSA_KEY, &mut h, Tracked::assume_new()).0 && h.bs.iter().all(|b| b.der.iter().all(|x| *x == 0)));
        let (kd, kc) = (h.kd, h.kc);
        let kcert = key_cert(&kc, Tracked::assume_new()).0.unwrap();
        let Some(KeyDer::Rsa { n, e, d, p, q }) = pkcs8(&kd, Tracked::assume_new()).0 else { panic!("not an RSA key") };
        assert_eq!((n.clone(), e.clone(), d.clone(), p.clone(), q.clone()), (unhex(RSA_N), unhex(RSA_E), unhex(RSA_D), unhex(RSA_P), unhex(RSA_Q)));
        assert_eq!((kcert.kp.clone(), kcert.kq.clone()), (unhex(RSA_KP), unhex(RSA_KQ)));
        assert!(rsa_arith_ok(&n, &e, &d, &p, &q, &kcert.kp, &kcert.kq, Tracked::assume_new()).0);
        // d's last octet changed: e d - 1 is no longer kp (p - 1)
        let mut d2 = d.clone();
        let last = d2.len() - 1;
        d2[last] ^= 1;
        assert!(!rsa_arith_ok(&n, &e, &d2, &p, &q, &kcert.kp, &kcert.kq, Tracked::assume_new()).0);
        // the shape pass (SH-LOAD): an INTEGER 00 85 keeps 00's class and 85's top bit; a toy certificate (kp 5, kq 6,
        // the node 3 with witness 2 and the factor 2^1, cofactor 1) keeps its headers and each content octet's class
        assert_eq!(der_shape(&unhex("300402020085"), Tracked::assume_new()).0, unhex("300402020080"));
        let kc_der = unhex("301d02010502010630153013020103020102300b3009020102020101020101");
        assert_eq!(der_shape(&kc_der, Tracked::assume_new()).0, unhex("301d02010102010130153013020101020101300b3009020101020101020101"));
        // the fills: copies at the layout's ranges, the ECPrivateKey's version bit
        assert!(matches!(pkcs8_fill(&Lay8::Other, &[0], Tracked::assume_new()), (true, KeyDer::Other, _)));
        let mut ec: Vec<u8> = [vec![1u8], (0u8..32).collect()].concat();
        let (ok, k, _) = pkcs8_fill(&Lay8::P256 { v: 0, d: 1 }, &ec, Tracked::assume_new());
        assert!(ok && matches!(k, KeyDer::P256 { d } if d.to_vec() == (0u8..32).collect::<Vec<u8>>()));
        ec[0] = 2;
        assert!(!pkcs8_fill(&Lay8::P256 { v: 0, d: 1 }, &ec, Tracked::assume_new()).0);
        let r = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)];
        let (ok, k, _) = pkcs8_fill(&Lay8::Rsa { r }, &[1, 2, 3, 4, 5], Tracked::assume_new());
        assert!(ok && matches!(&k, KeyDer::Rsa { n, e, d, p, q } if [n, e, d, p, q] == [&vec![1], &vec![2], &vec![3], &vec![4], &vec![5]]));
        let l = KcLay {
            kp: (4, 5),
            kq: (7, 8),
            nq: vec![(14, 15)],
            na: vec![(17, 18)],
            nf: vec![(0, 1)],
            fr: vec![(24, 25)],
            fx: vec![(27, 28)],
            fc: vec![(30, 31)],
        };
        let mut kn = [Node { q: vec![], a: vec![] }];
        let mut kf = [Factor { r: vec![], e: 0, c: vec![] }];
        let (kp, kq, _) = key_cert_fill(&l, &kc_der, &mut kn, &mut kf, Tracked::assume_new());
        assert_eq!((kp, kq), (vec![5], vec![6]));
        assert_eq!((kn[0].q.clone(), kn[0].a.clone()), (vec![3], vec![2]));
        assert_eq!((kf[0].r.clone(), kf[0].e, kf[0].c.clone()), (vec![2], 1, vec![1]));
        // the PEM decode (SH-COST-PEM): the shape of a BEGIN line (CRLF), a text line and a dash line after a tab; the
        // text at two ranges; the pad counts; the decode of QQ== and QR== (a nonzero pad bit) and QUJD
        let (sh, _) = pem_shape(b"-----BEGIN K-----\r\n Qx+/=-\n\t-x\n", Tracked::assume_new());
        assert_eq!(sh, b"-----BEGIN K-----\r\n AAAA=\0\n\t-x\n".to_vec());
        assert_eq!(pem_text(b"ABCDEFGH", &[(1, 3), (5, 8)], Tracked::assume_new()).0, b"BCFGH".to_vec());
        assert_eq!((b64_pads(b"QQ=="), b64_pads(b"QUI="), b64_pads(b"QUJD")), (2, 1, 0));
        let (ok, d, _) = b64_dec(b"QQ==", 2, Tracked::assume_new());
        assert!(ok && d == vec![0x41]);
        let (ok, d, _) = b64_dec(b"QR==", 2, Tracked::assume_new());
        assert!(!ok && d == vec![0x41]);
        let (ok, d, _) = b64_dec(b"QUJD", 0, Tracked::assume_new());
        assert!(ok && d == b"ABC".to_vec());
    }

    #[test]
    fn loads_p256_and_rsa() {
        let l = run(&[], CERT, KEY).unwrap_or_else(|_| panic!("p256 refused"));
        assert_eq!(l.listen.b[17..19], [0x11, 0x51]);
        let l = run(&["[::1]:443"], RSA_CERT, RSA_KEY).unwrap_or_else(|_| panic!("rsa refused"));
        assert_eq!(l.listen.b[0], 6);
    }

    /// The authorities a certificate covers (RFC 9525 §6.3, §6.5): names without regard to case, a wildcard for exactly one
    /// label, addresses as addresses alone; never the common name, an email or a URI.
    #[test]
    fn names_cover() {
        let l = run(&[], NAMES, KEY).unwrap_or_else(|_| panic!("names refused"));
        let yes = [
            "example.com", "EXAMPLE.com:443", "example.com:", "example.com.", "EXAMPLE.com.:443", "x.wild.test.", "x.wild.test", "X.WILD.TEST:8443", "192.0.2.7", "192.0.2.7:443",
            "[2001:db8::1]", "[2001:DB8:0:0:0:0:0:1]:443", "[2001:db8::0.0.0.1]", "[2001:db8:0:0:0:0:0.0.0.1]",
        ];
        for a in yes {
            assert!(l.names.covers(a.as_bytes(), budget()), "{a} refused");
        }
        let no = [
            "", ":443", "cn.test", "localhost", "uri.test", "example.org", "example.co", "example.comm", "example.com..", ".", "x.example.com",
            "wild.test", ".wild.test", "*.wild.test", "x.y.wild.test", "w1.bad.test", "w*.bad.test", "*", "a.b.mid.test",
            "example.com:x", "example.com:443:443", "ex%61mple.com", "u@example.com", "192.0.2.8", "192.0.2", "0192.0.2.7", "192.0.2.7.",
            "[192.0.2.7]", "[2001:db8::0.0.1]", "[2001:db8:0.0.0.1::]", "[2001:db8:0:0:0:0:0:0.0.0.1]", "[0.0.0.1::1]", "[2001:db8::2]", "2001:db8::1", "[2001:db8::1", "[2001:db8::1]x", "\0\u{0}\u{2}\u{7}",
        ];
        for a in no {
            assert!(!l.names.covers(a.as_bytes(), budget()), "{a} covered");
        }
        assert!(!l.names.covers(&[b'a'; 600], budget()));
        let l = run(&[], CERT, KEY).unwrap_or_else(|_| panic!("p256 refused"));
        assert!(l.names.covers(b"localhost:4433", budget()) && l.names.covers(b"127.0.0.1", budget()) && !l.names.covers(b"[::1]", budget()));
    }

    /// `chain_schemes` of a PEM chain for KEY's certificate.
    fn chain_of(pem: &[u8]) -> Vec<u16> {
        let chain = certs_x(pem, Tracked::assume_new()).0.unwrap();
        let c = cert(&chain[0]).0.unwrap();
        let Spki::P256 { s, e } = c.spki else { panic!("not a P-256 certificate") };
        let pk = PubKey::P256(chain[0][s..e].try_into().unwrap());
        chain_x(&chain, &pk, Tracked::assume_new()).0.unwrap_or_else(|_| panic!("chain refused"))
    }

    /// RFC 8446 §4.4.2.2 frees a self-signed certificate's signature alone: the last one of ROLLOVER has one name for
    /// issuer and subject, and another key signed it (RFC 5280 §3.2).
    #[test]
    fn rollover_certificate_is_no_anchor() {
        assert!(run(&[], ANCHOR, KEY).is_ok() && run(&[], ROLLOVER, KEY).is_ok());
        assert_eq!(chain_of(ANCHOR), [0x0403]);
        assert_eq!(chain_of(ROLLOVER), [0x0403, 0x0503]);
        // self-signed, its authority key identifier its own
        assert!(chain_of(CERT).is_empty());
    }

    #[test]
    fn refusals_name_their_reason() {
        assert!(matches!(run(&["1.2.3:4"], CERT, KEY), Err(LoadErr::Address)));
        assert!(matches!(run(&["--chain-schemes"], CERT, KEY), Err(LoadErr::Usage)));
        assert!(matches!(run(&[], KEY, KEY), Err(LoadErr::CertFile)));
        // the certificate is not the key's
        assert!(matches!(run(&[], RSA_CERT, KEY), Err(LoadErr::CertKeyMismatch)));
        // the certificate names no host
        assert!(matches!(run(&[], RSA_NOSAN, RSA_KEY), Err(LoadErr::CertName)));
        // an RSA key without its certificate block
        let pk_only: Vec<u8> = RSA_KEY.split(|&b| b == b'\n').take_while(|l| !l.starts_with(b"-----BEGIN RSA")).flat_map(|l| l.iter().copied().chain([b'\n'])).collect();
        assert!(matches!(run(&[], RSA_CERT, &pk_only), Err(LoadErr::KeyFile)));
        // a P-256 key with an RSA KEY CERTIFICATE block
        let mut both = KEY.to_vec();
        both.extend_from_slice(&RSA_KEY[pk_only.len()..]);
        assert!(matches!(run(&[], CERT, &both), Err(LoadErr::KeyFile)));
    }
}
