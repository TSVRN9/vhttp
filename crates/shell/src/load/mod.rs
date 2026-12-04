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
pub mod der;
pub mod pem;
pub mod pkcs8;
pub mod pratt;
pub mod rsakey;
pub mod x509;

use crate::load::addr::*;
use crate::load::args::*;
use crate::load::der::*;
use crate::load::pem::*;
use crate::load::pkcs8::*;
use crate::load::pratt::*;
use crate::load::rsakey::*;
use crate::load::x509::*;
use crate::theorem::Addr;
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
    /// The chain does not fit a Certificate message (RFC 8446 §4.4.2: entries of at most 2^24 - 1 octets).
    ChainSize,
}

/// What the loader produces: the one certificate chain with its key, and the listen address.
pub struct SpecLoad {
    pub chains: Seq<SpecCertChain>,
    pub listen: Addr,
}

pub struct Loaded {
    pub cfg: ServerConfig,
    pub listen: Addr,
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
                    Ok((SpecSigningKey::Rsa(key_spec(n, e, d, p, q)), SpecSpki::Rsa { n, e }))
                },
            },
        },
    }
}

pub open spec fn allowed_key_err(kd: Seq<u8>, kc: Option<Seq<u8>>, e: LoadErr) -> bool {
    spec_key(kd, kc) == Err::<(SpecSigningKey, SpecSpki), LoadErr>(e)
}

/// The fields of every certificate (`all_parse` first).
pub open spec fn infos(chain: Seq<Seq<u8>>) -> Seq<SpecCertInfo> {
    Seq::new(chain.len(), |i: int| spec_cert(chain[i])->Some_0)
}

pub open spec fn all_parse(chain: Seq<Seq<u8>>) -> bool {
    forall|i: int| 0 <= i < chain.len() ==> (#[trigger] spec_cert(chain[i])) is Some
}

/// Each certificate's issuer is the next one's subject.
pub open spec fn order_ok(c: Seq<SpecCertInfo>) -> bool {
    forall|i: int| 0 <= i < c.len() - 1 ==> (#[trigger] c[i]).issuer == c[i + 1].subject
}

/// The certificates `chain_schemes` covers: all but a last, self-issued one (the anchor, RFC 8446 §4.4.2.2:
/// "certificates that are self-signed ... MAY be signed with any algorithm").
pub open spec fn covered(c: Seq<SpecCertInfo>) -> int {
    if c.len() > 0 && c.last().issuer == c.last().subject {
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

pub open spec fn schemes_ok(c: Seq<SpecCertInfo>) -> bool {
    forall|i: int| 0 <= i < covered(c) ==> (#[trigger] scheme_of(c[i].sig, pss_issuer(c, i))) is Some
}

pub open spec fn schemes(c: Seq<SpecCertInfo>) -> Seq<u16> {
    Seq::new(covered(c) as nat, |i: int| scheme_of(c[i].sig, pss_issuer(c, i))->Some_0)
}

/// The chain's checks against the key's public key `pk`, and its `chain_schemes`.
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

pub open spec fn allowed_chain_err(chain: Seq<Seq<u8>>, pk: SpecSpki, e: LoadErr) -> bool {
    spec_chain(chain, pk) == Err::<Seq<u16>, LoadErr>(e)
}

/// The loader's spec: `args` are the arguments after the program name, `files[i]` the contents of the file `args[i]`
/// names (empty when it names none; `crates/os`'s `inputs`).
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
                                Ok(cs) => Ok(
                                    SpecLoad {
                                        chains: seq![SpecCertChain { der: chain, chain_schemes: cs, key }],
                                        listen,
                                    },
                                ),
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

pub proof fn lemma_allowed_chain_err_rejects()
    ensures
        !allowed_chain_err(seq![Seq::empty()], SpecSpki::Other, LoadErr::Address),
{
    let ch = seq![Seq::<u8>::empty()];
    assert(spec_tlv(ch[0], 0) is None);
    assert(spec_cert_r(ch[0]) is None);
    assert(spec_cert(ch[0]) is None);
    assert(!all_parse(ch));
    reveal(spec_chain);
}

} // verus!
