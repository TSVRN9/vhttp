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
use crate::load::names::{names, Names, NAMES_MEM};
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
#[allow(unused_imports)]
use crypto::rsa::*;
use tls::config::*;
#[allow(unused_imports)]
use tls::server_msgs::*;
use byteq::octets::Octets;
use byteq::budget::{tick, Budget};
use byteq::drops::emptied;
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
// The loader's work (SH-COST, ruling SHL-R1: spent of the Budget, one unit per loop iteration, std linear ops charged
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

/// Two blocks' DER octets are within the size.
proof fn lemma_out_size_two(sb: Seq<SpecPemBlock>)
    requires
        sb.len() == 2,
    ensures
        sb[0].der.len() + sb[1].der.len() + 2 <= pem_out_size(sb),
{
    lemma_out_size_der(sb.drop_last(), 0);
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
    12 * args.len() + 6 * tot(args) + 4 + 43 * tot(files) + 30 + c_key(2 * tot(files)) + 875 * tot(files) + 2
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

/// `rsa_front`'s work on a PRIVATE KEY block of `a` octets and an RSA KEY CERTIFICATE of `c`.
spec fn c_rsa_front(a: nat, c: nat) -> nat {
    31 * c + 64 * (a + c) * (a + c)
}

/// `rsa_primes_x`'s work, as `c_rsa_front`'s.
spec fn c_rsa_primes(c: nat, a: nat) -> nat {
    c_pratt(c) + 2 * (11 * c + 10 * c * a)
}

/// `c_rsa_front` pays `key_cert` and the certificate's wipe.
proof fn lemma_c_rsa_front(a: nat, c: nat)
    ensures
        c_rsa_front(a, c) >= 31 * c,
{
    assert(64 * (a + c) * (a + c) >= 0) by (nonlinear_arith);
}

/// `key_x`'s parts add up to `c_key`: `pkcs8`, `key_cert`, the arithmetic, the Pratt certificates, the copies.
proof fn lemma_c_key_rsa(a: nat, c: nat, w0: nat, w1: nat, wp: nat, wx: nat)
    requires
        w0 <= 26 * a + 24,
        w1 <= c_rsa_front(a, c),
        wp <= c_rsa_primes(c, a),
        wx <= 6 * a + 2 * c + 2,
    ensures
        w0 + w1 + wp + wx <= c_key(a + c),
{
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
        kc_size(*kc) >= 0,
        31 * cb + c_rsa_arith_ok(n.len(), e.len(), d.len(), p.len(), q.len(), kc.kp@.len(), kc.kq@.len()) <= c_rsa_front(a, cb),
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
            + c_listed_in(q_lens(kc.nodes@), kc.nodes@.len(), lq) <= c_rsa_primes(cb.len(), a),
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
fn cross_eq(a: &[u8], s1: usize, e1: usize, b: &[u8], s2: usize, e2: usize, Tracked(bu): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bu).n() >= e1 - s1,
        s1 <= e1 <= a@.len(),
        s2 <= e2 <= b@.len(),
    ensures
        r == (a@.subrange(s1 as int, e1 as int) == b@.subrange(s2 as int, e2 as int)),
        0 <= old(bu).n() - final(bu).n() <= e1 - s1,
{
    if e1 - s1 != e2 - s2 {
        proof {
            assert(a@.subrange(s1 as int, e1 as int).len() != b@.subrange(s2 as int, e2 as int).len());
        }
        return false;
    }
    let ghost b0 = bu.n();
    let mut k: usize = 0;
    while k < e1 - s1
        invariant
            s1 <= e1 <= a@.len(),
            s2 <= e2 <= b@.len(),
            e1 - s1 == e2 - s2,
            k <= e1 - s1,
            forall|j: int| 0 <= j < k ==> #[trigger] a@[s1 + j] == b@[s2 + j],
            b0 == old(bu).n(),
            b0 >= e1 - s1,
            b0 - bu.n() == k,
        decreases e1 - s1 - k,
    {
        tick(Tracked(bu), 1);
        if a[s1 + k] != b[s2 + k] {
            proof {
                assert(a@.subrange(s1 as int, e1 as int)[k as int] != b@.subrange(s2 as int, e2 as int)[k as int]);
            }
            return false;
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
    true
}

/// `b == l` for a label constant, at most |l| units and |b|.
fn label_is(b: &Vec<u8>, l: &[u8], Tracked(bu): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bu).n() >= l@.len(),
    ensures
        r == (b@ == l@),
        0 <= old(bu).n() - final(bu).n() <= l@.len(),
        old(bu).n() - final(bu).n() <= b@.len(),
{
    let r = bytes_eq(b.as_slice(), 0, b.len(), l, Tracked(bu));
    proof {
        assert(b@.subrange(0, b@.len() as int) =~= b@);
    }
    r
}

/// A copy, one unit per octet.
fn copy_of(v: &Vec<u8>, Tracked(bu): Tracked<&mut Budget>) -> (r: Vec<u8>)
    requires
        old(bu).n() >= v@.len(),
    ensures
        r@ == v@,
        old(bu).n() - final(bu).n() == v@.len(),
{
    if v.len() > 0 {
        tick(Tracked(bu), v.len() as u64);
    }
    v.clone()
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
pub fn listen(argv: &[Vec<u8>], Tracked(bu): Tracked<&mut Budget>) -> (r: Option<Addr>)
    requires
        old(bu).n() >= 12 * argv@.len() + 6 * tot(argv@.map_values(|v: Vec<u8>| v@)) + 4,
    ensures
        r == match spec_args(argv@.map_values(|v: Vec<u8>| v@)) {
            None => None,
            Some(a) => spec_listen(argv@.map_values(|v: Vec<u8>| v@), a),
        },
        0 <= old(bu).n() - final(bu).n() <= 12 * argv@.len() + 6 * tot(argv@.map_values(|v: Vec<u8>| v@)) + 4,
{
    let a = args_x(argv, Tracked(bu));
    match a {
        None => None,
        Some(a) => listen_x(argv, &a, Tracked(bu)),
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

/// A refused chain let go, one unit per certificate.
fn free_chain(c: Vec<Vec<u8>>, Tracked(bu): Tracked<&mut Budget>)
    requires
        old(bu).n() >= c@.len(),
    ensures
        old(bu).n() - final(bu).n() == c@.len(),
{
    let ghost b0 = bu.n();
    let mut v = c;
    while v.len() > 0
        invariant
            b0 == old(bu).n(),
            b0 >= c@.len(),
            v@.len() <= c@.len(),
            b0 - bu.n() == c@.len() - v@.len(),
        decreases v@.len(),
    {
        tick(Tracked(bu), 1);
        let _x = v.pop();
    }
    emptied(v);
}

fn certs_x(f: &[u8], Tracked(bu): Tracked<&mut Budget>) -> (r: Option<Vec<Vec<u8>>>)
    requires
        old(bu).n() >= 24 * f@.len(),
    ensures
        match r {
            None => spec_certs(f@) is None,
            Some(v) => spec_certs(f@) == Some(v.deep_view()) && v@.len() >= 1 && v@.len() <= f@.len() && tot(
                v.deep_view(),
            ) <= f@.len(),
        },
        0 <= old(bu).n() - final(bu).n() <= 24 * f@.len(),
{
    reveal(spec_certs);
    let bs = pem(f, Tracked(bu));
    let bs = match bs {
        None => return None,
        Some(bs) => bs,
    };
    let ghost sb = bs.deep_view();
    let ghost b1 = bu.n();
    if bs.len() == 0 {
        proof {
            assert(sb.len() == 0);
        }
        emptied(bs);
        return None;
    }
    let lc = l_cert_x();
    let mut out: Vec<Vec<u8>> = Vec::with_capacity(bs.len());
    let mut i: usize = 0;
    proof {
        assert(sb.take(0) =~= Seq::<SpecPemBlock>::empty());
        lemma_out_size_take(sb, bs.len() as int);
    }
    while i < bs.len()
        invariant
            sb == bs.deep_view(),
            spec_pem(f@) == Some(sb),
            lc@ == l_cert(),
            i <= bs@.len(),
            out@.len() == i,
            forall|j: int| 0 <= j < i ==> (#[trigger] sb[j]).label == l_cert(),
            forall|j: int| 0 <= j < i ==> (#[trigger] out@[j])@ == sb[j].der,
            pem_out_size(sb) <= f@.len(),
            0 <= old(bu).n() - b1 <= 12 * f@.len(),
            b1 >= 12 * f@.len(),
            0 <= b1 - bu.n() <= pem_out_size(sb.take(i as int)),
        decreases bs@.len() - i,
    {
        proof {
            assert(sb[i as int] == bs@[i as int]@);
            lemma_out_size_take_step(sb, i as int);
            lemma_out_size_take(sb, i as int + 1);
        }
        tick(Tracked(bu), 1);
        let is_c = label_is(&bs[i].label, &lc, Tracked(bu));
        if !is_c {
            proof {
                reveal(spec_certs);
                assert(sb[i as int].label != l_cert());
                lemma_tot_der(sb);
            }
            free_blocks(bs, Tracked(bu));
            free_chain(out, Tracked(bu));
            return None;
        }
        out.push(copy_of(&bs[i].der, Tracked(bu)));
        proof {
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
    }
    free_blocks(bs, Tracked(bu));
    Some(out)
}

fn keyfile_x(f: &[u8], Tracked(bu): Tracked<&mut Budget>) -> (r: Option<(Vec<u8>, Option<Vec<u8>>)>)
    requires
        old(bu).n() >= 15 * f@.len() + 30,
    ensures
        match r {
            None => spec_keyfile(f@) is None,
            Some((kd, kc)) => spec_keyfile(f@) == Some((kd@, opt_view(kc))) && kd@.len() + opt_len(opt_view(kc)) <= 2
                * f@.len(),
        },
        0 <= old(bu).n() - final(bu).n() <= 15 * f@.len() + 30,
{
    reveal(spec_keyfile);
    let bs = pem(f, Tracked(bu));
    let mut bs = match bs {
        None => return None,
        Some(bs) => bs,
    };
    let ghost sb = bs.deep_view();
    let lk = l_key_x();
    let lr = l_rsa_x();
    let r = if bs.len() == 0 || bs.len() > 2 {
        None
    } else {
        proof {
            assert(sb[0] == bs@[0]@);
            lemma_out_size_der(sb, 0);
        }
        let is_k = label_is(&bs[0].label, &lk, Tracked(bu));
        if !is_k {
            None
        } else if bs.len() == 1 {
            Some((copy_of(&bs[0].der, Tracked(bu)), None))
        } else {
            proof {
                assert(sb[1] == bs@[1]@);
                lemma_out_size_two(sb);
            }
            let is_r = label_is(&bs[1].label, &lr, Tracked(bu));
            if !is_r {
                None
            } else {
                Some((copy_of(&bs[0].der, Tracked(bu)), Some(copy_of(&bs[1].der, Tracked(bu)))))
            }
        }
    };
    // the blocks' octets are the key's (tr-43): the copies picked are the loader's own to forget
    forget_blocks(&mut bs, Tracked(bu));
    free_blocks(bs, Tracked(bu));
    r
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

/// An RSA key's d, p and q zeroed and freed (tr-43). They are moved in, so the secret-reach check (tools/ct-driver/taint.txt)
/// sees no write to a value its caller also returns.
fn forget3(mut d: Vec<u8>, mut p: Vec<u8>, mut q: Vec<u8>, Tracked(bu): Tracked<&mut Budget>)
    requires
        old(bu).n() >= d@.len() + p@.len() + q@.len(),
    ensures
        final(bu).n() == old(bu).n() - (d@.len() + p@.len() + q@.len()),
{
    forget(&mut d, Tracked(bu));
    forget(&mut p, Tracked(bu));
    forget(&mut q, Tracked(bu));
    assert(d@ == zeroed(d@.len()) && p@ == zeroed(p@.len()) && q@ == zeroed(q@.len()));
}

/// A refused key's certificate zeroed and freed (tr-43), moved in as `forget3`'s are.
fn forget_kc(mut c: KeyCert, Tracked(bu): Tracked<&mut Budget>)
    requires
        old(bu).n() >= 2 * kc_size(c),
    ensures
        0 <= old(bu).n() - final(bu).n() <= 2 * kc_size(c),
{
    proof {
        lemma_kc_counts(&c);
    }
    forget_cert(&mut c, Tracked(bu));
    assert(c.kp@ == zeroed(c.kp@.len()) && c.kq@ == zeroed(c.kq@.len()));
    free_cert(c, Tracked(bu));
}

/// The parts of a key `rsa_arith` takes: none longer than n, and n of at most `RSA_PART` octets.
#[verifier::opaque]
spec fn part_lens(n: Seq<u8>, e: Seq<u8>, d: Seq<u8>, p: Seq<u8>, q: Seq<u8>) -> bool {
    &&& d.len() <= n.len() <= RSA_PART
    &&& e.len() <= n.len()
    &&& p.len() <= n.len()
    &&& q.len() <= n.len()
}

proof fn lemma_part_lens(n: Seq<u8>, e: Seq<u8>, d: Seq<u8>, p: Seq<u8>, q: Seq<u8>, kp: Seq<u8>, kq: Seq<u8>)
    requires
        rsa_arith(n, e, d, p, q, kp, kq),
    ensures
        part_lens(n, e, d, p, q),
{
    reveal(part_lens);
}

/// `key_rsa`'s first part: the RSA KEY CERTIFICATE and the arithmetic clauses (`spec_key`'s first two refusals).
fn rsa_front(n: &Vec<u8>, e: &Vec<u8>, d: &Vec<u8>, p: &Vec<u8>, q: &Vec<u8>, c: &Vec<u8>, Ghost(kd): Ghost<Seq<u8>>, Tracked(bu): Tracked<&mut Budget>) -> (r: Result<KeyCert, LoadErr>)
    requires
        old(bu).n() >= c_rsa_front(kd.len(), c@.len()),
        spec_pkcs8(kd) == Some(SpecKeyDer::Rsa { n: n@, e: e@, d: d@, p: p@, q: q@ }),
        n@.len() + e@.len() + d@.len() + p@.len() + q@.len() <= kd.len(),
    ensures
        match r {
            Ok(k) => spec_key_cert(c@) == Some(k@) && k.wf() && 0 <= kc_size(k) <= c@.len() && rsa_arith(
                n@,
                e@,
                d@,
                p@,
                q@,
                k.kp@,
                k.kq@,
            ) && part_lens(n@, e@, d@, p@, q@),
            Err(x) => allowed_key_err(kd, Some(c@), x),
        },
        0 <= old(bu).n() - final(bu).n() <= c_rsa_front(kd.len(), c@.len()),
{
    hide(c_rsa_front);
    hide(c_rsa_arith_ok);
    hide(rsa_arith);
    hide(kc_size);
    hide(layout_wf);
    proof {
        lemma_c_rsa_front(kd.len(), c@.len());
    }
    let kcert = match key_cert(c.as_slice(), Tracked(bu)) {
        None => {
            proof {
                lemma_rsa_err_prim(kd, n@, e@, d@, p@, q@, c@);
            }
            return Err(LoadErr::RsaPrimality);
        },
        Some(x) => x,
    };
    proof {
        lemma_rsa_arith_bound(n@, e@, d@, p@, q@, &kcert, kd.len(), c@.len());
    }
    let arith = rsa_arith_ok(n, e, d, p, q, &kcert.kp, &kcert.kq, Tracked(bu));
    if !arith {
        proof {
            lemma_rsa_err_arith(kd, n@, e@, d@, p@, q@, c@, kcert@);
        }
        forget_kc(kcert, Tracked(bu));
        return Err(LoadErr::RsaKey);
    }
    proof {
        lemma_part_lens(n@, e@, d@, p@, q@, kcert.kp@, kcert.kq@);
    }
    Ok(kcert)
}

/// `key_rsa`'s second part: the Pratt certificates check, and p and q are among their primes.
#[verifier::spinoff_prover]
fn rsa_primes_x(kcert: &KeyCert, p: &Vec<u8>, q: &Vec<u8>, Ghost(cb): Ghost<Seq<u8>>, Ghost(a): Ghost<nat>, Tracked(bu): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bu).n() >= c_rsa_primes(cb.len(), a),
        spec_key_cert(cb) == Some(kcert@),
        kcert.wf(),
        p@.len() <= a,
        q@.len() <= a,
    ensures
        r == rsa_primes(kcert@.nodes, p@, q@),
        0 <= old(bu).n() - final(bu).n() <= c_rsa_primes(cb.len(), a),
{
    // the key checks are CT roots: each runs whole, and only the combined verdict is branched on
    proof {
        lemma_primes_bound(kcert, cb, p@.len(), q@.len(), a);
    }
    let nodes = check_nodes(kcert.nodes.as_slice(), kcert.fs.as_slice(), kcert.nf.as_slice(), Tracked(bu));
    let p_in = prime_listed(kcert.nodes.as_slice(), p.as_slice(), Tracked(bu));
    let q_in = prime_listed(kcert.nodes.as_slice(), q.as_slice(), Tracked(bu));
    proof {
        lemma_listed_view(kcert.nodes@, kcert.fs@, kcert.nf@, os2ip(p@));
        lemma_listed_view(kcert.nodes@, kcert.fs@, kcert.nf@, os2ip(q@));
    }
    nodes & p_in & q_in
}

/// `key_rsa`'s last part: the key's n and d, d at n's length, each in a buffer of its own; the octets they were copied from,
/// and p and q, which nothing reads from here on, zeroed (tr-43).
fn rsa_make(n: Vec<u8>, e: Vec<u8>, d: Vec<u8>, p: Vec<u8>, q: Vec<u8>, Ghost(a): Ghost<nat>, Tracked(bu): Tracked<&mut Budget>) -> (r: (SigningKey, PubKey))
    requires
        old(bu).n() >= 6 * a + 2,
        n@.len() + e@.len() + d@.len() + p@.len() + q@.len() <= a,
        part_lens(n@, e@, d@, p@, q@),
    ensures
        r.0.parts_small(),
        r.0.wf(),
        r.0@ == SpecSigningKey::Rsa(SpecRsaKey(key_spec(n@, e@, d@, p@, q@))),
        r.1@ == (SpecSpki::Rsa { n: n@, e: e@ }),
        r.0.octets() <= a,
        0 <= old(bu).n() - final(bu).n() <= 6 * a + 2,
{
    proof {
        reveal(part_lens);
    }
    let ghost ks = SpecRsaKey(key_spec(n@, e@, d@, p@, q@));
    let mut dp = crate::load::big::pad(&d, n.len(), Tracked(bu));
    let dk = Octets::of(dp.as_slice(), Tracked(bu));
    let nk = Octets::of(n.as_slice(), Tracked(bu));
    forget(&mut dp, Tracked(bu));
    assert(dp@ == zeroed(dp@.len()));
    forget3(d, p, q, Tracked(bu));
    (SigningKey::Rsa(RsaKey { n: nk, d: dk, ks: Ghost(ks) }), PubKey::Rsa(n, e))
}

/// `key_x`'s RSA key: `key_cert`, the arithmetic, the Pratt certificates, the copies: what
/// `pkcs8` left of `c_key`.
fn key_rsa(
    n: Vec<u8>,
    e: Vec<u8>,
    d: Vec<u8>,
    p: Vec<u8>,
    q: Vec<u8>,
    c: &Vec<u8>,
    Ghost(kd): Ghost<Seq<u8>>,
    Tracked(bu): Tracked<&mut Budget>,
) -> (r: Result<(SigningKey, PubKey), LoadErr>)
    requires
        old(bu).n() >= c_key(kd.len() + c@.len()) - (26 * kd.len() + 24),
        spec_pkcs8(kd) == Some(SpecKeyDer::Rsa { n: n@, e: e@, d: d@, p: p@, q: q@ }),
        n@.len() + e@.len() + d@.len() + p@.len() + q@.len() <= kd.len(),
    ensures
        match r {
            Ok((k, pk)) => spec_key(kd, Some(c@)) == Ok::<(SpecSigningKey, SpecSpki), LoadErr>((k@, pk@)) && k.octets()
                <= kd.len() && k.parts_small() && k.wf(),
            Err(e) => allowed_key_err(kd, Some(c@), e),
        },
        0 <= old(bu).n() - final(bu).n() <= c_key(kd.len() + c@.len()) - (26 * kd.len() + 24),
{
    hide(c_key);
    hide(c_rsa_front);
    hide(c_rsa_primes);
    hide(rsa_arith);
    hide(kc_size);
    hide(rsa_primes);
    hide(key_spec);
    hide(layout_wf);
    reveal(spec_key);
    proof {
        // every part at its bound fits
        lemma_c_key_rsa(
            kd.len(),
            c@.len(),
            26 * kd.len() + 24,
            c_rsa_front(kd.len(), c@.len()),
            c_rsa_primes(c@.len(), kd.len()),
            6 * kd.len() + 2 * c@.len() + 2,
        );
    }
    let mut kcert = match rsa_front(&n, &e, &d, &p, &q, c, Ghost(kd), Tracked(bu)) {
        Err(x) => {
            forget3(d, p, q, Tracked(bu));
            return Err(x);
        },
        Ok(k) => k,
    };
    let primes = rsa_primes_x(&kcert, &p, &q, Ghost(c@), Ghost(kd.len()), Tracked(bu));
    // the certificate names p and q; it is done with (tr-43)
    proof {
        lemma_kc_counts(&kcert);
    }
    forget_cert(&mut kcert, Tracked(bu));
    free_cert(kcert, Tracked(bu));
    if !primes {
        forget3(d, p, q, Tracked(bu));
        return Err(LoadErr::RsaPrimality);
    }
    Ok(rsa_make(n, e, d, p, q, Ghost(kd.len()), Tracked(bu)))
}

/// The signing key and the public key its certificate must hold (`spec_key`). Its work is `c_key` of the key file's
/// octets: `pkcs8`, then P-256's public key, or the RSA key's checks.
pub fn key_x(kd: &[u8], kc: &Option<Vec<u8>>, Tracked(bu): Tracked<&mut Budget>) -> (r: Result<(SigningKey, PubKey), LoadErr>)
    requires
        old(bu).n() >= c_key(kd@.len() + opt_len(opt_view(*kc))),
    ensures
        match r {
            Ok((k, p)) => spec_key(kd@, opt_view(*kc)) == Ok::<(SpecSigningKey, SpecSpki), LoadErr>((k@, p@)) && k.octets()
                <= kd@.len() && k.parts_small() && k.wf(),
            Err(e) => allowed_key_err(kd@, opt_view(*kc), e),
        },
        0 <= old(bu).n() - final(bu).n() <= c_key(kd@.len() + opt_len(opt_view(*kc))),
{
    reveal(spec_key);
    proof {
        lemma_c_key_lb(kd@.len() + opt_len(opt_view(*kc)));
    }
    match pkcs8(kd, Tracked(bu)) {
        None => Err(LoadErr::KeyFormat),
        Some(KeyDer::Other) => Err(LoadErr::KeyAlgorithm),
        Some(KeyDer::P256 { mut d }) => {
            if kc.is_some() {
                wipe32(&mut d);
                return Err(LoadErr::KeyFile);
            }
            let ghost dv = d@;
            let (sk, _) = p256_signing_key(d, Tracked(bu));
            // the key holds its own copy (tr-43)
            wipe32(&mut d);
            assert(d@ == zeroed(32));
            match sk {
                None => Err(LoadErr::KeyRange),
                Some((k, q)) => Ok((k, PubKey::P256(q))),
            }
        },
        Some(KeyDer::Rsa { n, e, d, p, q }) => {
            let c = match kc {
                None => {
                    forget3(d, p, q, Tracked(bu));
                    return Err(LoadErr::KeyFile);
                },
                Some(c) => c,
            };
            proof {
                assert(spec_pkcs8(kd@) == Some(SpecKeyDer::Rsa { n: n@, e: e@, d: d@, p: p@, q: q@ }));
            }
            key_rsa(n, e, d, p, q, c, Ghost(kd@), Tracked(bu))
        },
    }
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

/// Every certificate's fields (`all_parse`, `infos`), at most 704 + 139 |c| units per certificate.
fn parse_all(chain: &Vec<Vec<u8>>, Tracked(bu): Tracked<&mut Budget>) -> (r: Option<Vec<CertInfo>>)
    requires
        old(bu).n() >= 704 * chain@.len() + 139 * tot(chain.deep_view()),
    ensures
        match r {
            None => !all_parse(chain.deep_view()),
            Some(v) => all_parse(chain.deep_view()) && ranges_wf(chain@, v@) && infos(chain.deep_view()) == cinfo(
                chain@,
                v@,
            ),
        },
        0 <= old(bu).n() - final(bu).n() <= 704 * chain@.len() + 139 * tot(chain.deep_view()),
{
    let ghost cd = chain.deep_view();
    let ghost b0 = bu.n();
    let mut v: Vec<CertInfo> = Vec::with_capacity(chain.len());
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
            b0 == old(bu).n(),
            b0 >= 704 * chain@.len() + 139 * tot(cd),
            0 <= b0 - bu.n() <= 704 * i + 139 * tot(cd.take(i as int)),
        decreases chain@.len() - i,
    {
        proof {
            assert(cd[i as int] == chain@[i as int]@);
            lemma_tot_take(cd, i as int);
            lemma_tot_mono(cd, i as int + 1);
        }
        tick(Tracked(bu), 1);
        match cert(chain[i].as_slice(), Tracked(bu)) {
            None => {
                proof {
                    lemma_parse_fail(cd, i as int);
                }
                return None;
            },
            Some(c) => v.push(c),
        }
        i += 1;
    }
    proof {
        lemma_parse_done(cd, chain@, v@);
        assert(cd.take(chain@.len() as int) =~= cd);
    }
    Some(v)
}

/// The end-entity certificate holds `pk`, at most 2 |b| units.
fn holds(b: &[u8], k: &Spki, pk: &PubKey, Tracked(bu): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bu).n() >= 2 * b@.len(),
        spki_wf(k@, b@.len() as int),
    ensures
        r == (k@.spki(b@) == pk@),
        0 <= old(bu).n() - final(bu).n() <= 2 * b@.len(),
{
    match (k, pk) {
        (Spki::P256 { s, e }, PubKey::P256(q)) => bytes_eq(b, *s, *e, q, Tracked(bu)),
        (Spki::Rsa { ns, ne, es, ee }, PubKey::Rsa(n, x)) => {
            let r1 = bytes_eq(b, *ns, *ne, n.as_slice(), Tracked(bu));
            let r2 = bytes_eq(b, *es, *ee, x.as_slice(), Tracked(bu));
            r1 && r2
        },
        _ => false,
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
    let c = cinfo(chain, v);
    assert forall|j: int| 0 <= j < c.len() - 1 implies (#[trigger] c[j]).issuer == c[j + 1].subject by {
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
fn order_x(chain: &Vec<Vec<u8>>, v: &Vec<CertInfo>, Tracked(bu): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bu).n() >= chain@.len() + tot(chain.deep_view()),
        ranges_wf(chain@, v@),
        v@.len() >= 1,
    ensures
        r == order_ok(cinfo(chain@, v@)),
        0 <= old(bu).n() - final(bu).n() <= chain@.len() + tot(chain.deep_view()),
{
    let last = v.len() - 1;
    let ghost cd = chain.deep_view();
    let ghost b0 = bu.n();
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
            b0 == old(bu).n(),
            b0 >= chain@.len() + tot(cd),
            0 <= b0 - bu.n() <= i + tot(cd.take(i as int)),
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
        tick(Tracked(bu), 1);
        let eq = cross_eq(chain[i].as_slice(), a.issuer_s, a.issuer_e, chain[i + 1].as_slice(), b.subject_s, b.subject_e, Tracked(bu));
        if !eq {
            proof {
                lemma_break_order(chain@, v@, i as int);
            }
            return false;
        }
        i += 1;
    }
    proof {
        lemma_links_order(chain@, v@);
        lemma_tot_mono(cd, i as int);
    }
    true
}

/// `schemes` of the parsed chain, when `schemes_ok`: the last certificate's issuer/subject comparison, one unit per
/// scheme.
fn schemes_x(chain: &Vec<Vec<u8>>, v: &Vec<CertInfo>, Tracked(bu): Tracked<&mut Budget>) -> (r: Option<Vec<u16>>)
    requires
        old(bu).n() >= chain@.len() + tot(chain.deep_view()),
        ranges_wf(chain@, v@),
        v@.len() >= 1,
    ensures
        match r {
            None => !schemes_ok(cinfo(chain@, v@)),
            Some(s) => schemes_ok(cinfo(chain@, v@)) && s@ == schemes(cinfo(chain@, v@)),
        },
        0 <= old(bu).n() - final(bu).n() <= chain@.len() + tot(chain.deep_view()),
{
    reveal(schemes_ok);
    reveal(schemes);
    let ghost c = cinfo(chain@, v@);
    let ghost cd = chain.deep_view();
    let last = v.len() - 1;
    let l = &v[last];
    proof {
        assert(cert_wf(v@[last as int]@, chain@[last as int]@.len() as int));
        assert(c.last() == c[last as int]);
        assert(cd[last as int] == chain@[last as int]@);
        lemma_tot_ge(cd, last as int);
    }
    let same = range_eq(chain[last].as_slice(), l.issuer_s, l.issuer_e, l.subject_s, l.subject_e, Tracked(bu));
    let ghost b1 = bu.n();
    let m = if same {
        last
    } else {
        v.len()
    };
    let mut out: Vec<u16> = Vec::with_capacity(m);
    let mut i: usize = 0;
    while i < m
        invariant
            v@.len() == chain@.len(),
            c == cinfo(chain@, v@),
            m == covered(c),
            m <= v@.len(),
            i <= m,
            out@.len() == i,
            forall|j: int| 0 <= j < i ==> (#[trigger] scheme_of(c[j].sig, pss_issuer(c, j))) == Some(out@[j]),
            cd == chain.deep_view(),
            0 <= old(bu).n() - b1 <= tot(cd),
            b1 >= chain@.len(),
            b1 - bu.n() == i,
        decreases m - i,
    {
        tick(Tracked(bu), 1);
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
                return None;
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
    Some(out)
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2
//# For maximum compatibility, all implementations SHOULD be prepared to
//# handle potentially extraneous certificates and arbitrary orderings
//# from any TLS version, with the exception of the end-entity certificate
//# which MUST be first.
/// The chain's checks and its `chain_schemes` (`spec_chain`), at most 710 units per certificate and 145 per octet.
pub fn chain_x(chain: &Vec<Vec<u8>>, pk: &PubKey, Tracked(bu): Tracked<&mut Budget>) -> (r: Result<Vec<u16>, LoadErr>)
    requires
        old(bu).n() >= 710 * chain@.len() + 145 * tot(chain.deep_view()),
        chain@.len() >= 1,
    ensures
        match r {
            Ok(s) => spec_chain(chain.deep_view(), pk@) == Ok::<Seq<u16>, LoadErr>(s@) && s@.len() <= chain@.len(),
            Err(e) => allowed_chain_err(chain.deep_view(), pk@, e),
        },
        0 <= old(bu).n() - final(bu).n() <= 710 * chain@.len() + 145 * tot(chain.deep_view()),
{
    reveal(spec_chain);
    let ghost cd = chain.deep_view();
    let v = match parse_all(chain, Tracked(bu)) {
        None => return Err(LoadErr::CertFormat),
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
        return Err(LoadErr::CertVersion);
    }
    match leaf.ds {
        Some(false) => return Err(LoadErr::CertKeyUsage),
        _ => {},
    }
    if !holds(chain[0].as_slice(), &leaf.spki, pk, Tracked(bu)) {
        return Err(LoadErr::CertKeyMismatch);
    }
    if !order_x(chain, &v, Tracked(bu)) {
        return Err(LoadErr::ChainOrder);
    }
    let s = match schemes_x(chain, &v, Tracked(bu)) {
        None => return Err(LoadErr::CertSignature),
        Some(s) => s,
    };
    if !cert_chain_fits(chain, Tracked(bu)) {
        return Err(LoadErr::ChainSize);
    }
    proof {
        assert(s@ == schemes(infos(cd)));
        assert(infos(cd).len() == cd.len()) by {
            reveal(infos);
        }
        assert(cd.len() == chain@.len());
        lemma_schemes_len(infos(cd));
    }
    Ok(s)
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

/// `load_front`'s and `certs_x`'s share of `c_load`, `fc` the certificate file's octets.
pub open spec fn c_front(sa: Seq<Seq<u8>>, fc: nat) -> nat {
    12 * sa.len() + 6 * tot(sa) + 4 + 24 * fc
}

/// `c_load` minus the chain's checks and the configuration: `c_front`, `keyfile_x`, `key_x` and the key's wipes, `fk` the
/// key file's octets.
pub open spec fn c_pre(sa: Seq<Seq<u8>>, sf: Seq<Seq<u8>>, fc: nat, fk: nat) -> nat {
    c_front(sa, fc) + 17 * fk + 30 + c_key(2 * tot(sf))
}

/// What `c_pre` leaves pays `chain_x`, `names`, `build_config` and a refused key's wipe and chain's frees: `n` certificates of `t` octets.
proof fn lemma_c_load_end(sa: Seq<Seq<u8>>, sf: Seq<Seq<u8>>, fc: nat, fk: nat, n: nat, t: nat)
    requires
        fc <= tot(sf),
        fk <= tot(sf),
        n <= tot(sf),
        t <= tot(sf),
    ensures
        c_load(sa, sf) - c_pre(sa, sf, fc, fk) >= 711 * n + 164 * t + 2 + c_build_config(cfg_cand(sa, sf)) + 2 * fk,
        c_load(sa, sf) - c_pre(sa, sf, fc, fk) >= 711 * n + 145 * t + 2 * fk,
{
}

/// `c_load` pays `c_pre`, whichever files are read, and a refused chain's frees.
proof fn lemma_c_load(sa: Seq<Seq<u8>>, sf: Seq<Seq<u8>>, fc: nat, fk: nat)
    requires
        fc <= tot(sf),
        fk <= tot(sf),
    ensures
        c_load(sa, sf) >= c_pre(sa, sf, fc, fk) + fc,
{
}

/// A prefix's octets are no more than all.
proof fn lemma_tot_upto(s: Seq<Seq<u8>>, i: int)
    requires
        0 <= i <= s.len(),
    ensures
        tot(s.take(i)) <= tot(s),
    decreases s.len(),
{
    if i < s.len() {
        lemma_tot_upto(s.drop_last(), i);
        assert(s.drop_last().take(i) =~= s.take(i));
    } else {
        assert(s.take(i) =~= s);
    }
}

/// The operator's files forgotten (tr-43): the key file's octets are the key. Called once `load` is done
/// with them (`shell::host::program`).
pub fn forget_files(fs: &mut Vec<Vec<u8>>, Tracked(bu): Tracked<&mut Budget>)
    requires
        old(bu).n() >= old(fs)@.len() + tot(old(fs).deep_view()),
    ensures
        final(fs)@.len() == old(fs)@.len(),
        forall|i: int| 0 <= i < final(fs)@.len() ==> (#[trigger] final(fs)@[i])@ == zeroed(old(fs)@[i]@.len()),
        old(bu).n() - final(bu).n() == old(fs)@.len() + tot(old(fs).deep_view()),
{
    let ghost s = fs.deep_view();
    let ghost b0 = bu.n();
    let mut i: usize = 0;
    while i < fs.len()
        invariant
            i <= fs@.len(),
            fs@.len() == old(fs)@.len(),
            s == old(fs).deep_view(),
            forall|j: int| 0 <= j < i ==> (#[trigger] fs@[j])@ == zeroed(old(fs)@[j]@.len()),
            forall|j: int| i <= j < fs@.len() ==> #[trigger] fs@[j] == old(fs)@[j],
            s.len() == fs@.len(),
            b0 == old(bu).n(),
            b0 >= fs@.len() + tot(s),
            b0 - bu.n() == i + tot(s.take(i as int)),
        decreases fs@.len() - i,
    {
        proof {
            assert(s[i as int] == old(fs)@[i as int]@);
            assert(s.take(i + 1).drop_last() =~= s.take(i as int));
            lemma_tot_upto(s, i + 1);
        }
        tick(Tracked(bu), 1);
        forget(&mut fs[i], Tracked(bu));
        i += 1;
    }
    assert(s.take(s.len() as int) =~= s);
}

/// `load`'s first part: the arguments, their count against the files', the listen address.
fn load_front(argv: &[Vec<u8>], files: &[Vec<u8>], Tracked(bu): Tracked<&mut Budget>) -> (r: Result<(Args, Addr), LoadErr>)
    requires
        old(bu).n() >= 12 * argv@.len() + 6 * tot(argv@.map_values(|v: Vec<u8>| v@)) + 4,
    ensures
        match r {
            Ok((a, listen)) => {
                &&& spec_args(argv@.map_values(|v: Vec<u8>| v@)) == Some(a@)
                &&& files@.len() == argv@.len()
                &&& a.cert < files@.len()
                &&& a.key < files@.len()
                &&& spec_listen(argv@.map_values(|v: Vec<u8>| v@), a@) == Some(listen)
            },
            Err(e) => allowed_load_err(argv@.map_values(|v: Vec<u8>| v@), files@.map_values(|v: Vec<u8>| v@), e),
        },
        0 <= old(bu).n() - final(bu).n() <= 12 * argv@.len() + 6 * tot(argv@.map_values(|v: Vec<u8>| v@)) + 4,
{
    let a = match args_x(argv, Tracked(bu)) {
        None => return Err(LoadErr::Usage),
        Some(a) => a,
    };
    if files.len() != argv.len() || a.cert >= files.len() || a.key >= files.len() {
        return Err(LoadErr::Usage);
    }
    match listen_x(argv, &a, Tracked(bu)) {
        None => Err(LoadErr::Address),
        Some(x) => Ok((a, x)),
    }
}

/// The loader (`spec_load`): the server's configuration and listen address from the operator's arguments and files.
/// Its work is `c_load`: linear in the octets, the RSA key's checks, and `build_config`'s.
pub fn load(argv: &[Vec<u8>], files: &[Vec<u8>], Tracked(bu): Tracked<&mut Budget>) -> (r: Result<Loaded, LoadErr>)
    requires
        old(bu).n() >= c_load(argv@.map_values(|v: Vec<u8>| v@), files@.map_values(|v: Vec<u8>| v@)),
    ensures
        match r {
            Ok(l) => spec_load(argv@.map_values(|v: Vec<u8>| v@), files@.map_values(|v: Vec<u8>| v@)) == Ok::<
                SpecLoad,
                LoadErr,
            >(SpecLoad { chains: l.cfg@, listen: l.listen, names: l.names@ }) && l.cfg@ == config_of(
                argv@.map_values(|v: Vec<u8>| v@),
                files@.map_values(|v: Vec<u8>| v@),
            )->Some_0.chains && l.cfg.wf() && l.cfg@.len() == 1 && l.names.wf() && l.names@ == spec_names(
                l.cfg@[0].der[0],
            ) && l.names.mem() <= NAMES_MEM && l.cfg.mem_len() <= CFG_MEM,
            Err(e) => allowed_load_err(argv@.map_values(|v: Vec<u8>| v@), files@.map_values(|v: Vec<u8>| v@), e),
        },
        0 <= old(bu).n() - final(bu).n() <= c_load(argv@.map_values(|v: Vec<u8>| v@), files@.map_values(|v: Vec<u8>| v@)),
{
    let ghost sa = argv@.map_values(|v: Vec<u8>| v@);
    let ghost sf = files@.map_values(|v: Vec<u8>| v@);
    proof {
        lemma_c_load(sa, sf, 0, 0);
    }
    let (a, listen) = match load_front(argv, files, Tracked(bu)) {
        Err(e) => return Err(e),
        Ok(x) => x,
    };
    proof {
        assert(sf[a.cert as int] == files@[a.cert as int]@);
        lemma_tot_ge(sf, a.cert as int);
        lemma_c_load(sa, sf, sf[a.cert as int].len(), 0);
    }
    let chain = match certs_x(files[a.cert].as_slice(), Tracked(bu)) {
        None => return Err(LoadErr::CertFile),
        Some(c) => c,
    };
    load_back(argv, files, a, listen, chain, Tracked(bu))
}

/// `load`'s second part, from the parsed certificate chain on: the key file, the key, the chain's checks, the
/// configuration, from what the arguments and the certificate file left (`c_front`).
#[verifier::spinoff_prover]
fn load_back(argv: &[Vec<u8>], files: &[Vec<u8>], a: Args, listen: Addr, chain: Vec<Vec<u8>>, Tracked(bu): Tracked<&mut Budget>) -> (r: Result<Loaded, LoadErr>)
    requires
        old(bu).n() >= c_load(argv@.map_values(|v: Vec<u8>| v@), files@.map_values(|v: Vec<u8>| v@)) - c_front(argv@.map_values(|v: Vec<u8>| v@), files@[a.cert as int]@.len()),
        spec_args(argv@.map_values(|v: Vec<u8>| v@)) == Some(a@),
        files@.len() == argv@.len(),
        a.cert < files@.len(),
        a.key < files@.len(),
        spec_listen(argv@.map_values(|v: Vec<u8>| v@), a@) == Some(listen),
        spec_certs(files@[a.cert as int]@) == Some(chain.deep_view()),
        chain@.len() >= 1,
        chain@.len() <= files@[a.cert as int]@.len(),
        tot(chain.deep_view()) <= files@[a.cert as int]@.len(),
    ensures
        match r {
            Ok(l) => spec_load(argv@.map_values(|v: Vec<u8>| v@), files@.map_values(|v: Vec<u8>| v@)) == Ok::<
                SpecLoad,
                LoadErr,
            >(SpecLoad { chains: l.cfg@, listen: l.listen, names: l.names@ }) && l.cfg@ == config_of(
                argv@.map_values(|v: Vec<u8>| v@),
                files@.map_values(|v: Vec<u8>| v@),
            )->Some_0.chains && l.cfg.wf() && l.cfg@.len() == 1 && l.names.wf() && l.names@ == spec_names(
                l.cfg@[0].der[0],
            ) && l.names.mem() <= NAMES_MEM && l.cfg.mem_len() <= CFG_MEM,
            Err(e) => allowed_load_err(argv@.map_values(|v: Vec<u8>| v@), files@.map_values(|v: Vec<u8>| v@), e),
        },
        0 <= old(bu).n() - final(bu).n() <= c_load(argv@.map_values(|v: Vec<u8>| v@), files@.map_values(|v: Vec<u8>| v@)) - c_front(argv@.map_values(|v: Vec<u8>| v@), files@[a.cert as int]@.len()),
{
    hide(c_key);
    hide(c_load);
    hide(cfg_cand);
    let ghost sa = argv@.map_values(|v: Vec<u8>| v@);
    let ghost sf = files@.map_values(|v: Vec<u8>| v@);
    let ghost fc = files@[a.cert as int]@.len();
    let ghost fk = files@[a.key as int]@.len();
    proof {
        assert(sf[a.cert as int] == files@[a.cert as int]@);
        assert(sf[a.key as int] == files@[a.key as int]@);
        lemma_tot_ge(sf, a.cert as int);
        lemma_tot_ge(sf, a.key as int);
        lemma_c_load(sa, sf, fc, fk);
    }
    let (mut kd, mut kc) = match keyfile_x(files[a.key].as_slice(), Tracked(bu)) {
        None => {
            free_chain(chain, Tracked(bu));
            return Err(LoadErr::KeyFile);
        },
        Some(x) => x,
    };
    let ghost kdv = kd@;
    let ghost kcv = opt_view(kc);
    proof {
        lemma_c_key_mono(kdv.len() + opt_len(kcv), 2 * tot(sf));
    }
    let ky = key_x(kd.as_slice(), &kc, Tracked(bu));
    // the key's DER and its certificate's are done with (tr-43)
    forget(&mut kd, Tracked(bu));
    if let Some(c) = &mut kc {
        forget(c, Tracked(bu));
    }
    assert(kd@ == zeroed(kdv.len()));
    let (key, pk) = match ky {
        Err(e) => {
            free_chain(chain, Tracked(bu));
            return Err(e);
        },
        Ok(x) => x,
    };
    load_end(argv, files, a, listen, chain, key, pk, Ghost(kdv), Ghost(kcv), Tracked(bu))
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

/// A refused key is not used: its secret parts are wiped (tr-43).
fn key_drop(mut key: SigningKey, Tracked(bu): Tracked<&mut Budget>)
    requires
        old(bu).n() >= key.octets(),
        key.wf(),
    ensures
        0 <= old(bu).n() - final(bu).n() <= key.octets(),
{
    match &mut key {
        SigningKey::EcdsaP256(d) => {
            wipe32(d);
        },
        SigningKey::Rsa(k) => {
            k.d.wipe(Tracked(bu));
        },
    }
    assert(key matches SigningKey::EcdsaP256(d) ==> d@ == zeroed(32));
    assert(key matches SigningKey::Rsa(k) ==> k.d@ == zeroed(k.d@.len()));
}

/// The keys of a refused configuration, let go: the one there is, wiped (tr-43); the rest are blank.
fn keys_drop(keys: [SigningKey; MAX_CHAINS], Tracked(bu): Tracked<&mut Budget>)
    requires
        old(bu).n() >= keys@[0].octets(),
        keys@[0].wf(),
        keys_blank(keys@, 1),
    ensures
        0 <= old(bu).n() - final(bu).n() <= keys@[0].octets(),
{
    let mut keys = keys;
    match &mut keys[0] {
        SigningKey::EcdsaP256(d) => {
            wipe32(d);
        },
        SigningKey::Rsa(k) => {
            k.d.wipe(Tracked(bu));
        },
    }
    assert(keys@[0] matches SigningKey::EcdsaP256(d) ==> d@ == zeroed(32));
    assert(keys@[0] matches SigningKey::Rsa(k) ==> k.d@ == zeroed(k.d@.len()));
}

/// The configuration of the one chain `load` read (split from `load_end` for the rlimit). It holds what it reads of the
/// chain in buffers of its own, so the certificates are freed either way; a refused key is wiped (tr-43).
fn build_one(cc: CertChain, key: SigningKey, Tracked(bu): Tracked<&mut Budget>) -> (r: Option<ServerConfig>)
    requires
        old(bu).n() >= c_build_config(seq![cc@]) + 1 + cc.der@.len() + key.octets(),
        key_wf(key@),
        key.wf(),
        cc@.key == key@,
        cert_chain_ok(cc.der.deep_view()),
        key.parts_small(),
    ensures
        r is Some <==> chain_capped(cc.der.deep_view()) && n_schemes(seq![cc@]) <= MAX_SCHEMES,
        r matches Some(c) ==> c@ == seq![cc@] && c.wf() && c.mem_len() <= CFG_MEM && c.held()@[0] == key && keys_blank(
            c.held()@,
            1,
        ),
        0 <= old(bu).n() - final(bu).n() <= c_build_config(seq![cc@]) + 1 + cc.der@.len() + (if r is Some {
            0
        } else {
            key.octets()
        }),
{
    let ghost ccv = cc@;
    let ghost cc0 = cc;
    let mut keys = blank_keys();
    keys[0] = key;
    let mut v = vec![cc];
    proof {
        assert(v@[0] == cc0);
        assert(v.deep_view() =~= seq![ccv]);
    }
    let r = match build_config(&v, keys, Tracked(bu)) {
        Err(ks) => {
            keys_drop(ks, Tracked(bu));
            None
        },
        Ok(c) => Some(c),
    };
    tick(Tracked(bu), 1);
    if let Some(c) = v.pop() {
        let CertChain { der, chain_schemes: _, key: _ } = c;
        free_chain(der, Tracked(bu));
    }
    emptied(v);
    r
}

/// `load`'s last part, from the checked key on: the chain's checks and the configuration, from what `c_pre` leaves.
#[verifier::spinoff_prover]
fn load_end(argv: &[Vec<u8>], files: &[Vec<u8>], a: Args, listen: Addr, chain: Vec<Vec<u8>>, key: SigningKey, pk: PubKey, Ghost(kdv): Ghost<Seq<u8>>, Ghost(kcv): Ghost<Option<Seq<u8>>>, Tracked(bu): Tracked<&mut Budget>) -> (r: Result<Loaded, LoadErr>)
    requires
        old(bu).n() >= c_load(argv@.map_values(|v: Vec<u8>| v@), files@.map_values(|v: Vec<u8>| v@)) - c_pre(
            argv@.map_values(|v: Vec<u8>| v@),
            files@.map_values(|v: Vec<u8>| v@),
            files@[a.cert as int]@.len(),
            files@[a.key as int]@.len(),
        ),
        spec_args(argv@.map_values(|v: Vec<u8>| v@)) == Some(a@),
        files@.len() == argv@.len(),
        a.cert < files@.len(),
        a.key < files@.len(),
        spec_listen(argv@.map_values(|v: Vec<u8>| v@), a@) == Some(listen),
        spec_certs(files@[a.cert as int]@) == Some(chain.deep_view()),
        chain@.len() >= 1,
        chain@.len() <= files@[a.cert as int]@.len(),
        tot(chain.deep_view()) <= files@[a.cert as int]@.len(),
        spec_keyfile(files@[a.key as int]@) == Some((kdv, kcv)),
        spec_key(kdv, kcv) == Ok::<(SpecSigningKey, SpecSpki), LoadErr>((key@, pk@)),
        key.octets() <= 2 * files@[a.key as int]@.len(),
        key.parts_small(),
        key.wf(),
    ensures
        match r {
            Ok(l) => spec_load(argv@.map_values(|v: Vec<u8>| v@), files@.map_values(|v: Vec<u8>| v@)) == Ok::<
                SpecLoad,
                LoadErr,
            >(SpecLoad { chains: l.cfg@, listen: l.listen, names: l.names@ }) && l.cfg@ == config_of(
                argv@.map_values(|v: Vec<u8>| v@),
                files@.map_values(|v: Vec<u8>| v@),
            )->Some_0.chains && l.cfg.wf() && l.cfg@.len() == 1 && l.names.wf() && l.names@ == spec_names(
                l.cfg@[0].der[0],
            ) && l.names.mem() <= NAMES_MEM && l.cfg.mem_len() <= CFG_MEM,
            Err(e) => allowed_load_err(argv@.map_values(|v: Vec<u8>| v@), files@.map_values(|v: Vec<u8>| v@), e),
        },
        0 <= old(bu).n() - final(bu).n() <= c_load(argv@.map_values(|v: Vec<u8>| v@), files@.map_values(|v: Vec<u8>| v@)) - c_pre(
            argv@.map_values(|v: Vec<u8>| v@),
            files@.map_values(|v: Vec<u8>| v@),
            files@[a.cert as int]@.len(),
            files@[a.key as int]@.len(),
        ),
{
    hide(spec_load);
    hide(cfg_cand);
    hide(c_load);
    let ghost sa = argv@.map_values(|v: Vec<u8>| v@);
    let ghost sf = files@.map_values(|v: Vec<u8>| v@);
    let ghost fc = files@[a.cert as int]@.len();
    let ghost fk = files@[a.key as int]@.len();
    let ghost cn = chain@.len();
    let ghost ct = tot(chain.deep_view());
    proof {
        assert(sf[a.cert as int] == files@[a.cert as int]@);
        assert(sf[a.key as int] == files@[a.key as int]@);
        lemma_tot_ge(sf, a.cert as int);
        lemma_tot_ge(sf, a.key as int);
        lemma_load_tail(sa, sf, a@, listen, chain.deep_view(), kdv, kcv, key@, pk@);
    }
    proof {
        lemma_c_load_end(sa, sf, fc, fk, cn, ct);
    }
    let cs = match chain_x(&chain, &pk, Tracked(bu)) {
        Err(e) => {
            // a refused key is not used: its secret parts are wiped (tr-43)
            key_drop(key, Tracked(bu));
            free_chain(chain, Tracked(bu));
            return Err(e);
        },
        Ok(s) => s,
    };
    proof {
        lemma_key_wf(kdv, kcv);
        lemma_chain_ok(chain.deep_view(), pk@);
        assert(chain.deep_view()[0] == chain@[0]@);
        assert(chain.deep_view()[0].len() <= 0xff_ffff);
    }
    proof {
        lemma_tot_ge(chain.deep_view(), 0);
    }
    let nm = names(chain[0].as_slice(), Tracked(bu));
    let cc = CertChain { der: chain, chain_schemes: cs, key: Ghost(key@) };
    let ghost ccv = cc@;
    proof {
        assert(cfg_cand(sa, sf) == seq![ccv]);
    }
    match build_one(cc, key, Tracked(bu)) {
        None => Err(LoadErr::ChainSize),
        Some(cfg) => {
            match nm {
                None => {
                    keys_drop(cfg.into_keys(), Tracked(bu));
                    Err(LoadErr::CertName)
                },
                Some(names) => {
                    proof {
                        lemma_config_wf(sa, sf);
                        lemma_first_len(ccv.der);
                    }
                    Ok(Loaded { cfg, listen, names })
                },
            }
        },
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
    const RSA_KEY: &[u8] = include_bytes!("../../tests/data/rsa-key.pem");

    fn budget() -> Tracked<&'static mut Budget> {
        Tracked::assume_new()
    }

    fn run(extra: &[&str], cert: &[u8], key: &[u8]) -> Result<Loaded, LoadErr> {
        let mut argv: Vec<Vec<u8>> = ["--cert", "c.pem", "--key", "k.pem"].iter().map(|a| a.as_bytes().to_vec()).collect();
        let mut files = vec![Vec::new(), cert.to_vec(), Vec::new(), key.to_vec()];
        for a in extra {
            argv.push(a.as_bytes().to_vec());
            files.push(Vec::new());
        }
        load(&argv, &files, budget())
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
        assert!(check_nodes(&ns, &fs, &nf, Tracked::assume_new()));
        // witness 2 for 7: 2^3 = 1 mod 7, so the factor 2's Lucas clause fails
        let ns_bad = [Node { q: vec![3], a: vec![2] }, Node { q: vec![7], a: vec![2] }];
        assert!(!check_nodes(&ns_bad, &fs, &nf, Tracked::assume_new()));
        assert!(prime_listed(&ns, &[7], budget()));
        assert!(!prime_listed(&ns, &[5], budget()));
        // RSA_KEY's integers are the loader's
        let (kd, kc) = keyfile_x(RSA_KEY, Tracked::assume_new()).unwrap();
        let kcert = key_cert(kc.as_ref().unwrap(), budget()).unwrap();
        let Some(KeyDer::Rsa { n, e, d, p, q }) = pkcs8(&kd, budget()) else { panic!("not an RSA key") };
        assert_eq!((n.clone(), e.clone(), d.clone(), p.clone(), q.clone()), (unhex(RSA_N), unhex(RSA_E), unhex(RSA_D), unhex(RSA_P), unhex(RSA_Q)));
        assert_eq!((kcert.kp.clone(), kcert.kq.clone()), (unhex(RSA_KP), unhex(RSA_KQ)));
        assert!(rsa_arith_ok(&n, &e, &d, &p, &q, &kcert.kp, &kcert.kq, budget()));
        // d's last octet changed: e d - 1 is no longer kp (p - 1)
        let mut d2 = d.clone();
        let last = d2.len() - 1;
        d2[last] ^= 1;
        assert!(!rsa_arith_ok(&n, &e, &d2, &p, &q, &kcert.kp, &kcert.kq, budget()));
        // the shape pass (SH-LOAD): an INTEGER 00 85 keeps 00's class and 85's top bit; a toy certificate (kp 5, kq 6,
        // the node 3 with witness 2 and the factor 2^1, cofactor 1) keeps its headers and each content octet's class
        assert_eq!(der_shape(&unhex("300402020085"), budget()), unhex("300402020080"));
        let kc_der = unhex("301d02010502010630153013020103020102300b3009020102020101020101");
        assert_eq!(der_shape(&kc_der, budget()), unhex("301d02010102010130153013020101020101300b3009020101020101020101"));
        // the fills: copies at the layout's ranges, the ECPrivateKey's version bit
        assert!(matches!(pkcs8_fill(&Lay8::Other, &[0], budget()), (true, KeyDer::Other)));
        let mut ec: Vec<u8> = [vec![1u8], (0u8..32).collect()].concat();
        let (ok, k) = pkcs8_fill(&Lay8::P256 { v: 0, d: 1 }, &ec, budget());
        assert!(ok && matches!(k, KeyDer::P256 { d } if d.to_vec() == (0u8..32).collect::<Vec<u8>>()));
        ec[0] = 2;
        assert!(!pkcs8_fill(&Lay8::P256 { v: 0, d: 1 }, &ec, budget()).0);
        let r = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)];
        let (ok, k) = pkcs8_fill(&Lay8::Rsa { r }, &[1, 2, 3, 4, 5], budget());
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
        let (kp, kq) = key_cert_fill(&l, &kc_der, &mut kn, &mut kf, budget());
        assert_eq!((kp, kq), (vec![5], vec![6]));
        assert_eq!((kn[0].q.clone(), kn[0].a.clone()), (vec![3], vec![2]));
        assert_eq!((kf[0].r.clone(), kf[0].e, kf[0].c.clone()), (vec![2], 1, vec![1]));
        // the PEM decode (SH-COST-PEM): the shape of a BEGIN line (CRLF), a text line and a dash line after a tab; the
        // text at two ranges; the pad counts; the decode of QQ== and QR== (a nonzero pad bit) and QUJD
        let sh = pem_shape(b"-----BEGIN K-----\r\n Qx+/=-\n\t-x\n", budget());
        assert_eq!(sh, b"-----BEGIN K-----\r\n AAAA=\0\n\t-x\n".to_vec());
        assert_eq!(pem_text(b"ABCDEFGH", &[(1, 3), (5, 8)], budget()), b"BCFGH".to_vec());
        assert_eq!((b64_pads(b"QQ=="), b64_pads(b"QUI="), b64_pads(b"QUJD")), (2, 1, 0));
        let (ok, d) = b64_dec(b"QQ==", 2, budget());
        assert!(ok && d == vec![0x41]);
        let (ok, d) = b64_dec(b"QR==", 2, budget());
        assert!(!ok && d == vec![0x41]);
        let (ok, d) = b64_dec(b"QUJD", 0, budget());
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
