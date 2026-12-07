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
pub mod pem;
pub mod pemshape;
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
    /// The chain does not fit a Certificate message (RFC 8446 §4.4.2: entries of at most 2^24 - 1 octets), or exceeds
    /// the server's configuration limits (`tls::config`: `MAX_CERT_CHAIN` octets of entries, `MAX_SCHEMES` schemes).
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
                                    } else {
                                        Ok(SpecLoad { chains: cfg, listen })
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

/// `a[s1..e1] == b[s2..e2]`.
fn cross_eq(a: &[u8], s1: usize, e1: usize, b: &[u8], s2: usize, e2: usize) -> (r: bool)
    requires
        s1 <= e1 <= a@.len(),
        s2 <= e2 <= b@.len(),
    ensures
        r == (a@.subrange(s1 as int, e1 as int) == b@.subrange(s2 as int, e2 as int)),
{
    if e1 - s1 != e2 - s2 {
        proof {
            assert(a@.subrange(s1 as int, e1 as int).len() != b@.subrange(s2 as int, e2 as int).len());
        }
        return false;
    }
    let mut k: usize = 0;
    while k < e1 - s1
        invariant
            s1 <= e1 <= a@.len(),
            s2 <= e2 <= b@.len(),
            e1 - s1 == e2 - s2,
            k <= e1 - s1,
            forall|j: int| 0 <= j < k ==> #[trigger] a@[s1 + j] == b@[s2 + j],
        decreases e1 - s1 - k,
    {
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

/// `b == l` for a label constant.
fn label_is(b: &Vec<u8>, l: &[u8]) -> (r: bool)
    ensures
        r == (b@ == l@),
{
    let r = bytes_eq(b.as_slice(), 0, b.len(), l).0;
    proof {
        assert(b@.subrange(0, b@.len() as int) =~= b@);
    }
    r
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
/// them for `Usage` or `Address`: what the adapter binds before `boot`.
pub fn listen(argv: &[Vec<u8>]) -> (r: Option<Addr>)
    ensures
        r == match spec_args(argv@.map_values(|v: Vec<u8>| v@)) {
            None => None,
            Some(a) => spec_listen(argv@.map_values(|v: Vec<u8>| v@), a),
        },
{
    match args(argv).0 {
        None => None,
        Some(a) => listen_x(argv, &a),
    }
}

fn listen_x(argv: &[Vec<u8>], a: &Args) -> (r: Option<Addr>)
    ensures
        r == spec_listen(argv@.map_values(|v: Vec<u8>| v@), a@),
{
    reveal(spec_listen);
    match a.addr {
        None => Some(default_listen()),
        Some(i) => if i < argv.len() {
            proof {
                assert(argv@.map_values(|v: Vec<u8>| v@)[i as int] == argv@[i as int]@);
            }
            addr(argv[i].as_slice()).0
        } else {
            None
        },
    }
}

fn certs_x(f: &[u8]) -> (r: Option<Vec<Vec<u8>>>)
    ensures
        match r {
            None => spec_certs(f@) is None,
            Some(v) => spec_certs(f@) == Some(v.deep_view()) && v@.len() >= 1,
        },
{
    reveal(spec_certs);
    let (bs, Ghost(_c)) = pem(f);
    let bs = match bs {
        None => return None,
        Some(bs) => bs,
    };
    let ghost sb = bs.deep_view();
    if bs.len() == 0 {
        proof {
            assert(sb.len() == 0);
        }
        return None;
    }
    let lc = l_cert_x();
    let mut out: Vec<Vec<u8>> = Vec::with_capacity(bs.len());
    let mut i: usize = 0;
    while i < bs.len()
        invariant
            sb == bs.deep_view(),
            spec_pem(f@) == Some(sb),
            lc@ == l_cert(),
            i <= bs@.len(),
            out@.len() == i,
            forall|j: int| 0 <= j < i ==> (#[trigger] sb[j]).label == l_cert(),
            forall|j: int| 0 <= j < i ==> (#[trigger] out@[j])@ == sb[j].der,
        decreases bs@.len() - i,
    {
        proof {
            assert(sb[i as int] == bs@[i as int]@);
        }
        if !label_is(&bs[i].label, &lc) {
            proof {
                reveal(spec_certs);
                assert(sb[i as int].label != l_cert());
            }
            return None;
        }
        out.push(bs[i].der.clone());
        i += 1;
    }
    proof {
        assert(out.deep_view() =~= sb.map_values(|b: SpecPemBlock| b.der));
    }
    Some(out)
}

fn keyfile_x(f: &[u8]) -> (r: Option<(Vec<u8>, Option<Vec<u8>>)>)
    ensures
        match r {
            None => spec_keyfile(f@) is None,
            Some((kd, kc)) => spec_keyfile(f@) == Some((kd@, opt_view(kc))),
        },
{
    reveal(spec_keyfile);
    let (bs, Ghost(_c)) = pem(f);
    let bs = match bs {
        None => return None,
        Some(bs) => bs,
    };
    let ghost sb = bs.deep_view();
    let lk = l_key_x();
    let lr = l_rsa_x();
    if bs.len() == 0 || bs.len() > 2 {
        return None;
    }
    proof {
        assert(sb[0] == bs@[0]@);
    }
    if !label_is(&bs[0].label, &lk) {
        return None;
    }
    if bs.len() == 1 {
        return Some((bs[0].der.clone(), None));
    }
    proof {
        assert(sb[1] == bs@[1]@);
    }
    if !label_is(&bs[1].label, &lr) {
        return None;
    }
    Some((bs[0].der.clone(), Some(bs[1].der.clone())))
}

/// The signing key and the public key its certificate must hold (`spec_key`).
pub fn key_x(kd: &[u8], kc: &Option<Vec<u8>>) -> (r: Result<(SigningKey, PubKey), LoadErr>)
    ensures
        match r {
            Ok((k, p)) => spec_key(kd@, opt_view(*kc)) == Ok::<(SpecSigningKey, SpecSpki), LoadErr>((k@, p@)),
            Err(e) => allowed_key_err(kd@, opt_view(*kc), e),
        },
{
    reveal(spec_key);
    match pkcs8(kd).0 {
        None => Err(LoadErr::KeyFormat),
        Some(KeyDer::Other) => Err(LoadErr::KeyAlgorithm),
        Some(KeyDer::P256 { d }) => {
            if kc.is_some() {
                return Err(LoadErr::KeyFile);
            }
            match p256_signing_key(d).0 {
                None => Err(LoadErr::KeyRange),
                Some((k, q)) => Ok((k, PubKey::P256(q))),
            }
        },
        Some(KeyDer::Rsa { n, e, d, p, q }) => {
            let c = match kc {
                None => return Err(LoadErr::KeyFile),
                Some(c) => c,
            };
            let kcert = match key_cert(c.as_slice()).0 {
                None => return Err(LoadErr::RsaPrimality),
                Some(x) => x,
            };
            let (arith, Ghost(_c_arith)) = rsa_arith_ok(&n, &e, &d, &p, &q, &kcert.kp, &kcert.kq);
            if !arith {
                return Err(LoadErr::RsaKey);
            }
            // the key checks are CT roots: each runs whole, and only the combined verdict is branched on
            let (nodes, Ghost(_c_nodes)) = check_nodes(kcert.nodes.as_slice(), kcert.fs.as_slice(), kcert.nf.as_slice());
            let (p_in, Ghost(_c_p_in)) = prime_listed(kcert.nodes.as_slice(), p.as_slice());
            let (q_in, Ghost(_c_q_in)) = prime_listed(kcert.nodes.as_slice(), q.as_slice());
            let primes = nodes & p_in & q_in;
            proof {
                lemma_listed_view(kcert.nodes@, kcert.fs@, kcert.nf@, os2ip(p@));
                lemma_listed_view(kcert.nodes@, kcert.fs@, kcert.nf@, os2ip(q@));
            }
            if !primes {
                return Err(LoadErr::RsaPrimality);
            }
            // d at n's length: pad_be's work in signing depends on d's encoded length (rsa_key_wf's note in tls)
            let (dp, Ghost(_c_dp)) = crate::load::big::pad(&d, n.len());
            let pk = PubKey::Rsa(n.clone(), e.clone());
            Ok((SigningKey::Rsa(RsaKey(RsaPrivateKey { n, e, d: dp, p, q })), pk))
        },
    }
}

/// Every certificate's fields (`all_parse`, `infos`).
fn parse_all(chain: &Vec<Vec<u8>>) -> (r: Option<Vec<CertInfo>>)
    ensures
        match r {
            None => !all_parse(chain.deep_view()),
            Some(v) => all_parse(chain.deep_view()) && ranges_wf(chain@, v@) && infos(chain.deep_view()) == cinfo(
                chain@,
                v@,
            ),
        },
{
    reveal(all_parse);
    reveal(infos);
    let ghost cd = chain.deep_view();
    let mut v: Vec<CertInfo> = Vec::with_capacity(chain.len());
    let mut i: usize = 0;
    while i < chain.len()
        invariant
            cd == chain.deep_view(),
            i <= chain@.len(),
            v@.len() == i,
            forall|j: int| 0 <= j < i ==> spec_cert(cd[j]) == Some((#[trigger] v@[j])@.info(chain@[j]@)) && cert_wf(
                v@[j]@,
                chain@[j]@.len() as int,
            ),
        decreases chain@.len() - i,
    {
        proof {
            assert(cd[i as int] == chain@[i as int]@);
        }
        match cert(chain[i].as_slice()).0 {
            None => {
                proof {
                    reveal(all_parse);
                }
                return None;
            },
            Some(c) => v.push(c),
        }
        i += 1;
    }
    proof {
        assert forall|j: int| 0 <= j < cd.len() implies (#[trigger] spec_cert(cd[j])) is Some by {
            assert(spec_cert(cd[j]) == Some(v@[j]@.info(chain@[j]@)));
        }
        assert forall|j: int| 0 <= j < v@.len() implies #[trigger] infos(cd)[j] == cinfo(chain@, v@)[j] by {
            assert(spec_cert(cd[j]) == Some(v@[j]@.info(chain@[j]@)));
        }
        assert(infos(cd) =~= cinfo(chain@, v@));
    }
    Some(v)
}

/// The end-entity certificate holds `pk`.
fn holds(b: &[u8], k: &Spki, pk: &PubKey) -> (r: bool)
    requires
        spki_wf(k@, b@.len() as int),
    ensures
        r == (k@.spki(b@) == pk@),
{
    match (k, pk) {
        (Spki::P256 { s, e }, PubKey::P256(q)) => bytes_eq(b, *s, *e, q).0,
        (Spki::Rsa { ns, ne, es, ee }, PubKey::Rsa(n, x)) => bytes_eq(b, *ns, *ne, n.as_slice()).0 && bytes_eq(
            b,
            *es,
            *ee,
            x.as_slice(),
        ).0,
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

proof fn lemma_links_order(chain: Seq<Vec<u8>>, v: Seq<CertInfo>)
    requires
        ranges_wf(chain, v),
        forall|j: int| 0 <= j < v.len() - 1 ==> #[trigger] link(chain, v, j),
    ensures
        order_ok(cinfo(chain, v)),
{
    reveal(order_ok);
    assert forall|j: int| 0 <= j < cinfo(chain, v).len() - 1 implies (#[trigger] cinfo(chain, v)[j]).issuer == cinfo(
        chain,
        v,
    )[j + 1].subject by {
        lemma_link(chain, v, j);
    }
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

/// `order_ok` of the parsed chain.
fn order_x(chain: &Vec<Vec<u8>>, v: &Vec<CertInfo>) -> (r: bool)
    requires
        ranges_wf(chain@, v@),
        v@.len() >= 1,
    ensures
        r == order_ok(cinfo(chain@, v@)),
{
    let last = v.len() - 1;
    let mut i: usize = 0;
    while i < last
        invariant
            ranges_wf(chain@, v@),
            last == v@.len() - 1,
            i <= last,
            forall|j: int| 0 <= j < i ==> #[trigger] link(chain@, v@, j),
        decreases last - i,
    {
        let a = &v[i];
        let b = &v[i + 1];
        proof {
            assert(cert_wf(v@[i as int]@, chain@[i as int]@.len() as int));
            assert(cert_wf(v@[i + 1]@, chain@[i + 1]@.len() as int));
        }
        if !cross_eq(chain[i].as_slice(), a.issuer_s, a.issuer_e, chain[i + 1].as_slice(), b.subject_s, b.subject_e) {
            proof {
                lemma_break_order(chain@, v@, i as int);
            }
            return false;
        }
        i += 1;
    }
    proof {
        lemma_links_order(chain@, v@);
    }
    true
}

/// `schemes` of the parsed chain, when `schemes_ok`.
fn schemes_x(chain: &Vec<Vec<u8>>, v: &Vec<CertInfo>) -> (r: Option<Vec<u16>>)
    requires
        ranges_wf(chain@, v@),
        v@.len() >= 1,
    ensures
        match r {
            None => !schemes_ok(cinfo(chain@, v@)),
            Some(s) => schemes_ok(cinfo(chain@, v@)) && s@ == schemes(cinfo(chain@, v@)),
        },
{
    reveal(schemes_ok);
    reveal(schemes);
    let ghost c = cinfo(chain@, v@);
    let last = v.len() - 1;
    let l = &v[last];
    proof {
        assert(cert_wf(v@[last as int]@, chain@[last as int]@.len() as int));
        assert(c.last() == c[last as int]);
    }
    let m = if range_eq(chain[last].as_slice(), l.issuer_s, l.issuer_e, l.subject_s, l.subject_e).0 {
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
        decreases m - i,
    {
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

/// The chain's checks and its `chain_schemes` (`spec_chain`).
pub fn chain_x(chain: &Vec<Vec<u8>>, pk: &PubKey) -> (r: Result<Vec<u16>, LoadErr>)
    requires
        chain@.len() >= 1,
    ensures
        match r {
            Ok(s) => spec_chain(chain.deep_view(), pk@) == Ok::<Seq<u16>, LoadErr>(s@),
            Err(e) => allowed_chain_err(chain.deep_view(), pk@, e),
        },
{
    reveal(spec_chain);
    let ghost cd = chain.deep_view();
    let v = match parse_all(chain) {
        None => return Err(LoadErr::CertFormat),
        Some(v) => v,
    };
    proof {
        assert(cert_wf(v@[0]@, chain@[0]@.len() as int));
        assert(cinfo(chain@, v@)[0] == v@[0]@.info(chain@[0]@));
    }
    let leaf = &v[0];
    if !leaf.v3 {
        return Err(LoadErr::CertVersion);
    }
    match leaf.ds {
        Some(false) => return Err(LoadErr::CertKeyUsage),
        _ => {},
    }
    if !holds(chain[0].as_slice(), &leaf.spki, pk) {
        return Err(LoadErr::CertKeyMismatch);
    }
    if !order_x(chain, &v) {
        return Err(LoadErr::ChainOrder);
    }
    let s = match schemes_x(chain, &v) {
        None => return Err(LoadErr::CertSignature),
        Some(s) => s,
    };
    if !cert_chain_fits(chain).0 {
        return Err(LoadErr::ChainSize);
    }
    Ok(s)
}

/// The loader (`spec_load`): the server's configuration and listen address from the operator's arguments and files.
pub fn load(argv: &[Vec<u8>], files: &[Vec<u8>]) -> (r: Result<Loaded, LoadErr>)
    ensures
        match r {
            Ok(l) => spec_load(argv@.map_values(|v: Vec<u8>| v@), files@.map_values(|v: Vec<u8>| v@)) == Ok::<
                SpecLoad,
                LoadErr,
            >(SpecLoad { chains: l.cfg@, listen: l.listen }) && l.cfg@ == config_of(
                argv@.map_values(|v: Vec<u8>| v@),
                files@.map_values(|v: Vec<u8>| v@),
            )->Some_0.chains,
            Err(e) => allowed_load_err(argv@.map_values(|v: Vec<u8>| v@), files@.map_values(|v: Vec<u8>| v@), e),
        },
{
    let ghost sa = argv@.map_values(|v: Vec<u8>| v@);
    let ghost sf = files@.map_values(|v: Vec<u8>| v@);
    let a = match args(argv).0 {
        None => return Err(LoadErr::Usage),
        Some(a) => a,
    };
    if files.len() != argv.len() || a.cert >= files.len() || a.key >= files.len() {
        return Err(LoadErr::Usage);
    }
    let listen = match listen_x(argv, &a) {
        None => return Err(LoadErr::Address),
        Some(x) => x,
    };
    proof {
        assert(sf[a.cert as int] == files@[a.cert as int]@);
        assert(sf[a.key as int] == files@[a.key as int]@);
    }
    let chain = match certs_x(files[a.cert].as_slice()) {
        None => return Err(LoadErr::CertFile),
        Some(c) => c,
    };
    let (kd, kc) = match keyfile_x(files[a.key].as_slice()) {
        None => return Err(LoadErr::KeyFile),
        Some(x) => x,
    };
    let (key, pk) = match key_x(kd.as_slice(), &kc) {
        Err(e) => return Err(e),
        Ok(x) => x,
    };
    let cs = match chain_x(&chain, &pk) {
        Err(e) => return Err(e),
        Ok(s) => s,
    };
    proof {
        lemma_key_wf(kd@, opt_view(kc));
        lemma_chain_ok(chain.deep_view(), pk@);
    }
    let cc = CertChain { der: chain, chain_schemes: cs, key };
    let ghost ccv = cc@;
    let v = vec![cc];
    proof {
        assert(v@[0]@ == ccv);
        assert(forall|i: int| 0 <= i < v@.len() ==> key_wf(#[trigger] v@[i].key@));
        assert(forall|i: int| 0 <= i < v@.len() ==> cert_chain_ok(#[trigger] v@[i].der.deep_view()));
    }
    match build_config(v).0 {
        None => {
            proof {
                assert(v.deep_view() =~= seq![ccv]);
            }
            Err(LoadErr::ChainSize)
        },
        Some(cfg) => {
            proof {
                assert(cfg@ =~= seq![ccv]);
            }
            Ok(Loaded { cfg, listen })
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

    const CERT: &[u8] = include_bytes!("../../../server/tests/data/cert.pem");
    const KEY: &[u8] = include_bytes!("../../../server/tests/data/key.pem");
    // scripts/rsa-keygen.py 2048, then `openssl req -new -x509 -key rsa-key.pem -subj /CN=localhost`
    const RSA_CERT: &[u8] = include_bytes!("../../tests/data/rsa-cert.pem");
    const RSA_KEY: &[u8] = include_bytes!("../../tests/data/rsa-key.pem");

    fn run(extra: &[&str], cert: &[u8], key: &[u8]) -> Result<Loaded, LoadErr> {
        let mut argv: Vec<Vec<u8>> = ["--cert", "c.pem", "--key", "k.pem"].iter().map(|a| a.as_bytes().to_vec()).collect();
        let mut files = vec![Vec::new(), cert.to_vec(), Vec::new(), key.to_vec()];
        for a in extra {
            argv.push(a.as_bytes().to_vec());
            files.push(Vec::new());
        }
        load(&argv, &files)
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
        assert!(check_nodes(&ns, &fs, &nf).0);
        // witness 2 for 7: 2^3 = 1 mod 7, so the factor 2's Lucas clause fails
        let ns_bad = [Node { q: vec![3], a: vec![2] }, Node { q: vec![7], a: vec![2] }];
        assert!(!check_nodes(&ns_bad, &fs, &nf).0);
        assert!(prime_listed(&ns, &[7]).0);
        assert!(!prime_listed(&ns, &[5]).0);
        // RSA_KEY's integers are the loader's
        let (kd, kc) = keyfile_x(RSA_KEY).unwrap();
        let kcert = key_cert(kc.as_ref().unwrap()).0.unwrap();
        let Some(KeyDer::Rsa { n, e, d, p, q }) = pkcs8(&kd).0 else { panic!("not an RSA key") };
        assert_eq!((n.clone(), e.clone(), d.clone(), p.clone(), q.clone()), (unhex(RSA_N), unhex(RSA_E), unhex(RSA_D), unhex(RSA_P), unhex(RSA_Q)));
        assert_eq!((kcert.kp.clone(), kcert.kq.clone()), (unhex(RSA_KP), unhex(RSA_KQ)));
        assert!(rsa_arith_ok(&n, &e, &d, &p, &q, &kcert.kp, &kcert.kq).0);
        // d's last octet changed: e d - 1 is no longer kp (p - 1)
        let mut d2 = d.clone();
        let last = d2.len() - 1;
        d2[last] ^= 1;
        assert!(!rsa_arith_ok(&n, &e, &d2, &p, &q, &kcert.kp, &kcert.kq).0);
        // the shape pass (SH-LOAD): an INTEGER 00 85 keeps 00's class and 85's top bit; a toy certificate (kp 5, kq 6,
        // the node 3 with witness 2 and the factor 2^1, cofactor 1) keeps its headers and each content octet's class
        assert_eq!(der_shape(&unhex("300402020085")).0, unhex("300402020080"));
        let kc_der = unhex("301d02010502010630153013020103020102300b3009020102020101020101");
        assert_eq!(der_shape(&kc_der).0, unhex("301d02010102010130153013020101020101300b3009020101020101020101"));
        // the fills: copies at the layout's ranges, the ECPrivateKey's version bit
        assert!(matches!(pkcs8_fill(&Lay8::Other, &[0]), (true, KeyDer::Other, _)));
        let mut ec: Vec<u8> = [vec![1u8], (0u8..32).collect()].concat();
        let (ok, k, _) = pkcs8_fill(&Lay8::P256 { v: 0, d: 1 }, &ec);
        assert!(ok && matches!(k, KeyDer::P256 { d } if d.to_vec() == (0u8..32).collect::<Vec<u8>>()));
        ec[0] = 2;
        assert!(!pkcs8_fill(&Lay8::P256 { v: 0, d: 1 }, &ec).0);
        let r = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)];
        let (ok, k, _) = pkcs8_fill(&Lay8::Rsa { r }, &[1, 2, 3, 4, 5]);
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
        let (kp, kq, _) = key_cert_fill(&l, &kc_der, &mut kn, &mut kf);
        assert_eq!((kp, kq), (vec![5], vec![6]));
        assert_eq!((kn[0].q.clone(), kn[0].a.clone()), (vec![3], vec![2]));
        assert_eq!((kf[0].r.clone(), kf[0].e, kf[0].c.clone()), (vec![2], 1, vec![1]));
        // the PEM decode (SH-COST-PEM): the shape of a BEGIN line (CRLF), a text line and a dash line after a tab; the
        // text at two ranges; the pad counts; the decode of QQ== and QR== (a nonzero pad bit) and QUJD
        let (sh, _) = pem_shape(b"-----BEGIN K-----\r\n Qx+/=-\n\t-x\n");
        assert_eq!(sh, b"-----BEGIN K-----\r\n AAAA=\0\n\t-x\n".to_vec());
        assert_eq!(pem_text(b"ABCDEFGH", &[(1, 3), (5, 8)]).0, b"BCFGH".to_vec());
        assert_eq!((b64_pads(b"QQ=="), b64_pads(b"QUI="), b64_pads(b"QUJD")), (2, 1, 0));
        let (ok, d, _) = b64_dec(b"QQ==", 2);
        assert!(ok && d == vec![0x41]);
        let (ok, d, _) = b64_dec(b"QR==", 2);
        assert!(!ok && d == vec![0x41]);
        let (ok, d, _) = b64_dec(b"QUJD", 0);
        assert!(ok && d == b"ABC".to_vec());
    }

    #[test]
    fn loads_p256_and_rsa() {
        let l = run(&[], CERT, KEY).unwrap_or_else(|_| panic!("p256 refused"));
        assert_eq!(l.listen.b[17..19], [0x11, 0x51]);
        let l = run(&["[::1]:443"], RSA_CERT, RSA_KEY).unwrap_or_else(|_| panic!("rsa refused"));
        assert_eq!(l.listen.b[0], 6);
    }

    #[test]
    fn refusals_name_their_reason() {
        assert!(matches!(run(&["1.2.3:4"], CERT, KEY), Err(LoadErr::Address)));
        assert!(matches!(run(&["--chain-schemes"], CERT, KEY), Err(LoadErr::Usage)));
        assert!(matches!(run(&[], KEY, KEY), Err(LoadErr::CertFile)));
        // the certificate is not the key's
        assert!(matches!(run(&[], RSA_CERT, KEY), Err(LoadErr::CertKeyMismatch)));
        // an RSA key without its certificate block
        let pk_only: Vec<u8> = RSA_KEY.split(|&b| b == b'\n').take_while(|l| !l.starts_with(b"-----BEGIN RSA")).flat_map(|l| l.iter().copied().chain([b'\n'])).collect();
        assert!(matches!(run(&[], RSA_CERT, &pk_only), Err(LoadErr::KeyFile)));
        // a P-256 key with an RSA KEY CERTIFICATE block
        let mut both = KEY.to_vec();
        both.extend_from_slice(&RSA_KEY[pk_only.len()..]);
        assert!(matches!(run(&[], CERT, &both), Err(LoadErr::KeyFile)));
    }
}
