//! The server's certificate chains and signing keys (RFC 8446 §4.4.2.2).
//!
//! The key half of `ServerConfig::wf()` is established by the trusted PKCS#8 loader in the shell
//! (TRUSTED.md); the chain-size half is checked here by `build_config`.
use crate::codes::*;
use crate::server_msgs::*;
#[allow(unused_imports)] // spec-only under plain cargo
use crate::ch_machine::*;
#[allow(unused_imports)]
use crypto::p256::*;
use crypto::rsa::*;
use vstd::prelude::*;

verus! {

pub enum SigningKey {
    EcdsaP256([u8; 32]),
    Rsa(RsaKey),
}

pub enum SpecSigningKey {
    EcdsaP256(Seq<u8>),
    Rsa(SpecRsaKey),
}

/// The RSA key behind a tls-local type. `verus!` gives every enum variant field a spec accessor
/// whose shipped-build stub is `get_variant_field::<Enum, FieldTy>`; with a crypto field type that
/// stub would be a `crypto::` definition in tls's object code, which ct-binary's D check refuses.
pub struct RsaKey(pub RsaPrivateKey);

pub struct SpecRsaKey(pub RsaKeySpec);

impl View for RsaKey {
    type V = SpecRsaKey;

    open spec fn view(&self) -> SpecRsaKey {
        SpecRsaKey(self.0@)
    }
}

impl View for SigningKey {
    type V = SpecSigningKey;

    open spec fn view(&self) -> SpecSigningKey {
        match self {
            SigningKey::EcdsaP256(d) => SpecSigningKey::EcdsaP256(d@),
            SigningKey::Rsa(k) => SpecSigningKey::Rsa(k@),
        }
    }
}

/// `der` is end-entity first, opaque DER. `chain_schemes` lists the SignatureSchemes that sign
/// the chain's non-anchor certificates (trusted metadata from the shell); it is empty for a
/// single self-signed certificate.
pub struct CertChain {
    pub der: Vec<Vec<u8>>,
    pub chain_schemes: Vec<u16>,
    pub key: SigningKey,
}

pub struct SpecCertChain {
    pub der: Seq<Seq<u8>>,
    pub chain_schemes: Seq<u16>,
    pub key: SpecSigningKey,
}

impl View for CertChain {
    type V = SpecCertChain;

    open spec fn view(&self) -> SpecCertChain {
        SpecCertChain { der: self.der.deep_view(), chain_schemes: self.chain_schemes@, key: self.key@ }
    }
}

impl DeepView for CertChain {
    type V = SpecCertChain;

    open spec fn deep_view(&self) -> SpecCertChain {
        self@
    }
}

/// The chains are private to tls (design §5.2 rule 1): code outside the crate gets a `ServerConfig` only from the
/// verified `build_config`, and the type invariant keeps `wf` on every value, so unverified code can neither build one
/// that skips the checks nor change one after (TRUSTED.md's "the `chains` field is public" row ends here).
pub struct ServerConfig {
    pub(crate) chains: Vec<CertChain>,
    pub(crate) tab: SchemeTable,
    /// Per chain: its chain-signature schemes as a mask over `d`, the SHA-1 ones among them, its key's scheme bit.
    pub(crate) cm: Vec<u64>,
    pub(crate) sm: Vec<u64>,
    pub(crate) kb: Vec<u64>,
    /// Per chain: its Certificate message (built once here, so a flight copies and hashes it, never re-encodes it).
    pub(crate) cert_msgs: Vec<Vec<u8>>,
}

/// A chain's masks over the scheme table `d` (9b5 P5): its chain-signature schemes, the SHA-1 ones, its key's scheme.
pub open spec fn chain_masks_ok(d: Seq<u16>, c: SpecCertChain, cm: u64, sm: u64, kb: u64) -> bool {
    &&& forall|j: nat| j < 64 ==> #[trigger] bit(cm, j) == (j < d.len() && c.chain_schemes.contains(d[j as int]))
    &&& forall|j: nat| j < 64 ==> #[trigger] bit(sm, j) == (j < d.len() && c.chain_schemes.contains(d[j as int])
        && crate::negotiate::is_sha1(d[j as int]))
    &&& kb == mask_add(d, 0, key_scheme(c.key))
}

/// The configuration's caps (9b5 O5, 9b4 OD7): at most `MAX_CHAINS` chains, `MAX_SCHEMES` distinct signature
/// schemes among their keys and chain signatures, and `MAX_CERT_CHAIN` bytes of encoded certificate entries per chain
/// (each ClientHello's flight hashes and sends one chain: the cap makes its work a configuration constant).
pub const MAX_CHAINS: usize = 8;

pub const MAX_SCHEMES: usize = 64;

pub const MAX_CERT_CHAIN: usize = 0x1_0000;

pub open spec fn chain_capped(der: Seq<Seq<u8>>) -> bool {
    spec_cert_entries_bytes(der).len() <= MAX_CERT_CHAIN
}

/// A signature scheme the configuration uses: some chain's key signs with it, or it signs a chain's certificate.
pub open spec fn cfg_uses(cfg: Seq<SpecCertChain>, x: u16) -> bool {
    exists|i: int| 0 <= i < cfg.len() && (key_scheme(#[trigger] cfg[i].key) == x || cfg[i].chain_schemes.contains(x))
}

/// P5's table `d` (9b5 D10): the schemes the configuration uses, sorted and distinct, with an index from each
/// SignatureScheme to its position plus one (0: not in `d`), so a ClientHello's scheme is placed in O(1).
pub struct SchemeTable {
    pub(crate) d: Vec<u16>,
    pub(crate) idx: Vec<u8>,
}

impl SchemeTable {
    pub closed spec fn d(&self) -> Seq<u16> {
        self.d@
    }

    pub closed spec fn wf(&self) -> bool {
        &&& d_ok(self.d@)
        &&& self.idx@.len() == 0x1_0000
        &&& forall|x: u16| #[trigger] self.idx@[x as int] == (match idx16(self.d@, x) {
            Some(i) => (i + 1) as u8,
            None => 0u8,
        })
    }

    /// `mask_add`'s bit for `x`, from the index: O(1).
    pub fn mask_add(&self, m: u64, x: u16) -> (r: u64)
        requires
            self.wf(),
        ensures
            r == mask_add(self.d(), m, x),
    {
        let k = self.idx[x as usize];
        proof {
            lemma_idx16(self.d@, x);
        }
        if k == 0 {
            m
        } else {
            m | (1u64 << ((k - 1) as u64))
        }
    }
}

impl View for ServerConfig {
    type V = Seq<SpecCertChain>;

    open(crate) spec fn view(&self) -> Seq<SpecCertChain> {
        self.chains.deep_view()
    }
}

pub open spec fn key_wf(k: SpecSigningKey) -> bool {
    match k {
        SpecSigningKey::EcdsaP256(d) => scalar_valid(d),
        SpecSigningKey::Rsa(k) => rsa_key_wf(k.0),
    }
}

/// The one SignatureScheme each key signs CertificateVerify with.
pub open spec fn key_scheme(k: SpecSigningKey) -> u16 {
    match k {
        SpecSigningKey::EcdsaP256(_) => ECDSA_SECP256R1_SHA256,
        SpecSigningKey::Rsa(_) => RSA_PSS_RSAE_SHA256,
    }
}

pub open spec fn chain_wf(c: SpecCertChain) -> bool {
    cert_chain_ok(c.der) && key_wf(c.key)
}

impl ServerConfig {
    pub open spec fn wf(&self) -> bool {
        &&& self@.len() >= 1
        &&& forall|i: int| 0 <= i < self@.len() ==> chain_wf(#[trigger] self@[i])
        &&& self.caps_ok()
    }

    /// The caps and the scheme table (closed: callers outside config.rs use `lemma_caps`).
    pub closed spec fn caps_ok(&self) -> bool {
        &&& self@.len() <= MAX_CHAINS
        &&& forall|i: int| 0 <= i < self@.len() ==> chain_capped(#[trigger] self@[i].der)
        &&& self.tab.wf()
        &&& forall|x: u16| #[trigger] self.tab.d@.contains(x) <==> cfg_uses(self@, x)
        &&& self.cm@.len() == self@.len()
        &&& self.sm@.len() == self@.len()
        &&& self.kb@.len() == self@.len()
        &&& self.cert_msgs@.len() == self@.len()
        &&& forall|i: int| 0 <= i < self@.len() ==> chain_masks_ok(self.tab.d@, #[trigger] self@[i], self.cm@[i],
            self.sm@[i], self.kb@[i])
        &&& forall|i: int| 0 <= i < self@.len() ==> #[trigger] self.cert_msgs@[i]@ == spec_certificate_bytes(
            self@[i].der,
        )
    }

    /// Chain `i`'s masks (O(1)).
    pub fn chain_masks(&self, i: usize) -> (r: (u64, u64, u64))
        requires
            self.wf(),
            i < self@.len(),
        ensures
            chain_masks_ok(self.d(), self@[i as int], r.0, r.1, r.2),
    {
        (self.cm[i], self.sm[i], self.kb[i])
    }

    /// Chain `i`'s Certificate message.
    pub fn cert_msg(&self, i: usize) -> (r: &[u8])
        requires
            self.wf(),
            i < self@.len(),
        ensures
            r@ == spec_certificate_bytes(self@[i as int].der),
    {
        self.cert_msgs[i].as_slice()
    }

    pub fn len(&self) -> (r: usize)
        ensures
            r == self@.len(),
    {
        self.chains.len()
    }

    /// Chain `i`'s signing key.
    pub fn key_at(&self, i: usize) -> (r: &SigningKey)
        requires
            i < self@.len(),
        ensures
            r@ == self@[i as int].key,
    {
        assert(self@[i as int] == self.chains@[i as int]@);
        &self.chains[i].key
    }

    /// The scheme chain `i`'s key signs with.
    pub fn key_scheme_at(&self, i: usize) -> (r: u16)
        requires
            i < self@.len(),
        ensures
            r == key_scheme(self@[i as int].key),
    {
        assert(self@[i as int] == self.chains@[i as int]@);
        key_scheme_of(&self.chains[i].key)
    }

    /// The scheme table.
    pub closed spec fn d(&self) -> Seq<u16> {
        self.tab.d@
    }

    pub proof fn lemma_caps(&self)
        requires
            self.wf(),
        ensures
            self@.len() <= MAX_CHAINS,
            forall|i: int| 0 <= i < self@.len() ==> chain_capped(#[trigger] self@[i].der),
            d_ok(self.d()),
            forall|x: u16| #[trigger] self.d().contains(x) <==> cfg_uses(self@, x),
    {
    }

    pub fn schemes(&self) -> (r: &SchemeTable)
        requires
            self.wf(),
        ensures
            r.wf(),
            r.d() == self.d(),
    {
        &self.tab
    }

    /// The type invariant: every `ServerConfig` satisfies `wf` (`use_type_invariant` gives it to any holder).
    #[verifier::type_invariant]
    pub open spec fn inv(&self) -> bool {
        self.wf()
    }
}

pub(crate) fn key_scheme_of(k: &SigningKey) -> (r: u16)
    ensures
        r == key_scheme(k@),
{
    match k {
        SigningKey::EcdsaP256(_) => ECDSA_SECP256R1_SHA256,
        SigningKey::Rsa(_) => RSA_PSS_RSAE_SHA256,
    }
}

/// The signing key for the P-256 scalar `d` and its public point, or `None` unless
/// `1 <= d <= n - 1` (the range `ServerConfig::wf` needs; `p256_public_key` checks it).
pub fn p256_signing_key(d: [u8; 32]) -> (r: Option<(SigningKey, [u8; 65])>)
    ensures
        r is Some <==> scalar_valid(d@),
        r matches Some((k, q)) ==> k@ == SpecSigningKey::EcdsaP256(d@) && key_wf(k@)
            && spec_p256_public_key(d@) == Some(q@),
{
    match p256_public_key(&d) {
        None => None,
        Some(q) => Some((SigningKey::EcdsaP256(d), q)),
    }
}

/// Every chain's chain-signature schemes as a flag per SignatureScheme (boot time: O(2^16 + total)).
fn mark_schemes(chains: &Vec<CertChain>) -> (r: Vec<bool>)
    ensures
        r@.len() == 0x1_0000,
        forall|x: u16| #[trigger] r@[x as int] == cfg_uses(chains.deep_view(), x),
{
    let ghost cs = chains.deep_view();
    let mut seen: Vec<bool> = vec![false; 0x1_0000];
    let mut i: usize = 0;
    while i < chains.len()
        invariant
            i <= chains@.len(),
            cs == chains.deep_view(),
            seen@.len() == 0x1_0000,
            forall|x: u16| #[trigger] seen@[x as int] == cfg_uses(cs.take(i as int), x),
        decreases chains@.len() - i,
    {
        let c = &chains[i];
        assert(cs[i as int] == c@);
        let ks = key_scheme_of(&c.key);
        seen.set(ks as usize, true);
        let mut j: usize = 0;
        while j < c.chain_schemes.len()
            invariant
                i < chains@.len(),
                j <= c.chain_schemes@.len(),
                cs == chains.deep_view(),
                c@ == cs[i as int],
                seen@.len() == 0x1_0000,
                forall|x: u16| #[trigger] seen@[x as int] == (cfg_uses(cs.take(i as int), x) || x == key_scheme(
                    cs[i as int].key,
                ) || c.chain_schemes@.take(j as int).contains(x)),
            decreases c.chain_schemes@.len() - j,
        {
            let x = c.chain_schemes[j];
            seen.set(x as usize, true);
            proof {
                assert forall|y: u16| #[trigger] c.chain_schemes@.take(j + 1).contains(y) == (c.chain_schemes@.take(
                    j as int,
                ).contains(y) || y == x) by {
                    let t = c.chain_schemes@.take(j + 1);
                    assert(t =~= c.chain_schemes@.take(j as int).push(x));
                    if t.contains(y) {
                        let k = choose|k: int| 0 <= k < t.len() && t[k] == y;
                        if k < j {
                            assert(c.chain_schemes@.take(j as int)[k] == y);
                        }
                    }
                    if c.chain_schemes@.take(j as int).contains(y) {
                        let k = choose|k: int| 0 <= k < j && c.chain_schemes@.take(j as int)[k] == y;
                        assert(t[k] == y);
                    }
                    if y == x {
                        assert(t[j as int] == y);
                    }
                }
            }
            j += 1;
        }
        proof {
            assert(c.chain_schemes@.take(j as int) =~= c.chain_schemes@);
            assert forall|x: u16| #[trigger] seen@[x as int] == cfg_uses(cs.take(i + 1), x) by {
                let t = cs.take(i + 1);
                assert(t =~= cs.take(i as int).push(cs[i as int]));
                if cfg_uses(t, x) {
                    let k = choose|k: int| 0 <= k < t.len() && (key_scheme(#[trigger] t[k].key) == x
                        || t[k].chain_schemes.contains(x));
                    if k < i {
                        assert(cs.take(i as int)[k] == t[k]);
                    }
                }
                if cfg_uses(cs.take(i as int), x) {
                    let k = choose|k: int| 0 <= k < i && (key_scheme(#[trigger] cs.take(i as int)[k].key) == x
                        || cs.take(i as int)[k].chain_schemes.contains(x));
                    assert(t[k] == cs.take(i as int)[k]);
                }
                if x == key_scheme(cs[i as int].key) || cs[i as int].chain_schemes.contains(x) {
                    assert(t[i as int] == cs[i as int]);
                }
            }
        }
        i += 1;
    }
    assert(cs.take(i as int) =~= cs);
    seen
}

/// `d` is strictly increasing, so a value's first index is the one position holding it.
proof fn lemma_idx_sorted(d: Seq<u16>, k: int)
    requires
        d_ok(d),
        0 <= k < d.len(),
    ensures
        idx16(d, d[k]) == Some(k as nat),
{
    lemma_idx16(d, d[k]);
    if let Some(i) = idx16(d, d[k]) {
        if (i as int) < k {
            assert(d[i as int] < d[k]);
        } else if (i as int) > k {
            assert(d[k] < d[i as int]);
        }
    }
}

/// The number of set flags below `x`.
pub open spec fn n_set(f: Seq<bool>, x: nat) -> nat
    decreases x,
{
    if x == 0 {
        0
    } else {
        n_set(f, (x - 1) as nat) + if f[x - 1] { 1nat } else { 0nat }
    }
}

proof fn lemma_n_set_mono(f: Seq<bool>, a: nat, b: nat)
    requires
        a <= b,
    ensures
        n_set(f, a) <= n_set(f, b),
    decreases b,
{
    if a < b {
        lemma_n_set_mono(f, a, (b - 1) as nat);
    }
}

/// The schemes the configuration uses, as flags over all 2^16 SignatureSchemes.
pub open spec fn uses_flags(cfg: Seq<SpecCertChain>) -> Seq<bool> {
    Seq::new(0x1_0000, |x: int| cfg_uses(cfg, x as u16))
}

/// How many distinct schemes the configuration uses.
pub open spec fn n_schemes(cfg: Seq<SpecCertChain>) -> nat {
    n_set(uses_flags(cfg), 0x1_0000)
}

/// The scheme table of the flags: `d` in increasing order, then the index (boot time: O(2^16)). None above
/// `MAX_SCHEMES`.
fn build_table(seen: &Vec<bool>) -> (r: Option<SchemeTable>)
    requires
        seen@.len() == 0x1_0000,
    ensures
        r is Some <==> n_set(seen@, 0x1_0000) <= MAX_SCHEMES,
        r matches Some(t) ==> t.wf() && forall|x: u16| #[trigger] t.d@.contains(x) <==> seen@[x as int],
{
    let mut d: Vec<u16> = Vec::new();
    let mut x: usize = 0;
    while x < 0x1_0000
        invariant
            x <= 0x1_0000,
            seen@.len() == 0x1_0000,
            d@.len() == n_set(seen@, x as nat),
            d@.len() <= MAX_SCHEMES,
            forall|i: int, j: int| 0 <= i < j < d@.len() ==> d@[i] < d@[j],
            forall|i: int| 0 <= i < d@.len() ==> (d@[i] as int) < x,
            forall|y: u16| (y as int) < x ==> (#[trigger] d@.contains(y) <==> seen@[y as int]),
        decreases 0x1_0000 - x,
    {
        if seen[x] {
            if d.len() == MAX_SCHEMES {
                proof {
                    lemma_n_set_mono(seen@, (x + 1) as nat, 0x1_0000);
                }
                return None;
            }
            let ghost d0 = d@;
            d.push(x as u16);
            proof {
                assert forall|y: u16| (y as int) < x + 1 implies (#[trigger] d@.contains(y) <==> seen@[y as int]) by {
                    if d@.contains(y) {
                        let k = choose|k: int| 0 <= k < d@.len() && d@[k] == y;
                        if k < d0.len() {
                            assert(d0[k] == y);
                            assert(d0.contains(y));
                        }
                    }
                    if (y as int) < x && seen@[y as int] {
                        assert(d0.contains(y));
                        let k = choose|k: int| 0 <= k < d0.len() && d0[k] == y;
                        assert(d@[k] == y);
                    }
                    if y as int == x {
                        assert(d@[d0.len() as int] == y);
                    }
                }
            }
        } else {
            proof {
                assert forall|y: u16| (y as int) < x + 1 implies (#[trigger] d@.contains(y) <==> seen@[y as int]) by {
                    if y as int == x && d@.contains(y) {
                        let k = choose|k: int| 0 <= k < d@.len() && d@[k] == y;
                        assert((d@[k] as int) < x);
                    }
                }
            }
        }
        x += 1;
    }
    let mut idx: Vec<u8> = vec![0u8; 0x1_0000];
    let mut k: usize = 0;
    while k < d.len()
        invariant
            k <= d@.len(),
            d@.len() <= MAX_SCHEMES,
            d_ok(d@),
            idx@.len() == 0x1_0000,
            forall|y: u16| #[trigger] idx@[y as int] == (match idx16(d@, y) {
                Some(i) => if i < k { (i + 1) as u8 } else { 0u8 },
                None => 0u8,
            }),
        decreases d@.len() - k,
    {
        proof {
            lemma_idx_sorted(d@, k as int);
        }
        idx.set(d[k] as usize, (k + 1) as u8);
        proof {
            assert forall|y: u16| #[trigger] idx@[y as int] == (match idx16(d@, y) {
                Some(i) => if i < k + 1 { (i + 1) as u8 } else { 0u8 },
                None => 0u8,
            }) by {
                lemma_idx16(d@, y);
            }
        }
        k += 1;
    }
    proof {
        assert forall|y: u16| #[trigger] idx@[y as int] == (match idx16(d@, y) {
            Some(i) => (i + 1) as u8,
            None => 0u8,
        }) by {
            lemma_idx16(d@, y);
        }
    }
    Some(SchemeTable { d, idx })
}

/// Checks every chain's size (`cert_chain_fits`, the `serialize_certificate` precondition, and `MAX_CERT_CHAIN`), the
/// number of chains and of schemes, and builds the scheme table; the keys arrive well formed from the trusted loader.
pub fn build_config(chains: Vec<CertChain>) -> (r: Option<ServerConfig>)
    requires
        forall|i: int| 0 <= i < chains@.len() ==> key_wf(#[trigger] chains@[i].key@),
    ensures
        r is Some <==> (1 <= chains@.len() <= MAX_CHAINS && (forall|i: int|
            0 <= i < chains@.len() ==> cert_chain_ok(#[trigger] chains@[i].der.deep_view()) && chain_capped(
                chains@[i].der.deep_view(),
            )) && n_schemes(chains.deep_view()) <= MAX_SCHEMES),
        r matches Some(c) ==> c@ == chains.deep_view() && c.wf(),
{
    if chains.len() == 0 || chains.len() > MAX_CHAINS {
        return None;
    }
    let mut i: usize = 0;
    while i < chains.len()
        invariant
            i <= chains@.len(),
            forall|j: int| 0 <= j < i ==> cert_chain_ok(#[trigger] chains@[j].der.deep_view()) && chain_capped(
                chains@[j].der.deep_view(),
            ),
        decreases chains@.len() - i,
    {
        if !cert_chain_fits(&chains[i].der) {
            return None;
        }
        if cert_entries_len(&chains[i].der) > MAX_CERT_CHAIN {
            return None;
        }
        i += 1;
    }
    let seen = mark_schemes(&chains);
    assert(seen@ =~= uses_flags(chains.deep_view()));
    let tab = match build_table(&seen) {
        Some(t) => t,
        None => return None,
    };
    // the invariant is checked at the construction, so `wf` is proved of `chains` first
    assert forall|j: int| 0 <= j < chains.deep_view().len() implies chain_wf(#[trigger] chains.deep_view()[j])
        && chain_capped(chains.deep_view()[j].der) by {
        assert(chains.deep_view()[j] == chains@[j]@);
    }
    let (cm, sm, kb) = build_masks(&chains, &tab);
    let cert_msgs = build_cert_msgs(&chains);
    let c = ServerConfig { chains, tab, cm, sm, kb, cert_msgs };
    Some(c)
}

/// One chain's masks (boot time: O(its chain schemes)).
fn one_masks(c: &CertChain, tab: &SchemeTable) -> (r: (u64, u64, u64))
    requires
        tab.wf(),
        c@.chain_schemes.len() >= 0,
        tab.d().contains(key_scheme(c@.key)),
    ensures
        chain_masks_ok(tab.d(), c@, r.0, r.1, r.2),
{
    let ghost d = tab.d();
    let ghost l = c.chain_schemes@;
    let mut cm: u64 = 0;
    let mut sm: u64 = 0;
    let mut k: usize = 0;
    proof {
        lemma_bit_zero_all_c();
    }
    while k < c.chain_schemes.len()
        invariant
            tab.wf(),
            d == tab.d(),
            l == c.chain_schemes@,
            k <= l.len(),
            forall|j: nat| j < 64 ==> #[trigger] bit(cm, j) == (j < d.len() && l.take(k as int).contains(d[j as int])),
            forall|j: nat| j < 64 ==> #[trigger] bit(sm, j) == (j < d.len() && l.take(k as int).contains(d[j as int])
                && crate::negotiate::is_sha1(d[j as int])),
        decreases l.len() - k,
    {
        let x = c.chain_schemes[k];
        let ghost cm0 = cm;
        let ghost sm0 = sm;
        cm = tab.mask_add(cm, x);
        let sha1 = x == RSA_PKCS1_SHA1 || x == DSA_SHA1_RESERVED || x == ECDSA_SHA1;
        if sha1 {
            sm = tab.mask_add(sm, x);
        }
        proof {
            assert forall|y: u16| #[trigger] l.take(k + 1).contains(y) == (l.take(k as int).contains(y) || y == x) by {
                let t = l.take(k + 1);
                assert(t =~= l.take(k as int).push(x));
                if t.contains(y) {
                    let q = choose|q: int| 0 <= q < t.len() && t[q] == y;
                    if q < k {
                        assert(l.take(k as int)[q] == y);
                    }
                }
                if l.take(k as int).contains(y) {
                    let q = choose|q: int| 0 <= q < k && l.take(k as int)[q] == y;
                    assert(t[q] == y);
                }
                if y == x {
                    assert(t[k as int] == y);
                }
            }
            assert forall|j: nat| j < 64 implies #[trigger] bit(cm, j) == (j < d.len() && l.take(k + 1).contains(
                d[j as int],
            )) by {
                if j < d.len() {
                    crate::ch_machine::lemma_mask_add(d, cm0, x, j);
                } else {
                    crate::bits::lemma_mask_add_hi(d, cm0, x, j);
                }
            }
            assert forall|j: nat| j < 64 implies #[trigger] bit(sm, j) == (j < d.len() && l.take(k + 1).contains(
                d[j as int],
            ) && crate::negotiate::is_sha1(d[j as int])) by {
                if sha1 {
                    if j < d.len() {
                        crate::ch_machine::lemma_mask_add(d, sm0, x, j);
                    } else {
                        crate::bits::lemma_mask_add_hi(d, sm0, x, j);
                    }
                } else if j < d.len() && d[j as int] == x {
                    assert(!crate::negotiate::is_sha1(x));
                }
            }
        }
        k += 1;
    }
    assert(l.take(k as int) =~= l);
    let ks = key_scheme_of(&c.key);
    let kb = tab.mask_add(0, ks);
    (cm, sm, kb)
}

proof fn lemma_bit_zero_all_c()
    ensures
        forall|j: nat| j < 64 ==> !#[trigger] bit(0u64, j),
{
    assert forall|j: nat| j < 64 implies !#[trigger] bit(0u64, j) by {
        lemma_bit_zero(j as u64);
    }
}

/// Every chain's masks (boot time).
fn build_masks(chains: &Vec<CertChain>, tab: &SchemeTable) -> (r: (Vec<u64>, Vec<u64>, Vec<u64>))
    requires
        tab.wf(),
        forall|x: u16| #[trigger] tab.d().contains(x) <==> cfg_uses(chains.deep_view(), x),
    ensures
        r.0@.len() == chains@.len(),
        r.1@.len() == chains@.len(),
        r.2@.len() == chains@.len(),
        forall|i: int| 0 <= i < chains@.len() ==> chain_masks_ok(tab.d(), #[trigger] chains.deep_view()[i], r.0@[i],
            r.1@[i], r.2@[i]),
{
    let mut cm: Vec<u64> = Vec::new();
    let mut sm: Vec<u64> = Vec::new();
    let mut kb: Vec<u64> = Vec::new();
    let mut i: usize = 0;
    while i < chains.len()
        invariant
            tab.wf(),
            forall|x: u16| #[trigger] tab.d().contains(x) <==> cfg_uses(chains.deep_view(), x),
            i <= chains@.len(),
            cm@.len() == i,
            sm@.len() == i,
            kb@.len() == i,
            forall|q: int| 0 <= q < i ==> chain_masks_ok(tab.d(), #[trigger] chains.deep_view()[q], cm@[q], sm@[q],
                kb@[q]),
        decreases chains@.len() - i,
    {
        assert(chains.deep_view()[i as int] == chains@[i as int]@);
        assert(cfg_uses(chains.deep_view(), key_scheme(chains.deep_view()[i as int].key)));
        let (a, b, k) = one_masks(&chains[i], tab);
        cm.push(a);
        sm.push(b);
        kb.push(k);
        i += 1;
    }
    (cm, sm, kb)
}

/// Every chain's Certificate message (boot time).
fn build_cert_msgs(chains: &Vec<CertChain>) -> (r: Vec<Vec<u8>>)
    requires
        forall|i: int| 0 <= i < chains@.len() ==> cert_chain_ok(#[trigger] chains@[i].der.deep_view()),
    ensures
        r@.len() == chains@.len(),
        forall|i: int| 0 <= i < chains@.len() ==> #[trigger] r@[i]@ == spec_certificate_bytes(
            chains.deep_view()[i].der,
        ),
{
    let mut out: Vec<Vec<u8>> = Vec::new();
    let mut i: usize = 0;
    while i < chains.len()
        invariant
            i <= chains@.len(),
            forall|q: int| 0 <= q < chains@.len() ==> cert_chain_ok(#[trigger] chains@[q].der.deep_view()),
            out@.len() == i,
            forall|q: int| 0 <= q < i ==> #[trigger] out@[q]@ == spec_certificate_bytes(chains.deep_view()[q].der),
        decreases chains@.len() - i,
    {
        assert(chains.deep_view()[i as int] == chains@[i as int]@);
        let mut m: Vec<u8> = Vec::new();
        serialize_certificate(&chains[i].der, &mut m);
        assert(m@ =~= spec_certificate_bytes(chains.deep_view()[i as int].der));
        out.push(m);
        i += 1;
    }
    out
}

} // verus!
