//! The server's certificate chains and signing keys (RFC 8446 §4.4.2.2).
//!
//! The key half of `ServerConfig::wf()` is established by the trusted PKCS#8 loader in the shell
//! (TRUSTED.md); the chain-size half is checked here by `build_config`.
use byteq::budget::{tick, Budget};
use crate::codes::*;
use crate::server_msgs::*;
#[allow(unused_imports)] // spec-only under plain cargo
use crate::ch_machine::*;
#[allow(unused_imports)]
use crypto::p256::*;
use crypto::rsa::*;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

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

impl SigningKey {
    /// The secret octets held behind a pointer (an RSA key's d, p and q): the work of zeroing them.
    pub open spec fn octets(&self) -> nat {
        match self {
            SigningKey::EcdsaP256(_) => 0,
            SigningKey::Rsa(k) => k.0.d@.len() + k.0.p@.len() + k.0.q@.len(),
        }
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
    /// Per chain: its chain-signature schemes as a mask over `d`, and the SHA-1 ones among them. Pairs, since ctmir models
    /// `Vec<(u64, u64)>`'s reads and neither `Vec<u64>`'s nor `chains`': the scan over the chains
    /// reads only `cs` and `ks`.
    pub(crate) cs: Vec<(u64, u64)>,
    /// Per chain: its key's scheme bit, and the scheme.
    pub(crate) ks: Vec<(u64, u64)>,
    /// Every chain's Certificate message, one after another (built once here, so a flight copies and hashes it, never
    /// re-encodes it), and per chain where its own starts and ends: one buffer, so that ctmir models its read.
    pub(crate) cert_buf: Vec<u8>,
    pub(crate) cert_at: Vec<(u64, u64)>,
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

/// `at` is where `buf` holds `der`'s Certificate message.
pub open spec fn msg_at(buf: Seq<u8>, at: (u64, u64), der: Seq<Seq<u8>>) -> bool {
    &&& at.0 <= at.1 <= buf.len()
    &&& buf.subrange(at.0 as int, at.1 as int) == spec_certificate_bytes(der)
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
        &&& self.cs@.len() == self@.len()
        &&& self.ks@.len() == self@.len()
        &&& self.cert_at@.len() == self@.len()
        &&& forall|i: int| 0 <= i < self@.len() ==> chain_masks_ok(self.tab.d@, #[trigger] self@[i], self.cs@[i].0,
            self.cs@[i].1, self.ks@[i].0) && self.ks@[i].1 == key_scheme(self@[i].key)
        &&& forall|i: int| 0 <= i < self@.len() ==> msg_at(self.cert_buf@, #[trigger] self.cert_at@[i], self@[i].der)
    }

    /// Chain `i`'s masks (O(1)).
    pub fn chain_masks(&self, i: usize) -> (r: (u64, u64, u64))
        requires
            self.wf(),
            i < self@.len(),
        ensures
            chain_masks_ok(self.d(), self@[i as int], r.0, r.1, r.2),
    {
        let (cm, sm) = self.cs[i];
        (cm, sm, self.ks[i].0)
    }

    /// Chain `i`'s Certificate message.
    pub fn cert_msg(&self, i: usize) -> (r: &[u8])
        requires
            self.wf(),
            i < self@.len(),
        ensures
            r@ == spec_certificate_bytes(self@[i as int].der),
    {
        let (lo, hi) = self.cert_at[i];
        assert(msg_at(self.cert_buf@, self.cert_at@[i as int], self@[i as int].der));
        let s = self.cert_buf.as_slice();
        // a slice's length is a usize, so the casts keep `lo` and `hi`
        assert(s@.len() == s.len());
        slice_subrange(s, lo as usize, hi as usize)
    }

    pub fn len(&self) -> (r: usize)
        ensures
            r == self@.len(),
    {
        proof {
            use_type_invariant(self);
        }
        self.cs.len()
    }

    /// The chains as they were given to `build_config`: their keys' octets, which `self@` holds as numbers, included.
    pub closed spec fn held(&self) -> Seq<CertChain> {
        self.chains@
    }

    /// The chains, for whoever lets the configuration go: they hold the key, which that caller wipes (tr-43).
    pub fn into_chains(self) -> (r: Vec<CertChain>)
        ensures
            r@ == self.held(),
    {
        self.chains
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
        proof {
            use_type_invariant(self);
        }
        self.ks[i].1 as u16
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
pub fn p256_signing_key(d: [u8; 32], Tracked(bud): Tracked<&mut Budget>) -> (r: (Option<(SigningKey, [u8; 65])>, Ghost<nat>))
    requires
        old(bud).n() >= c_p256_public_key(),
    ensures
        r.0 is Some <==> scalar_valid(d@),
        r.0 matches Some((k, q)) ==> k@ == SpecSigningKey::EcdsaP256(d@) && key_wf(k@)
            && spec_p256_public_key(d@) == Some(q@),
        r.1@ == (if r.0 is Some { c_p256_public_key() } else { 0 }),
        final(bud).n() == old(bud).n() - r.1@,
{
    let (q, w) = p256_public_key(&d, Tracked(bud));
    match q {
        None => (None, w),
        Some(q) => (Some((SigningKey::EcdsaP256(d), q)), w),
    }
}

// =====================================================================================================================
// build_config's work (SH-COST: spent of the Budget, one unit per loop iteration and per octet put; the
// 2^16-entry fills charged their length). Boot time only: O(2^16 + the chains' octets and schemes).
// =====================================================================================================================

/// The size loop's work per chain: one iteration, `cert_chain_fits` and `cert_entries_len`.
pub open spec fn s_check(cfg: Seq<SpecCertChain>) -> nat
    decreases cfg.len(),
{
    if cfg.len() == 0 {
        0
    } else {
        s_check(cfg.drop_last()) + 1 + 2 * cfg.last().der.len()
    }
}

/// One iteration and one unit per chain scheme, per chain (`mark_schemes`'s and `build_masks`'s loops).
pub open spec fn s_sch(cfg: Seq<SpecCertChain>) -> nat
    decreases cfg.len(),
{
    if cfg.len() == 0 {
        0
    } else {
        s_sch(cfg.drop_last()) + 1 + cfg.last().chain_schemes.len()
    }
}

/// One iteration and `serialize_certificate`'s work, per chain.
pub open spec fn s_msgs(cfg: Seq<SpecCertChain>) -> nat
    decreases cfg.len(),
{
    if cfg.len() == 0 {
        0
    } else {
        s_msgs(cfg.drop_last()) + 1 + c_ser_cert(cfg.last().der)
    }
}

/// `build_config`'s work on `cfg` when it succeeds, and a bound on it when it fails: the size loop, the 2^16 flags,
/// the table (the 2^16 scan, the 2^16 index and its `n_schemes` entries), the masks and the Certificate messages.
pub open spec fn c_build_config(cfg: Seq<SpecCertChain>) -> nat {
    s_check(cfg) + 0x3_0002 + n_schemes(cfg) + 2 * s_sch(cfg) + s_msgs(cfg)
}

proof fn lemma_take_last<T>(s: Seq<T>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        s.take(i + 1).drop_last() == s.take(i),
        s.take(i + 1).last() == s[i],
{
    assert(s.take(i + 1).drop_last() =~= s.take(i));
}

/// Every chain's chain-signature schemes as a flag per SignatureScheme (boot time: O(2^16 + total)).
fn mark_schemes(chains: &Vec<CertChain>, Tracked(b): Tracked<&mut Budget>) -> (r: Vec<bool>)
    requires
        old(b).n() >= 0x1_0001 + s_sch(chains.deep_view()),
    ensures
        r@.len() == 0x1_0000,
        forall|x: u16| #[trigger] r@[x as int] == cfg_uses(chains.deep_view(), x),
        old(b).n() - final(b).n() == 0x1_0001 + s_sch(chains.deep_view()),
{
    let ghost cs = chains.deep_view();
    let ghost b0 = b.n();
    let mut seen: Vec<bool> = byteq::capvec::filled(false, 0x1_0000, Tracked(b));
    let mut i: usize = 0;
    while i < chains.len()
        invariant
            i <= chains@.len(),
            cs == chains.deep_view(),
            seen@.len() == 0x1_0000,
            forall|x: u16| #[trigger] seen@[x as int] == cfg_uses(cs.take(i as int), x),
            b0 == old(b).n(),
            b0 >= 0x1_0001 + s_sch(cs),
            b0 - b.n() == 0x1_0001 + s_sch(cs.take(i as int)),
        decreases chains@.len() - i,
    {
        proof {
            lemma_take_last(cs, i as int);
            lemma_s_sch_mono(cs, i as int + 1);
        }
        tick(Tracked(b), 1);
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
                b0 == old(b).n(),
                b0 >= 0x1_0001 + s_sch(cs.take(i as int)) + 1 + c.chain_schemes@.len(),
                b0 - b.n() == 0x1_0001 + s_sch(cs.take(i as int)) + 1 + j,
            decreases c.chain_schemes@.len() - j,
        {
            tick(Tracked(b), 1);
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
fn build_table(seen: &Vec<bool>, Tracked(b): Tracked<&mut Budget>) -> (r: Option<SchemeTable>)
    requires
        old(b).n() >= 0x2_0001 + n_set(seen@, 0x1_0000),
        seen@.len() == 0x1_0000,
    ensures
        r is Some <==> n_set(seen@, 0x1_0000) <= MAX_SCHEMES,
        r matches Some(t) ==> t.wf() && forall|x: u16| #[trigger] t.d@.contains(x) <==> seen@[x as int],
        0 <= old(b).n() - final(b).n() <= 0x2_0001 + n_set(seen@, 0x1_0000),
        r is Some ==> old(b).n() - final(b).n() == 0x2_0001 + n_set(seen@, 0x1_0000),
{
    let ghost b0 = b.n();
    let mut d: Vec<u16> = Vec::new();
    let mut x: usize = 0;
    while x < 0x1_0000
        invariant
            b0 == old(b).n(),
            b0 >= 0x2_0001 + n_set(seen@, 0x1_0000),
            b.n() == b0 - x,
            x <= 0x1_0000,
            seen@.len() == 0x1_0000,
            d@.len() == n_set(seen@, x as nat),
            d@.len() <= MAX_SCHEMES,
            forall|i: int, j: int| 0 <= i < j < d@.len() ==> d@[i] < d@[j],
            forall|i: int| 0 <= i < d@.len() ==> (d@[i] as int) < x,
            forall|y: u16| (y as int) < x ==> (#[trigger] d@.contains(y) <==> seen@[y as int]),
        decreases 0x1_0000 - x,
    {
        tick(Tracked(b), 1);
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
    let mut idx: Vec<u8> = byteq::capvec::filled(0u8, 0x1_0000, Tracked(b));
    let mut k: usize = 0;
    while k < d.len()
        invariant
            b0 == old(b).n(),
            b0 >= 0x2_0001 + d@.len(),
            b0 - b.n() == 0x2_0001 + k,
            d@.len() == n_set(seen@, 0x1_0000),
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
        tick(Tracked(b), 1);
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

/// The chains `build_config` takes: one to `MAX_CHAINS`, each a Certificate message can hold, and their schemes.
pub open spec fn chains_fit(cs: Seq<SpecCertChain>) -> bool {
    &&& 1 <= cs.len() <= MAX_CHAINS
    &&& forall|i: int| 0 <= i < cs.len() ==> cert_chain_ok((#[trigger] cs[i]).der) && chain_capped(cs[i].der)
    &&& n_schemes(cs) <= MAX_SCHEMES
}

/// What `build_config` gives: the configuration, or the chains back, refused.
pub enum Built {
    Config(ServerConfig),
    Refused(Vec<CertChain>),
}

/// Flags set at `k` alone count at most one.
proof fn lemma_n_set_one(f: Seq<bool>, x: nat, k: int)
    requires
        x <= f.len(),
        forall|y: int| 0 <= y < x && #[trigger] f[y] ==> y == k,
    ensures
        n_set(f, x) <= if 0 <= k < x { 1nat } else { 0nat },
    decreases x,
{
    if x > 0 {
        lemma_n_set_one(f, (x - 1) as nat, k);
    }
}

/// One chain of one certificate of one byte is no reason to refuse.
pub proof fn lemma_chains_fit_some()
    ensures
        chains_fit(seq![SpecCertChain { der: seq![seq![0u8]], chain_schemes: Seq::empty(), key: SpecSigningKey::EcdsaP256(Seq::empty()) }]),
{
    let der = seq![seq![0u8]];
    let c = SpecCertChain { der, chain_schemes: Seq::empty(), key: SpecSigningKey::EcdsaP256(Seq::empty()) };
    let cs = seq![c];
    let f = uses_flags(cs);
    let k = key_scheme(c.key) as int;
    assert forall|y: int| 0 <= y < 0x1_0000 && #[trigger] f[y] implies y == k by {
        assert(cfg_uses(cs, y as u16));
        assert(!c.chain_schemes.contains(y as u16));
    }
    lemma_n_set_one(f, 0x1_0000, k);
    assert(der.drop_last() =~= Seq::<Seq<u8>>::empty());
    reveal_with_fuel(spec_cert_entries_bytes, 2);
    crate::server_msgs::lemma_vec_len(0xff_ffff, seq![0u8]);
    crate::server_msgs::lemma_vec_len(0xffff, Seq::empty());
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2
//# The server's certificate_list MUST always be non-empty.
/// Checks every chain's size (`cert_chain_fits`, the `serialize_certificate` precondition, and `MAX_CERT_CHAIN`), the
/// number of chains and of schemes, and builds the scheme table; the keys arrive well formed from the trusted loader.
/// Refused chains are given back: they hold the key, which the caller wipes (tr-43).
pub fn build_config(chains: Vec<CertChain>, Tracked(b): Tracked<&mut Budget>) -> (r: Built)
    requires
        old(b).n() >= c_build_config(chains.deep_view()),
        forall|i: int| 0 <= i < chains@.len() ==> key_wf(#[trigger] chains@[i].key@),
    ensures
        r is Config <==> chains_fit(chains.deep_view()),
        r matches Built::Config(c) ==> c@ == chains.deep_view() && c.wf() && c.held() == chains@,
        r matches Built::Refused(v) ==> v@ == chains@,
        // T7: one chain of the sizes the loader gives.
        r matches Built::Config(c) ==> (chains@.len() == 1 && chains@[0].small() ==> c.mem_len() <= CFG_MEM),
        0 <= old(b).n() - final(b).n() <= c_build_config(chains.deep_view()),
        r is Config ==> old(b).n() - final(b).n() == c_build_config(chains.deep_view()),
{
    let ghost cs = chains.deep_view();
    if chains.len() == 0 || chains.len() > MAX_CHAINS {
        return Built::Refused(chains);
    }
    let ghost b0 = b.n();
    proof {
        lemma_c_build_config_parts(cs);
    }
    let mut i: usize = 0;
    while i < chains.len()
        invariant
            i <= chains@.len(),
            cs == chains.deep_view(),
            forall|j: int| 0 <= j < i ==> cert_chain_ok(#[trigger] chains@[j].der.deep_view()) && chain_capped(
                chains@[j].der.deep_view(),
            ),
            b0 == old(b).n(),
            b0 >= s_check(cs) + s_msgs(cs),
            b0 - b.n() == s_check(cs.take(i as int)),
            s_check(cs.take(i as int)) <= s_check(cs),
        decreases chains@.len() - i,
    {
        proof {
            lemma_take_last(cs, i as int);
            lemma_s_check_mono(cs, i as int + 1);
            assert(cs[i as int].der == chains@[i as int].der.deep_view());
        }
        tick(Tracked(b), 1);
        if !cert_chain_fits(&chains[i].der, Tracked(b)) {
            return Built::Refused(chains);
        }
        if cert_entries_len(&chains[i].der, Tracked(b)) > MAX_CERT_CHAIN {
            return Built::Refused(chains);
        }
        i += 1;
    }
    proof {
        assert(cs.take(i as int) =~= cs);
        lemma_c_build_config_parts(cs);
    }
    let seen = mark_schemes(&chains, Tracked(b));
    assert(seen@ =~= uses_flags(chains.deep_view()));
    let tab = match build_table(&seen, Tracked(b)) {
        Some(t) => t,
        None => {
            return Built::Refused(chains);
        },
    };
    // the invariant is checked at the construction, so `wf` is proved of `chains` first
    assert forall|j: int| 0 <= j < chains.deep_view().len() implies chain_wf(#[trigger] chains.deep_view()[j])
        && chain_capped(chains.deep_view()[j].der) by {
        assert(chains.deep_view()[j] == chains@[j]@);
    }
    let (cs, ks) = build_masks(&chains, &tab, Tracked(b));
    let (cert_buf, cert_at) = build_cert_msgs(&chains, Tracked(b));
    let ghost ch = chains@;
    let c = ServerConfig { chains, tab, cs, ks, cert_buf, cert_at };
    proof {
        if ch.len() == 1 && ch[0].small() {
            c.lemma_cfg_mem();
        }
    }
    Built::Config(c)
}

proof fn lemma_s_check_mono(cs: Seq<SpecCertChain>, i: int)
    requires
        0 <= i <= cs.len(),
    ensures
        s_check(cs.take(i)) <= s_check(cs),
    decreases cs.len() - i,
{
    if i < cs.len() {
        lemma_take_last(cs, i);
        lemma_s_check_mono(cs, i + 1);
    } else {
        assert(cs.take(i) =~= cs);
    }
}

proof fn lemma_s_sch_mono(cs: Seq<SpecCertChain>, i: int)
    requires
        0 <= i <= cs.len(),
    ensures
        s_sch(cs.take(i)) <= s_sch(cs),
    decreases cs.len() - i,
{
    if i < cs.len() {
        lemma_take_last(cs, i);
        lemma_s_sch_mono(cs, i + 1);
    } else {
        assert(cs.take(i) =~= cs);
    }
}

proof fn lemma_s_msgs_mono(cs: Seq<SpecCertChain>, i: int)
    requires
        0 <= i <= cs.len(),
    ensures
        s_msgs(cs.take(i)) <= s_msgs(cs),
    decreases cs.len() - i,
{
    if i < cs.len() {
        lemma_take_last(cs, i);
        lemma_s_msgs_mono(cs, i + 1);
    } else {
        assert(cs.take(i) =~= cs);
    }
}

/// `c_build_config` covers each failing exit: the table's work is at most `0x2_0001 + n_schemes`, and what the
/// messages would have cost (`s_msgs`) pays the refused chains' frees.
proof fn lemma_c_build_config_parts(cs: Seq<SpecCertChain>)
    ensures
        s_check(cs) + 0x1_0001 + s_sch(cs) + 0x2_0001 + n_schemes(cs) + s_msgs(cs) <= c_build_config(cs),
{
}

/// One chain's masks (boot time: O(its chain schemes)).
fn one_masks(c: &CertChain, tab: &SchemeTable, Tracked(b): Tracked<&mut Budget>) -> (r: (u64, u64, u64))
    requires
        old(b).n() >= c@.chain_schemes.len(),
        tab.wf(),
        c@.chain_schemes.len() >= 0,
        tab.d().contains(key_scheme(c@.key)),
    ensures
        chain_masks_ok(tab.d(), c@, r.0, r.1, r.2),
        old(b).n() - final(b).n() == c@.chain_schemes.len(),
{
    let ghost b0 = b.n();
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
            b0 == old(b).n(),
            b0 >= l.len(),
            b.n() == b0 - k,
            forall|j: nat| j < 64 ==> #[trigger] bit(cm, j) == (j < d.len() && l.take(k as int).contains(d[j as int])),
            forall|j: nat| j < 64 ==> #[trigger] bit(sm, j) == (j < d.len() && l.take(k as int).contains(d[j as int])
                && crate::negotiate::is_sha1(d[j as int])),
        decreases l.len() - k,
    {
        let x = c.chain_schemes[k];
        let ghost cm0 = cm;
        let ghost sm0 = sm;
        tick(Tracked(b), 1);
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

/// Every chain's two mask pairs, `ServerConfig`'s `cs` and `ks` (boot time).
fn build_masks(chains: &Vec<CertChain>, tab: &SchemeTable, Tracked(b): Tracked<&mut Budget>) -> (r: (Vec<(u64, u64)>, Vec<(u64, u64)>))
    requires
        old(b).n() >= s_sch(chains.deep_view()),
        tab.wf(),
        forall|x: u16| #[trigger] tab.d().contains(x) <==> cfg_uses(chains.deep_view(), x),
    ensures
        r.0@.len() == chains@.len(),
        r.1@.len() == chains@.len(),
        forall|i: int| 0 <= i < chains@.len() ==> chain_masks_ok(tab.d(), #[trigger] chains.deep_view()[i], r.0@[i].0,
            r.0@[i].1, r.1@[i].0) && r.1@[i].1 == key_scheme(chains.deep_view()[i].key),
        old(b).n() - final(b).n() == s_sch(chains.deep_view()),
{
    let ghost cs = chains.deep_view();
    let ghost b0 = b.n();
    let mut ps: Vec<(u64, u64)> = Vec::new();
    let mut ks: Vec<(u64, u64)> = Vec::new();
    let mut i: usize = 0;
    while i < chains.len()
        invariant
            tab.wf(),
            forall|x: u16| #[trigger] tab.d().contains(x) <==> cfg_uses(chains.deep_view(), x),
            i <= chains@.len(),
            ps@.len() == i,
            ks@.len() == i,
            forall|q: int| 0 <= q < i ==> chain_masks_ok(tab.d(), #[trigger] chains.deep_view()[q], ps@[q].0, ps@[q].1,
                ks@[q].0) && ks@[q].1 == key_scheme(chains.deep_view()[q].key),
            cs == chains.deep_view(),
            b0 == old(b).n(),
            b0 >= s_sch(cs),
            b0 - b.n() == s_sch(cs.take(i as int)),
        decreases chains@.len() - i,
    {
        proof {
            lemma_take_last(cs, i as int);
            lemma_s_sch_mono(cs, i as int + 1);
        }
        tick(Tracked(b), 1);
        assert(chains.deep_view()[i as int] == chains@[i as int]@);
        assert(cfg_uses(chains.deep_view(), key_scheme(chains.deep_view()[i as int].key)));
        let (cm, sm, k) = one_masks(&chains[i], tab, Tracked(b));
        ps.push((cm, sm));
        ks.push((k, key_scheme_of(&chains[i].key) as u64));
        i += 1;
    }
    proof { assert(cs.take(i as int) =~= cs); }
    (ps, ks)
}

/// Every chain's Certificate message (boot time).
fn build_cert_msgs(chains: &Vec<CertChain>, Tracked(b): Tracked<&mut Budget>) -> (r: (Vec<u8>, Vec<(u64, u64)>))
    requires
        old(b).n() >= s_msgs(chains.deep_view()),
        forall|i: int| 0 <= i < chains@.len() ==> cert_chain_ok(#[trigger] chains@[i].der.deep_view()),
    ensures
        r.1@.len() == chains@.len(),
        forall|i: int| 0 <= i < chains@.len() ==> msg_at(r.0@, #[trigger] r.1@[i], chains.deep_view()[i].der),
        chains@.len() == 1 ==> r.0@ == spec_certificate_bytes(chains.deep_view()[0].der),
        old(b).n() - final(b).n() == s_msgs(chains.deep_view()),
{
    let ghost cs = chains.deep_view();
    let ghost b0 = b.n();
    let mut buf: Vec<u8> = Vec::new();
    let mut at: Vec<(u64, u64)> = Vec::new();
    let mut i: usize = 0;
    while i < chains.len()
        invariant
            i <= chains@.len(),
            forall|q: int| 0 <= q < chains@.len() ==> cert_chain_ok(#[trigger] chains@[q].der.deep_view()),
            at@.len() == i,
            forall|q: int| 0 <= q < i ==> msg_at(buf@, #[trigger] at@[q], chains.deep_view()[q].der),
            i == 0 ==> buf@.len() == 0,
            i == 1 ==> buf@ == spec_certificate_bytes(chains.deep_view()[0].der),
            cs == chains.deep_view(),
            b0 == old(b).n(),
            b0 >= s_msgs(cs),
            b0 - b.n() == s_msgs(cs.take(i as int)),
        decreases chains@.len() - i,
    {
        proof {
            lemma_take_last(cs, i as int);
            lemma_s_msgs_mono(cs, i as int + 1);
        }
        tick(Tracked(b), 1);
        assert(chains.deep_view()[i as int] == chains@[i as int]@);
        let ghost buf0 = buf@;
        let ghost at0 = at@;
        let lo = buf.len();
        serialize_certificate(&chains[i].der, &mut buf, Tracked(b));
        at.push((lo as u64, buf.len() as u64));
        proof {
            let m = spec_certificate_bytes(chains.deep_view()[i as int].der);
            assert(buf@ =~= buf0 + m);
            if i == 0 {
                assert(buf@ =~= m);
            }
            assert(buf@.subrange(lo as int, buf@.len() as int) =~= m);
            assert forall|q: int| 0 <= q < i + 1 implies msg_at(buf@, #[trigger] at@[q], chains.deep_view()[q].der) by {
                if q < i {
                    assert(msg_at(buf0, at0[q], chains.deep_view()[q].der));
                    assert(buf@.subrange(at0[q].0 as int, at0[q].1 as int) =~= buf0.subrange(at0[q].0 as int, at0[q].1 as int));
                }
            }
        }
        i += 1;
    }
    proof { assert(cs.take(i as int) =~= cs); }
    (buf, at)
}

// ---- T7: the configuration's memory. Boot builds it and nothing changes it after.

/// The octets a `Vec` of `n` elements of `z` octets each may hold: grown by pushes it doubles, from at least 8 for bytes
/// and 4 for anything larger.
pub open spec fn grown(n: nat, z: nat) -> nat {
    (2 * n + 8) * z
}

/// A `Vec`'s own three words, and a chain in `ServerConfig::chains` (rustc checks both, at the end of this file).
pub const VEC_BYTES: usize = 24;

pub const CHAIN_BYTES: usize = 176;

/// The most octets a part of a loaded RSA key takes (`n` is at most 4096 bits, and no part is longer than `n`).
pub const RSA_PART: usize = 512;

/// The most a loaded configuration holds: one chain (`ServerConfig::mem_len`, `lemma_cfg_mem`).
pub const CFG_MEM: usize = 0x10_0000;

impl SigningKey {
    /// The key's buffers, one term per part (no `..`).
    pub open spec fn heap_bytes(&self) -> nat {
        match self {
            SigningKey::EcdsaP256(_) => 0,
            SigningKey::Rsa(k) => {
                let RsaPrivateKey { n, e, d, p, q } = k.0;
                grown(n@.len(), 1) + grown(e@.len(), 1) + grown(d@.len(), 1) + grown(p@.len(), 1) + grown(q@.len(), 1)
            },
        }
    }

    /// Every part within `RSA_PART` octets, as `rsa_arith` has it of a key the loader takes.
    pub open spec fn parts_small(&self) -> bool {
        self matches SigningKey::Rsa(k) ==> {
            &&& k.0.n@.len() <= RSA_PART
            &&& k.0.e@.len() <= RSA_PART
            &&& k.0.d@.len() <= RSA_PART
            &&& k.0.p@.len() <= RSA_PART
            &&& k.0.q@.len() <= RSA_PART
        }
    }
}

/// The certificates' buffers.
pub open spec fn ders_bytes(der: Seq<Vec<u8>>) -> nat
    decreases der.len(),
{
    if der.len() == 0 {
        0
    } else {
        ders_bytes(der.drop_last()) + grown(der.last()@.len(), 1)
    }
}

impl CertChain {
    /// The chain's buffers, a term per field (no `..`).
    pub open spec fn heap_bytes(&self) -> nat {
        let CertChain { der, chain_schemes, key } = *self;
        grown(der@.len(), VEC_BYTES as nat) + ders_bytes(der@) + grown(chain_schemes@.len(), 2) + key.heap_bytes()
    }

    /// What the loader gives: at most a scheme a certificate, and a key of `parts_small`.
    pub open spec fn small(&self) -> bool {
        &&& self.chain_schemes@.len() <= self.der@.len()
        &&& self.key.parts_small()
    }
}

/// The chains' buffers.
pub open spec fn chains_bytes(s: Seq<CertChain>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        chains_bytes(s.drop_last()) + s.last().heap_bytes()
    }
}

impl ServerConfig {
    /// T7: the octets the configuration holds behind its pointers, a term per field (no `..`).
    pub closed spec fn mem_len(&self) -> nat {
        let ServerConfig { chains, tab, cs, ks, cert_buf, cert_at } = *self;
        let SchemeTable { d, idx } = tab;
        grown(chains@.len(), CHAIN_BYTES as nat) + chains_bytes(chains@) + grown(d@.len(), 2) + grown(idx@.len(), 1)
            + grown(cs@.len(), 16) + grown(ks@.len(), 16) + grown(cert_buf@.len(), 1) + grown(cert_at@.len(), 16)
    }

    /// One chain of `small` parts takes at most `CFG_MEM`.
    proof fn lemma_cfg_mem(&self)
        requires
            self.wf(),
            self.chains@.len() == 1,
            self.chains@[0].small(),
            self.cert_buf@ == spec_certificate_bytes(self@[0].der),
        ensures
            self.mem_len() <= CFG_MEM,
    {
        let ch = self.chains@;
        assert(self@[0] == ch[0]@);
        assert(chain_wf(self@[0]) && chain_capped(self@[0].der));
        lemma_chain_bytes(ch[0]);
        crate::flight_s::lemma_cert_capped(self@[0].der);
        assert(chains_bytes(ch) == ch[0].heap_bytes()) by {
            assert(ch.drop_last().len() == 0);
            reveal_with_fuel(chains_bytes, 2);
        }
    }
}

/// A capped chain of `small` parts: 11 octets for each of its entries' `MAX_CERT_CHAIN`, the key's five parts, and the
/// two lists' least sizes.
proof fn lemma_chain_bytes(c: CertChain)
    requires
        cert_chain_ok(c@.der),
        chain_capped(c@.der),
        c.small(),
    ensures
        c.heap_bytes() <= 11 * MAX_CERT_CHAIN + 5 * (2 * RSA_PART + 8) + 208,
{
    let v = c.der.deep_view();
    assert(c@.der == v);
    assert forall|i: int| 0 <= i < c.der@.len() implies #[trigger] v[i] == c.der@[i]@ by {
        assert(v[i] =~= c.der@[i]@);
    }
    lemma_ders_bytes(c.der@, v);
}

/// Certificates of at least an octet each, their `Vec`s and their schemes: at most 11 octets for each of their encoded
/// entries' (an entry is five octets longer than its certificate).
proof fn lemma_ders_bytes(der: Seq<Vec<u8>>, v: Seq<Seq<u8>>)
    requires
        v.len() == der.len(),
        forall|i: int| 0 <= i < der.len() ==> #[trigger] v[i] == der[i]@,
        forall|i: int| 0 <= i < v.len() ==> 1 <= #[trigger] v[i].len(),
    ensures
        ders_bytes(der) + 52 * der.len() <= 11 * spec_cert_entries_bytes(v).len(),
    decreases der.len(),
{
    if der.len() > 0 {
        let k = der.len() - 1;
        assert(v[k] == der[k]@);
        assert forall|i: int| 0 <= i < der.drop_last().len() implies #[trigger] v.drop_last()[i] == der.drop_last()[i]@ by {
            assert(v[i] == der[i]@);
        }
        lemma_ders_bytes(der.drop_last(), v.drop_last());
        lemma_entry_len(v.last());
    }
}

} // verus!

const _: () = assert!(core::mem::size_of::<Vec<u8>>() <= VEC_BYTES);
const _: () = assert!(core::mem::size_of::<CertChain>() <= CHAIN_BYTES);
