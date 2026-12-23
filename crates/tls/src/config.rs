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
use byteq::octets::*;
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

/// The RSA key a CertificateVerify is signed with: n and d, each in a buffer of its length, and the whole key in ghost (no
/// code reads e, p or q once the loader has checked them, so none holds them). A tls-local type: `verus!` gives every enum
/// variant field a spec accessor whose shipped-build stub is `get_variant_field::<Enum, FieldTy>`; with a crypto field type
/// that stub would be a `crypto::` definition in tls's object code, which ct-binary's D check refuses.
pub struct RsaKey {
    pub n: Octets,
    pub d: Octets,
    pub ks: Ghost<SpecRsaKey>,
}

pub struct SpecRsaKey(pub RsaKeySpec);

impl View for RsaKey {
    type V = SpecRsaKey;

    open spec fn view(&self) -> SpecRsaKey {
        self.ks@
    }
}

impl RsaKey {
    /// The octets held are the key's.
    pub open spec fn wf(&self) -> bool {
        &&& self.ks@.0.n == crypto::bytes::os2ip(self.n@)
        &&& self.ks@.0.d == crypto::bytes::os2ip(self.d@)
    }
}

impl SigningKey {
    /// The octets held are the key's (`RsaKey::wf`).
    pub open spec fn wf(&self) -> bool {
        self matches SigningKey::Rsa(k) ==> k.wf()
    }

    /// The secret octets held behind a pointer (an RSA key's d): the work of zeroing them.
    pub open spec fn octets(&self) -> nat {
        match self {
            SigningKey::EcdsaP256(_) => 0,
            SigningKey::Rsa(k) => k.d@.len(),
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
    /// The key that signs for the chain, in ghost: it reaches `build_config` in its own array, so no secret octet lies in a
    /// chain's buffer.
    pub key: Ghost<SpecSigningKey>,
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
///
/// It holds what a flight reads and no more: the chains themselves are ghost, and `build_config` frees their DER. One entry
/// a chain in fixed arrays, blank past `n`, and every octet behind a pointer in an `Octets`, whose length is its capacity
/// (`mem_len`).
pub struct ServerConfig {
    pub(crate) cs: Ghost<Seq<SpecCertChain>>,
    pub(crate) n: usize,
    pub(crate) keys: [SigningKey; MAX_CHAINS],
    pub(crate) tab: SchemeTable,
    /// Per chain: its chain-signature schemes as a mask over `d`, the SHA-1 ones among them, its key's scheme bit.
    pub(crate) cm: [u64; MAX_CHAINS],
    pub(crate) sm: [u64; MAX_CHAINS],
    pub(crate) kb: [u64; MAX_CHAINS],
    /// Per chain: its Certificate message (built once here, so a flight copies and hashes it, never re-encodes it).
    pub(crate) cert_msgs: [Octets; MAX_CHAINS],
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
/// SignatureScheme to its position plus one (0: not in `d`), so a ClientHello's scheme is placed in O(1). The index is all
/// the code reads.
pub struct SchemeTable {
    pub(crate) d: Ghost<Seq<u16>>,
    pub(crate) idx: Octets,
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
        let k = self.idx.get(x as usize);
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
        self.cs@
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
        &&& self.n == self@.len()
        &&& forall|i: int| 0 <= i < self@.len() ==> #[trigger] self.keys@[i]@ == self@[i].key && self.keys@[i].wf()
        &&& keys_blank(self.keys@, self.n as nat)
        &&& msgs_blank(self.cert_msgs@, self.n as nat)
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
        proof {
            use_type_invariant(self);
        }
        self.n
    }

    /// The keys as they were given to `build_config`.
    pub closed spec fn held(&self) -> [SigningKey; MAX_CHAINS] {
        self.keys
    }

    /// The keys, for whoever lets the configuration go: that caller wipes them (tr-43).
    pub fn into_keys(self) -> (r: [SigningKey; MAX_CHAINS])
        ensures
            r == self.held(),
    {
        self.keys
    }

    /// Chain `i`'s signing key.
    pub fn key_at(&self, i: usize) -> (r: &SigningKey)
        requires
            i < self@.len(),
        ensures
            r@ == self@[i as int].key,
            r.wf(),
    {
        proof {
            use_type_invariant(self);
        }
        &self.keys[i]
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
        key_scheme_of(&self.keys[i])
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

/// One iteration, `serialize_certificate`'s work and the copy into a buffer of the message's length, per chain.
pub open spec fn s_msgs(cfg: Seq<SpecCertChain>) -> nat
    decreases cfg.len(),
{
    if cfg.len() == 0 {
        0
    } else {
        s_msgs(cfg.drop_last()) + 1 + c_ser_cert(cfg.last().der) + c_octets(spec_certificate_bytes(cfg.last().der).len())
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
fn mark_schemes(chains: &Vec<CertChain>, keys: &[SigningKey; MAX_CHAINS], Tracked(b): Tracked<&mut Budget>) -> (r: Vec<bool>)
    requires
        old(b).n() >= 0x1_0001 + s_sch(chains.deep_view()),
        keys_match(chains@, *keys),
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
            keys_match(chains@, *keys),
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
        let ks = key_scheme_of(&keys[i]);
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
    let mut idx = Octets::zeroed(0x1_0000, Tracked(b));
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
    Some(SchemeTable { d: Ghost(d@), idx })
}

/// The chains `build_config` takes: one to `MAX_CHAINS`, each a Certificate message can hold, and their schemes.
pub open spec fn chains_fit(chains: Vec<CertChain>) -> bool {
    &&& 1 <= chains@.len() <= MAX_CHAINS
    &&& forall|i: int|
        0 <= i < chains@.len() ==> cert_chain_ok(#[trigger] chains@[i].der.deep_view()) && chain_capped(chains@[i].der.deep_view())
    &&& n_schemes(chains.deep_view()) <= MAX_SCHEMES
}

//= https://www.rfc-editor.org/rfc/rfc8446#section-4.4.2
//# The server's certificate_list MUST always be non-empty.
/// What `build_config` may refuse with: the keys it was given (`v`), when the chains do not fit.
pub open spec fn allowed_config_err(chains: Vec<CertChain>, keys: [SigningKey; MAX_CHAINS], v: [SigningKey; MAX_CHAINS]) -> bool {
    !chains_fit(chains) && v == keys
}

/// Checks every chain's size (`cert_chain_fits`, the `serialize_certificate` precondition, and `MAX_CERT_CHAIN`), the
/// number of chains and of schemes, and builds the scheme table; the keys arrive well formed from the trusted loader.
/// Refused keys are given back, for the caller to wipe (tr-43). The chains stay the caller's: the configuration has all it
/// reads of them in buffers of its own.
pub fn build_config(chains: &Vec<CertChain>, keys: [SigningKey; MAX_CHAINS], Tracked(b): Tracked<&mut Budget>) -> (r: Result<ServerConfig, [SigningKey; MAX_CHAINS]>)
    requires
        old(b).n() >= c_build_config(chains.deep_view()),
        chains@.len() <= MAX_CHAINS ==> keys_match(chains@, keys) && keys_blank(keys@, chains@.len()),
        forall|i: int| 0 <= i < chains@.len() ==> key_wf(#[trigger] chains@[i]@.key),
        forall|i: int| 0 <= i < MAX_CHAINS ==> (#[trigger] keys@[i]).wf(),
    ensures
        r is Ok <==> chains_fit(*chains),
        r matches Ok(c) ==> c@ == chains.deep_view() && c.wf() && c.held() == keys,
        r matches Err(v) ==> allowed_config_err(*chains, keys, v),
        // T7: one chain of the sizes the loader gives.
        r matches Ok(c) ==> (chains@.len() == 1 && keys@[0].parts_small() ==> c.mem_len() <= CFG_MEM),
        0 <= old(b).n() - final(b).n() <= c_build_config(chains.deep_view()),
        r is Ok ==> old(b).n() - final(b).n() == c_build_config(chains.deep_view()),
{
    let ghost cs = chains.deep_view();
    if chains.len() == 0 || chains.len() > MAX_CHAINS {
        return Err(keys);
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
            return Err(keys);
        }
        if cert_entries_len(&chains[i].der, Tracked(b)) > MAX_CERT_CHAIN {
            return Err(keys);
        }
        i += 1;
    }
    proof {
        assert(cs.take(i as int) =~= cs);
        lemma_c_build_config_parts(cs);
    }
    let seen = mark_schemes(chains, &keys, Tracked(b));
    assert(seen@ =~= uses_flags(chains.deep_view()));
    let tab = match build_table(&seen, Tracked(b)) {
        Some(t) => t,
        None => {
            return Err(keys);
        },
    };
    // the invariant is checked at the construction, so `wf` is proved of `chains` first
    assert forall|j: int| 0 <= j < chains.deep_view().len() implies chain_wf(#[trigger] chains.deep_view()[j])
        && chain_capped(chains.deep_view()[j].der) by {
        assert(chains.deep_view()[j] == chains@[j]@);
    }
    let (cm, sm, kb) = build_masks(chains, &keys, &tab, Tracked(b));
    let cert_msgs = build_cert_msgs(chains, Tracked(b));
    let ghost ch = chains@;
    let n = chains.len();
    let ghost dv = cs;
    proof {
        assert forall|j: int| 0 <= j < n implies #[trigger] keys@[j]@ == dv[j].key && keys@[j].wf() by {
            assert(dv[j] == ch[j]@);
            assert(key_wf(ch[j]@.key));
        }
    }
    let c = ServerConfig { cs: Ghost(dv), n, keys, tab, cm, sm, kb, cert_msgs };
    proof {
        if ch.len() == 1 && keys@[0].parts_small() {
            c.lemma_cfg_mem();
        }
    }
    Ok(c)
}

/// `keys` holds each chain's key at the chain's place.
pub open spec fn keys_match(chains: Seq<CertChain>, keys: [SigningKey; MAX_CHAINS]) -> bool {
    chains.len() <= MAX_CHAINS && forall|i: int| 0 <= i < chains.len() ==> #[trigger] keys@[i]@ == chains[i]@.key
}

/// No chain's key anywhere: what the keys are put into for `build_config`.
pub fn blank_keys() -> (r: [SigningKey; MAX_CHAINS])
    ensures
        keys_blank(r@, 0),
{
    [blank_key(), blank_key(), blank_key(), blank_key(), blank_key(), blank_key(), blank_key(), blank_key()]
}

/// The key of an entry no chain has: no buffer.
fn blank_key() -> (r: SigningKey)
    ensures
        r is EcdsaP256,
{
    SigningKey::EcdsaP256([0u8; 32])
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
fn one_masks(c: &CertChain, key: &SigningKey, tab: &SchemeTable, Tracked(b): Tracked<&mut Budget>) -> (r: (u64, u64, u64))
    requires
        old(b).n() >= c@.chain_schemes.len(),
        tab.wf(),
        c@.chain_schemes.len() >= 0,
        tab.d().contains(key_scheme(c@.key)),
        key@ == c@.key,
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
    let ks = key_scheme_of(key);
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

/// Every chain's masks, `ServerConfig`'s `cm`, `sm` and `kb` (boot time).
fn build_masks(chains: &Vec<CertChain>, keys: &[SigningKey; MAX_CHAINS], tab: &SchemeTable, Tracked(b): Tracked<&mut Budget>) -> (r: ([u64; MAX_CHAINS], [
    u64;
    MAX_CHAINS
], [u64; MAX_CHAINS]))
    requires
        old(b).n() >= s_sch(chains.deep_view()),
        tab.wf(),
        keys_match(chains@, *keys),
        forall|x: u16| #[trigger] tab.d().contains(x) <==> cfg_uses(chains.deep_view(), x),
        chains@.len() <= MAX_CHAINS,
    ensures
        forall|i: int| 0 <= i < chains@.len() ==> chain_masks_ok(tab.d(), #[trigger] chains.deep_view()[i], r.0@[i],
            r.1@[i], r.2@[i]),
        old(b).n() - final(b).n() == s_sch(chains.deep_view()),
{
    let ghost cs = chains.deep_view();
    let ghost b0 = b.n();
    let mut cm = [0u64; MAX_CHAINS];
    let mut sm = [0u64; MAX_CHAINS];
    let mut kb = [0u64; MAX_CHAINS];
    let mut i: usize = 0;
    while i < chains.len()
        invariant
            tab.wf(),
            keys_match(chains@, *keys),
            forall|x: u16| #[trigger] tab.d().contains(x) <==> cfg_uses(chains.deep_view(), x),
            i <= chains@.len() <= MAX_CHAINS,
            forall|q: int| 0 <= q < i ==> chain_masks_ok(tab.d(), #[trigger] chains.deep_view()[q], cm@[q], sm@[q],
                kb@[q]),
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
        let (c, m, k) = one_masks(&chains[i], &keys[i], tab, Tracked(b));
        cm[i] = c;
        sm[i] = m;
        kb[i] = k;
        i += 1;
    }
    proof { assert(cs.take(i as int) =~= cs); }
    (cm, sm, kb)
}

/// A chain's Certificate message, in a buffer of its length (boot time).
fn cert_msg_of(der: &Vec<Vec<u8>>, Tracked(b): Tracked<&mut Budget>) -> (r: Octets)
    requires
        old(b).n() >= c_ser_cert(der.deep_view()) + c_octets(spec_certificate_bytes(der.deep_view()).len()),
        cert_chain_ok(der.deep_view()),
    ensures
        r@ == spec_certificate_bytes(der.deep_view()),
        old(b).n() - final(b).n() == c_ser_cert(der.deep_view()) + c_octets(spec_certificate_bytes(der.deep_view()).len()),
{
    let mut m: Vec<u8> = Vec::new();
    serialize_certificate(der, &mut m, Tracked(b));
    assert(m@ =~= spec_certificate_bytes(der.deep_view()));
    Octets::of(m.as_slice(), Tracked(b))
}

/// Every chain's Certificate message (boot time).
fn build_cert_msgs(chains: &Vec<CertChain>, Tracked(b): Tracked<&mut Budget>) -> (r: [Octets; MAX_CHAINS])
    requires
        old(b).n() >= s_msgs(chains.deep_view()),
        chains@.len() <= MAX_CHAINS,
        forall|i: int| 0 <= i < chains@.len() ==> cert_chain_ok(#[trigger] chains@[i].der.deep_view()),
    ensures
        forall|i: int| 0 <= i < chains@.len() ==> #[trigger] r@[i]@ == spec_certificate_bytes(
            chains.deep_view()[i].der,
        ),
        msgs_blank(r@, chains@.len()),
        old(b).n() - final(b).n() == s_msgs(chains.deep_view()),
{
    let ghost cs = chains.deep_view();
    let ghost b0 = b.n();
    let mut out = [Octets::none(), Octets::none(), Octets::none(), Octets::none(), Octets::none(), Octets::none(),
        Octets::none(), Octets::none()];
    let mut i: usize = 0;
    while i < chains.len()
        invariant
            i <= chains@.len() <= MAX_CHAINS,
            forall|q: int| 0 <= q < chains@.len() ==> cert_chain_ok(#[trigger] chains@[q].der.deep_view()),
            forall|q: int| 0 <= q < i ==> #[trigger] out@[q]@ == spec_certificate_bytes(chains.deep_view()[q].der),
            msgs_blank(out@, i as nat),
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
        out[i] = cert_msg_of(&chains[i].der, Tracked(b));
        i += 1;
    }
    proof { assert(cs.take(i as int) =~= cs); }
    out
}

// ---- T7: the configuration's memory. Boot builds it and nothing changes it after.

/// The most octets a part of a loaded RSA key takes (`n` is at most 4096 bits, and `d` is held at `n`'s length).
pub const RSA_PART: usize = 512;

/// The most a loaded configuration holds, one chain (`lemma_cfg_mem`): the scheme index, the longest Certificate message
/// and the longest key's two parts.
pub const CFG_MEM: usize = 0x1_0000 + (MAX_CERT_CHAIN + 8) + 2 * RSA_PART;

impl SigningKey {
    /// The key's buffers, one term per part (no `..`).
    pub open spec fn heap_bytes(&self) -> nat {
        match self {
            SigningKey::EcdsaP256(_) => 0,
            SigningKey::Rsa(k) => {
                let RsaKey { n, d, ks } = *k;
                n.cap() + d.cap()
            },
        }
    }

    /// Every part within `RSA_PART` octets, as `rsa_arith` has it of a key the loader takes.
    pub open spec fn parts_small(&self) -> bool {
        self matches SigningKey::Rsa(k) ==> k.n@.len() <= RSA_PART && k.d@.len() <= RSA_PART
    }
}

/// No buffer in the keys from `n` on.
pub open spec fn keys_blank(s: Seq<SigningKey>, n: nat) -> bool {
    forall|i: int| n <= i < s.len() ==> #[trigger] s[i] is EcdsaP256
}

/// No octet in the messages from `n` on.
pub open spec fn msgs_blank(s: Seq<Octets>, n: nat) -> bool {
    forall|i: int| n <= i < s.len() ==> (#[trigger] s[i])@.len() == 0
}

/// The keys' buffers.
pub open spec fn keys_bytes(s: Seq<SigningKey>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        keys_bytes(s.drop_last()) + s.last().heap_bytes()
    }
}

/// The messages' buffers.
pub open spec fn msgs_bytes(s: Seq<Octets>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        msgs_bytes(s.drop_last()) + s.last().cap()
    }
}

/// Only the first key has buffers.
proof fn lemma_keys_bytes(s: Seq<SigningKey>)
    requires
        s.len() >= 1,
        keys_blank(s, 1),
    ensures
        keys_bytes(s) == s[0].heap_bytes(),
    decreases s.len(),
{
    if s.len() > 1 {
        assert(s.last() is EcdsaP256);
        assert forall|i: int| 1 <= i < s.drop_last().len() implies #[trigger] s.drop_last()[i] is EcdsaP256 by {
            assert(s[i] is EcdsaP256);
        }
        lemma_keys_bytes(s.drop_last());
    } else {
        assert(keys_bytes(s.drop_last()) == 0);
    }
}

/// Only the first message has octets.
proof fn lemma_msgs_bytes(s: Seq<Octets>)
    requires
        s.len() >= 1,
        msgs_blank(s, 1),
    ensures
        msgs_bytes(s) == s[0].cap(),
    decreases s.len(),
{
    if s.len() > 1 {
        assert(s.last()@.len() == 0);
        assert forall|i: int| 1 <= i < s.drop_last().len() implies (#[trigger] s.drop_last()[i])@.len() == 0 by {
            assert(s[i]@.len() == 0);
        }
        lemma_msgs_bytes(s.drop_last());
    } else {
        assert(msgs_bytes(s.drop_last()) == 0);
    }
}

impl ServerConfig {
    /// T7: the octets the configuration holds behind its pointers, a term per field that has one (no `..`): each buffer's
    /// capacity, which `Octets` proves is its length.
    pub closed spec fn mem_len(&self) -> nat {
        let ServerConfig { cs, n, keys, tab, cm, sm, kb, cert_msgs } = *self;
        let SchemeTable { d, idx } = tab;
        idx.cap() + keys_bytes(keys@) + msgs_bytes(cert_msgs@)
    }

    /// One chain with a key of `parts_small` takes at most `CFG_MEM`.
    proof fn lemma_cfg_mem(&self)
        requires
            self.wf(),
            self@.len() == 1,
            self.keys@[0].parts_small(),
        ensures
            self.mem_len() <= CFG_MEM,
    {
        assert(chain_wf(self@[0]) && chain_capped(self@[0].der));
        assert(self.cert_msgs@[0]@ == spec_certificate_bytes(self@[0].der));
        crate::flight_s::lemma_cert_capped(self@[0].der);
        lemma_keys_bytes(self.keys@);
        lemma_msgs_bytes(self.cert_msgs@);
    }
}

} // verus!
