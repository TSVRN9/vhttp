//! The server's certificate chains and signing keys (RFC 8446 §4.4.2.2).
//!
//! The key half of `ServerConfig::wf()` is established by the trusted PKCS#8 loader in the shell
//! (TRUSTED.md); the chain-size half is checked here by `build_config`.
use crate::codes::*;
use crate::server_msgs::*;
#[allow(unused_imports)] // spec-only under plain cargo
use crate::ch_machine::*;
#[allow(unused_imports)]
use byteq::live::{copy, marks, octets, room, zeros, Live};
#[cfg(verus_keep_ghost)]
use byteq::live::within;
use crypto::p256::*;
use byteq::wipe::wipe_prefix;
#[cfg(verus_keep_ghost)]
use byteq::wipe::wiped;
#[cfg(verus_keep_ghost)]
use byteq::wipe::lemma_wiped_rejects;
use crypto::rsa::*;
use vstd::prelude::*;

verus! {

/// Every secret octet is behind a pointer, in a buffer of its own that nothing grows: a key that is moved, or whose chain
/// is, moves pointers, and leaves no octet behind in the place it came from (docs/rca/2026-12-23-key-file-on-refusal.md).
/// So the P-256 scalar is a `Vec` too, of 32 octets by `key_wf`.
pub enum SigningKey {
    EcdsaP256(Vec<u8>),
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
    /// The secret octets held (a P-256 key's d, an RSA key's d, p and q): the work of zeroing them.
    pub open spec fn octets(&self) -> nat {
        match self {
            SigningKey::EcdsaP256(d) => d@.len(),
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

/// The chains are private to tls (design §5.2 rule 1): code outside the crate gets a `ServerConfig` only from
/// `ServerConfig::new`, whose `requires` asks for the tables `build_config` made of these very chains, and the type
/// invariant keeps `wf` on every value, so no verified caller can build one that skips the checks, and nobody can change one
/// after (TRUSTED.md's "the `chains` field is public" row ends here).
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

/// What a configuration holds beside its chains: `build_config`'s answer, made from borrowed chains (`serves`).
pub struct ConfigTables {
    pub(crate) tab: SchemeTable,
    pub(crate) cm: Vec<u64>,
    pub(crate) sm: Vec<u64>,
    pub(crate) kb: Vec<u64>,
    pub(crate) cert_msgs: Vec<Vec<u8>>,
}

impl ConfigTables {
    /// These are the tables of the chains `cs`, which every check passed: with them they make a `ServerConfig` (`new`).
    pub closed spec fn serves(&self, cs: Seq<SpecCertChain>) -> bool {
        &&& cs.len() >= 1
        &&& forall|i: int| 0 <= i < cs.len() ==> chain_wf(#[trigger] cs[i])
        &&& tables_ok(cs, self.tab, self.cm@, self.sm@, self.kb@, self.cert_msgs@)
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

/// The caps, the scheme table, and each chain's masks and Certificate message, of the chains `cs`.
spec fn tables_ok(cs: Seq<SpecCertChain>, tab: SchemeTable, cm: Seq<u64>, sm: Seq<u64>, kb: Seq<u64>, msgs: Seq<Vec<u8>>) -> bool {
    &&& cs.len() <= MAX_CHAINS
    &&& forall|i: int| 0 <= i < cs.len() ==> chain_capped(#[trigger] cs[i].der)
    &&& tab.wf()
    &&& forall|x: u16| #[trigger] tab.d@.contains(x) <==> cfg_uses(cs, x)
    &&& cm.len() == cs.len()
    &&& sm.len() == cs.len()
    &&& kb.len() == cs.len()
    &&& msgs.len() == cs.len()
    &&& forall|i: int| 0 <= i < cs.len() ==> chain_masks_ok(tab.d@, #[trigger] cs[i], cm[i], sm[i], kb[i])
    &&& forall|i: int| 0 <= i < cs.len() ==> #[trigger] msgs[i]@ == spec_certificate_bytes(cs[i].der)
}

impl ServerConfig {
    pub open spec fn wf(&self) -> bool {
        &&& self@.len() >= 1
        &&& forall|i: int| 0 <= i < self@.len() ==> chain_wf(#[trigger] self@[i])
        &&& self.caps_ok()
    }

    /// The caps and the scheme table (closed: callers outside config.rs use `lemma_caps`).
    pub closed spec fn caps_ok(&self) -> bool {
        tables_ok(self@, self.tab, self.cm@, self.sm@, self.kb@, self.cert_msgs@)
    }

    /// The configuration of the chains and their tables. It cannot fail, and of the chains only the `Vec`'s header
    /// moves: whoever may still refuse them keeps them, and the keys in them, until nothing can.
    pub fn new(chains: Vec<CertChain>, t: ConfigTables) -> (r: Self)
        requires
            t.serves(chains.deep_view()),
        ensures
            r@ == chains.deep_view(),
            r.wf(),
            // T7: one chain of the sizes the loader gives.
            chains@.len() == 1 && chains@[0].small() ==> r.mem_len() <= CFG_MEM,
    {
        let ConfigTables { tab, cm, sm, kb, cert_msgs } = t;
        let c = ServerConfig { chains, tab, cm, sm, kb, cert_msgs };
        proof {
            if c.chains@.len() == 1 && c.chains@[0].small() {
                c.lemma_cfg_mem();
            }
        }
        c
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

/// Every secret octet of the key is zero: a P-256 key's d, an RSA key's d, p and q.
pub open spec fn key_forgotten(k: SigningKey) -> bool {
    match k {
        SigningKey::EcdsaP256(d) => wiped(d@),
        SigningKey::Rsa(k) => wiped(k.0.d@) && wiped(k.0.p@) && wiped(k.0.q@),
    }
}

/// A key with one octet of its d left is refused.
pub proof fn lemma_key_forgotten_rejects(k: SigningKey, j: int)
    requires
        match k {
            SigningKey::EcdsaP256(d) => 0 <= j < d@.len() && d@[j] != 0,
            SigningKey::Rsa(k) => 0 <= j < k.0.d@.len() && k.0.d@[j] != 0,
        },
    ensures
        !key_forgotten(k),
{
    match k {
        SigningKey::EcdsaP256(d) => lemma_wiped_rejects(d@, j),
        SigningKey::Rsa(k) => lemma_wiped_rejects(k.0.d@, j),
    }
}

/// The key's secret octets zeroed where they lie (tr-43).
fn forget_key(k: &mut SigningKey)
    ensures
        key_forgotten(*final(k)),
{
    match k {
        SigningKey::EcdsaP256(d) => {
            let n = d.len();
            let _ = wipe_prefix(d, n);
        },
        SigningKey::Rsa(k) => {
            let n = k.0.d.len();
            let _ = wipe_prefix(&mut k.0.d, n);
            let n = k.0.p.len();
            let _ = wipe_prefix(&mut k.0.p, n);
            let n = k.0.q.len();
            let _ = wipe_prefix(&mut k.0.q, n);
        },
    }
}

impl ServerConfig {
    /// The end of the configuration: its chains back, every key in them zeroed (tr-43). It takes the value, as no
    /// `ServerConfig` with a zeroed key is `wf`, and its owner calls it when nothing borrows the configuration any more.
    pub fn into_forgotten(self) -> (r: Vec<CertChain>)
        ensures
            r@.len() == self@.len(),
            forall|i: int| 0 <= i < r@.len() ==> key_forgotten((#[trigger] r@[i]).key),
    {
        let ServerConfig { chains, tab: _, cm: _, sm: _, kb: _, cert_msgs: _ } = self;
        let mut chains = chains;
        let n = chains.len();
        let mut i: usize = 0;
        while i < n
            invariant
                i <= n,
                chains@.len() == n,
                forall|j: int| 0 <= j < i ==> key_forgotten((#[trigger] chains@[j]).key),
            decreases n - i,
        {
            forget_key(&mut chains[i].key);
            i += 1;
        }
        chains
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
/// `d` stays the caller's to wipe: only a key that is returned holds a copy, in a buffer of exactly its size.
pub fn p256_signing_key(d: &[u8; 32], Tracked(lv): Tracked<&mut Live>) -> (r: (Option<(SigningKey, [u8; 65])>, Ghost<nat>))
    ensures
        r.0 is Some <==> scalar_valid(d@),
        r.0 matches Some((k, q)) ==> k@ == SpecSigningKey::EcdsaP256(d@) && key_wf(k@)
            && spec_p256_public_key(d@) == Some(q@),
        r.1@ == (if r.0 is Some { c_p256_public_key() + 32 } else { 0 }),
        within(*old(lv), *final(lv), 32nat, 32nat),
{
    let (q, w) = p256_public_key(d);
    match q {
        None => (None, w),
        Some(q) => (Some((SigningKey::EcdsaP256(copy(d.as_slice(), Tracked(lv))), q)), Ghost(w@ + 32)),
    }
}

// =====================================================================================================================
// build_config's work (SH-COST, ruling SHL-R1: a Ghost<nat> return, one unit per loop iteration and per octet put; the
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
    s_check(cfg) + 0x3_0000 + n_schemes(cfg) + 2 * s_sch(cfg) + s_msgs(cfg)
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

/// What `build_cert_msgs` asks for a chain: its place in the list, and three buffers of a whole Certificate message.
pub const MSG_ASK: usize = 3 * MAX_CERT_CHAIN + 36;

/// What `build_config` asks of the allocator, in bytes: two tables of 65,536 entries, the schemes, and for each of at most
/// `MAX_CHAINS` chains its masks and its message.
pub const CFG_ASK: usize = 0x2_0000 + 2 * MAX_SCHEMES + MAX_CHAINS * (24 + MSG_ASK);

/// The sizes `build_config` counts, which `cfg_sizes_ok` asks the compiler for.
pub open spec fn cfg_sized() -> bool {
    &&& vstd::layout::size_of::<u16>() <= 2
    &&& vstd::layout::size_of::<u64>() <= 8
    &&& vstd::layout::size_of::<u8>() <= 1
    &&& vstd::layout::size_of::<Vec<u8>>() <= 24
    &&& vstd::layout::size_of::<CertChain>() <= CHAIN_BYTES
}

pub fn cfg_sizes_ok() -> (r: bool)
    ensures
        r ==> cfg_sized(),
{
    core::mem::size_of::<u16>() <= 2 && core::mem::size_of::<u64>() <= 8 && core::mem::size_of::<u8>() <= 1 && core::mem::size_of::<
        Vec<u8>,
    >() <= 24 && core::mem::size_of::<CertChain>() <= CHAIN_BYTES
}

/// Every chain's chain-signature schemes as a flag per SignatureScheme (boot time: O(2^16 + total)).
fn mark_schemes(chains: &Vec<CertChain>, Tracked(lv): Tracked<&mut Live>) -> (r: (Vec<bool>, Ghost<nat>))
    ensures
        r.0@.len() == 0x1_0000,
        forall|x: u16| #[trigger] r.0@[x as int] == cfg_uses(chains.deep_view(), x),
        r.1@ == 0x1_0000 + s_sch(chains.deep_view()),
        within(*old(lv), *final(lv), 0x1_0000nat, 0x1_0000nat),
{
    let ghost cs = chains.deep_view();
    let mut seen: Vec<bool> = marks(0x1_0000, Tracked(lv));
    let ghost mut work: nat = 0x1_0000;
    let mut i: usize = 0;
    while i < chains.len()
        invariant
            i <= chains@.len(),
            cs == chains.deep_view(),
            seen@.len() == 0x1_0000,
            forall|x: u16| #[trigger] seen@[x as int] == cfg_uses(cs.take(i as int), x),
            work == 0x1_0000 + s_sch(cs.take(i as int)),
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
                work == 0x1_0000 + s_sch(cs.take(i as int)) + j,
            decreases c.chain_schemes@.len() - j,
        {
            let x = c.chain_schemes[j];
            seen.set(x as usize, true);
            proof {
                work = work + 1;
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
            lemma_take_last(cs, i as int);
            work = work + 1;
        }
        i += 1;
    }
    assert(cs.take(i as int) =~= cs);
    (seen, Ghost(work))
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
fn build_table(seen: &Vec<bool>, Tracked(lv): Tracked<&mut Live>) -> (r: (Option<SchemeTable>, Ghost<nat>))
    requires
        cfg_sized(),
        seen@.len() == 0x1_0000,
    ensures
        r.0 is Some <==> n_set(seen@, 0x1_0000) <= MAX_SCHEMES,
        r.0 matches Some(t) ==> t.wf() && forall|x: u16| #[trigger] t.d@.contains(x) <==> seen@[x as int],
        r.1@ <= 0x2_0000 + n_set(seen@, 0x1_0000),
        r.0 is Some ==> r.1@ == 0x2_0000 + n_set(seen@, 0x1_0000),
        within(*old(lv), *final(lv), 0x1_0000 + 2 * MAX_SCHEMES, 0x1_0000 + 2 * MAX_SCHEMES),
{
    let ghost mut work: nat = 0;
    let mut d: Vec<u16> = room(MAX_SCHEMES, Ghost(2), Tracked(lv));
    let mut x: usize = 0;
    while x < 0x1_0000
        invariant
            within(*old(lv), *lv, 2 * MAX_SCHEMES, 2 * MAX_SCHEMES),
            work == x,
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
                return (None, Ghost(work));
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
        proof { work = work + 1; }
    }
    let mut idx: Vec<u8> = zeros(0x1_0000, Tracked(lv));
    proof { work = work + 0x1_0000; }
    let mut k: usize = 0;
    while k < d.len()
        invariant
            work == 0x2_0000 + k,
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
        proof {
            lemma_idx_sorted(d@, k as int);
        }
        idx.set(d[k] as usize, (k + 1) as u8);
        proof {
            work = work + 1;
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
    (Some(SchemeTable { d, idx }), Ghost(work))
}

/// Checks every chain's size (`cert_chain_fits`, the `serialize_certificate` precondition, and `MAX_CERT_CHAIN`), the
/// number of chains and of schemes, and builds the scheme table; the keys arrive well formed from the trusted loader.
/// The chains hold the signing keys, so they are borrowed: `ServerConfig::new` takes them once nothing can refuse them.
pub fn build_config(chains: &Vec<CertChain>, Tracked(lv): Tracked<&mut Live>) -> (r: (Option<ConfigTables>, Ghost<nat>))
    requires
        cfg_sized(),
        forall|i: int| 0 <= i < chains@.len() ==> key_wf(#[trigger] chains@[i].key@),
    ensures
        r.0 is Some <==> (1 <= chains@.len() <= MAX_CHAINS && (forall|i: int|
            0 <= i < chains@.len() ==> cert_chain_ok(#[trigger] chains@[i].der.deep_view()) && chain_capped(
                chains@[i].der.deep_view(),
            )) && n_schemes(chains.deep_view()) <= MAX_SCHEMES),
        r.0 matches Some(t) ==> t.serves(chains.deep_view()),
        r.1@ <= c_build_config(chains.deep_view()),
        r.0 is Some ==> r.1@ == c_build_config(chains.deep_view()),
        within(*old(lv), *final(lv), CFG_ASK as nat, CFG_ASK as nat),
{
    let ghost cs = chains.deep_view();
    if chains.len() == 0 || chains.len() > MAX_CHAINS {
        return (None, Ghost(0));
    }
    let ghost mut work: nat = 0;
    let mut i: usize = 0;
    while i < chains.len()
        invariant
            *lv == *old(lv),
            i <= chains@.len(),
            cs == chains.deep_view(),
            forall|j: int| 0 <= j < i ==> cert_chain_ok(#[trigger] chains@[j].der.deep_view()) && chain_capped(
                chains@[j].der.deep_view(),
            ),
            work == s_check(cs.take(i as int)),
            s_check(cs.take(i as int)) <= s_check(cs),
        decreases chains@.len() - i,
    {
        proof {
            lemma_take_last(cs, i as int);
            lemma_s_check_mono(cs, i as int + 1);
            assert(cs[i as int].der == chains@[i as int].der.deep_view());
        }
        let (fits, Ghost(w1)) = cert_chain_fits(&chains[i].der);
        if !fits {
            return (None, Ghost(work + w1));
        }
        let (el, Ghost(w2)) = cert_entries_len(&chains[i].der);
        if el > MAX_CERT_CHAIN {
            return (None, Ghost(work + w1 + w2));
        }
        proof { work = work + 1 + w1 + w2; }
        i += 1;
    }
    proof {
        assert(cs.take(i as int) =~= cs);
        lemma_c_build_config_parts(cs);
    }
    let (seen, Ghost(w3)) = mark_schemes(chains, Tracked(lv));
    assert(seen@ =~= uses_flags(chains.deep_view()));
    let (tab, Ghost(w4)) = build_table(&seen, Tracked(lv));
    let tab = match tab {
        Some(t) => t,
        None => return (None, Ghost(work + w3 + w4)),
    };
    assert forall|j: int| 0 <= j < chains.deep_view().len() implies chain_wf(#[trigger] chains.deep_view()[j])
        && chain_capped(chains.deep_view()[j].der) by {
        assert(chains.deep_view()[j] == chains@[j]@);
    }
    proof {
        assert(MSG_ASK * chains@.len() <= MSG_ASK * MAX_CHAINS) by (nonlinear_arith)
            requires
                chains@.len() <= MAX_CHAINS,
        ;
    }
    let (cm, sm, kb, Ghost(w5)) = build_masks(chains, &tab, Tracked(lv));
    let (cert_msgs, Ghost(w6)) = build_cert_msgs(chains, Tracked(lv));
    (Some(ConfigTables { tab, cm, sm, kb, cert_msgs }), Ghost(work + w3 + w4 + w5 + w6))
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

/// `c_build_config` covers each failing exit: the table's work is at most `0x2_0000 + n_schemes`, and every part is
/// nonnegative.
proof fn lemma_c_build_config_parts(cs: Seq<SpecCertChain>)
    ensures
        s_check(cs) + 0x1_0000 + s_sch(cs) + 0x2_0000 + n_schemes(cs) <= c_build_config(cs),
{
}

/// One chain's masks (boot time: O(its chain schemes)).
fn one_masks(c: &CertChain, tab: &SchemeTable) -> (r: (u64, u64, u64, Ghost<nat>))
    requires
        tab.wf(),
        c@.chain_schemes.len() >= 0,
        tab.d().contains(key_scheme(c@.key)),
    ensures
        chain_masks_ok(tab.d(), c@, r.0, r.1, r.2),
        r.3@ == c@.chain_schemes.len(),
{
    let ghost mut work: nat = 0;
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
            work == k,
            forall|j: nat| j < 64 ==> #[trigger] bit(cm, j) == (j < d.len() && l.take(k as int).contains(d[j as int])),
            forall|j: nat| j < 64 ==> #[trigger] bit(sm, j) == (j < d.len() && l.take(k as int).contains(d[j as int])
                && crate::negotiate::is_sha1(d[j as int])),
        decreases l.len() - k,
    {
        let x = c.chain_schemes[k];
        let ghost cm0 = cm;
        let ghost sm0 = sm;
        proof { work = work + 1; }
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
    (cm, sm, kb, Ghost(work))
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
fn build_masks(chains: &Vec<CertChain>, tab: &SchemeTable, Tracked(lv): Tracked<&mut Live>) -> (r: (Vec<u64>, Vec<u64>, Vec<u64>, Ghost<nat>))
    requires
        cfg_sized(),
        tab.wf(),
        forall|x: u16| #[trigger] tab.d().contains(x) <==> cfg_uses(chains.deep_view(), x),
    ensures
        r.0@.len() == chains@.len(),
        r.1@.len() == chains@.len(),
        r.2@.len() == chains@.len(),
        forall|i: int| 0 <= i < chains@.len() ==> chain_masks_ok(tab.d(), #[trigger] chains.deep_view()[i], r.0@[i],
            r.1@[i], r.2@[i]),
        r.3@ == s_sch(chains.deep_view()),
        within(*old(lv), *final(lv), 24 * chains@.len(), 24 * chains@.len()),
{
    let ghost cs = chains.deep_view();
    let ghost mut work: nat = 0;
    let mut cm: Vec<u64> = room(chains.len(), Ghost(8), Tracked(lv));
    let mut sm: Vec<u64> = room(chains.len(), Ghost(8), Tracked(lv));
    let mut kb: Vec<u64> = room(chains.len(), Ghost(8), Tracked(lv));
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
            cs == chains.deep_view(),
            work == s_sch(cs.take(i as int)),
        decreases chains@.len() - i,
    {
        assert(chains.deep_view()[i as int] == chains@[i as int]@);
        assert(cfg_uses(chains.deep_view(), key_scheme(chains.deep_view()[i as int].key)));
        let (a, b, k, Ghost(w)) = one_masks(&chains[i], tab);
        cm.push(a);
        sm.push(b);
        kb.push(k);
        proof {
            lemma_take_last(cs, i as int);
            work = work + 1 + w;
        }
        i += 1;
    }
    proof { assert(cs.take(i as int) =~= cs); }
    (cm, sm, kb, Ghost(work))
}

/// Every chain's Certificate message (boot time).
fn build_cert_msgs(chains: &Vec<CertChain>, Tracked(lv): Tracked<&mut Live>) -> (r: (Vec<Vec<u8>>, Ghost<nat>))
    requires
        cfg_sized(),
        forall|i: int| 0 <= i < chains@.len() ==> chain_capped(#[trigger] chains@[i].der.deep_view()),
        forall|i: int| 0 <= i < chains@.len() ==> cert_chain_ok(#[trigger] chains@[i].der.deep_view()),
    ensures
        r.0@.len() == chains@.len(),
        forall|i: int| 0 <= i < chains@.len() ==> #[trigger] r.0@[i]@ == spec_certificate_bytes(
            chains.deep_view()[i].der,
        ),
        r.1@ == s_msgs(chains.deep_view()),
        within(*old(lv), *final(lv), MSG_ASK * chains@.len(), MSG_ASK * chains@.len()),
{
    let ghost cs = chains.deep_view();
    let ghost mut work: nat = 0;
    let mut out: Vec<Vec<u8>> = room(chains.len(), Ghost(24), Tracked(lv));
    let mut i: usize = 0;
    while i < chains.len()
        invariant
            within(*old(lv), *lv, 24 * chains@.len() + (MSG_ASK - 24) * i, 24 * chains@.len() + (MSG_ASK - 24) * i),
            forall|q: int| 0 <= q < chains@.len() ==> chain_capped(#[trigger] chains@[q].der.deep_view()),
            i <= chains@.len(),
            forall|q: int| 0 <= q < chains@.len() ==> cert_chain_ok(#[trigger] chains@[q].der.deep_view()),
            out@.len() == i,
            forall|q: int| 0 <= q < i ==> #[trigger] out@[q]@ == spec_certificate_bytes(chains.deep_view()[q].der),
            cs == chains.deep_view(),
            work == s_msgs(cs.take(i as int)),
        decreases chains@.len() - i,
    {
        assert(chains.deep_view()[i as int] == chains@[i as int]@);
        let mut m: Vec<u8> = octets(MAX_CERT_CHAIN + 8, Tracked(lv));
        let Ghost(w) = serialize_certificate(&chains[i].der, &mut m, Tracked(lv));
        assert(m@ =~= spec_certificate_bytes(chains.deep_view()[i as int].der));
        out.push(m);
        proof {
            lemma_take_last(cs, i as int);
            work = work + 1 + w;
            assert((MSG_ASK - 24) * (i + 1) == (MSG_ASK - 24) * i + (MSG_ASK - 24)) by (nonlinear_arith);
        }
        i += 1;
    }
    proof {
        assert(cs.take(i as int) =~= cs);
        assert(24 * chains@.len() + (MSG_ASK - 24) * chains@.len() == MSG_ASK * chains@.len()) by (nonlinear_arith);
    }
    (out, Ghost(work))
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
            SigningKey::EcdsaP256(d) => grown(d@.len(), 1),
            SigningKey::Rsa(k) => {
                let RsaPrivateKey { n, e, d, p, q } = k.0;
                grown(n@.len(), 1) + grown(e@.len(), 1) + grown(d@.len(), 1) + grown(p@.len(), 1) + grown(q@.len(), 1)
            },
        }
    }

    /// Every part within `RSA_PART` octets, as `rsa_arith` has it of an RSA key the loader takes, and `scalar_valid` of a
    /// P-256 key.
    pub open spec fn parts_small(&self) -> bool {
        match self {
            SigningKey::EcdsaP256(d) => d@.len() <= RSA_PART,
            SigningKey::Rsa(k) => {
                &&& k.0.n@.len() <= RSA_PART
                &&& k.0.e@.len() <= RSA_PART
                &&& k.0.d@.len() <= RSA_PART
                &&& k.0.p@.len() <= RSA_PART
                &&& k.0.q@.len() <= RSA_PART
            },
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
        let ServerConfig { chains, tab, cm, sm, kb, cert_msgs } = *self;
        let SchemeTable { d, idx } = tab;
        // the schemes and each message at the room `build_table` and `build_cert_msgs` make them with, whatever their length
        grown(chains@.len(), CHAIN_BYTES as nat) + chains_bytes(chains@) + 2 * MAX_SCHEMES as nat + grown(idx@.len(), 1)
            + grown(cm@.len(), 8) + grown(sm@.len(), 8) + grown(kb@.len(), 8) + grown(cert_msgs@.len(), VEC_BYTES as nat)
            + cert_msgs@.len() * (MAX_CERT_CHAIN + 8) as nat
    }

    /// One chain of `small` parts takes at most `CFG_MEM`.
    proof fn lemma_cfg_mem(&self)
        requires
            self.wf(),
            self.chains@.len() == 1,
            self.chains@[0].small(),
        ensures
            self.mem_len() <= CFG_MEM,
    {
        let ch = self.chains@;
        let ms = self.cert_msgs@;
        assert(self@[0] == ch[0]@);
        assert(chain_wf(self@[0]) && chain_capped(self@[0].der));
        assert(ms[0]@ == spec_certificate_bytes(self@[0].der));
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
