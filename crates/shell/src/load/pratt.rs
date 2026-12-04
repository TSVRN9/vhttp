//! The RSA key certificate (design §9.2, tr-34): the operator's proof that an RSA key meets `rsa_key_wf`, checked here.
//! Primality is by Pratt certificates (Pratt 1975, on Lucas 1876), the shape 5d used for P-256's primes: each node
//! gives a prime q, a witness a and the factorization of q - 1, every factor either 2 or the prime of an earlier node.
//! `lemma_nodes_prime` carries a checked list to `is_prime` through crypto's `lemma_lucas`.
//!
//! ```text
//! RsaKeyCertificate ::= SEQUENCE {
//!     kp     INTEGER,             -- (e d - 1) / (p - 1)
//!     kq     INTEGER,             -- (e d - 1) / (q - 1)
//!     nodes  SEQUENCE OF Node }
//! Node   ::= SEQUENCE { prime INTEGER, witness INTEGER, factors SEQUENCE OF Factor }
//! Factor ::= SEQUENCE { prime INTEGER, exponent INTEGER, cofactor INTEGER }   -- cofactor = (q - 1) / prime
//! ```
//! DER (X.690), in the key file as a PEM block labelled `RSA KEY CERTIFICATE` (tools/rsa-keygen.py writes it).
use crate::load::big::*;
use crate::load::der::*;
#[allow(unused_imports)]
use crypto::bytes::*;
#[cfg(verus_keep_ghost)]  // spec fns and lemmas: erased in a plain build
use crypto::p256_group::nt::*;
#[allow(unused_imports)]
use crypto::rsa::*;
#[allow(unused_imports)]
use vstd::arithmetic::div_mod::*;
#[allow(unused_imports)]
use vstd::arithmetic::mul::*;
#[allow(unused_imports)]
use vstd::arithmetic::power::*;
use vstd::prelude::*;

verus! {

// =====================================================================================================================
// The certificate's fields and their DER
// =====================================================================================================================

pub struct SpecFactor {
    pub r: Seq<u8>,
    pub e: nat,
    pub c: Seq<u8>,
}

pub struct SpecNode {
    pub q: Seq<u8>,
    pub a: Seq<u8>,
    pub fs: Seq<SpecFactor>,
}

pub struct SpecKeyCert {
    pub kp: Seq<u8>,
    pub kq: Seq<u8>,
    pub nodes: Seq<SpecNode>,
}

pub struct Factor {
    pub r: Vec<u8>,
    pub e: u16,
    pub c: Vec<u8>,
}

pub struct Node {
    pub q: Vec<u8>,
    pub a: Vec<u8>,
    pub fs: Vec<Factor>,
}

pub struct KeyCert {
    pub kp: Vec<u8>,
    pub kq: Vec<u8>,
    pub nodes: Vec<Node>,
}

impl View for Factor {
    type V = SpecFactor;

    open spec fn view(&self) -> SpecFactor {
        SpecFactor { r: self.r@, e: self.e as nat, c: self.c@ }
    }
}

impl View for Node {
    type V = SpecNode;

    open spec fn view(&self) -> SpecNode {
        SpecNode { q: self.q@, a: self.a@, fs: self.fs@.map_values(|f: Factor| f@) }
    }
}

impl View for KeyCert {
    type V = SpecKeyCert;

    open spec fn view(&self) -> SpecKeyCert {
        SpecKeyCert { kp: self.kp@, kq: self.kq@, nodes: self.nodes@.map_values(|n: Node| n@) }
    }
}

/// An INTEGER at `b[i..]`: its magnitude and the position after it.
pub open spec fn spec_int(b: Seq<u8>, i: int) -> Option<(Seq<u8>, int)> {
    match spec_expect(b, i, 0x02) {
        Some((s, e)) => match spec_uint(b, s, e) {
            Some(m) => Some((b.subrange(m, e), e)),
            None => None,
        },
        None => None,
    }
}

/// A Factor at `b[i..]`, and the position after it. The exponent's magnitude is at most two octets.
#[verifier::opaque]
pub open spec fn spec_factor(b: Seq<u8>, i: int) -> Option<(SpecFactor, int)> {
    match spec_expect(b, i, 0x30) {
        None => None,
        Some((s, e)) => match spec_int(b, s) {
            None => None,
            Some((r, p1)) => match spec_int(b, p1) {
                None => None,
                Some((x, p2)) => match spec_int(b, p2) {
                    None => None,
                    Some((c, p3)) => if p3 == e && x.len() <= 2 {
                        Some((SpecFactor { r, e: os2ip(x), c }, e))
                    } else {
                        None
                    },
                },
            },
        },
    }
}

/// The Factors filling `b[i..end]`.
pub open spec fn spec_factors(b: Seq<u8>, i: int, end: int) -> Option<Seq<SpecFactor>>
    decreases end - i,
{
    if i >= end {
        if i == end {
            Some(Seq::empty())
        } else {
            None
        }
    } else {
        match spec_factor(b, i) {
            None => None,
            Some((f, j)) => if i < j <= end {
                match spec_factors(b, j, end) {
                    None => None,
                    Some(rest) => Some(seq![f] + rest),
                }
            } else {
                None
            },
        }
    }
}

/// A Node at `b[i..]`, and the position after it.
#[verifier::opaque]
pub open spec fn spec_node(b: Seq<u8>, i: int) -> Option<(SpecNode, int)> {
    match spec_expect(b, i, 0x30) {
        None => None,
        Some((s, e)) => match spec_int(b, s) {
            None => None,
            Some((q, p1)) => match spec_int(b, p1) {
                None => None,
                Some((a, p2)) => match spec_expect(b, p2, 0x30) {
                    None => None,
                    Some((fs_s, fs_e)) => if fs_e == e {
                        match spec_factors(b, fs_s, fs_e) {
                            None => None,
                            Some(fs) => Some((SpecNode { q, a, fs }, e)),
                        }
                    } else {
                        None
                    },
                },
            },
        },
    }
}

/// The Nodes filling `b[i..end]`.
pub open spec fn spec_nodes(b: Seq<u8>, i: int, end: int) -> Option<Seq<SpecNode>>
    decreases end - i,
{
    if i >= end {
        if i == end {
            Some(Seq::empty())
        } else {
            None
        }
    } else {
        match spec_node(b, i) {
            None => None,
            Some((n, j)) => if i < j <= end {
                match spec_nodes(b, j, end) {
                    None => None,
                    Some(rest) => Some(seq![n] + rest),
                }
            } else {
                None
            },
        }
    }
}

/// The RsaKeyCertificate that is all of `b`.
pub open spec fn spec_key_cert(b: Seq<u8>) -> Option<SpecKeyCert> {
    match spec_expect(b, 0, 0x30) {
        None => None,
        Some((s, e)) => if e != b.len() {
            None
        } else {
            match spec_int(b, s) {
                None => None,
                Some((kp, p1)) => match spec_int(b, p1) {
                    None => None,
                    Some((kq, p2)) => match spec_expect(b, p2, 0x30) {
                        None => None,
                        Some((ns, ne)) => if ne == e {
                            match spec_nodes(b, ns, ne) {
                                None => None,
                                Some(nodes) => Some(SpecKeyCert { kp, kq, nodes }),
                            }
                        } else {
                            None
                        },
                    },
                },
            }
        },
    }
}

fn int_at(b: &[u8], i: usize) -> (r: Option<(Vec<u8>, usize)>)
    ensures
        match r {
            None => spec_int(b@, i as int) is None,
            Some((m, j)) => spec_int(b@, i as int) == Some((m@, j as int)),
        },
{
    match expect(b, i, 0x02) {
        None => None,
        Some((s, e)) => match uint(b, s, e) {
            None => None,
            Some(m) => {
                let mut v: Vec<u8> = Vec::with_capacity(e - m);
                let mut k = m;
                while k < e
                    invariant
                        m <= k <= e <= b@.len(),
                        v@ == b@.subrange(m as int, k as int),
                    decreases e - k,
                {
                    v.push(b[k]);
                    proof {
                        assert(v@ =~= b@.subrange(m as int, k + 1));
                    }
                    k += 1;
                }
                Some((v, e))
            },
        },
    }
}

fn factor_at(b: &[u8], i: usize) -> (r: Option<(Factor, usize)>)
    ensures
        match r {
            None => spec_factor(b@, i as int) is None,
            Some((f, j)) => spec_factor(b@, i as int) == Some((f@, j as int)),
        },
{
    reveal(spec_factor);
    let (s, e) = match expect(b, i, 0x30) {
        None => return None,
        Some(x) => x,
    };
    let (r, p1) = match int_at(b, s) {
        None => return None,
        Some(x) => x,
    };
    let (x, p2) = match int_at(b, p1) {
        None => return None,
        Some(x) => x,
    };
    let (c, p3) = match int_at(b, p2) {
        None => return None,
        Some(x) => x,
    };
    if p3 != e || x.len() > 2 {
        return None;
    }
    let ev: u16 = if x.len() == 0 {
        0
    } else if x.len() == 1 {
        x[0] as u16
    } else {
        x[0] as u16 * 256 + x[1] as u16
    };
    proof {
        lemma_os2ip_small(0);
        if x@.len() == 1 {
            assert(x@ =~= seq![x@[0]]);
            lemma_os2ip_small(x@[0]);
        } else if x@.len() == 2 {
            assert(x@.drop_last() =~= seq![x@[0]]);
            lemma_os2ip_small(x@[0]);
        } else {
            assert(x@ =~= Seq::<u8>::empty());
        }
    }
    Some((Factor { r, e: ev, c }, e))
}

proof fn lemma_factors_step(b: Seq<u8>, i: int, k: int, j: int, end: int, v0: Seq<SpecFactor>, x: SpecFactor)
    requires
        spec_factors(b, i, end) == match spec_factors(b, k, end) {
            None => None,
            Some(rest) => Some(v0 + rest),
        },
        spec_factor(b, k) == Some((x, j)),
        k < j <= end,
    ensures
        spec_factors(b, i, end) == match spec_factors(b, j, end) {
            None => None,
            Some(rest) => Some(v0.push(x) + rest),
        },
{
    match spec_factors(b, j, end) {
        None => {},
        Some(rest) => {
            assert(v0 + (seq![x] + rest) =~= v0.push(x) + rest);
        },
    }
}

fn factors_at(b: &[u8], i: usize, end: usize) -> (r: Option<Vec<Factor>>)
    requires
        i <= end <= b@.len(),
    ensures
        match r {
            None => spec_factors(b@, i as int, end as int) is None,
            Some(v) => spec_factors(b@, i as int, end as int) == Some(v@.map_values(|f: Factor| f@)),
        },
{
    let mut v: Vec<Factor> = Vec::with_capacity((end - i) / 2);
    let mut k = i;
    while k < end
        invariant
            i <= k <= end <= b@.len(),
            spec_factors(b@, i as int, end as int) == match spec_factors(b@, k as int, end as int) {
                None => None,
                Some(rest) => Some(v@.map_values(|f: Factor| f@) + rest),
            },
        decreases end - k,
    {
        match factor_at(b, k) {
            None => return None,
            Some((f, j)) => {
                if j <= k || j > end {
                    return None;
                }
                let ghost v0 = v@;
                proof {
                    lemma_factors_step(b@, i as int, k as int, j as int, end as int, v0.map_values(|f: Factor| f@), f@);
                }
                v.push(f);
                proof {
                    assert(v@.map_values(|f: Factor| f@) =~= v0.map_values(|f: Factor| f@).push(f@));
                }
                k = j;
            },
        }
    }
    proof {
        assert(v@.map_values(|f: Factor| f@) + Seq::<SpecFactor>::empty() =~= v@.map_values(|f: Factor| f@));
    }
    Some(v)
}

fn node_at(b: &[u8], i: usize) -> (r: Option<(Node, usize)>)
    ensures
        match r {
            None => spec_node(b@, i as int) is None,
            Some((n, j)) => spec_node(b@, i as int) == Some((n@, j as int)),
        },
{
    reveal(spec_node);
    let (s, e) = match expect(b, i, 0x30) {
        None => return None,
        Some(x) => x,
    };
    let (q, p1) = match int_at(b, s) {
        None => return None,
        Some(x) => x,
    };
    let (a, p2) = match int_at(b, p1) {
        None => return None,
        Some(x) => x,
    };
    let (fs_s, fs_e) = match expect(b, p2, 0x30) {
        None => return None,
        Some(x) => x,
    };
    if fs_e != e {
        return None;
    }
    match factors_at(b, fs_s, fs_e) {
        None => None,
        Some(fs) => Some((Node { q, a, fs }, e)),
    }
}

proof fn lemma_nodes_step(b: Seq<u8>, i: int, k: int, j: int, end: int, v0: Seq<SpecNode>, x: SpecNode)
    requires
        spec_nodes(b, i, end) == match spec_nodes(b, k, end) {
            None => None,
            Some(rest) => Some(v0 + rest),
        },
        spec_node(b, k) == Some((x, j)),
        k < j <= end,
    ensures
        spec_nodes(b, i, end) == match spec_nodes(b, j, end) {
            None => None,
            Some(rest) => Some(v0.push(x) + rest),
        },
{
    match spec_nodes(b, j, end) {
        None => {},
        Some(rest) => {
            assert(v0 + (seq![x] + rest) =~= v0.push(x) + rest);
        },
    }
}

fn nodes_at(b: &[u8], i: usize, end: usize) -> (r: Option<Vec<Node>>)
    requires
        i <= end <= b@.len(),
    ensures
        match r {
            None => spec_nodes(b@, i as int, end as int) is None,
            Some(v) => spec_nodes(b@, i as int, end as int) == Some(v@.map_values(|n: Node| n@)),
        },
{
    let mut v: Vec<Node> = Vec::with_capacity((end - i) / 2);
    let mut k = i;
    while k < end
        invariant
            i <= k <= end <= b@.len(),
            spec_nodes(b@, i as int, end as int) == match spec_nodes(b@, k as int, end as int) {
                None => None,
                Some(rest) => Some(v@.map_values(|n: Node| n@) + rest),
            },
        decreases end - k,
    {
        match node_at(b, k) {
            None => return None,
            Some((n, j)) => {
                if j <= k || j > end {
                    return None;
                }
                let ghost v0 = v@;
                proof {
                    lemma_nodes_step(b@, i as int, k as int, j as int, end as int, v0.map_values(|n: Node| n@), n@);
                }
                v.push(n);
                proof {
                    assert(v@.map_values(|n: Node| n@) =~= v0.map_values(|n: Node| n@).push(n@));
                }
                k = j;
            },
        }
    }
    proof {
        assert(v@.map_values(|n: Node| n@) + Seq::<SpecNode>::empty() =~= v@.map_values(|n: Node| n@));
    }
    Some(v)
}

/// The RsaKeyCertificate that is all of `b` (`spec_key_cert`).
pub fn key_cert(b: &[u8]) -> (r: Option<KeyCert>)
    ensures
        match r {
            None => spec_key_cert(b@) is None,
            Some(c) => spec_key_cert(b@) == Some(c@),
        },
{
    let (s, e) = match expect(b, 0, 0x30) {
        None => return None,
        Some(x) => x,
    };
    if e != b.len() {
        return None;
    }
    let (kp, p1) = match int_at(b, s) {
        None => return None,
        Some(x) => x,
    };
    let (kq, p2) = match int_at(b, p1) {
        None => return None,
        Some(x) => x,
    };
    let (ns, ne) = match expect(b, p2, 0x30) {
        None => return None,
        Some(x) => x,
    };
    if ne != e {
        return None;
    }
    match nodes_at(b, ns, ne) {
        None => None,
        Some(nodes) => Some(KeyCert { kp, kq, nodes }),
    }
}


// =====================================================================================================================
// The check: every node a Lucas certificate whose factors are 2 or earlier nodes' primes
// =====================================================================================================================

/// The factor list as `lucas_ok` reads it.
pub open spec fn fs_nat(fs: Seq<SpecFactor>) -> Seq<(nat, nat)> {
    fs.map_values(|f: SpecFactor| (os2ip(f.r), f.e))
}

/// `x` is the prime of one of `prev`'s nodes.
pub open spec fn listed(prev: Seq<SpecNode>, x: nat) -> bool {
    exists|j: int| 0 <= j < prev.len() && os2ip(#[trigger] prev[j].q) == x
}

/// One factor of node (q, a): r > 1 with cofactor c = (q - 1) / r, a^c != 1 mod q (Lucas), r = 2 or an earlier node's
/// prime, and the octet lengths the arithmetic needs (a minimal encoding of r, c < q meets them).
pub open spec fn factor_ok(q: Seq<u8>, a: Seq<u8>, prev: Seq<SpecNode>, f: SpecFactor) -> bool {
    &&& factor_cheap(q, prev, f)
    &&& pow(os2ip(a) as int, os2ip(f.c)) % (os2ip(q) as int) != 1
}

/// `factor_ok` without the modular power.
pub open spec fn factor_cheap(q: Seq<u8>, prev: Seq<SpecNode>, f: SpecFactor) -> bool {
    &&& 1 <= f.e <= 4096
    &&& f.r.len() <= q.len()
    &&& f.c.len() <= q.len()
    &&& os2ip(f.r) > 1
    &&& os2ip(f.c) * os2ip(f.r) == os2ip(q) - 1
    &&& (os2ip(f.r) == 2 || listed(prev, os2ip(f.r)))
}

/// A node's Lucas certificate (`crypto::p256_group::nt::lucas_ok`) with factors proved prime by `prev`: q odd, above 2
/// and at most 4096 bits (crypto's modular power), a^(q - 1) = 1 mod q, and q - 1 the product of the factors' powers.
pub open spec fn node_ok(prev: Seq<SpecNode>, n: SpecNode) -> bool {
    &&& 1 <= n.q.len() <= 512
    &&& n.q.last() % 2 == 1
    &&& os2ip(n.q) > 2
    &&& n.a.len() <= n.q.len()
    &&& forall|i: int| 0 <= i < n.fs.len() ==> factor_ok(n.q, n.a, prev, #[trigger] n.fs[i])
    &&& prod_pow(fs_nat(n.fs)) == os2ip(n.q) - 1
    &&& pow(os2ip(n.a) as int, (os2ip(n.q) - 1) as nat) % (os2ip(n.q) as int) == 1
}

/// Every node checks against the nodes before it.
pub open spec fn nodes_ok(ns: Seq<SpecNode>) -> bool {
    forall|i: int| 0 <= i < ns.len() ==> node_ok(ns.take(i), #[trigger] ns[i])
}

/// The product of the first `i` factors' powers.
pub open spec fn prod_pre(fs: Seq<(nat, nat)>, i: nat) -> nat
    decreases i,
{
    if i == 0 || i > fs.len() {
        1
    } else {
        prod_pre(fs, (i - 1) as nat) * npow(fs[i - 1].0, fs[i - 1].1)
    }
}

proof fn lemma_prod_split(fs: Seq<(nat, nat)>, i: nat)
    requires
        i <= fs.len(),
    ensures
        prod_pow(fs) == prod_pre(fs, i) * prod_from(fs, i),
    decreases i,
{
    if i > 0 {
        lemma_prod_split(fs, (i - 1) as nat);
        let a = prod_pre(fs, (i - 1) as nat);
        let b = npow(fs[i - 1].0, fs[i - 1].1);
        let c = prod_from(fs, i);
        assert(prod_pre(fs, i) == a * b);
        assert(prod_from(fs, (i - 1) as nat) == b * c);
        lemma_mul_is_associative(a as int, b as int, c as int);
        assert(prod_pow(fs) == a * (b * c));
    } else {
        lemma_mul_basics(prod_pow(fs) as int);
    }
}

proof fn lemma_npow_add(r: nat, a: nat, b: nat)
    ensures
        npow(r, a + b) == npow(r, a) * npow(r, b),
    decreases a,
{
    if a > 0 {
        lemma_npow_add(r, (a - 1) as nat, b);
        assert((a + b - 1) as nat == (a - 1) as nat + b);
        assert(npow(r, a + b) == r * npow(r, (a + b - 1) as nat));
        assert(npow(r, a) == r * npow(r, (a - 1) as nat));
        lemma_mul_is_associative(r as int, npow(r, (a - 1) as nat) as int, npow(r, b) as int);
    } else {
        lemma_mul_basics(npow(r, b) as int);
    }
}

proof fn lemma_npow_pos(r: nat, e: nat)
    requires
        r >= 1,
    ensures
        npow(r, e) >= 1,
    decreases e,
{
    if e > 0 {
        lemma_npow_pos(r, (e - 1) as nat);
        lemma_mul_increases(npow(r, (e - 1) as nat) as int, r as int);
        lemma_mul_is_commutative(npow(r, (e - 1) as nat) as int, r as int);
    }
}

proof fn lemma_prod_from_pos(fs: Seq<(nat, nat)>, i: nat)
    requires
        forall|j: int| 0 <= j < fs.len() ==> #[trigger] fs[j].0 >= 1,
    ensures
        prod_from(fs, i) >= 1,
    decreases fs.len() - i,
{
    if i < fs.len() {
        lemma_prod_from_pos(fs, i + 1);
        lemma_npow_pos(fs[i as int].0, fs[i as int].1);
        lemma_mul_increases(npow(fs[i as int].0, fs[i as int].1) as int, prod_from(fs, i + 1) as int);
        lemma_mul_is_commutative(npow(fs[i as int].0, fs[i as int].1) as int, prod_from(fs, i + 1) as int);
    }
}

/// `pow(a, e) % q == 1`, by crypto's constant-time modular power.
fn modpow_is_one(q: &[u8], e: &[u8], a: &[u8]) -> (r: bool)
    requires
        1 <= q@.len() <= 512,
        os2ip(q@) > 1,
        os2ip(q@) % 2 == 1,
        os2ip(e@) < os2ip(q@),
        a@.len() <= q@.len(),
    ensures
        r == (pow(os2ip(a@) as int, os2ip(e@)) % (os2ip(q@) as int) == 1),
{
    let k = q.len();
    proof {
        lemma_os2ip_bound(q@);
        lemma_os2ip_bound(a@);
        if a@.len() < k {
            lemma_pow_increases(256, a@.len(), k as nat);
        }
    }
    let s = rsasp1(q, e, a, k);
    proof {
        let v = pow(os2ip(a@) as int, os2ip(e@)) % (os2ip(q@) as int);
        lemma_mod_bound(pow(os2ip(a@) as int, os2ip(e@)), os2ip(q@) as int);
        lemma_os2ip_i2osp(v as nat, k as nat);
    }
    is_one(&s)
}

/// Some node of `ns[..upto]` has prime `x`.
fn listed_in(ns: &Vec<Node>, upto: usize, x: &[u8]) -> (r: bool)
    requires
        upto <= ns@.len(),
    ensures
        r == listed(ns@.map_values(|n: Node| n@).take(upto as int), os2ip(x@)),
{
    let ghost sv = ns@.map_values(|n: Node| n@).take(upto as int);
    let mut j: usize = 0;
    while j < upto
        invariant
            upto <= ns@.len(),
            j <= upto,
            sv == ns@.map_values(|n: Node| n@).take(upto as int),
            forall|k: int| 0 <= k < j ==> os2ip(#[trigger] sv[k].q) != os2ip(x@),
        decreases upto - j,
    {
        if eqv(&ns[j].q, x) {
            proof {
                assert(sv[j as int].q == ns@[j as int].q@);
            }
            return true;
        }
        proof {
            assert(sv[j as int].q == ns@[j as int].q@);
        }
        j += 1;
    }
    false
}

/// `factor_cheap` of factor `f` of node `ns[i]`, given q - 1 as `qm1`.
fn factor_cheap_x(q: &[u8], qm1: &[u8], ns: &Vec<Node>, i: usize, f: &Factor) -> (r: bool)
    requires
        i <= ns@.len(),
        q@.len() <= 512,
        os2ip(q@) >= 1,
        os2ip(qm1@) == os2ip(q@) - 1,
    ensures
        r == factor_cheap(q@, ns@.map_values(|n: Node| n@).take(i as int), f@),
{
    if f.e < 1 || f.e > 4096 || f.r.len() > q.len() || f.c.len() > q.len() {
        return false;
    }
    let two: [u8; 1] = [2];
    proof {
        assert(two@ =~= seq![2u8]);
        lemma_os2ip_small(2);
    }
    if lt(&f.r, &two) || eqv(&f.r, &[1u8]) {
        proof {
            assert(seq![1u8] =~= [1u8]@);
            lemma_os2ip_small(1);
        }
        return false;
    }
    proof {
        assert([1u8]@ =~= seq![1u8]);
        lemma_os2ip_small(1);
    }
    let cr = crate::load::big::mul(&f.c, &f.r);
    if !eqv(&cr, qm1) {
        return false;
    }
    eqv(&f.r, &two) || listed_in(ns, i, &f.r)
}

/// `prod_pow(fs_nat(fs)) == os2ip(t)`, multiplying in order and stopping once the product passes `t`'s length.
fn prod_eq(fs: &Vec<Factor>, t: &[u8]) -> (r: bool)
    requires
        t@.len() <= 512,
        forall|j: int| 0 <= j < fs@.len() ==> os2ip(#[trigger] fs@[j].r@) >= 1 && fs@[j].r@.len() <= 512,
    ensures
        r == (prod_pow(fs_nat(fs@.map_values(|f: Factor| f@))) == os2ip(t@)),
{
    let ghost fsn = fs_nat(fs@.map_values(|f: Factor| f@));
    proof {
        assert forall|j: int| 0 <= j < fsn.len() implies #[trigger] fsn[j].0 >= 1 by {
            assert(fsn[j].0 == os2ip(fs@[j].r@));
        }
    }
    let mut acc: Vec<u8> = vec![1u8];
    proof {
        assert(acc@ =~= seq![1u8]);
        lemma_os2ip_small(1);
    }
    let mut i: usize = 0;
    while i < fs.len()
        invariant
            t@.len() <= 512,
            forall|j: int| 0 <= j < fs@.len() ==> os2ip(#[trigger] fs@[j].r@) >= 1 && fs@[j].r@.len() <= 512,
            fsn == fs_nat(fs@.map_values(|f: Factor| f@)),
            forall|j: int| 0 <= j < fsn.len() ==> #[trigger] fsn[j].0 >= 1,
            i <= fs@.len(),
            mag(acc@),
            acc@.len() <= 513,
            os2ip(acc@) == prod_pre(fsn, i as nat),
        decreases fs@.len() - i,
    {
        let f = &fs[i];
        let ghost rv = os2ip(f.r@);
        proof {
            assert(fsn[i as int] == (rv, f.e as nat));
        }
        let mut k: u16 = 0;
        proof {
            assert(npow(rv, 0) == 1);
            lemma_mul_basics(prod_pre(fsn, i as nat) as int);
        }
        while k < f.e
            invariant
                t@.len() <= 512,
                f.r@.len() <= 512,
                rv == os2ip(f.r@),
                rv >= 1,
                fsn == fs_nat(fs@.map_values(|f: Factor| f@)),
                forall|j: int| 0 <= j < fsn.len() ==> #[trigger] fsn[j].0 >= 1,
                i < fs@.len(),
                fsn[i as int] == (rv, f.e as nat),
                k <= f.e,
                mag(acc@),
                acc@.len() <= 513,
                os2ip(acc@) == prod_pre(fsn, i as nat) * npow(rv, k as nat),
            decreases f.e - k,
        {
            let m = crate::load::big::mul(&acc, &f.r);
            let ghost a0 = os2ip(acc@);
            acc = strip(&m);
            proof {
                let pp = prod_pre(fsn, i as nat) as int;
                assert(npow(rv, (k + 1) as nat) == rv * npow(rv, k as nat));
                lemma_mul_is_associative(pp, npow(rv, k as nat) as int, rv as int);
                lemma_mul_is_commutative(npow(rv, k as nat) as int, rv as int);
            }
            if acc.len() > t.len() {
                proof {
                    // the product so far already exceeds t, and every remaining power is at least 1
                    lemma_mag_bounds(acc@);
                    lemma_os2ip_bound(t@);
                    if acc@.len() - 1 > t@.len() {
                        lemma_pow_increases(256, t@.len(), (acc@.len() - 1) as nat);
                    }
                    lemma_prod_split(fsn, i as nat);
                    assert(prod_from(fsn, i as nat) == npow(rv, f.e as nat) * prod_from(fsn, (i + 1) as nat));
                    lemma_npow_add(rv, (k + 1) as nat, (f.e - k - 1) as nat);
                    assert((k + 1) as nat + (f.e - k - 1) as nat == f.e as nat);
                    lemma_npow_pos(rv, (f.e - k - 1) as nat);
                    lemma_prod_from_pos(fsn, (i + 1) as nat);
                    let x = os2ip(acc@) as int;
                    let y = npow(rv, (f.e - k - 1) as nat) as int;
                    let z = prod_from(fsn, (i + 1) as nat) as int;
                    let pp = prod_pre(fsn, i as nat) as int;
                    assert(prod_pow(fsn) == pp * (npow(rv, (k + 1) as nat) * y * z));
                    lemma_mul_is_associative(pp, npow(rv, (k + 1) as nat) as int, y * z);
                    lemma_mul_is_associative(npow(rv, (k + 1) as nat) as int, y, z);
                    assert(prod_pow(fsn) == x * (y * z));
                    lemma_mul_increases(y, z);
                    lemma_mul_increases(y * z, x);
                    lemma_mul_is_commutative(x, y * z);
                }
                return false;
            }
            k += 1;
        }
        proof {
            assert(prod_pre(fsn, (i + 1) as nat) == prod_pre(fsn, i as nat) * npow(fsn[i as int].0, fsn[i as int].1));
        }
        i += 1;
    }
    proof {
        lemma_prod_split(fsn, fsn.len());
        assert(fsn.len() == fs@.len());
        assert(prod_from(fsn, fsn.len()) == 1);
        lemma_mul_basics(prod_pre(fsn, fsn.len()) as int);
    }
    eqv(&acc, t)
}


proof fn lemma_cof_lt(c: int, r: int, q: int)
    requires
        c >= 0,
        r >= 2,
        c * r == q - 1,
    ensures
        c < q,
{
    assert(c <= c * r) by (nonlinear_arith)
        requires
            c >= 0,
            r >= 2,
    ;
}

/// `node_ok` of node `i` against the nodes before it.
fn check_node(ns: &Vec<Node>, i: usize) -> (r: bool)
    requires
        i < ns@.len(),
    ensures
        r == node_ok(ns@.map_values(|n: Node| n@).take(i as int), ns@[i as int]@),
{
    let ghost prev = ns@.map_values(|n: Node| n@).take(i as int);
    let n = &ns[i];
    let ghost nv = n@;
    let q = &n.q;
    if q.len() < 1 || q.len() > 512 || q[q.len() - 1] % 2 != 1 {
        return false;
    }
    let three: [u8; 1] = [3];
    proof {
        assert(three@ =~= seq![3u8]);
        lemma_os2ip_small(3);
        lemma_parity(q@);
    }
    if lt(q, &three) || n.a.len() > q.len() {
        return false;
    }
    let qm1 = sub1(q);
    let mut j: usize = 0;
    while j < n.fs.len()
        invariant
            i < ns@.len(),
            n == &ns[i as int],
            nv == n@,
            prev == ns@.map_values(|n: Node| n@).take(i as int),
            1 <= q@.len() <= 512,
            q == &n.q,
            os2ip(q@) > 2,
            os2ip(qm1@) == os2ip(q@) - 1,
            qm1@.len() == q@.len(),
            j <= n.fs@.len(),
            forall|k: int| 0 <= k < j ==> factor_cheap(q@, prev, #[trigger] nv.fs[k]),
        decreases n.fs@.len() - j,
    {
        if !factor_cheap_x(q, &qm1, ns, i, &n.fs[j]) {
            proof {
                assert(nv.fs[j as int] == n.fs@[j as int]@);
            }
            return false;
        }
        proof {
            assert(nv.fs[j as int] == n.fs@[j as int]@);
        }
        j += 1;
    }
    proof {
        assert forall|k: int| 0 <= k < n.fs@.len() implies os2ip(#[trigger] n.fs@[k].r@) >= 1 && n.fs@[k].r@.len()
            <= 512 by {
            assert(nv.fs[k] == n.fs@[k]@);
            assert(factor_cheap(q@, prev, nv.fs[k]));
        }
    }
    if !prod_eq(&n.fs, &qm1) {
        return false;
    }
    if !modpow_is_one(q, &qm1, &n.a) {
        return false;
    }
    j = 0;
    while j < n.fs.len()
        invariant
            i < ns@.len(),
            n == &ns[i as int],
            nv == n@,
            1 <= q@.len() <= 512,
            q == &n.q,
            os2ip(q@) > 2,
            os2ip(q@) % 2 == 1,
            n.a@.len() <= q@.len(),
            j <= n.fs@.len(),
            forall|k: int| 0 <= k < n.fs@.len() ==> factor_cheap(q@, prev, #[trigger] nv.fs[k]),
            forall|k: int| 0 <= k < j ==> factor_ok(q@, n.a@, prev, #[trigger] nv.fs[k]),
        decreases n.fs@.len() - j,
    {
        let f = &n.fs[j];
        proof {
            assert(nv.fs[j as int] == f@);
            assert(factor_cheap(q@, prev, f@));
            lemma_cof_lt(os2ip(f.c@) as int, os2ip(f.r@) as int, os2ip(q@) as int);
        }
        if modpow_is_one(q, &f.c, &n.a) {
            return false;
        }
        j += 1;
    }
    true
}

/// `nodes_ok`: every node checks against the ones before it.
pub fn check_nodes(ns: &Vec<Node>) -> (r: bool)
    ensures
        r == nodes_ok(ns@.map_values(|n: Node| n@)),
{
    let ghost sv = ns@.map_values(|n: Node| n@);
    let mut i: usize = 0;
    while i < ns.len()
        invariant
            sv == ns@.map_values(|n: Node| n@),
            i <= ns@.len(),
            forall|k: int| 0 <= k < i ==> node_ok(sv.take(k), #[trigger] sv[k]),
        decreases ns@.len() - i,
    {
        if !check_node(ns, i) {
            proof {
                assert(sv[i as int] == ns@[i as int]@);
            }
            return false;
        }
        i += 1;
    }
    true
}

/// Some node's prime is `x`.
pub fn prime_listed(ns: &Vec<Node>, x: &[u8]) -> (r: bool)
    ensures
        r == listed(ns@.map_values(|n: Node| n@), os2ip(x@)),
{
    proof {
        assert(ns@.map_values(|n: Node| n@).take(ns@.len() as int) =~= ns@.map_values(|n: Node| n@));
    }
    listed_in(ns, ns.len(), x)
}

proof fn lemma_fs_lucas(q: Seq<u8>, a: Seq<u8>, prev: Seq<SpecNode>, fs: Seq<SpecFactor>, i: nat)
    requires
        forall|k: int| 0 <= k < fs.len() ==> factor_ok(q, a, prev, #[trigger] fs[k]),
        os2ip(q) > 2,
    ensures
        lucas_fs_ok(os2ip(q), os2ip(a) as int, fs_nat(fs), i),
    decreases fs.len() - i,
{
    if i < fs.len() {
        lemma_fs_lucas(q, a, prev, fs, i + 1);
        let f = fs[i as int];
        assert(factor_ok(q, a, prev, f));
        let qq = os2ip(q) as int;
        let r = os2ip(f.r) as int;
        let c = os2ip(f.c) as int;
        assert(fs_nat(fs)[i as int] == (os2ip(f.r), f.e));
        lemma_mul_is_commutative(c, r);
        lemma_fundamental_div_mod_converse(qq - 1, r, c, 0);
        lemma_powmod(os2ip(a) as int, c as nat, qq);
    }
}

/// A checked node list proves every node's q prime (Lucas, through crypto's `lemma_lucas`).
pub proof fn lemma_nodes_prime(ns: Seq<SpecNode>, i: int)
    requires
        nodes_ok(ns),
        0 <= i < ns.len(),
    ensures
        is_prime(os2ip(ns[i].q)),
    decreases i,
{
    let n = ns[i];
    let prev = ns.take(i);
    assert(node_ok(prev, n));
    let fsn = fs_nat(n.fs);
    let qq = os2ip(n.q);
    let aa = os2ip(n.a) as int;
    assert forall|k: int| 0 <= k < fsn.len() implies is_prime(#[trigger] fsn[k].0) by {
        let f = n.fs[k];
        assert(factor_ok(n.q, n.a, prev, f));
        assert(fsn[k].0 == os2ip(f.r));
        if os2ip(f.r) != 2 {
            let j = choose|j: int| 0 <= j < prev.len() && os2ip(#[trigger] prev[j].q) == os2ip(f.r);
            assert(prev[j] == ns[j]);
            lemma_nodes_prime(ns, j);
        }
    }
    lemma_fs_lucas(n.q, n.a, prev, n.fs, 0);
    lemma_powmod(aa, (qq - 1) as nat, qq as int);
    assert(lucas_ok(qq, aa, fsn));
    lemma_lucas(qq, aa, fsn);
}

} // verus!
