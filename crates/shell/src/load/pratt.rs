//! The RSA key certificate (design §9.2): the operator's proof that an RSA key meets `rsa_key_wf`, checked here.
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

/// A node's prime and witness; its factors are `KeyCert::fs[nf.0 .. nf.1]`, `nf` its entry of `KeyCert::nf`.
pub struct Node {
    pub q: Vec<u8>,
    pub a: Vec<u8>,
}

/// The certificate, its factors in one list beside the nodes: the key checks are CT roots (carryover sc-load-ct), and
/// the checker's std model indexes no `Vec` of structs, so they take the nodes and factors as slices, and each node's
/// factor range from `nf`, which is the certificate's shape (public).
pub struct KeyCert {
    pub kp: Vec<u8>,
    pub kq: Vec<u8>,
    pub nodes: Vec<Node>,
    pub fs: Vec<Factor>,
    pub nf: Vec<(u64, u64)>,
}

impl View for Factor {
    type V = SpecFactor;

    open spec fn view(&self) -> SpecFactor {
        SpecFactor { r: self.r@, e: self.e as nat, c: self.c@ }
    }
}

/// The factors' views.
pub open spec fn fview(fs: Seq<Factor>) -> Seq<SpecFactor> {
    fs.map_values(|f: Factor| f@)
}

/// One factor range per node, each within `fs`.
pub open spec fn layout_wf(ns: Seq<Node>, fs: Seq<Factor>, nf: Seq<(u64, u64)>) -> bool {
    &&& nf.len() == ns.len()
    &&& forall|i: int| 0 <= i < nf.len() ==> (#[trigger] nf[i]).0 <= nf[i].1 && nf[i].1 <= fs.len()
}

/// Node `i` with its factors.
pub open spec fn node_view(ns: Seq<Node>, fs: Seq<Factor>, nf: Seq<(u64, u64)>, i: int) -> SpecNode {
    SpecNode { q: ns[i].q@, a: ns[i].a@, fs: fview(fs).subrange(nf[i].0 as int, nf[i].1 as int) }
}

/// The nodes with their factors.
pub open spec fn nodes_view(ns: Seq<Node>, fs: Seq<Factor>, nf: Seq<(u64, u64)>) -> Seq<SpecNode> {
    Seq::new(ns.len(), |i: int| node_view(ns, fs, nf, i))
}

impl KeyCert {
    pub open spec fn wf(&self) -> bool {
        layout_wf(self.nodes@, self.fs@, self.nf@)
    }
}

impl View for KeyCert {
    type V = SpecKeyCert;

    open spec fn view(&self) -> SpecKeyCert {
        SpecKeyCert { kp: self.kp@, kq: self.kq@, nodes: nodes_view(self.nodes@, self.fs@, self.nf@) }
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

fn node_at(b: &[u8], i: usize) -> (r: Option<(Node, Vec<Factor>, usize)>)
    ensures
        match r {
            None => spec_node(b@, i as int) is None,
            Some((n, f, j)) => spec_node(b@, i as int) == Some((SpecNode { q: n.q@, a: n.a@, fs: fview(f@) }, j as int)),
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
        Some(fs) => Some((Node { q, a }, fs, e)),
    }
}

/// A node appended with its factors at the end of `fs` keeps the earlier nodes' views.
proof fn lemma_view_push(ns: Seq<Node>, fs: Seq<Factor>, nf: Seq<(u64, u64)>, n: Node, f: Seq<Factor>)
    requires
        layout_wf(ns, fs, nf),
        fs.len() + f.len() <= u64::MAX,
    ensures
        ({
            let fs2 = fs + f;
            let nf2 = nf.push((fs.len() as u64, (fs.len() + f.len()) as u64));
            &&& layout_wf(ns.push(n), fs2, nf2)
            &&& nodes_view(ns.push(n), fs2, nf2) == nodes_view(ns, fs, nf).push(
                SpecNode { q: n.q@, a: n.a@, fs: fview(f) },
            )
        }),
{
    let fs2 = fs + f;
    let nf2 = nf.push((fs.len() as u64, (fs.len() + f.len()) as u64));
    assert(fview(fs2) =~= fview(fs) + fview(f));
    assert forall|i: int| 0 <= i < nf2.len() implies (#[trigger] nf2[i]).0 <= nf2[i].1 && nf2[i].1 <= fs2.len() by {
        if i < nf.len() {
            assert(nf2[i] == nf[i]);
        }
    }
    let l = nodes_view(ns.push(n), fs2, nf2);
    let r = nodes_view(ns, fs, nf).push(SpecNode { q: n.q@, a: n.a@, fs: fview(f) });
    assert forall|i: int| 0 <= i < l.len() implies l[i] == r[i] by {
        if i < ns.len() {
            assert(nf2[i] == nf[i]);
            assert(fview(fs2).subrange(nf[i].0 as int, nf[i].1 as int) =~= fview(fs).subrange(
                nf[i].0 as int,
                nf[i].1 as int,
            ));
        } else {
            assert(fview(fs2).subrange(fs.len() as int, fs2.len() as int) =~= fview(f));
        }
    }
    assert(l =~= r);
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

fn nodes_at(b: &[u8], i: usize, end: usize) -> (r: Option<(Vec<Node>, Vec<Factor>, Vec<(u64, u64)>)>)
    requires
        i <= end <= b@.len(),
    ensures
        match r {
            None => spec_nodes(b@, i as int, end as int) is None,
            Some((v, fs, nf)) => layout_wf(v@, fs@, nf@) && spec_nodes(b@, i as int, end as int) == Some(
                nodes_view(v@, fs@, nf@),
            ),
        },
{
    let mut v: Vec<Node> = Vec::with_capacity((end - i) / 2);
    let mut fs: Vec<Factor> = Vec::new();
    let mut nf: Vec<(u64, u64)> = Vec::new();
    let mut k = i;
    proof {
        assert(nodes_view(v@, fs@, nf@) =~= Seq::<SpecNode>::empty());
        match spec_nodes(b@, k as int, end as int) {
            None => {},
            Some(rest) => {
                assert(Seq::<SpecNode>::empty() + rest =~= rest);
            },
        }
    }
    while k < end
        invariant
            i <= k <= end <= b@.len(),
            layout_wf(v@, fs@, nf@),
            spec_nodes(b@, i as int, end as int) == match spec_nodes(b@, k as int, end as int) {
                None => None,
                Some(rest) => Some(nodes_view(v@, fs@, nf@) + rest),
            },
        decreases end - k,
    {
        match node_at(b, k) {
            None => return None,
            Some((n, f, j)) => {
                if j <= k || j > end {
                    return None;
                }
                let mut f = f;
                let ghost x = SpecNode { q: n.q@, a: n.a@, fs: fview(f@) };
                let ghost v0 = nodes_view(v@, fs@, nf@);
                let ghost (vs, fss, nfs, fv) = (v@, fs@, nf@, f@);
                proof {
                    lemma_nodes_step(b@, i as int, k as int, j as int, end as int, v0, x);
                }
                let s0 = fs.len();
                fs.append(&mut f);
                let s1 = fs.len();
                proof {
                    assert(fs@ == fss + fv);
                    lemma_view_push(vs, fss, nfs, n, fv);
                }
                nf.push((s0 as u64, s1 as u64));
                v.push(n);
                proof {
                    assert(v@ == vs.push(n));
                    assert(nf@ == nfs.push((fss.len() as u64, (fss.len() + fv.len()) as u64)));
                }
                k = j;
            },
        }
    }
    proof {
        assert(nodes_view(v@, fs@, nf@) + Seq::<SpecNode>::empty() =~= nodes_view(v@, fs@, nf@));
    }
    Some((v, fs, nf))
}

/// The RsaKeyCertificate that is all of `b` (`spec_key_cert`).
pub fn key_cert(b: &[u8]) -> (r: Option<KeyCert>)
    ensures
        match r {
            None => spec_key_cert(b@) is None,
            Some(c) => spec_key_cert(b@) == Some(c@) && c.wf(),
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
        Some((nodes, fs, nf)) => Some(KeyCert { kp, kq, nodes, fs, nf }),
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

/// `pow(a, e) % q == 1`, by crypto's constant-time modular power; the verdict reads every octet (`is_one`).
#[ct::secret(q, e, a)]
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
    is_one(s.as_slice())
}

/// Some node of `ns[..upto]` has prime `x`.
pub open spec fn q_listed(ns: Seq<Node>, upto: int, x: nat) -> bool {
    exists|j: int| 0 <= j < upto && os2ip(#[trigger] ns[j].q@) == x
}

/// `listed` over the nodes' views is `q_listed`.
pub proof fn lemma_q_listed(ns: Seq<Node>, fs: Seq<Factor>, nf: Seq<(u64, u64)>, upto: int, x: nat)
    requires
        nf.len() == ns.len(),
        0 <= upto <= ns.len(),
    ensures
        listed(nodes_view(ns, fs, nf).take(upto), x) == q_listed(ns, upto, x),
{
    let v = nodes_view(ns, fs, nf).take(upto);
    if listed(v, x) {
        let j = choose|j: int| 0 <= j < v.len() && os2ip(#[trigger] v[j].q) == x;
        assert(v[j].q == ns[j].q@);
    }
    if q_listed(ns, upto, x) {
        let j = choose|j: int| 0 <= j < upto && os2ip(#[trigger] ns[j].q@) == x;
        assert(v[j].q == ns[j].q@);
    }
}

/// Some node of `ns[..upto]` has prime `x`: every node is compared, the verdicts OR-ed.
#[ct::secret(ns, x)] #[ct::public(upto)]
fn listed_in(ns: &[Node], upto: usize, x: &[u8]) -> (r: bool)
    requires
        upto <= ns@.len(),
    ensures
        r == q_listed(ns@, upto as int, os2ip(x@)),
{
    let mut r = false;
    let mut j: usize = 0;
    while j < upto
        invariant
            upto <= ns@.len(),
            j <= upto,
            r == q_listed(ns@, j as int, os2ip(x@)),
        decreases upto - j,
    {
        let h = eqv(ns[j].q.as_slice(), x);
        proof {
            if q_listed(ns@, j + 1, os2ip(x@)) && !h {
                let m = choose|m: int| 0 <= m < j + 1 && os2ip(#[trigger] ns@[m].q@) == os2ip(x@);
                assert(m < j);
            }
        }
        r = r | h;
        j += 1;
    }
    r
}

/// `factor_cheap` of factor `f` of node `i`, given q - 1 as `qm1`: every clause on the octets is computed and the
/// verdicts combined with `&`.
#[ct::secret(q, qm1, ns, f)] #[ct::public(i)]
fn factor_cheap_x(
    q: &[u8],
    qm1: &[u8],
    ns: &[Node],
    i: usize,
    f: &Factor,
    Ghost(fsg): Ghost<Seq<Factor>>,
    Ghost(nfg): Ghost<Seq<(u64, u64)>>,
) -> (r: bool)
    requires
        i <= ns@.len(),
        nfg.len() == ns@.len(),
        q@.len() <= 512,
        os2ip(q@) >= 1,
        os2ip(qm1@) == os2ip(q@) - 1,
    ensures
        r == factor_cheap(q@, nodes_view(ns@, fsg, nfg).take(i as int), f@),
{
    proof {
        lemma_q_listed(ns@, fsg, nfg, i as int, os2ip(f.r@));
    }
    if f.r.len() > q.len() || f.c.len() > q.len() {
        return false;
    }
    let two: [u8; 1] = [2];
    proof {
        assert(two@ =~= seq![2u8]);
        lemma_os2ip_small(2);
    }
    let e_ok = (f.e >= 1) & (f.e <= 4096);
    let r_big = !lt(f.r.as_slice(), &two);
    let cr = crate::load::big::mul(f.c.as_slice(), f.r.as_slice());
    let cof = eqv(cr.as_slice(), qm1);
    let src = eqv(f.r.as_slice(), &two) | listed_in(ns, i, f.r.as_slice());
    e_ok & r_big & cof & src
}

/// One factor's step of `prod_eq`: from the product P so far (or zero, or past 256^w, flagged) to P r^e.
proof fn lemma_prod_step(
    pk: nat,
    x: nat,
    p: int,
    z: bool,
    ov: bool,
    accv: int,
    pov: bool,
    pwv: int,
    zp: bool,
    mov: bool,
    mv: int,
)
    requires
        p >= 2,
        z == (pk == 0),
        (!z && ov) ==> pk >= p,
        !ov ==> accv == pk,
        pov ==> x >= p,
        !pov ==> pwv == x,
        zp == (!pov && pwv == 0),
        mov == (accv * pwv >= p),
        !mov ==> mv == accv * pwv,
    ensures
        (z || zp) == (pk * x == 0),
        (!(z || zp) && (ov || pov || mov)) ==> pk * x >= p,
        !(ov || pov || mov) ==> mv == pk * x,
{
    if pk == 0 || x == 0 {
        assert(pk * x == 0) by (nonlinear_arith)
            requires
                pk == 0 || x == 0,
        ;
    } else {
        assert(pk * x >= pk && pk * x >= x && pk * x != 0) by (nonlinear_arith)
            requires
                pk >= 1,
                x >= 1,
        ;
    }
}

/// The verdict of `prod_eq` from its final flags.
proof fn lemma_prod_end(pn: nat, t: nat, p: int, z: bool, ov: bool, accv: int, tz: bool, eq: bool)
    requires
        p > t,
        z == (pn == 0),
        (!z && ov) ==> pn >= p,
        !ov ==> accv == pn,
        tz == (t == 0),
        eq == (accv == t),
    ensures
        ((z && tz) || (!z && !ov && eq)) == (pn == t),
{
}

/// `prod_pow(fs_nat(..)) == os2ip(t)` over the factors `fs[f0..f1]`: each power r^e by `pow_w` and the product in
/// `t`'s width with an overflow flag (any overflow is a product past t unless a factor is 0, flagged apart), so the
/// work depends only on the lengths and the factor count.
#[ct::secret(fs, t)] #[ct::public(f0, f1)]
fn prod_eq(fs: &[Factor], f0: usize, f1: usize, t: &[u8]) -> (r: bool)
    requires
        f0 <= f1 <= fs@.len(),
        1 <= t@.len() <= 512,
        forall|j: int| f0 <= j < f1 ==> (#[trigger] fs@[j]).r@.len() <= 512,
    ensures
        r == (prod_pow(fs_nat(fview(fs@).subrange(f0 as int, f1 as int))) == os2ip(t@)),
{
    let w = t.len();
    let ghost p = p256(w as nat);
    let ghost fsn = fs_nat(fview(fs@).subrange(f0 as int, f1 as int));
    let one: [u8; 1] = [1];
    proof {
        assert(one@ =~= seq![1u8]);
        lemma_os2ip_small(1);
        lemma_p256(0);
        lemma_p256(1);
        if w > 1 {
            lemma_pow_increases(256, 1, w as nat);
        }
        assert(p >= 256);
        assert(prod_pre(fsn, 0) == 1);
    }
    let mut acc = pad(&one, w);
    let mut ov = false;
    let mut z = false;
    let mut k = f0;
    while k < f1
        invariant
            f0 <= k <= f1 <= fs@.len(),
            w == t@.len(),
            1 <= w <= 512,
            p == p256(w as nat),
            p >= 256,
            forall|j: int| f0 <= j < f1 ==> (#[trigger] fs@[j]).r@.len() <= 512,
            fsn == fs_nat(fview(fs@).subrange(f0 as int, f1 as int)),
            acc@.len() == w,
            z == (prod_pre(fsn, (k - f0) as nat) == 0),
            (!z && ov) ==> prod_pre(fsn, (k - f0) as nat) >= p,
            !ov ==> os2ip(acc@) == prod_pre(fsn, (k - f0) as nat),
        decreases f1 - k,
    {
        let f = &fs[k];
        let (pw, pov) = crate::load::fixw::pow_w(f.r.as_slice(), f.e, w);
        let zp = !pov & is_zero(pw.as_slice());
        let (m, mov) = crate::load::fixw::mul_w(acc.as_slice(), pw.as_slice());
        proof {
            let i = (k - f0) as nat;
            assert(fsn[i as int] == (os2ip(f.r@), f.e as nat));
            assert(prod_pre(fsn, i + 1) == prod_pre(fsn, i) * npow(fsn[i as int].0, fsn[i as int].1));
            lemma_prod_step(
                prod_pre(fsn, i),
                npow(os2ip(f.r@), f.e as nat),
                p,
                z,
                ov,
                os2ip(acc@) as int,
                pov,
                os2ip(pw@) as int,
                zp,
                mov,
                os2ip(m@) as int,
            );
            assert((k + 1 - f0) as nat == i + 1);
        }
        acc = m;
        ov = ov | pov | mov;
        z = z | zp;
        k += 1;
    }
    let tz = is_zero(t);
    let eq = eqv(acc.as_slice(), t);
    proof {
        assert(fsn.len() == f1 - f0);
        lemma_prod_split(fsn, fsn.len());
        assert(prod_from(fsn, fsn.len()) == 1);
        lemma_mul_basics(prod_pre(fsn, fsn.len()) as int);
        lemma_os2ip_bound(t@);
        lemma_prod_end(prod_pre(fsn, fsn.len()), os2ip(t@), p, z, ov, os2ip(acc@) as int, tz, eq);
    }
    (z & tz) | (!z & !ov & eq)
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

/// Whether q is odd and above 2, and q itself if so, else 3 in q's octets: an odd modulus above 2 either way, so the
/// arithmetic after it runs on any q and its verdict is ANDed with this one.
#[ct::secret(q)]
fn basic_q(q: &[u8]) -> (r: (bool, Vec<u8>))
    requires
        1 <= q@.len() <= 512,
    ensures
        r.0 == (q@.last() % 2 == 1 && os2ip(q@) > 2),
        r.1@.len() == q@.len(),
        os2ip(r.1@) > 2,
        os2ip(r.1@) % 2 == 1,
        r.0 ==> r.1@ == q@,
{
    let three: [u8; 1] = [3];
    proof {
        assert(three@ =~= seq![3u8]);
        lemma_os2ip_small(3);
    }
    let lo = q[q.len() - 1];
    let odd = (lo & 1) == 1;
    let big = !lt(q, &three);
    let d3 = pad(&three, q.len());
    let basic = odd & big;
    let qs = sel(basic, q, d3.as_slice());
    proof {
        assert(((lo & 1) == 1) == (lo % 2 == 1)) by (bit_vector);
        assert(q@.last() == lo);
        lemma_parity(q@);
        let w = q@.len() as int;
        assert(d3@[w - 1] == d3@.subrange(w - 1, w)[0]);
        assert(d3@.last() == 3);
        lemma_parity(d3@);
    }
    (basic, qs)
}

/// Every factor of `fs[f0..f1]` meets `factor_ok` against the first `i` nodes, each computed (its Lucas power on a
/// zero exponent when its cheap clauses fail, which keeps modpow's exponent below q), the verdicts ANDed.
#[ct::secret(qs, qm1, a, ns, fs)] #[ct::public(i, f0, f1)]
fn lucas_factors(
    qs: &[u8],
    qm1: &[u8],
    a: &[u8],
    ns: &[Node],
    fs: &[Factor],
    i: usize,
    f0: usize,
    f1: usize,
    Ghost(nf): Ghost<Seq<(u64, u64)>>,
) -> (r: bool)
    requires
        1 <= qs@.len() <= 512,
        os2ip(qs@) > 2,
        os2ip(qs@) % 2 == 1,
        os2ip(qm1@) == os2ip(qs@) - 1,
        a@.len() <= qs@.len(),
        i <= ns@.len(),
        nf.len() == ns@.len(),
        f0 <= f1 <= fs@.len(),
    ensures
        r == (forall|k: int|
            f0 <= k < f1 ==> factor_ok(qs@, a@, nodes_view(ns@, fs@, nf).take(i as int), #[trigger] fview(fs@)[k])),
{
    let ghost prev = nodes_view(ns@, fs@, nf).take(i as int);
    let mut ok = true;
    let mut k = f0;
    while k < f1
        invariant
            1 <= qs@.len() <= 512,
            os2ip(qs@) > 2,
            os2ip(qs@) % 2 == 1,
            os2ip(qm1@) == os2ip(qs@) - 1,
            a@.len() <= qs@.len(),
            i <= ns@.len(),
            nf.len() == ns@.len(),
            f0 <= k <= f1 <= fs@.len(),
            prev == nodes_view(ns@, fs@, nf).take(i as int),
            ok == (forall|j: int| f0 <= j < k ==> factor_ok(qs@, a@, prev, #[trigger] fview(fs@)[j])),
        decreases f1 - k,
    {
        let f = &fs[k];
        let cheap = factor_cheap_x(qs, qm1, ns, i, f, Ghost(fs@), Ghost(nf));
        let z: Vec<u8> = vec![0u8; f.c.len()];
        let cs = sel(cheap, f.c.as_slice(), z.as_slice());
        proof {
            assert(fview(fs@)[k as int] == f@);
            if cheap {
                lemma_cof_lt(os2ip(f.c@) as int, os2ip(f.r@) as int, os2ip(qs@) as int);
            } else {
                lemma_os2ip_zero(z@);
            }
        }
        let one = modpow_is_one(qs, cs.as_slice(), a);
        proof {
            if !(cheap && !one) {
                assert(!factor_ok(qs@, a@, prev, fview(fs@)[k as int]));
            }
            if ok && cheap && !one {
                assert forall|j: int| f0 <= j < k + 1 implies factor_ok(qs@, a@, prev, #[trigger] fview(fs@)[j]) by {
                    if j == k {
                        assert(fview(fs@)[j] == f@);
                    }
                }
            }
        }
        ok = ok & cheap & !one;
        k += 1;
    }
    ok
}

/// The factor lengths `factor_cheap` bounds by q's (shape: public).
#[ct::secret(fs)] #[ct::public(ql, f0, f1)]
fn lens_ok(ql: usize, fs: &[Factor], f0: usize, f1: usize) -> (r: bool)
    requires
        f0 <= f1 <= fs@.len(),
    ensures
        r == (forall|k: int| f0 <= k < f1 ==> (#[trigger] fs@[k]).r@.len() <= ql && fs@[k].c@.len() <= ql),
{
    let mut k = f0;
    while k < f1
        invariant
            f0 <= k <= f1 <= fs@.len(),
            forall|j: int| f0 <= j < k ==> (#[trigger] fs@[j]).r@.len() <= ql && fs@[j].c@.len() <= ql,
        decreases f1 - k,
    {
        if fs[k].r.len() > ql || fs[k].c.len() > ql {
            return false;
        }
        k += 1;
    }
    true
}

/// `node_ok` of node `i` against the nodes before it. It returns early only on lengths (shape: public).
#[ct::secret(ns, fs)] #[ct::public(nf, i)]
fn check_node(ns: &[Node], fs: &[Factor], nf: &[(u64, u64)], i: usize) -> (r: bool)
    requires
        i < ns@.len(),
        layout_wf(ns@, fs@, nf@),
    ensures
        r == node_ok(nodes_view(ns@, fs@, nf@).take(i as int), nodes_view(ns@, fs@, nf@)[i as int]),
{
    let ghost prev = nodes_view(ns@, fs@, nf@).take(i as int);
    let ghost nv = nodes_view(ns@, fs@, nf@)[i as int];
    let q = ns[i].q.as_slice();
    let a = ns[i].a.as_slice();
    let f0 = nf[i].0 as usize;
    let f1 = nf[i].1 as usize;
    proof {
        assert(nf@[i as int].0 <= nf@[i as int].1 && nf@[i as int].1 <= fs@.len());
        assert(nv.q == q@ && nv.a == a@);
        assert(nv.fs == fview(fs@).subrange(f0 as int, f1 as int));
    }
    if q.len() < 1 || q.len() > 512 || a.len() > q.len() {
        return false;
    }
    if !lens_ok(q.len(), fs, f0, f1) {
        proof {
            let k = choose|k: int| f0 <= k < f1 && !((#[trigger] fs@[k]).r@.len() <= q@.len() && fs@[k].c@.len() <= q@.len());
            assert(nv.fs[k - f0] == fs@[k]@);
            assert(!factor_ok(nv.q, nv.a, prev, nv.fs[k - f0]));
        }
        return false;
    }
    let (basic, qs) = basic_q(q);
    let qm1 = sub1(qs.as_slice());
    let lu = lucas_factors(qs.as_slice(), qm1.as_slice(), a, ns, fs, i, f0, f1, Ghost(nf@));
    let pe = prod_eq(fs, f0, f1, qm1.as_slice());
    let fermat = modpow_is_one(qs.as_slice(), qm1.as_slice(), a);
    proof {
        if basic {
            assert(qs@ == q@);
            assert(lu == (forall|j: int| 0 <= j < nv.fs.len() ==> factor_ok(nv.q, nv.a, prev, #[trigger] nv.fs[j]))) by {
                if lu {
                    assert forall|j: int| 0 <= j < nv.fs.len() implies factor_ok(nv.q, nv.a, prev, #[trigger] nv.fs[j]) by {
                        assert(nv.fs[j] == fview(fs@)[f0 + j]);
                    }
                } else {
                    let k = choose|k: int| f0 <= k < f1 && !factor_ok(qs@, a@, prev, #[trigger] fview(fs@)[k]);
                    assert(nv.fs[k - f0] == fview(fs@)[k]);
                }
            }
            assert(fs_nat(nv.fs) == fs_nat(fview(fs@).subrange(f0 as int, f1 as int)));
        }
    }
    basic & lu & pe & fermat
}

/// `nodes_ok`: every node checks against the ones before it. Constant time in the nodes' and factors' octets and
/// exponents (a CT root, tools/ct-driver/manifest-parsers.txt): it branches only on the shape, the node count, each
/// node's factor range `nf` and the octet lengths, and every node is checked, the verdicts ANDed.
#[ct::secret(ns, fs)] #[ct::public(nf)]
pub fn check_nodes(ns: &[Node], fs: &[Factor], nf: &[(u64, u64)]) -> (r: bool)
    requires
        layout_wf(ns@, fs@, nf@),
    ensures
        r == nodes_ok(nodes_view(ns@, fs@, nf@)),
{
    let ghost sv = nodes_view(ns@, fs@, nf@);
    let mut ok = true;
    let mut i: usize = 0;
    while i < ns.len()
        invariant
            layout_wf(ns@, fs@, nf@),
            sv == nodes_view(ns@, fs@, nf@),
            i <= ns@.len(),
            ok == (forall|k: int| 0 <= k < i ==> node_ok(sv.take(k), #[trigger] sv[k])),
        decreases ns@.len() - i,
    {
        let c = check_node(ns, fs, nf, i);
        proof {
            if ok && c {
                assert forall|k: int| 0 <= k < i + 1 implies node_ok(sv.take(k), #[trigger] sv[k]) by {}
            }
        }
        ok = ok & c;
        i += 1;
    }
    ok
}

/// Some node's prime is `x`. Constant time in the nodes' octets and x's (a CT root): every node is compared.
#[ct::secret(ns, x)]
pub fn prime_listed(ns: &[Node], x: &[u8]) -> (r: bool)
    ensures
        r == q_listed(ns@, ns@.len() as int, os2ip(x@)),
{
    listed_in(ns, ns.len(), x)
}

/// `prime_listed`'s verdict is `listed` over the certificate's nodes.
pub proof fn lemma_listed_view(ns: Seq<Node>, fs: Seq<Factor>, nf: Seq<(u64, u64)>, x: nat)
    requires
        nf.len() == ns.len(),
    ensures
        listed(nodes_view(ns, fs, nf), x) == q_listed(ns, ns.len() as int, x),
{
    lemma_q_listed(ns, fs, nf, ns.len() as int, x);
    assert(nodes_view(ns, fs, nf).take(ns.len() as int) =~= nodes_view(ns, fs, nf));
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
