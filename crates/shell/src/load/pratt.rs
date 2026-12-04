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
                v.push(f);
                proof {
                    let fv = f@;
                    assert(v@.map_values(|f: Factor| f@) =~= v0.map_values(|f: Factor| f@).push(fv));
                    match spec_factors(b@, j as int, end as int) {
                        None => {},
                        Some(rest) => {
                            assert(v0.map_values(|f: Factor| f@) + (seq![fv] + rest) =~= v@.map_values(
                                |f: Factor| f@,
                            ) + rest);
                        },
                    }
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
                v.push(n);
                proof {
                    let nv = n@;
                    assert(v@.map_values(|n: Node| n@) =~= v0.map_values(|n: Node| n@).push(nv));
                    match spec_nodes(b@, j as int, end as int) {
                        None => {},
                        Some(rest) => {
                            assert(v0.map_values(|n: Node| n@) + (seq![nv] + rest) =~= v@.map_values(
                                |n: Node| n@,
                            ) + rest);
                        },
                    }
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

} // verus!
