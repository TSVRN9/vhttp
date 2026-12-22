//! The private key: RFC 5208 §5 PrivateKeyInfo with RFC 5915 §3 ECPrivateKey (id-ecPublicKey, prime256v1) and
//! RFC 8017 A.1.2 RSAPrivateKey (rsaEncryption). Any other well-formed algorithm is `Other`; malformed input is `None`.
//! Every octet is read a bounded number of times (O(d)).
//! - id-ecPublicKey with parameters other than the OID prime256v1, and rsaEncryption with parameters other than NULL,
//!   are well-formed but unsupported: `Other` (the loader's reason is "unsupported", not "malformed").
use crate::load::der::*;
use crate::load::dershape::*;
use vstd::prelude::*;

verus! {

pub enum SpecKeyDer {
    P256 { d: Seq<u8> },
    Rsa { n: Seq<u8>, e: Seq<u8>, d: Seq<u8>, p: Seq<u8>, q: Seq<u8> },
    Other,
}

pub enum KeyDer {
    P256 { d: [u8; 32] },
    Rsa { n: Vec<u8>, e: Vec<u8>, d: Vec<u8>, p: Vec<u8>, q: Vec<u8> },
    Other,
}

impl View for KeyDer {
    type V = SpecKeyDer;

    open spec fn view(&self) -> SpecKeyDer {
        match self {
            KeyDer::P256 { d } => SpecKeyDer::P256 { d: d@ },
            KeyDer::Rsa { n, e, d, p, q } => SpecKeyDer::Rsa { n: n@, e: e@, d: d@, p: p@, q: q@ },
            KeyDer::Other => SpecKeyDer::Other,
        }
    }
}

/// The algorithm of an AlgorithmIdentifier.
pub enum Alg {
    Ec,
    Rsa,
    Other,
}

/// id-ecPublicKey 1.2.840.10045.2.1.
pub open spec fn oid_ec() -> Seq<u8> {
    seq![0x2au8, 0x86, 0x48, 0xce, 0x3d, 2, 1]
}

/// prime256v1 1.2.840.10045.3.1.7.
pub open spec fn oid_p256() -> Seq<u8> {
    seq![0x2au8, 0x86, 0x48, 0xce, 0x3d, 3, 1, 7]
}

/// rsaEncryption 1.2.840.113549.1.1.1.
pub open spec fn oid_rsa() -> Seq<u8> {
    seq![0x2au8, 0x86, 0x48, 0x86, 0xf7, 0x0d, 1, 1, 1]
}

/// A INTEGER element at `b[i..]` whose content is exactly the octet `v` (X.690 §8.3: one octet).
pub open spec fn spec_int_is(b: Seq<u8>, i: int, v: u8) -> Option<int> {
    match spec_expect(b, i, 0x02) {
        Some((s, e)) => if e - s == 1 && b[s] == v {
            Some(e)
        } else {
            None
        },
        None => None,
    }
}

/// An INTEGER element at `b[i..]` as a nonnegative magnitude `b[m..e]` (`spec_uint`): `(m, e)`.
pub open spec fn spec_int(b: Seq<u8>, i: int) -> Option<(int, int)> {
    match spec_expect(b, i, 0x02) {
        Some((s, e)) => match spec_uint(b, s, e) {
            Some(m) => Some((m, e)),
            None => None,
        },
        None => None,
    }
}

/// The element at `b[i..]` of tag `tag`, whose content is exactly one element of tag `inner`: the end.
pub open spec fn spec_wrap(b: Seq<u8>, i: int, tag: u8, inner: u8) -> Option<int> {
    match spec_expect(b, i, tag) {
        Some((s, e)) => match spec_expect(b, s, inner) {
            Some((_, ie)) => if ie == e {
                Some(e)
            } else {
                None
            },
            None => None,
        },
        None => None,
    }
}

/// The OID element at `b[i..]` is exactly prime256v1: the end.
pub open spec fn spec_oid_p256(b: Seq<u8>, i: int) -> Option<int> {
    match spec_expect(b, i, 0x06) {
        Some((os, oe)) => if b.subrange(os, oe) == oid_p256() {
            Some(oe)
        } else {
            None
        },
        None => None,
    }
}

/// The element at `b[i..]` of tag `tag` holding exactly the OID prime256v1: the end.
pub open spec fn spec_p256_oid(b: Seq<u8>, i: int, tag: u8) -> Option<int> {
    match spec_expect(b, i, tag) {
        Some((s, e)) => if spec_oid_p256(b, s) == Some(e) {
            Some(e)
        } else {
            None
        },
        None => None,
    }
}

/// RFC 5915 §3: after privateKey, `parameters [0]` (exactly the OID prime256v1) and `publicKey [1]` (one BIT STRING),
/// each optional, then the end of the SEQUENCE.
pub open spec fn spec_ec_tail(b: Seq<u8>, p: int, ee: int) -> bool {
    let p1: Option<int> = if p < ee && b[p] == 0xa0 {
        spec_p256_oid(b, p, 0xa0)
    } else {
        Some(p)
    };
    match p1 {
        None => false,
        Some(q1) => {
            let p2: Option<int> = if q1 < ee && b[q1] == 0xa1 {
                spec_wrap(b, q1, 0xa1, 0x03)
            } else {
                Some(q1)
            };
            p2 == Some(ee)
        },
    }
}

/// RFC 5915 §3 ECPrivateKey in `b[ks..ke)`: the 32 octets of the private key.
pub open spec fn spec_ec(b: Seq<u8>, ks: int, ke: int) -> Option<Seq<u8>> {
    match spec_expect(b, ks, 0x30) {
        Some((es, ee)) => if ee != ke {
            None
        } else {
            match spec_int_is(b, es, 1) {
                Some(ve) => match spec_expect(b, ve, 0x04) {
                    Some((ds, de)) => if de - ds == 32 && spec_ec_tail(b, de, ee) {
                        Some(b.subrange(ds, de))
                    } else {
                        None
                    },
                    None => None,
                },
                None => None,
            }
        },
        None => None,
    }
}

/// `k` INTEGERs from `i` on, after the ranges `acc`: the ranges and the end.
pub open spec fn spec_ints(b: Seq<u8>, i: int, k: int, acc: Seq<(int, int)>) -> Option<(Seq<(int, int)>, int)>
    decreases k,
{
    if k <= 0 {
        Some((acc, i))
    } else {
        match spec_int(b, i) {
            Some((m, e)) => spec_ints(b, e, k - 1, acc.push((m, e))),
            None => None,
        }
    }
}

/// RFC 8017 A.1.2 RSAPrivateKey in `b[ks..ke)`: version 0 and eight INTEGERs, of which n, e, d, p, q are kept.
pub open spec fn spec_rsa(b: Seq<u8>, ks: int, ke: int) -> Option<SpecKeyDer> {
    match spec_expect(b, ks, 0x30) {
        Some((es, ee)) => if ee != ke {
            None
        } else {
            match spec_int_is(b, es, 0) {
                Some(ve) => match spec_ints(b, ve, 8, Seq::empty()) {
                    Some((r, end)) => if end == ee {
                        Some(
                            SpecKeyDer::Rsa {
                                n: b.subrange(r[0].0, r[0].1),
                                e: b.subrange(r[1].0, r[1].1),
                                d: b.subrange(r[2].0, r[2].1),
                                p: b.subrange(r[3].0, r[3].1),
                                q: b.subrange(r[4].0, r[4].1),
                            },
                        )
                    } else {
                        None
                    },
                    None => None,
                },
                None => None,
            }
        },
        None => None,
    }
}

/// The AlgorithmIdentifier content `b[s..e)`: OID then optional parameters (one element).
pub open spec fn spec_alg(b: Seq<u8>, s: int, e: int) -> Option<Alg> {
    match spec_expect(b, s, 0x06) {
        Some((os, oe)) => {
            let params_ok = oe == e || match spec_tlv(b, oe) {
                Some((_, _, pe)) => pe == e,
                None => false,
            };
            if oe > e || !params_ok {
                None
            } else if b.subrange(os, oe) == oid_ec() {
                if oe < e && spec_oid_p256(b, oe) == Some(e) {
                    Some(Alg::Ec)
                } else {
                    Some(Alg::Other)
                }
            } else if b.subrange(os, oe) == oid_rsa() {
                if oe == e || spec_expect(b, oe, 0x05) == Some((oe + 2, oe + 2)) {
                    Some(Alg::Rsa)
                } else {
                    Some(Alg::Other)
                }
            } else {
                Some(Alg::Other)
            }
        },
        None => None,
    }
}

/// RFC 5208 §5 PrivateKeyInfo.
pub open spec fn spec_pkcs8(b: Seq<u8>) -> Option<SpecKeyDer> {
    match spec_expect(b, 0, 0x30) {
        Some((s0, e0)) => if e0 != b.len() {
            None
        } else {
            match spec_int_is(b, s0, 0) {
                Some(ve) => match spec_expect(b, ve, 0x30) {
                    Some((as_, ae)) => match spec_expect(b, ae, 0x04) {
                        Some((ks, ke)) => if !(ke == e0 || match spec_expect(b, ke, 0xa0) {
                            Some((_, ae2)) => ae2 == e0,
                            None => false,
                        }) {
                            None
                        } else {
                            match spec_alg(b, as_, ae) {
                                None => None,
                                Some(Alg::Ec) => match spec_ec(b, ks, ke) {
                                    Some(d) => Some(SpecKeyDer::P256 { d }),
                                    None => None,
                                },
                                Some(Alg::Rsa) => spec_rsa(b, ks, ke),
                                Some(Alg::Other) => Some(SpecKeyDer::Other),
                            }
                        },
                        None => None,
                    },
                    None => None,
                },
                None => None,
            }
        },
        None => None,
    }
}

/// An element starts past its header and ends within the input.
proof fn lemma_tlv_adv(b: Seq<u8>, i: int)
    ensures
        match spec_tlv(b, i) {
            Some((t, s, e)) => i + 2 <= s <= e <= b.len(),
            None => true,
        },
{
}

/// `k` INTEGERs from `i` end past `i` (at `i` for none).
proof fn lemma_ints_mono(b: Seq<u8>, i: int, k: int, acc: Seq<(int, int)>)
    ensures
        match spec_ints(b, i, k, acc) {
            Some((r, end)) => end >= i && (k > 0 ==> end > i),
            None => true,
        },
    decreases k,
{
    if k > 0 {
        lemma_tlv_adv(b, i);
        match spec_int(b, i) {
            Some((m, e)) => lemma_ints_mono(b, e, k - 1, acc.push((m, e))),
            None => {},
        }
    }
}

/// The ECPrivateKey's tail from past its end never ends at its end.
proof fn lemma_ec_tail_past(b: Seq<u8>, p: int, ee: int)
    requires
        p > ee,
    ensures
        !spec_ec_tail(b, p, ee),
{
}

/// The tags the shape pass enters at the depths the key's DER puts them, and those it does not.
proof fn lemma_desc_tags()
    ensures
        forall|d: nat| d < DMAX ==> desc(0x30, d) && desc(0xa0, d) && desc(0xa1, d),
        desc(4, 1),
        forall|d: nat| !desc(2, d) && !desc(6, d) && !desc(5, d) && !desc(3, d),
        forall|d: nat| d != 1 ==> !desc(4, d),
{
    assert(0x30u8 & 0x20u8 != 0u8 && 0xa0u8 & 0x20u8 != 0u8 && 0xa1u8 & 0x20u8 != 0u8) by (bit_vector);
    assert(2u8 & 0x20u8 == 0u8 && 6u8 & 0x20u8 == 0u8 && 5u8 & 0x20u8 == 0u8 && 3u8 & 0x20u8 == 0u8 && 4u8 & 0x20u8
        == 0u8) by (bit_vector);
}

/// Where the key's octets lie in its DER (`pkcs8_lay`, read from the shape): the magnitudes of n, e, d, p, q; or the
/// ECPrivateKey version octet and the scalar's start; or neither.
pub enum Lay8 {
    Rsa { r: [(usize, usize); 5] },
    P256 { v: usize, d: usize },
    Other,
}

/// The five ranges lie in `[0, len]`.
pub open spec fn rs_in(r: [(usize, usize); 5], len: nat) -> bool {
    &&& r[0].0 <= r[0].1 <= len
    &&& r[1].0 <= r[1].1 <= len
    &&& r[2].0 <= r[2].1 <= len
    &&& r[3].0 <= r[3].1 <= len
    &&& r[4].0 <= r[4].1 <= len
}

/// The key a layout gives over `b`, if every range lies in `b`.
pub open spec fn lay8_key(l: Lay8, b: Seq<u8>) -> Option<SpecKeyDer> {
    match l {
        Lay8::Rsa { r } => if rs_in(r, b.len()) {
            Some(
                SpecKeyDer::Rsa {
                    n: b.subrange(r[0].0 as int, r[0].1 as int),
                    e: b.subrange(r[1].0 as int, r[1].1 as int),
                    d: b.subrange(r[2].0 as int, r[2].1 as int),
                    p: b.subrange(r[3].0 as int, r[3].1 as int),
                    q: b.subrange(r[4].0 as int, r[4].1 as int),
                },
            )
        } else {
            None
        },
        Lay8::P256 { v, d } => if v < b.len() && d + 32 <= b.len() && b[v as int] == 1 {
            Some(SpecKeyDer::P256 { d: b.subrange(d as int, d + 32) })
        } else {
            None
        },
        Lay8::Other => Some(SpecKeyDer::Other),
    }
}

/// The layout's ranges lie in `b` (`v` and the scalar too).
pub open spec fn lay8_in(l: Lay8, len: nat) -> bool {
    match l {
        Lay8::Rsa { r } => rs_in(r, len),
        Lay8::P256 { v, d } => v < len && d + 32 <= len,
        Lay8::Other => true,
    }
}

/// `spec_oid_p256` at a tag `i` in a container ending at `top`: `None` when it is not `Some(top)`... read from the shape.
fn lay_oid_p256(sh: &[u8], i: usize, top: usize, Ghost(b): Ghost<Seq<u8>>, Ghost(sk): Ghost<Seq<nat>>) -> (r: (
    bool,
    Ghost<nat>,
))
    requires
        sh@ == spec_shape(b),
        at_tag(tstate(b, i as nat), sk),
        top as nat == top_end(sk, b.len()),
        i < top,
    ensures
        r.0 == (spec_oid_p256(b, i as int) == Some(top as int)),
        r.1@ <= 8,
{
    proof {
        lemma_desc_tags();
        lemma_tlv_adv(b, i as int);
    }
    let Some((os, oe)) = lay_expect(sh, i, 0x06, top, Ghost(b), Ghost(sk)) else {
        return (false, Ghost(0));
    };
    let c: [u8; 8] = [0x2a, 0x86, 0x48, 0xce, 0x3d, 3, 1, 7];
    let (eq, Ghost(w)) = bytes_eq(sh, os, oe, &c);
    proof {
        assert(c@ =~= oid_p256());
        assert(sh@.subrange(os as int, oe as int) =~= b.subrange(os as int, oe as int));
    }
    (eq && oe == top, Ghost(w))
}

/// `spec_p256_oid` at a tag `i` (the element of tag `tag` holding exactly the OID prime256v1): its end when that lies in
/// the container.
fn lay_p256_oid(sh: &[u8], i: usize, tag: u8, top: usize, Ghost(b): Ghost<Seq<u8>>, Ghost(sk): Ghost<Seq<nat>>) -> (r:
    (Option<usize>, Ghost<nat>))
    requires
        sh@ == spec_shape(b),
        at_tag(tstate(b, i as nat), sk),
        top as nat == top_end(sk, b.len()),
        i < top,
        sk.len() < DMAX,
        tag == 0xa0,
    ensures
        r.1@ <= 8,
        match r.0 {
            None => match spec_p256_oid(b, i as int, tag) {
                None => true,
                Some(e) => e > top,
            },
            Some(e) => spec_p256_oid(b, i as int, tag) == Some(e as int) && e <= top && at_tag(
                tstate(b, e as nat),
                closed(sk, e as nat),
            ),
        },
{
    proof {
        lemma_desc_tags();
    }
    let Some((s, e)) = lay_expect(sh, i, tag, top, Ghost(b), Ghost(sk)) else {
        return (None, Ghost(0));
    };
    if s >= e {
        proof {
            lemma_tlv_adv(b, s as int);
        }
        return (None, Ghost(0));
    }
    let (ok, Ghost(w)) = lay_oid_p256(sh, s, e, Ghost(b), Ghost(sk.push(e as nat)));
    if ok {
        (Some(e), Ghost(w))
    } else {
        (None, Ghost(w))
    }
}

/// `spec_wrap` at a tag `i`: its end when that lies in the container.
fn lay_wrap(
    sh: &[u8],
    i: usize,
    tag: u8,
    inner: u8,
    top: usize,
    Ghost(b): Ghost<Seq<u8>>,
    Ghost(sk): Ghost<Seq<nat>>,
) -> (r: Option<usize>)
    requires
        sh@ == spec_shape(b),
        at_tag(tstate(b, i as nat), sk),
        top as nat == top_end(sk, b.len()),
        i < top,
        sk.len() < DMAX,
        tag == 0xa1,
    ensures
        match r {
            None => match spec_wrap(b, i as int, tag, inner) {
                None => true,
                Some(e) => e > top,
            },
            Some(e) => spec_wrap(b, i as int, tag, inner) == Some(e as int) && e <= top,
        },
{
    proof {
        lemma_desc_tags();
    }
    let Some((s, e)) = lay_expect(sh, i, tag, top, Ghost(b), Ghost(sk)) else {
        return None;
    };
    if s >= e {
        proof {
            lemma_tlv_adv(b, s as int);
        }
        return None;
    }
    let Some((_, ie)) = lay_expect(sh, s, inner, e, Ghost(b), Ghost(sk.push(e as nat))) else {
        return None;
    };
    if ie == e {
        Some(e)
    } else {
        None
    }
}

/// `spec_ec_tail`, from the shape, at `p` within the ECPrivateKey ending at `ee` (the pass at a tag at `p`).
fn lay_ec_tail(sh: &[u8], p: usize, ee: usize, Ghost(b): Ghost<Seq<u8>>, Ghost(sk): Ghost<Seq<nat>>) -> (r: (
    bool,
    Ghost<nat>,
))
    requires
        sh@ == spec_shape(b),
        p <= ee,
        ee as nat == top_end(sk, b.len()),
        ee as nat <= b.len(),
        sk.len() == 3,
        p < ee ==> at_tag(tstate(b, p as nat), sk),
    ensures
        r.0 == spec_ec_tail(b, p as int, ee as int),
        r.1@ <= 8,
{
    let (p1, Ghost(w)) = if p < ee && sh[p] == 0xa0 {
        lay_p256_oid(sh, p, 0xa0, ee, Ghost(b), Ghost(sk))
    } else {
        (Some(p), Ghost(0))
    };
    let Some(q1) = p1 else {
        return (false, Ghost(w));
    };
    proof {
        if q1 < ee {
            lemma_closed_keep(sk, q1 as nat);
        }
    }
    let p2 = if q1 < ee && sh[q1] == 0xa1 {
        lay_wrap(sh, q1, 0xa1, 0x03, ee, Ghost(b), Ghost(sk))
    } else {
        Some(q1)
    };
    match p2 {
        Some(x) => (x == ee, Ghost(w)),
        None => (false, Ghost(w)),
    }
}

/// RFC 5915 §3 ECPrivateKey in the OCTET STRING content `[ks, ke)`, from the shape: the version octet's position and the
/// scalar's start. `spec_ec` is the scalar when that octet is 1.
fn lay_ec(sh: &[u8], ks: usize, ke: usize, Ghost(b): Ghost<Seq<u8>>, Ghost(sk): Ghost<Seq<nat>>) -> (r: (
    Option<(usize, usize)>,
    Ghost<nat>,
))
    requires
        sh@ == spec_shape(b),
        ks <= ke,
        sk.len() == 1,
        ke <= sk[0],
        ke as nat <= b.len(),
        ks < ke ==> at_tag(tstate(b, ks as nat), sk.push(ke as nat)),
    ensures
        r.1@ <= 8,
        match r.0 {
            None => spec_ec(b, ks as int, ke as int) is None,
            Some((v, d)) => v < d && d + 32 <= ke && spec_ec(b, ks as int, ke as int) == (if b[v as int] == 1 {
                Some(b.subrange(d as int, d + 32))
            } else {
                None
            }),
        },
{
    proof {
        lemma_desc_tags();
        lemma_tlv_adv(b, ks as int);
    }
    if ks >= ke {
        return (None, Ghost(0));
    }
    let ghost s2 = sk.push(ke as nat);
    let Some((es, ee)) = lay_expect(sh, ks, 0x30, ke, Ghost(b), Ghost(s2)) else {
        return (None, Ghost(0));
    };
    if ee != ke {
        return (None, Ghost(0));
    }
    let ghost s3 = s2.push(ee as nat);
    proof {
        lemma_tlv_adv(b, es as int);
    }
    if es >= ee {
        proof {
            match spec_int_is(b, es as int, 1) {
                None => {},
                Some(ve) => {
                    lemma_tlv_adv(b, ve);
                    match spec_expect(b, ve, 0x04) {
                        None => {},
                        Some((ds, de)) => lemma_ec_tail_past(b, de, ee as int),
                    }
                },
            }
        }
        return (None, Ghost(0));
    }
    let Some((vs, ve)) = lay_expect(sh, es, 2, ee, Ghost(b), Ghost(s3)) else {
        proof {
            match spec_int_is(b, es as int, 1) {
                None => {},
                Some(ve) => {
                    lemma_tlv_adv(b, ve);
                    match spec_expect(b, ve, 0x04) {
                        None => {},
                        Some((ds, de)) => lemma_ec_tail_past(b, de, ee as int),
                    }
                },
            }
        }
        return (None, Ghost(0));
    };
    if ve - vs != 1 {
        return (None, Ghost(0));
    }
    proof {
        lemma_tlv_adv(b, ve as int);
    }
    if ve >= ee {
        proof {
            match spec_expect(b, ve as int, 0x04) {
                None => {},
                Some((ds, de)) => lemma_ec_tail_past(b, de, ee as int),
            }
        }
        return (None, Ghost(0));
    }
    proof {
        lemma_closed_keep(s3, ve as nat);
    }
    let Some((ds, de)) = lay_expect(sh, ve, 4, ee, Ghost(b), Ghost(s3)) else {
        proof {
            match spec_expect(b, ve as int, 0x04) {
                None => {},
                Some((ds, de)) => lemma_ec_tail_past(b, de, ee as int),
            }
        }
        return (None, Ghost(0));
    };
    if de - ds != 32 {
        return (None, Ghost(0));
    }
    proof {
        if de < ee {
            lemma_closed_keep(s3, de as nat);
        }
    }
    let (tail, Ghost(w)) = lay_ec_tail(sh, de, ee, Ghost(b), Ghost(s3));
    if !tail {
        return (None, Ghost(w));
    }
    (Some((vs, ds)), Ghost(w))
}

/// RFC 8017 A.1.2 RSAPrivateKey in the OCTET STRING content `[ks, ke)`, from the shape: the ranges of n, e, d, p, q.
fn lay_rsa(sh: &[u8], ks: usize, ke: usize, Ghost(b): Ghost<Seq<u8>>, Ghost(sk): Ghost<Seq<nat>>) -> (r: (
    Option<[(usize, usize); 5]>,
    Ghost<nat>,
))
    requires
        sh@ == spec_shape(b),
        ks <= ke,
        sk.len() == 1,
        ke <= sk[0],
        ke as nat <= b.len(),
        ks < ke ==> at_tag(tstate(b, ks as nat), sk.push(ke as nat)),
    ensures
        r.1@ <= 8,
        match r.0 {
            None => spec_rsa(b, ks as int, ke as int) is None,
            Some(x) => spec_rsa(b, ks as int, ke as int) == lay8_key(Lay8::Rsa { r: x }, b) && lay8_in(
                Lay8::Rsa { r: x },
                b.len(),
            ),
        },
{
    proof {
        lemma_desc_tags();
        lemma_tlv_adv(b, ks as int);
    }
    if ks >= ke {
        return (None, Ghost(0));
    }
    let ghost s2 = sk.push(ke as nat);
    let Some((es, ee)) = lay_expect(sh, ks, 0x30, ke, Ghost(b), Ghost(s2)) else {
        return (None, Ghost(0));
    };
    if ee != ke {
        return (None, Ghost(0));
    }
    let ghost s3 = s2.push(ee as nat);
    proof {
        lemma_tlv_adv(b, es as int);
    }
    if es >= ee {
        proof {
            match spec_int_is(b, es as int, 0) {
                None => {},
                Some(ve) => {
                    lemma_tlv_adv(b, es as int);
                    lemma_ints_mono(b, ve, 8, Seq::empty());
                },
            }
        }
        return (None, Ghost(0));
    }
    let Some((vs, ve)) = lay_expect(sh, es, 2, ee, Ghost(b), Ghost(s3)) else {
        proof {
            match spec_int_is(b, es as int, 0) {
                None => {},
                Some(ve) => lemma_ints_mono(b, ve, 8, Seq::empty()),
            }
        }
        return (None, Ghost(0));
    };
    // the version is 0: the shape keeps an INTEGER's first octet's class, which is 0 exactly for 0
    if ve - vs != 1 || sh[vs] != 0 {
        return (None, Ghost(0));
    }
    proof {
        if ve < ee {
            lemma_closed_keep(s3, ve as nat);
        }
    }
    let mut ms: [(usize, usize); 5] = [(0, 0); 5];
    let mut pos = ve;
    let mut k: usize = 0;
    proof {
        assert(Seq::new(0, |j: int| (0int, 0int)) =~= Seq::<(int, int)>::empty());
    }
    let ghost acc0 = Seq::<(int, int)>::empty();
    let ghost mut work: nat = 0;
    let ghost mut acc = acc0;
    while k < 8
        invariant
            k <= 8,
            work == k,
            ve <= pos <= ee,
            ee == ke,
            ee as nat <= b.len(),
            sh@ == spec_shape(b),
            s3 == sk.push(ke as nat).push(ee as nat),
            sk.len() == 1,
            ke <= sk[0],
            top_end(s3, b.len()) == ee as nat,
            pos < ee ==> at_tag(tstate(b, pos as nat), s3),
            spec_rsa(b, ks as int, ke as int) == match spec_ints(b, pos as int, 8 - k as int, acc) {
                Some((r, end)) => if end == ee {
                    Some(
                        SpecKeyDer::Rsa {
                            n: b.subrange(r[0].0, r[0].1),
                            e: b.subrange(r[1].0, r[1].1),
                            d: b.subrange(r[2].0, r[2].1),
                            p: b.subrange(r[3].0, r[3].1),
                            q: b.subrange(r[4].0, r[4].1),
                        },
                    )
                } else {
                    None
                },
                None => None,
            },
            acc.len() == k,
            forall|j: int| 0 <= j < k && j < 5 ==> acc[j] == (#[trigger] ms[j].0 as int, ms[j].1 as int),
            forall|j: int| 0 <= j < k && j < 5 ==> (#[trigger] ms[j]).0 <= ms[j].1 <= ee,
        decreases 8 - k,
    {
        proof {
            work = work + 1;
        }
        if pos >= ee {
            proof {
                lemma_ints_mono(b, pos as int, 8 - k as int, acc);
            }
            return (None, Ghost(work));
        }
        let Some((m, e)) = lay_int(sh, pos, ee, Ghost(b), Ghost(s3)) else {
            proof {
                reveal_with_fuel(spec_ints, 2);
                match spec_int(b, pos as int) {
                    None => {},
                    Some((m2, e2)) => lemma_ints_mono(b, e2, 7 - k as int, acc.push((m2, e2))),
                }
            }
            return (None, Ghost(work));
        };
        proof {
            reveal_with_fuel(spec_ints, 2);
            if e < ee {
                lemma_closed_keep(s3, e as nat);
            }
        }
        if k < 5 {
            ms[k] = (m, e);
        }
        proof {
            acc = acc.push((m as int, e as int));
        }
        pos = e;
        k += 1;
    }
    proof {
        assert(spec_ints(b, pos as int, 0, acc) == Some((acc, pos as int)));
    }
    if pos != ee {
        return (None, Ghost(work));
    }
    (Some(ms), Ghost(work))
}

/// `spec_alg` of the AlgorithmIdentifier content `[s, e)`, from the shape.
fn lay_alg(sh: &[u8], s: usize, e: usize, Ghost(b): Ghost<Seq<u8>>, Ghost(sk): Ghost<Seq<nat>>) -> (r: (
    Option<Alg>,
    Ghost<nat>,
))
    requires
        sh@ == spec_shape(b),
        s <= e,
        sk.len() == 1,
        e < sk[0],
        e as nat <= b.len(),
        s < e ==> at_tag(tstate(b, s as nat), sk.push(e as nat)),
    ensures
        r.0 == spec_alg(b, s as int, e as int),
        r.1@ <= 16,
{
    proof {
        lemma_desc_tags();
        lemma_tlv_adv(b, s as int);
    }
    if s >= e {
        return (None, Ghost(0));
    }
    let ghost s2 = sk.push(e as nat);
    let Some((os, oe)) = lay_expect(sh, s, 0x06, e, Ghost(b), Ghost(s2)) else {
        return (None, Ghost(0));
    };
    proof {
        assert(sh@.subrange(os as int, oe as int) =~= b.subrange(os as int, oe as int));
        if oe < e {
            lemma_closed_keep(s2, oe as nat);
        }
    }
    if oe != e {
        match lay_tlv(sh, oe, e, Ghost(b), Ghost(s2)) {
            Some((_, _, pe)) => if pe != e {
                return (None, Ghost(0));
            },
            None => {
                return (None, Ghost(0));
            },
        }
    }
    let ec: [u8; 7] = [0x2a, 0x86, 0x48, 0xce, 0x3d, 2, 1];
    let rsa: [u8; 9] = [0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 1, 1, 1];
    proof {
        assert(ec@ =~= oid_ec());
        assert(rsa@ =~= oid_rsa());
    }
    let ghost mut work: nat = 0;
    let (is_ec, Ghost(w0)) = bytes_eq(sh, os, oe, &ec);
    proof {
        work = work + w0;
    }
    if is_ec {
        let p256 = if oe < e {
            let (x, Ghost(w1)) = lay_oid_p256(sh, oe, e, Ghost(b), Ghost(s2));
            proof {
                work = work + w1;
            }
            x
        } else {
            false
        };
        if p256 {
            return (Some(Alg::Ec), Ghost(work));
        } else {
            return (Some(Alg::Other), Ghost(work));
        }
    }
    let (is_rsa, Ghost(w2)) = bytes_eq(sh, os, oe, &rsa);
    proof {
        work = work + w2;
    }
    if is_rsa {
        let null = oe == e || match lay_expect(sh, oe, 0x05, e, Ghost(b), Ghost(s2)) {
            Some((ps, pe)) => ps == pe && pe == oe + 2,
            None => false,
        };
        if null {
            (Some(Alg::Rsa), Ghost(work))
        } else {
            (Some(Alg::Other), Ghost(work))
        }
    } else {
        (Some(Alg::Other), Ghost(work))
    }
}

/// The PrivateKeyInfo's frame (RFC 5208 §5), read from the shape: the AlgorithmIdentifier's content `[as_, ae)` and the
/// privateKey's `[ks, ke)`, the version 0 and the attributes checked; `spec_pkcs8` is `spec_frame`'s continuation.
pub open spec fn spec_frame(b: Seq<u8>) -> Option<(int, int, int, int)> {
    match spec_expect(b, 0, 0x30) {
        Some((s0, e0)) => if e0 != b.len() {
            None
        } else {
            match spec_int_is(b, s0, 0) {
                Some(ve) => match spec_expect(b, ve, 0x30) {
                    Some((as_, ae)) => match spec_expect(b, ae, 0x04) {
                        Some((ks, ke)) => if !(ke == e0 || match spec_expect(b, ke, 0xa0) {
                            Some((_, ae2)) => ae2 == e0,
                            None => false,
                        }) {
                            None
                        } else {
                            Some((as_, ae, ks, ke))
                        },
                        None => None,
                    },
                    None => None,
                },
                None => None,
            }
        },
        None => None,
    }
}

proof fn lemma_frame(b: Seq<u8>)
    ensures
        spec_pkcs8(b) == match spec_frame(b) {
            None => None,
            Some((as_, ae, ks, ke)) => match spec_alg(b, as_, ae) {
                None => None,
                Some(Alg::Ec) => match spec_ec(b, ks, ke) {
                    Some(d) => Some(SpecKeyDer::P256 { d }),
                    None => None,
                },
                Some(Alg::Rsa) => spec_rsa(b, ks, ke),
                Some(Alg::Other) => Some(SpecKeyDer::Other),
            },
        },
{
}

fn pkcs8_frame(sh: &[u8], Ghost(b): Ghost<Seq<u8>>) -> (r: Option<(usize, usize, usize, usize)>)
    requires
        sh@ == spec_shape(b),
    ensures
        match r {
            None => spec_frame(b) is None,
            Some((as_, ae, ks, ke)) => {
                &&& spec_frame(b) == Some((as_ as int, ae as int, ks as int, ke as int))
                &&& as_ <= ae < b.len() && ks <= ke <= b.len()
                &&& as_ < ae ==> at_tag(tstate(b, as_ as nat), seq![b.len(), ae as nat])
                &&& ks < ke ==> at_tag(tstate(b, ks as nat), seq![b.len(), ke as nat])
            },
        },
{
    hide(spec_tlv);
    let len = sh.len();
    proof {
        lemma_desc_tags();
        lemma_tstate_zero(b);
        lemma_tlv_adv(b, 0);
    }
    if len == 0 {
        return None;
    }
    let ghost s0k = Seq::<nat>::empty();
    let Some((s0, e0)) = lay_expect(sh, 0, 0x30, len, Ghost(b), Ghost(s0k)) else {
        return None;
    };
    if e0 != len {
        return None;
    }
    let ghost s1 = s0k.push(e0 as nat);
    proof {
        lemma_tlv_adv(b, s0 as int);
        assert(s1 =~= seq![b.len()]);
    }
    if s0 >= e0 {
        return None;
    }
    let Some((vs, ve)) = lay_expect(sh, s0, 2, e0, Ghost(b), Ghost(s1)) else {
        return None;
    };
    if ve - vs != 1 || sh[vs] != 0 {
        return None;
    }
    proof {
        lemma_tlv_adv(b, ve as int);
    }
    if ve >= e0 {
        return None;
    }
    proof {
        lemma_closed_keep(s1, ve as nat);
    }
    let Some((as_, ae)) = lay_expect(sh, ve, 0x30, e0, Ghost(b), Ghost(s1)) else {
        return None;
    };
    proof {
        lemma_tlv_adv(b, ae as int);
    }
    if ae >= e0 {
        return None;
    }
    proof {
        lemma_closed_keep(s1, ae as nat);
    }
    let Some((ks, ke)) = lay_expect(sh, ae, 4, e0, Ghost(b), Ghost(s1)) else {
        return None;
    };
    if ke != e0 {
        proof {
            lemma_closed_keep(s1, ke as nat);
        }
        match lay_expect(sh, ke, 0xa0, e0, Ghost(b), Ghost(s1)) {
            Some((_, ae2)) => if ae2 != e0 {
                return None;
            },
            None => {
                return None;
            },
        }
    }
    proof {
        assert(s1.push(ae as nat) =~= seq![b.len(), ae as nat]);
        assert(s1.push(ke as nat) =~= seq![b.len(), ke as nat]);
    }
    Some((as_, ae, ks, ke))
}

/// RFC 5208 §5 PrivateKeyInfo, read from the shape `sh` of `b` (the parse branches on `sh` only): the key's layout.
pub fn pkcs8_lay(sh: &[u8], Ghost(b): Ghost<Seq<u8>>) -> (r: (Option<Lay8>, Ghost<nat>))
    requires
        sh@ == spec_shape(b),
    ensures
        r.1@ <= 24,
        match r.0 {
            None => spec_pkcs8(b) is None,
            Some(l) => spec_pkcs8(b) == lay8_key(l, b) && lay8_in(l, b.len()),
        },
{
    hide(spec_tlv);
    hide(spec_expect);
    hide(spec_pkcs8);
    hide(spec_frame);
    hide(spec_rsa);
    hide(spec_ec);
    hide(spec_alg);
    proof {
        lemma_frame(b);
    }
    let Some((as_, ae, ks, ke)) = pkcs8_frame(sh, Ghost(b)) else {
        return (None, Ghost(0));
    };
    let ghost s1 = seq![b.len()];
    proof {
        assert(s1.push(ae as nat) =~= seq![b.len(), ae as nat]);
        assert(s1.push(ke as nat) =~= seq![b.len(), ke as nat]);
    }
    let (alg, Ghost(w0)) = lay_alg(sh, as_, ae, Ghost(b), Ghost(s1));
    match alg {
        None => (None, Ghost(w0)),
        Some(Alg::Ec) => {
            let (x, Ghost(w1)) = lay_ec(sh, ks, ke, Ghost(b), Ghost(s1));
            match x {
                Some((v, d)) => (Some(Lay8::P256 { v, d }), Ghost(w0 + w1)),
                None => (None, Ghost(w0 + w1)),
            }
        },
        Some(Alg::Rsa) => {
            let (x, Ghost(w1)) = lay_rsa(sh, ks, ke, Ghost(b), Ghost(s1));
            match x {
                Some(x) => (Some(Lay8::Rsa { r: x }), Ghost(w0 + w1)),
                None => (None, Ghost(w0 + w1)),
            }
        },
        Some(Alg::Other) => (Some(Lay8::Other), Ghost(w0)),
    }
}

/// `b[s..e]` into `v`, sized to it: a copy at public positions (CT: the octets are only moved).
#[ct::secret(b, v)]
#[ct::public(s, e)]
pub fn copy_at_into(b: &[u8], s: usize, e: usize, v: &mut [u8]) -> (r: Ghost<nat>)
    requires
        s <= e <= b@.len(),
        b@.len() <= MAX_DER,
        old(v)@.len() == e - s,
    ensures
        final(v)@ == b@.subrange(s as int, e as int),
        r@ == e - s,
{
    // one up-front check (`b[s..s + n]`), then a copy whose trip count is the one length both slices share: no
    // per-byte bounds checks, so no saturating trip-count arithmetic (COORD-CT39)
    let n = v.len();
    // the offset at 32 bits (`MAX_DER` < 2^32): `s + n` cannot wrap, so its carry check carries no fact (COORD-CT39)
    let s = s as u32 as usize;
    let src = vstd::slice::slice_subrange(b, s, s + n);
    let ghost mut work: nat = 0;
    let mut j: usize = 0;
    while j < n
        invariant
            j <= n,
            n == e - s,
            v@.len() == n,
            src@ == b@.subrange(s as int, e as int),
            src@.len() == n,
            s + n <= b@.len(),
            v@.take(j as int) == src@.take(j as int),
            work == j,
        decreases n - j,
    {
        proof {
            work = work + 1;
        }
        let ghost v0 = v@;
        // each octet read and written out of line at its absolute offset, against its own slice's length: CT-ASM carries
        // neither src's relation to b nor v's to `n` across the calls
        crypto::bytes::byte_put(v, j, crypto::bytes::byte_at(b, s + j));
        proof {
            assert(v@.take(j + 1) =~= v0.take(j as int).push(src@[j as int]));
            assert(src@.take(j + 1) =~= src@.take(j as int).push(src@[j as int]));
        }
        j += 1;
    }
    proof {
        assert(v@.take(n as int) =~= v@);
        assert(src@.take(n as int) =~= src@);
    }
    Ghost(work)
}

/// `pkcs8_fill_into`'s work: the octets it copies.
pub open spec fn c_pkcs8_fill(l: Lay8) -> nat {
    match l {
        Lay8::Rsa { r } => ((r[0].1 - r[0].0) + (r[1].1 - r[1].0) + (r[2].1 - r[2].0) + (r[3].1 - r[3].0) + (r[4].1
            - r[4].0)) as nat,
        Lay8::P256 { v, d } => 32,
        Lay8::Other => 0,
    }
}

/// The key `pkcs8_fill_into` gives: the RSA integers it copied into `n`..`q`, or the P-256 scalar `x` it returned.
pub open spec fn fill_view(l: Lay8, x: Seq<u8>, n: Seq<u8>, e: Seq<u8>, d: Seq<u8>, p: Seq<u8>, q: Seq<u8>) -> SpecKeyDer {
    match l {
        Lay8::Rsa { r } => SpecKeyDer::Rsa { n, e, d, p, q },
        Lay8::P256 { v, d } => SpecKeyDer::P256 { d: x },
        Lay8::Other => SpecKeyDer::Other,
    }
}

/// The lengths of an RSA layout's five ranges (0 for the other layouts): the buffers `pkcs8_fill_into` fills.
pub open spec fn fill_lens(l: Lay8) -> Seq<int> {
    match l {
        Lay8::Rsa { r } => seq![r[0].1 - r[0].0, r[1].1 - r[1].0, r[2].1 - r[2].0, r[3].1 - r[3].0, r[4].1 - r[4].0],
        _ => seq![0int, 0, 0, 0, 0],
    }
}

/// The key's octets at the layout's positions (a CT root: `b` secret, the layout public; CTASM-R17, no allocation): an
/// RSA key's five integers into `n`..`q`, sized to them, a P-256 scalar returned; and the accept bit: the
/// ECPrivateKey's version octet is 1 (RFC 5915 §3), the one content check the shape does not settle.
#[ct::secret(b, n, e, d, p, q)]
#[ct::public(l)]
#[inline(never)]
pub fn pkcs8_fill_into(
    l: &Lay8,
    b: &[u8],
    n: &mut [u8],
    e: &mut [u8],
    d: &mut [u8],
    p: &mut [u8],
    q: &mut [u8],
) -> (r: (bool, [u8; 32], Ghost<nat>))
    requires
        lay8_in(*l, b@.len()),
        b@.len() <= MAX_DER,
        old(n)@.len() == fill_lens(*l)[0],
        old(e)@.len() == fill_lens(*l)[1],
        old(d)@.len() == fill_lens(*l)[2],
        old(p)@.len() == fill_lens(*l)[3],
        old(q)@.len() == fill_lens(*l)[4],
    ensures
        r.0 == (lay8_key(*l, b@) is Some),
        r.0 ==> lay8_key(*l, b@) == Some(fill_view(*l, r.1@, final(n)@, final(e)@, final(d)@, final(p)@, final(q)@)),
        r.2@ == c_pkcs8_fill(*l),
{
    let mut x: [u8; 32] = [0; 32];
    match l {
        Lay8::Rsa { r } => {
            let Ghost(w0) = copy_at_into(b, r[0].0, r[0].1, n);
            let Ghost(w1) = copy_at_into(b, r[1].0, r[1].1, e);
            let Ghost(w2) = copy_at_into(b, r[2].0, r[2].1, d);
            let Ghost(w3) = copy_at_into(b, r[3].0, r[3].1, p);
            let Ghost(w4) = copy_at_into(b, r[4].0, r[4].1, q);
            (true, x, Ghost(w0 + w1 + w2 + w3 + w4))
        },
        Lay8::P256 { v, d: dd } => {
            let ok = b[*v] == 1;
            let dd = *dd;
            let _bl = b.len();
            let ghost mut work: nat = 0;
            // one check (`b[dd..dd + 32]`), then constant offsets into a 32-byte slice (COORD-CT39)
            let dd = dd as u32 as usize;
            let src = vstd::slice::slice_subrange(b, dd, dd + 32);
            let mut k: usize = 0;
            while k < 32
                invariant
                    k <= 32,
                    work == k,
                    _bl == b@.len(),
                    dd + 32 <= _bl,
                    src@ == b@.subrange(dd as int, dd + 32),
                    forall|m: int| 0 <= m < k ==> x@[m] == b@[dd + m],
                decreases 32 - k,
            {
                proof {
                    work = work + 1;
                }
                x[k] = src[k];
                k += 1;
            }
            proof {
                assert(x@ =~= b@.subrange(dd as int, dd + 32));
            }
            (ok, x, Ghost(work))
        },
        Lay8::Other => (true, x, Ghost(0)),
    }
}

/// A DER string longer than `MAX_DER` is no PrivateKeyInfo (its one element is at most that long).
proof fn lemma_pkcs8_long(b: Seq<u8>)
    requires
        b.len() > MAX_DER,
    ensures
        spec_pkcs8(b) is None,
{
    lemma_tlv_adv(b, 0);
}

/// An INTEGER's magnitude starts past `i` and ends with the element.
proof fn lemma_int_adv(b: Seq<u8>, i: int)
    ensures
        match spec_int(b, i) {
            Some((m, e)) => i < m <= e,
            None => true,
        },
{
}

/// `lemma_ints_ord`'s step on plain sequences: the tail's ranges (after `acc.push((m, e))`) extend to `acc`'s.
proof fn lemma_ints_ord_step(acc: Seq<(int, int)>, i: int, m: int, e: int, k: int, r: Seq<(int, int)>, end: int)
    requires
        k > 0,
        i < m <= e,
        r.len() == acc.len() + 1 + (k - 1),
        e <= end,
        forall|j: int| 0 <= j < acc.len() + 1 ==> r[j] == acc.push((m, e))[j],
        forall|j: int| acc.len() + 1 <= j < r.len() ==> e <= (#[trigger] r[j]).0 <= r[j].1 <= end,
        forall|j: int| acc.len() + 1 <= j < r.len() - 1 ==> (#[trigger] r[j]).1 <= r[j + 1].0,
    ensures
        r.len() == acc.len() + k,
        i <= end,
        forall|j: int| 0 <= j < acc.len() ==> r[j] == acc[j],
        forall|j: int| acc.len() <= j < r.len() ==> i <= (#[trigger] r[j]).0 <= r[j].1 <= end,
        forall|j: int| acc.len() <= j < r.len() - 1 ==> (#[trigger] r[j]).1 <= r[j + 1].0,
{
    let n = acc.len() as int;
    assert(r[n] == (m, e));
    assert forall|j: int| 0 <= j < n implies r[j] == acc[j] by {
        assert(r[j] == acc.push((m, e))[j]);
    }
    assert forall|j: int| n <= j < r.len() implies i <= (#[trigger] r[j]).0 <= r[j].1 <= end by {
        if j > n {
            assert(e <= r[j].0);
        }
    }
    assert forall|j: int| n <= j < r.len() - 1 implies (#[trigger] r[j]).1 <= r[j + 1].0 by {
        if j == n {
            assert(r[j + 1].0 >= e);
        }
    }
}

/// `k` INTEGERs from `i` on: the ranges after `acc` lie in order in `[i, end]`.
#[verifier::spinoff_prover]
proof fn lemma_ints_ord(b: Seq<u8>, i: int, k: int, acc: Seq<(int, int)>)
    requires
        k >= 0,
    ensures
        match spec_ints(b, i, k, acc) {
            Some((r, end)) => {
                &&& r.len() == acc.len() + k
                &&& i <= end
                &&& forall|j: int| 0 <= j < acc.len() ==> r[j] == acc[j]
                &&& forall|j: int| acc.len() <= j < r.len() ==> i <= (#[trigger] r[j]).0 <= r[j].1 <= end
                &&& forall|j: int| acc.len() <= j < r.len() - 1 ==> (#[trigger] r[j]).1 <= r[j + 1].0
            },
            None => true,
        },
    decreases k,
{
    if k > 0 {
        lemma_tlv_adv(b, i);
        lemma_int_adv(b, i);
        lemma_ints_mono(b, i, k, acc);
        match spec_int(b, i) {
            Some((m, e)) => {
                let a2 = acc.push((m, e));
                lemma_ints_ord(b, e, k - 1, a2);
                assert(spec_ints(b, i, k, acc) == spec_ints(b, e, k - 1, a2));
                match spec_ints(b, e, k - 1, a2) {
                    Some((r, end)) => lemma_ints_ord_step(acc, i, m, e, k, r, end),
                    None => {},
                }
            },
            None => {},
        }
    }
}

/// An RSA key's five kept integers take at most the octets of the DER string holding them.
pub proof fn lemma_pkcs8_size(b: Seq<u8>)
    ensures
        match spec_pkcs8(b) {
            Some(SpecKeyDer::Rsa { n, e, d, p, q }) => n.len() + e.len() + d.len() + p.len() + q.len() <= b.len(),
            _ => true,
        },
{
    lemma_frame(b);
    match spec_frame(b) {
        Some((as_, ae, ks, ke)) => {
            lemma_tlv_adv(b, 0);
            lemma_tlv_adv(b, ks);
            match spec_expect(b, ks, 0x30) {
                Some((es, ee)) => match spec_int_is(b, es, 0) {
                    Some(ve) => {
                        lemma_tlv_adv(b, es);
                        lemma_ints_ord(b, ve, 8, Seq::empty());
                        match spec_ints(b, ve, 8, Seq::empty()) {
                            Some((r, end)) => {
                                assert(r[0].1 <= r[1].0 && r[1].1 <= r[2].0 && r[2].1 <= r[3].0 && r[3].1 <= r[4].0);
                                assert(r[4].1 <= end);
                            },
                            None => {},
                        }
                    },
                    None => {},
                },
                None => {},
            }
        },
        None => {},
    }
}

/// Zeroed buffers of `fill_lens(l)` (`pkcs8_fill_into`'s).
fn fill_bufs(l: &Lay8) -> (r: (Vec<u8>, Vec<u8>, Vec<u8>, Vec<u8>, Vec<u8>))
    requires
        l is Rsa ==> l->r[0].0 <= l->r[0].1 && l->r[1].0 <= l->r[1].1 && l->r[2].0 <= l->r[2].1 && l->r[3].0 <= l->r[3].1
            && l->r[4].0 <= l->r[4].1,
    ensures
        r.0@.len() == fill_lens(*l)[0],
        r.1@.len() == fill_lens(*l)[1],
        r.2@.len() == fill_lens(*l)[2],
        r.3@.len() == fill_lens(*l)[3],
        r.4@.len() == fill_lens(*l)[4],
{
    let (ln, le, ld, lp, lq) = match l {
        Lay8::Rsa { r } => (r[0].1 - r[0].0, r[1].1 - r[1].0, r[2].1 - r[2].0, r[3].1 - r[3].0, r[4].1 - r[4].0),
        _ => (0, 0, 0, 0, 0),
    };
    (vec![0u8; ln], vec![0u8; le], vec![0u8; ld], vec![0u8; lp], vec![0u8; lq])
}

/// The key of `fill_view` from `pkcs8_fill_into`'s buffers and scalar.
fn fill_key(l: &Lay8, x: [u8; 32], n: Vec<u8>, e: Vec<u8>, d: Vec<u8>, p: Vec<u8>, q: Vec<u8>) -> (k: KeyDer)
    ensures
        k@ == fill_view(*l, x@, n@, e@, d@, p@, q@),
{
    match l {
        Lay8::Rsa { .. } => KeyDer::Rsa { n, e, d, p, q },
        Lay8::P256 { .. } => KeyDer::P256 { d: x },
        Lay8::Other => KeyDer::Other,
    }
}

/// `spec_pkcs8`: the shape pass (`der_shape`, a CT root), the parse on the shape (`pkcs8_lay`, public), the copies
/// (`pkcs8_fill_into`, a CT root); the one branch on a secret is on the fill's accept bit. The work is linear in `b`'s length
/// (der_shape's 25 per octet, the layout's constant, the fill's copies), and an RSA key's integers fit in `b`.
pub fn pkcs8(b: &[u8]) -> (r: (Option<KeyDer>, Ghost<nat>))
    ensures
        match r.0 {
            None => spec_pkcs8(b@) is None,
            Some(v) => spec_pkcs8(b@) == Some(v@),
        },
        match r.0 {
            Some(KeyDer::Rsa { n, e, d, p, q }) => n@.len() + e@.len() + d@.len() + p@.len() + q@.len() <= b@.len(),
            _ => true,
        },
        r.1@ <= 26 * b@.len() + 24,
{
    if b.len() as u64 > MAX_DER {
        proof {
            lemma_pkcs8_long(b@);
        }
        return (None, Ghost(0));
    }
    let (sh, Ghost(w0)) = der_shape(b);
    let (lay, Ghost(w1)) = pkcs8_lay(sh.as_slice(), Ghost(b@));
    let Some(l) = lay else {
        return (None, Ghost(w0 + w1));
    };
    // the fill's buffers at the layout's public lengths (the root allocates nothing, CTASM-R17); the root's accept bit is
    // branched on here, not passed through a wrapper's tuple beside the key
    let (mut n, mut e, mut d, mut p, mut q) = fill_bufs(&l);
    let (ok, x, Ghost(w2)) = pkcs8_fill_into(
        &l,
        b,
        n.as_mut_slice(),
        e.as_mut_slice(),
        d.as_mut_slice(),
        p.as_mut_slice(),
        q.as_mut_slice(),
    );
    let mut k = fill_key(&l, x, n, e, d, p, q);
    proof {
        lemma_pkcs8_size(b@);
        assert(w2 <= b@.len()) by {
            match l {
                Lay8::Rsa { r } => {
                    assert(lay8_key(l, b@) == Some(k@));
                },
                _ => {},
            }
        }
    }
    if !ok {
        // only an ECPrivateKey's version can be refused here: its scalar is forgotten (tr-43)
        if let KeyDer::P256 { d } = &mut k {
            byteq::wipe::wipe32(d);
            assert(d@ == byteq::wipe::zeroed(32));
        }
        return (None, Ghost(w0 + w1 + w2));
    }
    (Some(k), Ghost(w0 + w1 + w2))
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::load::{addr::addr, args::args, pem::pem};

    #[test]
    fn key_and_cert_files() {
        let k = std::fs::read("../os/tests/data/key.pem").unwrap();
        let blocks = pem(&k).0.unwrap();
        assert_eq!(blocks.len(), 1);
        assert!(matches!(pkcs8(&blocks[0].der).0, Some(KeyDer::P256 { .. })));
        let c = std::fs::read("../os/tests/data/cert.pem").unwrap();
        assert!(!pem(&c).0.unwrap().is_empty());
    }

    #[test]
    fn addr_and_args() {
        assert_eq!(addr(b"127.0.0.1:4433", Tracked::assume_new()).unwrap().b[0], 4);
        assert_eq!(addr(b"[::1]:443", Tracked::assume_new()).unwrap().b[16], 1);
        assert!(addr(b"01.0.0.1:1", Tracked::assume_new()).is_none() && addr(b"[1::2::3]:1", Tracked::assume_new()).is_none());
        let a: Vec<Vec<u8>> = ["--key", "k", "--cert", "c", "x"].iter().map(|s| s.as_bytes().to_vec()).collect();
        let r = args(&a).0.unwrap();
        assert_eq!((r.cert, r.key, r.addr), (3, 1, Some(4)));
    }
}
