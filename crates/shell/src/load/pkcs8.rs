//! The private key: RFC 5208 §5 PrivateKeyInfo with RFC 5915 §3 ECPrivateKey (id-ecPublicKey, prime256v1) and
//! RFC 8017 A.1.2 RSAPrivateKey (rsaEncryption). Any other well-formed algorithm is `Other`; malformed input is `None`.
//! Every octet is read a bounded number of times (O(d)).
//! - id-ecPublicKey with parameters other than the OID prime256v1, and rsaEncryption with parameters other than NULL,
//!   are well-formed but unsupported: `Other` (the loader's reason is "unsupported", not "malformed").
use crate::load::der::*;
use crate::load::pem::copy;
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
#[derive(Clone, Copy, PartialEq, Eq)]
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

proof fn lemma_tlv_in(b: Seq<u8>, i: int)
    ensures
        match spec_tlv(b, i) {
            Some((t, s, e)) => 0 <= s <= e <= b.len(),
            None => true,
        },
{
}

/// `expect` with the range known to lie in `b`.
fn expect_in(b: &[u8], i: usize, tag: u8) -> (r: Option<(usize, usize)>)
    ensures
        match r {
            None => spec_expect(b@, i as int, tag) is None,
            Some((s, e)) => spec_expect(b@, i as int, tag) == Some((s as int, e as int)) && s <= e <= b@.len(),
        },
{
    proof {
        lemma_tlv_in(b@, i as int);
    }
    expect(b, i, tag)
}

/// `spec_int_is`.
fn int_is(b: &[u8], i: usize, v: u8) -> (r: Option<usize>)
    ensures
        match r {
            None => spec_int_is(b@, i as int, v) is None,
            Some(e) => spec_int_is(b@, i as int, v) == Some(e as int) && e <= b@.len(),
        },
{
    let Some((s, e)) = expect_in(b, i, 0x02) else {
        return None;
    };
    if e - s == 1 && b[s] == v {
        Some(e)
    } else {
        None
    }
}

/// `spec_int`.
fn int(b: &[u8], i: usize) -> (r: Option<(usize, usize)>)
    ensures
        match r {
            None => spec_int(b@, i as int) is None,
            Some((m, e)) => spec_int(b@, i as int) == Some((m as int, e as int)) && m <= e <= b@.len(),
        },
{
    let Some((s, e)) = expect_in(b, i, 0x02) else {
        return None;
    };
    match uint(b, s, e) {
        Some(m) => {
            proof {
                // spec_uint's magnitude start lies in [s, e]
                assert(s <= m <= e);
            }
            Some((m, e))
        },
        None => None,
    }
}

/// `spec_wrap`.
fn wrap(b: &[u8], i: usize, tag: u8, inner: u8) -> (r: Option<usize>)
    ensures
        match r {
            None => spec_wrap(b@, i as int, tag, inner) is None,
            Some(e) => spec_wrap(b@, i as int, tag, inner) == Some(e as int) && e <= b@.len(),
        },
{
    let Some((s, e)) = expect_in(b, i, tag) else {
        return None;
    };
    let Some((_, ie)) = expect_in(b, s, inner) else {
        return None;
    };
    if ie == e {
        Some(e)
    } else {
        None
    }
}

/// `spec_oid_p256`.
fn oid_p256_at(b: &[u8], i: usize) -> (r: Option<usize>)
    ensures
        match r {
            None => spec_oid_p256(b@, i as int) is None,
            Some(e) => spec_oid_p256(b@, i as int) == Some(e as int) && e <= b@.len(),
        },
{
    let Some((os, oe)) = expect_in(b, i, 0x06) else {
        return None;
    };
    let c: [u8; 8] = [0x2a, 0x86, 0x48, 0xce, 0x3d, 3, 1, 7];
    let eq = bytes_eq(b, os, oe, &c);
    proof {
        assert(c@ =~= oid_p256());
    }
    if eq {
        Some(oe)
    } else {
        None
    }
}

/// `spec_p256_oid`.
fn p256_oid(b: &[u8], i: usize, tag: u8) -> (r: Option<usize>)
    ensures
        match r {
            None => spec_p256_oid(b@, i as int, tag) is None,
            Some(e) => spec_p256_oid(b@, i as int, tag) == Some(e as int) && e <= b@.len(),
        },
{
    let Some((s, e)) = expect_in(b, i, tag) else {
        return None;
    };
    if oid_p256_at(b, s) == Some(e) {
        Some(e)
    } else {
        None
    }
}

/// `spec_ec_tail`.
fn ec_tail(b: &[u8], p: usize, ee: usize) -> (r: bool)
    requires
        p <= b@.len(),
        ee <= b@.len(),
    ensures
        r == spec_ec_tail(b@, p as int, ee as int),
{
    let p1 = if p < ee && b[p] == 0xa0 {
        p256_oid(b, p, 0xa0)
    } else {
        Some(p)
    };
    match p1 {
        None => false,
        Some(q1) => {
            let p2 = if q1 < ee && b[q1] == 0xa1 {
                wrap(b, q1, 0xa1, 0x03)
            } else {
                Some(q1)
            };
            match p2 {
                Some(x) => x == ee,
                None => false,
            }
        },
    }
}

/// `spec_ec`: the private scalar.
fn ec(b: &[u8], ks: usize, ke: usize) -> (r: Option<[u8; 32]>)
    requires
        ks <= ke <= b@.len(),
    ensures
        match r {
            None => spec_ec(b@, ks as int, ke as int) is None,
            Some(d) => spec_ec(b@, ks as int, ke as int) == Some(d@),
        },
{
    let Some((es, ee)) = expect_in(b, ks, 0x30) else {
        return None;
    };
    if ee != ke {
        return None;
    }
    let Some(ve) = int_is(b, es, 1) else {
        return None;
    };
    let Some((ds, de)) = expect_in(b, ve, 0x04) else {
        return None;
    };
    if de - ds != 32 || !ec_tail(b, de, ee) {
        return None;
    }
    let mut d: [u8; 32] = [0; 32];
    let mut k: usize = 0;
    while k < 32
        invariant
            k <= 32,
            ds + 32 == de,
            de <= b@.len(),
            forall|m: int| 0 <= m < k ==> d@[m] == b@[ds + m],
        decreases 32 - k,
    {
        d[k] = b[ds + k];
        k += 1;
    }
    proof {
        assert(d@ =~= b@.subrange(ds as int, de as int));
    }
    Some(d)
}

/// `spec_rsa`.
fn rsa(b: &[u8], ks: usize, ke: usize) -> (r: Option<KeyDer>)
    requires
        ks <= ke <= b@.len(),
    ensures
        match r {
            None => spec_rsa(b@, ks as int, ke as int) is None,
            Some(v) => spec_rsa(b@, ks as int, ke as int) == Some(v@),
        },
{
    let Some((es, ee)) = expect_in(b, ks, 0x30) else {
        return None;
    };
    if ee != ke {
        return None;
    }
    let Some(ve) = int_is(b, es, 0) else {
        return None;
    };
    let mut ms: [usize; 8] = [0; 8];
    let mut es_: [usize; 8] = [0; 8];
    let mut pos = ve;
    let mut k: usize = 0;
    proof {
        assert(Seq::new(0, |j: int| (ms@[j] as int, es_@[j] as int)) =~= Seq::<(int, int)>::empty());
    }
    while k < 8
        invariant
            k <= 8,
            pos <= b@.len(),
            ee == ke,
            ee <= b@.len(),
            spec_expect(b@, ks as int, 0x30) == Some((es as int, ee as int)),
            spec_int_is(b@, es as int, 0) == Some(ve as int),
            forall|j: int| 0 <= j < k ==> #[trigger] ms@[j] <= es_@[j] <= b@.len(),
            spec_ints(b@, ve as int, 8, Seq::empty()) == spec_ints(
                b@,
                pos as int,
                8 - k as int,
                Seq::new(k as nat, |j: int| (ms@[j] as int, es_@[j] as int)),
            ),
        decreases 8 - k,
    {
        let ghost old = Seq::new(k as nat, |j: int| (ms@[j] as int, es_@[j] as int));
        let Some((m, e)) = int(b, pos) else {
            proof {
                reveal_with_fuel(spec_ints, 2);
                assert(spec_ints(b@, pos as int, 8 - k as int, old) is None);
                assert(spec_ints(b@, ve as int, 8, Seq::<(int, int)>::empty()) is None);
                assert(spec_rsa(b@, ks as int, ke as int) is None);
            }
            return None;
        };
        let ghost old = Seq::new(k as nat, |j: int| (ms@[j] as int, es_@[j] as int));
        ms[k] = m;
        es_[k] = e;
        proof {
            assert(Seq::new(k as nat + 1, |j: int| (ms@[j] as int, es_@[j] as int)) =~= old.push((m as int, e as int)));
        }
        pos = e;
        k += 1;
    }
    proof {
        let acc = Seq::new(8nat, |j: int| (ms@[j] as int, es_@[j] as int));
        assert(spec_ints(b@, pos as int, 0, acc) == Some((acc, pos as int)));
    }
    if pos != ee {
        return None;
    }
    let n = copy(b, ms[0], es_[0]);
    let e = copy(b, ms[1], es_[1]);
    let d = copy(b, ms[2], es_[2]);
    let p = copy(b, ms[3], es_[3]);
    let q = copy(b, ms[4], es_[4]);
    Some(KeyDer::Rsa { n, e, d, p, q })
}

/// `spec_alg`.
fn alg(b: &[u8], s: usize, e: usize) -> (r: Option<Alg>)
    requires
        s <= e <= b@.len(),
    ensures
        r == spec_alg(b@, s as int, e as int),
{
    let Some((os, oe)) = expect_in(b, s, 0x06) else {
        return None;
    };
    if oe > e {
        return None;
    }
    if oe != e {
        match tlv(b, oe) {
            Some((_, _, pe)) => if pe != e {
                return None;
            },
            None => {
                return None;
            },
        }
    }
    let ec: [u8; 7] = [0x2a, 0x86, 0x48, 0xce, 0x3d, 2, 1];
    let rsa: [u8; 9] = [0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 1, 1, 1];
    proof {
        assert(ec@ =~= oid_ec());
        assert(rsa@ =~= oid_rsa());
    }
    if bytes_eq(b, os, oe, &ec) {
        if oe < e && oid_p256_at(b, oe) == Some(e) {
            Some(Alg::Ec)
        } else {
            Some(Alg::Other)
        }
    } else if bytes_eq(b, os, oe, &rsa) {
        let null = oe == e || match expect_in(b, oe, 0x05) {
            Some((ps, pe)) => ps == pe && pe == oe + 2,
            None => false,
        };
        if null {
            Some(Alg::Rsa)
        } else {
            Some(Alg::Other)
        }
    } else {
        Some(Alg::Other)
    }
}

/// `spec_pkcs8`.
pub fn pkcs8(b: &[u8]) -> (r: Option<KeyDer>)
    ensures
        match r {
            None => spec_pkcs8(b@) is None,
            Some(v) => spec_pkcs8(b@) == Some(v@),
        },
{
    let Some((s0, e0)) = expect_in(b, 0, 0x30) else {
        return None;
    };
    if e0 != b.len() {
        return None;
    }
    let Some(ve) = int_is(b, s0, 0) else {
        return None;
    };
    let Some((as_, ae)) = expect_in(b, ve, 0x30) else {
        return None;
    };
    let Some((ks, ke)) = expect_in(b, ae, 0x04) else {
        return None;
    };
    if ke != e0 {
        match expect_in(b, ke, 0xa0) {
            Some((_, ae2)) => if ae2 != e0 {
                return None;
            },
            None => {
                return None;
            },
        }
    }
    match alg(b, as_, ae) {
        None => None,
        Some(Alg::Ec) => match ec(b, ks, ke) {
            Some(d) => Some(KeyDer::P256 { d }),
            None => None,
        },
        Some(Alg::Rsa) => rsa(b, ks, ke),
        Some(Alg::Other) => Some(KeyDer::Other),
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::load::{addr::addr, args::args, pem::pem};

    #[test]
    fn key_and_cert_files() {
        let k = std::fs::read("../server/tests/data/key.pem").unwrap();
        let blocks = pem(&k).unwrap();
        assert_eq!(blocks.len(), 1);
        assert!(matches!(pkcs8(&blocks[0].der), Some(KeyDer::P256 { .. })));
        let c = std::fs::read("../server/tests/data/cert.pem").unwrap();
        assert!(!pem(&c).unwrap().is_empty());
    }

    #[test]
    fn addr_and_args() {
        assert_eq!(addr(b"127.0.0.1:4433").unwrap().b[0], 4);
        assert_eq!(addr(b"[::1]:443").unwrap().b[16], 1);
        assert!(addr(b"01.0.0.1:1").is_none() && addr(b"[1::2::3]:1").is_none());
        let a: Vec<Vec<u8>> = ["--key", "k", "--cert", "c", "x"].iter().map(|s| s.as_bytes().to_vec()).collect();
        let r = args(&a).unwrap();
        assert_eq!((r.cert, r.key, r.addr), (3, 1, Some(4)));
    }
}
