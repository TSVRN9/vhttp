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
#[allow(unused_imports)]  // spec fns only since SH-LOAD (the parse reads the shape)
use crate::load::der::*;
use crate::load::dershape::*;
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
use crate::load::pem::forget;
use crate::load::pkcs8::copy_at;
#[allow(unused_imports)]
use byteq::budget::{tick, Budget};
use byteq::drops::emptied;
use byteq::wipe::*;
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

/// The certificate, its factors in one list beside the nodes: the key checks are CT roots (SH-CT), and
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

// ---------------------------------------------------------------------------------------------------------------------
// The parse (SH-LOAD): the shape pass (`der_shape`, a CT root), the parse on the shape (`key_cert_lay`, public: it
// gives the certificate's octet ranges), the copies (`key_cert_fill`, a CT root). The certificate's DER has no content
// check beyond its shape, so nothing secret is branched on.
// ---------------------------------------------------------------------------------------------------------------------

/// `b`'s octets in the range `p`.
pub open spec fn rng(b: Seq<u8>, p: (u64, u64)) -> Seq<u8> {
    b.subrange(p.0 as int, p.1 as int)
}

/// Every range lies in `[0, len]`.
pub open spec fn rs_ok(v: Seq<(u64, u64)>, len: nat) -> bool {
    forall|j: int| 0 <= j < v.len() ==> (#[trigger] v[j]).0 <= v[j].1 && v[j].1 <= len
}

/// Every range is at most two octets (a factor's exponent).
pub open spec fn rs_short(v: Seq<(u64, u64)>) -> bool {
    forall|j: int| 0 <= j < v.len() ==> (#[trigger] v[j]).1 - v[j].0 <= 2
}

/// The factors at ranges `fr`, `fx`, `fc` of `b`.
pub open spec fn fl_view(b: Seq<u8>, fr: Seq<(u64, u64)>, fx: Seq<(u64, u64)>, fc: Seq<(u64, u64)>) -> Seq<SpecFactor> {
    Seq::new(fr.len(), |j: int| SpecFactor { r: rng(b, fr[j]), e: os2ip(rng(b, fx[j])), c: rng(b, fc[j]) })
}

/// The nodes at ranges `nq`, `na` of `b`, node `i`'s factors `fsv[nf[i]]`.
pub open spec fn nl_view(b: Seq<u8>, nq: Seq<(u64, u64)>, na: Seq<(u64, u64)>, nf: Seq<(u64, u64)>, fsv: Seq<SpecFactor>) -> Seq<
    SpecNode,
> {
    Seq::new(
        nq.len(),
        |i: int| SpecNode { q: rng(b, nq[i]), a: rng(b, na[i]), fs: fsv.subrange(nf[i].0 as int, nf[i].1 as int) },
    )
}

/// The factor lists' ranges agree in length, lie in `[0, len]`, and the exponents are short.
pub open spec fn fl_wf(fr: Seq<(u64, u64)>, fx: Seq<(u64, u64)>, fc: Seq<(u64, u64)>, len: nat) -> bool {
    &&& fx.len() == fr.len() && fc.len() == fr.len()
    &&& rs_ok(fr, len) && rs_ok(fx, len) && rs_ok(fc, len) && rs_short(fx)
}

/// The node lists' ranges agree in length and lie in `[0, len]`, each factor range within `nfs` factors.
pub open spec fn nl_wf(nq: Seq<(u64, u64)>, na: Seq<(u64, u64)>, nf: Seq<(u64, u64)>, len: nat, nfs: nat) -> bool {
    &&& na.len() == nq.len() && nf.len() == nq.len()
    &&& rs_ok(nq, len) && rs_ok(na, len) && rs_ok(nf, nfs)
}

/// Where the certificate's octets lie in its DER (`key_cert_lay`, read from the shape): kp, kq, each node's prime and
/// witness, each factor's prime, exponent and cofactor, each node's factor range (`KeyCert::nf`).
pub struct KcLay {
    pub kp: (u64, u64),
    pub kq: (u64, u64),
    pub nq: Vec<(u64, u64)>,
    pub na: Vec<(u64, u64)>,
    pub nf: Vec<(u64, u64)>,
    pub fr: Vec<(u64, u64)>,
    pub fx: Vec<(u64, u64)>,
    pub fc: Vec<(u64, u64)>,
}

pub open spec fn kc_lay_wf(l: KcLay, len: nat) -> bool {
    &&& l.kp.0 <= l.kp.1 <= len && l.kq.0 <= l.kq.1 <= len
    &&& fl_wf(l.fr@, l.fx@, l.fc@, len)
    &&& nl_wf(l.nq@, l.na@, l.nf@, len, l.fr@.len())
}

/// The certificate a layout gives over `b`.
pub open spec fn kc_lay_view(l: KcLay, b: Seq<u8>) -> SpecKeyCert {
    SpecKeyCert {
        kp: rng(b, l.kp),
        kq: rng(b, l.kq),
        nodes: nl_view(b, l.nq@, l.na@, l.nf@, fl_view(b, l.fr@, l.fx@, l.fc@)),
    }
}

/// The octets the ranges `v` cover, counted with repeats.
pub open spec fn rsum(v: Seq<(u64, u64)>) -> int
    decreases v.len(),
{
    if v.len() == 0 {
        0
    } else {
        rsum(v.drop_last()) + v.last().1 - v.last().0
    }
}

/// A prefix's total is nonnegative and no larger than all of it.
pub proof fn lemma_rsum_upto(v: Seq<(u64, u64)>, i: int, len: nat)
    requires
        rs_ok(v, len),
        0 <= i <= v.len(),
    ensures
        0 <= rsum(v.take(i)) <= rsum(v),
    decreases v.len(),
{
    if i < v.len() {
        let u = v.drop_last();
        assert(rs_ok(u, len)) by {
            assert forall|j: int| 0 <= j < u.len() implies (#[trigger] u[j]).0 <= u[j].1 && u[j].1 <= len by {
                assert(u[j] == v[j]);
            }
        }
        lemma_rsum_upto(u, i, len);
        assert(u.take(i) =~= v.take(i));
        assert(v.last() == v[v.len() - 1]);
    } else {
        assert(v.take(i) =~= v);
        lemma_rsum_nonneg(v, len);
    }
}

/// The fill's work through the nodes `..i` and the factors `..j` is at most all of it, and one unit per node and
/// factor is part of it.
proof fn lemma_fill_upto(l: KcLay, len: nat, i: int, j: int)
    requires
        kc_lay_wf(l, len),
        0 <= i <= l.nq@.len(),
        0 <= j <= l.fr@.len(),
    ensures
        i + rsum(l.nq@.take(i)) + rsum(l.na@.take(i)) <= nsz(l.nq@, l.na@),
        j + rsum(l.fr@.take(j)) + rsum(l.fc@.take(j)) <= fsz(l.fr@, l.fc@),
        nsz(l.nq@, l.na@) >= l.nq@.len(),
        fsz(l.fr@, l.fc@) >= l.fr@.len(),
{
    lemma_rsum_upto(l.nq@, i, len);
    lemma_rsum_upto(l.na@, i, len);
    lemma_rsum_upto(l.fr@, j, len);
    lemma_rsum_upto(l.fc@, j, len);
}

pub proof fn lemma_rsum_push(v: Seq<(u64, u64)>, x: (u64, u64))
    ensures
        rsum(v.push(x)) == rsum(v) + x.1 - x.0,
{
    assert(v.push(x).drop_last() =~= v);
}

pub proof fn lemma_rsum_take(v: Seq<(u64, u64)>, i: int)
    requires
        0 <= i < v.len(),
    ensures
        rsum(v.take(i + 1)) == rsum(v.take(i)) + v[i].1 - v[i].0,
{
    assert(v.take(i + 1).drop_last() =~= v.take(i));
}

/// A factor list's size: one per factor and its prime's and cofactor's octets.
pub open spec fn fsz(fr: Seq<(u64, u64)>, fc: Seq<(u64, u64)>) -> int {
    fr.len() + rsum(fr) + rsum(fc)
}

/// A node list's size: one per node and its prime's and witness's octets.
pub open spec fn nsz(nq: Seq<(u64, u64)>, na: Seq<(u64, u64)>) -> int {
    nq.len() + rsum(nq) + rsum(na)
}

/// `key_cert_fill`'s work, the octets it copies and one per node and factor: the certificate's size.
pub open spec fn c_key_cert_fill(l: KcLay) -> nat {
    (nsz(l.nq@, l.na@) + fsz(l.fr@, l.fc@) + (l.kp.1 - l.kp.0) + (l.kq.1 - l.kq.0)) as nat
}

/// An element starts past its header and ends within the input.
proof fn lemma_adv(b: Seq<u8>, i: int)
    ensures
        match spec_tlv(b, i) {
            Some((t, s, e)) => i + 2 <= s <= e <= b.len(),
            None => true,
        },
        match spec_int(b, i) {
            Some((m, e)) => i + 2 <= e <= b.len(),
            None => true,
        },
        match spec_factor(b, i) {
            Some((f, e)) => i + 2 <= e <= b.len(),
            None => true,
        },
        match spec_node(b, i) {
            Some((n, e)) => i + 2 <= e <= b.len(),
            None => true,
        },
{
    reveal(spec_factor);
    reveal(spec_node);
}

/// `lemma_adv` at every position: an INTEGER or an element ends past its header.
proof fn lemma_adv_all(b: Seq<u8>)
    ensures
        forall|i: int| #[trigger] spec_int(b, i) is Some ==> i + 2 <= spec_int(b, i)->Some_0.1 <= b.len(),
        forall|i: int, t: u8| #[trigger] spec_expect(b, i, t) is Some ==> i + 2 <= spec_expect(b, i, t)->Some_0.0
            <= spec_expect(b, i, t)->Some_0.1 <= b.len(),
{
    assert forall|i: int| #[trigger] spec_int(b, i) is Some implies i + 2 <= spec_int(b, i)->Some_0.1 <= b.len() by {
        lemma_adv(b, i);
    }
    assert forall|i: int, t: u8| #[trigger] spec_expect(b, i, t) is Some implies i + 2 <= spec_expect(b, i, t)->Some_0.0
        <= spec_expect(b, i, t)->Some_0.1 <= b.len() by {
        lemma_adv(b, i);
    }
}

/// The INTEGER at `i` from the shape, as `spec_int`: its magnitude's range.
fn lay_pint(sh: &[u8], i: usize, top: usize, Ghost(b): Ghost<Seq<u8>>, Ghost(sk): Ghost<Seq<nat>>) -> (r: Option<
    (usize, usize),
>)
    requires
        sh@ == spec_shape(b),
        i <= top,
        top as nat == top_end(sk, b.len()),
        top as nat <= b.len(),
        i < top ==> at_tag(tstate(b, i as nat), sk),
    ensures
        match r {
            None => match spec_int(b, i as int) {
                None => true,
                Some((x, e)) => e > top,
            },
            Some((m, e)) => {
                &&& spec_int(b, i as int) == Some((b.subrange(m as int, e as int), e as int))
                &&& i < m <= e <= top
                &&& e < top ==> at_tag(tstate(b, e as nat), sk)
            },
        },
{
    lay_int_at(sh, i, top, Ghost(b), Ghost(sk))
}

/// A Factor at a tag `i` inside its container (depth 4), from the shape: its ranges and end.
fn lay_factor(sh: &[u8], i: usize, top: usize, Ghost(b): Ghost<Seq<u8>>, Ghost(sk): Ghost<Seq<nat>>) -> (r: Option<
    ((u64, u64), (u64, u64), (u64, u64), usize),
>)
    requires
        sh@ == spec_shape(b),
        i < top,
        top as nat == top_end(sk, b.len()),
        top as nat <= b.len(),
        at_tag(tstate(b, i as nat), sk),
        sk.len() == 4,
    ensures
        match r {
            None => match spec_factor(b, i as int) {
                None => true,
                Some((f, j)) => j > top,
            },
            Some((rr, x, c, j)) => {
                &&& spec_factor(b, i as int) == Some(
                    (SpecFactor { r: rng(b, rr), e: os2ip(rng(b, x)), c: rng(b, c) }, j as int),
                )
                &&& i < j <= top
                &&& j < top ==> at_tag(tstate(b, j as nat), sk)
                &&& rr.0 <= rr.1 <= b.len() && x.0 <= x.1 <= b.len() && c.0 <= c.1 <= b.len() && x.1 - x.0 <= 2
                &&& 1 + (rr.1 - rr.0) + (c.1 - c.0) <= j - i
            },
        },
{
    hide(spec_tlv);
    hide(spec_expect);
    hide(spec_uint);
    hide(spec_int);
    proof {
        lemma_adv_all(b);
    }
    reveal(spec_factor);
    proof {
        lemma_desc_tags();
    }
    let Some((s, e)) = lay_expect_at(sh, i, 0x30, top, Ghost(b), Ghost(sk)) else {
        return None;
    };
    let ghost s5 = sk.push(e as nat);
    proof {
        lemma_adv(b, s as int);
    }
    let Some((m1, p1)) = lay_pint(sh, s, e, Ghost(b), Ghost(s5)) else {
        return None;
    };
    proof {
        lemma_adv(b, p1 as int);
    }
    let Some((m2, p2)) = lay_pint(sh, p1, e, Ghost(b), Ghost(s5)) else {
        return None;
    };
    proof {
        lemma_adv(b, p2 as int);
    }
    let Some((m3, p3)) = lay_pint(sh, p2, e, Ghost(b), Ghost(s5)) else {
        return None;
    };
    if p3 != e || p2 - m2 > 2 {
        return None;
    }
    Some(((m1 as u64, p1 as u64), (m2 as u64, p2 as u64), (m3 as u64, p3 as u64), e))
}

/// The tags the shape pass enters at the certificate's depths.
proof fn lemma_desc_tags()
    ensures
        forall|d: nat| d < DMAX ==> desc(0x30, d),
{
    assert(0x30u8 & 0x20u8 != 0u8) by (bit_vector);
}

/// The factor ranges with one more pushed keep the earlier factors' views.
proof fn lemma_fl_push(
    b: Seq<u8>,
    fr: Seq<(u64, u64)>,
    fx: Seq<(u64, u64)>,
    fc: Seq<(u64, u64)>,
    r: (u64, u64),
    x: (u64, u64),
    c: (u64, u64),
)
    requires
        fx.len() == fr.len() && fc.len() == fr.len(),
    ensures
        fl_view(b, fr.push(r), fx.push(x), fc.push(c)) == fl_view(b, fr, fx, fc).push(
            SpecFactor { r: rng(b, r), e: os2ip(rng(b, x)), c: rng(b, c) },
        ),
{
    assert(fl_view(b, fr.push(r), fx.push(x), fc.push(c)) =~= fl_view(b, fr, fx, fc).push(
        SpecFactor { r: rng(b, r), e: os2ip(rng(b, x)), c: rng(b, c) },
    ));
}

/// The Factors filling `[i, end)` (depth 4), from the shape, their ranges appended to `fr`, `fx`, `fc`.
fn lay_factors(
    sh: &[u8],
    i: usize,
    end: usize,
    Ghost(b): Ghost<Seq<u8>>,
    Ghost(sk): Ghost<Seq<nat>>,
    fr: &mut Vec<(u64, u64)>,
    fx: &mut Vec<(u64, u64)>,
    fc: &mut Vec<(u64, u64)>,
    Tracked(bud): Tracked<&mut Budget>,
) -> (r: bool)
    requires
        old(bud).n() >= end - i,
        sh@ == spec_shape(b),
        i <= end,
        end as nat == top_end(sk, b.len()),
        end as nat <= b.len(),
        i < end ==> at_tag(tstate(b, i as nat), sk),
        sk.len() == 4,
        fl_wf(old(fr)@, old(fx)@, old(fc)@, b.len()),
    ensures
        fl_wf(final(fr)@, final(fx)@, final(fc)@, b.len()),
        final(fr)@.len() >= old(fr)@.len(),
        final(fr)@.subrange(0, old(fr)@.len() as int) == old(fr)@,
        final(fx)@.subrange(0, old(fr)@.len() as int) == old(fx)@,
        final(fc)@.subrange(0, old(fr)@.len() as int) == old(fc)@,
        0 <= old(bud).n() - final(bud).n() <= end - i,
        r ==> fsz(final(fr)@, final(fc)@) - fsz(old(fr)@, old(fc)@) <= end - i,
        r ==> spec_factors(b, i as int, end as int) == Some(
            fl_view(b, final(fr)@, final(fx)@, final(fc)@).subrange(old(fr)@.len() as int, final(fr)@.len() as int),
        ),
        !r ==> spec_factors(b, i as int, end as int) is None,
{
    let ghost (fr0, fx0, fc0) = (fr@, fx@, fc@);
    let ghost l0 = fr@.len() as int;
    let ghost b0 = bud.n();
    let mut k = i;
    proof {
        assert(fl_view(b, fr@, fx@, fc@).subrange(l0, l0) =~= Seq::<SpecFactor>::empty());
        match spec_factors(b, k as int, end as int) {
            None => {},
            Some(rest) => {
                assert(Seq::<SpecFactor>::empty() + rest =~= rest);
            },
        }
        assert(fr@.subrange(0, l0) =~= fr0);
        assert(fx@.subrange(0, l0) =~= fx0);
        assert(fc@.subrange(0, l0) =~= fc0);
    }
    while k < end
        invariant
            sh@ == spec_shape(b),
            i <= k <= end,
            end as nat == top_end(sk, b.len()),
            end as nat <= b.len(),
            k < end ==> at_tag(tstate(b, k as nat), sk),
            sk.len() == 4,
            fl_wf(fr@, fx@, fc@, b.len()),
            fr@.len() >= l0,
            l0 == fr0.len(),
            fr0 == old(fr)@ && fx0 == old(fx)@ && fc0 == old(fc)@,
            fr@.subrange(0, l0) == fr0,
            fx@.subrange(0, l0) == fx0,
            fc@.subrange(0, l0) == fc0,
            b0 == old(bud).n(),
            b0 >= end - i,
            0 <= b0 - bud.n() <= k - i,
            fsz(fr@, fc@) - fsz(fr0, fc0) <= k - i,
            spec_factors(b, i as int, end as int) == match spec_factors(b, k as int, end as int) {
                None => None,
                Some(rest) => Some(fl_view(b, fr@, fx@, fc@).subrange(l0, fr@.len() as int) + rest),
            },
        decreases end - k,
    {
        tick(Tracked(bud), 1);
        let Some((r, x, c, j)) = lay_factor(sh, k, end, Ghost(b), Ghost(sk)) else {
            return false;
        };
        let ghost (fr1, fx1, fc1) = (fr@, fx@, fc@);
        let ghost v0 = fl_view(b, fr1, fx1, fc1).subrange(l0, fr1.len() as int);
        let ghost f = SpecFactor { r: rng(b, r), e: os2ip(rng(b, x)), c: rng(b, c) };
        proof {
            lemma_factors_step(b, i as int, k as int, j as int, end as int, v0, f);
        }
        fr.push(r);
        fx.push(x);
        fc.push(c);
        proof {
            lemma_rsum_push(fr1, r);
            lemma_rsum_push(fc1, c);
            lemma_fl_push(b, fr1, fx1, fc1, r, x, c);
            assert(fl_view(b, fr@, fx@, fc@).subrange(l0, fr@.len() as int) =~= v0.push(f));
            assert(fr@.subrange(0, l0) =~= fr1.subrange(0, l0));
            assert(fx@.subrange(0, l0) =~= fx1.subrange(0, l0));
            assert(fc@.subrange(0, l0) =~= fc1.subrange(0, l0));
            assert forall|q: int| 0 <= q < fr@.len() implies (#[trigger] fr@[q]).0 <= fr@[q].1 && fr@[q].1 <= b.len() by {
                if q < fr1.len() {
                    assert(fr@[q] == fr1[q]);
                }
            }
            assert forall|q: int| 0 <= q < fx@.len() implies (#[trigger] fx@[q]).0 <= fx@[q].1 && fx@[q].1 <= b.len() by {
                if q < fx1.len() {
                    assert(fx@[q] == fx1[q]);
                }
            }
            assert forall|q: int| 0 <= q < fx@.len() implies (#[trigger] fx@[q]).1 - fx@[q].0 <= 2 by {
                if q < fx1.len() {
                    assert(fx@[q] == fx1[q]);
                }
            }
            assert forall|q: int| 0 <= q < fc@.len() implies (#[trigger] fc@[q]).0 <= fc@[q].1 && fc@[q].1 <= b.len() by {
                if q < fc1.len() {
                    assert(fc@[q] == fc1[q]);
                }
            }
        }
        k = j;
    }
    proof {
        assert(fl_view(b, fr@, fx@, fc@).subrange(l0, fr@.len() as int) + Seq::<SpecFactor>::empty() =~= fl_view(
            b,
            fr@,
            fx@,
            fc@,
        ).subrange(l0, fr@.len() as int));
    }
    true
}

/// A Node at a tag `i` inside its container (depth 2), from the shape: its prime's and witness's ranges and end, its
/// factors' ranges appended to `fr`, `fx`, `fc`.
fn lay_node(
    sh: &[u8],
    i: usize,
    top: usize,
    Ghost(b): Ghost<Seq<u8>>,
    Ghost(sk): Ghost<Seq<nat>>,
    fr: &mut Vec<(u64, u64)>,
    fx: &mut Vec<(u64, u64)>,
    fc: &mut Vec<(u64, u64)>,
    Tracked(bud): Tracked<&mut Budget>,
) -> (r: Option<((u64, u64), (u64, u64), usize)>)
    requires
        old(bud).n() >= top - i,
        sh@ == spec_shape(b),
        i < top,
        top as nat == top_end(sk, b.len()),
        top as nat <= b.len(),
        at_tag(tstate(b, i as nat), sk),
        sk.len() == 2,
        fl_wf(old(fr)@, old(fx)@, old(fc)@, b.len()),
    ensures
        fl_wf(final(fr)@, final(fx)@, final(fc)@, b.len()),
        final(fr)@.len() >= old(fr)@.len(),
        final(fr)@.subrange(0, old(fr)@.len() as int) == old(fr)@,
        final(fx)@.subrange(0, old(fr)@.len() as int) == old(fx)@,
        final(fc)@.subrange(0, old(fr)@.len() as int) == old(fc)@,
        0 <= old(bud).n() - final(bud).n() <= top - i,
        match r {
            None => match spec_node(b, i as int) {
                None => true,
                Some((n, j)) => j > top,
            },
            Some((q, a, j)) => {
                &&& spec_node(b, i as int) == Some(
                    (
                        SpecNode {
                            q: rng(b, q),
                            a: rng(b, a),
                            fs: fl_view(b, final(fr)@, final(fx)@, final(fc)@).subrange(
                                old(fr)@.len() as int,
                                final(fr)@.len() as int,
                            ),
                        },
                        j as int,
                    ),
                )
                &&& i < j <= top
                &&& j < top ==> at_tag(tstate(b, j as nat), sk)
                &&& q.0 <= q.1 <= b.len() && a.0 <= a.1 <= b.len()
                &&& old(bud).n() - final(bud).n() <= j - i
                &&& 1 + (q.1 - q.0) + (a.1 - a.0) + fsz(final(fr)@, final(fc)@) - fsz(old(fr)@, old(fc)@) <= j - i
            },
        },
{
    hide(spec_tlv);
    hide(spec_expect);
    hide(spec_uint);
    hide(spec_int);
    hide(spec_factors);
    proof {
        lemma_adv_all(b);
    }
    reveal(spec_node);
    proof {
        lemma_desc_tags();
        assert(fr@.subrange(0, fr@.len() as int) =~= fr@);
        assert(fx@.subrange(0, fr@.len() as int) =~= fx@);
        assert(fc@.subrange(0, fr@.len() as int) =~= fc@);
    }
    let Some((s, e)) = lay_expect_at(sh, i, 0x30, top, Ghost(b), Ghost(sk)) else {
        return None;
    };
    let ghost s3 = sk.push(e as nat);
    proof {
        lemma_adv(b, s as int);
    }
    let Some((m1, p1)) = lay_pint(sh, s, e, Ghost(b), Ghost(s3)) else {
        return None;
    };
    proof {
        lemma_adv(b, p1 as int);
    }
    let Some((m2, p2)) = lay_pint(sh, p1, e, Ghost(b), Ghost(s3)) else {
        return None;
    };
    proof {
        lemma_adv(b, p2 as int);
    }
    let Some((fs_s, fs_e)) = lay_expect_at(sh, p2, 0x30, e, Ghost(b), Ghost(s3)) else {
        return None;
    };
    if fs_e != e {
        return None;
    }
    if !lay_factors(sh, fs_s, fs_e, Ghost(b), Ghost(s3.push(fs_e as nat)), fr, fx, fc, Tracked(bud)) {
        return None;
    }
    Some(((m1 as u64, p1 as u64), (m2 as u64, p2 as u64), e))
}

/// Nodes appended after their factors keep the earlier nodes' views.
proof fn lemma_nl_push(
    b: Seq<u8>,
    nq: Seq<(u64, u64)>,
    na: Seq<(u64, u64)>,
    nf: Seq<(u64, u64)>,
    fsv: Seq<SpecFactor>,
    fsv2: Seq<SpecFactor>,
    q: (u64, u64),
    a: (u64, u64),
)
    requires
        na.len() == nq.len() && nf.len() == nq.len(),
        rs_ok(nf, fsv.len()),
        fsv2.len() >= fsv.len(),
        fsv2.len() <= u64::MAX,
        fsv2.subrange(0, fsv.len() as int) == fsv,
    ensures
        nl_view(b, nq.push(q), na.push(a), nf.push((fsv.len() as u64, fsv2.len() as u64)), fsv2) == nl_view(
            b,
            nq,
            na,
            nf,
            fsv,
        ).push(SpecNode { q: rng(b, q), a: rng(b, a), fs: fsv2.subrange(fsv.len() as int, fsv2.len() as int) }),
{
    let nf2 = nf.push((fsv.len() as u64, fsv2.len() as u64));
    let l = nl_view(b, nq.push(q), na.push(a), nf2, fsv2);
    let r = nl_view(b, nq, na, nf, fsv).push(
        SpecNode { q: rng(b, q), a: rng(b, a), fs: fsv2.subrange(fsv.len() as int, fsv2.len() as int) },
    );
    assert forall|i: int| 0 <= i < l.len() implies l[i] == r[i] by {
        if i < nq.len() {
            assert(nf2[i] == nf[i]);
            assert(nf[i].0 <= nf[i].1 && nf[i].1 <= fsv.len());
            assert(fsv2.subrange(nf[i].0 as int, nf[i].1 as int) =~= fsv.subrange(nf[i].0 as int, nf[i].1 as int));
        }
    }
    assert(l =~= r);
}

/// The Nodes filling `[i, end)` (depth 2), from the shape: their layout.
fn lay_nodes(sh: &[u8], i: usize, end: usize, Ghost(b): Ghost<Seq<u8>>, Ghost(sk): Ghost<Seq<nat>>, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<(Vec<(u64, u64)>, Vec<(u64, u64)>, Vec<(u64, u64)>, Vec<(u64, u64)>, Vec<(u64, u64)>, Vec<(u64, u64)>)>)
    requires
        old(bud).n() >= 2 * (end - i),
        sh@ == spec_shape(b),
        i <= end,
        end as nat == top_end(sk, b.len()),
        end as nat <= b.len(),
        i < end ==> at_tag(tstate(b, i as nat), sk),
        sk.len() == 2,
    ensures
        0 <= old(bud).n() - final(bud).n() <= 2 * (end - i),
        match r {
            None => spec_nodes(b, i as int, end as int) is None,
            Some((nq, na, nf, fr, fx, fc)) => {
                &&& nsz(nq@, na@) + fsz(fr@, fc@) <= end - i
                &&& fl_wf(fr@, fx@, fc@, b.len())
                &&& nl_wf(nq@, na@, nf@, b.len(), fr@.len())
                &&& spec_nodes(b, i as int, end as int) == Some(nl_view(b, nq@, na@, nf@, fl_view(b, fr@, fx@, fc@)))
            },
        },
{
    let mut nq: Vec<(u64, u64)> = Vec::new();
    let mut na: Vec<(u64, u64)> = Vec::new();
    let mut nf: Vec<(u64, u64)> = Vec::new();
    let mut fr: Vec<(u64, u64)> = Vec::new();
    let mut fx: Vec<(u64, u64)> = Vec::new();
    let mut fc: Vec<(u64, u64)> = Vec::new();
    let ghost b0 = bud.n();
    let mut k = i;
    proof {
        assert(nl_view(b, nq@, na@, nf@, fl_view(b, fr@, fx@, fc@)) =~= Seq::<SpecNode>::empty());
        match spec_nodes(b, k as int, end as int) {
            None => {},
            Some(rest) => {
                assert(Seq::<SpecNode>::empty() + rest =~= rest);
            },
        }
    }
    while k < end
        invariant
            sh@ == spec_shape(b),
            i <= k <= end,
            end as nat == top_end(sk, b.len()),
            end as nat <= b.len(),
            k < end ==> at_tag(tstate(b, k as nat), sk),
            sk.len() == 2,
            fl_wf(fr@, fx@, fc@, b.len()),
            nl_wf(nq@, na@, nf@, b.len(), fr@.len()),
            b0 == old(bud).n(),
            b0 >= 2 * (end - i),
            0 <= b0 - bud.n() <= 2 * (k - i),
            nsz(nq@, na@) + fsz(fr@, fc@) <= k - i,
            spec_nodes(b, i as int, end as int) == match spec_nodes(b, k as int, end as int) {
                None => None,
                Some(rest) => Some(nl_view(b, nq@, na@, nf@, fl_view(b, fr@, fx@, fc@)) + rest),
            },
        decreases end - k,
    {
        let ghost (nq1, na1, nf1, fr1, fx1, fc1) = (nq@, na@, nf@, fr@, fx@, fc@);
        let ghost fsv = fl_view(b, fr1, fx1, fc1);
        let s0 = fr.len();
        tick(Tracked(bud), 1);
        let Some((q, a, j)) = lay_node(sh, k, end, Ghost(b), Ghost(sk), &mut fr, &mut fx, &mut fc, Tracked(bud)) else {
            return None;
        };
        let s1 = fr.len();
        let ghost fsv2 = fl_view(b, fr@, fx@, fc@);
        let ghost x = SpecNode { q: rng(b, q), a: rng(b, a), fs: fsv2.subrange(s0 as int, s1 as int) };
        let ghost v0 = nl_view(b, nq1, na1, nf1, fsv);
        proof {
            lemma_nodes_step(b, i as int, k as int, j as int, end as int, v0, x);
            assert(fsv2.subrange(0, fsv.len() as int) =~= fsv) by {
                assert forall|q2: int| 0 <= q2 < fsv.len() implies fsv2[q2] == fsv[q2] by {
                    assert(fr@.subrange(0, fr1.len() as int)[q2] == fr@[q2]);
                    assert(fx@.subrange(0, fr1.len() as int)[q2] == fx@[q2]);
                    assert(fc@.subrange(0, fr1.len() as int)[q2] == fc@[q2]);
                }
            }
            lemma_nl_push(b, nq1, na1, nf1, fsv, fsv2, q, a);
            lemma_rsum_push(nq1, q);
            lemma_rsum_push(na1, a);
        }
        nq.push(q);
        na.push(a);
        nf.push((s0 as u64, s1 as u64));
        proof {
            assert forall|q2: int| 0 <= q2 < nq@.len() implies (#[trigger] nq@[q2]).0 <= nq@[q2].1 && nq@[q2].1 <= b.len() by {
                if q2 < nq1.len() {
                    assert(nq@[q2] == nq1[q2]);
                }
            }
            assert forall|q2: int| 0 <= q2 < na@.len() implies (#[trigger] na@[q2]).0 <= na@[q2].1 && na@[q2].1 <= b.len() by {
                if q2 < na1.len() {
                    assert(na@[q2] == na1[q2]);
                }
            }
            assert forall|q2: int| 0 <= q2 < nf@.len() implies (#[trigger] nf@[q2]).0 <= nf@[q2].1 && nf@[q2].1 <= fr@.len() by {
                if q2 < nf1.len() {
                    assert(nf@[q2] == nf1[q2]);
                }
            }
        }
        k = j;
    }
    proof {
        let v = nl_view(b, nq@, na@, nf@, fl_view(b, fr@, fx@, fc@));
        assert(v + Seq::<SpecNode>::empty() =~= v);
    }
    Some((nq, na, nf, fr, fx, fc))
}

/// The RsaKeyCertificate that is all of `b`, read from its shape `sh` (the parse branches on `sh` only): its layout.
pub fn key_cert_lay(sh: &[u8], Ghost(b): Ghost<Seq<u8>>, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<KcLay>)
    requires
        old(bud).n() >= 2 * b.len(),
        sh@ == spec_shape(b),
    ensures
        0 <= old(bud).n() - final(bud).n() <= 2 * b.len(),
        match r {
            None => spec_key_cert(b) is None,
            Some(l) => kc_lay_wf(l, b.len()) && spec_key_cert(b) == Some(kc_lay_view(l, b)) && c_key_cert_fill(l)
                <= b.len(),
        },
{
    let len = sh.len();
    proof {
        lemma_desc_tags();
        lemma_tstate_zero(b);
        lemma_adv(b, 0);
    }
    let ghost s0k = Seq::<nat>::empty();
    let Some((s, e)) = lay_expect_at(sh, 0, 0x30, len, Ghost(b), Ghost(s0k)) else {
        return None;
    };
    if e != len {
        return None;
    }
    let ghost s1 = s0k.push(e as nat);
    proof {
        lemma_adv(b, s as int);
    }
    let Some((m1, p1)) = lay_pint(sh, s, e, Ghost(b), Ghost(s1)) else {
        return None;
    };
    proof {
        lemma_adv(b, p1 as int);
    }
    let Some((m2, p2)) = lay_pint(sh, p1, e, Ghost(b), Ghost(s1)) else {
        return None;
    };
    proof {
        lemma_adv(b, p2 as int);
    }
    let Some((ns, ne)) = lay_expect_at(sh, p2, 0x30, e, Ghost(b), Ghost(s1)) else {
        return None;
    };
    if ne != e {
        return None;
    }
    let Some((nq, na, nf, fr, fx, fc)) = lay_nodes(sh, ns, ne, Ghost(b), Ghost(s1.push(ne as nat)), Tracked(bud)) else {
        return None;
    };
    let l = KcLay { kp: (m1 as u64, p1 as u64), kq: (m2 as u64, p2 as u64), nq, na, nf, fr, fx, fc };
    proof {
        // kp, kq and the nodes occupy disjoint stretches of b: the fill's work is at most len
        assert(nsz(l.nq@, l.na@) + fsz(l.fr@, l.fc@) <= ne - ns);
        assert(m1 > s && m2 > p1 && ns > p2 && ne <= e && e == len);
        assert(l.kp.0 == m1 && l.kp.1 == p1 && l.kq.0 == m2 && l.kq.1 == p2);
        assert((l.kp.1 - l.kp.0) + (l.kq.1 - l.kq.0) <= ns - s);
        assert(len == b.len());
        lemma_rsum_nonneg(l.nq@, b.len());
        lemma_rsum_nonneg(l.na@, b.len());
        lemma_rsum_nonneg(l.fr@, b.len());
        lemma_rsum_nonneg(l.fc@, b.len());
        assert(c_key_cert_fill(l) == nsz(l.nq@, l.na@) + fsz(l.fr@, l.fc@) + (l.kp.1 - l.kp.0) + (l.kq.1 - l.kq.0));
        assert(c_key_cert_fill(l) <= b.len());
    }
    Some(l)
}

/// `b[s..e]` into the empty `v`, allocated at its length: a buffer that grows frees copies `forget_cert` cannot reach
/// (tr-43). CT: the octets are only moved.
#[ct::secret(b, v)]
#[ct::public(s, e)]
fn fill_at(v: &mut Vec<u8>, b: &[u8], s: u64, e: u64, Tracked(bud): Tracked<&mut Budget>)
    requires
        old(bud).n() >= e - s,
        s <= e <= b@.len(),
        old(v)@.len() == 0,
    ensures
        final(v)@ == b@.subrange(s as int, e as int),
        old(bud).n() - final(bud).n() == e - s,
{
    // so s and e fit a usize
    let _bl = b.len();
    *v = copy_at(b, s as usize, e as usize, Tracked(bud));
}

/// The exponent at `b[s..e]`, at most two octets.
#[ct::secret(b)]
#[ct::public(s, e)]
fn exp_at(b: &[u8], s: u64, e: u64) -> (r: u16)
    requires
        s <= e <= b@.len(),
        e - s <= 2,
    ensures
        r as nat == os2ip(b@.subrange(s as int, e as int)),
{
    let ghost x = b@.subrange(s as int, e as int);
    proof {
        lemma_os2ip_small(0);
    }
    if e == s {
        proof {
            assert(x =~= Seq::<u8>::empty());
        }
        0
    } else if e - s == 1 {
        proof {
            assert(x =~= seq![b@[s as int]]);
            lemma_os2ip_small(b@[s as int]);
        }
        b[s as usize] as u16
    } else {
        proof {
            assert(x.drop_last() =~= seq![b@[s as int]]);
            lemma_os2ip_small(b@[s as int]);
        }
        b[s as usize] as u16 * 256 + b[s as usize + 1] as u16
    }
}

/// The certificate's octets at the layout's positions (a CT root: `b` secret, the layout public), appended to the
/// nodes' and factors' empty fields; kp and kq returned.
#[ct::secret(b, ns, fs)]
#[ct::public(l)]
pub fn key_cert_fill(l: &KcLay, b: &[u8], ns: &mut [Node], fs: &mut [Factor], Tracked(bud): Tracked<&mut Budget>) -> (r: (Vec<u8>, Vec<u8>))
    requires
        old(bud).n() >= c_key_cert_fill(*l),
        kc_lay_wf(*l, b@.len()),
        old(ns)@.len() == l.nq@.len(),
        old(fs)@.len() == l.fr@.len(),
        forall|i: int| 0 <= i < old(ns)@.len() ==> (#[trigger] old(ns)@[i]).q@.len() == 0 && old(ns)@[i].a@.len() == 0,
        forall|j: int| 0 <= j < old(fs)@.len() ==> (#[trigger] old(fs)@[j]).r@.len() == 0 && old(fs)@[j].c@.len() == 0,
    ensures
        final(ns)@.len() == l.nq@.len(),
        final(fs)@.len() == l.fr@.len(),
        forall|i: int| 0 <= i < l.nq@.len() ==> (#[trigger] final(ns)@[i]).q@ == rng(b@, l.nq@[i]) && final(ns)@[i].a@ == rng(b@, l.na@[i]),
        fview(final(fs)@) == fl_view(b@, l.fr@, l.fx@, l.fc@),
        r.0@ == rng(b@, l.kp),
        r.1@ == rng(b@, l.kq),
        old(bud).n() - final(bud).n() == c_key_cert_fill(*l),
{
    let ghost b0 = bud.n();
    // so the ranges' ends fit a usize
    let _bl = b.len();
    let n = l.nq.len();
    let mut i: usize = 0;
    while i < n
        invariant
            kc_lay_wf(*l, b@.len()),
            n == l.nq@.len(),
            i <= n,
            ns@.len() == n,
            b0 == old(bud).n(),
            b0 >= c_key_cert_fill(*l),
            b0 - bud.n() == i + rsum(l.nq@.take(i as int)) + rsum(l.na@.take(i as int)),
            forall|i2: int| 0 <= i2 < i ==> (#[trigger] ns@[i2]).q@ == rng(b@, l.nq@[i2]) && ns@[i2].a@ == rng(b@, l.na@[i2]),
            forall|i2: int| i <= i2 < n ==> (#[trigger] ns@[i2]).q@.len() == 0 && ns@[i2].a@.len() == 0,
        decreases n - i,
    {
        let (qs, qe) = l.nq[i];
        let (as_, ae) = l.na[i];
        proof {
            assert(l.nq@[i as int].0 <= l.nq@[i as int].1 <= b@.len());
            assert(l.na@[i as int].0 <= l.na@[i as int].1 <= b@.len());
            lemma_rsum_take(l.nq@, i as int);
            lemma_rsum_take(l.na@, i as int);
            lemma_fill_upto(*l, b@.len(), i + 1, 0);
        }
        tick(Tracked(bud), 1);
        fill_at(&mut ns[i].q, b, qs, qe, Tracked(bud));
        fill_at(&mut ns[i].a, b, as_, ae, Tracked(bud));
        i += 1;
    }
    let m = l.fr.len();
    proof {
        assert(l.nq@.take(n as int) =~= l.nq@);
        assert(l.na@.take(n as int) =~= l.na@);
    }
    let mut j: usize = 0;
    while j < m
        invariant
            kc_lay_wf(*l, b@.len()),
            m == l.fr@.len(),
            n == l.nq@.len(),
            j <= m,
            fs@.len() == m,
            b0 == old(bud).n(),
            b0 >= c_key_cert_fill(*l),
            b0 - bud.n() == nsz(l.nq@, l.na@) + j + rsum(l.fr@.take(j as int)) + rsum(l.fc@.take(j as int)),
            forall|j2: int| 0 <= j2 < j ==> (#[trigger] fs@[j2])@ == fl_view(b@, l.fr@, l.fx@, l.fc@)[j2],
            forall|j2: int| j <= j2 < m ==> (#[trigger] fs@[j2]).r@.len() == 0 && fs@[j2].c@.len() == 0,
        decreases m - j,
    {
        let (rs, re) = l.fr[j];
        let (xs, xe) = l.fx[j];
        let (cs, ce) = l.fc[j];
        proof {
            assert(l.fr@[j as int].0 <= l.fr@[j as int].1 <= b@.len());
            assert(l.fx@[j as int].0 <= l.fx@[j as int].1 <= b@.len());
            assert(l.fx@[j as int].1 - l.fx@[j as int].0 <= 2);
            assert(l.fc@[j as int].0 <= l.fc@[j as int].1 <= b@.len());
            lemma_rsum_take(l.fr@, j as int);
            lemma_rsum_take(l.fc@, j as int);
            lemma_fill_upto(*l, b@.len(), n as int, j + 1);
        }
        tick(Tracked(bud), 1);
        fill_at(&mut fs[j].r, b, rs, re, Tracked(bud));
        fill_at(&mut fs[j].c, b, cs, ce, Tracked(bud));
        fs[j].e = exp_at(b, xs, xe);
        j += 1;
    }
    proof {
        assert(fview(fs@) =~= fl_view(b@, l.fr@, l.fx@, l.fc@));
        assert(l.fr@.take(m as int) =~= l.fr@);
        assert(l.fc@.take(m as int) =~= l.fc@);
        lemma_fill_upto(*l, b@.len(), 0, 0);
    }
    let kp = copy_at(b, l.kp.0 as usize, l.kp.1 as usize, Tracked(bud));
    let kq = copy_at(b, l.kq.0 as usize, l.kq.1 as usize, Tracked(bud));
    (kp, kq)
}

/// A DER string longer than `MAX_DER` is no RsaKeyCertificate (its one element is at most that long).
proof fn lemma_key_cert_long(b: Seq<u8>)
    requires
        b.len() > MAX_DER,
    ensures
        spec_key_cert(b) is None,
{
}

/// The ranges' total is nonnegative when each range is.
pub proof fn lemma_rsum_nonneg(v: Seq<(u64, u64)>, len: nat)
    requires
        rs_ok(v, len),
    ensures
        rsum(v) >= 0,
    decreases v.len(),
{
    if v.len() > 0 {
        assert(rs_ok(v.drop_last(), len)) by {
            assert forall|j: int| 0 <= j < v.drop_last().len() implies (#[trigger] v.drop_last()[j]).0 <= v.drop_last()[j].1
                && v.drop_last()[j].1 <= len by {
                assert(v.drop_last()[j] == v[j]);
            }
        }
        lemma_rsum_nonneg(v.drop_last(), len);
        assert(v.last() == v[v.len() - 1]);
    }
}

/// The nodes' size: one per node and its prime's and witness's octets.
pub open spec fn nodes_size(ns: Seq<Node>) -> int
    decreases ns.len(),
{
    if ns.len() == 0 {
        0
    } else {
        nodes_size(ns.drop_last()) + 1 + ns.last().q@.len() + ns.last().a@.len()
    }
}

/// The factors' size: one per factor and its prime's and cofactor's octets.
pub open spec fn factors_size(fs: Seq<Factor>) -> int
    decreases fs.len(),
{
    if fs.len() == 0 {
        0
    } else {
        factors_size(fs.drop_last()) + 1 + fs.last().r@.len() + fs.last().c@.len()
    }
}

/// A certificate's size: `nodes.len() + fs.len()`, every node's prime and witness octets, every factor's prime and
/// cofactor octets, and kp's and kq's.
pub open spec fn kc_size(c: KeyCert) -> int {
    nodes_size(c.nodes@) + factors_size(c.fs@) + c.kp@.len() + c.kq@.len()
}

proof fn lemma_nodes_size_nonneg(ns: Seq<Node>)
    ensures
        nodes_size(ns) >= 0,
    decreases ns.len(),
{
    if ns.len() > 0 {
        lemma_nodes_size_nonneg(ns.drop_last());
    }
}

proof fn lemma_factors_size_nonneg(fs: Seq<Factor>)
    ensures
        factors_size(fs) >= 0,
    decreases fs.len(),
{
    if fs.len() > 0 {
        lemma_factors_size_nonneg(fs.drop_last());
    }
}

/// kp and kq are within the certificate's size.
/// A node and a factor each count in the size.
pub proof fn lemma_kc_counts(c: &KeyCert)
    ensures
        c.nodes@.len() + c.fs@.len() <= kc_size(*c),
{
    lemma_nodes_count(c.nodes@);
    lemma_factors_count(c.fs@);
}

proof fn lemma_nodes_count(ns: Seq<Node>)
    ensures
        ns.len() <= nodes_size(ns),
    decreases ns.len(),
{
    if ns.len() > 0 {
        lemma_nodes_count(ns.drop_last());
    }
}

proof fn lemma_factors_count(fs: Seq<Factor>)
    ensures
        fs.len() <= factors_size(fs),
    decreases fs.len(),
{
    if fs.len() > 0 {
        lemma_factors_count(fs.drop_last());
    }
}

pub proof fn lemma_kc_pq_le(c: &KeyCert)
    ensures
        c.kp@.len() + c.kq@.len() <= kc_size(*c),
{
    lemma_nodes_size_nonneg(c.nodes@);
    lemma_factors_size_nonneg(c.fs@);
}

/// The certificate forgotten (tr-43): kp and kq, and every node's and factor's octets, which name p and q. One unit per
/// octet, per node and per factor, at most the certificate's size.
pub fn forget_cert(c: &mut KeyCert, Tracked(bud): Tracked<&mut Budget>)
    requires
        old(bud).n() >= kc_size(*old(c)),
    ensures
        final(c).kp@ == zeroed(old(c).kp@.len()),
        final(c).kq@ == zeroed(old(c).kq@.len()),
        forall|i: int| 0 <= i < final(c).nodes@.len() ==> (#[trigger] final(c).nodes@[i]).q@ == zeroed(
            final(c).nodes@[i].q@.len(),
        ) && final(c).nodes@[i].a@ == zeroed(final(c).nodes@[i].a@.len()),
        forall|i: int| 0 <= i < final(c).fs@.len() ==> (#[trigger] final(c).fs@[i]).r@ == zeroed(
            final(c).fs@[i].r@.len(),
        ) && final(c).fs@[i].c@ == zeroed(final(c).fs@[i].c@.len()),
        final(c).nodes@.len() == old(c).nodes@.len(),
        final(c).fs@.len() == old(c).fs@.len(),
        old(bud).n() - final(bud).n() == kc_size(*old(c)),
{
    proof {
        lemma_nodes_size_nonneg(c.nodes@);
        lemma_factors_size_nonneg(c.fs@);
    }
    forget(&mut c.kp, Tracked(bud));
    forget(&mut c.kq, Tracked(bud));
    forget_nodes(&mut c.nodes, Tracked(bud));
    forget_factors(&mut c.fs, Tracked(bud));
}

/// A prefix is no larger than the whole.
proof fn lemma_nodes_size_upto(s: Seq<Node>, i: int)
    requires
        0 <= i <= s.len(),
    ensures
        nodes_size(s.take(i)) <= nodes_size(s),
    decreases s.len(),
{
    if i < s.len() {
        lemma_nodes_size_upto(s.drop_last(), i);
        assert(s.drop_last().take(i) =~= s.take(i));
    } else {
        assert(s.take(i) =~= s);
    }
}

/// A prefix is no larger than the whole.
proof fn lemma_factors_size_upto(s: Seq<Factor>, i: int)
    requires
        0 <= i <= s.len(),
    ensures
        factors_size(s.take(i)) <= factors_size(s),
    decreases s.len(),
{
    if i < s.len() {
        lemma_factors_size_upto(s.drop_last(), i);
        assert(s.drop_last().take(i) =~= s.take(i));
    } else {
        assert(s.take(i) =~= s);
    }
}

/// `forget_cert`'s nodes.
fn forget_nodes(ns: &mut Vec<Node>, Tracked(bud): Tracked<&mut Budget>)
    requires
        old(bud).n() >= nodes_size(old(ns)@),
    ensures
        final(ns)@.len() == old(ns)@.len(),
        forall|i: int| 0 <= i < final(ns)@.len() ==> (#[trigger] final(ns)@[i]).q@ == zeroed(final(ns)@[i].q@.len())
            && final(ns)@[i].a@ == zeroed(final(ns)@[i].a@.len()),
        old(bud).n() - final(bud).n() == nodes_size(old(ns)@),
{
    let ghost s = ns@;
    let ghost b0 = bud.n();
    let mut i: usize = 0;
    while i < ns.len()
        invariant
            i <= ns@.len(),
            ns@.len() == s.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] ns@[j]).q@ == zeroed(ns@[j].q@.len()) && ns@[j].a@ == zeroed(
                ns@[j].a@.len(),
            ),
            forall|j: int| i <= j < ns@.len() ==> #[trigger] ns@[j] == s[j],
            b0 == old(bud).n(),
            b0 >= nodes_size(s),
            b0 - bud.n() == nodes_size(s.take(i as int)),
        decreases ns@.len() - i,
    {
        proof {
            assert(s.take(i + 1).drop_last() =~= s.take(i as int));
            lemma_nodes_size_upto(s, i + 1);
        }
        tick(Tracked(bud), 1);
        forget(&mut ns[i].q, Tracked(bud));
        forget(&mut ns[i].a, Tracked(bud));
        i += 1;
    }
    assert(s.take(s.len() as int) =~= s);
}

/// `forget_cert`'s factors.
fn forget_factors(fs: &mut Vec<Factor>, Tracked(bud): Tracked<&mut Budget>)
    requires
        old(bud).n() >= factors_size(old(fs)@),
    ensures
        final(fs)@.len() == old(fs)@.len(),
        forall|i: int| 0 <= i < final(fs)@.len() ==> (#[trigger] final(fs)@[i]).r@ == zeroed(final(fs)@[i].r@.len())
            && final(fs)@[i].c@ == zeroed(final(fs)@[i].c@.len()),
        old(bud).n() - final(bud).n() == factors_size(old(fs)@),
{
    let ghost s = fs@;
    let ghost b0 = bud.n();
    let mut i: usize = 0;
    while i < fs.len()
        invariant
            i <= fs@.len(),
            fs@.len() == s.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] fs@[j]).r@ == zeroed(fs@[j].r@.len()) && fs@[j].c@ == zeroed(
                fs@[j].c@.len(),
            ),
            forall|j: int| i <= j < fs@.len() ==> #[trigger] fs@[j] == s[j],
            b0 == old(bud).n(),
            b0 >= factors_size(s),
            b0 - bud.n() == factors_size(s.take(i as int)),
        decreases fs@.len() - i,
    {
        proof {
            assert(s.take(i + 1).drop_last() =~= s.take(i as int));
            lemma_factors_size_upto(s, i + 1);
        }
        tick(Tracked(bud), 1);
        forget(&mut fs[i].r, Tracked(bud));
        forget(&mut fs[i].c, Tracked(bud));
        i += 1;
    }
    assert(s.take(s.len() as int) =~= s);
}

/// `forget_cert`'s certificate let go, one unit per node and factor.
pub fn free_cert(c: KeyCert, Tracked(bud): Tracked<&mut Budget>)
    requires
        old(bud).n() >= c.nodes@.len() + c.fs@.len(),
    ensures
        old(bud).n() - final(bud).n() == c.nodes@.len() + c.fs@.len(),
{
    let ghost b0 = bud.n();
    let mut ns = c.nodes;
    while ns.len() > 0
        invariant
            b0 == old(bud).n(),
            b0 >= c.nodes@.len() + c.fs@.len(),
            ns@.len() <= c.nodes@.len(),
            b0 - bud.n() == c.nodes@.len() - ns@.len(),
        decreases ns@.len(),
    {
        tick(Tracked(bud), 1);
        let _x = ns.pop();
    }
    emptied(ns);
    let mut fs = c.fs;
    while fs.len() > 0
        invariant
            b0 == old(bud).n(),
            b0 >= c.nodes@.len() + c.fs@.len(),
            fs@.len() <= c.fs@.len(),
            b0 - bud.n() == c.nodes@.len() + c.fs@.len() - fs@.len(),
        decreases fs@.len(),
    {
        tick(Tracked(bud), 1);
        let _x = fs.pop();
    }
    emptied(fs);
}

proof fn lemma_nodes_size(ns: Seq<Node>, nq: Seq<(u64, u64)>, na: Seq<(u64, u64)>)
    requires
        ns.len() == nq.len() && na.len() == nq.len(),
        forall|i: int| 0 <= i < ns.len() ==> (#[trigger] ns[i]).q@.len() == nq[i].1 - nq[i].0 && ns[i].a@.len() == na[i].1
            - na[i].0,
    ensures
        nodes_size(ns) == nsz(nq, na),
    decreases ns.len(),
{
    if ns.len() > 0 {
        let k = ns.len() - 1;
        assert forall|i: int| 0 <= i < ns.drop_last().len() implies (#[trigger] ns.drop_last()[i]).q@.len() == nq.drop_last()[i].1
            - nq.drop_last()[i].0 && ns.drop_last()[i].a@.len() == na.drop_last()[i].1 - na.drop_last()[i].0 by {
            assert(ns.drop_last()[i] == ns[i]);
        }
        lemma_nodes_size(ns.drop_last(), nq.drop_last(), na.drop_last());
        assert(ns.last() == ns[k]);
        assert(nq.last() == nq[k] && na.last() == na[k]);
    }
}

proof fn lemma_factors_size(fs: Seq<Factor>, fr: Seq<(u64, u64)>, fc: Seq<(u64, u64)>)
    requires
        fs.len() == fr.len() && fc.len() == fr.len(),
        forall|j: int| 0 <= j < fs.len() ==> (#[trigger] fs[j]).r@.len() == fr[j].1 - fr[j].0 && fs[j].c@.len() == fc[j].1
            - fc[j].0,
    ensures
        factors_size(fs) == fsz(fr, fc),
    decreases fs.len(),
{
    if fs.len() > 0 {
        let k = fs.len() - 1;
        assert forall|j: int| 0 <= j < fs.drop_last().len() implies (#[trigger] fs.drop_last()[j]).r@.len() == fr.drop_last()[j].1
            - fr.drop_last()[j].0 && fs.drop_last()[j].c@.len() == fc.drop_last()[j].1 - fc.drop_last()[j].0 by {
            assert(fs.drop_last()[j] == fs[j]);
        }
        lemma_factors_size(fs.drop_last(), fr.drop_last(), fc.drop_last());
        assert(fs.last() == fs[k]);
        assert(fr.last() == fr[k] && fc.last() == fc[k]);
    }
}

/// The RsaKeyCertificate that is all of `b` (`spec_key_cert`): the shape pass (`der_shape`, a CT root), the parse on
/// the shape (`key_cert_lay`, public), the copies into nodes and factors allocated from the layout's counts
/// (`key_cert_fill`, a CT root). The work is linear in `b`'s length (der_shape's 25 per octet, the layout's at most 2,
/// the allocations and the copies each at most the certificate's size), and so is the certificate's size.
pub fn key_cert(b: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: Option<KeyCert>)
    requires
        old(bud).n() >= 29 * b@.len(),
    ensures
        match r {
            None => spec_key_cert(b@) is None,
            Some(c) => spec_key_cert(b@) == Some(c@) && c.wf(),
        },
        match r {
            Some(c) => kc_size(c) <= b@.len() && forall|i: int|
                0 <= i < c.nodes@.len() ==> (#[trigger] c.nodes@[i]).q@.len() <= b@.len(),
            None => true,
        },
        0 <= old(bud).n() - final(bud).n() <= 29 * b@.len(),
{
    if b.len() as u64 > MAX_DER {
        proof {
            lemma_key_cert_long(b@);
        }
        return None;
    }
    let ghost b0 = bud.n();
    let sh = der_shape(b, Tracked(bud));
    let Some(l) = key_cert_lay(sh.as_slice(), Ghost(b@), Tracked(bud)) else {
        return None;
    };
    let n = l.nq.len();
    let m = l.fr.len();
    proof {
        lemma_fill_upto(l, b@.len(), 0, 0);
    }
    let mut ns: Vec<Node> = Vec::with_capacity(n);
    while ns.len() < n
        invariant
            ns@.len() <= n,
            b0 == old(bud).n(),
            b0 >= 29 * b@.len(),
            c_key_cert_fill(l) <= b@.len(),
            n + m <= c_key_cert_fill(l),
            0 <= b0 - bud.n() <= 27 * b@.len() + ns@.len(),
            forall|i: int| 0 <= i < ns@.len() ==> (#[trigger] ns@[i]).q@.len() == 0 && ns@[i].a@.len() == 0,
        decreases n - ns@.len(),
    {
        tick(Tracked(bud), 1);
        ns.push(Node { q: Vec::new(), a: Vec::new() });
    }
    let mut fs: Vec<Factor> = Vec::with_capacity(m);
    while fs.len() < m
        invariant
            fs@.len() <= m,
            b0 == old(bud).n(),
            b0 >= 29 * b@.len(),
            c_key_cert_fill(l) <= b@.len(),
            n + m <= c_key_cert_fill(l),
            0 <= b0 - bud.n() <= 27 * b@.len() + n + fs@.len(),
            forall|j: int| 0 <= j < fs@.len() ==> (#[trigger] fs@[j]).r@.len() == 0 && fs@[j].c@.len() == 0,
        decreases m - fs@.len(),
    {
        tick(Tracked(bud), 1);
        fs.push(Factor { r: Vec::new(), e: 0, c: Vec::new() });
    }
    let (kp, kq) = key_cert_fill(&l, b, ns.as_mut_slice(), fs.as_mut_slice(), Tracked(bud));
    let ghost lv = kc_lay_view(l, b@);
    let c = KeyCert { kp, kq, nodes: ns, fs, nf: l.nf };
    proof {
        assert(c@.nodes =~= lv.nodes);
        lemma_kc_size(c, l, b@);
    }
    Some(c)
}

/// The filled certificate's size is its layout's (`c_key_cert_fill`), and each node's prime lies in `b`.
proof fn lemma_kc_size(c: KeyCert, l: KcLay, b: Seq<u8>)
    requires
        kc_lay_wf(l, b.len()),
        c.nodes@.len() == l.nq@.len(),
        c.fs@.len() == l.fr@.len(),
        forall|i: int| 0 <= i < l.nq@.len() ==> (#[trigger] c.nodes@[i]).q@ == rng(b, l.nq@[i]) && c.nodes@[i].a@ == rng(b, l.na@[i]),
        fview(c.fs@) == fl_view(b, l.fr@, l.fx@, l.fc@),
        c.kp@ == rng(b, l.kp),
        c.kq@ == rng(b, l.kq),
    ensures
        kc_size(c) == nsz(l.nq@, l.na@) + fsz(l.fr@, l.fc@) + (l.kp.1 - l.kp.0) + (l.kq.1 - l.kq.0),
        l.nq@.len() + l.fr@.len() <= kc_size(c),
        forall|i: int| 0 <= i < c.nodes@.len() ==> (#[trigger] c.nodes@[i]).q@.len() <= b.len(),
{
    assert forall|i: int| 0 <= i < c.nodes@.len() implies (#[trigger] c.nodes@[i]).q@.len() == l.nq@[i].1 - l.nq@[i].0
        && c.nodes@[i].a@.len() == l.na@[i].1 - l.na@[i].0 by {
        assert(l.nq@[i].0 <= l.nq@[i].1 <= b.len());
        assert(l.na@[i].0 <= l.na@[i].1 <= b.len());
    }
    assert forall|j: int| 0 <= j < c.fs@.len() implies (#[trigger] c.fs@[j]).r@.len() == l.fr@[j].1 - l.fr@[j].0
        && c.fs@[j].c@.len() == l.fc@[j].1 - l.fc@[j].0 by {
        assert(fview(c.fs@)[j] == c.fs@[j]@);
        assert(fl_view(b, l.fr@, l.fx@, l.fc@)[j].r == rng(b, l.fr@[j]));
        assert(l.fr@[j].0 <= l.fr@[j].1 <= b.len());
        assert(l.fc@[j].0 <= l.fc@[j].1 <= b.len());
    }
    lemma_nodes_size(c.nodes@, l.nq@, l.na@);
    lemma_factors_size(c.fs@, l.fr@, l.fc@);
    lemma_rsum_nonneg(l.nq@, b.len());
    lemma_rsum_nonneg(l.na@, b.len());
    lemma_rsum_nonneg(l.fr@, b.len());
    lemma_rsum_nonneg(l.fc@, b.len());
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

// =====================================================================================================================
// The check's work: a function of the certificate's public shape (`PrattShape`), stated exactly
// =====================================================================================================================

/// The certificate's public shape, all its checks' work depends on: each node's q and a lengths, each factor's r and c
/// lengths, each node's factor range.
pub struct PrattShape {
    pub q: Seq<nat>,
    pub a: Seq<nat>,
    pub r: Seq<nat>,
    pub c: Seq<nat>,
    pub nf: Seq<(u64, u64)>,
}

pub open spec fn q_lens(ns: Seq<Node>) -> Seq<nat> {
    ns.map_values(|n: Node| n.q@.len())
}

pub open spec fn a_lens(ns: Seq<Node>) -> Seq<nat> {
    ns.map_values(|n: Node| n.a@.len())
}

pub open spec fn r_lens(fs: Seq<Factor>) -> Seq<nat> {
    fs.map_values(|f: Factor| f.r@.len())
}

pub open spec fn c_lens(fs: Seq<Factor>) -> Seq<nat> {
    fs.map_values(|f: Factor| f.c@.len())
}

pub open spec fn shape(ns: Seq<Node>, fs: Seq<Factor>, nf: Seq<(u64, u64)>) -> PrattShape {
    PrattShape { q: q_lens(ns), a: a_lens(ns), r: r_lens(fs), c: c_lens(fs), nf }
}

/// `modpow_is_one(q, e, a)`: rsasp1 at k = |q|, then the test of its k octets.
pub open spec fn c_modpow_is_one(lq: nat, le: nat, la: nat) -> nat {
    c_rsasp1(lq, le, la, lq) + c_is_one(lq)
}

/// `listed_in(ns, upto, x)`: one comparison per node of `ns[..upto]`, at its q's length.
pub open spec fn c_listed_in(ql: Seq<nat>, upto: nat, lx: nat) -> nat
    decreases upto,
{
    if upto == 0 {
        0
    } else {
        c_listed_in(ql, (upto - 1) as nat, lx) + 1 + c_eqv(ql[upto - 1], lx)
    }
}

/// `factor_cheap_x` of a factor (r, c) of node i: nothing past its length guard, else its clauses and the scan.
pub open spec fn c_factor_cheap_x(ql: Seq<nat>, i: nat, lq: nat, lqm1: nat, lr: nat, lc: nat) -> nat {
    if lr > lq || lc > lq {
        0
    } else {
        c_lt(lr, 1) + c_mul(lc, lr) + c_eqv(lc + lr, lqm1) + c_eqv(lr, 1) + c_listed_in(ql, i, lr)
    }
}

/// One factor of `prod_eq` at width w: its power, the power's zero test, the product.
pub open spec fn c_prod_step(lr: nat, w: nat) -> nat {
    1 + crate::load::fixw::c_pow_w(lr, w) + w + crate::load::fixw::c_mul_w(w, w)
}

/// The factors `f0..k` of `prod_eq`.
pub open spec fn c_prod_loop(rl: Seq<nat>, w: nat, f0: nat, k: nat) -> nat
    decreases k,
{
    if k <= f0 {
        0
    } else {
        c_prod_loop(rl, w, f0, (k - 1) as nat) + c_prod_step(rl[k - 1], w)
    }
}

/// `prod_eq(fs, f0, f1, t)` at w = |t|: 1 padded, the factors, t's zero test, the comparison.
pub open spec fn c_prod_eq(rl: Seq<nat>, w: nat, f0: nat, f1: nat) -> nat {
    c_pad(1, w) + c_prod_loop(rl, w, f0, f1) + w + c_eqv(w, w)
}

/// `basic_q(q)`: the comparison with 3, 3 padded to |q|, the select.
pub open spec fn c_basic_q(lq: nat) -> nat {
    c_lt(lq, 1) + c_pad(1, lq) + c_sel(lq)
}

/// Factor k of `lucas_factors` for node i: its cheap clauses, the zero cofactor and the select, its Lucas power.
pub open spec fn c_lucas_step(s: PrattShape, i: nat, k: int, lq: nat, lqm1: nat, la: nat) -> nat {
    1 + c_factor_cheap_x(s.q, i, lq, lqm1, s.r[k], s.c[k]) + s.c[k] + c_sel(s.c[k]) + c_modpow_is_one(lq, s.c[k], la)
}

/// The factors `f0..k` of `lucas_factors`.
pub open spec fn c_lucas_factors(s: PrattShape, i: nat, lq: nat, lqm1: nat, la: nat, f0: nat, k: nat) -> nat
    decreases k,
{
    if k <= f0 {
        0
    } else {
        c_lucas_factors(s, i, lq, lqm1, la, f0, (k - 1) as nat) + c_lucas_step(s, i, k - 1, lq, lqm1, la)
    }
}

/// The factors `f0..f1` have r and c no longer than ql.
pub open spec fn lens_fit(rl: Seq<nat>, cl: Seq<nat>, ql: nat, f0: nat, f1: nat) -> bool {
    forall|k: int| f0 <= k < f1 ==> rl[k] <= ql && cl[k] <= ql
}

/// `check_node(.., i)`: nothing past q's and a's length guard, the length scan, then the arithmetic: q's
/// normalization, q - 1, the factors' Lucas powers, the product and the Fermat power.
pub open spec fn c_check_node(s: PrattShape, i: int) -> nat {
    let lq = s.q[i];
    let la = s.a[i];
    let f0 = s.nf[i].0 as nat;
    let f1 = s.nf[i].1 as nat;
    if lq < 1 || lq > 512 || la > lq {
        0
    } else if !lens_fit(s.r, s.c, lq, f0, f1) {
        (f1 - f0) as nat
    } else {
        (f1 - f0) as nat + c_basic_q(lq) + c_sub1(lq) + c_lucas_factors(s, i as nat, lq, lq, la, f0, f1) + c_prod_eq(
            s.r,
            lq,
            f0,
            f1,
        ) + c_modpow_is_one(lq, lq, la)
    }
}

/// The nodes `..i` of `check_nodes`.
pub open spec fn c_check_nodes_upto(s: PrattShape, i: nat) -> nat
    decreases i,
{
    if i == 0 {
        0
    } else {
        c_check_nodes_upto(s, (i - 1) as nat) + 1 + c_check_node(s, i - 1)
    }
}

/// `check_nodes`: every node checked.
pub open spec fn c_check_nodes(s: PrattShape) -> nat {
    c_check_nodes_upto(s, s.q.len())
}

/// `pow(a, e) % q == 1`, by crypto's constant-time modular power; the verdict reads every octet (`is_one`).
#[ct::secret(q, e, a)]
fn modpow_is_one(q: &[u8], e: &[u8], a: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bud).n() >= c_modpow_is_one(q@.len(), e@.len(), a@.len()),
        1 <= q@.len() <= 512,
        os2ip(q@) > 1,
        os2ip(q@) % 2 == 1,
        os2ip(e@) < os2ip(q@),
        a@.len() <= q@.len(),
    ensures
        r == (pow(os2ip(a@) as int, os2ip(e@)) % (os2ip(q@) as int) == 1),
        old(bud).n() - final(bud).n() == c_modpow_is_one(q@.len(), e@.len(), a@.len()),
{
    let k = q.len();
    proof {
        lemma_os2ip_bound(q@);
        lemma_os2ip_bound(a@);
        if a@.len() < k {
            lemma_pow_increases(256, a@.len(), k as nat);
        }
    }
    let (s, _) = rsasp1(q, e, a, k, Tracked(bud));
    proof {
        let v = pow(os2ip(a@) as int, os2ip(e@)) % (os2ip(q@) as int);
        lemma_mod_bound(pow(os2ip(a@) as int, os2ip(e@)), os2ip(q@) as int);
        lemma_os2ip_i2osp(v as nat, k as nat);
        lemma_i2osp_len(v as nat, k as nat);
        assert(s@.len() == k);
    }
    let o = is_one(s.as_slice(), Tracked(bud));
    o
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

/// The first comparisons cost no more than all.
proof fn lemma_c_listed_upto(ql: Seq<nat>, j: nat, upto: nat, lx: nat)
    requires
        j <= upto,
    ensures
        c_listed_in(ql, j, lx) <= c_listed_in(ql, upto, lx),
        j > 0 ==> c_listed_in(ql, j, lx) == c_listed_in(ql, (j - 1) as nat, lx) + 1 + c_eqv(ql[j - 1], lx),
    decreases upto - j,
{
    if j < upto {
        lemma_c_listed_upto(ql, j + 1, upto, lx);
    }
}

/// Some node of `ns[..upto]` has prime `x`: every node is compared, the verdicts OR-ed.
#[ct::secret(ns, x)] #[ct::public(upto)]
fn listed_in(ns: &[Node], upto: usize, x: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (res: bool)
    requires
        old(bud).n() >= c_listed_in(q_lens(ns@), upto as nat, x@.len()),
        upto <= ns@.len(),
    ensures
        res == q_listed(ns@, upto as int, os2ip(x@)),
        old(bud).n() - final(bud).n() == c_listed_in(q_lens(ns@), upto as nat, x@.len()),
{
    let ghost b0 = bud.n();
    let mut r = false;
    let mut j: usize = 0;
    while j < upto
        invariant
            upto <= ns@.len(),
            j <= upto,
            r == q_listed(ns@, j as int, os2ip(x@)),
            b0 == old(bud).n(),
            b0 >= c_listed_in(q_lens(ns@), upto as nat, x@.len()),
            b0 - bud.n() == c_listed_in(q_lens(ns@), j as nat, x@.len()),
        decreases upto - j,
    {
        proof {
            assert(q_lens(ns@)[j as int] == ns@[j as int].q@.len());
            lemma_c_listed_upto(q_lens(ns@), (j + 1) as nat, upto as nat, x@.len());
        }
        tick(Tracked(bud), 1);
        let h = eqv(ns[j].q.as_slice(), x, Tracked(bud));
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
    Tracked(bud): Tracked<&mut Budget>,
) -> (r: bool)
    requires
        old(bud).n() >= c_factor_cheap_x(q_lens(ns@), i as nat, q@.len(), qm1@.len(), f.r@.len(), f.c@.len()),
        i <= ns@.len(),
        nfg.len() == ns@.len(),
        q@.len() <= 512,
        os2ip(q@) >= 1,
        os2ip(qm1@) == os2ip(q@) - 1,
    ensures
        r == factor_cheap(q@, nodes_view(ns@, fsg, nfg).take(i as int), f@),
        old(bud).n() - final(bud).n() == c_factor_cheap_x(q_lens(ns@), i as nat, q@.len(), qm1@.len(), f.r@.len(), f.c@.len()),
{
    proof {
        lemma_q_listed(ns@, fsg, nfg, i as int, os2ip(f.r@));
    }
    if f.r.len() > q.len() || f.c.len() > q.len() {
        return f.r.len() <= q.len() && f.c.len() <= q.len();
    }
    let two: [u8; 1] = [2];
    proof {
        assert(two@ =~= seq![2u8]);
        lemma_os2ip_small(2);
    }
    let e_ok = (f.e >= 1) & (f.e <= 4096);
    let r_small = lt(f.r.as_slice(), &two, Tracked(bud));
    let r_big = !r_small;
    let cr = crate::load::big::mul(f.c.as_slice(), f.r.as_slice(), Tracked(bud));
    let cof = eqv(cr.as_slice(), qm1, Tracked(bud));
    let r2 = eqv(f.r.as_slice(), &two, Tracked(bud));
    let rl = listed_in(ns, i, f.r.as_slice(), Tracked(bud));
    let src = r2 | rl;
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

/// The first factors cost no more than all.
proof fn lemma_c_prod_upto(rl: Seq<nat>, w: nat, f0: nat, k: nat, f1: nat)
    requires
        k <= f1,
    ensures
        c_prod_loop(rl, w, f0, k) <= c_prod_loop(rl, w, f0, f1),
        k > f0 ==> c_prod_loop(rl, w, f0, k) == c_prod_loop(rl, w, f0, (k - 1) as nat) + c_prod_step(rl[k - 1], w),
    decreases f1 - k,
{
    hide(c_prod_step);
    if k < f1 {
        lemma_c_prod_upto(rl, w, f0, k + 1, f1);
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
fn prod_eq(fs: &[Factor], f0: usize, f1: usize, t: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bud).n() >= c_prod_eq(r_lens(fs@), t@.len(), f0 as nat, f1 as nat),
        f0 <= f1 <= fs@.len(),
        1 <= t@.len() <= 512,
        forall|j: int| f0 <= j < f1 ==> (#[trigger] fs@[j]).r@.len() <= 512,
    ensures
        r == (prod_pow(fs_nat(fview(fs@).subrange(f0 as int, f1 as int))) == os2ip(t@)),
        old(bud).n() - final(bud).n() == c_prod_eq(r_lens(fs@), t@.len(), f0 as nat, f1 as nat),
{
    hide(crate::load::fixw::c_pow_w);
    hide(crate::load::fixw::c_mul_w);
    let ghost b0 = bud.n();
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
    let mut acc = pad(&one, w, Tracked(bud));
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
            b0 == old(bud).n(),
            b0 >= c_prod_eq(r_lens(fs@), w as nat, f0 as nat, f1 as nat),
            b0 - bud.n() == c_pad(1, w as nat) + c_prod_loop(r_lens(fs@), w as nat, f0 as nat, k as nat),
            z == (prod_pre(fsn, (k - f0) as nat) == 0),
            (!z && ov) ==> prod_pre(fsn, (k - f0) as nat) >= p,
            !ov ==> os2ip(acc@) == prod_pre(fsn, (k - f0) as nat),
        decreases f1 - k,
    {
        let f = &fs[k];
        proof {
            assert(r_lens(fs@)[k as int] == f.r@.len());
            lemma_c_prod_upto(r_lens(fs@), w as nat, f0 as nat, (k + 1) as nat, f1 as nat);
        }
        tick(Tracked(bud), 1);
        let (pw, pov) = crate::load::fixw::pow_w(f.r.as_slice(), f.e, w, Tracked(bud));
        let pz = is_zero(pw.as_slice(), Tracked(bud));
        let zp = !pov & pz;
        let (m, mov) = crate::load::fixw::mul_w(acc.as_slice(), pw.as_slice(), Tracked(bud));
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
    let tz = is_zero(t, Tracked(bud));
    let eq = eqv(acc.as_slice(), t, Tracked(bud));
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
fn basic_q(q: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: (bool, Vec<u8>))
    requires
        old(bud).n() >= c_basic_q(q@.len()),
        1 <= q@.len() <= 512,
    ensures
        r.0 == (q@.last() % 2 == 1 && os2ip(q@) > 2),
        r.1@.len() == q@.len(),
        os2ip(r.1@) > 2,
        os2ip(r.1@) % 2 == 1,
        r.0 ==> r.1@ == q@,
        old(bud).n() - final(bud).n() == c_basic_q(q@.len()),
{
    let three: [u8; 1] = [3];
    proof {
        assert(three@ =~= seq![3u8]);
        lemma_os2ip_small(3);
    }
    let lo = q[q.len() - 1];
    let odd = (lo & 1) == 1;
    let small = lt(q, &three, Tracked(bud));
    let big = !small;
    let d3 = pad(&three, q.len(), Tracked(bud));
    let basic = odd & big;
    let qs = sel(basic, q, d3.as_slice(), Tracked(bud));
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

/// Every factor of `fv[f0..k]` meets `factor_ok` (opaque: lucas_factors' loop carries it as one atom).
#[verifier::opaque]
pub open spec fn factors_ok_to(q: Seq<u8>, a: Seq<u8>, prev: Seq<SpecNode>, fv: Seq<SpecFactor>, f0: int, k: int) -> bool {
    forall|j: int| f0 <= j < k ==> factor_ok(q, a, prev, #[trigger] fv[j])
}

proof fn lemma_factors_ok_step(q: Seq<u8>, a: Seq<u8>, prev: Seq<SpecNode>, fv: Seq<SpecFactor>, f0: int, k: int, ok: bool, one: bool)
    requires
        0 <= f0 <= k < fv.len(),
        ok == factors_ok_to(q, a, prev, fv, f0, k),
        one == factor_ok(q, a, prev, fv[k]),
    ensures
        (ok && one) == factors_ok_to(q, a, prev, fv, f0, k + 1),
{
    reveal(factors_ok_to);
}

/// One factor of `lucas_factors`: its verdict, at the step's cost less the round's unit.
#[ct::secret(qs, qm1, a, ns, fs)] #[ct::public(i, k)]
#[verifier::spinoff_prover]
fn lucas_one(
    qs: &[u8],
    qm1: &[u8],
    a: &[u8],
    ns: &[Node],
    fs: &[Factor],
    i: usize,
    k: usize,
    Ghost(nf): Ghost<Seq<(u64, u64)>>,
    Tracked(bud): Tracked<&mut Budget>,
) -> (r: bool)
    requires
        old(bud).n() >= c_lucas_step(shape(ns@, fs@, nf), i as nat, k as int, qs@.len(), qm1@.len(), a@.len()) - 1,
        1 <= qs@.len() <= 512,
        os2ip(qs@) > 2,
        os2ip(qs@) % 2 == 1,
        os2ip(qm1@) == os2ip(qs@) - 1,
        a@.len() <= qs@.len(),
        i <= ns@.len(),
        nf.len() == ns@.len(),
        k < fs@.len(),
    ensures
        r == factor_ok(qs@, a@, nodes_view(ns@, fs@, nf).take(i as int), fview(fs@)[k as int]),
        old(bud).n() - final(bud).n() == c_lucas_step(shape(ns@, fs@, nf), i as nat, k as int, qs@.len(), qm1@.len(), a@.len()) - 1,
{
    let ghost sh = shape(ns@, fs@, nf);
    let ghost prev = nodes_view(ns@, fs@, nf).take(i as int);
    let f = &fs[k];
    assert(sh.r[k as int] == f.r@.len() && sh.c[k as int] == f.c@.len());
    let cheap = factor_cheap_x(qs, qm1, ns, i, f, Ghost(fs@), Ghost(nf), Tracked(bud));
    if f.c.len() > 0 {
        tick(Tracked(bud), f.c.len() as u64);
    }
    let z: Vec<u8> = vec![0u8; f.c.len()];
    let cs = sel(cheap, f.c.as_slice(), z.as_slice(), Tracked(bud));
    proof {
        assert(fview(fs@)[k as int] == f@);
        if cheap {
            lemma_cof_lt(os2ip(f.c@) as int, os2ip(f.r@) as int, os2ip(qs@) as int);
        } else {
            lemma_os2ip_zero(z@);
        }
    }
    let one = modpow_is_one(qs, cs.as_slice(), a, Tracked(bud));
    proof {
        if !(cheap && !one) {
            assert(!factor_ok(qs@, a@, prev, fview(fs@)[k as int]));
        }
    }
    cheap & !one
}

/// A factor's step has its round's unit.
proof fn lemma_lucas_step_pos(s: PrattShape, i: nat, k: int, lq: nat, lqm1: nat, la: nat)
    ensures
        c_lucas_step(s, i, k, lq, lqm1, la) >= 1,
{
}

/// The first factors cost no more than all.
proof fn lemma_lucas_factors_upto(s: PrattShape, i: nat, lq: nat, lqm1: nat, la: nat, f0: nat, k: nat, f1: nat)
    requires
        k <= f1,
    ensures
        c_lucas_factors(s, i, lq, lqm1, la, f0, k) <= c_lucas_factors(s, i, lq, lqm1, la, f0, f1),
        k > f0 ==> c_lucas_factors(s, i, lq, lqm1, la, f0, k) == c_lucas_factors(s, i, lq, lqm1, la, f0, (k - 1) as nat)
            + c_lucas_step(s, i, k - 1, lq, lqm1, la),
    decreases f1,
{
    hide(c_lucas_step);
    if k < f1 {
        if f1 > f0 {
            lemma_lucas_factors_upto(s, i, lq, lqm1, la, f0, k, (f1 - 1) as nat);
        }
    }
}

/// Every factor of `fs[f0..f1]` meets `factor_ok` against the first `i` nodes, each computed (its Lucas power on a
/// zero exponent when its cheap clauses fail, which keeps modpow's exponent below q), the verdicts ANDed.
#[ct::secret(qs, qm1, a, ns, fs)] #[ct::public(i, f0, f1)]
#[verifier::spinoff_prover]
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
    Tracked(bud): Tracked<&mut Budget>,
) -> (r: bool)
    requires
        old(bud).n() >= c_lucas_factors(shape(ns@, fs@, nf), i as nat, qs@.len(), qm1@.len(), a@.len(), f0 as nat, f1 as nat),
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
        old(bud).n() - final(bud).n() == c_lucas_factors(shape(ns@, fs@, nf), i as nat, qs@.len(), qm1@.len(), a@.len(), f0 as nat, f1 as nat),
{
    hide(factor_ok);
    hide(c_lucas_step);
    hide(shape);
    hide(nodes_view);
    let ghost b0 = bud.n();
    let ghost sh = shape(ns@, fs@, nf);
    let ghost prev = nodes_view(ns@, fs@, nf).take(i as int);
    let mut ok = true;
    let mut k = f0;
    assert(ok == factors_ok_to(qs@, a@, prev, fview(fs@), f0 as int, k as int)) by {
        reveal(factors_ok_to);
    }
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
            ok == factors_ok_to(qs@, a@, prev, fview(fs@), f0 as int, k as int),
            sh == shape(ns@, fs@, nf),
            b0 == old(bud).n(),
            b0 >= c_lucas_factors(sh, i as nat, qs@.len(), qm1@.len(), a@.len(), f0 as nat, f1 as nat),
            b0 - bud.n() == c_lucas_factors(sh, i as nat, qs@.len(), qm1@.len(), a@.len(), f0 as nat, k as nat),
        decreases f1 - k,
    {
        proof {
            lemma_lucas_step_pos(sh, i as nat, k as int, qs@.len(), qm1@.len(), a@.len());
            lemma_lucas_factors_upto(sh, i as nat, qs@.len(), qm1@.len(), a@.len(), f0 as nat, (k + 1) as nat, f1 as nat);
        }
        tick(Tracked(bud), 1);
        let one = lucas_one(qs, qm1, a, ns, fs, i, k, Ghost(nf), Tracked(bud));
        proof {
            lemma_factors_ok_step(qs@, a@, prev, fview(fs@), f0 as int, k as int, ok, one);
        }
        ok = ok & one;
        k += 1;
    }
    assert(ok == (forall|j: int| f0 <= j < f1 ==> factor_ok(qs@, a@, prev, #[trigger] fview(fs@)[j]))) by {
        reveal(factors_ok_to);
    }
    ok
}

/// The factor lengths `factor_cheap` bounds by q's (shape: public).
#[ct::secret(fs)] #[ct::public(ql, f0, f1)]
fn lens_ok(ql: usize, fs: &[Factor], f0: usize, f1: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bud).n() >= f1 - f0,
        f0 <= f1 <= fs@.len(),
    ensures
        r == (forall|k: int| f0 <= k < f1 ==> (#[trigger] fs@[k]).r@.len() <= ql && fs@[k].c@.len() <= ql),
        r == lens_fit(r_lens(fs@), c_lens(fs@), ql as nat, f0 as nat, f1 as nat),
        old(bud).n() - final(bud).n() == f1 - f0,
{
    let ghost b0 = bud.n();
    let mut ok = true;
    let mut k = f0;
    // every factor is read, so the work is the range's length
    while k < f1
        invariant
            f0 <= k <= f1 <= fs@.len(),
            ok == (forall|j: int| f0 <= j < k ==> (#[trigger] fs@[j]).r@.len() <= ql && fs@[j].c@.len() <= ql),
            ok == lens_fit(r_lens(fs@), c_lens(fs@), ql as nat, f0 as nat, k as nat),
            b0 == old(bud).n(),
            b0 >= f1 - f0,
            b0 - bud.n() == k - f0,
        decreases f1 - k,
    {
        tick(Tracked(bud), 1);
        let fit = (fs[k].r.len() <= ql) & (fs[k].c.len() <= ql);
        proof {
            assert(r_lens(fs@)[k as int] == fs@[k as int].r@.len());
            assert(c_lens(fs@)[k as int] == fs@[k as int].c@.len());
            if ok && fit {
                assert forall|j: int| f0 <= j < k + 1 implies (#[trigger] fs@[j]).r@.len() <= ql && fs@[j].c@.len()
                    <= ql by {}
            }
        }
        ok = ok & fit;
        k += 1;
    }
    ok
}

/// The factors' verdict over the node's own factor list.
proof fn lemma_lu_view(nv: SpecNode, prev: Seq<SpecNode>, q: Seq<u8>, a: Seq<u8>, fv: Seq<SpecFactor>, f0: int, f1: int, lu: bool)
    requires
        0 <= f0 <= f1 <= fv.len(),
        nv.fs == fv.subrange(f0, f1),
        nv.q == q,
        nv.a == a,
        lu == (forall|k: int| f0 <= k < f1 ==> factor_ok(q, a, prev, #[trigger] fv[k])),
    ensures
        lu == (forall|j: int| 0 <= j < nv.fs.len() ==> factor_ok(nv.q, nv.a, prev, #[trigger] nv.fs[j])),
{
    if lu {
        assert forall|j: int| 0 <= j < nv.fs.len() implies factor_ok(nv.q, nv.a, prev, #[trigger] nv.fs[j]) by {
            assert(nv.fs[j] == fv[f0 + j]);
        }
    } else {
        let k = choose|k: int| f0 <= k < f1 && !factor_ok(q, a, prev, #[trigger] fv[k]);
        assert(nv.fs[k - f0] == fv[k]);
    }
}

proof fn lemma_check_node_view(ns: Seq<Node>, fs: Seq<Factor>, nf: Seq<(u64, u64)>, i: int)
    requires
        0 <= i < ns.len(),
        layout_wf(ns, fs, nf),
    ensures
        nodes_view(ns, fs, nf)[i].q == ns[i].q@,
        nodes_view(ns, fs, nf)[i].a == ns[i].a@,
        nodes_view(ns, fs, nf)[i].fs == fview(fs).subrange(nf[i].0 as int, nf[i].1 as int),
        nf[i].0 <= nf[i].1 && nf[i].1 <= fs.len(),
        shape(ns, fs, nf).q[i] == ns[i].q@.len(),
        shape(ns, fs, nf).a[i] == ns[i].a@.len(),
        shape(ns, fs, nf).nf == nf,
{
}

/// A factor longer than q's: the node fails (split out of check_node for the rlimit).
proof fn lemma_lens_bad(nv: SpecNode, prev: Seq<SpecNode>, fs: Seq<Factor>, f0: int, f1: int, ql: nat)
    requires
        0 <= f0 <= f1 <= fs.len(),
        nv.fs == fview(fs).subrange(f0, f1),
        nv.q.len() == ql,
        !(forall|k: int| f0 <= k < f1 ==> (#[trigger] fs[k]).r@.len() <= ql && fs[k].c@.len() <= ql),
    ensures
        !node_ok(prev, nv),
{
    let k = choose|k: int| f0 <= k < f1 && !((#[trigger] fs[k]).r@.len() <= ql && fs[k].c@.len() <= ql);
    assert(nv.fs[k - f0] == fs[k]@);
    assert(!factor_ok(nv.q, nv.a, prev, nv.fs[k - f0]));
}

#[verifier::spinoff_prover]
/// `node_ok` of node `i` against the nodes before it. It returns early only on lengths (shape: public).
#[ct::secret(ns, fs)] #[ct::public(nf, i)]
fn check_node(ns: &[Node], fs: &[Factor], nf: &[(u64, u64)], i: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bud).n() >= c_check_node(shape(ns@, fs@, nf@), i as int),
        i < ns@.len(),
        layout_wf(ns@, fs@, nf@),
    ensures
        r == node_ok(nodes_view(ns@, fs@, nf@).take(i as int), nodes_view(ns@, fs@, nf@)[i as int]),
        old(bud).n() - final(bud).n() == c_check_node(shape(ns@, fs@, nf@), i as int),
{
    hide(c_lucas_factors);
    hide(c_prod_eq);
    hide(c_modpow_is_one);
    hide(c_basic_q);
    hide(c_sub1);
    let ghost sh = shape(ns@, fs@, nf@);
    let ghost prev = nodes_view(ns@, fs@, nf@).take(i as int);
    let ghost nv = nodes_view(ns@, fs@, nf@)[i as int];
    let q = ns[i].q.as_slice();
    let a = ns[i].a.as_slice();
    let nfs = fs.len();
    let f0 = nf[i].0 as usize;
    let f1 = nf[i].1 as usize;
    proof {
        // the casts are the identity: nf[i].1 <= fs.len() <= usize::MAX (stated, so no context has to find it)
        let p = nf@[i as int];
        assert(p.0 <= p.1 && p.1 <= nfs);
        assert(p.1 <= usize::MAX);
        assert(f0 == p.0 && f1 == p.1);
    }
    proof {
        lemma_check_node_view(ns@, fs@, nf@, i as int);
    }
    if q.len() < 1 || q.len() > 512 || a.len() > q.len() {
        return q.len() >= 1 && q.len() <= 512 && a.len() <= q.len();
    }
    let lo = lens_ok(q.len(), fs, f0, f1, Tracked(bud));
    if !lo {
        proof {
            lemma_lens_bad(nv, prev, fs@, f0 as int, f1 as int, q@.len());
        }
        return lo;
    }
    let (basic, qs) = basic_q(q, Tracked(bud));
    let qm1 = sub1(qs.as_slice(), Tracked(bud));
    let lu = lucas_factors(qs.as_slice(), qm1.as_slice(), a, ns, fs, i, f0, f1, Ghost(nf@), Tracked(bud));
    let pe = prod_eq(fs, f0, f1, qm1.as_slice(), Tracked(bud));
    let fermat = modpow_is_one(qs.as_slice(), qm1.as_slice(), a, Tracked(bud));
    proof {
        if basic {
            assert(qs@ == q@);
            lemma_lu_view(nv, prev, qs@, a@, fview(fs@), f0 as int, f1 as int, lu);
        }
    }
    basic & lu & pe & fermat
}

/// The first `i` nodes check.
#[verifier::opaque]
pub open spec fn ok_upto(sv: Seq<SpecNode>, i: int) -> bool {
    forall|k: int| 0 <= k < i ==> node_ok(sv.take(k), #[trigger] sv[k])
}

/// One more node's verdict: the ANDed prefix.
proof fn lemma_nodes_ok_step(sv: Seq<SpecNode>, i: int, ok: bool, c: bool)
    requires
        0 <= i < sv.len(),
        ok == ok_upto(sv, i),
        c == node_ok(sv.take(i), sv[i]),
    ensures
        (ok && c) == ok_upto(sv, i + 1),
{
    reveal(ok_upto);
}

proof fn lemma_ok_upto_ends(sv: Seq<SpecNode>)
    ensures
        ok_upto(sv, 0),
        ok_upto(sv, sv.len() as int) == nodes_ok(sv),
{
    reveal(ok_upto);
}

/// The shape has one q per node.
proof fn lemma_shape_q_len(ns: Seq<Node>, fs: Seq<Factor>, nf: Seq<(u64, u64)>)
    ensures
        shape(ns, fs, nf).q.len() == ns.len(),
{
}

/// The first nodes cost no more than all.
proof fn lemma_check_nodes_upto(s: PrattShape, i: nat, n: nat)
    requires
        i <= n,
    ensures
        c_check_nodes_upto(s, i) <= c_check_nodes_upto(s, n),
        i >= 1 ==> c_check_nodes_upto(s, i) == c_check_nodes_upto(s, (i - 1) as nat) + 1 + c_check_node(s, i - 1),
    decreases n,
{
    hide(c_check_node);
    if i < n {
        lemma_check_nodes_upto(s, i, (n - 1) as nat);
    }
}

/// `nodes_ok`: every node checks against the ones before it. Constant time in the nodes' and factors' octets and
/// exponents (a CT root, tools/ct-driver/manifest-parsers.txt): it branches only on the shape, the node count, each
/// node's factor range `nf` and the octet lengths, and every node is checked, the verdicts ANDed.
#[ct::secret(ns, fs)] #[ct::public(nf)]
#[verifier::spinoff_prover]
pub fn check_nodes(ns: &[Node], fs: &[Factor], nf: &[(u64, u64)], Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bud).n() >= c_check_nodes(shape(ns@, fs@, nf@)),
        layout_wf(ns@, fs@, nf@),
    ensures
        r == nodes_ok(nodes_view(ns@, fs@, nf@)),
        old(bud).n() - final(bud).n() == c_check_nodes(shape(ns@, fs@, nf@)),
{
    hide(node_ok);
    hide(nodes_ok);
    hide(c_check_node);
    hide(shape);
    hide(nodes_view);
    let ghost b0 = bud.n();
    let ghost sh = shape(ns@, fs@, nf@);
    let ghost sv = nodes_view(ns@, fs@, nf@);
    let mut ok = true;
    let mut i: usize = 0;
    proof {
        lemma_ok_upto_ends(sv);
        lemma_shape_q_len(ns@, fs@, nf@);
        assert(sv.len() == ns@.len()) by {
            reveal(nodes_view);
        }
    }
    while i < ns.len()
        invariant
            layout_wf(ns@, fs@, nf@),
            sv == nodes_view(ns@, fs@, nf@),
            sv.len() == ns@.len(),
            i <= ns@.len(),
            ok == ok_upto(sv, i as int),
            sh == shape(ns@, fs@, nf@),
            sh.q.len() == ns@.len(),
            b0 == old(bud).n(),
            b0 >= c_check_nodes(sh),
            b0 - bud.n() == c_check_nodes_upto(sh, i as nat),
        decreases ns@.len() - i,
    {
        proof {
            lemma_check_nodes_upto(sh, i as nat + 1, sh.q.len());
        }
        tick(Tracked(bud), 1);
        let c = check_node(ns, fs, nf, i, Tracked(bud));
        proof {
            lemma_nodes_ok_step(sv, i as int, ok, c);
        }
        ok = ok & c;
        i += 1;
    }
    proof {
        lemma_ok_upto_ends(sv);
        lemma_shape_q_len(ns@, fs@, nf@);
    }
    ok
}

/// Some node's prime is `x`. Constant time in the nodes' octets and x's (a CT root): every node is compared.
#[ct::secret(ns, x)]
pub fn prime_listed(ns: &[Node], x: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bud).n() >= c_listed_in(q_lens(ns@), ns@.len() as nat, x@.len()),
    ensures
        r == q_listed(ns@, ns@.len() as int, os2ip(x@)),
        old(bud).n() - final(bud).n() == c_listed_in(q_lens(ns@), ns@.len() as nat, x@.len()),
{
    listed_in(ns, ns.len(), x, Tracked(bud))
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

// =====================================================================================================================
// The check's work bounded: per node, (1 + its factor count) modular powers cubic in its q's length, the factors'
// scans of the earlier nodes and its product's quadratic powers (`b_node`, `lemma_c_check_nodes_sum`); in all, linear
// in the certificate's DER length plus the scans' quadratic term (`lemma_c_check_nodes_der`)
// =====================================================================================================================

/// The shape `layout_wf` gives: one q, a and range per node, each range within the factors.
pub open spec fn shape_wf(s: PrattShape) -> bool {
    &&& s.a.len() == s.q.len() && s.nf.len() == s.q.len() && s.c.len() == s.r.len()
    &&& forall|i: int| 0 <= i < s.nf.len() ==> (#[trigger] s.nf[i]).0 <= s.nf[i].1 && s.nf[i].1 <= s.r.len()
}

pub proof fn lemma_shape_wf(ns: Seq<Node>, fs: Seq<Factor>, nf: Seq<(u64, u64)>)
    requires
        layout_wf(ns, fs, nf),
    ensures
        shape_wf(shape(ns, fs, nf)),
{
}

/// The q lengths of the first i nodes.
pub open spec fn sum_q(ql: Seq<nat>, i: nat) -> nat
    decreases i,
{
    if i == 0 {
        0
    } else {
        sum_q(ql, (i - 1) as nat) + ql[i - 1]
    }
}

/// `listed_in`'s scan grows with x's length, and is at most i + 10 (sum of the q lengths) + 10 i |x|.
pub proof fn lemma_c_listed_in(ql: Seq<nat>, i: nat, lx: nat, ly: nat)
    requires
        lx <= ly,
    ensures
        c_listed_in(ql, i, lx) <= c_listed_in(ql, i, ly),
        c_listed_in(ql, i, ly) <= i + 10 * sum_q(ql, i) + 10 * (i * ly),
    decreases i,
{
    if i > 0 {
        let j = (i - 1) as nat;
        lemma_c_listed_in(ql, j, lx, ly);
        lemma_c_eqv(ql[j as int], ly);
        lemma_cost_step(j, ly);
    }
}

/// One factor of `lucas_factors` (r, c no longer than q): its Lucas power, cubic in |q|, its scan, the rest
/// quadratic.
proof fn lemma_lucas_step_bound(s: PrattShape, i: nat, k: int, lq: nat, la: nat)
    requires
        1 <= lq,
        la <= lq,
        s.r[k] <= lq,
        s.c[k] <= lq,
    ensures
        c_lucas_step(s, i, k, lq, lq, la) <= 1400 * lq * lq * lq + 120 * (lq * lq) + c_listed_in(s.q, i, lq),
{
    let lr = s.r[k];
    let lc = s.c[k];
    lemma_c_rsasp1_cubic(lq, lc, la, lq);
    lemma_c_mul(lc, lr);
    lemma_c_eqv(lc + lr, lq);
    lemma_c_eqv(lr, 1);
    lemma_c_listed_in(s.q, i, lr, lq);
    lemma_mul_le2(lc + lr + 1, lr + 1, 3 * lq, 2 * lq);
    assert((3 * lq) * (2 * lq) == 6 * (lq * lq)) by (nonlinear_arith);
    lemma_mul_is_associative(8, (lc + lr + 1) as int, (lr + 1) as int);
    assert(lq <= lq * lq) by (nonlinear_arith)
        requires
            1 <= lq,
    ;
}

/// The factors `f0..k` of `lucas_factors`, each within its step bound.
proof fn lemma_lucas_bound(s: PrattShape, i: nat, lq: nat, la: nat, f0: nat, k: nat)
    requires
        1 <= lq,
        la <= lq,
        f0 <= k,
        lens_fit(s.r, s.c, lq, f0, k),
    ensures
        c_lucas_factors(s, i, lq, lq, la, f0, k) <= ((k - f0) as nat) * (1400 * lq * lq * lq + 120 * (lq * lq)
            + c_listed_in(s.q, i, lq)),
{
    let m: nat = 1400 * lq * lq * lq + 120 * (lq * lq) + c_listed_in(s.q, i, lq);
    assert forall|j: int| f0 <= j < k implies c_lucas_step(s, i, j, lq, lq, la) <= m by {
        lemma_lucas_step_bound(s, i, j, lq, la);
    }
    lemma_lucas_bound_m(s, i, lq, la, f0, k, m);
}

/// `lemma_lucas_bound` with the per-step bound `m` an atom: the induction has no nonlinear terms in its queries.
proof fn lemma_lucas_bound_m(s: PrattShape, i: nat, lq: nat, la: nat, f0: nat, k: nat, m: nat)
    requires
        f0 <= k,
        forall|j: int| f0 <= j < k ==> c_lucas_step(s, i, j, lq, lq, la) <= m,
    ensures
        c_lucas_factors(s, i, lq, lq, la, f0, k) <= ((k - f0) as nat) * m,
    decreases k,
{
    hide(c_lucas_step);
    if k > f0 {
        let j = (k - 1) as nat;
        lemma_lucas_bound_m(s, i, lq, la, f0, j, m);
        lemma_bound_step(
            c_lucas_factors(s, i, lq, lq, la, f0, j),
            c_lucas_step(s, i, j as int, lq, lq, la),
            (j - f0) as nat,
            m,
        );
    }
}

/// One more step of at most `m` on a sum of `n` such steps (`m` an atom: no nonlinear terms in the caller's query).
proof fn lemma_bound_step(a: nat, st: nat, n: nat, m: nat)
    requires
        a <= n * m,
        st <= m,
    ensures
        a + st <= (n + 1) * m,
{
    lemma_cost_step(n, m);
}

/// One factor of `prod_eq` (r no longer than w): quadratic in w.
proof fn lemma_prod_step_bound(lr: nat, w: nat)
    requires
        1 <= w,
        lr <= w,
    ensures
        c_prod_step(lr, w) <= 5240 * (w * w),
{
    crate::load::fixw::lemma_c_pow_w(lr, w);
    lemma_c_mul(w, w);
    lemma_mul_le2(w + lr + 1, w + lr + 1, 3 * w, 3 * w);
    lemma_mul_le2(w + w + 1, w + 1, 3 * w, 2 * w);
    assert((3 * w) * (3 * w) == 9 * (w * w) && (3 * w) * (2 * w) == 6 * (w * w)) by (nonlinear_arith);
    lemma_mul_is_associative(8, (w + w + 1) as int, (w + 1) as int);
    assert(w <= w * w) by (nonlinear_arith)
        requires
            1 <= w,
    ;
}

/// The factors `f0..k` of `prod_eq`, each within its step bound.
proof fn lemma_prod_bound(rl: Seq<nat>, w: nat, f0: nat, k: nat)
    requires
        1 <= w,
        f0 <= k,
        forall|j: int| f0 <= j < k ==> rl[j] <= w,
    ensures
        c_prod_loop(rl, w, f0, k) <= ((k - f0) as nat) * (5240 * (w * w)),
    decreases k,
{
    if k > f0 {
        let j = (k - 1) as nat;
        lemma_prod_bound(rl, w, f0, j);
        lemma_prod_step_bound(rl[j as int], w);
        lemma_cost_step((j - f0) as nat, 5240 * (w * w));
    }
}

/// Node i's bound: (1 + F) modular powers, each at most 1400 |q|^3 and its quadratic rest, and F scans of the
/// earlier nodes, F its factor count. Nothing for a node past its length guard.
pub open spec fn b_node(s: PrattShape, i: int) -> nat {
    let lq = s.q[i];
    let f = (s.nf[i].1 - s.nf[i].0) as nat;
    if lq < 1 || lq > 512 || s.a[i] > lq {
        0
    } else {
        (1 + f) * (1400 * lq * lq * lq + 5400 * (lq * lq)) + f * c_listed_in(s.q, i as nat, lq)
    }
}

proof fn lemma_node_arith(f: nat, a: nat, q2: nat, l: nat, lu: nat, pl: nat, m: nat, rest: nat)
    requires
        1 <= q2,
        lu <= f * (a + 120 * q2 + l),
        pl <= f * (5240 * q2),
        m <= a + 4 * q2,
        rest <= f + 37 * q2,
    ensures
        lu + pl + m + rest <= (1 + f) * (a + 5400 * q2) + f * l,
{
    assert(f <= f * q2) by (nonlinear_arith)
        requires
            1 <= q2,
            0 <= f,
    ;
    assert(f * (a + 120 * q2 + l) + f * (5240 * q2) + f + 41 * q2 + a <= (1 + f) * (a + 5400 * q2) + f * l)
        by (nonlinear_arith)
        requires
            f <= f * q2,
            1 <= q2,
            0 <= f,
            0 <= a,
            0 <= l,
    ;
}

/// `check_node`'s work is within `b_node`.
pub proof fn lemma_c_check_node(s: PrattShape, i: int)
    requires
        shape_wf(s),
        0 <= i < s.q.len(),
    ensures
        c_check_node(s, i) <= b_node(s, i),
{
    let lq = s.q[i];
    let la = s.a[i];
    let f0 = s.nf[i].0 as nat;
    let f1 = s.nf[i].1 as nat;
    let f = (f1 - f0) as nat;
    if !(lq < 1 || lq > 512 || la > lq) {
        let q2 = lq * lq;
        let a = 1400 * lq * lq * lq;
        let l = c_listed_in(s.q, i as nat, lq);
        assert(lq <= q2) by (nonlinear_arith)
            requires
                1 <= lq,
                q2 == lq * lq,
        ;
        assert(f <= (1 + f) * (a + 5400 * q2) + f * l) by (nonlinear_arith)
            requires
                1 <= q2,
                0 <= f,
                0 <= a,
                0 <= l,
        ;
        if lens_fit(s.r, s.c, lq, f0, f1) {
            lemma_lucas_bound(s, i as nat, lq, la, f0, f1);
            lemma_prod_bound(s.r, lq, f0, f1);
            lemma_c_rsasp1_cubic(lq, lq, la, lq);
            lemma_c_eqv(lq, lq);
            lemma_c_eqv(lq, 1);
            let rest = f + c_basic_q(lq) + c_sub1(lq) + c_pad(1, lq) + lq + c_eqv(lq, lq);
            lemma_node_arith(
                f,
                a,
                q2,
                l,
                c_lucas_factors(s, i as nat, lq, lq, la, f0, f1),
                c_prod_loop(s.r, lq, f0, f1),
                c_modpow_is_one(lq, lq, la),
                rest,
            );
        }
    }
}

/// The nodes `..n`'s bounds, one unit each for `check_nodes`'s loop.
pub open spec fn b_nodes(s: PrattShape, n: nat) -> nat
    decreases n,
{
    if n == 0 {
        0
    } else {
        b_nodes(s, (n - 1) as nat) + 1 + b_node(s, n - 1)
    }
}

/// `check_nodes`'s work as a sum over the nodes.
pub proof fn lemma_c_check_nodes_sum(s: PrattShape, n: nat)
    requires
        shape_wf(s),
        n <= s.q.len(),
    ensures
        c_check_nodes_upto(s, n) <= b_nodes(s, n),
    decreases n,
{
    if n > 0 {
        lemma_c_check_nodes_sum(s, (n - 1) as nat);
        lemma_c_check_node(s, n - 1);
    }
}

/// The factors `f0..k`'s octets in the DER, at least one octet each and their r and c.
pub open spec fn f_sz(s: PrattShape, f0: nat, k: nat) -> nat
    decreases k,
{
    if k <= f0 {
        0
    } else {
        f_sz(s, f0, (k - 1) as nat) + 1 + s.r[k - 1] + s.c[k - 1]
    }
}

/// Node i's octets: at least one, its q and a, and its factors.
pub open spec fn node_sz(s: PrattShape, i: int) -> nat {
    1 + s.q[i] + s.a[i] + f_sz(s, s.nf[i].0 as nat, s.nf[i].1 as nat)
}

/// The nodes `..n`'s octets.
pub open spec fn shape_sz(s: PrattShape, n: nat) -> nat
    decreases n,
{
    if n == 0 {
        0
    } else {
        shape_sz(s, (n - 1) as nat) + node_sz(s, n - 1)
    }
}

proof fn lemma_f_sz_count(s: PrattShape, f0: nat, k: nat)
    requires
        f0 <= k,
    ensures
        f_sz(s, f0, k) >= k - f0,
    decreases k,
{
    if k > f0 {
        lemma_f_sz_count(s, f0, (k - 1) as nat);
    }
}

/// The node count and the q lengths of `..i` are within the size of `..n`.
proof fn lemma_shape_sz_mono(s: PrattShape, i: nat, n: nat)
    requires
        i <= n,
    ensures
        i <= shape_sz(s, i) <= shape_sz(s, n),
        sum_q(s.q, i) <= shape_sz(s, i),
    decreases n,
{
    if n > i {
        lemma_shape_sz_mono(s, i, (n - 1) as nat);
    } else if i > 0 {
        lemma_shape_sz_mono(s, (i - 1) as nat, (i - 1) as nat);
    }
}

proof fn lemma_b_node_closed_arith(f: nat, lq: nat, sz: nat, bb: nat, i: nat, sq: nat, l: nat, bn: nat)
    requires
        1 <= lq <= 512,
        1 + f <= sz,
        i <= bb,
        sq <= bb,
        l <= i + 10 * sq + 10 * (i * lq),
        bn == (1 + f) * (1400 * lq * lq * lq + 5400 * (lq * lq)) + f * l,
    ensures
        1 + bn <= 274877906944 * sz + 8192 * bb * sz,
{
    // |q|^3 <= 512^2 |q| and |q|^2 <= 512 |q|
    lemma_mul_le2(lq, lq, 512, lq);
    lemma_mul_le2(lq * lq, lq, 512 * lq, lq);
    assert((512 * lq) * lq == 512 * (lq * lq)) by (nonlinear_arith);
    assert(1400 * lq * lq * lq == 1400 * ((lq * lq) * lq)) by (nonlinear_arith);
    let x = 1400 * lq * lq * lq + 5400 * (lq * lq);
    assert(x <= 369766400 * lq);
    // (1 + f) x <= 369766400 (1 + f) |q| <= 369766400 * 512 sz
    lemma_mul_le2(1 + f, x, 1 + f, 369766400 * lq);
    assert((1 + f) * (369766400 * lq) == 369766400 * ((1 + f) * lq)) by (nonlinear_arith);
    lemma_mul_le2(1 + f, lq, sz, 512);
    // the scans: f l <= 5131 bb sz
    lemma_mul_le2(i, lq, bb, 512);
    assert(l <= 5131 * bb);
    lemma_mul_le2(f, l, sz, 5131 * bb);
    assert(sz * (5131 * bb) == 5131 * (bb * sz)) by (nonlinear_arith);
    assert(8192 * bb * sz == 8192 * (bb * sz)) by (nonlinear_arith);
}

/// Node i's bound against its own octets, with the scans against all of them (bb).
proof fn lemma_b_node_closed(s: PrattShape, i: int, bb: nat)
    requires
        shape_wf(s),
        0 <= i < s.q.len(),
        shape_sz(s, s.q.len()) <= bb,
    ensures
        1 + b_node(s, i) <= 274877906944 * node_sz(s, i) + 8192 * bb * node_sz(s, i),
{
    let lq = s.q[i];
    let f0 = s.nf[i].0 as nat;
    let f1 = s.nf[i].1 as nat;
    let f = (f1 - f0) as nat;
    let sz = node_sz(s, i);
    if lq < 1 || lq > 512 || s.a[i] > lq {
        assert(1 <= 274877906944 * sz + 8192 * bb * sz) by (nonlinear_arith)
            requires
                1 <= sz,
        ;
    } else {
        lemma_f_sz_count(s, f0, f1);
        lemma_shape_sz_mono(s, i as nat, s.q.len());
        lemma_c_listed_in(s.q, i as nat, lq, lq);
        lemma_b_node_closed_arith(
            f,
            lq,
            sz,
            bb,
            i as nat,
            sum_q(s.q, i as nat),
            c_listed_in(s.q, i as nat, lq),
            b_node(s, i),
        );
    }
}

/// The nodes `..n`'s bounds against their octets.
proof fn lemma_b_nodes_closed(s: PrattShape, n: nat, bb: nat)
    requires
        shape_wf(s),
        n <= s.q.len(),
        shape_sz(s, s.q.len()) <= bb,
    ensures
        b_nodes(s, n) <= 274877906944 * shape_sz(s, n) + 8192 * bb * shape_sz(s, n),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_b_nodes_closed(s, m, bb);
        lemma_b_node_closed(s, m as int, bb);
        let x = shape_sz(s, m);
        let y = node_sz(s, m as int);
        assert(274877906944 * x + 8192 * bb * x + 274877906944 * y + 8192 * bb * y == 274877906944 * (x + y) + 8192
            * bb * (x + y)) by (nonlinear_arith);
    }
}

/// `check_nodes`'s work in closed form: at most 2^38 B + 2^13 B^2 for any B at least the shape's octets
/// (`shape_sz`). The linear term is the modular powers (1 + F per node, each cubic in a q of at most 512 octets); the
/// quadratic one is each factor's scan of the earlier nodes.
pub proof fn lemma_c_check_nodes_closed(s: PrattShape, bb: nat)
    requires
        shape_wf(s),
        shape_sz(s, s.q.len()) <= bb,
    ensures
        c_check_nodes(s) <= 274877906944 * bb + 8192 * bb * bb,
{
    lemma_c_check_nodes_sum(s, s.q.len());
    lemma_b_nodes_closed(s, s.q.len(), bb);
    let z = shape_sz(s, s.q.len());
    assert(274877906944 * z + 8192 * bb * z <= 274877906944 * bb + 8192 * bb * bb) by (nonlinear_arith)
        requires
            z <= bb,
    ;
}

/// The factors' octets, over their views.
pub open spec fn vf_sz(fs: Seq<SpecFactor>) -> nat
    decreases fs.len(),
{
    if fs.len() == 0 {
        0
    } else {
        vf_sz(fs.drop_last()) + 1 + fs.last().r.len() + fs.last().c.len()
    }
}

/// The nodes' octets, over their views.
pub open spec fn vn_sz(ns: Seq<SpecNode>) -> nat
    decreases ns.len(),
{
    if ns.len() == 0 {
        0
    } else {
        vn_sz(ns.drop_last()) + 1 + ns.last().q.len() + ns.last().a.len() + vf_sz(ns.last().fs)
    }
}

proof fn lemma_vf_sz_add(x: Seq<SpecFactor>, y: Seq<SpecFactor>)
    ensures
        vf_sz(x + y) == vf_sz(x) + vf_sz(y),
    decreases y.len(),
{
    if y.len() > 0 {
        lemma_vf_sz_add(x, y.drop_last());
        assert((x + y).drop_last() =~= x + y.drop_last());
        assert((x + y).last() == y.last());
    } else {
        assert(x + y =~= x);
    }
}

proof fn lemma_vn_sz_add(x: Seq<SpecNode>, y: Seq<SpecNode>)
    ensures
        vn_sz(x + y) == vn_sz(x) + vn_sz(y),
    decreases y.len(),
{
    if y.len() > 0 {
        lemma_vn_sz_add(x, y.drop_last());
        assert((x + y).drop_last() =~= x + y.drop_last());
        assert((x + y).last() == y.last());
    } else {
        assert(x + y =~= x);
    }
}

/// An INTEGER takes its tag, its length and its magnitude.
proof fn lemma_spec_int_len(b: Seq<u8>, i: int)
    requires
        spec_int(b, i) is Some,
    ensures
        i + 2 + spec_int(b, i).unwrap().0.len() <= spec_int(b, i).unwrap().1 <= b.len(),
{
}

/// A Factor takes at least one octet and its r and c.
proof fn lemma_spec_factor_len(b: Seq<u8>, i: int)
    requires
        spec_factor(b, i) is Some,
    ensures
        ({
            let (f, j) = spec_factor(b, i).unwrap();
            i + 1 + f.r.len() + f.c.len() <= j
        }),
{
    reveal(spec_factor);
    let (s, e) = spec_expect(b, i, 0x30).unwrap();
    lemma_spec_int_len(b, s);
    let p1 = spec_int(b, s).unwrap().1;
    lemma_spec_int_len(b, p1);
    let p2 = spec_int(b, p1).unwrap().1;
    lemma_spec_int_len(b, p2);
}

proof fn lemma_spec_factors_len(b: Seq<u8>, i: int, end: int)
    requires
        spec_factors(b, i, end) is Some,
    ensures
        vf_sz(spec_factors(b, i, end).unwrap()) <= end - i,
    decreases end - i,
{
    if i < end {
        assert(spec_factor(b, i) is Some);
        let (f, j) = spec_factor(b, i).unwrap();
        assert(i < j <= end && spec_factors(b, j, end) is Some);
        lemma_spec_factor_len(b, i);
        lemma_spec_factors_len(b, j, end);
        let rest = spec_factors(b, j, end).unwrap();
        assert(spec_factors(b, i, end) == Some(seq![f] + rest));
        lemma_vf_sz_add(seq![f], rest);
        assert(seq![f].drop_last() =~= Seq::<SpecFactor>::empty());
        assert(seq![f].last() == f);
        assert(vf_sz(Seq::<SpecFactor>::empty()) == 0);
        assert(vf_sz(seq![f]) == 1 + f.r.len() + f.c.len());
    }
}

/// A Node takes at least one octet, its q and a, and its factors'.
proof fn lemma_spec_node_len(b: Seq<u8>, i: int)
    requires
        spec_node(b, i) is Some,
    ensures
        ({
            let (n, j) = spec_node(b, i).unwrap();
            i + 1 + n.q.len() + n.a.len() + vf_sz(n.fs) <= j
        }),
{
    reveal(spec_node);
    let (s, e) = spec_expect(b, i, 0x30).unwrap();
    lemma_spec_int_len(b, s);
    let p1 = spec_int(b, s).unwrap().1;
    lemma_spec_int_len(b, p1);
    let p2 = spec_int(b, p1).unwrap().1;
    let (fs_s, fs_e) = spec_expect(b, p2, 0x30).unwrap();
    lemma_spec_factors_len(b, fs_s, fs_e);
}

proof fn lemma_spec_nodes_len(b: Seq<u8>, i: int, end: int)
    requires
        spec_nodes(b, i, end) is Some,
    ensures
        vn_sz(spec_nodes(b, i, end).unwrap()) <= end - i,
    decreases end - i,
{
    if i < end {
        assert(spec_node(b, i) is Some);
        let (n, j) = spec_node(b, i).unwrap();
        assert(i < j <= end && spec_nodes(b, j, end) is Some);
        lemma_spec_node_len(b, i);
        lemma_spec_nodes_len(b, j, end);
        let rest = spec_nodes(b, j, end).unwrap();
        assert(spec_nodes(b, i, end) == Some(seq![n] + rest));
        lemma_vn_sz_add(seq![n], rest);
        assert(seq![n].drop_last() =~= Seq::<SpecNode>::empty());
        assert(seq![n].last() == n);
        assert(vn_sz(Seq::<SpecNode>::empty()) == 0);
        assert(vn_sz(seq![n]) == 1 + n.q.len() + n.a.len() + vf_sz(n.fs));
    }
}

/// A certificate's nodes take at most its DER's octets.
pub proof fn lemma_key_cert_sz(b: Seq<u8>)
    requires
        spec_key_cert(b) is Some,
    ensures
        vn_sz(spec_key_cert(b).unwrap().nodes) <= b.len(),
{
    let (s, e) = spec_expect(b, 0, 0x30).unwrap();
    lemma_spec_int_len(b, s);
    let p1 = spec_int(b, s).unwrap().1;
    lemma_spec_int_len(b, p1);
    let p2 = spec_int(b, p1).unwrap().1;
    let (ns, ne) = spec_expect(b, p2, 0x30).unwrap();
    lemma_spec_nodes_len(b, ns, ne);
}

/// The shape's factor octets are the views'.
proof fn lemma_f_sz_view(ns: Seq<Node>, fs: Seq<Factor>, nf: Seq<(u64, u64)>, f0: nat, k: nat)
    requires
        f0 <= k <= fs.len(),
    ensures
        f_sz(shape(ns, fs, nf), f0, k) == vf_sz(fview(fs).subrange(f0 as int, k as int)),
    decreases k,
{
    let v = fview(fs).subrange(f0 as int, k as int);
    if k > f0 {
        lemma_f_sz_view(ns, fs, nf, f0, (k - 1) as nat);
        assert(v.drop_last() =~= fview(fs).subrange(f0 as int, k - 1));
        assert(v.last() == fs[k - 1]@);
    } else {
        assert(v.len() == 0);
    }
}

/// The shape's octets are the views'.
proof fn lemma_shape_sz_view(ns: Seq<Node>, fs: Seq<Factor>, nf: Seq<(u64, u64)>, n: nat)
    requires
        layout_wf(ns, fs, nf),
        n <= ns.len(),
    ensures
        shape_sz(shape(ns, fs, nf), n) == vn_sz(nodes_view(ns, fs, nf).take(n as int)),
    decreases n,
{
    let v = nodes_view(ns, fs, nf).take(n as int);
    if n > 0 {
        let m = n - 1;
        lemma_shape_sz_view(ns, fs, nf, m as nat);
        assert(v.drop_last() =~= nodes_view(ns, fs, nf).take(m));
        assert(v.last() == node_view(ns, fs, nf, m));
        assert(nf[m].0 <= nf[m].1 && nf[m].1 <= fs.len());
        lemma_f_sz_view(ns, fs, nf, nf[m].0 as nat, nf[m].1 as nat);
    } else {
        assert(v.len() == 0);
    }
}

/// `check_nodes`'s work against the certificate's DER `b`, whose nodes these are: at most 2^38 |b| + 2^13 |b|^2.
pub proof fn lemma_c_check_nodes_der(ns: Seq<Node>, fs: Seq<Factor>, nf: Seq<(u64, u64)>, b: Seq<u8>)
    requires
        layout_wf(ns, fs, nf),
        spec_key_cert(b) is Some,
        spec_key_cert(b).unwrap().nodes == nodes_view(ns, fs, nf),
    ensures
        c_check_nodes(shape(ns, fs, nf)) <= 274877906944 * b.len() + 8192 * b.len() * b.len(),
{
    lemma_key_cert_sz(b);
    lemma_shape_sz_view(ns, fs, nf, ns.len());
    assert(nodes_view(ns, fs, nf).take(ns.len() as int) =~= nodes_view(ns, fs, nf));
    lemma_shape_wf(ns, fs, nf);
    lemma_c_check_nodes_closed(shape(ns, fs, nf), b.len());
}

/// `prime_listed`'s work against the certificate's DER `b`, whose nodes these are: at most 11 |b| + 10 |b| |x| (the
/// node count and the q octets are within |b|).
pub proof fn lemma_c_listed_der(ns: Seq<Node>, fs: Seq<Factor>, nf: Seq<(u64, u64)>, b: Seq<u8>, lx: nat)
    requires
        layout_wf(ns, fs, nf),
        spec_key_cert(b) is Some,
        spec_key_cert(b).unwrap().nodes == nodes_view(ns, fs, nf),
    ensures
        c_listed_in(q_lens(ns), ns.len(), lx) <= 11 * b.len() + 10 * b.len() * lx,
{
    lemma_key_cert_sz(b);
    lemma_shape_sz_view(ns, fs, nf, ns.len());
    assert(nodes_view(ns, fs, nf).take(ns.len() as int) =~= nodes_view(ns, fs, nf));
    let s = shape(ns, fs, nf);
    assert(s.q == q_lens(ns));
    lemma_shape_sz_mono(s, ns.len(), ns.len());
    lemma_c_listed_in(q_lens(ns), ns.len(), lx, lx);
    lemma_mul_le2(ns.len(), lx, b.len(), lx);
    assert(10 * b.len() * lx == 10 * (b.len() * lx)) by (nonlinear_arith);
    assert(10 * (ns.len() * lx) == 10 * ns.len() * lx) by (nonlinear_arith);
    assert(shape_sz(s, ns.len()) <= b.len());
}

} // verus!
