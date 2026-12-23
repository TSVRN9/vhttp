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
use crate::load::pkcs8::copy_at_into;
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
#[allow(unused_imports)]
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

/// The certificate in its flat form (COORD-CT55): its octets `oct` (a copy of its DER; secret), each factor's exponent
/// `es[j]` (secret) and the layout `lay` (public: every field's octet range in `oct`, each node's factor range). No
/// public value lies inside a secret view: the key checks (CT roots) take `oct` and `es` as flat secret slices and the
/// layout's ranges as public ones.
pub struct KeyCert {
    pub oct: Vec<u8>,
    pub es: Vec<u16>,
    pub lay: Ghost<KcLay>,
}

/// The octets at each range `v[i]` of `oct`.
pub open spec fn oview(oct: Seq<u8>, v: Seq<(u64, u64)>) -> Seq<Seq<u8>> {
    Seq::new(v.len(), |i: int| rng(oct, v[i]))
}

/// The factors at ranges `fr`, `fc` of `oct`, factor `j`'s exponent `es[j]`.
pub open spec fn fview(oct: Seq<u8>, es: Seq<u16>, fr: Seq<(u64, u64)>, fc: Seq<(u64, u64)>) -> Seq<SpecFactor> {
    Seq::new(fr.len(), |j: int| SpecFactor { r: rng(oct, fr[j]), e: es[j] as nat, c: rng(oct, fc[j]) })
}

/// One prime, witness and factor range per node, each range within the factors.
pub open spec fn layout_wf(qv: Seq<Seq<u8>>, av: Seq<Seq<u8>>, fv: Seq<SpecFactor>, nf: Seq<(u64, u64)>) -> bool {
    &&& av.len() == qv.len() && nf.len() == qv.len()
    &&& forall|i: int| 0 <= i < nf.len() ==> (#[trigger] nf[i]).0 <= nf[i].1 && nf[i].1 <= fv.len()
}

/// Node `i` with its factors.
pub open spec fn node_view(qv: Seq<Seq<u8>>, av: Seq<Seq<u8>>, fv: Seq<SpecFactor>, nf: Seq<(u64, u64)>, i: int) -> SpecNode {
    SpecNode { q: qv[i], a: av[i], fs: fv.subrange(nf[i].0 as int, nf[i].1 as int) }
}

/// The nodes with their factors.
pub open spec fn nodes_view(qv: Seq<Seq<u8>>, av: Seq<Seq<u8>>, fv: Seq<SpecFactor>, nf: Seq<(u64, u64)>) -> Seq<SpecNode> {
    Seq::new(qv.len(), |i: int| node_view(qv, av, fv, nf, i))
}

/// The flat certificate's ranges: one prime, witness and factor range per node, one cofactor and exponent per factor,
/// every octet range within `[0, len]`, every factor range within the factors.
pub open spec fn flat_wf(
    len: nat,
    nes: nat,
    nq: Seq<(u64, u64)>,
    na: Seq<(u64, u64)>,
    fr: Seq<(u64, u64)>,
    fc: Seq<(u64, u64)>,
    nf: Seq<(u64, u64)>,
) -> bool {
    &&& na.len() == nq.len() && nf.len() == nq.len() && fc.len() == fr.len() && nes == fr.len()
    &&& rs_ok(nq, len) && rs_ok(na, len) && rs_ok(fr, len) && rs_ok(fc, len) && rs_ok(nf, fr.len())
}

/// The nodes of the flat certificate `(oct, es)` at the ranges (opaque: the checks' loops carry it unexpanded).
#[verifier::opaque]
pub open spec fn kview(
    oct: Seq<u8>,
    es: Seq<u16>,
    nq: Seq<(u64, u64)>,
    na: Seq<(u64, u64)>,
    fr: Seq<(u64, u64)>,
    fc: Seq<(u64, u64)>,
    nf: Seq<(u64, u64)>,
) -> Seq<SpecNode> {
    nodes_view(oview(oct, nq), oview(oct, na), fview(oct, es, fr, fc), nf)
}

/// Their shape.
#[verifier::opaque]
pub open spec fn kshape(
    oct: Seq<u8>,
    es: Seq<u16>,
    nq: Seq<(u64, u64)>,
    na: Seq<(u64, u64)>,
    fr: Seq<(u64, u64)>,
    fc: Seq<(u64, u64)>,
    nf: Seq<(u64, u64)>,
) -> PrattShape {
    shape(oview(oct, nq), oview(oct, na), fview(oct, es, fr, fc), nf)
}

/// The flat ranges give the views one prime, witness and factor range per node.
pub proof fn lemma_flat_layout(
    oct: Seq<u8>,
    es: Seq<u16>,
    nq: Seq<(u64, u64)>,
    na: Seq<(u64, u64)>,
    fr: Seq<(u64, u64)>,
    fc: Seq<(u64, u64)>,
    nf: Seq<(u64, u64)>,
)
    requires
        flat_wf(oct.len(), es.len(), nq, na, fr, fc, nf),
    ensures
        layout_wf(oview(oct, nq), oview(oct, na), fview(oct, es, fr, fc), nf),
        oview(oct, nq).len() == nq.len(),
        fview(oct, es, fr, fc).len() == fr.len(),
{
}

/// The ranges the factor checks read: the primes', the factors' octets within `[0, len]`, one cofactor and exponent per
/// factor (opaque: the factor loops carry it unexpanded).
#[verifier::opaque]
pub open spec fn fx_ok(len: nat, nes: nat, nq: Seq<(u64, u64)>, fr: Seq<(u64, u64)>, fc: Seq<(u64, u64)>) -> bool {
    rs_ok(nq, len) && rs_ok(fr, len) && rs_ok(fc, len) && fc.len() == fr.len() && nes == fr.len()
}

/// The flat views' lengths.
pub proof fn lemma_kview_len(
    oct: Seq<u8>,
    es: Seq<u16>,
    nq: Seq<(u64, u64)>,
    na: Seq<(u64, u64)>,
    fr: Seq<(u64, u64)>,
    fc: Seq<(u64, u64)>,
    nf: Seq<(u64, u64)>,
)
    ensures
        kview(oct, es, nq, na, fr, fc, nf).len() == nq.len(),
        kshape(oct, es, nq, na, fr, fc, nf).q.len() == nq.len(),
{
    reveal(kview);
    reveal(kshape);
}

/// The factors' view has one factor per range.
proof fn lemma_kc_fv_len(oct: Seq<u8>, es: Seq<u16>, fr: Seq<(u64, u64)>, fc: Seq<(u64, u64)>)
    ensures
        fview(oct, es, fr, fc).len() == fr.len(),
{
}

impl KeyCert {
    pub open spec fn wf(&self) -> bool {
        kc_lay_wf(self.lay@, self.oct@.len()) && self.es@.len() == self.lay@.fr@.len()
    }

    pub open spec fn qv(&self) -> Seq<Seq<u8>> {
        oview(self.oct@, self.lay@.nq@)
    }

    pub open spec fn av(&self) -> Seq<Seq<u8>> {
        oview(self.oct@, self.lay@.na@)
    }

    pub open spec fn fv(&self) -> Seq<SpecFactor> {
        fview(self.oct@, self.es@, self.lay@.fr@, self.lay@.fc@)
    }
}

impl View for KeyCert {
    type V = SpecKeyCert;

    open spec fn view(&self) -> SpecKeyCert {
        SpecKeyCert {
            kp: rng(self.oct@, self.lay@.kp),
            kq: rng(self.oct@, self.lay@.kq),
            nodes: kview(self.oct@, self.es@, self.lay@.nq@, self.lay@.na@, self.lay@.fr@, self.lay@.fc@, self.lay@.nf@),
        }
    }
}

/// A well-formed certificate's ranges are flat-well-formed, its views laid out, and kp's and kq's lengths its ranges'.
pub proof fn lemma_kc_layout(c: &KeyCert)
    requires
        c.wf(),
    ensures
        flat_wf(c.oct@.len(), c.es@.len(), c.lay@.nq@, c.lay@.na@, c.lay@.fr@, c.lay@.fc@, c.lay@.nf@),
        layout_wf(c.qv(), c.av(), c.fv(), c.lay@.nf@),
        c@.nodes == nodes_view(c.qv(), c.av(), c.fv(), c.lay@.nf@),
        kshape(c.oct@, c.es@, c.lay@.nq@, c.lay@.na@, c.lay@.fr@, c.lay@.fc@, c.lay@.nf@) == shape(c.qv(), c.av(), c.fv(), c.lay@.nf@),
        c.qv().len() == c.lay@.nq@.len(),
        c@.kp.len() == c.lay@.kp.1 - c.lay@.kp.0,
        c@.kq.len() == c.lay@.kq.1 - c.lay@.kq.0,
        c.lay@.kp.1 <= c.oct@.len(),
        c.lay@.kq.1 <= c.oct@.len(),
{
    reveal(kview);
    reveal(kshape);
    lemma_flat_layout(c.oct@, c.es@, c.lay@.nq@, c.lay@.na@, c.lay@.fr@, c.lay@.fc@, c.lay@.nf@);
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

pub proof fn lemma_rsum_push(v: Seq<(u64, u64)>, x: (u64, u64))
    ensures
        rsum(v.push(x)) == rsum(v) + x.1 - x.0,
{
    assert(v.push(x).drop_last() =~= v);
}

/// A factor list's size: one per factor and its prime's and cofactor's octets.
pub open spec fn fsz(fr: Seq<(u64, u64)>, fc: Seq<(u64, u64)>) -> int {
    fr.len() + rsum(fr) + rsum(fc)
}

/// A node list's size: one per node and its prime's and witness's octets.
pub open spec fn nsz(nq: Seq<(u64, u64)>, na: Seq<(u64, u64)>) -> int {
    nq.len() + rsum(nq) + rsum(na)
}

/// The certificate's size: its fields' octets and one per node and factor (`kc_size`).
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
) -> (r: (bool, Ghost<nat>))
    requires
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
        r.1@ <= end - i,
        r.0 ==> fsz(final(fr)@, final(fc)@) - fsz(old(fr)@, old(fc)@) <= end - i,
        r.0 ==> spec_factors(b, i as int, end as int) == Some(
            fl_view(b, final(fr)@, final(fx)@, final(fc)@).subrange(old(fr)@.len() as int, final(fr)@.len() as int),
        ),
        !r.0 ==> spec_factors(b, i as int, end as int) is None,
{
    let ghost (fr0, fx0, fc0) = (fr@, fx@, fc@);
    let ghost l0 = fr@.len() as int;
    let ghost mut work: nat = 0;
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
            work <= k - i,
            fsz(fr@, fc@) - fsz(fr0, fc0) <= k - i,
            spec_factors(b, i as int, end as int) == match spec_factors(b, k as int, end as int) {
                None => None,
                Some(rest) => Some(fl_view(b, fr@, fx@, fc@).subrange(l0, fr@.len() as int) + rest),
            },
        decreases end - k,
    {
        proof {
            work = work + 1;
        }
        let Some((r, x, c, j)) = lay_factor(sh, k, end, Ghost(b), Ghost(sk)) else {
            return (false, Ghost(work));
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
    (true, Ghost(work))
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
) -> (r: (Option<((u64, u64), (u64, u64), usize)>, Ghost<nat>))
    requires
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
        r.1@ <= top - i,
        match r.0 {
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
                &&& r.1@ <= j - i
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
        return (None, Ghost(0));
    };
    let ghost s3 = sk.push(e as nat);
    proof {
        lemma_adv(b, s as int);
    }
    let Some((m1, p1)) = lay_pint(sh, s, e, Ghost(b), Ghost(s3)) else {
        return (None, Ghost(0));
    };
    proof {
        lemma_adv(b, p1 as int);
    }
    let Some((m2, p2)) = lay_pint(sh, p1, e, Ghost(b), Ghost(s3)) else {
        return (None, Ghost(0));
    };
    proof {
        lemma_adv(b, p2 as int);
    }
    let Some((fs_s, fs_e)) = lay_expect_at(sh, p2, 0x30, e, Ghost(b), Ghost(s3)) else {
        return (None, Ghost(0));
    };
    if fs_e != e {
        return (None, Ghost(0));
    }
    let (ok, Ghost(w)) = lay_factors(sh, fs_s, fs_e, Ghost(b), Ghost(s3.push(fs_e as nat)), fr, fx, fc);
    if !ok {
        return (None, Ghost(w));
    }
    (Some(((m1 as u64, p1 as u64), (m2 as u64, p2 as u64), e)), Ghost(w))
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
fn lay_nodes(sh: &[u8], i: usize, end: usize, Ghost(b): Ghost<Seq<u8>>, Ghost(sk): Ghost<Seq<nat>>) -> (r: (
    Option<(Vec<(u64, u64)>, Vec<(u64, u64)>, Vec<(u64, u64)>, Vec<(u64, u64)>, Vec<(u64, u64)>, Vec<(u64, u64)>)>,
    Ghost<nat>,
))
    requires
        sh@ == spec_shape(b),
        i <= end,
        end as nat == top_end(sk, b.len()),
        end as nat <= b.len(),
        i < end ==> at_tag(tstate(b, i as nat), sk),
        sk.len() == 2,
    ensures
        r.1@ <= 2 * (end - i),
        match r.0 {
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
    let ghost mut work: nat = 0;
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
            work <= 2 * (k - i),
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
        let (nd, Ghost(w)) = lay_node(sh, k, end, Ghost(b), Ghost(sk), &mut fr, &mut fx, &mut fc);
        proof {
            work = work + 1 + w;
        }
        let Some((q, a, j)) = nd else {
            return (None, Ghost(work));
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
    (Some((nq, na, nf, fr, fx, fc)), Ghost(work))
}

/// The RsaKeyCertificate that is all of `b`, read from its shape `sh` (the parse branches on `sh` only): its layout.
pub fn key_cert_lay(sh: &[u8], Ghost(b): Ghost<Seq<u8>>) -> (r: (Option<KcLay>, Ghost<nat>))
    requires
        sh@ == spec_shape(b),
    ensures
        r.1@ <= 2 * b.len(),
        match r.0 {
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
        return (None, Ghost(0));
    };
    if e != len {
        return (None, Ghost(0));
    }
    let ghost s1 = s0k.push(e as nat);
    proof {
        lemma_adv(b, s as int);
    }
    let Some((m1, p1)) = lay_pint(sh, s, e, Ghost(b), Ghost(s1)) else {
        return (None, Ghost(0));
    };
    proof {
        lemma_adv(b, p1 as int);
    }
    let Some((m2, p2)) = lay_pint(sh, p1, e, Ghost(b), Ghost(s1)) else {
        return (None, Ghost(0));
    };
    proof {
        lemma_adv(b, p2 as int);
    }
    let Some((ns, ne)) = lay_expect_at(sh, p2, 0x30, e, Ghost(b), Ghost(s1)) else {
        return (None, Ghost(0));
    };
    if ne != e {
        return (None, Ghost(0));
    }
    let (nl, Ghost(w)) = lay_nodes(sh, ns, ne, Ghost(b), Ghost(s1.push(ne as nat)));
    let Some((nq, na, nf, fr, fx, fc)) = nl else {
        return (None, Ghost(w));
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
    (Some(l), Ghost(w))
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

/// `es[j] = x`, out of line: the store's bounds compare sits beside it (CT-ASM), not in `key_cert_fill_into`'s loop.
#[ct::secret(es, x)] #[ct::public(j)]
#[inline(never)]
fn exp_put(es: &mut [u16], j: usize, x: u16)
    requires
        j < old(es)@.len(),
    ensures
        final(es)@ == old(es)@.update(j as int, x),
{
    es[j] = x;
}

/// The certificate's octets and exponents (a CT root: `b`, `oct` and `es` secret, the layout's exponent ranges `fx`
/// public, a flat slice so the root's views hold every byte it reads; CTASM-R17, no allocation, the buffers at `b`'s
/// and the factor count's public lengths): `b` copied whole into `oct`, whose ranges the layout gives, and each
/// factor's exponent read at its range into `es`, the layout walked here.
#[ct::secret(b, oct, es)]
#[ct::public(fx)]
#[inline(never)]
pub fn key_cert_fill_into(fx: &[(u64, u64)], b: &[u8], oct: &mut [u8], es: &mut [u16]) -> (r: Ghost<nat>)
    requires
        rs_ok(fx@, b@.len()),
        rs_short(fx@),
        b@.len() <= MAX_DER,
        old(oct)@.len() == b@.len(),
        old(es)@.len() == fx@.len(),
    ensures
        final(oct)@ == b@,
        final(es)@.len() == fx@.len(),
        forall|j: int| 0 <= j < fx@.len() ==> (#[trigger] final(es)@[j]) as nat == os2ip(rng(b@, fx@[j])),
        r@ == b@.len() + fx@.len(),
{
    let Ghost(w0) = copy_at_into(b, 0, b.len(), oct);
    proof {
        assert(b@.subrange(0, b@.len() as int) =~= b@);
    }
    let m = fx.len();
    let mut j: usize = 0;
    while j < m
        invariant
            rs_ok(fx@, b@.len()),
            rs_short(fx@),
            m == fx@.len(),
            j <= m,
            es@.len() == m,
            forall|j2: int| 0 <= j2 < j ==> (#[trigger] es@[j2]) as nat == os2ip(rng(b@, fx@[j2])),
        decreases m - j,
    {
        let (xs, xe) = fx[j];
        proof {
            assert(fx@[j as int].0 <= fx@[j as int].1 <= b@.len());
            assert(fx@[j as int].1 - fx@[j as int].0 <= 2);
        }
        let x = exp_at(b, xs, xe);
        exp_put(es, j, x);
        j += 1;
    }
    Ghost(w0 + m as nat)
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

/// A certificate's size: its node and factor counts, every node's prime and witness octets, every factor's prime and
/// cofactor octets, and kp's and kq's (`c_key_cert_fill` of its layout).
pub open spec fn kc_size(c: KeyCert) -> int {
    c_key_cert_fill(c.lay@) as int
}

/// The certificate forgotten (tr-43): its octets, which name p and q, and its exponents. One unit per octet and per
/// factor.
pub fn forget_cert(c: &mut KeyCert) -> (w: Ghost<nat>)
    ensures
        final(c).oct@ == zeroed(old(c).oct@.len()),
        final(c).es@ == zeroed16(old(c).es@.len()),
        w@ == old(c).oct@.len() + old(c).es@.len(),
{
    let Ghost(w0) = forget(&mut c.oct);
    let Ghost(w1) = wipe_u16s(c.es.as_mut_slice());
    Ghost(w0 + w1)
}

/// kp and kq are within the certificate's size.
pub proof fn lemma_kc_pq_le(c: &KeyCert)
    requires
        c.wf(),
    ensures
        c@.kp.len() + c@.kq.len() <= kc_size(*c),
{
    lemma_kc_layout(c);
    lemma_rsum_nonneg(c.lay@.nq@, c.oct@.len());
    lemma_rsum_nonneg(c.lay@.na@, c.oct@.len());
    lemma_rsum_nonneg(c.lay@.fr@, c.oct@.len());
    lemma_rsum_nonneg(c.lay@.fc@, c.oct@.len());
}

/// The layout of the RsaKeyCertificate that is all of `b` (`spec_key_cert`): the shape pass (`der_shape`, a CT root),
/// then the parse on the shape (`key_cert_lay`, public). The layout is a function of the shape alone, so it stays apart
/// from the secret octets (`key_cert_build` fills them): the key checks take its ranges as public. The work is linear
/// in `b`'s length (der_shape's 25 per octet, the layout's at most 2).
pub fn key_cert(b: &[u8]) -> (r: (Option<KcLay>, Ghost<nat>))
    ensures
        match r.0 {
            None => spec_key_cert(b@) is None,
            Some(l) => kc_lay_wf(l, b@.len()) && b@.len() <= MAX_DER && spec_key_cert(b@) == Some(kc_lay_view(l, b@))
                && c_key_cert_fill(l) <= b@.len(),
        },
        r.1@ <= 27 * b@.len(),
{
    if b.len() as u64 > MAX_DER {
        proof {
            lemma_key_cert_long(b@);
        }
        return (None, Ghost(0));
    }
    let (sh, Ghost(w0)) = der_shape(b);
    let (lay, Ghost(w1)) = key_cert_lay(sh.as_slice(), Ghost(b@));
    (lay, Ghost(w0 + w1))
}

/// The certificate at layout `l` of `b`: its octets and exponents (`key_cert_fill_into`, a CT root, into buffers of
/// `b`'s and the factor count's lengths). The work is the copy's one per octet and one per factor, which the
/// certificate's size bounds; the size and the node primes are within `b`.
pub fn key_cert_build(l: &KcLay, b: &[u8]) -> (r: (KeyCert, Ghost<nat>))
    requires
        kc_lay_wf(*l, b@.len()),
        b@.len() <= MAX_DER,
        c_key_cert_fill(*l) <= b@.len(),
    ensures
        r.0@ == kc_lay_view(*l, b@),
        r.0.wf(),
        r.0.lay@ == *l,
        kc_size(r.0) <= b@.len(),
        r.0.oct@.len() == b@.len(),
        r.0.es@.len() <= b@.len(),
        forall|i: int| 0 <= i < r.0.qv().len() ==> (#[trigger] r.0.qv()[i]).len() <= b@.len(),
        r.1@ <= 2 * b@.len(),
{
    // the fill's buffers at public lengths (the root allocates nothing, CTASM-R17)
    let mut oct: Vec<u8> = vec![0u8; b.len()];
    let mut es: Vec<u16> = vec![0u16; l.fr.len()];
    let Ghost(w) = key_cert_fill_into(l.fx.as_slice(), b, oct.as_mut_slice(), es.as_mut_slice());
    let c = KeyCert { oct, es, lay: Ghost(*l) };
    proof {
        lemma_kc_view(&c, b@);
    }
    (c, Ghost(w))
}

/// The filled certificate is its layout's view of `b`, and its size and node primes are within `b`; the factor count
/// is within its size.
proof fn lemma_kc_view(c: &KeyCert, b: Seq<u8>)
    requires
        kc_lay_wf(c.lay@, b.len()),
        c.oct@ == b,
        c.es@.len() == c.lay@.fr@.len(),
        forall|j: int| 0 <= j < c.lay@.fr@.len() ==> (#[trigger] c.es@[j]) as nat == os2ip(rng(b, c.lay@.fx@[j])),
        c_key_cert_fill(c.lay@) <= b.len(),
    ensures
        c@ == kc_lay_view(c.lay@, b),
        c.wf(),
        kc_size(*c) <= b.len(),
        c.lay@.fr@.len() <= b.len(),
        forall|i: int| 0 <= i < c.qv().len() ==> (#[trigger] c.qv()[i]).len() <= b.len(),
{
    reveal(kview);
    let l = c.lay@;
    let fl = fl_view(b, l.fr@, l.fx@, l.fc@);
    assert(c.fv() =~= fl);
    assert(c@.nodes =~= nl_view(b, l.nq@, l.na@, l.nf@, fl));
    assert forall|i: int| 0 <= i < c.qv().len() implies (#[trigger] c.qv()[i]).len() <= b.len() by {
        assert(l.nq@[i].0 <= l.nq@[i].1 <= b.len());
    }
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

pub open spec fn q_lens(qv: Seq<Seq<u8>>) -> Seq<nat> {
    qv.map_values(|q: Seq<u8>| q.len())
}

pub open spec fn a_lens(av: Seq<Seq<u8>>) -> Seq<nat> {
    av.map_values(|a: Seq<u8>| a.len())
}

pub open spec fn r_lens(fv: Seq<SpecFactor>) -> Seq<nat> {
    fv.map_values(|f: SpecFactor| f.r.len())
}

pub open spec fn c_lens(fv: Seq<SpecFactor>) -> Seq<nat> {
    fv.map_values(|f: SpecFactor| f.c.len())
}

pub open spec fn shape(qv: Seq<Seq<u8>>, av: Seq<Seq<u8>>, fv: Seq<SpecFactor>, nf: Seq<(u64, u64)>) -> PrattShape {
    PrattShape { q: q_lens(qv), a: a_lens(av), r: r_lens(fv), c: c_lens(fv), nf }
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
#[inline(never)]
fn modpow_is_one(q: &[u8], e: &[u8], a: &[u8]) -> (r: (bool, Ghost<nat>))
    requires
        1 <= q@.len() <= 512,
        os2ip(q@) > 1,
        os2ip(q@) % 2 == 1,
        os2ip(e@) < os2ip(q@),
        a@.len() <= q@.len(),
    ensures
        r.0 == (pow(os2ip(a@) as int, os2ip(e@)) % (os2ip(q@) as int) == 1),
        r.1@ == c_modpow_is_one(q@.len(), e@.len(), a@.len()),
{
    let k = q.len();
    proof {
        lemma_os2ip_bound(q@);
        lemma_os2ip_bound(a@);
        if a@.len() < k {
            lemma_pow_increases(256, a@.len(), k as nat);
        }
    }
    // the k-octet result in a stack buffer of the largest k, 512 (no allocation; ct-check's MIR model takes no
    // `&mut Vec` to `&mut [u8]`)
    let mut sb = [0u8; 512];
    let Ghost(w1) = rsasp1(q, e, a, k, &mut sb);
    let s = vstd::slice::slice_subrange(&sb, 0, k);
    proof {
        let v = pow(os2ip(a@) as int, os2ip(e@)) % (os2ip(q@) as int);
        lemma_mod_bound(pow(os2ip(a@) as int, os2ip(e@)), os2ip(q@) as int);
        lemma_os2ip_i2osp(v as nat, k as nat);
        lemma_i2osp_len(v as nat, k as nat);
        assert(s@ =~= sb@.take(k as int));
        assert(s@.len() == k);
    }
    let (o, Ghost(w2)) = is_one(s);
    proof {
        assert(w1 + w2 == c_modpow_is_one(q@.len(), e@.len(), a@.len()));
    }
    (o, Ghost(w1 + w2))
}

/// Some node of `qv[..upto]` has prime `x`.
pub open spec fn q_listed(qv: Seq<Seq<u8>>, upto: int, x: nat) -> bool {
    exists|j: int| 0 <= j < upto && os2ip(#[trigger] qv[j]) == x
}

/// `listed` over the nodes' views is `q_listed`.
pub proof fn lemma_q_listed(qv: Seq<Seq<u8>>, av: Seq<Seq<u8>>, fv: Seq<SpecFactor>, nf: Seq<(u64, u64)>, upto: int, x: nat)
    requires
        nf.len() == qv.len(),
        0 <= upto <= qv.len(),
    ensures
        listed(nodes_view(qv, av, fv, nf).take(upto), x) == q_listed(qv, upto, x),
{
    let v = nodes_view(qv, av, fv, nf).take(upto);
    if listed(v, x) {
        let j = choose|j: int| 0 <= j < v.len() && os2ip(#[trigger] v[j].q) == x;
        assert(v[j].q == qv[j]);
    }
    if q_listed(qv, upto, x) {
        let j = choose|j: int| 0 <= j < upto && os2ip(#[trigger] qv[j]) == x;
        assert(v[j].q == qv[j]);
    }
}

/// Some node of the first `upto` has prime `x`: every node's prime (at its public range of `oct`) is compared, the
/// verdicts OR-ed.
#[ct::secret(oct, x)] #[ct::public(nq, upto)]
fn listed_in(oct: &[u8], nq: &[(u64, u64)], upto: usize, x: &[u8]) -> (res: (bool, Ghost<nat>))
    requires
        upto <= nq@.len(),
        rs_ok(nq@, oct@.len()),
    ensures
        res.0 == q_listed(oview(oct@, nq@), upto as int, os2ip(x@)),
        res.1@ == c_listed_in(q_lens(oview(oct@, nq@)), upto as nat, x@.len()),
{
    let ghost qv = oview(oct@, nq@);
    let ghost mut work: nat = 0;
    let mut r = false;
    let mut j: usize = 0;
    while j < upto
        invariant
            upto <= nq@.len(),
            rs_ok(nq@, oct@.len()),
            qv == oview(oct@, nq@),
            j <= upto,
            r == q_listed(qv, j as int, os2ip(x@)),
            work == c_listed_in(q_lens(qv), j as nat, x@.len()),
        decreases upto - j,
    {
        let (s, e) = nq[j];
        let ol = oct.len();
        proof {
            assert(s <= e <= ol);
        }
        let q = vstd::slice::slice_subrange(oct, s as usize, e as usize);
        proof {
            assert(q@ == qv[j as int]);
        }
        let (h, Ghost(w)) = eqv(q, x);
        proof {
            if q_listed(qv, j + 1, os2ip(x@)) && !h {
                let m = choose|m: int| 0 <= m < j + 1 && os2ip(#[trigger] qv[m]) == os2ip(x@);
                assert(m < j);
            }
        }
        r = r | h;
        proof {
            assert(q_lens(qv)[j as int] == qv[j as int].len());
            assert(c_listed_in(q_lens(qv), (j + 1) as nat, x@.len()) == work + 1 + w);
            work = work + 1 + w;
        }
        j += 1;
    }
    (r, Ghost(work))
}

/// `factor_cheap` of the factor `(fr, e, fc)` of node `i`, given q - 1 as `qm1`: every clause on the octets is
/// computed and the verdicts combined with `&`.
#[ct::secret(q, qm1, oct, fr, e, fc)] #[ct::public(nq, i)]
#[inline(never)]
fn factor_cheap_x(
    q: &[u8],
    qm1: &[u8],
    oct: &[u8],
    nq: &[(u64, u64)],
    i: usize,
    fr: &[u8],
    e: u16,
    fc: &[u8],
    Ghost(avg): Ghost<Seq<Seq<u8>>>,
    Ghost(fvg): Ghost<Seq<SpecFactor>>,
    Ghost(nfg): Ghost<Seq<(u64, u64)>>,
) -> (r: (bool, Ghost<nat>))
    requires
        i <= nq@.len(),
        nfg.len() == nq@.len(),
        rs_ok(nq@, oct@.len()),
        q@.len() <= 512,
        os2ip(q@) >= 1,
        os2ip(qm1@) == os2ip(q@) - 1,
    ensures
        r.0 == factor_cheap(
            q@,
            nodes_view(oview(oct@, nq@), avg, fvg, nfg).take(i as int),
            SpecFactor { r: fr@, e: e as nat, c: fc@ },
        ),
        r.1@ == c_factor_cheap_x(q_lens(oview(oct@, nq@)), i as nat, q@.len(), qm1@.len(), fr@.len(), fc@.len()),
{
    proof {
        lemma_q_listed(oview(oct@, nq@), avg, fvg, nfg, i as int, os2ip(fr@));
    }
    if fr.len() > q.len() || fc.len() > q.len() {
        // not `false`: a constant tuple is not a CT-front constant
        return (fr.len() <= q.len() && fc.len() <= q.len(), Ghost(0));
    }
    let two: [u8; 1] = [2];
    proof {
        assert(two@ =~= seq![2u8]);
        lemma_os2ip_small(2);
    }
    let e_ok = (e >= 1) & (e <= 4096);
    let (r_small, Ghost(w1)) = lt(fr, &two);
    let r_big = !r_small;
    // c r in the product's stack buffers (no allocation, CTASM-R17)
    let mut pb = Prod { acc: [0u8; PW], s: [0u8; PW], t: [0u8; PW], tp: [0u8; PW] };
    let lcr = fc.len() + fr.len();
    let Ghost(w2) = mul_into(fc, fr, &mut pb);
    let (cof, Ghost(w3)) = eqv(vstd::slice::slice_subrange(&pb.acc, 0, lcr), qm1);
    let (r2, Ghost(w4)) = eqv(fr, &two);
    let (rl, Ghost(w5)) = listed_in(oct, nq, i, fr);
    let src = r2 | rl;
    (e_ok & r_big & cof & src, Ghost(w1 + w2 + w3 + w4 + w5))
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

/// `prod_eq`'s first product: no factor, 1, below 256^w.
proof fn lemma_prod_init(fsn: Seq<(nat, nat)>, w: nat)
    requires
        1 <= w,
    ensures
        os2ip(seq![1u8]) == 1,
        p256(w) >= 256,
        prod_pre(fsn, 0) == 1,
{
    lemma_os2ip_small(1);
    lemma_p256(0);
    lemma_p256(1);
    if w > 1 {
        lemma_pow_increases(256, 1, w);
    }
}

/// Factor `k` of `prod_eq`: the product up to it times its power, and its work.
proof fn lemma_prod_at(fv: Seq<SpecFactor>, w: nat, f0: nat, f1: nat, k: nat)
    requires
        f0 <= k < f1 <= fv.len(),
    ensures
        prod_pre(fs_nat(fv.subrange(f0 as int, f1 as int)), (k + 1 - f0) as nat) == prod_pre(
            fs_nat(fv.subrange(f0 as int, f1 as int)),
            (k - f0) as nat,
        ) * npow(os2ip(fv[k as int].r), fv[k as int].e),
        c_prod_loop(r_lens(fv), w, f0, k + 1) == c_prod_loop(r_lens(fv), w, f0, k) + c_prod_step(fv[k as int].r.len(), w),
{
    let fsn = fs_nat(fv.subrange(f0 as int, f1 as int));
    let i = (k - f0) as nat;
    assert(fsn[i as int] == (os2ip(fv[k as int].r), fv[k as int].e));
    assert(prod_pre(fsn, i + 1) == prod_pre(fsn, i) * npow(fsn[i as int].0, fsn[i as int].1));
    assert(r_lens(fv)[k as int] == fv[k as int].r.len());
}

/// All of `prod_eq`'s factors: the whole product.
proof fn lemma_prod_all(fs: Seq<(nat, nat)>)
    ensures
        prod_pow(fs) == prod_pre(fs, fs.len()),
{
    lemma_prod_split(fs, fs.len());
    assert(prod_from(fs, fs.len()) == 1);
    lemma_mul_basics(prod_pre(fs, fs.len()) as int);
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

/// Factor `k`'s prime octets, at its public range of `oct`, and its exponent.
#[ct::secret(oct, es)] #[ct::public(fr, k)]
#[inline(never)]
fn factor_re<'a>(oct: &'a [u8], es: &[u16], fr: &[(u64, u64)], k: usize, Ghost(fc): Ghost<Seq<(u64, u64)>>) -> (r: (
    &'a [u8],
    u16,
))
    requires
        k < fr@.len(),
        es@.len() == fr@.len(),
        fc.len() == fr@.len(),
        rs_ok(fr@, oct@.len()),
    ensures
        r.0@ == fview(oct@, es@, fr@, fc)[k as int].r,
        r.1 as nat == fview(oct@, es@, fr@, fc)[k as int].e,
{
    let (rs, re) = fr[k];
    let ol = oct.len();
    proof {
        assert(fr@[k as int].0 <= fr@[k as int].1 <= oct@.len());
        assert(rs <= re <= ol);
    }
    (vstd::slice::slice_subrange(oct, rs as usize, re as usize), es[k])
}

/// `prod_pow(fs_nat(..)) == os2ip(t)` over the factors `fs[f0..f1]`: each power r^e by `pow_w` and the product in
/// `t`'s width with an overflow flag (any overflow is a product past t unless a factor is 0, flagged apart), so the
/// work depends only on the lengths and the factor count.
#[ct::secret(oct, es, t)] #[ct::public(fr, f0, f1)]
#[inline(never)]
#[verifier::spinoff_prover]
fn prod_eq(oct: &[u8], es: &[u16], fr: &[(u64, u64)], f0: usize, f1: usize, t: &[u8], Ghost(fc): Ghost<Seq<(u64, u64)>>) -> (r: (
    bool,
    Ghost<nat>,
))
    requires
        f0 <= f1 <= fr@.len(),
        es@.len() == fr@.len(),
        fc.len() == fr@.len(),
        rs_ok(fr@, oct@.len()),
        1 <= t@.len() <= 512,
        forall|j: int| f0 <= j < f1 ==> (#[trigger] fview(oct@, es@, fr@, fc)[j]).r.len() <= 512,
    ensures
        r.0 == (prod_pow(fs_nat(fview(oct@, es@, fr@, fc).subrange(f0 as int, f1 as int))) == os2ip(t@)),
        r.1@ == c_prod_eq(r_lens(fview(oct@, es@, fr@, fc)), t@.len(), f0 as nat, f1 as nat),
{
    hide(npow);
    hide(prod_pow);
    hide(prod_pre);
    hide(c_prod_loop);
    hide(c_prod_step);
    hide(fs_nat);
    let ghost fv = fview(oct@, es@, fr@, fc);
    let ghost mut work: nat = 0;
    let w = t.len();
    let ghost p = p256(w as nat);
    let ghost fsn = fs_nat(fv.subrange(f0 as int, f1 as int));
    let one: [u8; 1] = [1];
    proof {
        assert(one@ =~= seq![1u8]);
        lemma_prod_init(fsn, w as nat);
        assert(c_prod_loop(r_lens(fv), w as nat, f0 as nat, f0 as nat) == 0) by {
            reveal_with_fuel(c_prod_loop, 1);
        }
        assert((f0 - f0) as nat == 0);
    }
    // the running product, r^e and their scratch in stack buffers of the largest w, 512, and the product's
    // buffers (no allocation, CTASM-R17)
    let mut acc = [0u8; 512];
    let mut pw = [0u8; 512];
    let mut sq = [0u8; 512];
    let mut mb = [0u8; 512];
    let mut pb = Prod { acc: [0u8; PW], s: [0u8; PW], t: [0u8; PW], tp: [0u8; PW] };
    let Ghost(w0) = pad_into(&one, w, &mut acc);
    proof { work = work + w0; }
    let mut ov = false;
    let mut z = false;
    let mut k = f0;
    while k < f1
        invariant
            f0 <= k <= f1 <= fr@.len(),
            es@.len() == fr@.len(),
            fc.len() == fr@.len(),
            rs_ok(fr@, oct@.len()),
            fv == fview(oct@, es@, fr@, fc),
            w == t@.len(),
            1 <= w <= 512,
            p == p256(w as nat),
            p >= 256,
            forall|j: int| f0 <= j < f1 ==> (#[trigger] fv[j]).r.len() <= 512,
            fsn == fs_nat(fv.subrange(f0 as int, f1 as int)),
            acc@.len() == 512,
            pw@.len() == 512,
            sq@.len() == 512,
            mb@.len() == 512,
            work == c_pad(1, w as nat) + c_prod_loop(r_lens(fv), w as nat, f0 as nat, k as nat),
            z == (prod_pre(fsn, (k - f0) as nat) == 0),
            (!z && ov) ==> prod_pre(fsn, (k - f0) as nat) >= p,
            !ov ==> os2ip(acc@.subrange(0, w as int)) == prod_pre(fsn, (k - f0) as nat),
        decreases f1 - k,
    {
        let (r, e) = factor_re(oct, es, fr, k, Ghost(fc));
        let (pov, Ghost(w1)) = crate::load::fixw::pow_w_into(
            r,
            e,
            w,
            &mut pw,
            &mut sq,
            &mut mb,
            &mut pb,
        );
        let pws = vstd::slice::slice_subrange(&pw, 0, w);
        let (pz, Ghost(w2)) = is_zero(pws);
        let zp = !pov & pz;
        let ghost a0 = acc@.subrange(0, w as int);
        let (mov, Ghost(w3)) = crate::load::fixw::mul_w_io(&mut acc, w, pws, &mut pb);
        proof {
            lemma_prod_at(fv, w as nat, f0 as nat, f1 as nat, k as nat);
            lemma_prod_step(
                prod_pre(fsn, (k - f0) as nat),
                npow(os2ip(r@), e as nat),
                p,
                z,
                ov,
                os2ip(a0) as int,
                pov,
                os2ip(pws@) as int,
                zp,
                mov,
                os2ip(acc@.subrange(0, w as int)) as int,
            );
        }
        ov = ov | pov | mov;
        z = z | zp;
        proof {
            assert(c_prod_step(r@.len(), w as nat) == 1 + w1 + w2 + w3) by {
                reveal(c_prod_step);
            }
            work = work + 1 + w1 + w2 + w3;
        }
        k += 1;
    }
    let (tz, Ghost(w4)) = is_zero(t);
    let (eq, Ghost(w5)) = eqv(vstd::slice::slice_subrange(&acc, 0, w), t);
    proof {
        assert(fsn.len() == f1 - f0) by {
            reveal(fs_nat);
        }
        lemma_prod_all(fsn);
        lemma_os2ip_bound(t@);
        lemma_prod_end(prod_pre(fsn, fsn.len()), os2ip(t@), p, z, ov, os2ip(acc@.subrange(0, w as int)) as int, tz, eq);
    }
    ((z & tz) | (!z & !ov & eq), Ghost(work + w4 + w5))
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
/// The value goes to `qs[..q.len()]`, the rest of `qs` unchanged (no allocation, CTASM-R17).
#[ct::secret(q, qs)]
#[inline(never)]
fn basic_q_into(q: &[u8], qs: &mut [u8]) -> (r: (bool, Ghost<nat>))
    requires
        1 <= q@.len() <= 512,
        q@.len() <= old(qs)@.len(),
    ensures
        final(qs)@.len() == old(qs)@.len(),
        r.0 == (q@.last() % 2 == 1 && os2ip(q@) > 2),
        os2ip(final(qs)@.subrange(0, q@.len() as int)) > 2,
        os2ip(final(qs)@.subrange(0, q@.len() as int)) % 2 == 1,
        r.0 ==> final(qs)@.subrange(0, q@.len() as int) == q@,
        r.1@ == c_basic_q(q@.len()),
{
    let three: [u8; 1] = [3];
    proof {
        assert(three@ =~= seq![3u8]);
        lemma_os2ip_small(3);
    }
    let lo = q[q.len() - 1];
    let odd = (lo & 1) == 1;
    let (small, Ghost(w1)) = lt(q, &three);
    let big = !small;
    let mut d3b = [0u8; 512];
    let Ghost(w2) = pad_into(&three, q.len(), &mut d3b);
    let d3 = vstd::slice::slice_subrange(&d3b, 0, q.len());
    let basic = odd & big;
    let Ghost(w3) = sel_into(basic, q, d3, qs);
    proof {
        assert(((lo & 1) == 1) == (lo % 2 == 1)) by (bit_vector);
        assert(q@.last() == lo);
        lemma_parity(q@);
        let w = q@.len() as int;
        assert(d3@[w - 1] == d3@.subrange(w - 1, w)[0]);
        assert(d3@.last() == 3);
        lemma_parity(d3@);
        assert(d3@.subrange(0, w) =~= d3@);
        lemma_parity(qs@.subrange(0, w));
    }
    (basic, Ghost(w1 + w2 + w3))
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

/// The factor checks' ghost context: `fv`, `prev` and `sh` are the flat certificate's factors, first `i` nodes and
/// shape, over ranges `fx_ok` bounds (opaque: the factor loop carries it unexpanded).
#[verifier::opaque]
pub open spec fn lu_ctx(
    oct: Seq<u8>,
    es: Seq<u16>,
    nq: Seq<(u64, u64)>,
    fr: Seq<(u64, u64)>,
    fc: Seq<(u64, u64)>,
    av: Seq<Seq<u8>>,
    nf: Seq<(u64, u64)>,
    i: int,
    fv: Seq<SpecFactor>,
    prev: Seq<SpecNode>,
    sh: PrattShape,
) -> bool {
    &&& fx_ok(oct.len(), es.len(), nq, fr, fc)
    &&& fv == fview(oct, es, fr, fc)
    &&& prev == nodes_view(oview(oct, nq), av, fv, nf).take(i)
    &&& sh == shape(oview(oct, nq), av, fv, nf)
}

/// One factor of `lucas_factors`: its verdict and work.
#[ct::secret(qs, qm1, a, oct, es)] #[ct::public(nq, fr, fc, i, k)]
#[verifier::spinoff_prover]
#[inline(never)]
fn lucas_one(
    qs: &[u8],
    qm1: &[u8],
    a: &[u8],
    oct: &[u8],
    es: &[u16],
    nq: &[(u64, u64)],
    fr: &[(u64, u64)],
    fc: &[(u64, u64)],
    i: usize,
    k: usize,
    Ghost(av): Ghost<Seq<Seq<u8>>>,
    Ghost(nf): Ghost<Seq<(u64, u64)>>,
    Ghost(fv): Ghost<Seq<SpecFactor>>,
    Ghost(prev): Ghost<Seq<SpecNode>>,
    Ghost(sh): Ghost<PrattShape>,
) -> (r: (bool, Ghost<nat>))
    requires
        lu_ctx(oct@, es@, nq@, fr@, fc@, av, nf, i as int, fv, prev, sh),
        fv.len() == fr@.len(),
        1 <= qs@.len() <= 512,
        os2ip(qs@) > 2,
        os2ip(qs@) % 2 == 1,
        os2ip(qm1@) == os2ip(qs@) - 1,
        a@.len() <= qs@.len(),
        i <= nq@.len(),
        nf.len() == nq@.len(),
        k < fr@.len(),
        fv[k as int].c.len() <= qs@.len(),
    ensures
        r.0 == factor_ok(qs@, a@, prev, fv[k as int]),
        r.1@ == c_lucas_step(sh, i as nat, k as int, qs@.len(), qm1@.len(), a@.len()),
{
    reveal(lu_ctx);
    reveal(fx_ok);
    let (rs, re) = fr[k];
    let (cs, ce) = fc[k];
    let ol = oct.len();
    proof {
        assert(rs <= re <= ol);
        assert(cs <= ce <= ol);
    }
    let fro = vstd::slice::slice_subrange(oct, rs as usize, re as usize);
    let fco = vstd::slice::slice_subrange(oct, cs as usize, ce as usize);
    let e = es[k];
    let ghost f = fv[k as int];
    proof {
        assert(f == SpecFactor { r: fro@, e: e as nat, c: fco@ });
    }
    let (cheap, Ghost(w1)) = factor_cheap_x(qs, qm1, oct, nq, i, fro, e, fco, Ghost(av), Ghost(fv), Ghost(nf));
    // c or zero in a stack buffer of the longest c, 512 (no allocation, CTASM-R17)
    let lc = fco.len();
    let zb = [0u8; 512];
    let z = vstd::slice::slice_subrange(&zb, 0, lc);
    let mut csb = [0u8; 512];
    let Ghost(w2) = sel_into(cheap, fco, z, &mut csb);
    let cs = vstd::slice::slice_subrange(&csb, 0, lc);
    proof {
        if cheap {
            lemma_cof_lt(os2ip(fco@) as int, os2ip(fro@) as int, os2ip(qs@) as int);
        } else {
            lemma_os2ip_zero(z@);
        }
    }
    let (one, Ghost(w3)) = modpow_is_one(qs, cs, a);
    proof {
        assert(sh.r[k as int] == fro@.len() && sh.c[k as int] == fco@.len());
        // the zeroed cofactor: |c| units
        assert(1 + w1 + fco@.len() + w2 + w3 == c_lucas_step(sh, i as nat, k as int, qs@.len(), qm1@.len(), a@.len()));
        if !(cheap && !one) {
            assert(!factor_ok(qs@, a@, prev, fv[k as int]));
        }
    }
    (cheap & !one, Ghost(1 + w1 + fco.len() as nat + w2 + w3))
}

/// Every factor of `fr[f0..f1]` meets `factor_ok` against the first `i` nodes, each computed (its Lucas power on a
/// zero exponent when its cheap clauses fail, which keeps modpow's exponent below q), the verdicts ANDed.
#[ct::secret(qs, qm1, a, oct, es)] #[ct::public(nq, fr, fc, i, f0, f1)]
#[verifier::spinoff_prover]
#[inline(never)]
fn lucas_factors(
    qs: &[u8],
    qm1: &[u8],
    a: &[u8],
    oct: &[u8],
    es: &[u16],
    nq: &[(u64, u64)],
    fr: &[(u64, u64)],
    fc: &[(u64, u64)],
    i: usize,
    f0: usize,
    f1: usize,
    Ghost(av): Ghost<Seq<Seq<u8>>>,
    Ghost(nf): Ghost<Seq<(u64, u64)>>,
    Ghost(fv): Ghost<Seq<SpecFactor>>,
    Ghost(prev): Ghost<Seq<SpecNode>>,
    Ghost(sh): Ghost<PrattShape>,
) -> (r: (bool, Ghost<nat>))
    requires
        lu_ctx(oct@, es@, nq@, fr@, fc@, av, nf, i as int, fv, prev, sh),
        fv.len() == fr@.len(),
        1 <= qs@.len() <= 512,
        os2ip(qs@) > 2,
        os2ip(qs@) % 2 == 1,
        os2ip(qm1@) == os2ip(qs@) - 1,
        a@.len() <= qs@.len(),
        i <= nq@.len(),
        nf.len() == nq@.len(),
        f0 <= f1 <= fr@.len(),
        forall|j: int| f0 <= j < f1 ==> (#[trigger] fv[j]).c.len() <= qs@.len(),
    ensures
        r.0 == (forall|k: int| f0 <= k < f1 ==> factor_ok(qs@, a@, prev, #[trigger] fv[k])),
        r.1@ == c_lucas_factors(sh, i as nat, qs@.len(), qm1@.len(), a@.len(), f0 as nat, f1 as nat),
{
    hide(factor_ok);
    hide(c_lucas_step);
    let ghost mut work: nat = 0;
    let mut ok = true;
    let mut k = f0;
    proof {
        assert(ok == factors_ok_to(qs@, a@, prev, fv, f0 as int, f0 as int)) by {
            reveal(factors_ok_to);
        }
    }
    while k < f1
        invariant
            1 <= qs@.len() <= 512,
            os2ip(qs@) > 2,
            os2ip(qs@) % 2 == 1,
            os2ip(qm1@) == os2ip(qs@) - 1,
            a@.len() <= qs@.len(),
            i <= nq@.len(),
            nf.len() == nq@.len(),
            lu_ctx(oct@, es@, nq@, fr@, fc@, av, nf, i as int, fv, prev, sh),
            fv.len() == fr@.len(),
            f0 <= k <= f1 <= fr@.len(),
            forall|j: int| f0 <= j < f1 ==> (#[trigger] fv[j]).c.len() <= qs@.len(),
            ok == factors_ok_to(qs@, a@, prev, fv, f0 as int, k as int),
            work == c_lucas_factors(sh, i as nat, qs@.len(), qm1@.len(), a@.len(), f0 as nat, k as nat),
        decreases f1 - k,
    {
        let (one, Ghost(w)) = lucas_one(
            qs,
            qm1,
            a,
            oct,
            es,
            nq,
            fr,
            fc,
            i,
            k,
            Ghost(av),
            Ghost(nf),
            Ghost(fv),
            Ghost(prev),
            Ghost(sh),
        );
        proof {
            lemma_factors_ok_step(qs@, a@, prev, fv, f0 as int, k as int, ok, one);
        }
        ok = ok & one;
        proof {
            assert(c_lucas_factors(sh, i as nat, qs@.len(), qm1@.len(), a@.len(), f0 as nat, (k + 1) as nat)
                == work + c_lucas_step(sh, i as nat, k as int, qs@.len(), qm1@.len(), a@.len()));
            work = work + w;
        }
        k += 1;
    }
    proof {
        assert(ok == (forall|j: int| f0 <= j < f1 ==> factor_ok(qs@, a@, prev, #[trigger] fv[j]))) by {
            reveal(factors_ok_to);
        }
    }
    (ok, Ghost(work))
}

/// Range `k`'s length. Out of line: the shipped code compares `k` with `v`'s length right before it reads the element
/// (inlined, LLVM walks `lens_ok`'s two tables by a tagged byte offset `16 * k | 8`, which CT-ASM's domain bounds by nothing).
#[ct::public(v, k)]
#[inline(never)]
fn range_len(v: &[(u64, u64)], k: usize) -> (r: u64)
    requires
        k < v@.len(),
        v@[k as int].0 <= v@[k as int].1,
    ensures
        r == v@[k as int].1 - v@[k as int].0,
{
    v[k].1 - v[k].0
}

/// The factor lengths `factor_cheap` bounds by q's, read off the public ranges.
#[ct::public(ql, fr, fc, f0, f1)]
fn lens_ok(ql: usize, fr: &[(u64, u64)], fc: &[(u64, u64)], f0: usize, f1: usize, Ghost(oct): Ghost<Seq<u8>>, Ghost(es): Ghost<Seq<u16>>) -> (r: (
    bool,
    Ghost<nat>,
))
    requires
        f0 <= f1 <= fr@.len(),
        fc@.len() == fr@.len(),
        es.len() == fr@.len(),
        rs_ok(fr@, oct.len()),
        rs_ok(fc@, oct.len()),
    ensures
        r.0 == (forall|k: int|
            f0 <= k < f1 ==> (#[trigger] fview(oct, es, fr@, fc@)[k]).r.len() <= ql && fview(oct, es, fr@, fc@)[k].c.len() <= ql),
        r.0 == lens_fit(r_lens(fview(oct, es, fr@, fc@)), c_lens(fview(oct, es, fr@, fc@)), ql as nat, f0 as nat, f1 as nat),
        r.1@ == f1 - f0,
{
    let ghost fv = fview(oct, es, fr@, fc@);
    let ghost mut work: nat = 0;
    let mut ok = true;
    let mut k = f0;
    // every factor is read, so the work is the range's length
    while k < f1
        invariant
            f0 <= k <= f1 <= fr@.len(),
            fc@.len() == fr@.len(),
            es.len() == fr@.len(),
            rs_ok(fr@, oct.len()),
            rs_ok(fc@, oct.len()),
            fv == fview(oct, es, fr@, fc@),
            ok == (forall|j: int| f0 <= j < k ==> (#[trigger] fv[j]).r.len() <= ql && fv[j].c.len() <= ql),
            ok == lens_fit(r_lens(fv), c_lens(fv), ql as nat, f0 as nat, k as nat),
            work == k - f0,
        decreases f1 - k,
    {
        proof {
            assert(fr@[k as int].0 <= fr@[k as int].1);
            assert(fc@[k as int].0 <= fc@[k as int].1);
        }
        let fit = (range_len(fr, k) <= ql as u64) & (range_len(fc, k) <= ql as u64);
        proof {
            assert(fv[k as int].r.len() == fr@[k as int].1 - fr@[k as int].0);
            assert(fv[k as int].c.len() == fc@[k as int].1 - fc@[k as int].0);
            assert(r_lens(fv)[k as int] == fv[k as int].r.len());
            assert(c_lens(fv)[k as int] == fv[k as int].c.len());
            if ok && fit {
                assert forall|j: int| f0 <= j < k + 1 implies (#[trigger] fv[j]).r.len() <= ql && fv[j].c.len() <= ql by {}
            }
        }
        ok = ok & fit;
        proof { work = work + 1; }
        k += 1;
    }
    (ok, Ghost(work))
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

proof fn lemma_check_node_view(qv: Seq<Seq<u8>>, av: Seq<Seq<u8>>, fv: Seq<SpecFactor>, nf: Seq<(u64, u64)>, i: int)
    requires
        0 <= i < qv.len(),
        layout_wf(qv, av, fv, nf),
    ensures
        nodes_view(qv, av, fv, nf)[i].q == qv[i],
        nodes_view(qv, av, fv, nf)[i].a == av[i],
        nodes_view(qv, av, fv, nf)[i].fs == fv.subrange(nf[i].0 as int, nf[i].1 as int),
        nf[i].0 <= nf[i].1 && nf[i].1 <= fv.len(),
        shape(qv, av, fv, nf).q[i] == qv[i].len(),
        shape(qv, av, fv, nf).a[i] == av[i].len(),
        shape(qv, av, fv, nf).nf == nf,
{
}

/// A factor longer than q's: the node fails (split out of check_node for the rlimit).
proof fn lemma_lens_bad(nv: SpecNode, prev: Seq<SpecNode>, fv: Seq<SpecFactor>, f0: int, f1: int, ql: nat)
    requires
        0 <= f0 <= f1 <= fv.len(),
        nv.fs == fv.subrange(f0, f1),
        nv.q.len() == ql,
        !(forall|k: int| f0 <= k < f1 ==> (#[trigger] fv[k]).r.len() <= ql && fv[k].c.len() <= ql),
    ensures
        !node_ok(prev, nv),
{
    let k = choose|k: int| f0 <= k < f1 && !((#[trigger] fv[k]).r.len() <= ql && fv[k].c.len() <= ql);
    assert(nv.fs[k - f0] == fv[k]);
    assert(!factor_ok(nv.q, nv.a, prev, nv.fs[k - f0]));
}

#[verifier::spinoff_prover]
/// `node_ok` of node `i` against the nodes before it. It returns early only on lengths (shape: public).
#[ct::secret(oct, es)] #[ct::public(nq, na, fr, fc, nf, i)]
#[inline(never)]
fn check_node(
    oct: &[u8],
    es: &[u16],
    nq: &[(u64, u64)],
    na: &[(u64, u64)],
    fr: &[(u64, u64)],
    fc: &[(u64, u64)],
    nf: &[(u64, u64)],
    i: usize,
) -> (r: (bool, Ghost<nat>))
    requires
        i < nq@.len(),
        flat_wf(oct@.len(), es@.len(), nq@, na@, fr@, fc@, nf@),
    ensures
        r.0 == node_ok(
            kview(oct@, es@, nq@, na@, fr@, fc@, nf@).take(i as int),
            kview(oct@, es@, nq@, na@, fr@, fc@, nf@)[i as int],
        ),
        r.1@ == c_check_node(kshape(oct@, es@, nq@, na@, fr@, fc@, nf@), i as int),
{
    reveal(kview);
    reveal(kshape);
    let ghost qv = oview(oct@, nq@);
    let ghost av = oview(oct@, na@);
    let ghost fv = fview(oct@, es@, fr@, fc@);
    let ghost sh = shape(qv, av, fv, nf@);
    let ghost prev = nodes_view(qv, av, fv, nf@).take(i as int);
    let ghost nv = nodes_view(qv, av, fv, nf@)[i as int];
    proof {
        lemma_flat_layout(oct@, es@, nq@, na@, fr@, fc@, nf@);
        assert(nq@[i as int].0 <= nq@[i as int].1 <= oct@.len());
        assert(na@[i as int].0 <= na@[i as int].1 <= oct@.len());
    }
    // q's length is checked before a's range is read, a branch of its own: LLVM folds it into one flag with a's
    // otherwise, and the flag's branch tells CT-ASM no length (`setb; or; je`)
    let (qs0, qe0) = nq[i];
    let ol = oct.len();
    proof {
        assert(qs0 <= qe0 <= ol);
    }
    let q = vstd::slice::slice_subrange(oct, qs0 as usize, qe0 as usize);
    proof {
        lemma_check_node_view(qv, av, fv, nf@, i as int);
        assert(q@ == qv[i as int]);
    }
    if q.len() < 1 || q.len() > 512 {
        // not `false`: a constant tuple is not a CT-front constant
        return (q.len() >= 1 && q.len() <= 512, Ghost(0));
    }
    let (as0, ae0) = na[i];
    proof {
        assert(as0 <= ae0 <= ol);
    }
    let a = vstd::slice::slice_subrange(oct, as0 as usize, ae0 as usize);
    proof {
        assert(a@ == av[i as int]);
    }
    if a.len() > q.len() {
        return (a.len() <= q.len(), Ghost(0));
    }
    let nfs = fr.len();
    let f0 = nf[i].0 as usize;
    let f1 = nf[i].1 as usize;
    proof {
        // the casts are the identity: nf[i].1 <= fr.len() <= usize::MAX (stated, so no context has to find it)
        let p = nf@[i as int];
        assert(p.0 <= p.1 && p.1 <= nfs);
        assert(p.1 <= usize::MAX);
        assert(f0 == p.0 && f1 == p.1);
    }
    let (lo, Ghost(w0)) = lens_ok(q.len(), fr, fc, f0, f1, Ghost(oct@), Ghost(es@));
    if !lo {
        proof {
            lemma_lens_bad(nv, prev, fv, f0 as int, f1 as int, q@.len());
        }
        return (lo, Ghost(w0));
    }
    // q's normal form, 1 padded and q - 1 in stack buffers of the largest q, 512 (no allocation, CTASM-R17)
    let lq = q.len();
    let mut qsb = [0u8; 512];
    let mut ob = [0u8; 512];
    let mut qm1b = [0u8; 512];
    let (basic, Ghost(w1)) = basic_q_into(q, &mut qsb);
    let qs = vstd::slice::slice_subrange(&qsb, 0, lq);
    let Ghost(w2) = sub1_into(qs, &mut ob, &mut qm1b);
    let qm1 = vstd::slice::slice_subrange(&qm1b, 0, lq);
    proof {
        reveal(lu_ctx);
        reveal(fx_ok);
        lemma_kc_fv_len(oct@, es@, fr@, fc@);
    }
    let (lu, Ghost(w3)) = lucas_factors(
        qs,
        qm1,
        a,
        oct,
        es,
        nq,
        fr,
        fc,
        i,
        f0,
        f1,
        Ghost(av),
        Ghost(nf@),
        Ghost(fv),
        Ghost(prev),
        Ghost(sh),
    );
    let (pe, Ghost(w4)) = prod_eq(oct, es, fr, f0, f1, qm1, Ghost(fc@));
    let (fermat, Ghost(w5)) = modpow_is_one(qs, qm1, a);
    proof {
        if basic {
            assert(qs@ == q@);
            lemma_lu_view(nv, prev, qs@, a@, fv, f0 as int, f1 as int, lu);
        }
    }
    (basic & lu & pe & fermat, Ghost(w0 + w1 + w2 + w3 + w4 + w5))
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

proof fn lemma_check_nodes_step(sh: PrattShape, i: nat, work: nat, w: nat)
    requires
        work == c_check_nodes_upto(sh, i),
        w == c_check_node(sh, i as int),
    ensures
        c_check_nodes_upto(sh, i + 1) == work + 1 + w,
{
}

/// One iteration of `check_nodes`: the ANDed prefix and the work sum, together.
proof fn lemma_check_nodes_iter(sv: Seq<SpecNode>, sh: PrattShape, i: int, ok: bool, c: bool, work: nat, w: nat)
    requires
        0 <= i < sv.len(),
        ok == ok_upto(sv, i),
        c == node_ok(sv.take(i), sv[i]),
        work == c_check_nodes_upto(sh, i as nat),
        w == c_check_node(sh, i),
    ensures
        (ok && c) == ok_upto(sv, i + 1),
        c_check_nodes_upto(sh, (i + 1) as nat) == work + 1 + w,
{
    lemma_nodes_ok_step(sv, i, ok, c);
    lemma_check_nodes_step(sh, i as nat, work, w);
}

/// `nodes_ok`: every node checks against the ones before it. Constant time in the certificate's octets `oct` and
/// exponents `es` (a CT root, tools/ct-driver/manifest-parsers.txt): it branches only on the public layout (the node
/// count, each field's octet range, each node's factor range) and the octet lengths, and every node is checked, the
/// verdicts ANDed.
#[ct::secret(oct, es)] #[ct::public(nq, na, fr, fc, nf)]
#[verifier::spinoff_prover]
#[inline(never)]
pub fn check_nodes(
    oct: &[u8],
    es: &[u16],
    nq: &[(u64, u64)],
    na: &[(u64, u64)],
    fr: &[(u64, u64)],
    fc: &[(u64, u64)],
    nf: &[(u64, u64)],
) -> (r: (bool, Ghost<nat>))
    requires
        flat_wf(oct@.len(), es@.len(), nq@, na@, fr@, fc@, nf@),
    ensures
        r.0 == nodes_ok(kview(oct@, es@, nq@, na@, fr@, fc@, nf@)),
        r.1@ == c_check_nodes(kshape(oct@, es@, nq@, na@, fr@, fc@, nf@)),
{
    hide(node_ok);
    hide(nodes_ok);
    hide(c_check_node);
    let ghost mut work: nat = 0;
    let ghost sh = kshape(oct@, es@, nq@, na@, fr@, fc@, nf@);
    let ghost sv = kview(oct@, es@, nq@, na@, fr@, fc@, nf@);
    let mut ok = true;
    let mut i: usize = 0;
    proof {
        lemma_ok_upto_ends(sv);
        lemma_kview_len(oct@, es@, nq@, na@, fr@, fc@, nf@);
    }
    while i < nq.len()
        invariant
            flat_wf(oct@.len(), es@.len(), nq@, na@, fr@, fc@, nf@),
            sv == kview(oct@, es@, nq@, na@, fr@, fc@, nf@),
            sv.len() == nq@.len(),
            i <= nq@.len(),
            ok == ok_upto(sv, i as int),
            sh == kshape(oct@, es@, nq@, na@, fr@, fc@, nf@),
            work == c_check_nodes_upto(sh, i as nat),
        decreases nq@.len() - i,
    {
        let (c, Ghost(w)) = check_node(oct, es, nq, na, fr, fc, nf, i);
        proof {
            lemma_kview_len(oct@, es@, nq@, na@, fr@, fc@, nf@);
            lemma_check_nodes_iter(sv, sh, i as int, ok, c, work, w);
            work = work + 1 + w;
        }
        ok = ok & c;
        i += 1;
    }
    proof {
        lemma_kview_len(oct@, es@, nq@, na@, fr@, fc@, nf@);
        lemma_ok_upto_ends(sv);
    }
    (ok, Ghost(work))
}

/// Some node's prime is `x`. Constant time in the certificate's octets and x's (a CT root): every node's prime, at its
/// public range of `oct`, is compared.
#[ct::secret(oct, x)] #[ct::public(nq)]
#[inline(never)]
pub fn prime_listed(oct: &[u8], nq: &[(u64, u64)], x: &[u8]) -> (r: (bool, Ghost<nat>))
    requires
        rs_ok(nq@, oct@.len()),
    ensures
        r.0 == q_listed(oview(oct@, nq@), nq@.len() as int, os2ip(x@)),
        r.1@ == c_listed_in(q_lens(oview(oct@, nq@)), nq@.len() as nat, x@.len()),
{
    listed_in(oct, nq, nq.len(), x)
}

/// `prime_listed`'s verdict is `listed` over the certificate's nodes.
pub proof fn lemma_listed_view(qv: Seq<Seq<u8>>, av: Seq<Seq<u8>>, fv: Seq<SpecFactor>, nf: Seq<(u64, u64)>, x: nat)
    requires
        nf.len() == qv.len(),
    ensures
        listed(nodes_view(qv, av, fv, nf), x) == q_listed(qv, qv.len() as int, x),
{
    lemma_q_listed(qv, av, fv, nf, qv.len() as int, x);
    assert(nodes_view(qv, av, fv, nf).take(qv.len() as int) =~= nodes_view(qv, av, fv, nf));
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

pub proof fn lemma_shape_wf(qv: Seq<Seq<u8>>, av: Seq<Seq<u8>>, fv: Seq<SpecFactor>, nf: Seq<(u64, u64)>)
    requires
        layout_wf(qv, av, fv, nf),
    ensures
        shape_wf(shape(qv, av, fv, nf)),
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
proof fn lemma_f_sz_view(qv: Seq<Seq<u8>>, av: Seq<Seq<u8>>, fv: Seq<SpecFactor>, nf: Seq<(u64, u64)>, f0: nat, k: nat)
    requires
        f0 <= k <= fv.len(),
    ensures
        f_sz(shape(qv, av, fv, nf), f0, k) == vf_sz(fv.subrange(f0 as int, k as int)),
    decreases k,
{
    let v = fv.subrange(f0 as int, k as int);
    if k > f0 {
        lemma_f_sz_view(qv, av, fv, nf, f0, (k - 1) as nat);
        assert(v.drop_last() =~= fv.subrange(f0 as int, k - 1));
        assert(v.last() == fv[k - 1]);
    } else {
        assert(v.len() == 0);
    }
}

/// The shape's octets are the views'.
proof fn lemma_shape_sz_view(qv: Seq<Seq<u8>>, av: Seq<Seq<u8>>, fv: Seq<SpecFactor>, nf: Seq<(u64, u64)>, n: nat)
    requires
        layout_wf(qv, av, fv, nf),
        n <= qv.len(),
    ensures
        shape_sz(shape(qv, av, fv, nf), n) == vn_sz(nodes_view(qv, av, fv, nf).take(n as int)),
    decreases n,
{
    let v = nodes_view(qv, av, fv, nf).take(n as int);
    if n > 0 {
        let m = n - 1;
        lemma_shape_sz_view(qv, av, fv, nf, m as nat);
        assert(v.drop_last() =~= nodes_view(qv, av, fv, nf).take(m));
        assert(v.last() == node_view(qv, av, fv, nf, m));
        assert(nf[m].0 <= nf[m].1 && nf[m].1 <= fv.len());
        lemma_f_sz_view(qv, av, fv, nf, nf[m].0 as nat, nf[m].1 as nat);
    } else {
        assert(v.len() == 0);
    }
}

/// `check_nodes`'s work against the certificate's DER `b`, whose nodes these are: at most 2^38 |b| + 2^13 |b|^2.
pub proof fn lemma_c_check_nodes_der(qv: Seq<Seq<u8>>, av: Seq<Seq<u8>>, fv: Seq<SpecFactor>, nf: Seq<(u64, u64)>, b: Seq<u8>)
    requires
        layout_wf(qv, av, fv, nf),
        spec_key_cert(b) is Some,
        spec_key_cert(b).unwrap().nodes == nodes_view(qv, av, fv, nf),
    ensures
        c_check_nodes(shape(qv, av, fv, nf)) <= 274877906944 * b.len() + 8192 * b.len() * b.len(),
{
    lemma_key_cert_sz(b);
    lemma_shape_sz_view(qv, av, fv, nf, qv.len());
    assert(nodes_view(qv, av, fv, nf).take(qv.len() as int) =~= nodes_view(qv, av, fv, nf));
    lemma_shape_wf(qv, av, fv, nf);
    lemma_c_check_nodes_closed(shape(qv, av, fv, nf), b.len());
}

/// `prime_listed`'s work against the certificate's DER `b`, whose nodes these are: at most 11 |b| + 10 |b| |x| (the
/// node count and the q octets are within |b|).
pub proof fn lemma_c_listed_der(qv: Seq<Seq<u8>>, av: Seq<Seq<u8>>, fv: Seq<SpecFactor>, nf: Seq<(u64, u64)>, b: Seq<u8>, lx: nat)
    requires
        layout_wf(qv, av, fv, nf),
        spec_key_cert(b) is Some,
        spec_key_cert(b).unwrap().nodes == nodes_view(qv, av, fv, nf),
    ensures
        c_listed_in(q_lens(qv), qv.len(), lx) <= 11 * b.len() + 10 * b.len() * lx,
{
    lemma_key_cert_sz(b);
    lemma_shape_sz_view(qv, av, fv, nf, qv.len());
    assert(nodes_view(qv, av, fv, nf).take(qv.len() as int) =~= nodes_view(qv, av, fv, nf));
    let s = shape(qv, av, fv, nf);
    assert(s.q == q_lens(qv));
    lemma_shape_sz_mono(s, qv.len(), qv.len());
    lemma_c_listed_in(q_lens(qv), qv.len(), lx, lx);
    lemma_mul_le2(qv.len(), lx, b.len(), lx);
    assert(10 * b.len() * lx == 10 * (b.len() * lx)) by (nonlinear_arith);
    assert(10 * (qv.len() * lx) == 10 * qv.len() * lx) by (nonlinear_arith);
    assert(shape_sz(s, qv.len()) <= b.len());
}

} // verus!
