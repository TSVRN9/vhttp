//! The RSA loader's arithmetic (req-10a): every clause of `rsa_key_wf` but primality, checked on the key's
//! integers with the quotients the RSA key certificate supplies (`load::pratt`), and `lemma_rsa_wf`, which adds the
//! certificate's primes to conclude `rsa_key_wf`. RFC 8017 §3.1 (n = p q, 3 <= e < n), §3.2 (0 < d < n, e d = 1 mod
//! lambda(n), here modulo p - 1 and q - 1), and the 2048-4096-bit moduli crypto signs with.
use crate::load::big::*;
use crate::load::pratt::*;
#[allow(unused_imports)]
use crypto::bytes::*;
#[allow(unused_imports)]
use crypto::rsa::*;
#[allow(unused_imports)]
use vstd::arithmetic::div_mod::*;
#[allow(unused_imports)]
use vstd::arithmetic::mul::*;
#[allow(unused_imports)]
use vstd::arithmetic::power::*;
#[allow(unused_imports)]
use vstd::arithmetic::power2::*;
use vstd::prelude::*;

verus! {

/// n is a magnitude of 2048 to 4096 bits: 256 octets with the top bit set, or 257 to 512 octets.
pub open spec fn n_bits_ok(n: Seq<u8>) -> bool {
    &&& mag(n)
    &&& (n.len() == 256 && n[0] >= 0x80) || (257 <= n.len() <= 512)
}

/// Every clause of `rsa_key_wf` but primality, with e d = 1 + kp (p - 1) = 1 + kq (q - 1) witnessing the
/// congruences, and the octet lengths the arithmetic needs (every minimal encoding of a valid key meets them).
pub open spec fn rsa_arith(n: Seq<u8>, e: Seq<u8>, d: Seq<u8>, p: Seq<u8>, q: Seq<u8>, kp: Seq<u8>, kq: Seq<u8>) -> bool {
    &&& n_bits_ok(n)
    &&& e.len() <= n.len() && d.len() <= n.len() && p.len() <= n.len() && q.len() <= n.len()
    &&& kp.len() <= 1024 && kq.len() <= 1024
    &&& os2ip(n) == os2ip(p) * os2ip(q)
    &&& os2ip(p) != os2ip(q)
    &&& 3 <= os2ip(e) < os2ip(n)
    &&& 0 < os2ip(d) < os2ip(n)
    &&& os2ip(p) > 2 && os2ip(q) > 2
    &&& os2ip(e) * os2ip(d) == 1 + os2ip(kp) * (os2ip(p) - 1)
    &&& os2ip(e) * os2ip(d) == 1 + os2ip(kq) * (os2ip(q) - 1)
}

/// The certificate's nodes check, and p and q are among their primes.
pub open spec fn rsa_primes(nodes: Seq<SpecNode>, p: Seq<u8>, q: Seq<u8>) -> bool {
    &&& nodes_ok(nodes)
    &&& listed(nodes, os2ip(p))
    &&& listed(nodes, os2ip(q))
}

pub open spec fn key_spec(n: Seq<u8>, e: Seq<u8>, d: Seq<u8>, p: Seq<u8>, q: Seq<u8>) -> RsaKeySpec {
    RsaKeySpec { n: os2ip(n), e: os2ip(e), d: os2ip(d), p: os2ip(p), q: os2ip(q) }
}

proof fn lemma_bitlen_lt(x: nat, k: nat)
    requires
        x < pow(2, k),
    ensures
        bitlen(x) <= k,
    decreases k,
{
    reveal(pow);
    if x > 0 {
        if k == 0 {
            assert(false);
        } else {
            lemma_bitlen_lt(x / 2, (k - 1) as nat);
        }
    }
}

proof fn lemma_bitlen_ge(x: nat, k: nat)
    requires
        pow(2, k) <= x,
    ensures
        bitlen(x) >= k + 1,
    decreases k,
{
    reveal(pow);
    if k > 0 {
        lemma_bitlen_ge(x / 2, (k - 1) as nat);
    }
}

proof fn lemma_256_pow2(j: nat)
    ensures
        p256(j) == pow(2, 8 * j),
{
    lemma_pow_multiplies(2, 8, j);
    lemma2_to64();
    lemma_pow2(8);
}

/// `n_bits_ok` puts the modulus in [2^2047, 2^4096).
proof fn lemma_n_bits(n: Seq<u8>)
    requires
        n_bits_ok(n),
    ensures
        2048 <= bitlen(os2ip(n)) <= 4096,
{
    lemma_mag_bounds(n);
    let x = os2ip(n);
    lemma_256_pow2(512);
    if n.len() < 512 {
        lemma_pow_increases(256, n.len(), 512);
    }
    lemma_bitlen_lt(x, 4096);
    if n.len() == 256 {
        lemma_suf(n, 0);
        assert(n.subrange(0, 256) =~= n);
        lemma_256_pow2(255);
        lemma_p256(255);
        let p = p256(255);
        assert(x >= 128 * p) by (nonlinear_arith)
            requires
                x >= n[0] as int * p,
                n[0] >= 0x80,
                p > 0,
        {
        }
        lemma_pow_adds(2, 7, 2040);
        assert(pow(2, 7) == 128) by (compute_only);
        lemma_bitlen_ge(x, 2047);
    } else {
        lemma_256_pow2(256);
        lemma_pow_increases(256, 256, (n.len() - 1) as nat);
        lemma_bitlen_ge(x, 2048);
    }
}

/// The certificate's arithmetic and primes give `rsa_key_wf`.
pub proof fn lemma_rsa_wf(
    n: Seq<u8>,
    e: Seq<u8>,
    d: Seq<u8>,
    p: Seq<u8>,
    q: Seq<u8>,
    kp: Seq<u8>,
    kq: Seq<u8>,
    nodes: Seq<SpecNode>,
)
    requires
        rsa_arith(n, e, d, p, q, kp, kq),
        rsa_primes(nodes, p, q),
    ensures
        rsa_key_wf(key_spec(n, e, d, p, q)),
{
    let jp = choose|j: int| 0 <= j < nodes.len() && os2ip(#[trigger] nodes[j].q) == os2ip(p);
    lemma_nodes_prime(nodes, jp);
    let jq = choose|j: int| 0 <= j < nodes.len() && os2ip(#[trigger] nodes[j].q) == os2ip(q);
    lemma_nodes_prime(nodes, jq);
    let ed = os2ip(e) * os2ip(d);
    lemma_fundamental_div_mod_converse(ed as int, os2ip(p) - 1, os2ip(kp) as int, 1);
    lemma_fundamental_div_mod_converse(ed as int, os2ip(q) - 1, os2ip(kq) as int, 1);
    lemma_mul_is_commutative(os2ip(kp) as int, os2ip(p) - 1);
    lemma_mul_is_commutative(os2ip(kq) as int, os2ip(q) - 1);
    lemma_n_bits(n);
}

/// `os2ip(x) * os2ip(y) == 1 + os2ip(k) * (os2ip(m) - 1)`, as x y + k = k m + 1 (no subtraction, so no value
/// precondition: the caller runs it on unchecked secrets).
#[ct::secret(x, y, k, m)]
fn congruent(x: &[u8], y: &[u8], k: &[u8], m: &[u8]) -> (r: bool)
    requires
        x@.len() <= 512,
        y@.len() <= 512,
        k@.len() <= 1024,
        m@.len() <= 512,
    ensures
        r == (os2ip(x@) * os2ip(y@) == 1 + os2ip(k@) * (os2ip(m@) - 1)),
{
    let one: [u8; 1] = [1];
    proof {
        assert(one@ =~= seq![1u8]);
        lemma_os2ip_small(1);
    }
    let xy = crate::load::big::mul(x, y);
    let km = crate::load::big::mul(k, m);
    let lhs = crate::load::big::add(xy.as_slice(), k);
    let rhs = crate::load::big::add(km.as_slice(), &one);
    proof {
        let kk = os2ip(k@) as int;
        let mm = os2ip(m@) as int;
        assert(kk * (mm - 1) == kk * mm - kk) by (nonlinear_arith);
    }
    eqv(lhs.as_slice(), rhs.as_slice())
}

/// `rsa_arith`, exactly. Constant time in d, p, q, kp and kq (a CT root, tools/ct-driver/manifest-parsers.txt): it
/// branches only on n, e and the lengths, and every clause on the secrets is computed and the verdicts combined with
/// `&`.
#[ct::secret(d, p, q, kp, kq)] #[ct::public(n, e)]
pub fn rsa_arith_ok(n: &[u8], e: &[u8], d: &[u8], p: &[u8], q: &[u8], kp: &[u8], kq: &[u8]) -> (r: bool)
    ensures
        r == rsa_arith(n@, e@, d@, p@, q@, kp@, kq@),
{
    let l = n.len();
    if l < 256 || l > 512 || n[0] == 0 || (l == 256 && n[0] < 0x80) {
        return false;
    }
    if e.len() > l || d.len() > l || p.len() > l || q.len() > l || kp.len() > 1024 || kq.len() > 1024 {
        return false;
    }
    let pq = crate::load::big::mul(p, q);
    let three: [u8; 1] = [3];
    proof {
        assert(three@ =~= seq![3u8]);
        lemma_os2ip_small(3);
    }
    let shape = eqv(n, pq.as_slice()) & !eqv(p, q);
    let range = !lt(e, &three) & lt(e, n) & !is_zero(d) & lt(d, n) & !lt(p, &three) & !lt(q, &three);
    let cong = congruent(e, d, kp, p) & congruent(e, d, kq, q);
    shape & range & cong
}

} // verus!
