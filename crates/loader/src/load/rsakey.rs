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

/// `congruent(x, y, k, m)`: the two products, the two sums, the comparison.
pub open spec fn c_congruent(lx: nat, ly: nat, lk: nat, lm: nat) -> nat {
    c_mul(lx, ly) + c_mul(lk, lm) + c_add(lx + ly, lk) + c_add(lk + lm, 1) + c_eqv(
        max_n(lx + ly, lk) + 1,
        max_n(lk + lm, 1) + 1,
    )
}

/// `rsa_arith_ok`'s length guard: n of 256 to 512 octets, e, d, p and q no longer than n, kp and kq at most 1024.
pub open spec fn rsa_lens_ok(ln: nat, le: nat, ld: nat, lp: nat, lq: nat, lkp: nat, lkq: nat) -> bool {
    256 <= ln <= 512 && le <= ln && ld <= ln && lp <= ln && lq <= ln && lkp <= 1024 && lkq <= 1024
}

/// `rsa_arith_ok`: nothing past a failed length guard, else every clause (`lemma_c_rsa_arith_ok`: at most 64 L^2).
pub open spec fn c_rsa_arith_ok(ln: nat, le: nat, ld: nat, lp: nat, lq: nat, lkp: nat, lkq: nat) -> nat {
    if !rsa_lens_ok(ln, le, ld, lp, lq, lkp, lkq) {
        0
    } else {
        c_mul(lp, lq) + c_rsa_cmp(ln, le, ld, lp, lq) + c_congruent(le, ld, lkp, lp) + c_congruent(le, ld, lkq, lq)
    }
}

/// `rsa_arith_ok`'s comparisons and zero test: n = p q, p != q, 3 <= e < n, d != 0, d < n, p >= 3, q >= 3.
pub open spec fn c_rsa_cmp(ln: nat, le: nat, ld: nat, lp: nat, lq: nat) -> nat {
    c_eqv(ln, lp + lq) + c_eqv(lp, lq) + c_lt(le, 1) + c_lt(le, ln) + ld + c_lt(ld, ln) + c_lt(lp, 1) + c_lt(lq, 1)
}

/// `congruent` is quadratic: the products at most 16 s^2, the rest at most 48 s, s = lx + ly + lk + lm + 1.
proof fn lemma_c_congruent(lx: nat, ly: nat, lk: nat, lm: nat)
    ensures
        c_congruent(lx, ly, lk, lm) <= 16 * (lx + ly + lk + lm + 1) * (lx + ly + lk + lm + 1) + 48 * (lx + ly + lk
            + lm + 1),
{
    let s = lx + ly + lk + lm + 1;
    lemma_c_mul(lx, ly);
    lemma_c_mul(lk, lm);
    lemma_c_eqv(max_n(lx + ly, lk) + 1, max_n(lk + lm, 1) + 1);
    lemma_mul_le2(lx + ly + 1, ly + 1, s, s);
    lemma_mul_le2(lk + lm + 1, lm + 1, s, s);
    lemma_mul_is_associative(8, (lx + ly + 1) as int, (ly + 1) as int);
    lemma_mul_is_associative(8, (lk + lm + 1) as int, (lm + 1) as int);
    lemma_mul_is_associative(16, s as int, s as int);
}

/// The comparisons are linear: at most 25 L + 15.
#[verifier::spinoff_prover]
proof fn lemma_c_rsa_cmp(ln: nat, le: nat, ld: nat, lp: nat, lq: nat)
    ensures
        c_rsa_cmp(ln, le, ld, lp, lq) <= 25 * (ln + le + ld + lp + lq) + 15,
{
    lemma_c_eqv(ln, lp + lq);
    lemma_c_eqv(lp, lq);
    lemma_c_eqv(le, 1);
    lemma_c_eqv(le, ln);
    lemma_c_eqv(ld, ln);
    lemma_c_eqv(lp, 1);
    lemma_c_eqv(lq, 1);
}

proof fn lemma_rsa_arith_sum(l: nat, ll: nat, m: nat, cmp: nat, k1: nat, k2: nat)
    requires
        l >= 256,
        ll == l * l,
        m <= 8 * ll,
        cmp <= 25 * l + 15,
        k1 <= 16 * ll + 48 * l,
        k2 <= 16 * ll + 48 * l,
    ensures
        m + cmp + k1 + k2 <= 64 * ll,
{
    assert(122 * l + 15 <= ll) by (nonlinear_arith)
        requires
            l >= 256,
            ll == l * l,
    ;
}

/// `rsa_arith_ok`'s shape: quadratic in the total length L of its seven inputs, at most 64 L^2.
pub proof fn lemma_c_rsa_arith_ok(ln: nat, le: nat, ld: nat, lp: nat, lq: nat, lkp: nat, lkq: nat)
    ensures
        c_rsa_arith_ok(ln, le, ld, lp, lq, lkp, lkq) <= 64 * (ln + le + ld + lp + lq + lkp + lkq) * (ln + le + ld + lp
            + lq + lkp + lkq),
{
    let l = ln + le + ld + lp + lq + lkp + lkq;
    let ll = l * l;
    lemma_mul_is_associative(64, l as int, l as int);
    if rsa_lens_ok(ln, le, ld, lp, lq, lkp, lkq) {
        let s1 = le + ld + lkp + lp + 1;
        let s2 = le + ld + lkq + lq + 1;
        // each part in its own query: the nonlinear facts of one stay out of the others'
        assert(c_mul(lp, lq) <= 8 * ll) by {
            lemma_c_mul(lp, lq);
            lemma_mul_le2(lp + lq + 1, lq + 1, l, l);
            lemma_mul_is_associative(8, (lp + lq + 1) as int, (lq + 1) as int);
        }
        assert(c_rsa_cmp(ln, le, ld, lp, lq) <= 25 * l + 15) by {
            lemma_c_rsa_cmp(ln, le, ld, lp, lq);
        }
        assert(c_congruent(le, ld, lkp, lp) <= 16 * ll + 48 * l) by {
            lemma_c_congruent(le, ld, lkp, lp);
            lemma_mul_le2(s1, s1, l, l);
            lemma_mul_is_associative(16, s1 as int, s1 as int);
        }
        assert(c_congruent(le, ld, lkq, lq) <= 16 * ll + 48 * l) by {
            lemma_c_congruent(le, ld, lkq, lq);
            lemma_mul_le2(s2, s2, l, l);
            lemma_mul_is_associative(16, s2 as int, s2 as int);
        }
        lemma_rsa_arith_sum(
            l,
            ll,
            c_mul(lp, lq),
            c_rsa_cmp(ln, le, ld, lp, lq),
            c_congruent(le, ld, lkp, lp),
            c_congruent(le, ld, lkq, lq),
        );
    }
}

/// `os2ip(x) * os2ip(y) == 1 + os2ip(k) * (os2ip(m) - 1)`, as x y + k = k m + 1 (no subtraction, so no value
/// precondition: the caller runs it on unchecked secrets).
/// The scratch buffers' length: the longest operand `rsa_arith_ok` forms, `kp * p + 1` (1024 + 512 + 1 octets).
pub const SCR: usize = 1537;

/// `x y == 1 + k (m - 1)`; `xy`, `km`, `lhs` and `rhs` hold both sides' terms, `s0`, `s1` and `s2` the operations'
/// scratch (no allocation, CTASM-R17).
#[ct::secret(x, y, k, m, xy, km, lhs, rhs, s0, s1, s2)]
fn congruent(
    x: &[u8],
    y: &[u8],
    k: &[u8],
    m: &[u8],
    xy: &mut [u8],
    km: &mut [u8],
    lhs: &mut [u8],
    rhs: &mut [u8],
    s0: &mut [u8],
    s1: &mut [u8],
    s2: &mut [u8],
) -> (r: (bool, Ghost<nat>))
    requires
        x@.len() <= 512,
        y@.len() <= 512,
        k@.len() <= 1024,
        m@.len() <= 512,
        old(xy)@.len() == SCR,
        old(km)@.len() == SCR,
        old(lhs)@.len() == SCR,
        old(rhs)@.len() == SCR,
        old(s0)@.len() == SCR,
        old(s1)@.len() == SCR,
        old(s2)@.len() == SCR,
    ensures
        r.0 == (os2ip(x@) * os2ip(y@) == 1 + os2ip(k@) * (os2ip(m@) - 1)),
        r.1@ == c_congruent(x@.len(), y@.len(), k@.len(), m@.len()),
        final(xy)@.len() == SCR,
        final(km)@.len() == SCR,
        final(lhs)@.len() == SCR,
        final(rhs)@.len() == SCR,
        final(s0)@.len() == SCR,
        final(s1)@.len() == SCR,
        final(s2)@.len() == SCR,
{
    // the work is a sum of the callees' named costs: their definitions are not needed here
    hide(c_mul);
    hide(c_add);
    hide(c_eqv);
    let one: [u8; 1] = [1];
    proof {
        assert(one@ =~= seq![1u8]);
        lemma_os2ip_small(1);
    }
    let lxy = x.len() + y.len();
    let lkm = k.len() + m.len();
    let Ghost(w1) = mul_into(x, y, xy, s0, s1, s2);
    let Ghost(w2) = mul_into(k, m, km, s0, s1, s2);
    let Ghost(w3) = add_into(vstd::slice::slice_subrange(xy, 0, lxy), k, s0, s1, lhs);
    let Ghost(w4) = add_into(vstd::slice::slice_subrange(km, 0, lkm), &one, s0, s1, rhs);
    proof {
        let kk = os2ip(k@) as int;
        let mm = os2ip(m@) as int;
        assert(kk * (mm - 1) == kk * mm - kk) by (nonlinear_arith);
    }
    let ll = if lxy < k.len() {
        k.len()
    } else {
        lxy
    } + 1;
    let lr = if lkm < 1 {
        1
    } else {
        lkm
    } + 1;
    let (v, Ghost(w5)) = eqv_into(
        vstd::slice::slice_subrange(lhs, 0, ll),
        vstd::slice::slice_subrange(rhs, 0, lr),
        s0,
        s1,
        s2,
    );
    (v, Ghost(w1 + w2 + w3 + w4 + w5))
}

#[ct::secret(d, p, q, kp, kq)] #[ct::public(n, e)]
#[inline(never)]
pub fn rsa_arith_ok(n: &[u8], e: &[u8], d: &[u8], p: &[u8], q: &[u8], kp: &[u8], kq: &[u8]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == rsa_arith(n@, e@, d@, p@, q@, kp@, kq@),
        r.1@ == c_rsa_arith_ok(n@.len(), e@.len(), d@.len(), p@.len(), q@.len(), kp@.len(), kq@.len()),
{
    // the work is a sum of the callees' named costs: their definitions are not needed here
    hide(c_mul);
    hide(c_eqv);
    hide(c_lt);
    hide(c_congruent);
    let l = n.len();
    // not `false` below: a constant tuple is not a CT-front constant
    if l < 256 || l > 512 {
        return (l >= 256 && l <= 512, Ghost(0));
    }
    if e.len() > l || d.len() > l || p.len() > l || q.len() > l || kp.len() > 1024 || kq.len() > 1024 {
        return (!(e.len() > l || d.len() > l || p.len() > l || q.len() > l || kp.len() > 1024 || kq.len() > 1024), Ghost(0));
    }
    // n's top octet: nonzero, and at least 0x80 at 256 octets (n is public; the verdict joins the others)
    let top = (n[0] != 0) & ((l != 256) | (n[0] >= 0x80));
    // the operands' buffers (CTASM-R17: no allocation in the root), past the length checks
    let mut b0 = [0u8; SCR];
    let mut b1 = [0u8; SCR];
    let mut b2 = [0u8; SCR];
    let mut b3 = [0u8; SCR];
    let mut s0 = [0u8; SCR];
    let mut s1 = [0u8; SCR];
    let mut s2 = [0u8; SCR];
    let Ghost(w1) = mul_into(p, q, &mut b0, &mut s0, &mut s1, &mut s2);
    let three: [u8; 1] = [3];
    proof {
        assert(three@ =~= seq![3u8]);
        lemma_os2ip_small(3);
    }
    let (npq, Ghost(w2)) = eqv_into(n, vstd::slice::slice_subrange(&b0, 0, p.len() + q.len()), &mut s0, &mut s1, &mut s2);
    let (pq_eq, Ghost(w3)) = eqv_into(p, q, &mut s0, &mut s1, &mut s2);
    let shape = npq & !pq_eq;
    let (e3, Ghost(w4)) = lt_into(e, &three, &mut s0, &mut s1, &mut s2);
    let (en, Ghost(w5)) = lt_into(e, n, &mut s0, &mut s1, &mut s2);
    let (dz, Ghost(w6)) = is_zero(d);
    let (dn, Ghost(w7)) = lt_into(d, n, &mut s0, &mut s1, &mut s2);
    let (p3, Ghost(w8)) = lt_into(p, &three, &mut s0, &mut s1, &mut s2);
    let (q3, Ghost(w9)) = lt_into(q, &three, &mut s0, &mut s1, &mut s2);
    let range = !e3 & en & !dz & dn & !p3 & !q3;
    let (cp, Ghost(w10)) = congruent(e, d, kp, p, &mut b0, &mut b1, &mut b2, &mut b3, &mut s0, &mut s1, &mut s2);
    let (cq, Ghost(w11)) = congruent(e, d, kq, q, &mut b0, &mut b1, &mut b2, &mut b3, &mut s0, &mut s1, &mut s2);
    let cong = cp & cq;
    (top & shape & range & cong, Ghost(w1 + w2 + w3 + w4 + w5 + w6 + w7 + w8 + w9 + w10 + w11))
}

} // verus!
