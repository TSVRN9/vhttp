//! Integer arithmetic on big-endian octet strings, valued by OS2IP (RFC 8017 §4.2): what the RSA key checks and the
//! primality certificates need beyond crypto's modular power (`crypto::rsa::rsasp1`). Widths are fixed by the caller,
//! so nothing is resized. Constant time in the octets, proved by ct-check (scripts/ct-check.sh's shell run): every fn
//! the RSA key checks reach (`rsakey::rsa_arith_ok`, `pratt::check_nodes`, `pratt::prime_listed`, CT roots in
//! tools/ct-driver/manifest-parsers.txt) is checked under its `#[ct::secret]` labels, so its control flow, memory indices,
//! divisions and shift amounts depend only on the lengths: carries and borrows are masks and shifts, comparisons and
//! zero tests read every octet and combine with `&` and `|`, and `sel` chooses by a mask. MIR level only: shell's
//! object code is not digested (scripts/ct-binary.sh covers crypto's).
#[allow(unused_imports)]
use crypto::bytes::*;
#[allow(unused_imports)]
use vstd::arithmetic::div_mod::*;
#[allow(unused_imports)]
use vstd::arithmetic::mul::*;
#[allow(unused_imports)]
use vstd::arithmetic::power::*;
use vstd::prelude::*;

verus! {

/// 256^k.
pub open spec fn p256(k: nat) -> int {
    pow(256, k)
}

/// A magnitude: no leading zero octet (zero is the empty string), the form DER's INTEGER magnitudes take.
pub open spec fn mag(s: Seq<u8>) -> bool {
    s.len() == 0 || s[0] != 0
}

/// The larger of two lengths.
pub open spec fn max_n(a: nat, b: nat) -> nat {
    if a < b { b } else { a }
}

/// `pad`: the zeroed vector and the copy.
pub open spec fn c_pad(ls: nat, w: nat) -> nat {
    w + ls
}

/// `add_w`, `sub_w`: the zeroed vector and one pass.
pub open spec fn c_add_w(w: nat) -> nat {
    2 * w
}

pub open spec fn c_sub_w(w: nat) -> nat {
    2 * w
}

/// `mul_small`: the zeroed vector and one pass.
pub open spec fn c_mul_small(la: nat) -> nat {
    2 * la + 1
}

/// `shl8`: the zeroed vector and the copy.
pub open spec fn c_shl8(w: nat) -> nat {
    2 * w + 1
}

/// Row j of `mul`: the accumulator (la + j octets) shifted, a times b[j], padded, added.
pub open spec fn c_mul_row(la: nat, j: nat) -> nat {
    1 + c_shl8(la + j) + c_mul_small(la) + c_pad(la + 1, la + j + 1) + c_add_w(la + j + 1)
}

/// The first j rows of `mul`.
pub open spec fn c_mul_upto(la: nat, j: nat) -> nat
    decreases j,
{
    if j == 0 {
        0
    } else {
        c_mul_upto(la, (j - 1) as nat) + c_mul_row(la, (j - 1) as nat)
    }
}

/// `mul(a, b)`: the zeroed accumulator and lb rows (`lemma_c_mul`: O(lb (la + lb))).
pub open spec fn c_mul(la: nat, lb: nat) -> nat {
    la + c_mul_upto(la, lb)
}

/// `lt`: both padded to the longer, one subtraction.
pub open spec fn c_lt(la: nat, lb: nat) -> nat {
    c_pad(la, max_n(la, lb)) + c_pad(lb, max_n(la, lb)) + c_sub_w(max_n(la, lb))
}

/// `eqv`: two comparisons.
pub open spec fn c_eqv(la: nat, lb: nat) -> nat {
    c_lt(la, lb) + c_lt(lb, la)
}

/// `is_one`: the OR over all but the last octet.
pub open spec fn c_is_one(l: nat) -> nat {
    if l == 0 { 0 } else { (l - 1) as nat }
}

/// `sub1`: 1 padded to l octets, one subtraction.
pub open spec fn c_sub1(l: nat) -> nat {
    c_pad(1, l) + c_sub_w(l)
}

/// `add`: both padded to one octet past the longer, one addition.
pub open spec fn c_add(lx: nat, ly: nat) -> nat {
    c_pad(lx, max_n(lx, ly) + 1) + c_pad(ly, max_n(lx, ly) + 1) + c_add_w(max_n(lx, ly) + 1)
}

/// `sel`: the zeroed vector and one pass.
pub open spec fn c_sel(n: nat) -> nat {
    2 * n
}

/// i c + c = (i + 1) c: a linear loop invariant's step (crypto's bignum lemma of the same name is crate-private).
pub proof fn lemma_cost_step(i: nat, c: nat)
    ensures
        i * c + c == (i + 1) * c,
{
    lemma_mul_is_distributive_add_other_way(c as int, i as int, 1);
}

/// a <= c and b <= d give a b <= c d (naturals).
pub proof fn lemma_mul_le2(a: nat, b: nat, c: nat, d: nat)
    requires
        a <= c,
        b <= d,
    ensures
        a * b <= c * d,
{
    lemma_mul_inequality(a as int, c as int, b as int);
    lemma_mul_inequality(b as int, d as int, c as int);
    lemma_mul_is_commutative(b as int, c as int);
    lemma_mul_is_commutative(d as int, c as int);
}

/// One row of `mul` is linear in la and j.
pub proof fn lemma_c_mul_row(la: nat, j: nat)
    ensures
        c_mul_row(la, j) == 8 * la + 5 * j + 7,
{
}

/// The first j rows of `mul` cost at most j (8 la + 5 j + 7).
pub proof fn lemma_c_mul_upto(la: nat, j: nat)
    ensures
        c_mul_upto(la, j) <= j * (8 * la + 5 * j + 7),
    decreases j,
{
    if j > 0 {
        let i = (j - 1) as nat;
        lemma_c_mul_upto(la, i);
        lemma_c_mul_row(la, i);
        assert(i * (8 * la + 5 * i + 7) + (8 * la + 5 * i + 7) <= j * (8 * la + 5 * j + 7)) by (nonlinear_arith)
            requires
                j == i + 1,
        ;
    }
}

/// `mul`'s shape: quadratic, O(lb (la + lb)) (the accumulator grows by one octet a row).
pub proof fn lemma_c_mul(la: nat, lb: nat)
    ensures
        c_mul(la, lb) <= 8 * (la + lb + 1) * (lb + 1),
{
    lemma_c_mul_upto(la, lb);
    assert(la + lb * (8 * la + 5 * lb + 7) <= 8 * (la + lb + 1) * (lb + 1)) by (nonlinear_arith);
}

/// `lt` and `eqv` are linear: at most 10 (la + lb).
pub proof fn lemma_c_eqv(la: nat, lb: nat)
    ensures
        c_lt(la, lb) <= 5 * (la + lb),
        c_eqv(la, lb) <= 10 * (la + lb),
{
}

pub proof fn lemma_p256(k: nat)
    ensures
        p256(k) > 0,
        p256(k + 1) == 256 * p256(k),
        p256(0) == 1,
{
    lemma_pow_positive(256, k);
    reveal(pow);
}

pub proof fn lemma_os2ip_small(x: u8)
    ensures
        os2ip(Seq::<u8>::empty()) == 0,
        os2ip(seq![x]) == x as nat,
{
    assert(seq![x].drop_last() =~= Seq::<u8>::empty());
    reveal_with_fuel(os2ip, 2);
}

/// OS2IP of the suffix from `i` peels its first octet.
pub proof fn lemma_suf(s: Seq<u8>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        os2ip(s.subrange(i, s.len() as int)) == s[i] as int * p256((s.len() - 1 - i) as nat) + os2ip(
            s.subrange(i + 1, s.len() as int),
        ),
{
    let h = seq![s[i]];
    let t = s.subrange(i + 1, s.len() as int);
    assert(s.subrange(i, s.len() as int) =~= h + t);
    lemma_os2ip_append(h, t);
    lemma_os2ip_small(s[i]);
}

/// OS2IP of `k` zero octets then `s` is OS2IP of `s`.
pub proof fn lemma_zeros_prefix(z: Seq<u8>, s: Seq<u8>)
    requires
        forall|j: int| 0 <= j < z.len() ==> z[j] == 0,
    ensures
        os2ip(z + s) == os2ip(s),
        os2ip(z) == 0,
    decreases z.len(),
{
    if z.len() > 0 {
        let z1 = z.drop_last();
        assert forall|j: int| 0 <= j < z1.len() implies z1[j] == 0 by {
            assert(z1[j] == z[j]);
        }
        lemma_zeros_prefix(z1, s);
        assert(z.last() == z[z.len() - 1]);
        assert(os2ip(z) == os2ip(z1) * 256 + z.last() as nat);
        assert(os2ip(z) == 0);
    } else {
        lemma_os2ip_small(0);
        assert(z =~= Seq::<u8>::empty());
        assert(os2ip(z) == 0);
    }
    lemma_os2ip_append(z, s);
    let p = pow(256, s.len());
    lemma_mul_basics(p);
    assert(os2ip(z) as int * p == 0);
}

/// OS2IP is 0 exactly for strings of zero octets.
pub proof fn lemma_os2ip_zero(s: Seq<u8>)
    ensures
        os2ip(s) == 0 <==> forall|j: int| 0 <= j < s.len() ==> s[j] == 0,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_os2ip_zero(s.drop_last());
        if os2ip(s) == 0 {
            assert forall|j: int| 0 <= j < s.len() implies s[j] == 0 by {
                if j < s.len() - 1 {
                    assert(s[j] == s.drop_last()[j]);
                }
            }
        }
        if forall|j: int| 0 <= j < s.len() ==> s[j] == 0 {
            assert forall|j: int| 0 <= j < s.drop_last().len() implies s.drop_last()[j] == 0 by {
                assert(s[j] == s.drop_last()[j]);
            }
        }
    }
}

/// A nonempty magnitude of `n` octets lies in [256^(n-1), 256^n).
pub proof fn lemma_mag_bounds(s: Seq<u8>)
    requires
        mag(s),
        s.len() > 0,
    ensures
        p256((s.len() - 1) as nat) <= os2ip(s) < p256(s.len()),
{
    lemma_os2ip_bound(s);
    lemma_suf(s, 0);
    assert(s.subrange(0, s.len() as int) =~= s);
    lemma_p256((s.len() - 1) as nat);
    let p = p256((s.len() - 1) as nat);
    assert(s[0] as int * p >= p) by (nonlinear_arith)
        requires
            s[0] as int >= 1,
            p > 0,
    ;
}

/// OS2IP's parity is its last octet's.
pub proof fn lemma_parity(s: Seq<u8>)
    requires
        s.len() > 0,
    ensures
        os2ip(s) % 2 == s.last() % 2,
{
    let x = os2ip(s.drop_last());
    assert(os2ip(s) == x * 256 + s.last() as nat);
    assert((x * 256 + s.last() as int) % 2 == s.last() as int % 2) by (nonlinear_arith);
}

/// `os2ip(s[i..w])` by its first octet (`lemma_suf` on the prefix `s[..w]`).
pub proof fn lemma_suf_w(s: Seq<u8>, i: int, w: int)
    requires
        0 <= i < w <= s.len(),
    ensures
        os2ip(s.subrange(i, w)) == s[i] as int * p256((w - 1 - i) as nat) + os2ip(s.subrange(i + 1, w)),
{
    let h = seq![s[i]];
    let t = s.subrange(i + 1, w);
    assert(s.subrange(i, w) =~= h + t);
    lemma_os2ip_append(h, t);
    lemma_os2ip_small(s[i]);
}

/// `w - s.len()` zero octets, then `s`, into `r[..w]`; the rest of `r` unchanged (no allocation, CTASM-R17).
#[ct::secret(s, r)] #[ct::public(w)]
pub fn pad_into(s: &[u8], w: usize, r: &mut [u8]) -> (res: Ghost<nat>)
    requires
        s@.len() <= w <= old(r)@.len(),
    ensures
        final(r)@.len() == old(r)@.len(),
        os2ip(final(r)@.subrange(0, w as int)) == os2ip(s@),
        final(r)@.subrange((w - s@.len()) as int, w as int) == s@,
        res@ == c_pad(s@.len(), w as nat),
{
    let ghost mut work: nat = 0;
    let off = w - s.len();
    let mut k: usize = 0;
    while k < off
        invariant
            off + s@.len() == w,
            w <= r@.len(),
            r@.len() == old(r)@.len(),
            k <= off,
            forall|j: int| 0 <= j < k ==> r@[j] == 0,
        decreases off - k,
    {
        r[k] = 0;
        k += 1;
    }
    // the zero fill, charged at w as when this allocated (c_pad unchanged)
    proof { work = work + w as nat; }
    let mut k: usize = 0;
    while k < s.len()
        invariant
            work == w + k,
            off + s@.len() == w,
            w <= r@.len(),
            r@.len() == old(r)@.len(),
            k <= s@.len(),
            forall|j: int| 0 <= j < off ==> r@[j] == 0,
            forall|j: int| 0 <= j < k ==> r@[off + j] == s@[j],
        decreases s@.len() - k,
    {
        r[off + k] = s[k];
        proof { work = work + 1; }
        k += 1;
    }
    proof {
        let z = r@.subrange(0, off as int);
        let t = r@.subrange(off as int, w as int);
        assert(t =~= s@);
        assert(r@.subrange(0, w as int) =~= z + t);
        lemma_zeros_prefix(z, t);
    }
    Ghost(work)
}

proof fn lemma_add_step(t: int, xi: int, yi: int, c: int, p: int, o: int, xs: int, ys: int)
    requires
        t == xi + yi + c,
        0 <= t,
        o + c * p == xs + ys,
    ensures
        (t % 256) * p + o + (t / 256) * (256 * p) == xi * p + xs + yi * p + ys,
{
    lemma_fundamental_div_mod(t, 256);
    assert((t % 256) * p + (t / 256) * (256 * p) == t * p) by (nonlinear_arith)
        requires
            t == 256 * (t / 256) + t % 256,
    ;
    assert(t * p == xi * p + yi * p + c * p) by (nonlinear_arith)
        requires
            t == xi + yi + c,
    ;
}

proof fn lemma_sub_step(t: int, v: int, nb: int, xi: int, yi: int, b: int, p: int, o: int, xs: int, ys: int)
    requires
        t == xi - yi - b,
        v == t + 256 * nb,
        o - b * p == xs - ys,
    ensures
        v * p + o - nb * (256 * p) == xi * p + xs - (yi * p + ys),
{
    assert(v * p - nb * (256 * p) == t * p) by (nonlinear_arith)
        requires
            v == t + 256 * nb,
    ;
    assert(t * p == xi * p - yi * p - b * p) by (nonlinear_arith)
        requires
            t == xi - yi - b,
    ;
}

/// `x + y` into `out[..x.len()]`, the rest of `out` unchanged; the sum must fit (no allocation, CTASM-R17).
#[ct::secret(x, y, out)]
pub fn add_w_into(x: &[u8], y: &[u8], out: &mut [u8]) -> (r: Ghost<nat>)
    requires
        x@.len() == y@.len(),
        x@.len() <= old(out)@.len(),
        os2ip(x@) + os2ip(y@) < p256(x@.len()),
    ensures
        final(out)@.len() == old(out)@.len(),
        os2ip(final(out)@.subrange(0, x@.len() as int)) == os2ip(x@) + os2ip(y@),
        r@ == c_add_w(x@.len()),
{
    let ghost mut work: nat = 0;
    let w = x.len();
    // the zeroed vector of when this allocated, charged as before (c_add_w unchanged)
    proof { work = work + w as nat; }
    let mut c: u16 = 0;
    let mut k: usize = 0;
    proof {
        lemma_os2ip_small(0);
        assert(out@.subrange(w as int, w as int) =~= Seq::<u8>::empty());
        assert(x@.subrange(w as int, w as int) =~= Seq::<u8>::empty());
        assert(y@.subrange(w as int, w as int) =~= Seq::<u8>::empty());
    }
    while k < w
        invariant
            w == x@.len(),
            w == y@.len(),
            w <= out@.len(),
            out@.len() == old(out)@.len(),
            k <= w,
            c <= 1,
            work == w + k,
            os2ip(out@.subrange(w - k, w as int)) + c * p256(k as nat) == os2ip(x@.subrange(w - k, w as int))
                + os2ip(y@.subrange(w - k, w as int)),
        decreases w - k,
    {
        let i = w - 1 - k;
        let t: u16 = x[i] as u16 + y[i] as u16 + c;
        let ghost o0 = out@;
        proof {
            lemma_lo_hi16(t);
        }
        out[i] = (t & 0xff) as u8;
        proof {
            assert(out@.subrange(i + 1, w as int) =~= o0.subrange(i + 1, w as int));
            assert(w - k == i + 1);
            lemma_suf_w(out@, i as int, w as int);
            lemma_suf(x@, i as int);
            lemma_suf(y@, i as int);
            lemma_p256(k as nat);
            let p = p256(k as nat);
            assert((w - 1 - i) as nat == k as nat);
            let tt = t as int;
            let o = os2ip(o0.subrange(i + 1, w as int)) as int;
            let xs = os2ip(x@.subrange(i + 1, w as int)) as int;
            let ys = os2ip(y@.subrange(i + 1, w as int)) as int;
            assert(out@[i as int] as int == tt % 256);
            lemma_add_step(tt, x@[i as int] as int, y@[i as int] as int, c as int, p, o, xs, ys);
            assert(w - (k + 1) == i);
        }
        c = t >> 8;
        proof { work = work + 1; }
        k += 1;
    }
    proof {
        assert(x@.subrange(0, w as int) =~= x@);
        assert(y@.subrange(0, w as int) =~= y@);
        lemma_p256(w as nat);
    }
    Ghost(work)
}

/// `x - y` into `out[..x.len()]`, the rest of `out` unchanged, and whether it borrowed (`x < y`; then the octets are
/// `x - y + 256^w`) (no allocation, CTASM-R17).
#[ct::secret(x, y, out)]
pub fn sub_w_into(x: &[u8], y: &[u8], out: &mut [u8]) -> (r: (bool, Ghost<nat>))
    requires
        x@.len() == y@.len(),
        x@.len() <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        r.0 == (os2ip(x@) < os2ip(y@)),
        !r.0 ==> os2ip(final(out)@.subrange(0, x@.len() as int)) == os2ip(x@) - os2ip(y@),
        r.1@ == c_sub_w(x@.len()),
{
    let ghost mut work: nat = 0;
    let w = x.len();
    // the zeroed vector of when this allocated, charged as before (c_sub_w unchanged)
    proof { work = work + w as nat; }
    let mut b: u16 = 0;
    let mut k: usize = 0;
    proof {
        lemma_os2ip_small(0);
        assert(out@.subrange(w as int, w as int) =~= Seq::<u8>::empty());
        assert(x@.subrange(w as int, w as int) =~= Seq::<u8>::empty());
        assert(y@.subrange(w as int, w as int) =~= Seq::<u8>::empty());
    }
    while k < w
        invariant
            w == x@.len(),
            w == y@.len(),
            w <= out@.len(),
            out@.len() == old(out)@.len(),
            k <= w,
            0 <= b <= 1,
            work == w + k,
            os2ip(out@.subrange(w - k, w as int)) - b * p256(k as nat) == os2ip(x@.subrange(w - k, w as int))
                - os2ip(y@.subrange(w - k, w as int)),
        decreases w - k,
    {
        let i = w - 1 - k;
        // 256 + x - y - b in [0, 511]: its high bit is the complement of the borrow, its low octet the digit
        let u: u16 = 256 + x[i] as u16 - y[i] as u16 - b;
        let ghost t = x@[i as int] as int - y@[i as int] as int - b as int;
        let ghost o0 = out@;
        proof {
            lemma_lo_hi16(u);
        }
        let v: u8 = (u & 0xff) as u8;
        let nb: u16 = 1 - (u >> 8);
        out[i] = v;
        proof {
            assert(out@.subrange(i + 1, w as int) =~= o0.subrange(i + 1, w as int));
            assert(w - k == i + 1);
            lemma_suf_w(out@, i as int, w as int);
            lemma_suf(x@, i as int);
            lemma_suf(y@, i as int);
            lemma_p256(k as nat);
            let p = p256(k as nat);
            assert((w - 1 - i) as nat == k as nat);
            assert(v as int == t as int + 256 * nb as int);
            let o = os2ip(o0.subrange(i + 1, w as int)) as int;
            let xs = os2ip(x@.subrange(i + 1, w as int)) as int;
            let ys = os2ip(y@.subrange(i + 1, w as int)) as int;
            lemma_sub_step(t, v as int, nb as int, x@[i as int] as int, y@[i as int] as int, b as int, p, o, xs, ys);
            assert(w - (k + 1) == i);
        }
        b = nb;
        proof { work = work + 1; }
        k += 1;
    }
    proof {
        assert(x@.subrange(0, w as int) =~= x@);
        assert(y@.subrange(0, w as int) =~= y@);
        lemma_p256(w as nat);
        lemma_os2ip_bound(out@.subrange(0, w as int));
        lemma_os2ip_bound(x@);
        lemma_os2ip_bound(y@);
    }
    (b == 1, Ghost(work))
}

proof fn lemma_mul_step(t: int, ai: int, m: int, c: int, p: int, o: int, s1: int)
    requires
        t == ai * m + c,
        0 <= t,
        o + c * p == s1 * m,
    ensures
        (t % 256) * p + o + (t / 256) * (256 * p) == (ai * p + s1) * m,
{
    lemma_fundamental_div_mod(t, 256);
    assert((t % 256) * p + (t / 256) * (256 * p) == t * p) by (nonlinear_arith)
        requires
            t == 256 * (t / 256) + t % 256,
    ;
    assert(t * p + o == (ai * p + s1) * m) by (nonlinear_arith)
        requires
            t == ai * m + c,
            o + c * p == s1 * m,
    ;
}

/// `a * m` into `out[..a.len() + 1]`, the rest of `out` unchanged (no allocation, CTASM-R17).
#[ct::secret(a, m, out)]
pub fn mul_small_into(a: &[u8], m: u8, out: &mut [u8]) -> (r: Ghost<nat>)
    requires
        a@.len() < old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        os2ip(final(out)@.subrange(0, a@.len() + 1 as int)) == os2ip(a@) * m as nat,
        r@ == c_mul_small(a@.len()),
{
    let ghost mut work: nat = 0;
    let la = a.len();
    // the zeroed vector of when this allocated, charged as before (c_mul_small unchanged)
    proof { work = work + (la + 1) as nat; }
    let mut c: u32 = 0;
    let mut k: usize = 0;
    proof {
        lemma_os2ip_small(0);
        assert(out@.subrange(la + 1, la + 1) =~= Seq::<u8>::empty());
        assert(a@.subrange(la as int, la as int) =~= Seq::<u8>::empty());
        lemma_p256(0);
        lemma_mul_basics(m as int);
        assert(os2ip(a@.subrange(la - 0, la as int)) * m as int == 0);
    }
    while k < la
        invariant
            la == a@.len(),
            la + 1 <= out@.len(),
            out@.len() == old(out)@.len(),
            k <= la,
            c <= 255,
            work == la + 1 + k,
            os2ip(out@.subrange(la + 1 - k, la + 1)) + c * p256(k as nat) == os2ip(a@.subrange(la - k, la as int))
                * m as int,
        decreases la - k,
    {
        let i = la - 1 - k;
        proof {
            let ai = a@[i as int] as int;
            assert(ai * m as int <= 65025) by (nonlinear_arith)
                requires
                    0 <= ai <= 255,
                    0 <= m as int <= 255,
            ;
        }
        let t: u32 = a[i] as u32 * m as u32 + c;
        let ghost o0 = out@;
        proof {
            lemma_lo_hi32(t);
        }
        out[i + 1] = (t & 0xff) as u8;
        proof {
            assert(out@.subrange(i + 2, la + 1) =~= o0.subrange(i + 2, la + 1));
            lemma_suf_w(out@, i + 1, la + 1);
            lemma_suf(a@, i as int);
            lemma_p256(k as nat);
            let p = p256(k as nat);
            assert((la + 1 - 1 - (i + 1)) as nat == k as nat);
            assert((la - 1 - i) as nat == k as nat);
            let tt = t as int;
            assert(la + 1 - k == i + 2);
            assert(la - k == i + 1);
            let o = os2ip(o0.subrange(i + 2, la + 1)) as int;
            let s1 = os2ip(a@.subrange(i + 1, la as int)) as int;
            let ai = a@[i as int] as int;
            assert(out@[i + 1] as int == tt % 256);
            lemma_mul_step(tt, ai, m as int, c as int, p, o, s1);
            assert(t / 256 <= 255);
            assert(la + 1 - (k + 1) == i + 1);
            assert(la - (k + 1) == i);
        }
        c = t >> 8;
        proof { work = work + 1; }
        k += 1;
    }
    let ghost o1 = out@;
    out[0] = c as u8;
    proof {
        assert(k == la);
        assert(out@.subrange(1, la + 1) =~= o1.subrange(la + 1 - k, la + 1));
        lemma_suf_w(out@, 0, la + 1);
        assert(a@.subrange(0, la as int) =~= a@);
        assert((la + 1 - 1 - 0) as nat == la as nat);
    }
    Ghost(work)
}

/// `x` then one zero octet (`x * 256`) into `r[..x.len() + 1]`, the rest of `r` unchanged (no allocation, CTASM-R17).
#[ct::secret(x, r)]
pub fn shl8_into(x: &[u8], r: &mut [u8]) -> (res: Ghost<nat>)
    requires
        x@.len() < old(r)@.len(),
    ensures
        final(r)@.len() == old(r)@.len(),
        final(r)@.subrange(0, x@.len() + 1 as int) == x@.push(0),
        os2ip(final(r)@.subrange(0, x@.len() + 1 as int)) == os2ip(x@) * 256,
        res@ == c_shl8(x@.len()),
{
    let ghost mut work: nat = 0;
    let w = x.len();
    r[w] = 0;
    // the zeroed vector of when this allocated, charged as before (c_shl8 unchanged)
    proof { work = work + (w + 1) as nat; }
    let mut k: usize = 0;
    while k < w
        invariant
            work == w + 1 + k,
            w == x@.len(),
            w + 1 <= r@.len(),
            r@.len() == old(r)@.len(),
            k <= w,
            r@[w as int] == 0,
            forall|j: int| 0 <= j < k ==> r@[j] == x@[j],
        decreases w - k,
    {
        r[k] = x[k];
        proof { work = work + 1; }
        k += 1;
    }
    proof {
        let s = r@.subrange(0, w + 1);
        assert(s =~= x@.push(0));
        assert(s.drop_last() =~= x@);
    }
    Ghost(work)
}

proof fn lemma_mul_lt(a: int, b: int, x: int, y: int)
    requires
        0 <= a < x,
        0 <= b < y,
    ensures
        a * b < x * y,
{
    assert(a * b <= a * (y - 1)) by (nonlinear_arith)
        requires
            0 <= a,
            b <= y - 1,
    ;
    assert(a * (y - 1) < x * y) by (nonlinear_arith)
        requires
            0 <= a < x,
            1 <= y,
    ;
}

/// `a * b` into `acc[..a.len() + b.len()]` (Horner over b's octets); `s`, `t` and `tp` hold each row's shifted
/// accumulator, product and padded product. The rest of every buffer is unchanged (no allocation, CTASM-R17).
#[ct::secret(a, b, acc, s, t, tp)]
pub fn mul_into(a: &[u8], b: &[u8], acc: &mut [u8], s: &mut [u8], t: &mut [u8], tp: &mut [u8]) -> (r: Ghost<nat>)
    requires
        a@.len() + b@.len() <= old(acc)@.len(),
        a@.len() + b@.len() <= old(s)@.len(),
        a@.len() + b@.len() <= old(t)@.len(),
        a@.len() + b@.len() <= old(tp)@.len(),
    ensures
        final(acc)@.len() == old(acc)@.len(),
        final(s)@.len() == old(s)@.len(),
        final(t)@.len() == old(t)@.len(),
        final(tp)@.len() == old(tp)@.len(),
        os2ip(final(acc)@.subrange(0, (a@.len() + b@.len()) as int)) == os2ip(a@) * os2ip(b@),
        r@ == c_mul(a@.len(), b@.len()),
{
    let ghost mut work: nat = 0;
    let la = a.len();
    let al = acc.len();
    let mut k: usize = 0;
    while k < la
        invariant
            la == a@.len(),
            la + b@.len() <= acc@.len(),
            acc@.len() == old(acc)@.len(),
            k <= la,
            forall|q: int| 0 <= q < k ==> acc@[q] == 0,
        decreases la - k,
    {
        acc[k] = 0;
        k += 1;
    }
    proof {
        work = work + la as nat;
        let z = acc@.subrange(0, la as int);
        assert forall|q: int| 0 <= q < z.len() implies z[q] == 0 by {}
        lemma_os2ip_zero(z);
        assert(b@.subrange(0, 0) =~= Seq::<u8>::empty());
        lemma_os2ip_small(0);
    }
    let mut j: usize = 0;
    while j < b.len()
        invariant
            la == a@.len(),
            al == acc@.len(),
            la + b@.len() <= acc@.len(),
            la + b@.len() <= s@.len(),
            la + b@.len() <= t@.len(),
            la + b@.len() <= tp@.len(),
            acc@.len() == old(acc)@.len(),
            s@.len() == old(s)@.len(),
            t@.len() == old(t)@.len(),
            tp@.len() == old(tp)@.len(),
            j <= b@.len(),
            os2ip(acc@.subrange(0, la + j)) == os2ip(a@) * os2ip(b@.subrange(0, j as int)),
            work == la + c_mul_upto(la as nat, j as nat),
        decreases b@.len() - j,
    {
        let Ghost(w1) = shl8_into(vstd::slice::slice_subrange(acc, 0, la + j), s);
        let Ghost(w2) = mul_small_into(a, b[j], t);
        let Ghost(w3) = pad_into(vstd::slice::slice_subrange(t, 0, la + 1), la + j + 1, tp);
        proof {
            let bj = b@.subrange(0, j + 1);
            assert(bj.drop_last() =~= b@.subrange(0, j as int));
            assert(os2ip(bj) == os2ip(b@.subrange(0, j as int)) * 256 + b@[j as int] as nat);
            let aa = os2ip(a@) as int;
            let bb = os2ip(b@.subrange(0, j as int)) as int;
            assert(aa * bb * 256 + aa * b@[j as int] as int == aa * (bb * 256 + b@[j as int] as int))
                by (nonlinear_arith);
            lemma_os2ip_bound(a@);
            lemma_os2ip_bound(bj);
            lemma_mul_lt(aa, os2ip(bj) as int, p256(la as nat), p256((j + 1) as nat));
            lemma_pow_adds(256, la as nat, (j + 1) as nat);
        }
        let Ghost(w4) = add_w_into(
            vstd::slice::slice_subrange(s, 0, la + j + 1),
            vstd::slice::slice_subrange(tp, 0, la + j + 1),
            acc,
        );
        proof {
            assert(c_mul_upto(la as nat, (j + 1) as nat) == c_mul_upto(la as nat, j as nat) + c_mul_row(la as nat, j as nat));
            work = work + 1 + w1 + w2 + w3 + w4;
        }
        j += 1;
    }
    proof {
        assert(b@.subrange(0, b@.len() as int) =~= b@);
    }
    Ghost(work)
}

/// `os2ip(a) < os2ip(b)`; `x`, `y` and `z` hold both padded to the longer and their difference (no allocation,
/// CTASM-R17).
#[ct::secret(a, b, x, y, z)]
pub fn lt_into(a: &[u8], b: &[u8], x: &mut [u8], y: &mut [u8], z: &mut [u8]) -> (r: (bool, Ghost<nat>))
    requires
        a@.len() <= old(x)@.len(),
        b@.len() <= old(x)@.len(),
        a@.len() <= old(y)@.len(),
        b@.len() <= old(y)@.len(),
        a@.len() <= old(z)@.len(),
        b@.len() <= old(z)@.len(),
    ensures
        final(x)@.len() == old(x)@.len(),
        final(y)@.len() == old(y)@.len(),
        final(z)@.len() == old(z)@.len(),
        r.0 == (os2ip(a@) < os2ip(b@)),
        r.1@ == c_lt(a@.len(), b@.len()),
{
    let w = if a.len() < b.len() {
        b.len()
    } else {
        a.len()
    };
    let Ghost(w1) = pad_into(a, w, x);
    let Ghost(w2) = pad_into(b, w, y);
    let (bo, Ghost(w3)) = sub_w_into(vstd::slice::slice_subrange(x, 0, w), vstd::slice::slice_subrange(y, 0, w), z);
    (bo, Ghost(w1 + w2 + w3))
}

/// `os2ip(a) == os2ip(b)`; `x`, `y` and `z` are `lt_into`'s (no allocation, CTASM-R17).
#[ct::secret(a, b, x, y, z)]
pub fn eqv_into(a: &[u8], b: &[u8], x: &mut [u8], y: &mut [u8], z: &mut [u8]) -> (r: (bool, Ghost<nat>))
    requires
        a@.len() <= old(x)@.len(),
        b@.len() <= old(x)@.len(),
        a@.len() <= old(y)@.len(),
        b@.len() <= old(y)@.len(),
        a@.len() <= old(z)@.len(),
        b@.len() <= old(z)@.len(),
    ensures
        final(x)@.len() == old(x)@.len(),
        final(y)@.len() == old(y)@.len(),
        final(z)@.len() == old(z)@.len(),
        r.0 == (os2ip(a@) == os2ip(b@)),
        r.1@ == c_eqv(a@.len(), b@.len()),
{
    let (u, Ghost(w1)) = lt_into(a, b, x, y, z);
    let (v, Ghost(w2)) = lt_into(b, a, x, y, z);
    (!(u | v), Ghost(w1 + w2))
}

// The allocating forms below are what `pratt::check_nodes` and `prime_listed` (CT roots) and their callees still use: the
// checker's std model has no `Vec::as_mut_slice`, so they cannot wrap the `_into` forms above, and stay as they were until
// those roots take caller buffers too (A10c's report: the same allocator class, hidden behind their numeric rejects).

/// `w - s.len()` zero octets, then `s`.
#[ct::secret(s)] #[ct::public(w)]
pub fn pad(s: &[u8], w: usize) -> (res: (Vec<u8>, Ghost<nat>))
    requires
        s@.len() <= w,
    ensures
        res.0@.len() == w,
        os2ip(res.0@) == os2ip(s@),
        res.0@.subrange((w - s@.len()) as int, w as int) == s@,
        res.1@ == c_pad(s@.len(), w as nat),
{
    let ghost mut work: nat = 0;
    let off = w - s.len();
    let mut r: Vec<u8> = vec![0u8; w];
    proof { work = work + w as nat; }
    let mut k: usize = 0;
    while k < s.len()
        invariant
            work == w + k,
            off + s@.len() == w,
            r@.len() == w,
            k <= s@.len(),
            forall|j: int| 0 <= j < off ==> r@[j] == 0,
            forall|j: int| 0 <= j < k ==> r@[off + j] == s@[j],
        decreases s@.len() - k,
    {
        r.set(off + k, s[k]);
        proof { work = work + 1; }
        k += 1;
    }
    proof {
        let z = r@.subrange(0, off as int);
        let t = r@.subrange(off as int, w as int);
        assert(t =~= s@);
        assert(r@ =~= z + t);
        lemma_zeros_prefix(z, t);
    }
    (r, Ghost(work))
}

/// `x + y` in `x.len()` octets; the sum must fit.
#[ct::secret(x, y)]
pub fn add_w(x: &[u8], y: &[u8]) -> (r: (Vec<u8>, Ghost<nat>))
    requires
        x@.len() == y@.len(),
        os2ip(x@) + os2ip(y@) < p256(x@.len()),
    ensures
        r.0@.len() == x@.len(),
        os2ip(r.0@) == os2ip(x@) + os2ip(y@),
        r.1@ == c_add_w(x@.len()),
{
    let ghost mut work: nat = 0;
    let w = x.len();
    let mut out: Vec<u8> = vec![0u8; w];
    proof { work = work + w as nat; }
    let mut c: u16 = 0;
    let mut k: usize = 0;
    proof {
        lemma_os2ip_small(0);
        assert(out@.subrange(w as int, w as int) =~= Seq::<u8>::empty());
        assert(x@.subrange(w as int, w as int) =~= Seq::<u8>::empty());
        assert(y@.subrange(w as int, w as int) =~= Seq::<u8>::empty());
    }
    while k < w
        invariant
            w == x@.len(),
            w == y@.len(),
            out@.len() == w,
            k <= w,
            c <= 1,
            work == w + k,
            os2ip(out@.subrange(w - k, w as int)) + c * p256(k as nat) == os2ip(x@.subrange(w - k, w as int))
                + os2ip(y@.subrange(w - k, w as int)),
        decreases w - k,
    {
        let i = w - 1 - k;
        let t: u16 = x[i] as u16 + y[i] as u16 + c;
        let ghost o0 = out@;
        proof {
            lemma_lo_hi16(t);
        }
        out.set(i, (t & 0xff) as u8);
        proof {
            assert(out@.subrange(i + 1, w as int) =~= o0.subrange(i + 1, w as int));
            assert(w - k == i + 1);
            lemma_suf(out@, i as int);
            lemma_suf(x@, i as int);
            lemma_suf(y@, i as int);
            lemma_p256(k as nat);
            let p = p256(k as nat);
            assert((w - 1 - i) as nat == k as nat);
            let tt = t as int;
            let o = os2ip(o0.subrange(i + 1, w as int)) as int;
            let xs = os2ip(x@.subrange(i + 1, w as int)) as int;
            let ys = os2ip(y@.subrange(i + 1, w as int)) as int;
            assert(out@[i as int] as int == tt % 256);
            lemma_add_step(tt, x@[i as int] as int, y@[i as int] as int, c as int, p, o, xs, ys);
            assert(w - (k + 1) == i);
        }
        c = t >> 8;
        proof { work = work + 1; }
        k += 1;
    }
    proof {
        assert(out@.subrange(0, w as int) =~= out@);
        assert(x@.subrange(0, w as int) =~= x@);
        assert(y@.subrange(0, w as int) =~= y@);
        lemma_p256(w as nat);
    }
    (out, Ghost(work))
}

/// `x - y` in `x.len()` octets, and whether it borrowed (`x < y`; then the octets are `x - y + 256^w`).
#[ct::secret(x, y)]
pub fn sub_w(x: &[u8], y: &[u8]) -> (r: (Vec<u8>, bool, Ghost<nat>))
    requires
        x@.len() == y@.len(),
    ensures
        r.0@.len() == x@.len(),
        r.1 == (os2ip(x@) < os2ip(y@)),
        !r.1 ==> os2ip(r.0@) == os2ip(x@) - os2ip(y@),
        r.2@ == c_sub_w(x@.len()),
{
    let ghost mut work: nat = 0;
    let w = x.len();
    let mut out: Vec<u8> = vec![0u8; w];
    proof { work = work + w as nat; }
    let mut b: u16 = 0;
    let mut k: usize = 0;
    proof {
        lemma_os2ip_small(0);
        assert(out@.subrange(w as int, w as int) =~= Seq::<u8>::empty());
        assert(x@.subrange(w as int, w as int) =~= Seq::<u8>::empty());
        assert(y@.subrange(w as int, w as int) =~= Seq::<u8>::empty());
    }
    while k < w
        invariant
            w == x@.len(),
            w == y@.len(),
            out@.len() == w,
            k <= w,
            0 <= b <= 1,
            work == w + k,
            os2ip(out@.subrange(w - k, w as int)) - b * p256(k as nat) == os2ip(x@.subrange(w - k, w as int))
                - os2ip(y@.subrange(w - k, w as int)),
        decreases w - k,
    {
        let i = w - 1 - k;
        // 256 + x - y - b in [0, 511]: its high bit is the complement of the borrow, its low octet the digit
        let u: u16 = 256 + x[i] as u16 - y[i] as u16 - b;
        let ghost t = x@[i as int] as int - y@[i as int] as int - b as int;
        let ghost o0 = out@;
        proof {
            lemma_lo_hi16(u);
        }
        let v: u8 = (u & 0xff) as u8;
        let nb: u16 = 1 - (u >> 8);
        out.set(i, v);
        proof {
            assert(out@.subrange(i + 1, w as int) =~= o0.subrange(i + 1, w as int));
            assert(w - k == i + 1);
            lemma_suf(out@, i as int);
            lemma_suf(x@, i as int);
            lemma_suf(y@, i as int);
            lemma_p256(k as nat);
            let p = p256(k as nat);
            assert((w - 1 - i) as nat == k as nat);
            assert(v as int == t as int + 256 * nb as int);
            let o = os2ip(o0.subrange(i + 1, w as int)) as int;
            let xs = os2ip(x@.subrange(i + 1, w as int)) as int;
            let ys = os2ip(y@.subrange(i + 1, w as int)) as int;
            lemma_sub_step(t, v as int, nb as int, x@[i as int] as int, y@[i as int] as int, b as int, p, o, xs, ys);
            assert(w - (k + 1) == i);
        }
        b = nb;
        proof { work = work + 1; }
        k += 1;
    }
    proof {
        assert(out@.subrange(0, w as int) =~= out@);
        assert(x@.subrange(0, w as int) =~= x@);
        assert(y@.subrange(0, w as int) =~= y@);
        lemma_p256(w as nat);
        lemma_os2ip_bound(out@);
        lemma_os2ip_bound(x@);
        lemma_os2ip_bound(y@);
    }
    (out, b == 1, Ghost(work))
}

/// `a * m` in `a.len() + 1` octets.
#[ct::secret(a, m)]
pub fn mul_small(a: &[u8], m: u8) -> (r: (Vec<u8>, Ghost<nat>))
    requires
        a@.len() < usize::MAX,
    ensures
        r.0@.len() == a@.len() + 1,
        os2ip(r.0@) == os2ip(a@) * m as nat,
        r.1@ == c_mul_small(a@.len()),
{
    let ghost mut work: nat = 0;
    let la = a.len();
    let mut out: Vec<u8> = vec![0u8; la + 1];
    proof { work = work + (la + 1) as nat; }
    let mut c: u32 = 0;
    let mut k: usize = 0;
    proof {
        lemma_os2ip_small(0);
        assert(out@.subrange(la + 1, la + 1) =~= Seq::<u8>::empty());
        assert(a@.subrange(la as int, la as int) =~= Seq::<u8>::empty());
        lemma_p256(0);
        lemma_mul_basics(m as int);
        assert(os2ip(a@.subrange(la - 0, la as int)) * m as int == 0);
    }
    while k < la
        invariant
            la == a@.len(),
            out@.len() == la + 1,
            k <= la,
            c <= 255,
            work == la + 1 + k,
            out@[0] == 0,
            os2ip(out@.subrange(la + 1 - k, la + 1)) + c * p256(k as nat) == os2ip(a@.subrange(la - k, la as int))
                * m as int,
        decreases la - k,
    {
        let i = la - 1 - k;
        proof {
            let ai = a@[i as int] as int;
            assert(ai * m as int <= 65025) by (nonlinear_arith)
                requires
                    0 <= ai <= 255,
                    0 <= m as int <= 255,
            ;
        }
        let t: u32 = a[i] as u32 * m as u32 + c;
        let ghost o0 = out@;
        proof {
            lemma_lo_hi32(t);
        }
        out.set(i + 1, (t & 0xff) as u8);
        proof {
            assert(out@.subrange(i + 2, la + 1) =~= o0.subrange(i + 2, la + 1));
            lemma_suf(out@, i + 1);
            lemma_suf(a@, i as int);
            lemma_p256(k as nat);
            let p = p256(k as nat);
            assert((la + 1 - 1 - (i + 1)) as nat == k as nat);
            assert((la - 1 - i) as nat == k as nat);
            let tt = t as int;
            assert(la + 1 - k == i + 2);
            assert(la - k == i + 1);
            let o = os2ip(o0.subrange(i + 2, la + 1)) as int;
            let s1 = os2ip(a@.subrange(i + 1, la as int)) as int;
            let ai = a@[i as int] as int;
            assert(out@[i + 1] as int == tt % 256);
            lemma_mul_step(tt, ai, m as int, c as int, p, o, s1);
            assert(t / 256 <= 255);
            assert(la + 1 - (k + 1) == i + 1);
            assert(la - (k + 1) == i);
        }
        c = t >> 8;
        proof { work = work + 1; }
        k += 1;
    }
    let ghost o1 = out@;
    out.set(0, c as u8);
    proof {
        assert(k == la);
        assert(out@.subrange(1, la + 1) =~= o1.subrange(la + 1 - k, la + 1));
        lemma_suf(out@, 0);
        assert(out@.subrange(0, la + 1) =~= out@);
        assert(a@.subrange(0, la as int) =~= a@);
        assert((la + 1 - 1 - 0) as nat == la as nat);
    }
    (out, Ghost(work))
}

/// `x` then one zero octet: `x * 256`.
#[ct::secret(x)]
pub fn shl8(x: &[u8]) -> (res: (Vec<u8>, Ghost<nat>))
    requires
        x@.len() < usize::MAX,
    ensures
        res.0@ == x@.push(0),
        os2ip(res.0@) == os2ip(x@) * 256,
        res.1@ == c_shl8(x@.len()),
{
    let ghost mut work: nat = 0;
    let w = x.len();
    let mut r: Vec<u8> = vec![0u8; w + 1];
    proof { work = work + (w + 1) as nat; }
    let mut k: usize = 0;
    while k < w
        invariant
            work == w + 1 + k,
            w == x@.len(),
            r@.len() == w + 1,
            k <= w,
            r@[w as int] == 0,
            forall|j: int| 0 <= j < k ==> r@[j] == x@[j],
        decreases w - k,
    {
        r.set(k, x[k]);
        proof { work = work + 1; }
        k += 1;
    }
    proof {
        assert(r@ =~= x@.push(0));
        assert(r@.drop_last() =~= x@);
    }
    (r, Ghost(work))
}

/// `a * b` in `a.len() + b.len()` octets (Horner over b's octets).
#[ct::secret(a, b)]
pub fn mul(a: &[u8], b: &[u8]) -> (r: (Vec<u8>, Ghost<nat>))
    requires
        a@.len() + b@.len() <= usize::MAX,
    ensures
        r.0@.len() == a@.len() + b@.len(),
        os2ip(r.0@) == os2ip(a@) * os2ip(b@),
        r.1@ == c_mul(a@.len(), b@.len()),
{
    let ghost mut work: nat = 0;
    let la = a.len();
    let mut acc: Vec<u8> = vec![0u8; la];
    proof {
        work = work + la as nat;
        assert forall|q: int| 0 <= q < acc@.len() implies acc@[q] == 0 by {}
        lemma_os2ip_zero(acc@);
        assert(b@.subrange(0, 0) =~= Seq::<u8>::empty());
        lemma_os2ip_small(0);
    }
    let mut j: usize = 0;
    while j < b.len()
        invariant
            la == a@.len(),
            la + b@.len() <= usize::MAX,
            j <= b@.len(),
            acc@.len() == la + j,
            os2ip(acc@) == os2ip(a@) * os2ip(b@.subrange(0, j as int)),
            work == la + c_mul_upto(la as nat, j as nat),
        decreases b@.len() - j,
    {
        let (s, Ghost(w1)) = shl8(acc.as_slice());
        let (t, Ghost(w2)) = mul_small(a, b[j]);
        let (tp, Ghost(w3)) = pad(t.as_slice(), la + j + 1);
        proof {
            let bj = b@.subrange(0, j + 1);
            assert(bj.drop_last() =~= b@.subrange(0, j as int));
            assert(os2ip(bj) == os2ip(b@.subrange(0, j as int)) * 256 + b@[j as int] as nat);
            let aa = os2ip(a@) as int;
            let bb = os2ip(b@.subrange(0, j as int)) as int;
            assert(aa * bb * 256 + aa * b@[j as int] as int == aa * (bb * 256 + b@[j as int] as int))
                by (nonlinear_arith);
            lemma_os2ip_bound(a@);
            lemma_os2ip_bound(bj);
            lemma_mul_lt(aa, os2ip(bj) as int, p256(la as nat), p256((j + 1) as nat));
            lemma_pow_adds(256, la as nat, (j + 1) as nat);
        }
        let (acc2, Ghost(w4)) = add_w(s.as_slice(), tp.as_slice());
        acc = acc2;
        proof {
            assert(c_mul_upto(la as nat, (j + 1) as nat) == c_mul_upto(la as nat, j as nat) + c_mul_row(la as nat, j as nat));
            work = work + 1 + w1 + w2 + w3 + w4;
        }
        j += 1;
    }
    proof {
        assert(b@.subrange(0, b@.len() as int) =~= b@);
    }
    (acc, Ghost(work))
}

/// `os2ip(a) < os2ip(b)`.
#[ct::secret(a, b)]
pub fn lt(a: &[u8], b: &[u8]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == (os2ip(a@) < os2ip(b@)),
        r.1@ == c_lt(a@.len(), b@.len()),
{
    let w = if a.len() < b.len() {
        b.len()
    } else {
        a.len()
    };
    let (x, Ghost(w1)) = pad(a, w);
    let (y, Ghost(w2)) = pad(b, w);
    // the difference bound by name: a `_` pattern would drop the whole (Vec, bool) through its glue
    let (_d, bo, Ghost(w3)) = sub_w(x.as_slice(), y.as_slice());
    (bo, Ghost(w1 + w2 + w3))
}

/// `os2ip(a) == os2ip(b)`.
#[ct::secret(a, b)]
pub fn eqv(a: &[u8], b: &[u8]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == (os2ip(a@) == os2ip(b@)),
        r.1@ == c_eqv(a@.len(), b@.len()),
{
    let (x, Ghost(w1)) = lt(a, b);
    let (y, Ghost(w2)) = lt(b, a);
    (!(x | y), Ghost(w1 + w2))
}

/// `(acc | x) == 0` exactly when both are 0.
pub proof fn lemma_or0(acc: u8, x: u8)
    ensures
        ((acc | x) == 0) <==> (acc == 0 && x == 0),
{
    assert(((acc | x) == 0) <==> (acc == 0 && x == 0)) by (bit_vector);
}

/// The low octet and the high part of a 16-bit value, by masking and shifting.
pub proof fn lemma_lo_hi16(t: u16)
    ensures
        (t & 0xff) == t % 256,
        (t >> 8) == t / 256,
{
    assert((t & 0xff) == t % 256 && (t >> 8) == t / 256) by (bit_vector);
}

/// The low octet and the high part of a 32-bit value, by masking and shifting.
pub proof fn lemma_lo_hi32(t: u32)
    ensures
        (t & 0xff) == t % 256,
        (t >> 8) == t / 256,
{
    assert((t & 0xff) == t % 256 && (t >> 8) == t / 256) by (bit_vector);
}

/// The OR of `s[..k]`'s octets: 0 exactly when they all are. Every octet is read.
#[ct::secret(s)] #[ct::public(k)]
fn or_upto(s: &[u8], k: usize) -> (r: (u8, Ghost<nat>))
    requires
        k <= s@.len(),
    ensures
        (r.0 == 0) <==> (forall|j: int| 0 <= j < k ==> s@[j] == 0),
        r.1@ == k,
{
    let ghost mut work: nat = 0;
    let mut acc: u8 = 0;
    let mut i: usize = 0;
    while i < k
        invariant
            k <= s@.len(),
            i <= k,
            work == i,
            (acc == 0) <==> (forall|j: int| 0 <= j < i ==> s@[j] == 0),
        decreases k - i,
    {
        proof {
            lemma_or0(acc, s@[i as int]);
        }
        acc = acc | s[i];
        proof { work = work + 1; }
        i += 1;
    }
    (acc, Ghost(work))
}

/// `os2ip(s) == 0`. Every octet is read.
#[ct::secret(s)]
pub fn is_zero(s: &[u8]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == (os2ip(s@) == 0),
        r.1@ == s@.len(),
{
    proof {
        lemma_os2ip_zero(s@);
    }
    let (o, Ghost(w)) = or_upto(s, s.len());
    (o == 0, Ghost(w))
}

/// `os2ip(s) == 1`. Every octet is read.
#[ct::secret(s)]
pub fn is_one(s: &[u8]) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == (os2ip(s@) == 1),
        r.1@ == c_is_one(s@.len()),
{
    let n = s.len();
    if n == 0 {
        proof {
            assert(s@ =~= Seq::<u8>::empty());
            lemma_os2ip_small(0);
        }
        // not `false`: a constant tuple is not a CT-front constant; n == 0 here
        return (n != 0, Ghost(0));
    }
    let (hi, Ghost(w)) = or_upto(s, n - 1);
    let lo = s[n - 1];
    proof {
        let h = s@.drop_last();
        lemma_os2ip_zero(h);
        assert(h.len() == n - 1);
        assert forall|j: int| 0 <= j < h.len() implies #[trigger] h[j] == s@[j] by {}
        if hi == 0 {
            assert forall|j: int| 0 <= j < h.len() implies h[j] == 0 by {
                assert(h[j] == s@[j]);
            }
        }
        if forall|j: int| 0 <= j < h.len() ==> h[j] == 0 {
            assert forall|j: int| 0 <= j < n - 1 implies s@[j] == 0 by {
                assert(h[j] == s@[j]);
            }
        }
        assert(s@.last() == lo);
        assert(os2ip(s@) == os2ip(h) * 256 + lo as nat);
        if os2ip(h) != 0 {
            assert(os2ip(h) * 256 >= 256) by (nonlinear_arith)
                requires
                    os2ip(h) >= 1,
            ;
        }
    }
    ((hi == 0) & (lo == 1), Ghost(w))
}

/// `os2ip(s) - 1` in `s.len()` octets; `s` must not be zero.
#[ct::secret(s)]
pub fn sub1(s: &[u8]) -> (r: (Vec<u8>, Ghost<nat>))
    requires
        os2ip(s@) >= 1,
    ensures
        r.0@.len() == s@.len(),
        os2ip(r.0@) == os2ip(s@) - 1,
        r.1@ == c_sub1(s@.len()),
{
    let one: [u8; 1] = [1];
    proof {
        assert(one@ =~= seq![1u8]);
        lemma_os2ip_small(1);
        lemma_os2ip_zero(s@);
    }
    if s.len() == 0 {
        proof {
            assert(false);
        }
    }
    let (o, Ghost(w1)) = pad(&one, s.len());
    let (r, _, Ghost(w2)) = sub_w(s, o.as_slice());
    (r, Ghost(w1 + w2))
}

/// `x + y` into `out[..w]`, `w` one octet more than the longer of the two; `xp` and `yp` hold both padded to `w`. The
/// rest of every buffer is unchanged (no allocation, CTASM-R17).
#[ct::secret(x, y, xp, yp, out)]
pub fn add_into(x: &[u8], y: &[u8], xp: &mut [u8], yp: &mut [u8], out: &mut [u8]) -> (r: Ghost<nat>)
    requires
        x@.len() <= 0x1_0000,
        y@.len() <= 0x1_0000,
        x@.len() < old(xp)@.len(),
        y@.len() < old(xp)@.len(),
        x@.len() < old(yp)@.len(),
        y@.len() < old(yp)@.len(),
        x@.len() < old(out)@.len(),
        y@.len() < old(out)@.len(),
    ensures
        final(xp)@.len() == old(xp)@.len(),
        final(yp)@.len() == old(yp)@.len(),
        final(out)@.len() == old(out)@.len(),
        os2ip(final(out)@.subrange(0, (if x@.len() < y@.len() { y@.len() } else { x@.len() }) + 1 as int)) == os2ip(x@)
            + os2ip(y@),
        r@ == c_add(x@.len(), y@.len()),
{
    let w = if x.len() < y.len() {
        y.len()
    } else {
        x.len()
    } + 1;
    let Ghost(w1) = pad_into(x, w, xp);
    let Ghost(w2) = pad_into(y, w, yp);
    proof {
        lemma_os2ip_bound(x@);
        lemma_os2ip_bound(y@);
        lemma_pow_increases(256, x@.len(), (w - 1) as nat);
        lemma_pow_increases(256, y@.len(), (w - 1) as nat);
        lemma_p256((w - 1) as nat);
        assert(((w - 1) as nat + 1) == w as nat);
    }
    let Ghost(w3) = add_w_into(vstd::slice::slice_subrange(xp, 0, w), vstd::slice::slice_subrange(yp, 0, w), out);
    Ghost(w1 + w2 + w3)
}

/// All ones for true, zero for false. Not inlined, as crypto's `ct_mask`: a mask seen as `sext(i1)` in a loop can
/// become a branch on the bit in release builds.
#[inline(never)]
#[ct::secret(c)]
pub fn mask8(c: bool) -> (r: u8)
    ensures
        r == (if c { 0xffu8 } else { 0u8 }),
{
    (c as u8) * 0xff
}

proof fn lemma_sel8(x: u8, y: u8, m: u8)
    requires
        m == 0xff || m == 0,
    ensures
        m == 0xff ==> ((x & m) | (y & !m)) == x,
        m == 0 ==> ((x & m) | (y & !m)) == y,
{
    assert(m == 0xff ==> ((x & m) | (y & !m)) == x) by (bit_vector);
    assert(m == 0 ==> ((x & m) | (y & !m)) == y) by (bit_vector);
}

/// `a` if `c`, else `b` (of `a`'s length), by masks: every octet of both is read.
#[ct::secret(c, a, b)]
pub fn sel(c: bool, a: &[u8], b: &[u8]) -> (res: (Vec<u8>, Ghost<nat>))
    requires
        a@.len() == b@.len(),
    ensures
        res.0@ == (if c { a@ } else { b@ }),
        res.1@ == c_sel(a@.len()),
{
    let ghost mut work: nat = 0;
    let m = mask8(c);
    let n = a.len();
    let mut r: Vec<u8> = vec![0u8; n];
    proof { work = work + n as nat; }
    let mut k: usize = 0;
    while k < n
        invariant
            work == n + k,
            n == a@.len(),
            n == b@.len(),
            r@.len() == n,
            k <= n,
            m == (if c { 0xffu8 } else { 0u8 }),
            forall|j: int| 0 <= j < k ==> r@[j] == (if c { a@[j] } else { b@[j] }),
        decreases n - k,
    {
        proof {
            lemma_sel8(a@[k as int], b@[k as int], m);
        }
        r.set(k, (a[k] & m) | (b[k] & !m));
        proof { work = work + 1; }
        k += 1;
    }
    proof {
        if c {
            assert(r@ =~= a@);
        } else {
            assert(r@ =~= b@);
        }
    }
    (r, Ghost(work))
}

} // verus!
