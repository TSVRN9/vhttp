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

/// `w - s.len()` zero octets, then `s`.
#[ct::secret(s)] #[ct::public(w)]
pub fn pad(s: &[u8], w: usize) -> (r: Vec<u8>)
    requires
        s@.len() <= w,
    ensures
        r@.len() == w,
        os2ip(r@) == os2ip(s@),
        r@.subrange((w - s@.len()) as int, w as int) == s@,
{
    let off = w - s.len();
    let mut r: Vec<u8> = vec![0u8; w];
    let mut k: usize = 0;
    while k < s.len()
        invariant
            off + s@.len() == w,
            r@.len() == w,
            k <= s@.len(),
            forall|j: int| 0 <= j < off ==> r@[j] == 0,
            forall|j: int| 0 <= j < k ==> r@[off + j] == s@[j],
        decreases s@.len() - k,
    {
        r.set(off + k, s[k]);
        k += 1;
    }
    proof {
        let z = r@.subrange(0, off as int);
        let t = r@.subrange(off as int, w as int);
        assert(t =~= s@);
        assert(r@ =~= z + t);
        lemma_zeros_prefix(z, t);
    }
    r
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

/// `x + y` in `x.len()` octets; the sum must fit.
#[ct::secret(x, y)]
pub fn add_w(x: &[u8], y: &[u8]) -> (r: Vec<u8>)
    requires
        x@.len() == y@.len(),
        os2ip(x@) + os2ip(y@) < p256(x@.len()),
    ensures
        r@.len() == x@.len(),
        os2ip(r@) == os2ip(x@) + os2ip(y@),
{
    let w = x.len();
    let mut out: Vec<u8> = vec![0u8; w];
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
        k += 1;
    }
    proof {
        assert(out@.subrange(0, w as int) =~= out@);
        assert(x@.subrange(0, w as int) =~= x@);
        assert(y@.subrange(0, w as int) =~= y@);
        lemma_p256(w as nat);
    }
    out
}

/// `x - y` in `x.len()` octets, and whether it borrowed (`x < y`; then the octets are `x - y + 256^w`).
#[ct::secret(x, y)]
pub fn sub_w(x: &[u8], y: &[u8]) -> (r: (Vec<u8>, bool))
    requires
        x@.len() == y@.len(),
    ensures
        r.0@.len() == x@.len(),
        r.1 == (os2ip(x@) < os2ip(y@)),
        !r.1 ==> os2ip(r.0@) == os2ip(x@) - os2ip(y@),
{
    let w = x.len();
    let mut out: Vec<u8> = vec![0u8; w];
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
    (out, b == 1)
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

/// `a * m` in `a.len() + 1` octets.
#[ct::secret(a, m)]
pub fn mul_small(a: &[u8], m: u8) -> (r: Vec<u8>)
    requires
        a@.len() < usize::MAX,
    ensures
        r@.len() == a@.len() + 1,
        os2ip(r@) == os2ip(a@) * m as nat,
{
    let la = a.len();
    let mut out: Vec<u8> = vec![0u8; la + 1];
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
    out
}

/// `x` then one zero octet: `x * 256`.
#[ct::secret(x)]
pub fn shl8(x: &[u8]) -> (r: Vec<u8>)
    requires
        x@.len() < usize::MAX,
    ensures
        r@ == x@.push(0),
        os2ip(r@) == os2ip(x@) * 256,
{
    let w = x.len();
    let mut r: Vec<u8> = vec![0u8; w + 1];
    let mut k: usize = 0;
    while k < w
        invariant
            w == x@.len(),
            r@.len() == w + 1,
            k <= w,
            r@[w as int] == 0,
            forall|j: int| 0 <= j < k ==> r@[j] == x@[j],
        decreases w - k,
    {
        r.set(k, x[k]);
        k += 1;
    }
    proof {
        assert(r@ =~= x@.push(0));
        assert(r@.drop_last() =~= x@);
    }
    r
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

/// `a * b` in `a.len() + b.len()` octets (Horner over b's octets).
#[ct::secret(a, b)]
pub fn mul(a: &[u8], b: &[u8]) -> (r: Vec<u8>)
    requires
        a@.len() + b@.len() <= usize::MAX,
    ensures
        r@.len() == a@.len() + b@.len(),
        os2ip(r@) == os2ip(a@) * os2ip(b@),
{
    let la = a.len();
    let mut acc: Vec<u8> = vec![0u8; la];
    proof {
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
        decreases b@.len() - j,
    {
        let s = shl8(acc.as_slice());
        let t = mul_small(a, b[j]);
        let tp = pad(t.as_slice(), la + j + 1);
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
        acc = add_w(s.as_slice(), tp.as_slice());
        j += 1;
    }
    proof {
        assert(b@.subrange(0, b@.len() as int) =~= b@);
    }
    acc
}

/// `os2ip(a) < os2ip(b)`.
#[ct::secret(a, b)]
pub fn lt(a: &[u8], b: &[u8]) -> (r: bool)
    ensures
        r == (os2ip(a@) < os2ip(b@)),
{
    let w = if a.len() < b.len() {
        b.len()
    } else {
        a.len()
    };
    let x = pad(a, w);
    let y = pad(b, w);
    // the difference bound by name: a `_` pattern would drop the whole (Vec, bool) through its glue
    let (_d, bo) = sub_w(x.as_slice(), y.as_slice());
    bo
}

/// `os2ip(a) == os2ip(b)`.
#[ct::secret(a, b)]
pub fn eqv(a: &[u8], b: &[u8]) -> (r: bool)
    ensures
        r == (os2ip(a@) == os2ip(b@)),
{
    !(lt(a, b) | lt(b, a))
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
fn or_upto(s: &[u8], k: usize) -> (r: u8)
    requires
        k <= s@.len(),
    ensures
        (r == 0) <==> (forall|j: int| 0 <= j < k ==> s@[j] == 0),
{
    let mut acc: u8 = 0;
    let mut i: usize = 0;
    while i < k
        invariant
            k <= s@.len(),
            i <= k,
            (acc == 0) <==> (forall|j: int| 0 <= j < i ==> s@[j] == 0),
        decreases k - i,
    {
        proof {
            lemma_or0(acc, s@[i as int]);
        }
        acc = acc | s[i];
        i += 1;
    }
    acc
}

/// `os2ip(s) == 0`. Every octet is read.
#[ct::secret(s)]
pub fn is_zero(s: &[u8]) -> (r: bool)
    ensures
        r == (os2ip(s@) == 0),
{
    proof {
        lemma_os2ip_zero(s@);
    }
    or_upto(s, s.len()) == 0
}

/// `os2ip(s) == 1`. Every octet is read.
#[ct::secret(s)]
pub fn is_one(s: &[u8]) -> (r: bool)
    ensures
        r == (os2ip(s@) == 1),
{
    let n = s.len();
    if n == 0 {
        proof {
            assert(s@ =~= Seq::<u8>::empty());
            lemma_os2ip_small(0);
        }
        return false;
    }
    let hi = or_upto(s, n - 1);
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
    (hi == 0) & (lo == 1)
}

/// `os2ip(s) - 1` in `s.len()` octets; `s` must not be zero.
#[ct::secret(s)]
pub fn sub1(s: &[u8]) -> (r: Vec<u8>)
    requires
        os2ip(s@) >= 1,
    ensures
        r@.len() == s@.len(),
        os2ip(r@) == os2ip(s@) - 1,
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
    let o = pad(&one, s.len());
    let (r, _) = sub_w(s, o.as_slice());
    r
}

/// `x + y`, in one octet more than the longer of the two.
#[ct::secret(x, y)]
pub fn add(x: &[u8], y: &[u8]) -> (r: Vec<u8>)
    requires
        x@.len() <= 0x1_0000,
        y@.len() <= 0x1_0000,
    ensures
        os2ip(r@) == os2ip(x@) + os2ip(y@),
        r@.len() == (if x@.len() < y@.len() { y@.len() } else { x@.len() }) + 1,
{
    let w = if x.len() < y.len() {
        y.len()
    } else {
        x.len()
    } + 1;
    let xp = pad(x, w);
    let yp = pad(y, w);
    proof {
        lemma_os2ip_bound(x@);
        lemma_os2ip_bound(y@);
        lemma_pow_increases(256, x@.len(), (w - 1) as nat);
        lemma_pow_increases(256, y@.len(), (w - 1) as nat);
        lemma_p256((w - 1) as nat);
        assert(((w - 1) as nat + 1) == w as nat);
    }
    add_w(xp.as_slice(), yp.as_slice())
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
pub fn sel(c: bool, a: &[u8], b: &[u8]) -> (r: Vec<u8>)
    requires
        a@.len() == b@.len(),
    ensures
        r@ == (if c { a@ } else { b@ }),
{
    let m = mask8(c);
    let n = a.len();
    let mut r: Vec<u8> = vec![0u8; n];
    let mut k: usize = 0;
    while k < n
        invariant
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
        k += 1;
    }
    proof {
        if c {
            assert(r@ =~= a@);
        } else {
            assert(r@ =~= b@);
        }
    }
    r
}

} // verus!
