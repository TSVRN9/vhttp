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
#[cfg(verus_keep_ghost)]
use byteq::live::within;
use byteq::live::{free, zeros, Live};
use byteq::wipe::wipe_prefix;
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

/// `mul(a, b)`: the zeroed product, then one pass over `a` and one store of the carry for each octet of `b`
/// (`lemma_c_mul`: O(lb (la + lb))).
pub open spec fn c_mul(la: nat, lb: nat) -> nat {
    la + lb + lb * (la + 1)
}

/// `lt`: one borrow chain over the longer of the two, in place.
pub open spec fn c_lt(la: nat, lb: nat) -> nat {
    max_n(la, lb)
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

/// `add`: both padded to one octet past the longer, one addition, the two padded copies wiped.
pub open spec fn c_add(lx: nat, ly: nat) -> nat {
    c_pad(lx, max_n(lx, ly) + 1) + c_pad(ly, max_n(lx, ly) + 1) + c_add_w(max_n(lx, ly) + 1) + 2 * (max_n(lx, ly) + 1)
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

/// `mul`'s shape: quadratic, O(lb (la + lb)).
pub proof fn lemma_c_mul(la: nat, lb: nat)
    ensures
        c_mul(la, lb) <= 8 * (la + lb + 1) * (lb + 1),
        c_mul(la, lb) == la * lb + la + 2 * lb,
{
    assert(la + lb + lb * (la + 1) <= 8 * (la + lb + 1) * (lb + 1)) by (nonlinear_arith);
    assert(la + lb + lb * (la + 1) == la * lb + la + 2 * lb) by (nonlinear_arith);
}

/// `lt` and `eqv` are linear: at most 10 (la + lb).
pub proof fn lemma_c_eqv(la: nat, lb: nat)
    ensures
        c_lt(la, lb) <= 5 * (la + lb),
        c_eqv(la, lb) <= 10 * (la + lb),
        c_lt(la, lb) <= la + lb,
        c_eqv(la, lb) <= 2 * (la + lb),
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

/// `free` of a buffer that held a secret: zeroed first, one unit each, so that the block the allocator gets back holds
/// none of it. The wipe is `byteq`'s and this fn is not: rustc deletes a wipe that its own crate
/// makes of a buffer it is about to drop (byteq/src/wipe.rs).
#[ct::secret(v)]
pub fn drop_wiped(v: Vec<u8>, Tracked(lv): Tracked<&mut Live>) -> (w: Ghost<nat>)
    ensures
        w@ == v@.len(),
        final(lv).peak() == old(lv).peak(),
        final(lv).live() == (if v@.len() <= old(lv).live() { (old(lv).live() - v@.len()) as nat } else { 0 }),
{
    let mut v = v;
    let n = v.len();
    let Ghost(w) = wipe_prefix(&mut v, n);
    free(v, Tracked(lv));
    Ghost(w)
}

/// `w - s.len()` zero octets, then `s`.
#[ct::secret(s)] #[ct::public(w)]
pub fn pad(s: &[u8], w: usize, Tracked(lv): Tracked<&mut Live>) -> (res: (Vec<u8>, Ghost<nat>))
    requires
        s@.len() <= w,
    ensures
        res.0@.len() == w,
        os2ip(res.0@) == os2ip(s@),
        res.0@.subrange((w - s@.len()) as int, w as int) == s@,
        res.1@ == c_pad(s@.len(), w as nat),
        within(*old(lv), *final(lv), w as nat, w as nat),
{
    let ghost mut work: nat = 0;
    let off = w - s.len();
    let mut r: Vec<u8> = zeros(w, Tracked(lv));
    proof { work = work + w as nat; }
    let mut k: usize = 0;
    while k < s.len()
        invariant
            within(*old(lv), *lv, w as nat, w as nat),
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
pub fn add_w(x: &[u8], y: &[u8], Tracked(lv): Tracked<&mut Live>) -> (r: (Vec<u8>, Ghost<nat>))
    requires
        x@.len() == y@.len(),
        os2ip(x@) + os2ip(y@) < p256(x@.len()),
    ensures
        r.0@.len() == x@.len(),
        os2ip(r.0@) == os2ip(x@) + os2ip(y@),
        r.1@ == c_add_w(x@.len()),
        within(*old(lv), *final(lv), x@.len(), x@.len()),
{
    let ghost mut work: nat = 0;
    let w = x.len();
    let mut out: Vec<u8> = zeros(w, Tracked(lv));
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
            within(*old(lv), *lv, w as nat, w as nat),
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
pub fn sub_w(x: &[u8], y: &[u8], Tracked(lv): Tracked<&mut Live>) -> (r: (Vec<u8>, bool, Ghost<nat>))
    requires
        x@.len() == y@.len(),
    ensures
        r.0@.len() == x@.len(),
        r.1 == (os2ip(x@) < os2ip(y@)),
        !r.1 ==> os2ip(r.0@) == os2ip(x@) - os2ip(y@),
        r.2@ == c_sub_w(x@.len()),
        within(*old(lv), *final(lv), x@.len(), x@.len()),
{
    let ghost mut work: nat = 0;
    let w = x.len();
    let mut out: Vec<u8> = zeros(w, Tracked(lv));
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
            within(*old(lv), *lv, w as nat, w as nat),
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

/// The value of the last `k` octets of `s`, or of all of it when it is shorter.
pub open spec fn be_suffix(s: Seq<u8>, k: int) -> int {
    os2ip(s.subrange(if k < s.len() { s.len() - k } else { 0 }, s.len() as int)) as int
}

/// Octet `k` of `s` from its end, 0 past its front.
pub open spec fn be_octet(s: Seq<u8>, k: int) -> int {
    if k < s.len() { s[s.len() - 1 - k] as int } else { 0 }
}

/// One octet more at the front of the suffix.
proof fn lemma_low_step(s: Seq<u8>, k: int)
    requires
        0 <= k,
    ensures
        be_suffix(s, k + 1) == be_octet(s, k) * p256(k as nat) + be_suffix(s, k),
{
    let n = s.len() as int;
    if k < n {
        lemma_suf(s, n - 1 - k);
    } else {
        lemma_mul_basics(p256(k as nat));
    }
}

/// `a * b` in `a.len() + b.len()` octets: schoolbook, each row added into the product where it lies, so no partial
/// product has a buffer of its own.
#[ct::secret(a, b)]
pub fn mul(a: &[u8], b: &[u8], Tracked(lv): Tracked<&mut Live>) -> (r: (Vec<u8>, Ghost<nat>))
    requires
        a@.len() + b@.len() <= usize::MAX,
    ensures
        r.0@.len() == a@.len() + b@.len(),
        os2ip(r.0@) == os2ip(a@) * os2ip(b@),
        r.1@ == c_mul(a@.len(), b@.len()),
        within(*old(lv), *final(lv), a@.len() + b@.len(), 5 * (a@.len() + b@.len()) + 4),
{
    let ghost mut work: nat = 0;
    let la = a.len();
    let lb = b.len();
    let n = la + lb;
    let mut acc: Vec<u8> = zeros(n, Tracked(lv));
    proof {
        work = work + n as nat;
        lemma_os2ip_zero(acc@);
        assert(acc@.subrange(lb as int, n as int) =~= Seq::<u8>::new(la as nat, |q: int| 0u8));
        lemma_os2ip_zero(acc@.subrange(lb as int, n as int));
        assert(b@.subrange(lb as int, lb as int) =~= Seq::<u8>::empty());
        lemma_os2ip_small(0);
        lemma_mul_basics(os2ip(a@) as int);
    }
    let mut k: usize = 0;
    while k < lb
        invariant
            within(*old(lv), *lv, n as nat, n as nat),
            la == a@.len(),
            lb == b@.len(),
            n == la + lb,
            acc@.len() == n,
            k <= lb,
            work == n + k * (la + 1),
            forall|q: int| 0 <= q < lb - k ==> acc@[q] == 0,
            os2ip(acc@.subrange(lb - k, n as int)) == os2ip(a@) * be_suffix(b@, k as int),
        decreases lb - k,
    {
        let j = lb - 1 - k;
        let bj = b[j];
        let ghost acc0 = acc@;
        let ghost bv = bj as int;
        let ghost pk = p256(k as nat);
        let mut c: u32 = 0;
        let mut t: usize = 0;
        proof {
            assert(a@.subrange(la as int, la as int) =~= Seq::<u8>::empty());
            lemma_os2ip_small(0);
            assert(be_suffix(a@, 0) == 0);
            lemma_mul_basics(bv * pk);
        }
        while t < la
            invariant
                la == a@.len(),
                lb == b@.len(),
                n == la + lb,
                acc@.len() == n,
                acc0.len() == n,
                k < lb,
                j == lb - 1 - k,
                bv == bj as int,
                pk == p256(k as nat),
                t <= la,
                c <= 255,
                forall|q: int| 0 <= q < j + 1 + la - t ==> #[trigger] acc@[q] == acc0[q],
                os2ip(acc@.subrange(j + 1 + la - t, n as int)) + c * p256((k + t) as nat) == os2ip(
                    acc0.subrange(j + 1 + la - t, n as int),
                ) + be_suffix(a@, t as int) * bv * pk,
            decreases la - t,
        {
            let i = la - 1 - t;
            let pos = i + j + 1;
            proof {
                let ai = a@[i as int] as int;
                assert(ai * bv <= 65025) by (nonlinear_arith)
                    requires
                        0 <= ai <= 255,
                        0 <= bv <= 255,
                ;
            }
            let x: u32 = acc[pos] as u32 + a[i] as u32 * bj as u32 + c;
            let ghost o = acc@;
            proof {
                lemma_lo_hi32(x);
            }
            acc.set(pos, (x & 0xff) as u8);
            proof {
                let p = pos as int;
                assert(acc@.subrange(p + 1, n as int) =~= o.subrange(p + 1, n as int));
                lemma_suf(acc@, p);
                lemma_suf(acc0, p);
                assert((n - 1 - p) as nat == (k + t) as nat);
                assert(o[p] == acc0[p]);
                lemma_low_step(a@, t as int);
                lemma_pow_adds(256, k as nat, t as nat);
                lemma_p256((k + t) as nat);
                let ai = a@[i as int] as int;
                assert(be_octet(a@, t as int) == ai);
                let big = p256((k + t) as nat);
                lemma_row_step(x as int, acc0[p] as int, ai, bv, c as int, big, pk, p256(t as nat),
                    os2ip(o.subrange(p + 1, n as int)) as int, os2ip(acc0.subrange(p + 1, n as int)) as int, be_suffix(a@, t as int));
                assert(j + 1 + la - (t + 1) == p);
                assert((k + (t + 1)) as nat == (k + t) as nat + 1);
                lemma_p256((k + t) as nat);
            }
            c = x >> 8;
            t += 1;
        }
        let ghost o = acc@;
        acc.set(j, c as u8);
        proof {
            let jj = j as int;
            assert(acc@.subrange(jj + 1, n as int) =~= o.subrange(jj + 1, n as int));
            lemma_suf(acc@, jj);
            assert((n - 1 - jj) as nat == (k + la) as nat);
            assert(acc0.subrange(jj + 1, n as int) == acc0.subrange(lb - k, n as int));
            assert(a@.subrange(0, la as int) =~= a@);
            assert(be_suffix(a@, la as int) == os2ip(a@));
            lemma_low_step(b@, k as int);
            assert(be_octet(b@, k as int) == bv);
            let aa = os2ip(a@) as int;
            let bl = be_suffix(b@, k as int);
            assert(aa * bl + aa * bv * pk == aa * (bv * pk + bl)) by (nonlinear_arith);
            assert(lb - (k + 1) == jj);
            assert(work + la + 1 == n + (k + 1) * (la + 1)) by (nonlinear_arith)
                requires
                    work == n + k * (la + 1),
            ;
            work = work + la as nat + 1;
        }
        k += 1;
    }
    proof {
        assert(acc@.subrange(0, n as int) =~= acc@);
        assert(b@.subrange(0, lb as int) =~= b@);
        assert(be_suffix(b@, lb as int) == os2ip(b@));
        assert(lb * (la + 1) == b@.len() * (a@.len() + 1));
    }
    (acc, Ghost(work))
}

/// One step of a row of `mul`: `x` the new octet and carry at weight `big` = `pk * pt`.
proof fn lemma_row_step(x: int, y: int, ai: int, bv: int, c: int, big: int, pk: int, pt: int, hi: int, hi0: int, alow: int)
    requires
        x == y + ai * bv + c,
        0 <= x,
        big == pk * pt,
        hi + c * big == hi0 + alow * bv * pk,
    ensures
        (x % 256) * big + hi + (x / 256) * (256 * big) == y * big + hi0 + (ai * pt + alow) * bv * pk,
{
    lemma_fundamental_div_mod(x, 256);
    assert((x % 256) * big + (x / 256) * (256 * big) == x * big) by (nonlinear_arith)
        requires
            x == 256 * (x / 256) + x % 256,
    ;
    assert(x * big == y * big + ai * bv * (pk * pt) + c * big) by (nonlinear_arith)
        requires
            x == y + ai * bv + c,
            big == pk * pt,
    ;
    assert(ai * bv * (pk * pt) + alow * bv * pk == (ai * pt + alow) * bv * pk) by (nonlinear_arith);
}

/// `os2ip(a) < os2ip(b)`: the borrow of `a - b`, read off the two where they lie (no padded copy of either).
#[ct::secret(a, b)]
pub fn lt(a: &[u8], b: &[u8], Tracked(lv): Tracked<&mut Live>) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == (os2ip(a@) < os2ip(b@)),
        r.1@ == c_lt(a@.len(), b@.len()),
        within(*old(lv), *final(lv), 0nat, 3 * (a@.len() + b@.len())),
{
    let ghost mut work: nat = 0;
    let la = a.len();
    let lb = b.len();
    let w = if la < lb {
        lb
    } else {
        la
    };
    let mut bo: u16 = 0;
    let mut k: usize = 0;
    let ghost mut d: int = 0;
    proof {
        assert(a@.subrange(la as int, la as int) =~= Seq::<u8>::empty());
        assert(b@.subrange(lb as int, lb as int) =~= Seq::<u8>::empty());
        lemma_os2ip_small(0);
        lemma_p256(0);
    }
    while k < w
        invariant
            la == a@.len(),
            lb == b@.len(),
            w == max_n(a@.len(), b@.len()),
            k <= w,
            work == k,
            bo <= 1,
            0 <= d < p256(k as nat),
            be_suffix(a@, k as int) - be_suffix(b@, k as int) == d - bo * p256(k as nat),
        decreases w - k,
    {
        let x: u8 = if k < la {
            a[la - 1 - k]
        } else {
            0
        };
        let y: u8 = if k < lb {
            b[lb - 1 - k]
        } else {
            0
        };
        // as `sub_w`'s step
        let u: u16 = 256 + x as u16 - y as u16 - bo;
        proof {
            lemma_lo_hi16(u);
        }
        let v: u8 = (u & 0xff) as u8;
        let nb: u16 = 1 - (u >> 8);
        proof {
            lemma_low_step(a@, k as int);
            lemma_low_step(b@, k as int);
            lemma_p256(k as nat);
            let p = p256(k as nat);
            assert(v as int == x as int - y as int - bo as int + 256 * nb as int);
            lemma_borrow_step(x as int, y as int, bo as int, v as int, nb as int, p, d);
            d = d + v as int * p;
            work = work + 1;
        }
        bo = nb;
        k += 1;
    }
    proof {
        assert(a@.subrange(0, la as int) =~= a@);
        assert(b@.subrange(0, lb as int) =~= b@);
        assert(be_suffix(a@, w as int) == os2ip(a@));
        assert(be_suffix(b@, w as int) == os2ip(b@));
    }
    (bo == 1, Ghost(work))
}

/// One step of `lt`'s borrow chain: the difference so far stays in [0, p).
proof fn lemma_borrow_step(x: int, y: int, bo: int, v: int, nb: int, p: int, d: int)
    requires
        v == x - y - bo + 256 * nb,
        0 <= v <= 255,
        p > 0,
        0 <= d < p,
    ensures
        0 <= d + v * p < 256 * p,
        x * p - y * p + d - bo * p == d + v * p - nb * (256 * p),
{
    assert(0 <= v * p <= 255 * p) by (nonlinear_arith)
        requires
            0 <= v <= 255,
            p > 0,
    ;
    assert(v * p == x * p - y * p - bo * p + nb * (256 * p)) by (nonlinear_arith)
        requires
            v == x - y - bo + 256 * nb,
    ;
}

/// `os2ip(a) == os2ip(b)`.
#[ct::secret(a, b)]
pub fn eqv(a: &[u8], b: &[u8], Tracked(lv): Tracked<&mut Live>) -> (r: (bool, Ghost<nat>))
    ensures
        r.0 == (os2ip(a@) == os2ip(b@)),
        r.1@ == c_eqv(a@.len(), b@.len()),
        within(*old(lv), *final(lv), 0nat, 3 * (a@.len() + b@.len())),
{
    let (x, Ghost(w1)) = lt(a, b, Tracked(lv));
    let (y, Ghost(w2)) = lt(b, a, Tracked(lv));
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
pub fn sub1(s: &[u8], Tracked(lv): Tracked<&mut Live>) -> (r: (Vec<u8>, Ghost<nat>))
    requires
        os2ip(s@) >= 1,
    ensures
        r.0@.len() == s@.len(),
        os2ip(r.0@) == os2ip(s@) - 1,
        r.1@ == c_sub1(s@.len()),
        within(*old(lv), *final(lv), s@.len(), 2 * s@.len()),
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
    let (o, Ghost(w1)) = pad(&one, s.len(), Tracked(lv));
    let (r, _, Ghost(w2)) = sub_w(s, o.as_slice(), Tracked(lv));
    free(o, Tracked(lv));
    (r, Ghost(w1 + w2))
}

/// `x + y`, in one octet more than the longer of the two.
#[ct::secret(x, y)]
pub fn add(x: &[u8], y: &[u8], Tracked(lv): Tracked<&mut Live>) -> (r: (Vec<u8>, Ghost<nat>))
    requires
        x@.len() <= 0x1_0000,
        y@.len() <= 0x1_0000,
    ensures
        os2ip(r.0@) == os2ip(x@) + os2ip(y@),
        r.0@.len() == (if x@.len() < y@.len() { y@.len() } else { x@.len() }) + 1,
        r.1@ == c_add(x@.len(), y@.len()),
        within(*old(lv), *final(lv), r.0@.len(), 3 * r.0@.len()),
{
    let w = if x.len() < y.len() {
        y.len()
    } else {
        x.len()
    } + 1;
    let (xp, Ghost(w1)) = pad(x, w, Tracked(lv));
    let (yp, Ghost(w2)) = pad(y, w, Tracked(lv));
    proof {
        lemma_os2ip_bound(x@);
        lemma_os2ip_bound(y@);
        lemma_pow_increases(256, x@.len(), (w - 1) as nat);
        lemma_pow_increases(256, y@.len(), (w - 1) as nat);
        lemma_p256((w - 1) as nat);
        assert(((w - 1) as nat + 1) == w as nat);
    }
    let (s, Ghost(w3)) = add_w(xp.as_slice(), yp.as_slice(), Tracked(lv));
    let Ghost(z1) = drop_wiped(xp, Tracked(lv));
    let Ghost(z2) = drop_wiped(yp, Tracked(lv));
    (s, Ghost(w1 + w2 + w3 + z1 + z2))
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
pub fn sel(c: bool, a: &[u8], b: &[u8], Tracked(lv): Tracked<&mut Live>) -> (res: (Vec<u8>, Ghost<nat>))
    requires
        a@.len() == b@.len(),
    ensures
        res.0@ == (if c { a@ } else { b@ }),
        res.1@ == c_sel(a@.len()),
        within(*old(lv), *final(lv), a@.len(), a@.len()),
{
    let ghost mut work: nat = 0;
    let m = mask8(c);
    let n = a.len();
    let mut r: Vec<u8> = zeros(n, Tracked(lv));
    proof { work = work + n as nat; }
    let mut k: usize = 0;
    while k < n
        invariant
            within(*old(lv), *lv, n as nat, n as nat),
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
