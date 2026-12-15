//! Products and powers in a fixed width w with an overflow bit, for the Pratt check's q - 1 = prod r^e
//! (`pratt::prod_eq`): every value is w octets, and the bit records that the exact result reached 256^w, after which
//! the octets are not it. Constant time in the octets and the exponent, proved by ct-check (`pratt::check_nodes`, a
//! CT root, reaches it): the work depends only on the lengths, and an exponent is read bit by bit over all 16 bits,
//! each step masked.
use crate::load::big::*;
#[allow(unused_imports)]
use crypto::bytes::*;
#[cfg(verus_keep_ghost)]  // spec fns and lemmas: erased in a plain build
use crypto::p256_group::nt::*;
#[allow(unused_imports)]
use vstd::arithmetic::mul::*;
#[allow(unused_imports)]
use vstd::arithmetic::power::*;
use vstd::prelude::*;

verus! {

/// `mul_w(x, y)` at w = |x|: the product, the zero test of its top |y| octets, the copy of its low w.
pub open spec fn c_mul_w(w: nat, ly: nat) -> nat {
    c_mul(w, ly) + ly + w
}

/// One exponent bit of `pow_w`: a square, a multiply by r, a select.
pub open spec fn c_pow_bit(lr: nat, w: nat) -> nat {
    1 + c_mul_w(w, w) + c_mul_w(w, lr) + c_sel(w)
}

/// `pow_w(r, e, w)`: 1 padded to w octets, then 16 bits (`lemma_c_pow_w`: O(16 w (w + |r|))).
pub open spec fn c_pow_w(lr: nat, w: nat) -> nat {
    c_pad(1, w) + 16 * c_pow_bit(lr, w)
}

/// `pow_w`'s shape: 16 steps, each quadratic in w and |r|.
pub proof fn lemma_c_pow_w(lr: nat, w: nat)
    ensures
        c_pow_w(lr, w) <= 576 * ((w + lr + 1) * (w + lr + 1)) + w + 1,
{
    let s = w + lr + 1;
    let ss = s * s;
    lemma_c_mul(w, w);
    lemma_c_mul(w, lr);
    lemma_mul_le2(w + w + 1, w + 1, 2 * s, s);
    lemma_mul_le2(s, lr + 1, s, s);
    lemma_mul_le2(1, s, s, s);
    assert((2 * s) * s == 2 * ss) by (nonlinear_arith)
        requires
            ss == s * s,
    ;
    lemma_mul_is_associative(8, (w + w + 1) as int, (w + 1) as int);
    lemma_mul_is_associative(8, s as int, (lr + 1) as int);
    // the step: c_mul(w, w) <= 16 ss, c_mul(w, lr) <= 8 ss, the rest 1 + 5 w + lr <= 12 ss
    assert(c_pow_bit(lr, w) <= 36 * ss);
}

/// The fixed-width tail of a product `m[..ly + w]`: whether it reached 256^w (its top `ly` octets nonzero), and its
/// low `w` octets into `out[..w]`; the rest of `out` unchanged.
#[ct::secret(m, out)] #[ct::public(ly, w)]
fn mul_w_fin(m: &[u8], ly: usize, w: usize, out: &mut [u8]) -> (r: (bool, Ghost<nat>))
    requires
        ly + w <= m@.len(),
        w <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        r.0 == (os2ip(m@.subrange(0, ly + w)) >= p256(w as nat)),
        !r.0 ==> os2ip(final(out)@.subrange(0, w as int)) == os2ip(m@.subrange(0, ly + w)),
        r.1@ == ly + w,
{
    let ml = m.len();
    proof {
        assert(ly + w <= ml);
    }
    let hi = vstd::slice::slice_subrange(m, 0, ly);
    let lo = vstd::slice::slice_subrange(m, ly, ly + w);
    let (hz, Ghost(w2)) = is_zero(hi);
    // a copy of w octets: w units
    let mut j: usize = 0;
    while j < w
        invariant
            lo@.len() == w,
            w <= out@.len(),
            out@.len() == old(out)@.len(),
            j <= w,
            forall|q: int| 0 <= q < j ==> out@[q] == lo@[q],
        decreases w - j,
    {
        out[j] = lo[j];
        j += 1;
    }
    proof {
        assert(out@.subrange(0, w as int) =~= lo@);
        assert(m@.subrange(0, ly + w) =~= hi@ + lo@);
        lemma_os2ip_append(hi@, lo@);
        lemma_os2ip_bound(lo@);
        lemma_p256(w as nat);
        let h = os2ip(hi@) as int;
        let p = p256(w as nat);
        if h >= 1 {
            assert(h * p >= p) by (nonlinear_arith)
                requires
                    h >= 1,
                    p > 0,
            ;
        } else {
            assert(h * p == 0);
        }
    }
    (!hz, Ghost(w2 + w as nat))
}

/// `x * y` in `x.len()` octets into `out[..x.len()]`, and whether it reached 256^w (then the octets are not the
/// product); `m`, `s`, `t` and `tp` are the product's buffers, the rest of every buffer unchanged (no allocation,
/// CTASM-R17).
#[ct::secret(x, y, out, m, s, t, tp)]
pub fn mul_w_into(x: &[u8], y: &[u8], out: &mut [u8], m: &mut [u8], s: &mut [u8], t: &mut [u8], tp: &mut [u8]) -> (r: (
    bool,
    Ghost<nat>,
))
    requires
        1 <= x@.len() <= 512,
        y@.len() <= 512,
        x@.len() <= old(out)@.len(),
        1024 <= old(m)@.len(),
        1024 <= old(s)@.len(),
        1024 <= old(t)@.len(),
        1024 <= old(tp)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        final(m)@.len() == old(m)@.len(),
        final(s)@.len() == old(s)@.len(),
        final(t)@.len() == old(t)@.len(),
        final(tp)@.len() == old(tp)@.len(),
        r.0 == (os2ip(x@) * os2ip(y@) >= p256(x@.len())),
        !r.0 ==> os2ip(final(out)@.subrange(0, x@.len() as int)) == os2ip(x@) * os2ip(y@),
        r.1@ == c_mul_w(x@.len(), y@.len()),
{
    let Ghost(w1) = mul_into(x, y, m, s, t, tp);
    let ghost xl = x@.len();
    proof {
        assert((xl + y@.len()) as int == y@.len() + xl);
    }
    let (ov, Ghost(w2)) = mul_w_fin(m, y.len(), x.len(), out);
    (ov, Ghost(w1 + w2))
}

/// `mul_w_into` in place: `xb[..w]` times `y` back into `xb[..w]`.
#[ct::secret(xb, y, m, s, t, tp)] #[ct::public(w)]
pub fn mul_w_io(xb: &mut [u8], w: usize, y: &[u8], m: &mut [u8], s: &mut [u8], t: &mut [u8], tp: &mut [u8]) -> (r: (
    bool,
    Ghost<nat>,
))
    requires
        1 <= w <= 512,
        w <= old(xb)@.len(),
        y@.len() <= 512,
        1024 <= old(m)@.len(),
        1024 <= old(s)@.len(),
        1024 <= old(t)@.len(),
        1024 <= old(tp)@.len(),
    ensures
        final(xb)@.len() == old(xb)@.len(),
        final(m)@.len() == old(m)@.len(),
        final(s)@.len() == old(s)@.len(),
        final(t)@.len() == old(t)@.len(),
        final(tp)@.len() == old(tp)@.len(),
        r.0 == (os2ip(old(xb)@.subrange(0, w as int)) * os2ip(y@) >= p256(w as nat)),
        !r.0 ==> os2ip(final(xb)@.subrange(0, w as int)) == os2ip(old(xb)@.subrange(0, w as int)) * os2ip(y@),
        r.1@ == c_mul_w(w as nat, y@.len()),
{
    let ghost x0 = xb@.subrange(0, w as int);
    let Ghost(w1) = mul_into(vstd::slice::slice_subrange(xb, 0, w), y, m, s, t, tp);
    proof {
        assert((w + y@.len()) as int == y@.len() + w);
    }
    let (ov, Ghost(w2)) = mul_w_fin(m, y.len(), w, xb);
    proof {
        assert(os2ip(m@.subrange(0, y@.len() + w)) == os2ip(x0) * os2ip(y@));
    }
    (ov, Ghost(w1 + w2))
}

/// npow(0, e) is 0 or 1.
proof fn lemma_npow0(e: nat)
    ensures
        npow(0, e) <= 1,
{
    if e > 0 {
        assert(npow(0, e) == 0 * npow(0, (e - 1) as nat));
    }
}

/// npow(r, a + b) = npow(r, a) npow(r, b).
pub proof fn lemma_npow_add2(r: nat, a: nat, b: nat)
    ensures
        npow(r, a + b) == npow(r, a) * npow(r, b),
    decreases a,
{
    if a > 0 {
        lemma_npow_add2(r, (a - 1) as nat, b);
        assert((a + b - 1) as nat == (a - 1) as nat + b);
        assert(npow(r, a + b) == r * npow(r, (a + b - 1) as nat));
        assert(npow(r, a) == r * npow(r, (a - 1) as nat));
        lemma_mul_is_associative(r as int, npow(r, (a - 1) as nat) as int, npow(r, b) as int);
    } else {
        lemma_mul_basics(npow(r, b) as int);
    }
}

/// r >= 1 gives npow(r, e) >= 1.
pub proof fn lemma_npow_ge1(r: nat, e: nat)
    requires
        r >= 1,
    ensures
        npow(r, e) >= 1,
    decreases e,
{
    if e > 0 {
        lemma_npow_ge1(r, (e - 1) as nat);
        lemma_mul_increases(npow(r, (e - 1) as nat) as int, r as int);
        lemma_mul_is_commutative(npow(r, (e - 1) as nat) as int, r as int);
    }
}

/// One square-and-multiply step: from A = r^E (or A >= P, flagged) to r^(2E + bit) (or flagged).
proof fn lemma_pow_step(
    rv: nat,
    ee: nat,
    bit: bool,
    p: int,
    ov: bool,
    o1: bool,
    o2: bool,
    accv: int,
    sqv: int,
    mv: int,
)
    requires
        p >= 2,
        ov ==> npow(rv, ee) >= p,
        !ov ==> accv == npow(rv, ee),
        o1 == (accv * accv >= p),
        !o1 ==> sqv == accv * accv,
        o2 == (sqv * rv >= p),
        !o2 ==> mv == sqv * rv,
    ensures
        ({
            let e2 = 2 * ee + (if bit { 1nat } else { 0nat });
            let ov2 = ov || o1 || (bit && o2);
            let acc2 = if bit { mv } else { sqv };
            &&& ov2 ==> npow(rv, e2) >= p
            &&& !ov2 ==> acc2 == npow(rv, e2)
        }),
{
    let a = npow(rv, ee) as int;
    lemma_npow_add2(rv, ee, ee);
    assert(ee + ee == 2 * ee);
    let a2 = npow(rv, 2 * ee) as int;
    assert(a2 == a * a);
    assert(npow(rv, 2 * ee + 1) == rv * npow(rv, 2 * ee));
    if rv == 0 {
        lemma_npow0(ee);
        assert(a * a <= 1) by (nonlinear_arith)
            requires
                0 <= a <= 1,
        ;
        lemma_npow0(2 * ee);
        lemma_npow0(2 * ee + 1);
    } else {
        lemma_npow_ge1(rv, ee);
        assert(a2 >= a) by (nonlinear_arith)
            requires
                a >= 1,
                a2 == a * a,
        ;
        assert(rv * a2 >= a2) by (nonlinear_arith)
            requires
                rv >= 1,
                a2 >= 0,
        ;
    }
    if !ov && !o1 && bit && o2 {
        assert(sqv == a2);
        assert(sqv * rv == rv * a2) by (nonlinear_arith)
            requires
                sqv == a2,
        ;
    }
    if !ov && !o1 && bit && !o2 {
        assert(mv == a2 * rv);
        assert(a2 * rv == rv * a2) by (nonlinear_arith);
    }
}

/// `(v >> b)` is twice `(v >> (b + 1))` plus its low bit; nothing is left above bit 15 of a 16-bit value.
proof fn lemma_shr_step(v: u32, b: u32)
    requires
        b < 16,
    ensures
        (v >> b) == 2 * (v >> ((b + 1) as u32)) + ((v >> b) & 1),
{
    assert((v >> b) == 2 * (v >> ((b + 1) as u32)) + ((v >> b) & 1)) by (bit_vector)
        requires
            b < 16,
    ;
}

proof fn lemma_shr16(v: u32)
    requires
        v < 0x1_0000,
    ensures
        (v >> 16u32) == 0,
{
    assert((v >> 16u32) == 0) by (bit_vector)
        requires
            v < 0x1_0000,
    ;
}

/// r^e in `w` octets into `acc[..w]`, and whether it reached 256^w (then the octets are not it): square-and-multiply
/// over all 16 exponent bits, the multiply kept or dropped by a mask. `sq` and `mb` hold the square and the multiply,
/// `m`, `s`, `t` and `tp` the products; the rest of every buffer is unchanged (no allocation, CTASM-R17).
#[ct::secret(r, e, acc, sq, mb, m, s, t, tp)] #[ct::public(w)]
pub fn pow_w_into(
    r: &[u8],
    e: u16,
    w: usize,
    acc: &mut [u8],
    sq: &mut [u8],
    mb: &mut [u8],
    m: &mut [u8],
    s: &mut [u8],
    t: &mut [u8],
    tp: &mut [u8],
) -> (o: (bool, Ghost<nat>))
    requires
        1 <= w <= 512,
        r@.len() <= 512,
        w <= old(acc)@.len(),
        w <= old(sq)@.len(),
        w <= old(mb)@.len(),
        1024 <= old(m)@.len(),
        1024 <= old(s)@.len(),
        1024 <= old(t)@.len(),
        1024 <= old(tp)@.len(),
    ensures
        final(acc)@.len() == old(acc)@.len(),
        final(sq)@.len() == old(sq)@.len(),
        final(mb)@.len() == old(mb)@.len(),
        final(m)@.len() == old(m)@.len(),
        final(s)@.len() == old(s)@.len(),
        final(t)@.len() == old(t)@.len(),
        final(tp)@.len() == old(tp)@.len(),
        o.0 ==> npow(os2ip(r@), e as nat) >= p256(w as nat),
        !o.0 ==> os2ip(final(acc)@.subrange(0, w as int)) == npow(os2ip(r@), e as nat),
        o.1@ == c_pow_w(r@.len(), w as nat),
{
    let ghost mut work: nat = 0;
    let ghost kb = c_pow_bit(r@.len(), w as nat);
    let ghost rv = os2ip(r@);
    let ghost p = p256(w as nat);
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
    }
    let Ghost(w0) = pad_into(&one, w, acc);
    proof { work = work + w0; }
    let mut ov = false;
    let ev: u32 = e as u32;
    let mut b: u32 = 16;
    proof {
        assert((16 - b) * kb == 0);
        lemma_shr16(ev);
        assert(npow(rv, 0) == 1);
    }
    while b > 0
        invariant
            1 <= w <= 512,
            r@.len() <= 512,
            rv == os2ip(r@),
            p == p256(w as nat),
            p >= 256,
            ev == e as u32,
            b <= 16,
            w <= acc@.len(),
            w <= sq@.len(),
            w <= mb@.len(),
            acc@.len() == old(acc)@.len(),
            sq@.len() == old(sq)@.len(),
            mb@.len() == old(mb)@.len(),
            m@.len() == old(m)@.len(),
            s@.len() == old(s)@.len(),
            t@.len() == old(t)@.len(),
            tp@.len() == old(tp)@.len(),
            1024 <= m@.len(),
            1024 <= s@.len(),
            1024 <= t@.len(),
            1024 <= tp@.len(),
            kb == c_pow_bit(r@.len(), w as nat),
            work == c_pad(1, w as nat) + (16 - b) * kb,
            ov ==> npow(rv, (ev >> b) as nat) >= p,
            !ov ==> os2ip(acc@.subrange(0, w as int)) == npow(rv, (ev >> b) as nat),
        decreases b,
    {
        b = b - 1;
        let ghost a0 = acc@.subrange(0, w as int);
        let (o1, Ghost(w1)) = mul_w_into(
            vstd::slice::slice_subrange(acc, 0, w),
            vstd::slice::slice_subrange(acc, 0, w),
            sq,
            m,
            s,
            t,
            tp,
        );
        let ghost s0 = sq@.subrange(0, w as int);
        let (o2, Ghost(w2)) = mul_w_into(vstd::slice::slice_subrange(sq, 0, w), r, mb, m, s, t, tp);
        let ghost m0 = mb@.subrange(0, w as int);
        let bit = ((ev >> b) & 1) == 1;
        proof {
            lemma_shr_step(ev, b);
            assert(((ev >> b) & 1) <= 1) by (bit_vector);
            lemma_pow_step(
                rv,
                (ev >> ((b + 1) as u32)) as nat,
                bit,
                p,
                ov,
                o1,
                o2,
                os2ip(a0) as int,
                os2ip(s0) as int,
                os2ip(m0) as int,
            );
            assert((ev >> b) as nat == 2 * ((ev >> ((b + 1) as u32)) as nat) + (if bit { 1nat } else { 0nat }));
        }
        let Ghost(w3) = sel_into(bit, vstd::slice::slice_subrange(mb, 0, w), vstd::slice::slice_subrange(sq, 0, w), acc);
        proof {
            if bit {
                assert(acc@.subrange(0, w as int) == m0);
            } else {
                assert(acc@.subrange(0, w as int) == s0);
            }
        }
        ov = ov | o1 | (bit & o2);
        proof {
            lemma_cost_step((15 - b) as nat, kb);
            work = work + 1 + w1 + w2 + w3;
        }
    }
    proof {
        assert((ev >> 0u32) == ev) by (bit_vector);
    }
    (ov, Ghost(work))
}

} // verus!
