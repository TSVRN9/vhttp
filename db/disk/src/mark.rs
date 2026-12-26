//! Blocks whose bytes say each for itself that they are new: 7 bits of content in a byte, and in the eighth its phase, which changes each
//! time the block is written again. After a crash each byte is old or new, so a block is whole exactly if every byte has the new phase:
//! no odds are in it. Damage of 4 bytes (`disk::near`) can turn a phase too, so that a block with all its wrong phases within 4 bytes may be
//! either. Such a block is repaired, and three plain sums for each class of positions mod 4 say whether the repair is right.
//!
//! The three sums make any two encoded blocks differ in 4 bytes of some class (`lemma_far`), where a tear, damage, and a third range of 4 bytes
//! each touch a class once. Two sums would do for `decode`; the third is for whoever writes back what was read (`ring`).
#[allow(unused_imports)]
use crate::disk::*;
use vstd::prelude::*;

verus! {

/// Bytes of content in a block.
pub const TEXT: usize = 3521;

/// The bytes of a block that carry content: 8 for each 7 of it.
const BODY: usize = 4024;

/// Positions of a class among them.
const LINES: usize = 1006;

// --- the claim ---

/// `b` has phase `t`.
pub open spec fn marked(b: u8, t: bool) -> bool {
    (b >= 128) == t
}

/// `x` is a block written with `c` in phase `t` over one wholly of the other phase, as a crash may leave it: a byte that did not
/// land has the other phase, whatever else it is.
pub open spec fn over(x: Seq<u8>, c: Seq<u8>, t: bool) -> bool {
    &&& x.len() == BLOCK
    &&& forall|i: int| 0 <= i < BLOCK ==> #[trigger] x[i] == enc(c, t)[i] || !marked(x[i], t)
}

/// No byte of `x` has phase `t`.
pub open spec fn aged(x: Seq<u8>, t: bool) -> bool {
    &&& x.len() == BLOCK
    &&& forall|i: int| 0 <= i < BLOCK ==> !marked(#[trigger] x[i], t)
}

/// Some byte of `x` does not have phase `t`.
pub open spec fn torn(x: Seq<u8>, t: bool) -> bool {
    exists|i: int| 0 <= i < x.len() && !marked(#[trigger] x[i], t)
}

/// Every byte outside `k .. k + 4` has phase `t`.
pub open spec fn bare(x: Seq<u8>, t: bool, k: int) -> bool {
    0 <= k && forall|i: int| 0 <= i < x.len() && !(k <= i < k + 4) ==> marked(#[trigger] x[i], t)
}

/// `x`, read as it is, is content `c`.
pub open spec fn says(x: Seq<u8>, c: Seq<u8>, t: bool) -> bool {
    &&& c.len() == TEXT
    &&& over(x, c, t)
    &&& exists|k: int| bare(x, t, k)
}

/// Some read of `x` says `c`: beside the 4 bytes a tear may have there, damage can hide 4 more.
pub open spec fn shown(x: Seq<u8>, c: Seq<u8>, t: bool) -> bool {
    &&& c.len() == TEXT
    &&& over(x, c, t)
    &&& exists|k: int, j: int| #[trigger] bare2(x, t, k, j)
}

pub open spec fn bare2(x: Seq<u8>, t: bool, k: int, j: int) -> bool {
    &&& 0 <= k && 0 <= j
    &&& forall|i: int| 0 <= i < x.len() && !(k <= i < k + 4) && !(j <= i < j + 4) ==> marked(#[trigger] x[i], t)
}

/// What a block was read as.
pub enum Read {
    Whole(Vec<u8>),
    /// It did not land whole.
    Torn,
    /// The device damaged something.
    Damaged,
}

// --- the code ---

spec fn tops(a: u8, b: u8, c: u8, d: u8, e: u8, f: u8, g: u8) -> u8 {
    (a >> 7) | ((b >> 7) << 1) | ((c >> 7) << 2) | ((d >> 7) << 3) | ((e >> 7) << 4) | ((f >> 7) << 5) | ((g >> 7) << 6)
}

/// 7 bits: the low ones of a byte of the content, or the high ones of 7 bytes.
spec fn sym(c: Seq<u8>, i: int) -> u8 {
    let g = i / 8 * 7;
    if i % 8 < 7 {
        c[g + i % 8] & 0x7f
    } else {
        tops(c[g], c[g + 1], c[g + 2], c[g + 3], c[g + 4], c[g + 5], c[g + 6])
    }
}

spec fn syms(c: Seq<u8>) -> Seq<u8> {
    Seq::new(BODY as nat, |i: int| sym(c, i))
}

/// Line `k` to the power `w`, the lines from 1.
spec fn pw(k: int, w: int) -> int {
    if w == 0 {
        1
    } else if w == 1 {
        k + 1
    } else {
        (k + 1) * (k + 1)
    }
}

/// The sum of the first `n` bytes of class `m`, each times its `pw`.
spec fn total(s: Seq<u8>, w: int, m: int, n: int) -> int
    decreases n,
{
    if n <= 0 {
        0
    } else {
        total(s, w, m, n - 1) + pw(n - 1, w) * s[4 * (n - 1) + m]
    }
}

/// `x` without its last `d` digits to the base 128.
spec fn shift(x: int, d: int) -> int
    decreases d,
{
    if d <= 0 {
        x
    } else {
        shift(x, d - 1) / 128
    }
}

/// Byte `i` of the block without its phase. Behind the content, in each class: the six digits of each of its three sums.
spec fn val(s: Seq<u8>, i: int) -> int {
    if i < BODY {
        s[i] as int
    } else {
        shift(total(s, (i - BODY) / 24, i % 4, LINES as int), (i - BODY) % 24 / 4) % 128
    }
}

spec fn with(v: int, t: bool) -> u8 {
    if t {
        (v + 128) as u8
    } else {
        v as u8
    }
}

/// The block with content `c` in phase `t`.
#[verifier::opaque]
pub closed spec fn enc(c: Seq<u8>, t: bool) -> Seq<u8> {
    Seq::new(BLOCK as nat, |i: int| with(val(syms(c), i), t))
}

// --- lemmas about the code ---

proof fn lemma_tops(a: u8, b: u8, c: u8, d: u8, e: u8, f: u8, g: u8)
    ensures
        tops(a, b, c, d, e, f, g) < 128,
        (a & 0x7f) | (((tops(a, b, c, d, e, f, g) >> 0) & 1) << 7) == a,
        (b & 0x7f) | (((tops(a, b, c, d, e, f, g) >> 1) & 1) << 7) == b,
        (c & 0x7f) | (((tops(a, b, c, d, e, f, g) >> 2) & 1) << 7) == c,
        (d & 0x7f) | (((tops(a, b, c, d, e, f, g) >> 3) & 1) << 7) == d,
        (e & 0x7f) | (((tops(a, b, c, d, e, f, g) >> 4) & 1) << 7) == e,
        (f & 0x7f) | (((tops(a, b, c, d, e, f, g) >> 5) & 1) << 7) == f,
        (g & 0x7f) | (((tops(a, b, c, d, e, f, g) >> 6) & 1) << 7) == g,
{
    let t = tops(a, b, c, d, e, f, g);
    assert(t < 128) by (bit_vector)
        requires
            t == (a >> 7) | ((b >> 7) << 1) | ((c >> 7) << 2) | ((d >> 7) << 3) | ((e >> 7) << 4) | ((f >> 7) << 5) | ((g >> 7) << 6),
    ;
    assert((a & 0x7f) | (((t >> 0) & 1) << 7) == a && (b & 0x7f) | (((t >> 1) & 1) << 7) == b && (c & 0x7f) | (((t >> 2) & 1) << 7) == c && (d
        & 0x7f) | (((t >> 3) & 1) << 7) == d) by (bit_vector)
        requires
            t == (a >> 7) | ((b >> 7) << 1) | ((c >> 7) << 2) | ((d >> 7) << 3) | ((e >> 7) << 4) | ((f >> 7) << 5) | ((g >> 7) << 6),
    ;
    assert((e & 0x7f) | (((t >> 4) & 1) << 7) == e && (f & 0x7f) | (((t >> 5) & 1) << 7) == f && (g & 0x7f) | (((t >> 6) & 1) << 7) == g)
        by (bit_vector)
        requires
            t == (a >> 7) | ((b >> 7) << 1) | ((c >> 7) << 2) | ((d >> 7) << 3) | ((e >> 7) << 4) | ((f >> 7) << 5) | ((g >> 7) << 6),
    ;
}

/// Byte `j` of the content, from the 7-bit bytes.
spec fn back(s: Seq<u8>, j: int) -> u8 {
    s[j / 7 * 8 + j % 7] | (((s[j / 7 * 8 + 7] >> ((j % 7) as u8)) & 1) << 7)
}

proof fn lemma_back(c: Seq<u8>, j: int)
    requires
        0 <= j < TEXT,
        c.len() == TEXT,
    ensures
        back(syms(c), j) == c[j],
{
    let (q, r) = (j / 7, j % 7);
    let s = syms(c);
    assert((q * 8 + r) / 8 == q && (q * 8 + r) % 8 == r);
    assert((q * 8 + 7) / 8 == q && (q * 8 + 7) % 8 == 7);
    let g = q * 7;
    assert(j == g + r);
    assert(s[q * 8 + r] == c[g + r] & 0x7f);
    lemma_tops(c[g], c[g + 1], c[g + 2], c[g + 3], c[g + 4], c[g + 5], c[g + 6]);
}

/// Every one of them has 7 bits.
proof fn lemma_syms(c: Seq<u8>)
    ensures
        syms(c).len() == BODY,
        forall|i: int| 0 <= i < BODY ==> (#[trigger] syms(c)[i]) < 128,
{
    assert forall|i: int| 0 <= i < BODY implies (#[trigger] syms(c)[i]) < 128 by {
        let g = i / 8 * 7;
        lemma_tops(c[g], c[g + 1], c[g + 2], c[g + 3], c[g + 4], c[g + 5], c[g + 6]);
        let b = c[g + i % 8];
        assert(b & 0x7f < 128) by (bit_vector);
    }
}

proof fn lemma_syms_inj(a: Seq<u8>, b: Seq<u8>)
    requires
        a.len() == TEXT,
        b.len() == TEXT,
        syms(a) =~= syms(b),
    ensures
        a == b,
{
    assert forall|j: int| 0 <= j < TEXT implies a[j] == b[j] by {
        lemma_back(a, j);
        lemma_back(b, j);
    }
    assert(a =~= b);
}

proof fn lemma_pw(k: int, w: int)
    requires
        0 <= k < LINES,
    ensures
        1 <= pw(k, w) <= 1012036,
{
    assert(1 <= (k + 1) * (k + 1) <= 1012036) by (nonlinear_arith)
        requires
            0 <= k < 1006,
    ;
}

proof fn lemma_total(s: Seq<u8>, w: int, m: int, n: int)
    requires
        s.len() == BODY,
        forall|i: int| 0 <= i < BODY ==> (#[trigger] s[i]) < 128,
        0 <= m < 4,
        0 <= n <= LINES,
    ensures
        0 <= total(s, w, m, n) <= n * 128528572,
    decreases n,
{
    if n > 0 {
        lemma_total(s, w, m, n - 1);
        lemma_pw(n - 1, w);
        let (p, b) = (pw(n - 1, w), s[4 * (n - 1) + m] as int);
        assert(0 <= p * b <= 128528572) by (nonlinear_arith)
            requires
                1 <= p <= 1012036,
                0 <= b <= 127,
        ;
    }
}

/// Two numbers below 2^42 with the same six digits are one.
proof fn lemma_digits(x: int, y: int, d: int)
    requires
        0 <= d <= 6,
        0 <= x < 0x400_0000_0000,
        0 <= y < 0x400_0000_0000,
        forall|e: int| d <= e < 6 ==> #[trigger] shift(x, e) % 128 == shift(y, e) % 128,
    ensures
        shift(x, d) == shift(y, d),
    decreases 6 - d,
{
    if d == 6 {
        lemma_shift6(x);
        lemma_shift6(y);
    } else {
        lemma_digits(x, y, d + 1);
        assert(shift(x, d) % 128 == shift(y, d) % 128);
    }
}

proof fn lemma_shift6(x: int)
    requires
        0 <= x < 0x400_0000_0000,
    ensures
        shift(x, 6) == 0,
{
    reveal_with_fuel(shift, 7);
}

/// What byte `q` adds to the difference of two sums.
spec fn part_of(s: Seq<u8>, r: Seq<u8>, w: int, m: int, n: int, q: int) -> int {
    if 0 <= q < 4 * n && q % 4 == m {
        pw(q / 4, w) * (s[q] - r[q])
    } else {
        0
    }
}

/// The sums of two sequences that differ in at most three bytes of the class.
proof fn lemma_diff(s: Seq<u8>, r: Seq<u8>, w: int, m: int, n: int, a: int, b: int, c: int)
    requires
        s.len() == BODY,
        r.len() == BODY,
        0 <= m < 4,
        0 <= n <= LINES,
        a != b,
        a != c,
        b != c,
        forall|i: int| 0 <= i < BODY && i % 4 == m && i != a && i != b && i != c ==> #[trigger] s[i] == r[i],
    ensures
        total(s, w, m, n) - total(r, w, m, n) == part_of(s, r, w, m, n, a) + part_of(s, r, w, m, n, b) + part_of(s, r, w, m, n, c),
    decreases n,
{
    if n > 0 {
        lemma_diff(s, r, w, m, n - 1, a, b, c);
        let i = 4 * (n - 1) + m;
        assert(i % 4 == m && i / 4 == n - 1);
        let p = pw(n - 1, w);
        assert(p * s[i] - p * r[i] == p * (s[i] - r[i])) by (nonlinear_arith);
        assert forall|q: int| q != i implies #[trigger] part_of(s, r, w, m, n, q) == part_of(s, r, w, m, n - 1, q) by {
            if 4 * (n - 1) <= q < 4 * n && q % 4 == m {
                assert(q == i);
            }
        }
        assert(part_of(s, r, w, m, n, i) == p * (s[i] - r[i]));
        assert(part_of(s, r, w, m, n - 1, i) == 0);
        if i != a && i != b && i != c {
            assert(s[i] == r[i]);
        }
    }
}

/// Three unknowns, three equations.
proof fn lemma_solve3(a: int, b: int, c: int, x: int, y: int, z: int)
    requires
        x + y + z == 0,
        a * x + b * y + c * z == 0,
        (a * a) * x + (b * b) * y + (c * c) * z == 0,
        a != b,
        a != c,
    ensures
        x == 0,
{
    let (u, w) = ((a - c) * x, (b - c) * y);
    assert(u + w == (a * x + b * y + c * z) - c * (x + y + z)) by (nonlinear_arith)
        requires
            u == (a - c) * x,
            w == (b - c) * y,
    ;
    assert(c * 0 == 0 && (c * c) * 0 == 0);
    assert((a + c) * u == (a * a) * x - (c * c) * x) by (nonlinear_arith)
        requires
            u == (a - c) * x,
    ;
    assert((b + c) * w == (b * b) * y - (c * c) * y) by (nonlinear_arith)
        requires
            w == (b - c) * y,
    ;
    assert((c * c) * (x + y + z) == (c * c) * x + (c * c) * y + (c * c) * z) by (nonlinear_arith);
    assert((a + c) * u + (b + c) * w == (a - b) * u) by (nonlinear_arith)
        requires
            w == -u,
    ;
    assert(u == 0) by (nonlinear_arith)
        requires
            (a - b) * u == 0,
            a != b,
    ;
    assert(x == 0) by (nonlinear_arith)
        requires
            (a - c) * x == 0,
            a != c,
    ;
}

/// Two unknowns, and any two of the three.
proof fn lemma_solve2(a: int, b: int, x: int, y: int, v: int)
    requires
        a != b,
        a >= 1,
        b >= 1,
        v != 0 ==> x + y == 0,
        v != 1 ==> a * x + b * y == 0,
        v != 2 ==> (a * a) * x + (b * b) * y == 0,
    ensures
        x == 0,
{
    if v == 0 {
        assert((a * (a - b)) * x == ((a * a) * x + (b * b) * y) - b * (a * x + b * y)) by (nonlinear_arith);
        assert(b * 0 == 0);
        let d = a * (a - b);
        assert(d != 0) by (nonlinear_arith)
            requires
                a != b,
                a >= 1,
                d == a * (a - b),
        ;
        assert(x == 0) by (nonlinear_arith)
            requires
                d * x == 0,
                d != 0,
        ;
    } else if v == 1 {
        assert(((a - b) * (a + b)) * x == ((a * a) * x + (b * b) * y) - (b * b) * (x + y)) by (nonlinear_arith);
        assert((b * b) * 0 == 0);
        let d = (a - b) * (a + b);
        assert(d != 0) by (nonlinear_arith)
            requires
                a != b,
                a >= 1,
                b >= 1,
                d == (a - b) * (a + b),
        ;
        assert(x == 0) by (nonlinear_arith)
            requires
                d * x == 0,
                d != 0,
        ;
    } else {
        assert((a - b) * x == (a * x + b * y) - b * (x + y)) by (nonlinear_arith);
        assert(b * 0 == 0);
        assert(x == 0) by (nonlinear_arith)
            requires
                (a - b) * x == 0,
                a != b,
        ;
    }
}

/// Byte `q` belongs to the digits of sum `w`.
spec fn digit_of(q: int, w: int) -> bool {
    BODY + 24 * w <= q < BODY + 24 * (w + 1)
}

/// A sum none of whose digits is among the three bytes is the same.
proof fn lemma_sum_kept(s: Seq<u8>, r: Seq<u8>, w: int, m: int, a: int, b: int, c: int)
    requires
        0 <= m < 4,
        0 <= w < 3,
        s.len() == BODY,
        r.len() == BODY,
        forall|i: int| 0 <= i < BODY ==> (#[trigger] s[i]) < 128,
        forall|i: int| 0 <= i < BODY ==> (#[trigger] r[i]) < 128,
        forall|i: int| 0 <= i < BLOCK && i % 4 == m && i != a && i != b && i != c ==> #[trigger] val(s, i) == val(r, i),
        !digit_of(a, w) && !digit_of(b, w) && !digit_of(c, w),
    ensures
        total(s, w, m, LINES as int) == total(r, w, m, LINES as int),
{
    let (x, y) = (total(s, w, m, LINES as int), total(r, w, m, LINES as int));
    lemma_total(s, w, m, LINES as int);
    lemma_total(r, w, m, LINES as int);
    assert forall|e: int| 0 <= e < 6 implies #[trigger] shift(x, e) % 128 == shift(y, e) % 128 by {
        let i = BODY + 24 * w + 4 * e + m;
        assert(i % 4 == m);
        assert((i - BODY) / 24 == w);
        assert((i - BODY) % 24 / 4 == e);
        assert(val(s, i) == val(r, i));
    }
    lemma_digits(x, y, 0);
}

/// Three bytes of a class do not make one encoded block of another.
proof fn lemma_class(s: Seq<u8>, r: Seq<u8>, m: int, a: int, b: int, c: int)
    requires
        0 <= m < 4,
        s.len() == BODY,
        r.len() == BODY,
        forall|i: int| 0 <= i < BODY ==> (#[trigger] s[i]) < 128,
        forall|i: int| 0 <= i < BODY ==> (#[trigger] r[i]) < 128,
        a != b,
        a != c,
        b != c,
        forall|i: int| 0 <= i < BLOCK && i % 4 == m && i != a && i != b && i != c ==> #[trigger] val(s, i) == val(r, i),
        0 <= a < BODY,
        a % 4 == m,
    ensures
        s[a] == r[a],
{
    let n = LINES as int;
    let (db, dc) = (0 <= b < BODY && b % 4 == m, 0 <= c < BODY && c % 4 == m);
    assert forall|i: int| 0 <= i < BODY && i % 4 == m && i != a && i != b && i != c implies #[trigger] s[i] == r[i] by {
        assert(val(s, i) == val(r, i));
    }
    let x = s[a] - r[a];
    let y = if db {
        s[b] - r[b]
    } else {
        0
    };
    let z = if dc {
        s[c] - r[c]
    } else {
        0
    };
    let (p, q, u) = (a / 4 + 1, b / 4 + 1, c / 4 + 1);
    assert(forall|w: int| 0 <= w < 3 && !digit_of(a, w) && !digit_of(b, w) && !digit_of(c, w) ==> #[trigger] total(s, w, m, n) == total(r, w, m, n)) by {
        assert forall|w: int| 0 <= w < 3 && !digit_of(a, w) && !digit_of(b, w) && !digit_of(c, w) implies #[trigger] total(s, w, m, n) == total(
            r,
            w,
            m,
            n,
        ) by {
            lemma_sum_kept(s, r, w, m, a, b, c);
        }
    }
    lemma_diff(s, r, 0, m, n, a, b, c);
    lemma_diff(s, r, 1, m, n, a, b, c);
    lemma_diff(s, r, 2, m, n, a, b, c);
    assert(q * 0 == 0 && u * 0 == 0 && (q * q) * 0 == 0 && (u * u) * 0 == 0);
    if db && dc {
        lemma_solve3(p, q, u, x, y, z);
    } else if db {
        let v = if digit_of(c, 0) {
            0int
        } else if digit_of(c, 1) {
            1
        } else {
            2
        };
        lemma_solve2(p, q, x, y, v);
    } else if dc {
        let v = if digit_of(b, 0) {
            0int
        } else if digit_of(b, 1) {
            1
        } else {
            2
        };
        lemma_solve2(p, u, x, z, v);
    } else {
        lemma_one_left(p, x, digit_of(b, 0) || digit_of(c, 0), digit_of(b, 1) || digit_of(c, 1));
    }
}

/// One unknown, and any one of the three.
proof fn lemma_one_left(p: int, x: int, no0: bool, no1: bool)
    requires
        p >= 1,
        !no0 ==> x == 0,
        !no1 ==> p * x == 0,
        no0 && no1 ==> (p * p) * x == 0,
    ensures
        x == 0,
{
    if no0 && !no1 {
        assert(x == 0) by (nonlinear_arith)
            requires
                p >= 1,
                p * x == 0,
        ;
    } else if no0 && no1 {
        assert(p * p >= 1) by (nonlinear_arith)
            requires
                p >= 1,
        ;
        let d = p * p;
        assert(x == 0) by (nonlinear_arith)
            requires
                d >= 1,
                d * x == 0,
        ;
    }
}

/// The byte of class `m` among 4 from `k` on.
spec fn pick(k: int, m: int) -> int {
    k + (m - k) % 4
}

/// A block's length, and the phase of its bytes.
pub proof fn lemma_enc(c: Seq<u8>, t: bool)
    ensures
        enc(c, t).len() == BLOCK,
        forall|i: int| 0 <= i < BLOCK ==> marked(#[trigger] enc(c, t)[i], t),
{
    reveal(enc);
    lemma_syms(c);
    assert forall|i: int| 0 <= i < BLOCK implies marked(#[trigger] enc(c, t)[i], t) by {
        lemma_val(c, i);
    }
}

proof fn lemma_val(c: Seq<u8>, i: int)
    requires
        0 <= i < BLOCK,
    ensures
        0 <= val(syms(c), i) < 128,
{
    lemma_syms(c);
    if i < BODY {
        assert(syms(c)[i] < 128);
    }
}

/// Encoded blocks of one phase that agree outside three ranges of 4 bytes have the same content.
pub proof fn lemma_far(a: Seq<u8>, b: Seq<u8>, t: bool, k: int, j: int, l: int)
    requires
        a.len() == TEXT,
        b.len() == TEXT,
        forall|i: int|
            0 <= i < BLOCK && !(k <= i < k + 4) && !(j <= i < j + 4) && !(l <= i < l + 4) ==> #[trigger] enc(a, t)[i] == enc(b, t)[i],
    ensures
        a == b,
{
    let (s, r) = (syms(a), syms(b));
    lemma_syms(a);
    lemma_syms(b);
    assert forall|i: int| 0 <= i < BODY implies s[i] == r[i] by {
        lemma_far_at(a, b, t, k, j, l, i);
    }
    lemma_syms_inj(a, b);
}

proof fn lemma_far_at(a: Seq<u8>, b: Seq<u8>, t: bool, k: int, j: int, l: int, at: int)
    requires
        forall|i: int|
            0 <= i < BLOCK && !(k <= i < k + 4) && !(j <= i < j + 4) && !(l <= i < l + 4) ==> #[trigger] enc(a, t)[i] == enc(b, t)[i],
        0 <= at < BODY,
    ensures
        syms(a)[at] == syms(b)[at],
{
    let (s, r) = (syms(a), syms(b));
    lemma_syms(a);
    lemma_syms(b);
    let m = at % 4;
    // the bytes of the class in the three ranges, each once
    let x = pick(k, m);
    let y = if pick(j, m) == x {
        -1
    } else {
        pick(j, m)
    };
    let z = if pick(l, m) == x || pick(l, m) == y {
        -2
    } else {
        pick(l, m)
    };
    let (y, z) = (if y == -2 { -3 } else { y }, z);
    let (y, z) = (if y == x { -4 } else { y }, if z == x || z == y { -5 } else { z });
    let z = if z == x || z == y { -6 } else { z };
    let z = if z == x || z == y { -7 } else { z };
    assert forall|i: int| 0 <= i < BLOCK && i % 4 == m && i != x && i != y && i != z implies #[trigger] val(s, i) == val(r, i) by {
        assert(!(k <= i < k + 4) && !(j <= i < j + 4) && !(l <= i < l + 4));
        reveal(enc);
        assert(enc(a, t)[i] == enc(b, t)[i]);
        lemma_val(a, i);
        lemma_val(b, i);
    }
    if at == x {
        lemma_class(s, r, m, x, y, z);
    } else if at == y {
        lemma_class(s, r, m, y, x, z);
    } else if at == z {
        lemma_class(s, r, m, z, x, y);
    } else {
        assert(val(s, at) == val(r, at));
    }
}

/// Two contents have two blocks.
pub proof fn lemma_enc_inj(a: Seq<u8>, b: Seq<u8>, t: bool)
    requires
        a.len() == TEXT,
        b.len() == TEXT,
        enc(a, t) == enc(b, t),
    ensures
        a == b,
{
    lemma_far(a, b, t, 0, 0, 0);
}

/// What a block can be read as is what was written, and stays so when 4 bytes more are taken away.
pub proof fn lemma_shown(x: Seq<u8>, y: Seq<u8>, a: Seq<u8>, b: Seq<u8>, t: bool, l: int)
    requires
        shown(x, a, t),
        over(y, b, t),
        b.len() == TEXT,
        forall|i: int| 0 <= i < BLOCK && !(l <= i < l + 4) && marked(#[trigger] x[i], t) ==> y[i] == x[i],
    ensures
        a == b,
{
    let (k, j) = choose|k: int, j: int| #[trigger] bare2(x, t, k, j);
    assert forall|i: int| 0 <= i < BLOCK && !(k <= i < k + 4) && !(j <= i < j + 4) && !(l <= i < l + 4) implies #[trigger] enc(a, t)[i] == enc(
        b,
        t,
    )[i] by {
        assert(marked(x[i], t));
        assert(x[i] == enc(a, t)[i]);
        assert(y[i] == enc(b, t)[i]);
    }
    lemma_far(a, b, t, k, j, l);
}

/// A block all of whose bytes are new is the one written.
pub proof fn lemma_landed(x: Seq<u8>, c: Seq<u8>, t: bool)
    requires
        over(x, c, t),
        !torn(x, t),
    ensures
        x == enc(c, t),
{
    lemma_enc(c, t);
    assert forall|i: int| 0 <= i < BLOCK implies x[i] == enc(c, t)[i] by {
        assert(marked(x[i], t));
    }
    assert(x =~= enc(c, t));
}

/// The block itself, and what can be said of it.
pub proof fn lemma_clear(c: Seq<u8>, t: bool)
    requires
        c.len() == TEXT,
    ensures
        over(enc(c, t), c, t),
        says(enc(c, t), c, t),
        shown(enc(c, t), c, t),
        !torn(enc(c, t), t),
        aged(enc(c, t), !t),
{
    lemma_enc(c, t);
    assert(bare(enc(c, t), t, 0));
    assert(bare2(enc(c, t), t, 0, 0));
}

/// What is read as it is is one way to read it.
pub proof fn lemma_says(x: Seq<u8>, c: Seq<u8>, t: bool)
    requires
        says(x, c, t),
    ensures
        shown(x, c, t),
{
    let k = choose|k: int| bare(x, t, k);
    assert(bare2(x, t, k, k));
}

/// A block of the other phase can have been meant as anything, and cannot be read as anything.
pub proof fn lemma_aged(x: Seq<u8>, c: Seq<u8>, t: bool)
    requires
        aged(x, t),
    ensures
        over(x, c, t),
        torn(x, t),
        !shown(x, c, t),
{
    assert(!marked(x[0], t));
    assert forall|k: int, j: int| !#[trigger] bare2(x, t, k, j) by {
        if bare2(x, t, k, j) {
            let i = if !(k <= 0 < k + 4) && !(j <= 0 < j + 4) {
                0int
            } else if !(k <= 10 < k + 4) && !(j <= 10 < j + 4) {
                10
            } else {
                20
            };
            assert(marked(x[i], t));
        }
    }
}

// --- what a read near a block says of it ---

/// The claim for `Whole`.
proof fn lemma_whole(x: Seq<u8>, got: Seq<u8>, v: Seq<u8>, c: Seq<u8>, t: bool)
    requires
        near(x, got),
        over(x, c, t),
        c.len() == TEXT,
        says(got, v, t),
    ensures
        v == c,
        shown(x, c, t),
{
    let j = choose|j: int| #[trigger] near_at(x, got, j);
    let k = choose|k: int| bare(got, t, k);
    assert forall|i: int| 0 <= i < x.len() && !(k <= i < k + 4) && !(j <= i < j + 4) implies marked(#[trigger] x[i], t) by {
        assert(got[i] == x[i]);
        assert(marked(got[i], t));
    }
    assert forall|i: int| 0 <= i < BLOCK && !(k <= i < k + 4) && !(j <= i < j + 4) implies #[trigger] enc(v, t)[i] == enc(c, t)[i] by {
        assert(got[i] == x[i]);
        assert(marked(got[i], t));
        assert(got[i] == enc(v, t)[i]);
        assert(x[i] == enc(c, t)[i]);
    }
    assert(bare2(x, t, k, j));
    lemma_far(v, c, t, k, j, j);
}

/// The claim for `Torn`: something of the block did not land.
proof fn lemma_torn(x: Seq<u8>, got: Seq<u8>, t: bool)
    requires
        near(x, got),
        forall|k: int| !bare(got, t, k),
    ensures
        torn(x, t),
{
    if !torn(x, t) {
        let j = choose|j: int| #[trigger] near_at(x, got, j);
        assert forall|i: int| 0 <= i < got.len() && !(j <= i < j + 4) implies marked(#[trigger] got[i], t) by {
            assert(got[i] == x[i]);
        }
        assert(bare(got, t, j));
    }
}

/// A block of the other phase is never within 4 bytes of this one.
proof fn lemma_old(x: Seq<u8>, got: Seq<u8>, t: bool)
    requires
        near(x, got),
        aged(x, t),
    ensures
        forall|k: int| !bare(got, t, k),
{
    let j = choose|j: int| #[trigger] near_at(x, got, j);
    assert forall|k: int| !bare(got, t, k) by {
        if bare(got, t, k) {
            let i = if !(k <= 0 < k + 4) && !(j <= 0 < j + 4) {
                0int
            } else if !(k <= 10 < k + 4) && !(j <= 10 < j + 4) {
                10
            } else {
                20
            };
            assert(marked(got[i], t));
            assert(got[i] == x[i]);
            assert(!marked(x[i], t));
        }
    }
}

// --- code ---

/// Three sums of class `m`, the content's 7-bit bytes at the front of `s`.
fn total_exec(s: &Vec<u8>, m: usize) -> (r: (u64, u64, u64))
    requires
        s@.len() >= BODY,
        forall|i: int| 0 <= i < BODY ==> (#[trigger] s@[i]) < 128,
        m < 4,
    ensures
        r.0 == total(s@.take(BODY as int), 0, m as int, LINES as int),
        r.1 == total(s@.take(BODY as int), 1, m as int, LINES as int),
        r.2 == total(s@.take(BODY as int), 2, m as int, LINES as int),
        r.0 < 0x400_0000_0000,
        r.1 < 0x400_0000_0000,
        r.2 < 0x400_0000_0000,
{
    let ghost z = s@.take(BODY as int);
    let (mut a, mut b, mut c) = (0u64, 0u64, 0u64);
    let mut k: usize = 0;
    proof {
        assert forall|i: int| 0 <= i < BODY implies (#[trigger] z[i]) < 128 by {
            assert(z[i] == s@[i]);
        }
    }
    while k < LINES
        invariant
            k <= LINES,
            m < 4,
            s@.len() >= BODY,
            z == s@.take(BODY as int),
            forall|i: int| 0 <= i < BODY ==> (#[trigger] z[i]) < 128,
            a == total(z, 0, m as int, k as int),
            b == total(z, 1, m as int, k as int),
            c == total(z, 2, m as int, k as int),
        decreases LINES - k,
    {
        let x = s[4 * k + m] as u64;
        let l = k as u64 + 1;
        proof {
            assert(x == z[4 * k + m]);
            lemma_total(z, 0, m as int, k as int);
            lemma_total(z, 1, m as int, k as int);
            lemma_total(z, 2, m as int, k as int);
            lemma_total(z, 1, m as int, k + 1);
            lemma_total(z, 2, m as int, k + 1);
            lemma_pw(k as int, 2);
            assert(l * x <= 127 * 1006) by (nonlinear_arith)
                requires
                    l <= 1006,
                    x <= 127,
            ;
            assert((l * l) * x <= 127 * 1012036) by (nonlinear_arith)
                requires
                    0 <= l * l <= 1012036,
                    x <= 127,
            ;
        }
        a = a + x;
        b = b + l * x;
        c = c + l * l * x;
        k += 1;
    }
    proof {
        lemma_total(z, 0, m as int, LINES as int);
        lemma_total(z, 1, m as int, LINES as int);
        lemma_total(z, 2, m as int, LINES as int);
    }
    (a, b, c)
}

/// The 7-bit bytes of a content.
fn split(c: &[u8]) -> (s: Vec<u8>)
    requires
        c@.len() == TEXT,
    ensures
        s@ == syms(c@),
{
    let mut s: Vec<u8> = Vec::with_capacity(BLOCK);
    let mut q: usize = 0;
    while q < BODY / 8
        invariant
            c@.len() == TEXT,
            q <= BODY / 8,
            s@.len() == 8 * q,
            forall|i: int| 0 <= i < 8 * q ==> #[trigger] s@[i] == sym(c@, i),
        decreases BODY / 8 - q,
    {
        let g = q * 7;
        let ghost s0 = s@;
        let (c0, c1, c2, c3, c4, c5, c6) = (c[g], c[g + 1], c[g + 2], c[g + 3], c[g + 4], c[g + 5], c[g + 6]);
        s.push(c0 & 0x7f);
        s.push(c1 & 0x7f);
        s.push(c2 & 0x7f);
        s.push(c3 & 0x7f);
        s.push(c4 & 0x7f);
        s.push(c5 & 0x7f);
        s.push(c6 & 0x7f);
        s.push((c0 >> 7) | ((c1 >> 7) << 1) | ((c2 >> 7) << 2) | ((c3 >> 7) << 3) | ((c4 >> 7) << 4) | ((c5 >> 7) << 5) | ((c6 >> 7) << 6));
        assert forall|i: int| 0 <= i < 8 * (q + 1) implies #[trigger] s@[i] == sym(c@, i) by {
            if i < 8 * q {
                assert(s@[i] == s0[i]);
            } else {
                assert(i / 8 == q);
                let r = i - 8 * q;
                assert(i % 8 == r);
                assert(r == 0 || r == 1 || r == 2 || r == 3 || r == 4 || r == 5 || r == 6 || r == 7);
            }
        }
        q += 1;
    }
    assert(s@ =~= syms(c@));
    s
}

/// The content of the 7-bit bytes.
fn join(s: &Vec<u8>) -> (c: Vec<u8>)
    requires
        s@.len() == BODY,
    ensures
        c@.len() == TEXT,
        forall|j: int| 0 <= j < TEXT ==> #[trigger] c@[j] == back(s@, j),
{
    let mut c: Vec<u8> = Vec::with_capacity(TEXT);
    let mut j: usize = 0;
    while j < TEXT
        invariant
            s@.len() == BODY,
            j <= TEXT,
            c@.len() == j,
            forall|i: int| 0 <= i < j ==> #[trigger] c@[i] == back(s@, i),
        decreases TEXT - j,
    {
        let (q, r) = (j / 7, j % 7);
        let b = s[q * 8 + r] | (((s[q * 8 + 7] >> (r as u8)) & 1) << 7);
        c.push(b);
        j += 1;
    }
    c
}

/// Appends the six digits of each of the three sums, class after class.
fn push_sums(s: &mut Vec<u8>)
    requires
        old(s)@.len() == BODY,
        forall|i: int| 0 <= i < BODY ==> (#[trigger] old(s)@[i]) < 128,
    ensures
        final(s)@.len() == BLOCK,
        forall|i: int| 0 <= i < BLOCK ==> #[trigger] final(s)@[i] == val(old(s)@, i),
{
    let ghost z = s@;
    let (a0, b0, c0) = total_exec(s, 0);
    let (a1, b1, c1) = total_exec(s, 1);
    let (a2, b2, c2) = total_exec(s, 2);
    let (a3, b3, c3) = total_exec(s, 3);
    assert(s@.take(BODY as int) =~= z);
    push_digits(s, Ghost(z), Ghost(0), a0, a1, a2, a3);
    push_digits(s, Ghost(z), Ghost(1), b0, b1, b2, b3);
    push_digits(s, Ghost(z), Ghost(2), c0, c1, c2, c3);
}

fn push_digits(s: &mut Vec<u8>, Ghost(z): Ghost<Seq<u8>>, Ghost(w): Ghost<int>, a: u64, b: u64, c: u64, d: u64)
    requires
        z.len() == BODY,
        0 <= w < 3,
        old(s)@.len() == BODY + 24 * w,
        forall|i: int| 0 <= i < BODY + 24 * w ==> #[trigger] old(s)@[i] == val(z, i),
        a == total(z, w, 0, LINES as int),
        b == total(z, w, 1, LINES as int),
        c == total(z, w, 2, LINES as int),
        d == total(z, w, 3, LINES as int),
    ensures
        final(s)@.len() == BODY + 24 * (w + 1),
        forall|i: int| 0 <= i < BODY + 24 * (w + 1) ==> #[trigger] final(s)@[i] == val(z, i),
{
    let ghost n = LINES as int;
    let (mut a, mut b, mut c, mut d) = (a, b, c, d);
    let mut e: usize = 0;
    while e < 6
        invariant
            e <= 6,
            z.len() == BODY,
            0 <= w < 3,
            n == LINES,
            s@.len() == BODY + 24 * w + 4 * e,
            forall|i: int| 0 <= i < BODY + 24 * w + 4 * e ==> #[trigger] s@[i] == val(z, i),
            a == shift(total(z, w, 0, n), e as int),
            b == shift(total(z, w, 1, n), e as int),
            c == shift(total(z, w, 2, n), e as int),
            d == shift(total(z, w, 3, n), e as int),
        decreases 6 - e,
    {
        let ghost s0 = s@;
        s.push((a % 128) as u8);
        s.push((b % 128) as u8);
        s.push((c % 128) as u8);
        s.push((d % 128) as u8);
        assert forall|i: int| 0 <= i < BODY + 24 * w + 4 * (e + 1) implies #[trigger] s@[i] == val(z, i) by {
            if i < s0.len() {
                assert(s@[i] == s0[i]);
            } else {
                let m = i - s0.len();
                assert(i == BODY + 24 * w + 4 * e + m);
                assert(i % 4 == m && (i - BODY) / 24 == w && (i - BODY) % 24 / 4 == e);
                assert(m == 0 || m == 1 || m == 2 || m == 3);
            }
        }
        a = a / 128;
        b = b / 128;
        c = c / 128;
        d = d / 128;
        e += 1;
    }
}

/// The block with content `c` in phase `t`.
pub fn encode_block(c: &[u8], t: bool) -> (y: Vec<u8>)
    requires
        c@.len() == TEXT,
    ensures
        y@ == enc(c@, t),
        y@.len() == BLOCK,
{
    let mut s = split(c);
    proof {
        lemma_syms(c@);
    }
    push_sums(&mut s);
    if t {
        let ghost z = s@;
        let mut i: usize = 0;
        while i < BLOCK
            invariant
                i <= BLOCK,
                s@.len() == BLOCK,
                z.len() == BLOCK,
                forall|j: int| 0 <= j < BLOCK ==> #[trigger] z[j] == val(syms(c@), j),
                forall|j: int| 0 <= j < i ==> #[trigger] s@[j] == with(val(syms(c@), j), true),
                forall|j: int| i <= j < BLOCK ==> #[trigger] s@[j] == z[j],
            decreases BLOCK - i,
        {
            proof {
                lemma_val(c@, i as int);
                assert(s@[i as int] == z[i as int]);
            }
            let b = s[i] + 128;
            s.set(i, b);
            i += 1;
        }
    }
    proof {
        reveal(enc);
        assert forall|i: int| 0 <= i < BLOCK implies s@[i] == enc(c@, t)[i] by {
            lemma_val(c@, i);
        }
        assert(s@ =~= enc(c@, t));
    }
    s
}

/// The first sum of class `m`, from its digits.
fn read_sum(got: &[u8], m: usize, Ghost(z): Ghost<Seq<u8>>) -> (r: u64)
    requires
        got@.len() == BLOCK,
        m < 4,
        z.len() == BODY,
        forall|i: int| 0 <= i < BODY ==> (#[trigger] z[i]) < 128,
    ensures
        r < 0x400_0000_0000,
        (forall|i: int| BODY <= i < BLOCK && i % 4 == m ==> #[trigger] got@[i] % 128 == val(z, i)) ==> r == total(z, 0, m as int, LINES as int),
{
    let ghost ok = forall|i: int| BODY <= i < BLOCK && i % 4 == m ==> #[trigger] got@[i] % 128 == val(z, i);
    let ghost x = total(z, 0, m as int, LINES as int);
    proof {
        lemma_total(z, 0, m as int, LINES as int);
        lemma_shift6(x);
    }
    let mut r: u64 = 0;
    let mut e: usize = 6;
    let ghost mut lim: int = 1;
    while e > 0
        invariant
            e <= 6,
            m < 4,
            got@.len() == BLOCK,
            ok == (forall|i: int| BODY <= i < BLOCK && i % 4 == m ==> #[trigger] got@[i] % 128 == val(z, i)),
            x == total(z, 0, m as int, LINES as int),
            ok ==> r == shift(x, e as int),
            r < lim,
            e == 6 ==> lim == 1,
            e == 5 ==> lim == 128,
            e == 4 ==> lim == 16384,
            e == 3 ==> lim == 2097152,
            e == 2 ==> lim == 268435456,
            e == 1 ==> lim == 34359738368,
            e == 0 ==> lim == 0x400_0000_0000,
        decreases e,
    {
        e -= 1;
        let b = got[BODY + 4 * e + m] % 128;
        proof {
            let i = BODY + 4 * e + m;
            assert(i % 4 == m && (i - BODY) / 24 == 0 && (i - BODY) % 24 / 4 == e);
            if ok {
                assert(got@[i as int] % 128 == val(z, i as int));
            }
            lim = lim * 128;
        }
        r = r * 128 + b as u64;
    }
    r
}

/// Where the wrong phases lie: the first and the last, if there are any.
fn stray(got: &[u8], t: bool) -> (r: Option<(usize, usize)>)
    requires
        got@.len() == BLOCK,
    ensures
        r is None ==> forall|i: int| 0 <= i < BLOCK ==> marked(#[trigger] got@[i], t),
        r matches Some((a, b)) ==> {
            &&& a <= b < BLOCK
            &&& !marked(got@[a as int], t)
            &&& !marked(got@[b as int], t)
            &&& forall|i: int| 0 <= i < BLOCK && !(a <= i <= b) ==> marked(#[trigger] got@[i], t)
        },
{
    let mut r: Option<(usize, usize)> = None;
    let mut i: usize = 0;
    while i < BLOCK
        invariant
            i <= BLOCK,
            got@.len() == BLOCK,
            r is None ==> forall|j: int| 0 <= j < i ==> marked(#[trigger] got@[j], t),
            r matches Some((a, b)) ==> {
                &&& a <= b < i
                &&& !marked(got@[a as int], t)
                &&& !marked(got@[b as int], t)
                &&& forall|j: int| 0 <= j < i && !(a <= j <= b) ==> marked(#[trigger] got@[j], t)
            },
        decreases BLOCK - i,
    {
        if (got[i] >= 128) != t {
            r = match r {
                None => Some((i, i)),
                Some((a, _)) => Some((a, i)),
            };
        }
        i += 1;
    }
    r
}

/// The 7-bit bytes read, 0 where the phase is wrong.
fn strip(got: &[u8], t: bool) -> (s: Vec<u8>)
    requires
        got@.len() == BLOCK,
    ensures
        s@.len() == BODY,
        forall|i: int| 0 <= i < BODY ==> #[trigger] s@[i] == (if marked(got@[i], t) { got@[i] % 128 } else { 0 }),
{
    let mut s: Vec<u8> = Vec::with_capacity(BODY);
    let mut i: usize = 0;
    while i < BODY
        invariant
            i <= BODY,
            got@.len() == BLOCK,
            s@.len() == i,
            forall|j: int| 0 <= j < i ==> #[trigger] s@[j] == (if marked(got@[j], t) { got@[j] % 128 } else { 0 }),
        decreases BODY - i,
    {
        let b = got[i];
        s.push(if (b >= 128) == t { b % 128 } else { 0 });
        i += 1;
    }
    s
}

/// What a byte with the right phase says of the content.
proof fn lemma_byte(got: Seq<u8>, c: Seq<u8>, t: bool, i: int)
    requires
        over(got, c, t),
        0 <= i < BLOCK,
        marked(got[i], t),
    ensures
        got[i] % 128 == val(syms(c), i),
{
    reveal(enc);
    lemma_val(c, i);
    assert(got[i] == enc(c, t)[i]);
}

/// `s` with byte `i` missing, and the sum that gives it back.
proof fn lemma_missing(s: Seq<u8>, z: Seq<u8>, i: int)
    requires
        s.len() == BODY,
        z.len() == BODY,
        0 <= i < BODY,
        s[i] == 0,
        forall|j: int| 0 <= j < BODY && j % 4 == i % 4 && j != i ==> #[trigger] s[j] == z[j],
    ensures
        total(z, 0, i % 4, LINES as int) == total(s, 0, i % 4, LINES as int) + z[i],
{
    lemma_diff(s, z, 0, i % 4, LINES as int, i, -1, -2);
}

/// Every byte from `at` on that had a wrong phase is still missing, the others are those of `z`.
spec fn mended(s: Seq<u8>, got: Seq<u8>, z: Seq<u8>, t: bool, at: int) -> bool {
    forall|i: int| 0 <= i < BODY ==> #[trigger] s[i] == (if marked(got[i], t) || i < at { z[i] } else { 0 })
}

/// Gives back the missing bytes among `k .. k + 4`, from the first sums. If the block says anything, that is `c`.
fn mend(got: &[u8], t: bool, k: usize, s: &mut Vec<u8>, Ghost(c): Ghost<Seq<u8>>) -> (r: bool)
    requires
        got@.len() == BLOCK,
        k < BLOCK,
        bare(got@, t, k as int),
        old(s)@.len() == BODY,
        forall|i: int| 0 <= i < BODY ==> #[trigger] old(s)@[i] == (if marked(got@[i], t) { got@[i] % 128 } else { 0 }),
    ensures
        final(s)@.len() == BODY,
        over(got@, c, t) ==> r && final(s)@ == syms(c),
{
    let ghost z = syms(c);
    let ghost ok = over(got@, c, t);
    proof {
        lemma_syms(c);
        if ok {
            assert forall|i: int| 0 <= i < BODY implies #[trigger] s@[i] == (if marked(got@[i], t) || i < k { z[i] } else { 0 }) by {
                if marked(got@[i], t) {
                    lemma_byte(got@, c, t, i);
                }
            }
        }
    }
    let end = if k + 4 < BODY { k + 4 } else { BODY };
    let mut i = k;
    while i < end
        invariant
            k <= i,
            i <= end || end <= k,
            end <= BODY,
            end <= k + 4,
            k + 4 < BODY ==> end == k + 4,
            got@.len() == BLOCK,
            k < BLOCK,
            bare(got@, t, k as int),
            s@.len() == BODY,
            forall|j: int| 0 <= j < BODY ==> (#[trigger] s@[j]) < 128,
            z == syms(c),
            ok == over(got@, c, t),
            ok ==> mended(s@, got@, z, t, i as int),
        decreases end - i,
    {
        if (got[i] >= 128) != t {
            let m = i % 4;
            proof {
                lemma_syms(c);
            }
            let have = total_exec(s, m).0;
            let want = read_sum(got, m, Ghost(z));
            proof {
                assert(s@.take(BODY as int) =~= s@);
                if ok {
                    lemma_mend_one(got@, c, t, k as int, i as int, s@);
                }
            }
            if want < have || want - have >= 128 {
                return false;
            }
            s.set(i, (want - have) as u8);
        }
        i += 1;
    }
    proof {
        if ok {
            assert forall|j: int| 0 <= j < BODY implies s@[j] == z[j] by {
                if j >= end {
                    assert(marked(got@[j], t));
                }
            }
            assert(s@ =~= z);
        }
    }
    true
}

proof fn lemma_mend_one(got: Seq<u8>, c: Seq<u8>, t: bool, k: int, i: int, s: Seq<u8>)
    requires
        over(got, c, t),
        bare(got, t, k),
        k <= i < k + 4,
        0 <= i < BODY,
        !marked(got[i], t),
        s.len() == BODY,
        mended(s, got, syms(c), t, i),
    ensures
        forall|j: int| BODY <= j < BLOCK && j % 4 == i % 4 ==> #[trigger] got[j] % 128 == val(syms(c), j),
        total(syms(c), 0, i % 4, LINES as int) == total(s, 0, i % 4, LINES as int) + syms(c)[i],
{
    assert forall|j: int| BODY <= j < BLOCK && j % 4 == i % 4 implies #[trigger] got[j] % 128 == val(syms(c), j) by {
        assert(marked(got[j], t));
        lemma_byte(got, c, t, j);
    }
    assert forall|j: int| 0 <= j < BODY && j % 4 == i % 4 && j != i implies #[trigger] s[j] == syms(c)[j] by {
        assert(marked(got[j], t));
    }
    lemma_missing(s, syms(c), i);
}

/// Where the phase is right, `got` is `y`.
fn agrees(got: &[u8], y: &Vec<u8>, t: bool) -> (r: bool)
    requires
        got@.len() == BLOCK,
        y@.len() == BLOCK,
    ensures
        r == (forall|i: int| 0 <= i < BLOCK ==> #[trigger] got@[i] == y@[i] || !marked(got@[i], t)),
{
    let mut i: usize = 0;
    while i < BLOCK
        invariant
            i <= BLOCK,
            got@.len() == BLOCK,
            y@.len() == BLOCK,
            forall|j: int| 0 <= j < i ==> #[trigger] got@[j] == y@[j] || !marked(got@[j], t),
        decreases BLOCK - i,
    {
        if got[i] != y[i] && (got[i] >= 128) == t {
            assert(!(got@[i as int] == y@[i as int] || !marked(got@[i as int], t)));
            return false;
        }
        i += 1;
    }
    true
}

/// `decode`, with what it says of the bytes read alone.
fn look(got: &[u8], t: bool) -> (r: Read)
    requires
        got@.len() == BLOCK,
    ensures
        r matches Read::Whole(v) ==> says(got@, v@, t),
        r is Torn ==> forall|k: int| !bare(got@, t, k),
        r is Damaged ==> (exists|k: int| bare(got@, t, k)) && forall|c: Seq<u8>| c.len() == TEXT ==> !over(got@, c, t),
{
    let k = match stray(got, t) {
        None => 0,
        Some((a, b)) => {
            if b - a >= 4 {
                assert forall|k: int| !bare(got@, t, k) by {
                    if bare(got@, t, k) {
                        assert(marked(got@[a as int], t) || marked(got@[b as int], t));
                    }
                }
                return Read::Torn;
            }
            a
        },
    };
    assert(bare(got@, t, k as int));
    let ghost some = exists|c: Seq<u8>| c.len() == TEXT && over(got@, c, t);
    let ghost c0 = choose|c: Seq<u8>| c.len() == TEXT && over(got@, c, t);
    let mut s = strip(got, t);
    if !mend(got, t, k, &mut s, Ghost(c0)) {
        return Read::Damaged;
    }
    let c = join(&s);
    proof {
        if some {
            assert forall|j: int| 0 <= j < TEXT implies c@[j] == c0[j] by {
                lemma_back(c0, j);
            }
            assert(c@ =~= c0);
        }
    }
    let y = encode_block(c.as_slice(), t);
    if !agrees(got, &y, t) {
        return Read::Damaged;
    }
    Read::Whole(c)
}

/// What the bytes read say. If `x` is what a crash left of content `c` written in phase `t`, and `got` is `x` but for damage: `Whole` is `c`, `Torn` only what did
/// not land whole, `Damaged` only damage. A block wholly of the other phase is always `Torn`.
pub fn decode(got: &[u8], t: bool) -> (r: Read)
    requires
        got@.len() == BLOCK,
    ensures
        r matches Read::Whole(v) ==> says(got@, v@, t),
        r is Torn ==> torn(got@, t),
        r is Damaged ==> forall|c: Seq<u8>| c.len() == TEXT ==> !over(got@, c, t),
        forall|x: Seq<u8>, c: Seq<u8>| #[trigger]
            near(x, got@) && c.len() == TEXT && #[trigger] over(x, c, t) ==> {
                &&& r matches Read::Whole(v) ==> v@ == c && shown(x, c, t)
                &&& r is Torn ==> torn(x, t)
                &&& x == enc(c, t) ==> !(r is Torn)
                &&& r is Damaged ==> got@ != x
            },
        forall|x: Seq<u8>| #[trigger] near(x, got@) && #[trigger] aged(x, t) ==> r is Torn,
{
    let r = look(got, t);
    proof {
        assert forall|x: Seq<u8>, c: Seq<u8>| #[trigger] near(x, got@) && c.len() == TEXT && #[trigger] over(x, c, t) implies {
            &&& r matches Read::Whole(v) ==> v@ == c && shown(x, c, t)
            &&& r is Torn ==> torn(x, t)
            &&& x == enc(c, t) ==> !(r is Torn)
            &&& r is Damaged ==> got@ != x
        } by {
            if let Read::Whole(v) = r {
                lemma_whole(x, got@, v@, c, t);
            }
            if r is Torn {
                lemma_torn(x, got@, t);
            }
            lemma_clear(c, t);
        }
        assert forall|x: Seq<u8>| #[trigger] near(x, got@) && #[trigger] aged(x, t) implies r is Torn by {
            lemma_old(x, got@, t);
        }
        if r is Torn {
            assert(near_at(got@, got@, 0));
            lemma_torn(got@, got@, t);
        }
    }
    r
}

} // verus!
