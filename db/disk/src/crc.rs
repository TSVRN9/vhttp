//! CRC-32C (Castagnoli, reflected; iSCSI's), eight bytes at a time by eight tables (Intel's "slicing by 8"), and what it is good for: `lemma_burst`, two sealed strings
//! of one length that differ only within 4 consecutive bytes are equal. That is a theorem about the code, not an
//! assumption that checksums do not collide.
use vstd::prelude::*;

verus! {

pub const POLY: u32 = 0x82F63B78;

/// One bit through the register.
pub open spec fn bit(x: u32) -> u32 {
    if x & 1 == 1 {
        (x >> 1) ^ POLY
    } else {
        x >> 1
    }
}

/// Eight bits.
pub open spec fn eight(x: u32) -> u32 {
    bit(bit(bit(bit(bit(bit(bit(bit(x))))))))
}

/// One byte of input.
pub open spec fn step(s: u32, b: u8) -> u32 {
    eight(s ^ (b as u32))
}

/// The register after the bytes of `d`.
pub open spec fn run(s: u32, d: Seq<u8>) -> u32
    decreases d.len(),
{
    if d.len() == 0 {
        s
    } else {
        step(run(s, d.drop_last()), d.last())
    }
}

/// CRC-32C of `d`.
pub open spec fn crc32c(d: Seq<u8>) -> u32 {
    !run(0xffff_ffff, d)
}

/// `w` as four bytes, low byte first.
pub open spec fn le32(w: u32) -> Seq<u8> {
    seq![w as u8, (w >> 8) as u8, (w >> 16) as u8, (w >> 24) as u8]
}

/// `d` followed by its checksum.
pub open spec fn seal(d: Seq<u8>) -> Seq<u8> {
    d + le32(crc32c(d))
}

pub open spec fn is_sealed(x: Seq<u8>) -> bool {
    x.len() >= 4 && x == seal(x.take(x.len() - 4))
}

// --- register algebra ---

proof fn lemma_bit_inj(a: u32, b: u32)
    requires
        bit(a) == bit(b),
    ensures
        a == b,
{
    assert(a == b) by (bit_vector)
        requires
            (if a & 1 == 1 { (a >> 1) ^ 0x82F63B78u32 } else { a >> 1 }) == (if b & 1 == 1 {
                (b >> 1) ^ 0x82F63B78u32
            } else {
                b >> 1
            }),
    ;
}

proof fn lemma_eight_inj(a: u32, b: u32)
    requires
        eight(a) == eight(b),
    ensures
        a == b,
{
    let a1 = bit(a); let a2 = bit(a1); let a3 = bit(a2); let a4 = bit(a3); let a5 = bit(a4); let a6 = bit(a5); let a7 = bit(a6);
    let b1 = bit(b); let b2 = bit(b1); let b3 = bit(b2); let b4 = bit(b3); let b5 = bit(b4); let b6 = bit(b5); let b7 = bit(b6);
    lemma_bit_inj(a7, b7);
    lemma_bit_inj(a6, b6);
    lemma_bit_inj(a5, b5);
    lemma_bit_inj(a4, b4);
    lemma_bit_inj(a3, b3);
    lemma_bit_inj(a2, b2);
    lemma_bit_inj(a1, b1);
    lemma_bit_inj(a, b);
}

/// High bits pass through one bit step shifted.
proof fn lemma_bit_high(x: u32, y: u32)
    requires
        y & 1 == 0,
    ensures
        bit(x ^ y) == bit(x) ^ (y >> 1),
{
    assert((if (x ^ y) & 1 == 1 { ((x ^ y) >> 1) ^ 0x82F63B78u32 } else { (x ^ y) >> 1 }) == (if x & 1 == 1 {
        (x >> 1) ^ 0x82F63B78u32
    } else {
        x >> 1
    }) ^ (y >> 1)) by (bit_vector)
        requires
            y & 1 == 0,
    ;
}

/// Bits above the low byte pass through a byte step shifted.
proof fn lemma_eight_high(x: u32, y: u32)
    requires
        y & 0xff == 0,
    ensures
        eight(x ^ y) == eight(x) ^ (y >> 8),
{
    let y1 = y >> 1; let y2 = y1 >> 1; let y3 = y2 >> 1; let y4 = y3 >> 1;
    let y5 = y4 >> 1; let y6 = y5 >> 1; let y7 = y6 >> 1;
    assert(y & 1 == 0 && (y >> 1) & 1 == 0 && (y >> 1 >> 1) & 1 == 0 && (y >> 1 >> 1 >> 1) & 1 == 0
        && (y >> 1 >> 1 >> 1 >> 1) & 1 == 0 && (y >> 1 >> 1 >> 1 >> 1 >> 1) & 1 == 0
        && (y >> 1 >> 1 >> 1 >> 1 >> 1 >> 1) & 1 == 0 && (y >> 1 >> 1 >> 1 >> 1 >> 1 >> 1 >> 1) & 1 == 0
        && (y >> 1 >> 1 >> 1 >> 1 >> 1 >> 1 >> 1 >> 1) == y >> 8) by (bit_vector)
        requires
            y & 0xff == 0,
    ;
    let x1 = bit(x); let x2 = bit(x1); let x3 = bit(x2); let x4 = bit(x3);
    let x5 = bit(x4); let x6 = bit(x5); let x7 = bit(x6);
    lemma_bit_high(x, y);
    lemma_bit_high(x1, y1);
    lemma_bit_high(x2, y2);
    lemma_bit_high(x3, y3);
    lemma_bit_high(x4, y4);
    lemma_bit_high(x5, y5);
    lemma_bit_high(x6, y6);
    lemma_bit_high(x7, y7);
}

/// Four bytes as the word they make.
spec fn word(a: u8, b: u8, c: u8, d: u8) -> u32 {
    (a as u32) ^ ((b as u32) << 8) ^ ((c as u32) << 16) ^ ((d as u32) << 24)
}

spec fn step4(s: u32, a: u8, b: u8, c: u8, d: u8) -> u32 {
    step(step(step(step(s, a), b), c), d)
}

/// Four byte steps are one injective function of the register xored with the word.
proof fn lemma_step4(s: u32, a: u8, b: u8, c: u8, d: u8)
    ensures
        step4(s, a, b, c, d) == eight(eight(eight(eight(s ^ word(a, b, c, d))))),
{
    let (b1, c1, d1) = (b as u32, c as u32, d as u32);
    let x = s ^ (a as u32);
    let xb = x ^ (b1 << 8);
    let xc = xb ^ (c1 << 16);
    assert((b1 << 8) & 0xff == 0 && (b1 << 8) >> 8 == b1) by (bit_vector)
        requires
            b1 < 256,
    ;
    assert((c1 << 16) & 0xff == 0 && (c1 << 16) >> 8 == c1 << 8 && (c1 << 8) & 0xff == 0 && (c1 << 8) >> 8 == c1)
        by (bit_vector)
        requires
            c1 < 256,
    ;
    assert((d1 << 24) & 0xff == 0 && (d1 << 24) >> 8 == d1 << 16 && (d1 << 16) & 0xff == 0 && (d1 << 16) >> 8 == d1
        << 8 && (d1 << 8) & 0xff == 0 && (d1 << 8) >> 8 == d1) by (bit_vector)
        requires
            d1 < 256,
    ;
    lemma_eight_high(x, b1 << 8);
    lemma_eight_high(xb, c1 << 16);
    lemma_eight_high(eight(xb), c1 << 8);
    lemma_eight_high(xc, d1 << 24);
    lemma_eight_high(eight(xc), d1 << 16);
    lemma_eight_high(eight(eight(xc)), d1 << 8);
    let a1 = a as u32;
    assert(s ^ (a1 ^ (b1 << 8) ^ (c1 << 16) ^ (d1 << 24)) == s ^ a1 ^ (b1 << 8) ^ (c1 << 16) ^ (d1 << 24)) by (bit_vector);
}

proof fn lemma_step4_inj(s: u32, a: u8, b: u8, c: u8, d: u8, a2: u8, b2: u8, c2: u8, d2: u8)
    requires
        step4(s, a, b, c, d) == step4(s, a2, b2, c2, d2),
    ensures
        a == a2,
        b == b2,
        c == c2,
        d == d2,
{
    lemma_step4(s, a, b, c, d);
    lemma_step4(s, a2, b2, c2, d2);
    let x = s ^ word(a, b, c, d);
    let y = s ^ word(a2, b2, c2, d2);
    lemma_eight_inj(eight(eight(eight(x))), eight(eight(eight(y))));
    lemma_eight_inj(eight(eight(x)), eight(eight(y)));
    lemma_eight_inj(eight(x), eight(y));
    lemma_eight_inj(x, y);
    assert(a == a2 && b == b2 && c == c2 && d == d2) by (bit_vector)
        requires
            s ^ ((a as u32) ^ ((b as u32) << 8) ^ ((c as u32) << 16) ^ ((d as u32) << 24)) == s ^ ((a2 as u32) ^ ((
            b2 as u32) << 8) ^ ((c2 as u32) << 16) ^ ((d2 as u32) << 24)),
    ;
}

proof fn lemma_step_inj(s: u32, t: u32, b: u8)
    requires
        step(s, b) == step(t, b),
    ensures
        s == t,
{
    lemma_eight_inj(s ^ (b as u32), t ^ (b as u32));
    let w = b as u32;
    assert(s == t) by (bit_vector)
        requires
            s ^ w == t ^ w,
    ;
}

/// `run` over the first `n + 1` bytes from `run` over the first `n`.
proof fn lemma_run_take(s: u32, d: Seq<u8>, n: int)
    requires
        0 <= n < d.len(),
    ensures
        run(s, d.take(n + 1)) == step(run(s, d.take(n)), d[n]),
{
    assert(d.take(n + 1).drop_last() =~= d.take(n));
}

proof fn lemma_run_take4(s: u32, d: Seq<u8>, n: int)
    requires
        0 <= n,
        n + 4 <= d.len(),
    ensures
        run(s, d.take(n + 4)) == step4(run(s, d.take(n)), d[n], d[n + 1], d[n + 2], d[n + 3]),
{
    lemma_run_take(s, d, n);
    lemma_run_take(s, d, n + 1);
    lemma_run_take(s, d, n + 2);
    lemma_run_take(s, d, n + 3);
}

/// Equal registers after a common suffix were equal before it.
proof fn lemma_run_back(s: u32, x: Seq<u8>, y: Seq<u8>, n: int)
    requires
        x.len() == y.len(),
        0 <= n <= x.len(),
        run(s, x) == run(s, y),
        forall|i: int| n <= i < x.len() ==> x[i] == y[i],
    ensures
        run(s, x.take(n)) == run(s, y.take(n)),
    decreases x.len() - n,
{
    if n == x.len() {
        assert(x.take(n) =~= x);
        assert(y.take(n) =~= y);
    } else {
        lemma_run_back(s, x, y, n + 1);
        lemma_run_take(s, x, n);
        lemma_run_take(s, y, n);
        lemma_step_inj(run(s, x.take(n)), run(s, y.take(n)), x[n]);
    }
}

/// The register after any sealed string is one constant.
proof fn lemma_residue(d: Seq<u8>)
    ensures
        run(0xffff_ffff, seal(d)) == eight(eight(eight(eight(0xffff_ffff)))),
{
    let s = run(0xffff_ffff, d);
    let w = !s;
    let x = seal(d);
    let n = d.len() as int;
    assert(x.take(n) =~= d);
    assert(x.take(n + 4) =~= x);
    lemma_run_take4(0xffff_ffff, x, n);
    assert(x[n] == w as u8 && x[n + 1] == (w >> 8) as u8 && x[n + 2] == (w >> 16) as u8 && x[n + 3] == (w >> 24) as u8);
    lemma_step4(s, x[n], x[n + 1], x[n + 2], x[n + 3]);
    assert(s ^ (((w as u8) as u32) ^ ((((w >> 8) as u8) as u32) << 8) ^ ((((w >> 16) as u8) as u32) << 16) ^ ((((w
        >> 24) as u8) as u32) << 24)) == 0xffff_ffff) by (bit_vector)
        requires
            w == !s,
    ;
}

/// Damage confined to 4 consecutive bytes, checksum included, is always noticed.
pub proof fn lemma_burst(x: Seq<u8>, y: Seq<u8>, k: int)
    requires
        is_sealed(x),
        is_sealed(y),
        x.len() == y.len(),
        0 <= k,
        forall|i: int| 0 <= i < x.len() && !(k <= i < k + 4) ==> #[trigger] y[i] == x[i],
    ensures
        x == y,
{
    let s = 0xffff_ffffu32;
    lemma_residue(x.take(x.len() - 4));
    lemma_residue(y.take(y.len() - 4));
    let n = if k <= x.len() - 4 { k } else { x.len() - 4 };
    lemma_run_back(s, x, y, n + 4);
    assert(x.take(n) =~= y.take(n));
    lemma_run_take4(s, x, n);
    lemma_run_take4(s, y, n);
    lemma_step4_inj(run(s, x.take(n)), x[n], x[n + 1], x[n + 2], x[n + 3], y[n], y[n + 1], y[n + 2], y[n + 3]);
    assert forall|i: int| 0 <= i < x.len() implies x[i] == y[i] by {
        if i == n || i == n + 1 || i == n + 2 || i == n + 3 {
        }
    }
    assert(x =~= y);
}

pub proof fn lemma_seal_is_sealed(d: Seq<u8>)
    ensures
        is_sealed(seal(d)),
        seal(d).len() == d.len() + 4,
        seal(d).take(d.len() as int) == d,
{
    assert(seal(d).take(d.len() as int) =~= d);
}

// --- a checksum that knows its place ---

/// `b` as eight bytes, low byte first.
pub open spec fn num8(b: int) -> Seq<u8> {
    le32((b % 0x1_0000_0000) as u32) + le32((b / 0x1_0000_0000) as u32)
}

/// `d` for place `b`: followed by the checksum of the number `b` and `d`. The number itself is not stored.
pub open spec fn stamp(b: int, d: Seq<u8>) -> Seq<u8> {
    d + le32(crc32c(num8(b) + d))
}

/// The checksum in `x` is right for place `b`.
pub open spec fn is_stamped(b: int, x: Seq<u8>) -> bool {
    x.len() >= 4 && is_sealed(num8(b) + x)
}

pub proof fn lemma_stamp(b: int, d: Seq<u8>)
    ensures
        is_stamped(b, stamp(b, d)),
        stamp(b, d).len() == d.len() + 4,
        stamp(b, d).take(d.len() as int) == d,
{
    let t = num8(b) + d;
    assert(num8(b) + stamp(b, d) =~= seal(t));
    lemma_seal_is_sealed(t);
    assert(stamp(b, d).take(d.len() as int) =~= d);
}

/// What is stamped is the stamp of its contents.
pub proof fn lemma_stamped(b: int, x: Seq<u8>)
    requires
        is_stamped(b, x),
    ensures
        x == stamp(b, x.take(x.len() - 4)),
{
    let y = num8(b) + x;
    let d = x.take(x.len() - 4);
    assert(y.take(y.len() - 4) =~= num8(b) + d);
    assert(y.skip(8) =~= x);
    assert(seal(num8(b) + d).skip(8) =~= stamp(b, d));
}

/// `lemma_burst` for one place.
pub proof fn lemma_stamp_burst(b: int, x: Seq<u8>, y: Seq<u8>, k: int)
    requires
        is_stamped(b, x),
        is_stamped(b, y),
        x.len() == y.len(),
        0 <= k,
        forall|i: int| 0 <= i < x.len() && !(k <= i < k + 4) ==> #[trigger] y[i] == x[i],
    ensures
        x == y,
{
    let (p, q) = (num8(b) + x, num8(b) + y);
    lemma_burst(p, q, k + 8);
    assert(p.skip(8) =~= x);
    assert(q.skip(8) =~= y);
}

/// The number under the checksum of a block that is number `b` where it lies, in version `v`: `b` in the first 4 bytes, `v` in the last.
pub open spec fn tag(v: int, b: int) -> int {
    b + v * 0x1_0000_0000
}

pub fn tag_of(v: u32, b: u64) -> (t: u64)
    requires
        b <= u32::MAX,
    ensures
        t == tag(v as int, b as int),
{
    b + v as u64 * 0x1_0000_0000
}

/// A block right for one version is refused for every other: they differ in 4 bytes side by side.
pub proof fn lemma_aged(b: int, v: int, w: int, x: Seq<u8>)
    requires
        is_stamped(tag(v, b), x),
        v != w,
        0 <= b <= u32::MAX,
        0 <= v <= u32::MAX,
        0 <= w <= u32::MAX,
    ensures
        !is_stamped(tag(w, b), x),
{
    if is_stamped(tag(w, b), x) {
        let (p, q) = (num8(tag(v, b)) + x, num8(tag(w, b)) + x);
        assert(tag(v, b) % 0x1_0000_0000 == b && tag(v, b) / 0x1_0000_0000 == v);
        assert(tag(w, b) % 0x1_0000_0000 == b && tag(w, b) / 0x1_0000_0000 == w);
        lemma_burst(p, q, 4);
        assert(p.subrange(4, 8) =~= le32(v as u32));
        assert(q.subrange(4, 8) =~= le32(w as u32));
        lemma_le32_inj(v as u32, w as u32);
    }
}

/// The number whose 4 bytes are `x`.
pub open spec fn num4(x: Seq<u8>) -> u32 {
    choose|w: u32| le32(w) == x
}

pub proof fn lemma_num4(w: u32)
    ensures
        num4(le32(w)) == w,
{
    lemma_le32_inj(num4(le32(w)), w);
}

/// What is right for one place is wrong for every other.
pub proof fn lemma_place(b: int, c: int, x: Seq<u8>)
    requires
        is_stamped(b, x),
        is_stamped(c, x),
        0 <= b <= u32::MAX,
        0 <= c <= u32::MAX,
    ensures
        b == c,
{
    let (p, q) = (num8(b) + x, num8(c) + x);
    lemma_burst(p, q, 0);
    assert(p.take(4) =~= le32(b as u32));
    assert(q.take(4) =~= le32(c as u32));
    lemma_le32_inj(b as u32, c as u32);
}

/// The register after two strings.
proof fn lemma_run_add(s: u32, a: Seq<u8>, b: Seq<u8>)
    ensures
        run(s, a + b) == run(run(s, a), b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_run_add(s, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

// --- eight bytes at a time ---

/// `n` byte steps with no input.
pub open spec fn turns(n: nat, x: u32) -> u32
    decreases n,
{
    if n == 0 {
        x
    } else {
        eight(turns((n - 1) as nat, x))
    }
}

proof fn lemma_bit_xor(a: u32, b: u32)
    ensures
        bit(a ^ b) == bit(a) ^ bit(b),
{
    assert((if (a ^ b) & 1 == 1 { ((a ^ b) >> 1) ^ 0x82F63B78u32 } else { (a ^ b) >> 1 }) == (if a & 1 == 1 {
        (a >> 1) ^ 0x82F63B78u32
    } else {
        a >> 1
    }) ^ (if b & 1 == 1 { (b >> 1) ^ 0x82F63B78u32 } else { b >> 1 })) by (bit_vector);
}

proof fn lemma_eight_xor(a: u32, b: u32)
    ensures
        eight(a ^ b) == eight(a) ^ eight(b),
{
    let a1 = bit(a); let a2 = bit(a1); let a3 = bit(a2); let a4 = bit(a3); let a5 = bit(a4); let a6 = bit(a5); let a7 = bit(a6);
    let b1 = bit(b); let b2 = bit(b1); let b3 = bit(b2); let b4 = bit(b3); let b5 = bit(b4); let b6 = bit(b5); let b7 = bit(b6);
    lemma_bit_xor(a, b);
    lemma_bit_xor(a1, b1);
    lemma_bit_xor(a2, b2);
    lemma_bit_xor(a3, b3);
    lemma_bit_xor(a4, b4);
    lemma_bit_xor(a5, b5);
    lemma_bit_xor(a6, b6);
    lemma_bit_xor(a7, b7);
}

proof fn lemma_turns_xor(n: nat, a: u32, b: u32)
    ensures
        turns(n, a ^ b) == turns(n, a) ^ turns(n, b),
    decreases n,
{
    if n > 0 {
        lemma_turns_xor((n - 1) as nat, a, b);
        lemma_eight_xor(turns((n - 1) as nat, a), turns((n - 1) as nat, b));
    }
}

proof fn lemma_turns_add(n: nat, m: nat, x: u32)
    ensures
        turns(n + m, x) == turns(n, turns(m, x)),
    decreases n,
{
    if n > 0 {
        lemma_turns_add((n - 1) as nat, m, x);
        assert(turns(n + m, x) == eight(turns((n - 1) as nat + m, x)));
    }
}

/// A step only moves down what is above the low byte.
proof fn lemma_turns_down(n: nat, y: u32)
    requires
        y < 0x100_0000,
    ensures
        turns(n + 1, y << 8) == turns(n, y),
{
    assert((y << 8) & 0xff == 0 && (y << 8) >> 8 == y && 0u32 ^ (y << 8) == y << 8 && 0u32 ^ y == y) by (bit_vector)
        requires
            y < 0x100_0000,
    ;
    assert(bit(0) == 0) by {
        assert(0u32 & 1 == 0 && 0u32 >> 1 == 0) by (bit_vector);
    }
    lemma_eight_high(0, y << 8);
    lemma_turns_add(n, 1, y << 8);
    reveal_with_fuel(turns, 2);
}

/// What `n + 4` steps make of a word, from what they make of each byte.
proof fn lemma_slice(n: nat, x: u32)
    ensures
        turns(n + 4, x) == turns(n + 4, x & 0xff) ^ turns(n + 3, (x >> 8) & 0xff) ^ turns(n + 2, (x >> 16) & 0xff) ^ turns(n + 1, x >> 24),
{
    let (a, b, c, d) = (x & 0xff, (x >> 8) & 0xff, (x >> 16) & 0xff, x >> 24);
    let (b1, c1, d1) = (b << 8, (c << 8) << 8, ((d << 8) << 8) << 8);
    assert(x == a ^ b1 ^ c1 ^ d1 && b < 256 && c < 256 && d < 256 && c << 8 < 0x100_0000 && d << 8 < 0x100_0000 && (d << 8) << 8 < 0x100_0000)
        by (bit_vector)
        requires
            a == x & 0xff,
            b == (x >> 8) & 0xff,
            c == (x >> 16) & 0xff,
            d == x >> 24,
            b1 == b << 8,
            c1 == (c << 8) << 8,
            d1 == ((d << 8) << 8) << 8,
    ;
    lemma_turns_xor(n + 4, a ^ b1 ^ c1, d1);
    lemma_turns_xor(n + 4, a ^ b1, c1);
    lemma_turns_xor(n + 4, a, b1);
    lemma_turns_down(n + 3, b);
    lemma_turns_down(n + 3, c << 8);
    lemma_turns_down(n + 2, c);
    lemma_turns_down(n + 3, (d << 8) << 8);
    lemma_turns_down(n + 2, d << 8);
    lemma_turns_down(n + 1, d);
}

/// Eight bytes of input.
proof fn lemma_eight_bytes(s: u32, a: u8, b: u8, c: u8, d: u8, e: u8, f: u8, g: u8, h: u8)
    ensures
        step4(step4(s, a, b, c, d), e, f, g, h) == turns(8, s ^ word(a, b, c, d)) ^ turns(4, word(e, f, g, h)),
{
    let x = s ^ word(a, b, c, d);
    let y = word(e, f, g, h);
    reveal_with_fuel(turns, 5);
    lemma_step4(s, a, b, c, d);
    lemma_step4(step4(s, a, b, c, d), e, f, g, h);
    lemma_turns_xor(4, turns(4, x), y);
    lemma_turns_add(4, 4, x);
}

// --- code ---

/// Eight tables of 256: in table `k`, what `k + 1` steps make of each byte.
pub struct Crc {
    table: Vec<u32>,
}

impl Crc {
    pub closed spec fn inv(&self) -> bool {
        &&& self.table@.len() == 2048
        &&& forall|k: int, i: int| 0 <= k < 8 && 0 <= i < 256 ==> self.at(k, i) == turns((k + 1) as nat, i as u32)
    }

    spec fn at(&self, k: int, i: int) -> u32 {
        self.table@[k * 256 + i]
    }

    pub fn new() -> (r: Crc)
        ensures
            r.inv(),
    {
        let mut table: Vec<u32> = Vec::with_capacity(2048);
        let mut n: u32 = 0;
        while n < 2048
            invariant
                n <= 2048,
                table@.len() == n,
                forall|j: int| 0 <= j < n ==> #[trigger] table@[j] == turns((j / 256 + 1) as nat, (j % 256) as u32),
            decreases 2048 - n,
        {
            let x = if n < 256 {
                n
            } else {
                table[(n - 256) as usize]
            };
            proof {
                reveal_with_fuel(turns, 2);
                if n >= 256 {
                    assert((n - 256) / 256 + 1 == n as int / 256 && (n - 256) % 256 == n as int % 256);
                }
            }
            table.push(eight_exec(x));
            n += 1;
        }
        let r = Crc { table };
        assert forall|k: int, i: int| 0 <= k < 8 && 0 <= i < 256 implies r.at(k, i) == turns((k + 1) as nat, i as u32) by {
            let j = k * 256 + i;
            assert(j / 256 == k && j % 256 == i);
            assert(table@[j] == turns((j / 256 + 1) as nat, (j % 256) as u32));
        }
        r
    }

    /// `k + 4` steps of a word.
    fn slice(&self, k: usize, x: u32) -> (r: u32)
        requires
            self.inv(),
            k == 0 || k == 4,
        ensures
            r == turns((k + 4) as nat, x),
    {
        proof {
            lemma_slice(k as nat, x);
            assert(x & 0xff < 256 && (x >> 8) & 0xff < 256 && (x >> 16) & 0xff < 256 && x >> 24 < 256) by (bit_vector);
            assert(self.at(k + 3, (x & 0xff) as int) == turns((k + 4) as nat, x & 0xff));
            assert(self.at(k + 2, ((x >> 8) & 0xff) as int) == turns((k + 3) as nat, (x >> 8) & 0xff));
            assert(self.at(k + 1, ((x >> 16) & 0xff) as int) == turns((k + 2) as nat, (x >> 16) & 0xff));
            assert(self.at(k as int, (x >> 24) as int) == turns((k + 1) as nat, x >> 24));
        }
        let t = &self.table;
        t[(k + 3) * 256 + (x & 0xff) as usize] ^ t[(k + 2) * 256 + ((x >> 8) & 0xff) as usize] ^ t[(k + 1) * 256 + ((x >> 16) & 0xff) as usize]
            ^ t[k * 256 + (x >> 24) as usize]
    }

    fn step(&self, s: u32, b: u8) -> (r: u32)
        requires
            self.inv(),
        ensures
            r == step(s, b),
    {
        let x = s ^ (b as u32);
        proof {
            let lo = x & 0xff;
            let hi = x & 0xffff_ff00;
            assert(lo < 256 && hi & 0xff == 0 && lo ^ hi == x && hi >> 8 == x >> 8) by (bit_vector)
                requires
                    lo == x & 0xff,
                    hi == x & 0xffff_ff00,
            ;
            lemma_eight_high(lo, hi);
            reveal_with_fuel(turns, 2);
            assert(self.at(0, lo as int) == eight(lo));
        }
        self.table[(x & 0xff) as usize] ^ (x >> 8)
    }

    /// The register after the first `n` bytes of `d`.
    fn run(&self, s0: u32, d: &[u8], n: usize) -> (r: u32)
        requires
            self.inv(),
            n <= d@.len(),
        ensures
            r == run(s0, d@.take(n as int)),
    {
        let mut s: u32 = s0;
        let mut i: usize = 0;
        assert(d@.take(0).len() == 0);
        while n - i >= 8
            invariant
                self.inv(),
                i <= n <= d@.len(),
                s == run(s0, d@.take(i as int)),
            decreases n - i,
        {
            proof {
                lemma_run_take4(s0, d@, i as int);
                lemma_run_take4(s0, d@, i + 4);
                lemma_eight_bytes(s, d@[i as int], d@[i + 1], d@[i + 2], d@[i + 3], d@[i + 4], d@[i + 5], d@[i + 6], d@[i + 7]);
            }
            let x = s ^ ((d[i] as u32) ^ ((d[i + 1] as u32) << 8) ^ ((d[i + 2] as u32) << 16) ^ ((d[i + 3] as u32) << 24));
            let y = (d[i + 4] as u32) ^ ((d[i + 5] as u32) << 8) ^ ((d[i + 6] as u32) << 16) ^ ((d[i + 7] as u32) << 24);
            s = self.slice(4, x) ^ self.slice(0, y);
            i += 8;
        }
        while i < n
            invariant
                self.inv(),
                i <= n <= d@.len(),
                s == run(s0, d@.take(i as int)),
            decreases n - i,
        {
            proof {
                lemma_run_take(s0, d@, i as int);
            }
            s = self.step(s, d[i]);
            i += 1;
        }
        s
    }

    /// CRC-32C of the first `n` bytes of `d`.
    pub fn crc32c(&self, d: &[u8], n: usize) -> (r: u32)
        requires
            self.inv(),
            n <= d@.len(),
        ensures
            r == crc32c(d@.take(n as int)),
    {
        !self.run(0xffff_ffff, d, n)
    }

    /// CRC-32C of the number `b` and the first `n` bytes of `d`.
    fn crc_at(&self, b: u64, d: &[u8], n: usize) -> (r: u32)
        requires
            self.inv(),
            n <= d@.len(),
        ensures
            r == crc32c(num8(b as int) + d@.take(n as int)),
    {
        let mut h: Vec<u8> = Vec::with_capacity(8);
        push_le32(&mut h, (b % 0x1_0000_0000) as u32);
        push_le32(&mut h, (b / 0x1_0000_0000) as u32);
        proof {
            assert(h@ =~= num8(b as int));
            assert(h@.take(8) =~= h@);
            lemma_run_add(0xffff_ffff, h@, d@.take(n as int));
        }
        let s = self.run(0xffff_ffff, h.as_slice(), 8);
        !self.run(s, d, n)
    }

    /// Appends the checksum for place `b`.
    pub fn stamp(&self, b: u64, d: &mut Vec<u8>)
        requires
            self.inv(),
        ensures
            final(d)@ == stamp(b as int, old(d)@),
    {
        let c = self.crc_at(b, d.as_slice(), d.len());
        assert(d@.take(d@.len() as int) =~= d@);
        push_le32(d, c);
    }

    /// Whether the first `n` bytes of `x` are right for place `b`.
    pub fn check_at(&self, b: u64, x: &[u8], n: usize) -> (r: bool)
        requires
            self.inv(),
            4 <= n <= x@.len(),
        ensures
            r == is_stamped(b as int, x@.take(n as int)),
    {
        let c = self.crc_at(b, x, n - 4);
        let r = x[n - 4] == c as u8 && x[n - 3] == (c >> 8) as u8 && x[n - 2] == (c >> 16) as u8 && x[n - 1] == (c
            >> 24) as u8;
        proof {
            let h = num8(b as int);
            let y = h + x@.take(n as int);
            let d = x@.take(n - 4);
            assert(y.take(y.len() - 4) =~= h + d);
            let z = seal(h + d);
            assert(z =~= h + d + le32(c));
            if r {
                assert(y =~= z);
            } else {
                assert(le32(c)[0] == c as u8 && le32(c)[1] == (c >> 8) as u8 && le32(c)[2] == (c >> 16) as u8 && le32(c)[3] == (c >> 24) as u8);
                assert(z[n + 4] == le32(c)[0] && z[n + 5] == le32(c)[1] && z[n + 6] == le32(c)[2] && z[n + 7] == le32(c)[3]);
                assert(y[n + 4] == x@[n - 4] && y[n + 5] == x@[n - 3] && y[n + 6] == x@[n - 2] && y[n + 7] == x@[n - 1]);
            }
        }
        r
    }

    /// Appends the checksum.
    pub fn seal(&self, d: &mut Vec<u8>)
        requires
            self.inv(),
        ensures
            final(d)@ == seal(old(d)@),
    {
        let c = self.crc32c(d.as_slice(), d.len());
        assert(d@.take(d@.len() as int) =~= d@);
        push_le32(d, c);
    }

    /// Whether the first `n` bytes of `x` are sealed.
    pub fn check(&self, x: &[u8], n: usize) -> (r: bool)
        requires
            self.inv(),
            4 <= n <= x@.len(),
        ensures
            r == is_sealed(x@.take(n as int)),
    {
        let c = self.crc32c(x, n - 4);
        let ghost y = x@.take(n as int);
        assert(y.take(n - 4) =~= x@.take(n - 4));
        let r = x[n - 4] == c as u8 && x[n - 3] == (c >> 8) as u8 && x[n - 2] == (c >> 16) as u8 && x[n - 1] == (c
            >> 24) as u8;
        proof {
            let z = seal(y.take(n - 4));
            assert(z[n - 4] == c as u8 && z[n - 3] == (c >> 8) as u8 && z[n - 2] == (c >> 16) as u8 && z[n - 1] == (c
                >> 24) as u8);
            assert(y[n - 4] == x@[n - 4] && y[n - 3] == x@[n - 3] && y[n - 2] == x@[n - 2] && y[n - 1] == x@[n - 1]);
            if r {
                assert forall|i: int| 0 <= i < n implies y[i] == z[i] by {
                    if i < n - 4 {
                        assert(y.take(n - 4)[i] == y[i]);
                    }
                }
                assert(y =~= z);
            }
        }
        r
    }
}

fn bit_exec(x: u32) -> (r: u32)
    ensures
        r == bit(x),
{
    if x & 1 == 1 {
        (x >> 1) ^ POLY
    } else {
        x >> 1
    }
}

fn eight_exec(x: u32) -> (r: u32)
    ensures
        r == eight(x),
{
    bit_exec(bit_exec(bit_exec(bit_exec(bit_exec(bit_exec(bit_exec(bit_exec(x))))))))
}

pub fn push_le32(d: &mut Vec<u8>, w: u32)
    ensures
        final(d)@ == old(d)@ + le32(w),
{
    let ghost d0 = d@;
    assert((w & 0xff) as u8 == w as u8 && ((w >> 8) & 0xff) as u8 == (w >> 8) as u8 && ((w >> 16) & 0xff) as u8 == (w >> 16) as u8)
        by (bit_vector);
    assert(w & 0xff < 256 && (w >> 8) & 0xff < 256 && (w >> 16) & 0xff < 256 && w >> 24 < 256) by (bit_vector);
    d.push((w & 0xff) as u8);
    d.push(((w >> 8) & 0xff) as u8);
    d.push(((w >> 16) & 0xff) as u8);
    d.push((w >> 24) as u8);
    assert(d@ =~= d0 + le32(w));
}

/// The word stored at `i`.
pub fn read_le32(d: &[u8], i: usize) -> (r: u32)
    requires
        i + 4 <= d@.len(),
    ensures
        le32(r) == d@.subrange(i as int, i + 4),
{
    let (a, b, c, e) = (d[i] as u32, d[i + 1] as u32, d[i + 2] as u32, d[i + 3] as u32);
    let r = a | (b << 8) | (c << 16) | (e << 24);
    assert(r as u8 == a as u8 && (r >> 8) as u8 == b as u8 && (r >> 16) as u8 == c as u8 && (r >> 24) as u8 == e as u8)
        by (bit_vector)
        requires
            a < 256,
            b < 256,
            c < 256,
            e < 256,
            r == a | (b << 8) | (c << 16) | (e << 24),
    ;
    assert(le32(r) =~= d@.subrange(i as int, i + 4));
    r
}

pub proof fn lemma_le32_inj(a: u32, b: u32)
    requires
        le32(a) == le32(b),
    ensures
        a == b,
{
    let (x, y) = (le32(a), le32(b));
    assert(x[0] == y[0] && x[1] == y[1] && x[2] == y[2] && x[3] == y[3]);
    assert(a == b) by (bit_vector)
        requires
            a as u8 == b as u8,
            (a >> 8) as u8 == (b >> 8) as u8,
            (a >> 16) as u8 == (b >> 16) as u8,
            (a >> 24) as u8 == (b >> 24) as u8,
    ;
}

} // verus!
