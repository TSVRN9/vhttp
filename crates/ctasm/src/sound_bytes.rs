//! Byte facts the operand layer (`sound_opnd`) reads: loads and stores that do not wrap 2^64, and the byte lanes of
//! sums, products, narrow readings and narrow register writes.
#[cfg(verus_keep_ghost)]
use crate::elf::byte_of;
#[cfg(verus_keep_ghost)]
use crate::isa::{width_bytes, Width};
#[cfg(verus_keep_ghost)]
use crate::seed::{pow256, read64, wrap};
#[cfg(verus_keep_ghost)]
use crate::seed_wit::lemma_bytes_sum;
#[cfg(verus_keep_ghost)]
use crate::sem::MState;
#[cfg(verus_keep_ghost)]
use crate::sem_core::{le_bytes, mapped, merge_gpr, put_bytes, wmod, wrap as cwrap};
#[cfg(verus_keep_ghost)]
use crate::sound::{lanes16_eq, lanes_eq};
#[cfg(verus_keep_ghost)]
use crate::sound_lane::{lemma_byte_mod, lemma_pow256_add, lemma_pow256_pos, lemma_read64_byte, lemma_wrap_id};
#[cfg(verus_keep_ghost)]
use crate::taint_ops::{bit16, bit8, pfx8, wmask};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{
    lemma_add_mod_noop, lemma_basic_div_specific_divisor, lemma_breakdown, lemma_div_denominator,
    lemma_div_multiples_vanish_fancy, lemma_mod_mod, lemma_mod_multiples_vanish, lemma_mod_twice,
    lemma_mul_mod_noop_left, lemma_small_mod,
};
use vstd::prelude::*;

verus! {

pub proof fn lemma_pow256_8()
    ensures pow256(1) == 0x100, pow256(2) == 0x1_0000, pow256(4) == 0x1_0000_0000,
        pow256(8) == 0x1_0000_0000_0000_0000,
{
    reveal_with_fuel(pow256, 9);
}

/// A `w`-wide value's modulus is 256 to its byte count.
pub proof fn lemma_wmod_pow(w: Width)
    requires w != Width::W16,
    ensures wmod(w) == pow256(width_bytes(w)), 1 <= width_bytes(w) <= 8,
{
    lemma_pow256_8();
}

/// Byte `j` of `c + 256 l` (`c` a byte): `c` at 0, byte `j - 1` of `l` above.
pub proof fn lemma_byte_cons(c: int, l: int, j: int)
    requires 0 <= c < 256, 0 <= l, 0 <= j,
    ensures byte_of(c + 256 * l, j) == if j == 0 { c as u8 } else { byte_of(l, j - 1) },
{
    if j == 0 {
        assert(pow256(0) == 1);
        lemma_mod_multiples_vanish(l, c, 256);
        lemma_small_mod(c as nat, 256);
    } else {
        let p = pow256((j - 1) as nat);
        lemma_pow256_pos((j - 1) as nat);
        assert(pow256(j as nat) == 256 * p);
        lemma_div_denominator(c + 256 * l, 256, p);
        lemma_div_multiples_vanish_fancy(l, c, 256);
    }
}

/// Every byte of 0 is 0.
pub proof fn lemma_byte_zero(j: int)
    requires 0 <= j,
    ensures byte_of(0, j) == 0,
{
    lemma_pow256_pos(j as nat);
    lemma_basic_div_specific_divisor(pow256(j as nat));
}

/// An `n`-byte load at `a` that does not wrap: byte `j` is the one at `a + j`, the bytes above `n` are 0, and the
/// value is below 256^n.
pub proof fn lemma_le_bytes(m: Map<u64, u8>, a: u64, n: nat, j: int)
    requires a + n <= 0x1_0000_0000_0000_0000int, 0 <= j,
    ensures
        le_bytes(m, a, n) < pow256(n),
        j < n ==> byte_of(le_bytes(m, a, n) as int, j) == m[(a + j) as u64],
        n <= j ==> byte_of(le_bytes(m, a, n) as int, j) == 0,
    decreases n,
{
    if n == 0 {
        lemma_byte_zero(j);
    } else {
        let l = le_bytes(m, wrap(a + 1), (n - 1) as nat);
        if n > 1 {
            lemma_wrap_id(a + 1);
        }
        lemma_le_bytes(m, wrap(a + 1), (n - 1) as nat, if j > 0 { j - 1 } else { 0 });
        lemma_byte_cons(m[a] as int, l as int, j);
        assert(le_bytes(m, a, n) == m[a] as nat + 0x100 * l);
    }
}

/// A store of `n` bytes at `a` that does not wrap: the bytes at `[a, a + n)` become `v`'s, the others stay, and the
/// stored addresses join the domain.
pub proof fn lemma_put_bytes(m: Map<u64, u8>, a: u64, n: nat, v: nat, y: u64)
    requires a + n <= 0x1_0000_0000_0000_0000int,
    ensures
        put_bytes(m, a, n, v).dom().contains(y) == (m.dom().contains(y) || (a <= y < a + n)),
        put_bytes(m, a, n, v)[y] == if a <= y < a + n { byte_of(v as int, y - a) } else { m[y] },
    decreases n,
{
    if n > 0 {
        let m1 = m.insert(a, (v % 0x100) as u8);
        if n > 1 {
            lemma_wrap_id(a + 1);
        }
        lemma_put_bytes(m1, wrap(a + 1), (n - 1) as nat, v / 0x100, y);
        assert(v == v % 256 + 256 * (v / 256));
        if a <= y {
            lemma_byte_cons((v % 256) as int, (v / 256) as int, y - a);
        }
    }
}

/// Values with equal bytes are equal.
pub proof fn lemma_bytes_eq(x: u64, y: u64)
    requires forall|j: int| #![trigger byte_of(x as int, j)] 0 <= j < 8 ==> byte_of(x as int, j) == byte_of(y as int, j),
    ensures x == y,
{
    lemma_bytes_sum(x);
    lemma_bytes_sum(y);
    assert(byte_of(x as int, 0) == byte_of(y as int, 0));
    assert(byte_of(x as int, 1) == byte_of(y as int, 1));
    assert(byte_of(x as int, 2) == byte_of(y as int, 2));
    assert(byte_of(x as int, 3) == byte_of(y as int, 3));
    assert(byte_of(x as int, 4) == byte_of(y as int, 4));
    assert(byte_of(x as int, 5) == byte_of(y as int, 5));
    assert(byte_of(x as int, 6) == byte_of(y as int, 6));
    assert(byte_of(x as int, 7) == byte_of(y as int, 7));
}

/// An 8-byte load that does not wrap reads what `read64` does.
pub proof fn lemma_read64_le(s: MState, a: u64)
    requires a + 8 <= 0x1_0000_0000_0000_0000int, mapped(s, a, 8),
    ensures read64(s, a) == Some(le_bytes(s.mem, a, 8) as u64),
{
    assert forall|k: int| 0 <= k < 8 implies s.mem.dom().contains(#[trigger] wrap(a + k)) by {
        assert(cwrap(a + k) == wrap(a + k));
    }
    assert(read64(s, a) is Some);
    let v = read64(s, a)->Some_0;
    let l = le_bytes(s.mem, a, 8);
    lemma_pow256_8();
    lemma_le_bytes(s.mem, a, 8, 0);
    assert forall|j: int| #![trigger byte_of(v as int, j)] 0 <= j < 8 implies byte_of(v as int, j) == byte_of(l as u64 as int, j) by {
        lemma_read64_byte(s, a, j);
        lemma_le_bytes(s.mem, a, 8, j);
        lemma_wrap_id(a + j);
    }
    lemma_bytes_eq(v, l as u64);
}

/// `read64` reads only the 8 bytes at `a`.
pub proof fn lemma_read64_frame(s: MState, t: MState, a: u64)
    requires forall|k: int| 0 <= k < 8 ==> t.mem.dom().contains(#[trigger] wrap(a + k)) == s.mem.dom().contains(wrap(a + k))
        && t.mem[wrap(a + k)] == s.mem[wrap(a + k)],
    ensures read64(t, a) == read64(s, a),
{
    assert(t.mem[wrap(a + 0)] == s.mem[wrap(a + 0)]);
    assert(t.mem[wrap(a + 1)] == s.mem[wrap(a + 1)]);
    assert(t.mem[wrap(a + 2)] == s.mem[wrap(a + 2)]);
    assert(t.mem[wrap(a + 3)] == s.mem[wrap(a + 3)]);
    assert(t.mem[wrap(a + 4)] == s.mem[wrap(a + 4)]);
    assert(t.mem[wrap(a + 5)] == s.mem[wrap(a + 5)]);
    assert(t.mem[wrap(a + 6)] == s.mem[wrap(a + 6)]);
    assert(t.mem[wrap(a + 7)] == s.mem[wrap(a + 7)]);
}

/// Equal low bytes give equal residues.
pub proof fn lemma_low_eq(x1: int, x2: int, n: nat)
    requires 0 <= x1, 0 <= x2, forall|i: int| 0 <= i < n ==> #[trigger] byte_of(x1, i) == byte_of(x2, i),
    ensures x1 % pow256(n) == x2 % pow256(n),
    decreases n,
{
    if n > 0 {
        let p = pow256((n - 1) as nat);
        lemma_pow256_pos((n - 1) as nat);
        lemma_low_eq(x1, x2, (n - 1) as nat);
        lemma_breakdown(x1, p, 256);
        lemma_breakdown(x2, p, 256);
        assert(pow256(n) == p * 256);
        assert(byte_of(x1, n - 1) == byte_of(x2, n - 1));
    }
}

/// A 64-bit residue modulo 256^n (`n <= 8`) is the value's.
pub proof fn lemma_wrap_low(z: int, n: nat)
    requires n <= 8,
    ensures (wrap(z) as int) % pow256(n) == z % pow256(n), wrap(z) as int == z % 0x1_0000_0000_0000_0000int,
{
    lemma_pow256_8();
    lemma_pow256_pos(n);
    lemma_pow256_pos((8 - n) as nat);
    lemma_pow256_add(n, (8 - n) as nat);
    lemma_mod_mod(z, pow256(n), pow256((8 - n) as nat));
}

pub proof fn lemma_bit8_or(m1: u8, m2: u8, i: int)
    requires 0 <= i < 8,
    ensures bit8(m1 | m2, i) == (bit8(m1, i) || bit8(m2, i)),
{
    let k = i as u8;
    assert(k < 8 ==> ((((m1 | m2) >> k) & 1u8 == 1u8) == (((m1 >> k) & 1u8 == 1u8) || ((m2 >> k) & 1u8 == 1u8)))) by (bit_vector);
}

/// A lane public in `pfx8(m)` has every lane at or below it public in `m`.
pub proof fn lemma_pfx_bit(m: u8, j: int, i: int)
    requires 0 <= i <= j < 8, !bit8(pfx8(m), j),
    ensures !bit8(m, i),
{
    let (jj, ii) = (j as u8, i as u8);
    assert(ii <= jj && jj < 8 ==> ((((m | (m << 1u8) | (m << 2u8) | (m << 3u8) | (m << 4u8) | (m << 5u8) | (m << 6u8)
        | (m << 7u8)) >> jj) & 1u8 != 1u8) ==> ((m >> ii) & 1u8 != 1u8))) by (bit_vector);
}

/// Values whose lanes up to `j` are public agree modulo 256^(j+1).
pub proof fn lemma_lanes_low(m: u8, x1: u64, x2: u64, j: int)
    requires lanes_eq(m, x1, x2), 0 <= j < 8, forall|i: int| 0 <= i <= j ==> !#[trigger] bit8(m, i),
    ensures (x1 as int) % pow256((j + 1) as nat) == (x2 as int) % pow256((j + 1) as nat),
{
    assert forall|i: int| 0 <= i < j + 1 implies #[trigger] byte_of(x1 as int, i) == byte_of(x2 as int, i) by {
        assert(!bit8(m, i));
    }
    lemma_low_eq(x1 as int, x2 as int, (j + 1) as nat);
}

/// A carry moves data up only: the lanes of a sum below every secret lane of either addend agree.
pub proof fn lemma_add_lanes(m1: u8, m2: u8, x1: u64, x2: u64, y1: u64, y2: u64)
    requires lanes_eq(m1, x1, x2), lanes_eq(m2, y1, y2),
    ensures lanes_eq(pfx8(m1 | m2), wrap(x1 + y1), wrap(x2 + y2)),
{
    assert forall|j: int| #![trigger byte_of(wrap(x1 + y1) as int, j)] 0 <= j < 8 && !bit8(pfx8(m1 | m2), j)
        implies byte_of(wrap(x1 + y1) as int, j) == byte_of(wrap(x2 + y2) as int, j) by {
        assert forall|i: int| #![trigger bit8(m1, i)] #![trigger bit8(m2, i)] 0 <= i <= j implies !bit8(m1, i) && !bit8(m2, i) by {
            lemma_pfx_bit(m1 | m2, j, i);
            lemma_bit8_or(m1, m2, i);
        }
        lemma_lanes_low(m1, x1, x2, j);
        lemma_lanes_low(m2, y1, y2, j);
        let p = pow256((j + 1) as nat);
        lemma_pow256_pos((j + 1) as nat);
        lemma_add_mod_noop(x1 as int, y1 as int, p);
        lemma_add_mod_noop(x2 as int, y2 as int, p);
        lemma_wrap_low(x1 + y1, (j + 1) as nat);
        lemma_wrap_low(x2 + y2, (j + 1) as nat);
        lemma_byte_mod(wrap(x1 + y1) as int, wrap(x2 + y2) as int, (j + 1) as nat, j);
    }
}

/// So does a product's.
pub proof fn lemma_mul_lanes(m: u8, x1: u64, x2: u64, c: int)
    requires lanes_eq(m, x1, x2),
    ensures lanes_eq(pfx8(m), wrap(x1 * c), wrap(x2 * c)),
{
    assert forall|j: int| #![trigger byte_of(wrap(x1 * c) as int, j)] 0 <= j < 8 && !bit8(pfx8(m), j)
        implies byte_of(wrap(x1 * c) as int, j) == byte_of(wrap(x2 * c) as int, j) by {
        assert forall|i: int| 0 <= i <= j implies !#[trigger] bit8(m, i) by {
            lemma_pfx_bit(m, j, i);
        }
        lemma_lanes_low(m, x1, x2, j);
        let p = pow256((j + 1) as nat);
        lemma_pow256_pos((j + 1) as nat);
        lemma_mul_mod_noop_left(x1 as int, c, p);
        lemma_mul_mod_noop_left(x2 as int, c, p);
        lemma_wrap_low(x1 * c, (j + 1) as nat);
        lemma_wrap_low(x2 * c, (j + 1) as nat);
        lemma_byte_mod(wrap(x1 * c) as int, wrap(x2 * c) as int, (j + 1) as nat, j);
    }
}

/// Byte `j` of `x mod 256^n`: `x`'s below `n`, 0 above.
pub proof fn lemma_byte_trunc(x: int, n: nat, j: int)
    requires 0 <= x, 0 <= j,
    ensures byte_of(x % pow256(n), j) == if j < n { byte_of(x, j) } else { 0u8 },
{
    let p = pow256(n);
    lemma_pow256_pos(n);
    if j < n {
        lemma_mod_twice(x, p);
        lemma_byte_mod(x, x % p, n, j);
    } else {
        let q = pow256(j as nat);
        lemma_pow256_pos((j - n) as nat);
        lemma_pow256_add(n, (j - n) as nat);
        assert(p <= q) by (nonlinear_arith) requires q == p * pow256((j - n) as nat), pow256((j - n) as nat) > 0, p > 0;
        lemma_basic_div_specific_divisor(q);
    }
}

pub proof fn lemma_bit8_wmask(m: u8, w: Width, j: int)
    requires w != Width::W16, 0 <= j < 8,
    ensures bit8(m & wmask(w), j) == (bit8(m, j) && j < width_bytes(w)),
{
    let k = j as u8;
    assert(k < 8 ==> ((((m & 0x01u8) >> k) & 1u8 == 1u8) == (((m >> k) & 1u8 == 1u8) && k < 1))) by (bit_vector);
    assert(k < 8 ==> ((((m & 0x03u8) >> k) & 1u8 == 1u8) == (((m >> k) & 1u8 == 1u8) && k < 2))) by (bit_vector);
    assert(k < 8 ==> ((((m & 0x0fu8) >> k) & 1u8 == 1u8) == (((m >> k) & 1u8 == 1u8) && k < 4))) by (bit_vector);
    assert(k < 8 ==> ((((m & 0xffu8) >> k) & 1u8 == 1u8) == ((m >> k) & 1u8 == 1u8))) by (bit_vector);
}

/// A `w`-wide reading's lanes: the low ones as the value's, the high ones zero.
pub proof fn lemma_trunc_lanes(m: u8, x1: u64, x2: u64, w: Width)
    requires w != Width::W16, lanes_eq(m, x1, x2),
    ensures lanes_eq(m & wmask(w), (x1 as nat % wmod(w)) as u64, (x2 as nat % wmod(w)) as u64),
{
    lemma_wmod_pow(w);
    let n = width_bytes(w);
    assert forall|j: int| #![trigger byte_of((x1 as nat % wmod(w)) as u64 as int, j)] 0 <= j < 8 && !bit8(m & wmask(w), j)
        implies byte_of((x1 as nat % wmod(w)) as u64 as int, j) == byte_of((x2 as nat % wmod(w)) as u64 as int, j) by {
        lemma_bit8_wmask(m, w, j);
        lemma_byte_trunc(x1 as int, n, j);
        lemma_byte_trunc(x2 as int, n, j);
        if j < n {
            assert(byte_of(x1 as int, j) == byte_of(x2 as int, j));
        }
    }
}

pub proof fn lemma_bit8_xmm(m: u16, w: Width, j: int)
    requires w != Width::W16, 0 <= j < 8,
    ensures bit8((m as u8) & wmask(w), j) == (bit16(m, j) && j < width_bytes(w)),
{
    let k = j as u8;
    let kk = j as u16;
    assert(k < 8 && kk == k as u16 ==> ((((m as u8) >> k) & 1u8 == 1u8) == ((m >> kk) & 1u16 == 1u16))) by (bit_vector);
    lemma_bit8_wmask(m as u8, w, j);
}

/// An XMM register's `w`-wide reading's lanes.
pub proof fn lemma_xmm_lanes(m: u16, x1: u128, x2: u128, w: Width)
    requires w != Width::W16, lanes16_eq(m, x1, x2),
    ensures lanes_eq((m as u8) & wmask(w), (x1 as nat % wmod(w)) as u64, (x2 as nat % wmod(w)) as u64),
{
    lemma_wmod_pow(w);
    let n = width_bytes(w);
    assert forall|j: int| #![trigger byte_of((x1 as nat % wmod(w)) as u64 as int, j)] 0 <= j < 8 && !bit8((m as u8) & wmask(w), j)
        implies byte_of((x1 as nat % wmod(w)) as u64 as int, j) == byte_of((x2 as nat % wmod(w)) as u64 as int, j) by {
        lemma_bit8_xmm(m, w, j);
        lemma_byte_trunc(x1 as int, n, j);
        lemma_byte_trunc(x2 as int, n, j);
        if j < n {
            assert(byte_of(x1 as int, j) == byte_of(x2 as int, j));
        }
    }
}

/// An 8- or 16-bit register write's value: the old value's bytes above the width, `x`'s below.
pub proof fn lemma_merge_val(old: u64, w: Width, x: u64)
    requires w == Width::W1 || w == Width::W2,
    ensures ({
        let p = wmod(w) as int;
        &&& merge_gpr(old, w, x) as int == p * (old as int / p) + x as int % p
        &&& merge_gpr(old, w, x) as int == old as int - old as int % p + x as int % p
    }),
{
    let (o, xi) = (old as int, x as int);
    if w == Width::W1 {
        assert(o == 256 * (o / 256) + o % 256);
        assert(o - o % 256 + xi % 256 < 0x1_0000_0000_0000_0000int);
    } else {
        assert(o == 65536 * (o / 65536) + o % 65536);
        assert(o - o % 65536 + xi % 65536 < 0x1_0000_0000_0000_0000int);
    }
}

/// An 8- or 16-bit register write: the low bytes the value's, the high ones the old value's.
#[verifier::spinoff_prover]
pub proof fn lemma_merge_bytes(old: u64, w: Width, x: u64, j: int)
    requires w == Width::W1 || w == Width::W2, 0 <= j < 8,
    ensures
        byte_of(merge_gpr(old, w, x) as int, j) == if j < width_bytes(w) { byte_of(x as int, j) } else { byte_of(old as int, j) },
{
    lemma_wmod_pow(w);
    lemma_merge_val(old, w, x);
    let n = width_bytes(w);
    let p = wmod(w) as int;
    let q = old as int / p;
    let xr = x as int % p;
    let v = merge_gpr(old, w, x) as int;
    assert(v == p * q + xr);
    if j < n {
        lemma_mod_multiples_vanish(q, xr, p);
        lemma_mod_twice(x as int, p);
        lemma_byte_mod(v, x as int, n, j);
    } else {
        let r = pow256((j - n) as nat);
        lemma_pow256_pos((j - n) as nat);
        lemma_pow256_add(n, (j - n) as nat);
        assert(pow256(j as nat) == p * r);
        lemma_div_denominator(v, p, r);
        lemma_div_denominator(old as int, p, r);
        lemma_div_multiples_vanish_fancy(q, xr, p);
    }
}

} // verus!
