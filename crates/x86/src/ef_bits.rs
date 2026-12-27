//! **Two terms are equal when each of their 64 bits is the same `^` of bits.** What AES, GHASH and byte orders do is linear in the bits, and LLVM is free with it: `sar 7` and `and 0x1b`, `neg` of a bit,
//! an `or` of parts that do not meet, `lea` of a double. So a term is worked out bit by bit: a bit is a sum modulo 2 of bits of other nodes, and a constant. A sum has its carries followed, which are
//! such sums as long as two of the three bits that make one are equal or opposite. A bit that is none is itself, as the bit of its node.
use crate::tv_lin::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use crate::ef_same::same;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
#[cfg(verus_keep_ghost)]
use crate::state::le_bytes;
use vstd::prelude::*;

verus! {

/// Bit `b` of node `n`.
type At = (usize, u64);

/// `c` and the bits `at`, all put together by `^`.
struct Fm {
    c: bool,
    at: Vec<At>,
}

/// What every bit of every node is.
type W = spec_fn(At) -> bool;

spec fn bit(x: u64, k: u64) -> bool { (x >> k) & 1 == 1 }

spec fn fold(w: W, s: Seq<At>) -> bool
    decreases s.len(),
{
    if s.len() == 0 { false } else { fold(w, s.drop_last()) != w(s.last()) }
}

spec fn fv(w: W, f: Fm) -> bool { f.c != fold(w, f.at@) }

/// `v` has the bits of `x`.
#[verifier::opaque]
spec fn bits(w: W, v: Seq<Fm>, x: u64) -> bool { v.len() == 64 && forall|k: int| 0 <= k < 64 ==> fv(w, #[trigger] v[k]) == bit(x, k as u64) }

/// The bits of node `i` are those of `x`.
#[verifier::opaque]
spec fn own(w: W, i: usize, x: u64) -> bool { forall|k: u64| k < 64 ==> #[trigger] w((i, k)) == bit(x, k) }

proof fn lemma_push(w: W, s: Seq<At>, p: At)
    ensures fold(w, s.push(p)) == (fold(w, s) != w(p)),
{
    assert(s.push(p).drop_last() =~= s);
}

proof fn lemma_take(w: W, s: Seq<At>, i: int)
    requires 0 <= i < s.len(),
    ensures fold(w, s.take(i + 1)) == (fold(w, s.take(i)) != w(s[i])),
{
    assert(s.take(i + 1) =~= s.take(i).push(s[i]));
    lemma_push(w, s.take(i), s[i]);
}

fn less(p: At, q: At) -> bool { p.0 < q.0 || p.0 == q.0 && p.1 < q.1 }

/// `a ^ b`.
fn xor(a: &Fm, b: &Fm) -> (r: Fm)
    ensures forall|w: W| #[trigger] fv(w, r) == (fv(w, *a) != fv(w, *b)),
{
    let (u, v) = (&a.at, &b.at);
    let mut out: Vec<At> = Vec::new();
    let (mut i, mut j): (usize, usize) = (0, 0);
    proof { assert(u@.take(0) =~= Seq::<At>::empty() && v@.take(0) =~= Seq::<At>::empty()); }
    while i < u.len() || j < v.len()
        invariant i <= u@.len(), j <= v@.len(), forall|w: W| #[trigger] fold(w, out@) == (fold(w, u@.take(i as int)) != fold(w, v@.take(j as int))),
        decreases u@.len() - i + v@.len() - j,
    {
        let ghost o0 = out@;
        if j >= v.len() || i < u.len() && less(u[i], v[j]) {
            out.push(u[i]);
            proof { assert forall|w: W| #[trigger] fold(w, out@) == (fold(w, u@.take(i + 1)) != fold(w, v@.take(j as int))) by { lemma_push(w, o0, u@[i as int]); lemma_take(w, u@, i as int); assert(fold(w, o0) == fold(w, o0)); } }
            i += 1;
        } else if i >= u.len() || less(v[j], u[i]) {
            out.push(v[j]);
            proof { assert forall|w: W| #[trigger] fold(w, out@) == (fold(w, u@.take(i as int)) != fold(w, v@.take(j + 1))) by { lemma_push(w, o0, v@[j as int]); lemma_take(w, v@, j as int); assert(fold(w, o0) == fold(w, o0)); } }
            j += 1;
        } else if u[i].0 == v[j].0 && u[i].1 == v[j].1 {
            proof { assert forall|w: W| #[trigger] fold(w, out@) == (fold(w, u@.take(i + 1)) != fold(w, v@.take(j + 1))) by { lemma_take(w, u@, i as int); lemma_take(w, v@, j as int); } }
            i += 1;
            j += 1;
        } else {
            // (never: the order is total)
            out.push(u[i]);
            proof { assert forall|w: W| #[trigger] fold(w, out@) == (fold(w, u@.take(i + 1)) != fold(w, v@.take(j as int))) by { lemma_push(w, o0, u@[i as int]); lemma_take(w, u@, i as int); assert(fold(w, o0) == fold(w, o0)); } }
            i += 1;
        }
    }
    proof { assert(u@.take(i as int) =~= u@ && v@.take(j as int) =~= v@); }
    let r = Fm { c: a.c != b.c, at: out };
    proof { assert forall|w: W| #[trigger] fv(w, r) == (fv(w, *a) != fv(w, *b)) by { assert(fold(w, r.at@) == (fold(w, u@) != fold(w, v@))); } }
    r
}

fn con(c: bool) -> (r: Fm)
    ensures forall|w: W| #[trigger] fv(w, r) == c, r.at@.len() == 0, r.c == c,
{
    Fm { c, at: Vec::new() }
}

fn copy(a: &Fm) -> (r: Fm)
    ensures forall|w: W| #[trigger] fv(w, r) == fv(w, *a),
{
    let mut at: Vec<At> = Vec::with_capacity(a.at.len());
    let mut i: usize = 0;
    while i < a.at.len()
        invariant i <= a.at@.len(), at@ =~= a.at@.take(i as int),
        decreases a.at@.len() - i,
    {
        at.push(a.at[i]);
        i += 1;
    }
    proof { assert(at@ =~= a.at@); }
    Fm { c: a.c, at }
}

/// `a` with its constant turned if `t`.
fn turned(a: &Fm, t: bool) -> (r: Fm)
    ensures forall|w: W| #[trigger] fv(w, r) == (fv(w, *a) != t),
{
    let mut r = copy(a);
    let ghost r0 = r;
    r.c = r.c != t;
    proof { assert forall|w: W| #[trigger] fv(w, r) == (fv(w, *a) != t) by { assert(fv(w, r0) == fv(w, *a)); } }
    r
}

/// The bit `k` of node `i`.
fn one(i: usize, k: u64) -> (r: Fm)
    ensures forall|w: W| #[trigger] fv(w, r) == w((i, k)),
{
    let mut at: Vec<At> = Vec::new();
    at.push((i, k));
    proof { assert forall|w: W| #[trigger] fold(w, at@) == w((i, k)) by { lemma_push(w, Seq::empty(), (i, k)); assert(at@ =~= Seq::<At>::empty().push((i, k))); } }
    Fm { c: false, at }
}

/// Whether the two have the same bits: `Some(false)` if so and they are equal, `Some(true)` if they are opposite.
fn apart(a: &Fm, b: &Fm) -> (r: Option<bool>)
    ensures r matches Some(t) ==> forall|w: W| #[trigger] fv(w, *a) == (fv(w, *b) != t),
{
    if a.at.len() != b.at.len() { return None; }
    let mut i: usize = 0;
    while i < a.at.len()
        invariant i <= a.at@.len(), a.at@.len() == b.at@.len(), forall|j: int| 0 <= j < i ==> a.at@[j] == b.at@[j],
        decreases a.at@.len() - i,
    {
        if a.at[i].0 != b.at[i].0 || a.at[i].1 != b.at[i].1 { return None; }
        i += 1;
    }
    proof { assert(a.at@ =~= b.at@); }
    Some(a.c != b.c)
}

fn num(a: &Fm) -> (r: Option<bool>)
    ensures r matches Some(c) ==> forall|w: W| #[trigger] fv(w, *a) == c,
{
    if a.at.len() == 0 { Some(a.c) } else { None }
}

/// The one that at least two of the three are.
fn most(a: &Fm, b: &Fm, c: &Fm) -> (r: Option<Fm>)
    ensures r matches Some(m) ==> forall|w: W| #[trigger] fv(w, m) == (fv(w, *a) && fv(w, *b) || fv(w, *a) && fv(w, *c) || fv(w, *b) && fv(w, *c)),
{
    if let Some(t) = apart(a, b) { return Some(if t { copy(c) } else { copy(a) }); }
    if let Some(t) = apart(a, c) { return Some(if t { copy(b) } else { copy(a) }); }
    if let Some(t) = apart(b, c) { return Some(if t { copy(a) } else { copy(b) }); }
    None
}

fn both(a: &Fm, b: &Fm) -> (r: Option<Fm>)
    ensures r matches Some(m) ==> forall|w: W| #[trigger] fv(w, m) == (fv(w, *a) && fv(w, *b)),
{
    if let Some(c) = num(a) { return Some(if c { copy(b) } else { con(false) }); }
    if let Some(c) = num(b) { return Some(if c { copy(a) } else { con(false) }); }
    if let Some(t) = apart(a, b) { return Some(if t { con(false) } else { copy(a) }); }
    None
}

// ---- 64 of them ----

proof fn lemma_logic(x: u64, y: u64, k: u64)
    requires k < 64,
    ensures bit(x & y, k) == (bit(x, k) && bit(y, k)), bit(x | y, k) == (bit(x, k) || bit(y, k)), bit(x ^ y, k) == (bit(x, k) != bit(y, k)), bit(!x, k) == !bit(x, k),
{
    assert((((x & y) >> k) & 1 == 1) == ((x >> k) & 1 == 1 && (y >> k) & 1 == 1)) by (bit_vector);
    assert((((x | y) >> k) & 1 == 1) == ((x >> k) & 1 == 1 || (y >> k) & 1 == 1)) by (bit_vector);
    assert((((x ^ y) >> k) & 1 == 1) == (((x >> k) & 1 == 1) != ((y >> k) & 1 == 1))) by (bit_vector);
    assert((((!x) >> k) & 1 == 1) == !((x >> k) & 1 == 1)) by (bit_vector) requires k < 64;
}

/// Numbers of the same bits are equal.
proof fn lemma_eq(x: u64, y: u64, n: u64)
    requires n <= 64, n < 64 ==> x >> n == 0 && y >> n == 0, forall|k: u64| k < n ==> #[trigger] bit(x, k) == bit(y, k),
    ensures x == y,
    decreases n,
{
    if n == 0 { assert(x == 0 && y == 0) by (bit_vector) requires x >> 0 == 0 && y >> 0 == 0; return; }
    let (u, v, m) = (x >> 1, y >> 1, (n - 1) as u64);
    assert(u >> m == 0 && v >> m == 0) by {
        if n < 64 { assert((x >> 1) >> m == 0 && (y >> 1) >> m == 0) by (bit_vector) requires x >> n == 0, y >> n == 0, m == sub(n, 1), 0 < n < 64; } else { assert((x >> 1) >> 63 == 0 && (y >> 1) >> 63 == 0) by (bit_vector); }
    }
    assert forall|k: u64| k < m implies #[trigger] bit(u, k) == bit(v, k) by {
        let j = (k + 1) as u64;
        assert(((x >> 1) >> k) & 1 == (x >> j) & 1 && ((y >> 1) >> k) & 1 == (y >> j) & 1) by (bit_vector) requires j == add(k, 1), k < 63;
        assert(bit(x, j) == bit(y, j));
    }
    lemma_eq(u, v, m);
    assert(bit(x, 0) == bit(y, 0));
    assert(x == y) by (bit_vector) requires x >> 1 == y >> 1, ((x >> 0) & 1 == 1) == ((y >> 0) & 1 == 1);
}

fn of_node(i: usize) -> (r: Vec<Fm>)
    ensures r@.len() == 64, forall|w: W, x: u64| #[trigger] own(w, i, x) ==> bits(w, r@, x),
{
    let mut r: Vec<Fm> = Vec::with_capacity(64);
    let mut k: u64 = 0;
    while k < 64
        invariant k <= 64, r@.len() == k, forall|w: W, j: int| 0 <= j < k ==> fv(w, #[trigger] r@[j]) == #[trigger] w((i, j as u64)),
        decreases 64 - k,
    {
        r.push(one(i, k));
        k += 1;
    }
    proof { assert forall|w: W, x: u64| #[trigger] own(w, i, x) implies bits(w, r@, x) by { reveal(own); reveal(bits); assert forall|k: int| 0 <= k < 64 implies fv(w, #[trigger] r@[k]) == bit(x, k as u64) by { assert(w((i, k as u64)) == bit(x, k as u64)); } } }
    r
}

fn of_num(c: u64) -> (r: Vec<Fm>)
    ensures r@.len() == 64, forall|w: W| #[trigger] bits(w, r@, c),
{
    let mut r: Vec<Fm> = Vec::with_capacity(64);
    let mut k: u64 = 0;
    while k < 64
        invariant k <= 64, r@.len() == k, forall|w: W, j: int| 0 <= j < k ==> #[trigger] fv(w, r@[j]) == bit(c, j as u64),
        decreases 64 - k,
    {
        r.push(con((c >> k) & 1 == 1));
        k += 1;
    }
    proof { assert forall|w: W| #[trigger] bits(w, r@, c) by { reveal(bits); } }
    r
}

/// `&`, `|` or `^` as node `i`.
fn logic(op: Op, a: &Vec<Fm>, b: &Vec<Fm>, i: usize) -> (r: Vec<Fm>)
    requires op is And || op is Or || op is Xor, a@.len() == 64, b@.len() == 64,
    ensures r@.len() == 64, forall|w: W, x: u64, y: u64| #![trigger bits(w, a@, x), bits(w, b@, y)] bits(w, a@, x) && bits(w, b@, y) && own(w, i, op_val(op, x, y)) ==> bits(w, r@, op_val(op, x, y)),
{
    let mut r: Vec<Fm> = Vec::with_capacity(64);
    let mut k: u64 = 0;
    while k < 64
        invariant
            k <= 64, r@.len() == k, a@.len() == 64, b@.len() == 64, op is And || op is Or || op is Xor,
            forall|w: W, j: int| #![trigger fv(w, r@[j])] 0 <= j < k ==> (fv(w, r@[j]) == match op { Op::And => fv(w, a@[j]) && fv(w, b@[j]), Op::Or => fv(w, a@[j]) || fv(w, b@[j]), _ => fv(w, a@[j]) != fv(w, b@[j]) }) || fv(w, r@[j]) == w((i, j as u64)),
        decreases 64 - k,
    {
        let (u, v) = (&a[k as usize], &b[k as usize]);
        let f = match op {
            Op::Xor => Some(xor(u, v)),
            Op::And => both(u, v),
            _ => match both(&turned(u, true), &turned(v, true)) { Some(z) => Some(turned(&z, true)), None => None },
        };
        r.push(match f { Some(f) => f, None => one(i, k) });
        k += 1;
    }
    proof {
        assert forall|w: W, x: u64, y: u64| #![trigger bits(w, a@, x), bits(w, b@, y)] bits(w, a@, x) && bits(w, b@, y) && own(w, i, op_val(op, x, y)) implies bits(w, r@, op_val(op, x, y)) by {
            reveal(bits);
            reveal(own);
            assert forall|k: int| 0 <= k < 64 implies fv(w, #[trigger] r@[k]) == bit(op_val(op, x, y), k as u64) by {
                lemma_logic(x, y, k as u64);
                assert(fv(w, a@[k]) == bit(x, k as u64) && fv(w, b@[k]) == bit(y, k as u64));
                assert(w((i, k as u64)) == bit(op_val(op, x, y), k as u64));
            }
        }
    }
    r
}

/// `a` moved up by `c`, or down.
fn shift(a: &Vec<Fm>, c: u64, down: bool) -> (r: Vec<Fm>)
    requires c < 64, a@.len() == 64,
    ensures r@.len() == 64, forall|w: W, x: u64| #[trigger] bits(w, a@, x) ==> bits(w, r@, if down { x >> c } else { x << c }),
{
    let mut r: Vec<Fm> = Vec::with_capacity(64);
    let mut k: u64 = 0;
    while k < 64
        invariant
            k <= 64, r@.len() == k, a@.len() == 64, c < 64,
            forall|w: W, j: int| #![trigger fv(w, r@[j])] 0 <= j < k ==> fv(w, r@[j]) == (if down { j + c < 64 && fv(w, a@[j + c]) } else { j >= c && fv(w, a@[j - c]) }),
        decreases 64 - k,
    {
        let f = if down { if k + c < 64 { copy(&a[(k + c) as usize]) } else { con(false) } } else if k >= c { copy(&a[(k - c) as usize]) } else { con(false) };
        r.push(f);
        k += 1;
    }
    proof {
        assert forall|w: W, x: u64| #[trigger] bits(w, a@, x) implies bits(w, r@, if down { x >> c } else { x << c }) by {
            reveal(bits);
            assert forall|k: int| 0 <= k < 64 implies fv(w, #[trigger] r@[k]) == bit(if down { x >> c } else { x << c }, k as u64) by {
                lemma_moved(x, c, k as u64);
                if down { if k + c < 64 { assert(fv(w, a@[k + c]) == bit(x, (k + c) as u64)); } } else if k >= c { assert(fv(w, a@[k - c]) == bit(x, (k - c) as u64)); }
            }
        }
    }
    r
}

proof fn lemma_twice(x: u64, c: u64, k: u64, s: u64)
    requires s == k + c, s < 64,
    ensures (x >> c) >> k == x >> s,
{
    use vstd::arithmetic::power2::*;
    vstd::bits::lemma_u64_shr_is_div(x, c);
    vstd::bits::lemma_u64_shr_is_div(x >> c, k);
    vstd::bits::lemma_u64_shr_is_div(x, s);
    lemma_pow2_adds(c as nat, k as nat);
    lemma_pow2_pos(c as nat);
    lemma_pow2_pos(k as nat);
    vstd::arithmetic::div_mod::lemma_div_denominator(x as int, pow2(c as nat) as int, pow2(k as nat) as int);
}

proof fn lemma_moved(x: u64, c: u64, k: u64)
    requires c < 64, k < 64,
    ensures
        bit(x >> c, k) == (k + c < 64 && bit(x, (k + c) as u64)),
        bit(x << c, k) == (k >= c && bit(x, (k - c) as u64)),
{
    if k + c < 64 { let s = (k + c) as u64; assert((x >> c) >> k == x >> s) by { lemma_twice(x, c, k, s); } } else {
        assert(((x >> c) >> k) & 1 == 0) by (bit_vector) requires add(k, c) >= 64, k < 64, c < 64;
    }
    if k >= c { let s = (k - c) as u64; assert(((x << c) >> k) & 1 == (x >> s) & 1) by (bit_vector) requires s == sub(k, c), c <= k, k < 64; } else {
        assert(((x << c) >> k) & 1 == 0) by (bit_vector) requires k < c, c < 64;
    }
}

/// The lowest `n` bytes.
fn lows(a: &Vec<Fm>, n: u8) -> (r: Vec<Fm>)
    requires a@.len() == 64,
    ensures r@.len() == 64, forall|w: W, x: u64| #[trigger] bits(w, a@, x) ==> bits(w, r@, (x as nat % bmod(n)) as u64),
{
    let m: u64 = if n == 1 { 0xff } else if n == 2 { 0xffff } else if n == 4 { 0xffff_ffff } else { u64::MAX };
    let z = of_num(m);
    let mut r: Vec<Fm> = Vec::with_capacity(64);
    let mut k: u64 = 0;
    while k < 64
        invariant k <= 64, r@.len() == k, a@.len() == 64, forall|w: W, j: int| #![trigger fv(w, r@[j])] 0 <= j < k ==> fv(w, r@[j]) == (bit(m, j as u64) && fv(w, a@[j])),
        decreases 64 - k,
    {
        r.push(if (m >> k) & 1 == 1 { copy(&a[k as usize]) } else { con(false) });
        k += 1;
    }
    proof {
        assert forall|w: W, x: u64| #[trigger] bits(w, a@, x) implies bits(w, r@, (x as nat % bmod(n)) as u64) by {
            assert(x & 0xff == x % 0x100 && x & 0xffff == x % 0x1_0000 && x & 0xffff_ffff == x % 0x1_0000_0000 && x & 0xffff_ffff_ffff_ffff == x) by (bit_vector);
            vstd::arithmetic::div_mod::lemma_small_mod(x as nat, 0x1_0000_0000_0000_0000);
            assert((x as nat % bmod(n)) as u64 == x & m);
            reveal(bits);
            assert forall|k: int| 0 <= k < 64 implies fv(w, #[trigger] r@[k]) == bit(x & m, k as u64) by { lemma_logic(x, m, k as u64); assert(fv(w, a@[k]) == bit(x, k as u64)); }
        }
    }
    r
}

/// The bits of a number that is at most `h`.
fn cap(a: Vec<Fm>, h: u64) -> (r: Vec<Fm>)
    requires a@.len() == 64,
    ensures r@.len() == 64, forall|w: W, x: u64| #[trigger] bits(w, a@, x) && x <= h ==> bits(w, r@, x),
{
    if h == u64::MAX { return a; }
    let mut r: Vec<Fm> = Vec::with_capacity(64);
    let mut k: u64 = 0;
    while k < 64
        invariant k <= 64, r@.len() == k, a@.len() == 64, forall|w: W, j: int| #![trigger fv(w, r@[j])] 0 <= j < k ==> fv(w, r@[j]) == (h >> (j as u64) != 0 && fv(w, a@[j])),
        decreases 64 - k,
    {
        r.push(if h >> k != 0 { copy(&a[k as usize]) } else { con(false) });
        k += 1;
    }
    proof {
        assert forall|w: W, x: u64| #[trigger] bits(w, a@, x) && x <= h implies bits(w, r@, x) by {
            reveal(bits);
            assert forall|k: int| 0 <= k < 64 implies fv(w, #[trigger] r@[k]) == bit(x, k as u64) by {
                assert(fv(w, a@[k]) == bit(x, k as u64));
                let j = k as u64;
                assert(h >> j == 0 ==> (x >> j) & 1 == 0) by (bit_vector) requires x <= h, j < 64;
            }
        }
    }
    r
}

// ---- sums ----

/// The sum of `x`, `y` and a bit.
spec fn plus(x: u64, y: u64, c: bool) -> u64 { add(add(x, y), if c { 1 } else { 0 }) }

/// The carries into each place of that sum.
spec fn carry(x: u64, y: u64, c: bool) -> u64 { x ^ y ^ plus(x, y, c) }

proof fn lemma_carry(x: u64, y: u64, c: bool, k: u64)
    requires k < 64,
    ensures
        bit(plus(x, y, c), k) == ((bit(x, k) != bit(y, k)) != bit(carry(x, y, c), k)),
        k == 0 ==> bit(carry(x, y, c), k) == c,
        k < 63 ==> bit(carry(x, y, c), (k + 1) as u64) == (bit(x, k) && bit(y, k) || bit(x, k) && bit(carry(x, y, c), k) || bit(y, k) && bit(carry(x, y, c), k)),
{
    let d: u64 = if c { 1 } else { 0 };
    let (s, t) = (plus(x, y, c), carry(x, y, c));
    lemma_logic(x, y, k);
    lemma_logic(x ^ y, s, k);
    assert(((x ^ y ^ add(add(x, y), d)) >> 0) & 1 == d) by (bit_vector) requires d <= 1;
    if k < 63 {
        let g = x & y | x & t | y & t;
        assert(t >> 1 == g & 0x7fff_ffff_ffff_ffff) by {
            assert((x ^ y ^ add(add(x, y), d)) >> 1 == (x & y | x & (x ^ y ^ add(add(x, y), d)) | y & (x ^ y ^ add(add(x, y), d))) & 0x7fff_ffff_ffff_ffff) by (bit_vector) requires d <= 1;
        }
        let j = (k + 1) as u64;
        assert((t >> 1) >> k == t >> j) by (bit_vector) requires j == add(k, 1), k < 63;
        assert(((g & 0x7fff_ffff_ffff_ffff) >> k) & 1 == (g >> k) & 1) by (bit_vector) requires k < 63;
        lemma_logic(x, y, k);
        lemma_logic(x, t, k);
        lemma_logic(y, t, k);
        lemma_logic(x & y, x & t, k);
        lemma_logic(x & y | x & t, y & t, k);
    }
}

/// `a + b + c`, or `a + !b + c` if `inv`. A place whose carry nobody knows is the bit of node `i`, if that is what the sum is.
fn sum(a: &Vec<Fm>, b: &Vec<Fm>, inv: bool, c: bool, i: Option<usize>) -> (r: Option<Vec<Fm>>)
    requires a@.len() == 64, b@.len() == 64,
    ensures
        r matches Some(v) ==> v@.len() == 64 && forall|w: W, x: u64, y: u64| #![trigger bits(w, a@, x), bits(w, b@, y)]
            bits(w, a@, x) && bits(w, b@, y) && (i matches Some(i) ==> own(w, i, plus(x, if inv { !y } else { y }, c))) ==> bits(w, v@, plus(x, if inv { !y } else { y }, c)),
{
    let mut r: Vec<Fm> = Vec::with_capacity(64);
    let mut k: u64 = 0;
    let mut cy = con(c);
    let ghost good = |w: W, x: u64, y: u64| bits(w, a@, x) && bits(w, b@, y) && (i matches Some(i) ==> own(w, i, plus(x, if inv { !y } else { y }, c)));
    proof {
        assert forall|w: W, x: u64, y: u64| #[trigger] good(w, x, y) implies fv(w, cy) == bit(carry(x, if inv { !y } else { y }, c), 0) by { lemma_carry(x, if inv { !y } else { y }, c, 0); }
    }
    let mut lost = false;
    while k < 64
        invariant
            k <= 64, r@.len() == k, a@.len() == 64, b@.len() == 64,
            good == |w: W, x: u64, y: u64| bits(w, a@, x) && bits(w, b@, y) && (i matches Some(i) ==> own(w, i, plus(x, if inv { !y } else { y }, c))),
            lost ==> i is Some,
            forall|w: W, x: u64, y: u64| #[trigger] good(w, x, y) ==> {
                &&& k < 64 && !lost ==> fv(w, cy) == bit(carry(x, if inv { !y } else { y }, c), k)
                &&& forall|j: int| 0 <= j < k ==> fv(w, #[trigger] r@[j]) == bit(plus(x, if inv { !y } else { y }, c), j as u64)
            },
        decreases 64 - k,
    {
        let u = &a[k as usize];
        let v = turned(&b[k as usize], inv);
        let uv = xor(u, &v);
        let ghost (r0, cy0, lost0) = (r@, cy, lost);
        let s = if lost { match i { Some(i) => one(i, k), None => return None } } else { xor(&uv, &cy) };
        // the carry is what the bit of the sum leaves over
        if lost { cy = xor(&uv, &s); }
        let ghost cy1 = cy;
        lost = false;
        match most(u, &v, &cy) { Some(m) => { cy = m; }, None => { if i.is_none() && k < 63 { return None; } lost = i.is_some(); } }
        proof {
            assert forall|w: W, x: u64, y: u64| #[trigger] good(w, x, y) implies ({
                &&& k + 1 < 64 && !lost ==> fv(w, cy) == bit(carry(x, if inv { !y } else { y }, c), (k + 1) as u64)
                &&& forall|j: int| 0 <= j < k + 1 ==> fv(w, #[trigger] r@.push(s)[j]) == bit(plus(x, if inv { !y } else { y }, c), j as u64)
            }) by {
                let y1 = if inv { !y } else { y };
                lemma_carry(x, y1, c, k);
                lemma_logic(y, y, k);
                assert(fv(w, *u) == bit(x, k) && fv(w, b@[k as int]) == bit(y, k)) by { reveal(bits); assert(a@[k as int] == *u); }
                assert(fv(w, v) == bit(y1, k));
                if lost0 { assert(fv(w, s) == bit(plus(x, y1, c), k)) by { reveal(own); assert(w((i->Some_0, k)) == bit(plus(x, y1, c), k)); } }
                assert(fv(w, cy1) == bit(carry(x, y1, c), k));
                assert forall|j: int| 0 <= j < k + 1 implies fv(w, #[trigger] r@.push(s)[j]) == bit(plus(x, y1, c), j as u64) by { if j < k { assert(r@.push(s)[j] == r0[j]); } }
            }
        }
        r.push(s);
        k += 1;
    }
    proof {
        assert forall|w: W, x: u64, y: u64| #![trigger bits(w, a@, x), bits(w, b@, y)] good(w, x, y) implies bits(w, r@, plus(x, if inv { !y } else { y }, c)) by { reveal(bits); }
    }
    Some(r)
}

proof fn lemma_plus(x: u64, y: u64)
    ensures op_val(Op::Add, x, y) == plus(x, y, false), op_val(Op::Sub, x, y) == plus(x, !y, true),
{
    crate::ef_join::lemma_wrap_two(x, y);
    assert(add(add(x, y), 0) == add(x, y) && add(add(x, !y), 1) == sub(x, y)) by (bit_vector);
}

/// `x * (h * 2 + b)` from `x * h`.
proof fn lemma_horner(x: u64, c: u64, k: u64, p: u64)
    requires k < 64, k < 63 ==> p == op_val(Op::Mul, x, c >> ((k + 1) as u64)), k == 63 ==> p == 0,
    ensures op_val(Op::Mul, x, c >> k) == if bit(c, k) { plus(p << 1, x, false) } else { p << 1 },
{
    let h: u64 = if k < 63 { c >> ((k + 1) as u64) } else { 0 };
    let b: u64 = (c >> k) & 1;
    if k < 63 { let j = (k + 1) as u64; assert(c >> k == add(mul(2, c >> j), (c >> k) & 1) && c >> j <= 0x7fff_ffff_ffff_ffff) by (bit_vector) requires j == add(k, 1), k < 63; } else {
        assert(c >> 63 == (c >> 63) & 1) by (bit_vector);
    }
    assert(b <= 1) by { assert((c >> k) & 1 <= 1) by (bit_vector); }
    assert(c >> k == 2 * h + b);
    assert(k == 63 ==> x * h == 0) by (nonlinear_arith) requires k == 63 ==> h == 0;
    assert(p == wrap(x * h));
    crate::tv_rule_msk::lemma_mul_bits(p, 1);
    assert(1u64 << 1 == 2) by (bit_vector);
    assert(p << 1 == wrap(p * 2));
    let m = 0x1_0000_0000_0000_0000int;
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_left(x * h, 2, m);
    assert((x * h) * 2 == x * (2 * h)) by (nonlinear_arith);
    assert(p << 1 == wrap(x * (2 * h)));
    if b == 1 {
        assert(x * (2 * h + 1) == x * (2 * h) + x) by (nonlinear_arith);
        lemma_plus(p << 1, x);
        crate::tv_step_opnd::lemma_add_wrap_l(x * (2 * h), x as int);
    }
}

/// `a * c`, if that is a sum whose carries are known.
fn times(a: &Vec<Fm>, c: u64) -> (r: Option<Vec<Fm>>)
    requires a@.len() == 64,
    ensures r matches Some(v) ==> v@.len() == 64 && forall|w: W, x: u64| #[trigger] bits(w, a@, x) ==> bits(w, v@, op_val(Op::Mul, x, c)),
{
    let mut p = of_num(0);
    let mut k: u64 = 64;
    while k > 0
        invariant
            k <= 64, a@.len() == 64, p@.len() == 64,
            forall|w: W, x: u64| #[trigger] bits(w, a@, x) ==> bits(w, p@, if k < 64 { op_val(Op::Mul, x, c >> k) } else { 0 }),
        decreases k,
    {
        k -= 1;
        let ghost p0 = p@;
        let d = shift(&p, 1, false);
        let ghost d0 = d@;
        let b = (c >> k) & 1 == 1;
        p = if b { sum(&d, a, false, false, None)? } else { d };
        proof {
            assert forall|w: W, x: u64| #[trigger] bits(w, a@, x) implies bits(w, p@, op_val(Op::Mul, x, c >> k)) by {
                let y = if k + 1 < 64 { op_val(Op::Mul, x, c >> ((k + 1) as u64)) } else { 0 };
                assert(bits(w, p0, y));
                assert(bits(w, d0, y << 1));
                lemma_horner(x, c, k, y);
            }
        }
    }
    proof { assert(c >> 0 == c) by (bit_vector); }
    Some(p)
}

/// `op` of two, as node `i`.
fn of_op(op: Op, a: &Vec<Fm>, b: &Vec<Fm>, kb: Option<u64>, i: usize) -> (r: Vec<Fm>)
    requires a@.len() == 64, b@.len() == 64,
    ensures r@.len() == 64, forall|w: W, x: u64, y: u64| #![trigger bits(w, a@, x), bits(w, b@, y)] bits(w, a@, x) && bits(w, b@, y) && (kb matches Some(k) ==> y == k) && own(w, i, op_val(op, x, y)) ==> bits(w, r@, op_val(op, x, y)),
{
    let r = match (op, kb) {
        (Op::And | Op::Or | Op::Xor, _) => return logic(op, a, b, i),
        (Op::Add, _) => sum(a, b, false, false, Some(i)),
        (Op::Sub, _) => sum(a, b, true, true, Some(i)),
        (Op::Mul, Some(k)) => times(a, k),
        (Op::Shl | Op::Shr, Some(k)) => if k < 64 { Some(shift(a, k, matches!(op, Op::Shr))) } else { None },
        _ => None,
    };
    if let Some(v) = r {
        proof {
            assert forall|w: W, x: u64, y: u64| #![trigger bits(w, a@, x), bits(w, b@, y)] bits(w, a@, x) && bits(w, b@, y) && (kb matches Some(k) ==> y == k) && own(w, i, op_val(op, x, y)) implies bits(w, v@, op_val(op, x, y)) by {
                lemma_plus(x, y);
                if y < 64 { crate::tv_dshv::lemma_shl_bits(x, y); }
            }
        }
        return v;
    }
    of_node(i)
}

// ---- terms ----

/// The bits of all nodes, in `q`.
spec fn world(ns: Seq<Node>, q: Rho) -> W { |p: At| bit(val(ns, q, p.0), p.1) }

proof fn lemma_own(ns: Seq<Node>, q: Rho, i: usize)
    ensures own(world(ns, q), i, val(ns, q, i)),
{
    reveal(own);
}

/// What `tab` has of a node is what it is.
#[verifier::opaque]
spec fn right(ns: Seq<Node>, tab: Seq<Vec<Fm>>, q: Rho) -> bool { forall|i: int| 0 <= i < tab.len() ==> (#[trigger] tab[i])@.len() == 0 || tab[i]@.len() == 64 && bits(world(ns, q), tab[i]@, val(ns, q, i as usize)) }

/// `tab` with `v` for node `i`.
fn put(a: &Arena, Ghost(fs): Ghost<Seq<Fact>>, tab: &mut Vec<Vec<Fm>>, i: usize, v: Vec<Fm>)
    requires i < old(tab)@.len(), v@.len() == 64, forall|q: Rho| facts_ok(a.ns@, q, fs) && #[trigger] right(a.ns@, old(tab)@, q) ==> bits(world(a.ns@, q), v@, val(a.ns@, q, i)),
    ensures final(tab)@.len() == old(tab)@.len(), final(tab)@[i as int]@.len() == 64, forall|j: int| 0 <= j < final(tab)@.len() && j != i ==> final(tab)@[j] == old(tab)@[j], forall|q: Rho| facts_ok(a.ns@, q, fs) && right(a.ns@, old(tab)@, q) ==> #[trigger] right(a.ns@, final(tab)@, q),
{
    let ghost t0 = tab@;
    tab.set(i, v);
    proof {
        assert forall|q: Rho| facts_ok(a.ns@, q, fs) && right(a.ns@, t0, q) implies #[trigger] right(a.ns@, tab@, q) by {
            assert(bits(world(a.ns@, q), v@, val(a.ns@, q, i)));
            reveal(right);
            assert forall|j: int| 0 <= j < tab@.len() implies (#[trigger] tab@[j])@.len() == 0 || tab@[j]@.len() == 64 && bits(world(a.ns@, q), tab@[j]@, val(a.ns@, q, j as usize)) by { if j != i { assert(tab@[j] == t0[j]); } }
        }
    }
}

/// The bits of a node, in `tab`, as itself if nothing is known.
fn need(a: &Arena, tab: &mut Vec<Vec<Fm>>, i: usize)
    requires i < old(tab)@.len(), forall|j: int| 0 <= j < old(tab)@.len() ==> (#[trigger] old(tab)@[j])@.len() == 0 || old(tab)@[j]@.len() == 64,
    ensures final(tab)@.len() == old(tab)@.len(), final(tab)@[i as int]@.len() == 64, forall|j: int| 0 <= j < final(tab)@.len() && j != i ==> final(tab)@[j] == old(tab)@[j], forall|q: Rho| right(a.ns@, old(tab)@, q) ==> #[trigger] right(a.ns@, final(tab)@, q),
{
    if tab[i].len() == 0 {
        let v = of_node(i);
        proof {
            assert forall|q: Rho| #[trigger] right(a.ns@, tab@, q) implies bits(world(a.ns@, q), v@, val(a.ns@, q, i)) by { lemma_own(a.ns@, q, i); }
        }
        put(a, Ghost(Seq::empty()), tab, i, v);
    }
}

/// What `t` is made of, children first: its operations and its numbers, and the nodes that are neither. (Whatever is left out is only not known.)
#[verifier::exec_allows_no_decreases_clause]
fn parts(a: &Arena, x: usize, y: usize) -> (r: Option<Vec<usize>>)
    requires a.wf(), a.has(x), a.has(y),
    ensures r matches Some(p) ==> forall|i: int| 0 <= i < p@.len() ==> #[trigger] p@[i] < a.ns@.len(),
{
    let top = if x < y { y } else { x };
    if top == usize::MAX { return None; }
    let mut todo: Vec<usize> = Vec::new();
    let mut seen: Vec<bool> = Vec::new();
    seen.resize(top + 1, false);
    todo.push(x);
    todo.push(y);
    let (mut n, mut ops): (usize, usize) = (0, 0);
    while let Some(i) = todo.pop()
        invariant a.wf(), seen@.len() == top + 1, top < a.ns@.len(), n <= MOST, ops <= n, forall|k: int| 0 <= k < todo@.len() ==> #[trigger] todo@[k] <= top,
    {
        if seen[i] { continue; }
        seen.set(i, true);
        if n >= MOST { return None; }
        n += 1;
        proof { assert(node_ok(a.ns@[i as int], i as int)); }
        match a.ns[i] {
            Node::Bin(op, u, w) => {
                if matches!(op, Op::And | Op::Or | Op::Xor | Op::Shr | Op::Shl) { ops += 1; }
                todo.push(u);
                todo.push(w);
            },
            Node::Low(_, u) => todo.push(u),
            _ => {},
        }
    }
    // two sums have rules of their own
    if ops == 0 { return None; }
    let mut r: Vec<usize> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < seen.len()
        invariant i <= seen@.len(), seen@.len() == top + 1, top < a.ns@.len(), forall|k: int| 0 <= k < r@.len() ==> #[trigger] r@[k] < a.ns@.len(),
        decreases seen@.len() - i,
    {
        if seen[i] { r.push(i); }
        i += 1;
    }
    Some(r)
}

/// How many nodes two terms may have together.
const MOST: usize = 4000;

/// What everything is where whatever is no operation has some value or other, that the facts allow it: two terms that are not equal hardly ever come out the same. (A guess: it says nothing by itself.)
fn some(a: &Arena, fs: &Vec<Fact>, ids: &Vec<usize>, top: usize, seed: u64) -> (r: Vec<u64>)
    requires a.wf(), facts_in(a.ns@, fs@), top < usize::MAX, forall|i: int| 0 <= i < ids@.len() ==> #[trigger] ids@[i] < a.ns@.len(),
    ensures r@.len() == top + 1,
{
    let mut v: Vec<u64> = Vec::new();
    v.resize(top + 1, 0);
    let mut i: usize = 0;
    while i < ids.len()
        invariant a.wf(), facts_in(a.ns@, fs@), top < usize::MAX, forall|i: int| 0 <= i < ids@.len() ==> #[trigger] ids@[i] < a.ns@.len(), v@.len() == top + 1,
        decreases ids.len() - i,
    {
        let k = ids[i];
        i += 1;
        if k > top { continue; }
        proof { assert(node_ok(a.ns@[k as int], k as int)); }
        let z = match a.ns[k] {
            Node::Const(c) => c,
            Node::Bin(op, u, w) => op_x(op, v[u], v[w]),
            Node::Low(n, u) => low_x(n, v[u]),
            Node::Load(n, u) => low_x(n, spread(v[u] ^ n as u64)),
            _ => { let h = range(a, fs, k).1; let z = spread(k as u64 ^ seed); if h == u64::MAX { z } else { z % (h + 1) } },
        };
        v.set(k, z);
    }
    v
}

fn low_x(n: u8, v: u64) -> u64 { if n == 1 { v & 0xff } else if n == 2 { v & 0xffff } else if n == 4 { v & 0xffff_ffff } else { v } }

/// Some number or other for `k`.
fn spread(k: u64) -> u64 {
    let x = k.wrapping_add(1).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    let x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x ^ (x >> 27)
}

/// Of `x == y` as sums, what is left on each side when all that both have is taken away.
fn rest(a: &mut Arena, x: usize, y: usize) -> (r: (usize, usize))
    requires old(a).wf(), old(a).has(x), old(a).has(y),
    ensures
        final(a).wf(), ext(*old(a), *final(a)), final(a).has(r.0), final(a).has(r.1),
        forall|q: Rho| #[trigger] val(final(a).ns@, q, r.0) == val(final(a).ns@, q, r.1) ==> val(old(a).ns@, q, x) == val(old(a).ns@, q, y),
{
    hide(val);
    let ghost a0 = *a;
    let d = diff(a, x, y);
    let (mut p, mut n) = (Lin { ts: Vec::new(), k: d.k }, Lin { ts: Vec::new(), k: 0 });
    let mut i: usize = 0;
    proof { assert(d.ts@.take(0) =~= Seq::<(usize, u64)>::empty()); }
    while i < d.ts.len()
        invariant
            i <= d.ts@.len(), a0.wf(), *a == a0, lin_in(a0.ns@, d), lin_in(a0.ns@, p), lin_in(a0.ns@, n),
            forall|q: Rho| cg(#[trigger] lval(a0.ns@, q, p) - lval(a0.ns@, q, n), d.k + lsum(a0.ns@, q, d.ts@.take(i as int))),
        decreases d.ts@.len() - i,
    {
        let (t, c) = d.ts[i];
        let ghost (p0, n0) = (p, n);
        proof { assert(d.ts@[i as int].0 < a0.ns@.len()); }
        if c < 0x8000_0000_0000_0000 { p.ts.push((t, c)); } else { n.ts.push((t, 0u64.wrapping_sub(c))); }
        proof {
            assert forall|q: Rho| cg(#[trigger] lval(a0.ns@, q, p) - lval(a0.ns@, q, n), d.k + lsum(a0.ns@, q, d.ts@.take(i + 1))) by {
                assert(cg(lval(a0.ns@, q, p0) - lval(a0.ns@, q, n0), d.k + lsum(a0.ns@, q, d.ts@.take(i as int))));
                lemma_side(a0.ns@, q, d.k as int, d.ts@, i as int, p0, n0, p, n);
            }
        }
        i += 1;
    }
    // a constant below 0 is one above it on the other side
    proof { assert(d.ts@.take(i as int) =~= d.ts@); }
    let u = sum_of(a, &p);
    let ghost a1 = *a;
    let w = sum_of(a, &n);
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, u) == val(a.ns@, q, w) implies val(a0.ns@, q, x) == val(a0.ns@, q, y) by {
            lemma_ext_val(a1, *a, q, u);
            lemma_lval_ext(a0, a1, q, n);
            let (vp, vn) = (lval(a0.ns@, q, p), lval(a0.ns@, q, n));
            assert(cg(val(a1.ns@, q, u) as int, vp));
            assert(cg(val(a.ns@, q, w) as int, vn));
            lemma_cg_add(val(a1.ns@, q, u) as int, vp, val(a.ns@, q, w) as int, vn);
            assert(cg(vp - vn, lval(a0.ns@, q, d)));
            assert(cg(lval(a0.ns@, q, d), val(a0.ns@, q, x) - val(a0.ns@, q, y)));
            lemma_zero(val(a0.ns@, q, x), val(a0.ns@, q, y));
        }
    }
    (u, w)
}

/// One more term of a sum, put on the side where its factor is small.
proof fn lemma_side(ns: Seq<Node>, q: Rho, k: int, ts: Seq<(usize, u64)>, i: int, p0: Lin, n0: Lin, p: Lin, n: Lin)
    requires
        0 <= i < ts.len(), cg(lval(ns, q, p0) - lval(ns, q, n0), k + lsum(ns, q, ts.take(i))), p.k == p0.k, n.k == n0.k,
        ts[i].1 < 0x8000_0000_0000_0000 ==> p.ts@ == p0.ts@.push(ts[i]) && n.ts@ == n0.ts@,
        ts[i].1 >= 0x8000_0000_0000_0000 ==> p.ts@ == p0.ts@ && n.ts@ == n0.ts@.push((ts[i].0, 0u64.wrapping_sub(ts[i].1))),
    ensures cg(lval(ns, q, p) - lval(ns, q, n), k + lsum(ns, q, ts.take(i + 1))),
{
    hide(val);
    let (t, c) = ts[i];
    let v = val(ns, q, t) as int;
    let (l, m) = (lval(ns, q, p0) - lval(ns, q, n0), k + lsum(ns, q, ts.take(i)));
    assert(ts.take(i + 1).drop_last() =~= ts.take(i));
    assert(ts.take(i + 1).last() == ts[i]);
    if c < 0x8000_0000_0000_0000 {
        assert(p.ts@.drop_last() =~= p0.ts@);
        lemma_cg_add(l, m, c * v, c * v);
    } else {
        assert(n.ts@.drop_last() =~= n0.ts@);
        let e = md() - c;
        assert(-(e * v) == md() * (-v) + c * v) by (nonlinear_arith) requires e == md() - c;
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(-v, c * v, md());
        lemma_cg_add(l, m, -(e * v), c * v);
        assert(n.ts@.last() == (t, 0u64.wrapping_sub(c)));
        assert(0u64.wrapping_sub(c) == e);
        assert(lval(ns, q, n) == lval(ns, q, n0) + e * v);
    }
}

proof fn lemma_lval_ext(a: Arena, b: Arena, q: Rho, l: Lin)
    requires a.wf(), b.wf(), ext(a, b), lin_in(a.ns@, l),
    ensures lval(b.ns@, q, l) == lval(a.ns@, q, l),
{
    lemma_lsum_ext(a, b, q, l.ts@);
}

/// `x` and `y` are one number, bit by bit: as sums that have the same but for that, or with loads from places that are the same in this way, `fuel` deep.
pub fn by_bits(a: &mut Arena, fs: &Vec<Fact>, x: usize, y: usize, fuel: u8) -> (r: bool)
    requires old(a).wf(), old(a).has(x), old(a).has(y), facts_in(old(a).ns@, fs@),
    ensures final(a).wf(), final(a).ns@ == old(a).ns@, r ==> same(old(a).ns@, fs@, x, y),
    decreases fuel, 1nat,
{
    if x == y { return true; }
    let ids = match parts(a, x, y) { Some(p) => p, None => return false };
    let top = if x < y { y } else { x };
    if top == usize::MAX { return false; }
    let v = some(a, fs, &ids, top, 0);
    if v[x] != v[y] { return false; }
    let v = some(a, fs, &ids, top, 0x5555);
    if v[x] != v[y] { return false; }
    if crate::ef_byte::by_byte(a, x, y) { return true; }
    let ghost a0 = *a;
    let n = a.ns.len();
    if fuel > 0 && (matches!(a.ns[x], Node::Bin(Op::Add | Op::Sub, _, _)) || matches!(a.ns[y], Node::Bin(Op::Add | Op::Sub, _, _))) {
        let (u, w) = rest(a, x, y);
        let ghost a1 = *a;
        proof { crate::tv_cut::lemma_facts_ext(a0, a1, fs@); }
        // (what both had was something)
        let r = (u != x && u != y || w != x && w != y) && by_bits(a, fs, u, w, fuel - 1);
        crate::tv_case::back_to(a, n, Ghost(a0));
        if r {
            proof { assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) implies val(a0.ns@, q, x) == val(a0.ns@, q, y) by { assert(facts_ok(a1.ns@, q, fs@)); assert(val(a1.ns@, q, u) == val(a1.ns@, q, w)); } }
            return true;
        }
    }
    let to = if fuel > 0 { loads(a, fs, &ids, &v, fuel) } else { Vec::new() };
    linear(a, fs, &ids, &to, x, y)
}

/// The loads of `ids` that are the same as one before, with that.
fn loads(a: &mut Arena, fs: &Vec<Fact>, ids: &Vec<usize>, v: &Vec<u64>, fuel: u8) -> (r: Vec<(usize, usize)>)
    requires old(a).wf(), facts_in(old(a).ns@, fs@), forall|i: int| 0 <= i < ids@.len() ==> #[trigger] ids@[i] < old(a).ns@.len(), fuel > 0,
    ensures final(a).wf(), final(a).ns@ == old(a).ns@, forall|i: int| 0 <= i < r@.len() ==> same(old(a).ns@, fs@, #[trigger] r@[i].0, r@[i].1),
    decreases fuel, 0nat,
{
    let ghost a0 = *a;
    let mut r: Vec<(usize, usize)> = Vec::new();
    let mut ls: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < ids.len() && ls.len() < 64
        invariant
            a.wf(), a.ns@ == a0.ns@, a0.wf(), facts_in(a0.ns@, fs@), forall|i: int| 0 <= i < ids@.len() ==> #[trigger] ids@[i] < a0.ns@.len(), fuel > 0,
            forall|i: int| 0 <= i < r@.len() ==> same(a0.ns@, fs@, #[trigger] r@[i].0, r@[i].1), forall|i: int| 0 <= i < ls@.len() ==> #[trigger] ls@[i] < a0.ns@.len(),
        decreases ids.len() - i,
    {
        let k = ids[i];
        i += 1;
        let (n, p) = match a.ns[k] { Node::Load(n, p) => (n, p), _ => continue };
        proof { assert(node_ok(a.ns@[k as int], k as int)); }
        let mut j: usize = 0;
        let mut old = false;
        while j < ls.len() && !old
            invariant
                a.wf(), a.ns@ == a0.ns@, a0.wf(), facts_in(a0.ns@, fs@), fuel > 0, k < a0.ns@.len(), a0.ns@[k as int] == Node::Load(n, p), p < k,
                forall|i: int| 0 <= i < r@.len() ==> same(a0.ns@, fs@, #[trigger] r@[i].0, r@[i].1), forall|i: int| 0 <= i < ls@.len() ==> #[trigger] ls@[i] < a0.ns@.len(),
            decreases ls.len() - j, (if old { 0int } else { 1int }),
        {
            let l = ls[j];
            j += 1;
            let (m, o) = match a.ns[l] { Node::Load(m, o) => (m, o), _ => continue };
            proof { assert(node_ok(a.ns@[l as int], l as int)); }
            if m != n || p >= v.len() || o >= v.len() || v[p] != v[o] { continue; }
            if by_bits(a, fs, p, o, fuel - 1) {
                proof { assert(same(a0.ns@, fs@, k, l)) by { assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) implies val(a0.ns@, q, k) == val(a0.ns@, q, l) by { assert(val(a0.ns@, q, p) == val(a0.ns@, q, o)); } } }
                r.push((k, l));
                old = true;
            }
        }
        if !old { ls.push(k); }
    }
    r
}

/// What `k` is the same as.
fn stands(ns: Ghost<Seq<Node>>, fs: Ghost<Seq<Fact>>, to: &Vec<(usize, usize)>, k: usize) -> (r: usize)
    requires forall|i: int| 0 <= i < to@.len() ==> same(ns@, fs@, #[trigger] to@[i].0, to@[i].1),
    ensures same(ns@, fs@, k, r),
{
    let mut i: usize = 0;
    while i < to.len()
        invariant forall|i: int| 0 <= i < to@.len() ==> same(ns@, fs@, #[trigger] to@[i].0, to@[i].1),
        decreases to.len() - i,
    {
        if to[i].0 == k { return to[i].1; }
        i += 1;
    }
    k
}

fn linear(a: &Arena, fs: &Vec<Fact>, ids: &Vec<usize>, to: &Vec<(usize, usize)>, x: usize, y: usize) -> (r: bool)
    requires a.wf(), a.has(x), a.has(y), facts_in(a.ns@, fs@), forall|i: int| 0 <= i < to@.len() ==> same(a.ns@, fs@, #[trigger] to@[i].0, to@[i].1), forall|i: int| 0 <= i < ids@.len() ==> #[trigger] ids@[i] < a.ns@.len(),
    ensures r ==> same(a.ns@, fs@, x, y),
{
    let top = if x < y { y } else { x };
    if top == usize::MAX { return false; }
    let mut tab: Vec<Vec<Fm>> = Vec::with_capacity(top + 1);
    let mut i: usize = 0;
    while i <= top
        invariant i <= top + 1, tab@.len() == i, top < usize::MAX, forall|j: int| 0 <= j < i ==> (#[trigger] tab@[j])@.len() == 0,
        decreases top + 1 - i,
    {
        tab.push(Vec::new());
        i += 1;
    }
    proof { assert forall|q: Rho| #[trigger] right(a.ns@, tab@, q) by { reveal(right); } }
    let mut i: usize = 0;
    while i < ids.len()
        invariant
            a.wf(), forall|i: int| 0 <= i < ids@.len() ==> #[trigger] ids@[i] < a.ns@.len(), tab@.len() == top + 1, top < usize::MAX,
            facts_in(a.ns@, fs@), forall|i: int| 0 <= i < to@.len() ==> same(a.ns@, fs@, #[trigger] to@[i].0, to@[i].1),
            forall|j: int| 0 <= j < tab@.len() ==> (#[trigger] tab@[j])@.len() == 0 || tab@[j]@.len() == 64,
            forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] right(a.ns@, tab@, q),
        decreases ids.len() - i,
    {
        let k = ids[i];
        i += 1;
        if k > top { continue; }
        step(a, fs, to, &mut tab, k);
    }
    need(a, &mut tab, x);
    need(a, &mut tab, y);
    let mut k: usize = 0;
    while k < 64
        invariant k <= 64, x < tab@.len(), y < tab@.len(), tab@[x as int]@.len() == 64, tab@[y as int]@.len() == 64, forall|w: W, j: int| 0 <= j < k ==> #[trigger] fv(w, tab@[x as int]@[j]) == fv(w, tab@[y as int]@[j]),
        decreases 64 - k,
    {
        if !matches!(apart(&tab[x][k], &tab[y][k]), Some(false)) { return false; }
        k += 1;
    }
    proof {
        assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies val(a.ns@, q, x) == val(a.ns@, q, y) by {
            assert(right(a.ns@, tab@, q));
            reveal(right);
            let w = world(a.ns@, q);
            let (u, v) = (val(a.ns@, q, x), val(a.ns@, q, y));
            assert(bits(w, tab@[x as int]@, u) && bits(w, tab@[y as int]@, v));
            assert forall|k: u64| k < 64 implies #[trigger] bit(u, k) == bit(v, k) by { reveal(bits); assert(fv(w, tab@[x as int]@[k as int]) == fv(w, tab@[y as int]@[k as int])); }
            lemma_eq(u, v, 64);
        }
    }
    true
}

/// Work out node `k`.
fn step(a: &Arena, fs: &Vec<Fact>, to: &Vec<(usize, usize)>, tab: &mut Vec<Vec<Fm>>, k: usize)
    requires
        a.wf(), a.has(k), k < old(tab)@.len(), forall|j: int| 0 <= j < old(tab)@.len() ==> (#[trigger] old(tab)@[j])@.len() == 0 || old(tab)@[j]@.len() == 64,
        forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] right(a.ns@, old(tab)@, q),
        facts_in(a.ns@, fs@), forall|i: int| 0 <= i < to@.len() ==> same(a.ns@, fs@, #[trigger] to@[i].0, to@[i].1),
    ensures
        final(tab)@.len() == old(tab)@.len(), forall|j: int| 0 <= j < final(tab)@.len() ==> (#[trigger] final(tab)@[j])@.len() == 0 || final(tab)@[j]@.len() == 64,
        forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] right(a.ns@, final(tab)@, q),
{
    proof { assert(node_ok(a.ns@[k as int], k as int)); }
    let v = match a.ns[k] {
        Node::Const(c) => of_num(c),
        Node::Bin(op, u, w) => {
            need(a, tab, u);
            need(a, tab, w);
            let c = as_const(a, w);
            let v = of_op(op, &tab[u], &tab[w], c, k);
            proof {
                assert forall|q: Rho| #[trigger] right(a.ns@, tab@, q) implies bits(world(a.ns@, q), v@, val(a.ns@, q, k)) by {
                    lemma_own(a.ns@, q, k);
                    reveal(right);
                    let (x, y) = (val(a.ns@, q, u), val(a.ns@, q, w));
                    assert(bits(world(a.ns@, q), tab@[u as int]@, x) && bits(world(a.ns@, q), tab@[w as int]@, y));
                    assert(val(a.ns@, q, k) == op_val(op, x, y));
                    if let Some(c) = c { lemma_node_const(*a, w, c); }
                }
            }
            v
        },
        Node::Low(n, u) => {
            need(a, tab, u);
            let v = lows(&tab[u], n);
            proof {
                assert forall|q: Rho| #[trigger] right(a.ns@, tab@, q) implies bits(world(a.ns@, q), v@, val(a.ns@, q, k)) by {
                    reveal(right);
                    assert(bits(world(a.ns@, q), tab@[u as int]@, val(a.ns@, q, u)));
                    assert(val(a.ns@, q, k) == (val(a.ns@, q, u) as nat % bmod(n)) as u64);
                }
            }
            v
        },
        _ => {
            let j = stands(Ghost(a.ns@), Ghost(fs@), to, k);
            let h = range(a, fs, k).1;
            let v = cap(of_node(j), h);
            proof { assert forall|q: Rho| facts_ok(a.ns@, q, fs@) && #[trigger] right(a.ns@, tab@, q) implies bits(world(a.ns@, q), v@, val(a.ns@, q, k)) by { lemma_own(a.ns@, q, j); } }
            v
        },
    };
    put(a, Ghost(fs@), tab, k, v);
}

} // verus!
