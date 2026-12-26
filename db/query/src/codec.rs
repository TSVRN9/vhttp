//! The byte encoding of rows and keys: `enc_vals` is injective and carries `val::row_cmp` to `val::bytes_cmp`, so the
//! store's byte order is the value order (as FoundationDB's tuple layer and CockroachDB's key encoding do).
//!
//! NULL is 01; a boolean 02 then 00 or 01; an integer 03 then its offset-binary value, 8 bytes big-endian; text 04, its
//! bytes with 00 written 00 FF, then 00 01. A sequence is the concatenation.
use crate::val::*;
#[cfg(verus_only)]
use core::cmp::Ordering;
use vstd::prelude::*;

verus! {

pub open spec fn pow256(k: nat) -> nat
    decreases k,
{
    if k == 0 {
        1
    } else {
        256 * pow256((k - 1) as nat)
    }
}

/// `n` in `k` bytes, big-endian.
pub open spec fn be(n: nat, k: nat) -> Seq<u8>
    decreases k,
{
    if k == 0 {
        Seq::empty()
    } else {
        be(n / 256, (k - 1) as nat).push((n % 256) as u8)
    }
}

pub open spec fn off(i: i64) -> nat {
    (i + 0x8000_0000_0000_0000) as nat
}

pub open spec fn esc(t: Seq<u8>) -> Seq<u8>
    decreases t.len(),
{
    if t.len() == 0 {
        seq![0u8, 1u8]
    } else if t[0] == 0 {
        seq![0u8, 255u8] + esc(t.skip(1))
    } else {
        seq![t[0]] + esc(t.skip(1))
    }
}

pub open spec fn enc_val(v: SVal) -> Seq<u8> {
    match v {
        Val::Null => seq![1u8],
        Val::Bool(b) => seq![2u8, if b { 1u8 } else { 0u8 }],
        Val::Int(i) => seq![3u8] + be(off(i), 8),
        Val::Text(t) => seq![4u8] + esc(t),
    }
}

pub open spec fn enc_vals(s: SRow) -> Seq<u8>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        enc_val(s[0]) + enc_vals(s.skip(1))
    }
}

// ---- order ----

/// A common prefix does not matter.
pub proof fn lemma_prefix(p: Seq<u8>, a: Seq<u8>, b: Seq<u8>)
    ensures
        bytes_cmp(p + a, p + b) == bytes_cmp(a, b),
    decreases p.len(),
{
    if p.len() == 0 {
        assert(p + a =~= a);
        assert(p + b =~= b);
    } else {
        lemma_prefix(p.skip(1), a, b);
        assert((p + a).skip(1) =~= p.skip(1) + a);
        assert((p + b).skip(1) =~= p.skip(1) + b);
    }
}

proof fn lemma_be_order(n: nat, m: nat, k: nat, s: Seq<u8>, t: Seq<u8>)
    requires
        n < m < pow256(k),
    ensures
        bytes_lt(be(n, k) + s, be(m, k) + t),
    decreases k,
{
    reveal_with_fuel(pow256, 2);
    if k > 0 {
        let j = (k - 1) as nat;
        let s1 = seq![(n % 256) as u8] + s;
        let t1 = seq![(m % 256) as u8] + t;
        assert(be(n, k) + s =~= be(n / 256, j) + s1);
        assert(be(m, k) + t =~= be(m / 256, j) + t1);
        if n / 256 < m / 256 {
            lemma_be_order(n / 256, m / 256, j, s1, t1);
        } else {
            lemma_prefix(be(n / 256, j), s1, t1);
            assert(s1[0] < t1[0]);
        }
    }
}

proof fn lemma_esc_order(a: Seq<u8>, b: Seq<u8>, s: Seq<u8>, t: Seq<u8>)
    requires
        bytes_lt(a, b),
    ensures
        bytes_lt(esc(a) + s, esc(b) + t),
    decreases a.len(),
{
    reveal_with_fuel(bytes_cmp, 3);
    let x = esc(a) + s;
    let y = esc(b) + t;
    if a.len() == 0 {
        if b[0] == 0 {
            assert(x[0] == 0 && x[1] == 1 && y[0] == 0 && y[1] == 255);
            assert(x.skip(1)[0] == 1 && y.skip(1)[0] == 255);
        } else {
            assert(x[0] == 0 && y[0] == b[0]);
        }
    } else if a[0] == b[0] {
        lemma_esc_order(a.skip(1), b.skip(1), s, t);
        let p = if a[0] == 0 { seq![0u8, 255u8] } else { seq![a[0]] };
        assert(x =~= p + (esc(a.skip(1)) + s));
        assert(y =~= p + (esc(b.skip(1)) + t));
        lemma_prefix(p, esc(a.skip(1)) + s, esc(b.skip(1)) + t);
    } else {
        assert(x[0] == a[0] && y[0] == b[0]);
    }
}

/// A first byte that both have does not matter.
proof fn lemma_tag(g: u8, a: Seq<u8>, b: Seq<u8>, x: Seq<u8>, y: Seq<u8>)
    requires
        bytes_lt(a, b),
        x == seq![g] + a,
        y == seq![g] + b,
    ensures
        bytes_lt(x, y),
{
    lemma_prefix(seq![g], a, b);
}

/// The smaller first byte comes first.
proof fn lemma_first(x: Seq<u8>, y: Seq<u8>)
    requires
        x.len() > 0,
        y.len() > 0,
        x[0] < y[0],
    ensures
        bytes_lt(x, y),
{
}

#[verifier::spinoff_prover]
proof fn lemma_enc_int_order(p: i64, q: i64, s: Seq<u8>, t: Seq<u8>)
    requires
        p < q,
    ensures
        bytes_lt(enc_val(Val::Int(p)) + s, enc_val(Val::Int(q)) + t),
{
    hide(bytes_cmp);
    hide(be);
    let x = enc_val(Val::Int(p)) + s;
    let y = enc_val(Val::Int(q)) + t;
    assert(pow256(8) == 0x1_0000_0000_0000_0000) by (compute);
    lemma_be_order(off(p), off(q), 8, s, t);
    assert(x =~= seq![3u8] + (be(off(p), 8) + s));
    assert(y =~= seq![3u8] + (be(off(q), 8) + t));
    lemma_tag(3, be(off(p), 8) + s, be(off(q), 8) + t, x, y);
}

#[verifier::spinoff_prover]
proof fn lemma_enc_text_order(p: Seq<u8>, q: Seq<u8>, s: Seq<u8>, t: Seq<u8>)
    requires
        bytes_lt(p, q),
    ensures
        bytes_lt(enc_val(Val::Text(p)) + s, enc_val(Val::Text(q)) + t),
{
    hide(bytes_cmp);
    hide(esc);
    let x = enc_val(Val::Text(p)) + s;
    let y = enc_val(Val::Text(q)) + t;
    lemma_esc_order(p, q, s, t);
    assert(x =~= seq![4u8] + (esc(p) + s));
    assert(y =~= seq![4u8] + (esc(q) + t));
    lemma_tag(4, esc(p) + s, esc(q) + t, x, y);
}

#[verifier::spinoff_prover]
pub proof fn lemma_enc_val_order(a: SVal, b: SVal, s: Seq<u8>, t: Seq<u8>)
    requires
        val_cmp(a, b) == Ordering::Less,
    ensures
        bytes_lt(enc_val(a) + s, enc_val(b) + t),
{
    hide(bytes_cmp);
    hide(esc);
    hide(be);
    let x = enc_val(a) + s;
    let y = enc_val(b) + t;
    match (a, b) {
        (Val::Bool(p), Val::Bool(q)) => {
            let g = x[0];
            assert(x =~= seq![g] + x.skip(1));
            assert(y =~= seq![g] + y.skip(1));
            assert(x.skip(1)[0] == 0 && y.skip(1)[0] == 1);
            lemma_first(x.skip(1), y.skip(1));
            lemma_tag(g, x.skip(1), y.skip(1), x, y);
        },
        (Val::Int(p), Val::Int(q)) => {
            lemma_enc_int_order(p, q, s, t);
        },
        (Val::Text(p), Val::Text(q)) => {
            lemma_enc_text_order(p, q, s, t);
        },
        _ => {
            assert(x[0] == rank(a) + 1);
            assert(y[0] == rank(b) + 1);
            lemma_first(x, y);
        },
    }
}

proof fn lemma_enc_lt(a: SRow, b: SRow)
    requires
        row_lt(a, b),
    ensures
        bytes_lt(enc_vals(a), enc_vals(b)),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(enc_val(b[0]).len() > 0);
    } else {
        lemma_val_eq(a[0], b[0]);
        if a[0] == b[0] {
            lemma_enc_lt(a.skip(1), b.skip(1));
            lemma_prefix(enc_val(a[0]), enc_vals(a.skip(1)), enc_vals(b.skip(1)));
        } else {
            lemma_enc_val_order(a[0], b[0], enc_vals(a.skip(1)), enc_vals(b.skip(1)));
        }
    }
}

/// The encoding is an order embedding; in particular it is injective.
pub proof fn lemma_enc_cmp(a: SRow, b: SRow)
    ensures
        bytes_cmp(enc_vals(a), enc_vals(b)) == row_cmp(a, b),
        enc_vals(a) == enc_vals(b) <==> a == b,
{
    lemma_row_eq(a, b);
    lemma_bytes_eq(enc_vals(a), enc_vals(b));
    lemma_row_flip(a, b);
    lemma_bytes_flip(enc_vals(a), enc_vals(b));
    if row_lt(a, b) {
        lemma_enc_lt(a, b);
    } else if row_lt(b, a) {
        lemma_enc_lt(b, a);
    }
}

pub proof fn lemma_enc_vals_add(a: SRow, b: SRow)
    ensures
        enc_vals(a + b) == enc_vals(a) + enc_vals(b),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
        assert(enc_vals(a) + enc_vals(b) =~= enc_vals(b));
    } else {
        lemma_enc_vals_add(a.skip(1), b);
        assert((a + b).skip(1) =~= a.skip(1) + b);
        assert(enc_vals(a + b) =~= enc_vals(a) + enc_vals(b));
    }
}

// ---- encoder ----

fn push_be8(out: &mut Vec<u8>, n: u64)
    ensures
        final(out)@ == old(out)@ + be(n as nat, 8),
{
    let ghost o = out@;
    assert(n >> 63 >> 1 == 0) by (bit_vector);
    assert(o + be(0, 0) =~= o);
    let mut i: u32 = 0;
    while i < 8
        invariant
            i <= 8,
            out@ == o + be(if i == 0 { 0 } else { (n >> ((64 - 8 * i) as u64)) as nat }, i as nat),
        decreases 8 - i,
    {
        let s: u64 = (56 - 8 * i) as u64;
        let x = n >> s;
        let ghost prev = out@;
        out.push((x & 0xff) as u8);
        proof {
            let i2 = i as u64;
            assert(x & 0xff == x % 256) by (bit_vector);
            if i > 0 {
                assert((n >> ((56 - 8 * i2) as u64)) / 256 == n >> ((64 - 8 * i2) as u64)) by (bit_vector)
                    requires
                        0 < i2 < 8,
                ;
            } else {
                assert((n >> 56) / 256 == 0) by (bit_vector);
            }
            let hi: nat = if i == 0 { 0 } else { (n >> ((64 - 8 * i) as u64)) as nat };
            assert(be(x as nat, (i + 1) as nat) == be(hi, i as nat).push((x % 256) as u8));
            assert(out@ =~= o + be(x as nat, (i + 1) as nat));
        }
        i += 1;
    }
    assert(n >> 0 == n) by (bit_vector);
}

/// Bytes that are not 0 stand for themselves.
proof fn lemma_esc_run(t: Seq<u8>, k: int)
    requires
        0 <= k <= t.len(),
        forall|i: int| 0 <= i < k ==> #[trigger] t[i] != 0,
    ensures
        esc(t) == t.take(k) + esc(t.skip(k)),
    decreases k,
{
    if k == 0 {
        assert(t.skip(0) =~= t);
        assert(t.take(0) + esc(t) =~= esc(t));
    } else {
        let u = t.skip(1);
        assert forall|i: int| 0 <= i < k - 1 implies #[trigger] u[i] != 0 by {
            assert(u[i] == t[i + 1]);
        }
        assert(t[0] != 0);
        lemma_esc_run(u, k - 1);
        assert(u.skip(k - 1) =~= t.skip(k));
        assert(seq![t[0]] + (u.take(k - 1) + esc(t.skip(k))) =~= t.take(k) + esc(t.skip(k)));
    }
}

/// Before its first 0 a code holds the text itself, and there is a 0.
proof fn lemma_unesc_run(w: Seq<u8>, t: Seq<u8>, rest: Seq<u8>, k: int)
    requires
        w == esc(t) + rest,
        0 <= k <= w.len(),
        forall|i: int| 0 <= i < k ==> #[trigger] w[i] != 0,
    ensures
        k <= t.len(),
        k < w.len(),
        w.take(k) == t.take(k),
        w.skip(k) == esc(t.skip(k)) + rest,
        forall|i: int| 0 <= i < k ==> #[trigger] t[i] != 0,
    decreases k,
{
    assert(esc(t).len() > 0);
    if k == 0 {
        assert(w.skip(0) =~= w);
        assert(t.skip(0) =~= t);
        assert(w.take(0) =~= t.take(0));
    } else {
        assert(w[0] == esc(t)[0] && w[0] != 0);
        let (v, u) = (w.skip(1), t.skip(1));
        assert(v =~= esc(u) + rest);
        assert forall|i: int| 0 <= i < k - 1 implies #[trigger] v[i] != 0 by {
            assert(v[i] == w[i + 1]);
        }
        lemma_unesc_run(v, u, rest, k - 1);
        assert(w =~= seq![t[0]] + v);
        assert(w.take(k) =~= seq![t[0]] + v.take(k - 1));
        assert(t.take(k) =~= seq![t[0]] + u.take(k - 1));
        assert(w.skip(k) =~= v.skip(k - 1));
        assert(t.skip(k) =~= u.skip(k - 1));
        assert forall|i: int| 0 <= i < k implies #[trigger] t[i] != 0 by {
            if i > 0 {
                assert(u[i - 1] == t[i]);
            }
        }
    }
}

/// The first 0 at or after `p`, or the end.
fn zero_at(b: &[u8], p: usize) -> (e: usize)
    requires
        p <= b@.len(),
    ensures
        p <= e <= b@.len(),
        forall|i: int| p <= i < e ==> #[trigger] b@[i] != 0,
        e < b@.len() ==> b@[e as int] == 0,
{
    let mut e = p;
    while e < b.len() && b[e] != 0
        invariant
            p <= e <= b@.len(),
            forall|i: int| p <= i < e ==> #[trigger] b@[i] != 0,
        ensures
            e < b@.len() ==> b@[e as int] == 0,
        decreases b@.len() - e,
    {
        e += 1;
    }
    e
}

fn push_esc(out: &mut Vec<u8>, t: &[u8])
    ensures
        final(out)@ == old(out)@ + esc(t@),
{
    let ghost o = out@;
    let mut i = 0;
    assert(t@.skip(0) =~= t@);
    loop
        invariant
            i <= t@.len(),
            o == old(out)@,
            o + esc(t@) == out@ + esc(t@.skip(i as int)),
        decreases t@.len() - i,
    {
        let e = zero_at(t, i);
        let ghost r = t@.skip(i as int);
        let ghost prev = out@;
        out.extend_from_slice(vstd::slice::slice_subrange(t, i, e));
        proof {
            assert forall|j: int| 0 <= j < e - i implies #[trigger] r[j] != 0 by {
                assert(r[j] == t@[i + j]);
            }
            lemma_esc_run(r, e - i);
            assert(r.take(e - i) =~= t@.subrange(i as int, e as int));
            assert(r.skip(e - i) =~= t@.skip(e as int));
            assert(prev + esc(r) =~= out@ + esc(t@.skip(e as int)));
        }
        let ghost prev = out@;
        out.push(0);
        if e == t.len() {
            out.push(1);
            assert(t@.skip(e as int).len() == 0);
            assert(esc(t@.skip(e as int)) == seq![0u8, 1u8]);
            assert(prev + seq![0u8, 1u8] == o + esc(t@));
            assert(out@ =~= prev + seq![0u8, 1u8]);
            return;
        }
        out.push(255);
        proof {
            let r = t@.skip(e as int);
            assert(r[0] == 0);
            assert(r.skip(1) =~= t@.skip(e + 1));
            assert(prev + esc(r) =~= out@ + esc(r.skip(1)));
        }
        i = e + 1;
    }
}

/// `i + 2^63`.
fn off_exec(i: i64) -> (r: u64)
    ensures
        r == off(i),
{
    (i as i128 + 0x8000_0000_0000_0000) as u64
}

pub fn push_val(out: &mut Vec<u8>, v: &Value)
    ensures
        final(out)@ == old(out)@ + enc_val(v@),
{
    let ghost o = out@;
    match v {
        Val::Null => {
            out.push(1);
        },
        Val::Bool(b) => {
            out.push(2);
            out.push(if *b { 1 } else { 0 });
        },
        Val::Int(i) => {
            out.push(3);
            push_be8(out, off_exec(*i));
        },
        Val::Text(t) => {
            out.push(4);
            push_esc(out, t.as_slice());
        },
    }
    assert(out@ =~= o + enc_val(v@));
}

/// Appends the encoding of the values `s[from..]`.
pub fn push_vals(out: &mut Vec<u8>, s: &Vec<Value>)
    ensures
        final(out)@ == old(out)@ + enc_vals(vals(s@)),
{
    let ghost o = out@;
    let ghost w = vals(s@);
    let mut i = 0;
    assert(w.skip(0) =~= w);
    while i < s.len()
        invariant
            i <= s@.len(),
            w == vals(s@),
            o + enc_vals(w) == out@ + enc_vals(w.skip(i as int)),
        decreases s@.len() - i,
    {
        let ghost prev = out@;
        push_val(out, &s[i]);
        proof {
            let r = w.skip(i as int);
            assert(r.skip(1) =~= w.skip(i + 1));
            assert(r[0] == s@[i as int]@);
            assert(prev + enc_vals(r) =~= out@ + enc_vals(r.skip(1)));
        }
        i += 1;
    }
    assert(out@ + enc_vals(w.skip(i as int)) =~= out@);
}

pub fn encode(s: &Vec<Value>) -> (r: Vec<u8>)
    ensures
        r@ == enc_vals(vals(s@)),
{
    let mut out = Vec::new();
    push_vals(&mut out, s);
    assert(Seq::<u8>::empty() + enc_vals(vals(s@)) =~= enc_vals(vals(s@)));
    out
}

// ---- decoder ----

pub proof fn lemma_be_len(n: nat, k: nat)
    ensures
        be(n, k).len() == k,
    decreases k,
{
    if k > 0 {
        lemma_be_len(n / 256, (k - 1) as nat);
    }
}

/// The first `j` of `k` bytes are the number without its `k - j` low bytes.
spec fn shr8(n: nat, j: nat) -> nat
    decreases j,
{
    if j == 0 {
        n
    } else {
        shr8(n / 256, (j - 1) as nat)
    }
}

proof fn lemma_shr8(n: nat, j: nat)
    ensures
        shr8(n, j + 1) == shr8(n, j) / 256,
    decreases j,
{
    reveal_with_fuel(shr8, 2);
    if j > 0 {
        lemma_shr8(n / 256, (j - 1) as nat);
    }
}

proof fn lemma_be_at(n: nat, k: nat, i: int)
    requires
        0 <= i < k,
    ensures
        be(n, k).len() == k,
        be(n, k)[i] == shr8(n, (k - 1 - i) as nat) % 256,
    decreases k,
{
    lemma_be_len(n, k);
    lemma_be_len(n / 256, (k - 1) as nat);
    if i < k - 1 {
        lemma_be_at(n / 256, (k - 1) as nat, i);
    }
}

fn read_be8(b: &[u8], p: usize, Ghost(n): Ghost<nat>, Ghost(rest): Ghost<Seq<u8>>) -> (r: u64)
    requires
        p <= b@.len(),
        n < 0x1_0000_0000_0000_0000,
        b@.skip(p as int) == be(n, 8) + rest,
    ensures
        r == n,
        p + 8 <= b@.len(),
        b@.skip(p + 8) == rest,
{
    proof {
        lemma_be_len(n, 8);
        assert(b@.skip(p as int).len() == 8 + rest.len());
        assert(b@.skip(p + 8) =~= b@.skip(p as int).skip(8));
        assert((be(n, 8) + rest).skip(8) =~= rest);
        reveal_with_fuel(shr8, 10);
        assert(shr8(n, 8) == 0);
    }
    let mut r: u64 = 0;
    let mut i: usize = 0;
    let _len = b.len();
    while i < 8
        invariant
            _len == b@.len(),
            i <= 8,
            p + 8 <= b@.len(),
            n < 0x1_0000_0000_0000_0000,
            b@.skip(p as int) == be(n, 8) + rest,
            r == shr8(n, (8 - i) as nat),
        decreases 8 - i,
    {
        proof {
            lemma_be_at(n, 8, i as int);
            lemma_shr8(n, (7 - i) as nat);
            assert(b@[p + i] == b@.skip(p as int)[i as int]);
            let m = shr8(n, (7 - i) as nat);
            assert(m / 256 == r && m % 256 == b@[p + i]);
            assert(m == r * 256 + b@[p + i]);
            lemma_shr8_le(n, (7 - i) as nat);
        }
        r = r * 256 + b[p + i] as u64;
        i += 1;
    }
    r
}

proof fn lemma_shr8_le(n: nat, j: nat)
    ensures
        shr8(n, j) <= n,
    decreases j,
{
    if j > 0 {
        lemma_shr8_le(n / 256, (j - 1) as nat);
    }
}

fn read_esc(b: &[u8], p: usize, Ghost(t): Ghost<Seq<u8>>, Ghost(rest): Ghost<Seq<u8>>) -> (r: (Vec<u8>, usize))
    requires
        p <= b@.len(),
        b@.skip(p as int) == esc(t) + rest,
    ensures
        r.0@ == t,
        p < r.1 <= b@.len(),
        b@.skip(r.1 as int) == rest,
{
    let mut out: Vec<u8> = Vec::new();
    let mut q = p;
    let _len = b.len();
    assert(t.skip(0) =~= t);
    loop
        invariant
            _len == b@.len(),
            p <= q <= b@.len(),
            out@.len() <= t.len(),
            out@ == t.take(out@.len() as int),
            b@.skip(q as int) == esc(t.skip(out@.len() as int)) + rest,
        decreases t.len() - out@.len(),
    {
        let ghost u = t.skip(out@.len() as int);
        let ghost w = b@.skip(q as int);
        let e = zero_at(b, q);
        let ghost n = out@.len() + (e - q);
        proof {
            assert forall|i: int| 0 <= i < e - q implies #[trigger] w[i] != 0 by {
                assert(w[i] == b@[q + i]);
            }
            lemma_unesc_run(w, u, rest, e - q);
            assert(w.take(e - q) =~= b@.subrange(q as int, e as int));
            assert(u.skip(e - q) =~= t.skip(n));
            assert(w.skip(e - q) =~= b@.skip(e as int));
            assert(t.take(n) =~= out@ + u.take(e - q));
        }
        out.extend_from_slice(vstd::slice::slice_subrange(b, q, e));
        let ghost u = t.skip(n);
        let ghost w = b@.skip(e as int);
        proof {
            assert(out@ =~= t.take(n));
            assert(w.len() == esc(u).len() + rest.len());
            assert(w.len() == b@.len() - e);
            assert(esc(u).len() > 0);
            assert(w[0] == b@[e as int] && w[0] == esc(u)[0]);
            assert(u.len() == 0 || u[0] == 0);
            assert(esc(u).len() >= 2);
            assert(w[1] == b@[e + 1] && w[1] == esc(u)[1]);
        }
        if b[e + 1] == 1 {
            assert(u.len() == 0);
            assert(t.take(n) =~= t);
            assert(b@.skip(e + 2) =~= w.skip(2));
            assert((esc(u) + rest).skip(2) =~= rest);
            return (out, e + 2);
        }
        assert(u.len() > 0 && u[0] == 0);
        assert(b@.skip(e + 2) =~= w.skip(2));
        assert((esc(u) + rest).skip(2) =~= esc(u.skip(1)) + rest);
        q = e + 2;
        out.push(0);
        assert(u.skip(1) =~= t.skip(n + 1));
        assert(out@ =~= t.take(n + 1));
    }
}

/// Reads the value `v` back from its encoding.
pub fn read_val(b: &[u8], p: usize, Ghost(v): Ghost<SVal>, Ghost(rest): Ghost<Seq<u8>>) -> (r: (Value, usize))
    requires
        p <= b@.len(),
        b@.skip(p as int) == enc_val(v) + rest,
    ensures
        r.0@ == v,
        p < r.1 <= b@.len(),
        b@.skip(r.1 as int) == rest,
{
    let ghost w = b@.skip(p as int);
    assert(w.len() == enc_val(v).len() + rest.len());
    assert(w[0] == enc_val(v)[0]);
    let tag = b[p];
    assert(tag == w[0]);
    assert(b@.skip(p + 1) =~= w.skip(1));
    if tag == 1 {
        assert(w.skip(1) =~= rest);
        (Val::Null, p + 1)
    } else if tag == 2 {
        assert(w[1] == enc_val(v)[1]);
        assert(b@[p + 1] == w[1]);
        assert(b@.skip(p + 2) =~= w.skip(2));
        assert(w.skip(2) =~= rest);
        (Val::Bool(b[p + 1] == 1), p + 2)
    } else if tag == 3 {
        let ghost i = v->Int_0;
        assert(w.skip(1) =~= be(off(i), 8) + rest);
        let n = read_be8(b, p + 1, Ghost(off(i)), Ghost(rest));
        (Val::Int((n as i128 - 0x8000_0000_0000_0000) as i64), p + 9)
    } else {
        let ghost t = v->Text_0;
        assert(w.skip(1) =~= esc(t) + rest);
        let (t2, q) = read_esc(b, p + 1, Ghost(t), Ghost(rest));
        (Val::Text(t2), q)
    }
}

/// Reads the row `row` back from its encoding.
pub fn decode(b: &[u8], Ghost(row): Ghost<SRow>) -> (r: Vec<Value>)
    requires
        b@ == enc_vals(row),
    ensures
        vals(r@) == row,
        r@.len() == row.len(),
{
    let mut out: Vec<Value> = Vec::new();
    let mut p = 0;
    assert(b@.skip(0) =~= b@);
    assert(row.skip(0) =~= row);
    while p < b.len()
        invariant
            p <= b@.len(),
            out@.len() <= row.len(),
            forall|i: int| 0 <= i < out@.len() ==> #[trigger] out@[i]@ == row[i],
            b@.skip(p as int) == enc_vals(row.skip(out@.len() as int)),
        decreases b@.len() - p,
    {
        let ghost n = out@.len() as int;
        let ghost u = row.skip(n);
        assert(b@.skip(p as int).len() > 0);
        assert(u[0] == row[n]);
        assert(u.skip(1) =~= row.skip(n + 1));
        let (v, q) = read_val(b, p, Ghost(u[0]), Ghost(enc_vals(u.skip(1))));
        out.push(v);
        p = q;
    }
    proof {
        let u = row.skip(out@.len() as int);
        if u.len() > 0 {
            assert(enc_val(u[0]).len() > 0);
        }
        assert(vals(out@) =~= row);
    }
    out
}

} // verus!
