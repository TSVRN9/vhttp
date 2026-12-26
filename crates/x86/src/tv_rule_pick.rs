//! **Choice and majority, bit by bit.** `(e & f) ^ (!e & g)` picks `f` or `g` by the bits of `e`, and MIR of SHA-256 has it so; LLVM adds the two halves to a sum one by one, since no bit is in both. The
//! bits that two of three words have in common, `(a & b) ^ (a & c) ^ (b & c)`, it works out as `(a & (b ^ c)) ^ (b & c)`. Each has one form here. (Of `!(x + k)` it makes one subtraction, `mask - k - x`.)
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

proof fn lemma_sub(k: u64, x: u64)
    ensures op_val(Op::Sub, k, x) == sub(k, x),
{
    assert(sub(k, x) == if k >= x { (k - x) as u64 } else { (k - x + 0x1_0000_0000_0000_0000) as u64 }) by (bit_vector);
    if k < x { vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(k - x, 0x1_0000_0000_0000_0000, -1, k - x + 0x1_0000_0000_0000_0000); } else { vstd::arithmetic::div_mod::lemma_small_mod((k - x) as nat, 0x1_0000_0000_0000_0000); }
}

proof fn lemma_upset(n: u8, x: u64)
    requires n == 1 || n == 2 || n == 4,
    ensures op_val(Op::Sub, mask_of_spec(n), x) as nat % bmod(n) == op_val(Op::Xor, (x as nat % bmod(n)) as u64, mask_of_spec(n)),
{
    lemma_sub(mask_of_spec(n), x);
    if n == 1 { assert(sub(0xff, x) % 0x100 == (x % 0x100) ^ 0xff) by (bit_vector); }
    else if n == 2 { assert(sub(0xffff, x) % 0x1_0000 == (x % 0x1_0000) ^ 0xffff) by (bit_vector); }
    else { assert(sub(0xffff_ffff, x) % 0x1_0000_0000 == (x % 0x1_0000_0000) ^ 0xffff_ffff) by (bit_vector); }
}

/// The facts have `x`, or what it is the low bytes of, below another term: then it is a count, and `mask - x` a step of a difference that has its bounds.
fn counts(a: &Arena, fs: &Vec<Fact>, x: usize) -> bool
    requires a.wf(), a.has(x), facts_in(a.ns@, fs@),
{
    let y = match a.ns[x] { Node::Low(_, y) => y, _ => x };
    let mut j: usize = 0;
    while j < fs.len()
        invariant a.wf(), facts_in(a.ns@, fs@),
        decreases fs.len() - j,
    {
        let f = fs[j];
        proof { assert(fs@[j as int].t < a.ns@.len()); assert(node_ok(a.ns@[f.t as int], f.t as int)); }
        if f.v == 1 { if let Node::Bin(Op::Lt, u, w) = a.ns[f.t] { if (u == x || u == y) && as_const(a, w).is_none() { return true; } } }
        j += 1;
    }
    false
}

/// The low `n` bytes of `mask - x` are those of `x`, turned over.
fn upset(a: &mut Arena, fs: &Vec<Fact>, i: usize) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(i), facts_in(old(a).ns@, fs@),
    ensures r is None ==> *final(a) == *old(a), r matches Some(r) ==> grew(*old(a), *final(a), r) && forall|q: Rho| facts_ok(old(a).ns@, q, fs@) ==> #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
{
    let ghost a0 = *a;
    proof { assert(node_ok(a.ns@[i as int], i as int)); }
    let (n, t) = match a.ns[i] { Node::Low(n, t) => (n, t), _ => return None };
    if !(n == 1 || n == 2 || n == 4) { return None; }
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    let (k, x) = match a.ns[t] { Node::Bin(Op::Sub, k, x) => (k, x), _ => return None };
    let m = mask_of(n);
    match as_const(a, k) { Some(c) => if c != m { return None; }, None => return None }
    proof { lemma_node_bin(*a, t, Op::Sub, k, x); lemma_node_const(*a, k, m); }
    if counts(a, fs, x) { return None; }
    let (_, h) = range(a, fs, x);
    let y = if h <= m { x } else { low(a, n, x) };
    let ghost a1 = *a;
    let r = bin_c(a, Op::Xor, y, m, 8);
    proof {
        lemma_ext(a0, a0);
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho| facts_ok(a0.ns@, q, fs@) implies #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by {
            let _ = (val(a1.ns@, q, y), val(a0.ns@, q, t), val(a0.ns@, q, k));
            if h <= m { vstd::arithmetic::div_mod::lemma_small_mod(val(a0.ns@, q, x) as nat, bmod(n)); }
            assert(val(a1.ns@, q, y) == val(a0.ns@, q, x) as nat % bmod(n));
            assert(val(a0.ns@, q, i) == val(a0.ns@, q, t) as nat % bmod(n));
            lemma_upset(n, val(a0.ns@, q, x));
        }
    }
    Some(r)
}

proof fn lemma_fold(n: u8, c: u64, x: u64)
    requires n == 1 || n == 2 || n == 4, c <= mask_of_spec(n),
    ensures op_val(Op::Sub, c, x) as nat % bmod(n) == op_val(Op::Xor, (op_val(Op::Add, x, (mask_of_spec(n) - c) as u64) as nat % bmod(n)) as u64, mask_of_spec(n)),
{
    lemma_sub(c, x);
    crate::tv_rule_tag::lemma_plus(x, (mask_of_spec(n) - c) as u64);
    if n == 1 { assert(sub(c, x) % 0x100 == (add(x, sub(0xff, c)) % 0x100) ^ 0xff) by (bit_vector) requires c <= 0xff; }
    else if n == 2 { assert(sub(c, x) % 0x1_0000 == (add(x, sub(0xffff, c)) % 0x1_0000) ^ 0xffff) by (bit_vector) requires c <= 0xffff; }
    else { assert(sub(c, x) % 0x1_0000_0000 == (add(x, sub(0xffff_ffff, c)) % 0x1_0000_0000) ^ 0xffff_ffff) by (bit_vector) requires c <= 0xffff_ffff; }
}

/// `t`, the low `n` bytes of `c - x` for a sum `x`, as those of `x + (mask - c)`, turned over.
fn unfold(a: &mut Arena, t: usize) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(t),
    ensures r is None ==> *final(a) == *old(a), r matches Some(r) ==> grew(*old(a), *final(a), r) && forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, t),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); assert(node_ok(a.ns@[t as int], t as int)); }
    let (n, s) = match a.ns[t] { Node::Low(n, s) => (n, s), _ => return None };
    if !(n == 1 || n == 2 || n == 4) { return None; }
    proof { assert(node_ok(a.ns@[s as int], s as int)); }
    let (k, x) = match a.ns[s] { Node::Bin(Op::Sub, k, x) => (k, x), _ => return None };
    let m = mask_of(n);
    let c = match as_const(a, k) { Some(c) => c, None => return None };
    if c == 0 || c >= m || !matches!(a.ns[x], Node::Bin(Op::Add, _, _)) { return None; }
    proof { lemma_node_bin(*a, s, Op::Sub, k, x); lemma_node_const(*a, k, c); }
    let y = bin_c(a, Op::Add, x, m - c, 8);
    let ghost a1 = *a;
    let l = low(a, n, y);
    let ghost a2 = *a;
    let r = bin_c(a, Op::Xor, l, m, 8);
    proof {
        lemma_ext_trans(a0, a1, a2);
        lemma_ext_trans(a0, a2, *a);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, t) by {
            let _ = (val(a2.ns@, q, l), val(a1.ns@, q, y), val(a0.ns@, q, s), val(a0.ns@, q, k));
            assert(val(a0.ns@, q, t) == val(a0.ns@, q, s) as nat % bmod(n));
            lemma_fold(n, c, val(a0.ns@, q, x));
        }
    }
    Some(r)
}

/// `i = u & w` with one of them unfolded.
fn masked(a: &mut Arena, i: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(i),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    let (u, w) = match and_of(a, i) { Some(z) => z, None => return i };
    let (t, o) = match unfold(a, u) { Some(t) => (t, w), None => match unfold(a, w) { Some(t) => (t, u), None => return i } };
    let ghost a1 = *a;
    let r = bin(a, Op::And, t, o, 8);
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by {
            lemma_ext_val(a0, a1, q, o);
            let (x, y) = (val(a0.ns@, q, u), val(a0.ns@, q, w));
            let _ = val(a1.ns@, q, t);
            assert(x & y == y & x) by (bit_vector);
        }
    }
    r
}

proof fn lemma_halves(e: u64, f: u64, g: u64)
    requires e <= 0xffff_ffff,
    ensures op_val(Op::Xor, op_val(Op::And, e, f), op_val(Op::And, op_val(Op::Xor, e, 0xffff_ffff), g)) == op_val(Op::Add, op_val(Op::And, e, f), op_val(Op::And, op_val(Op::Xor, e, 0xffff_ffff), g)),
        op_val(Op::And, e, f) == op_val(Op::And, f, e), op_val(Op::And, op_val(Op::Xor, e, 0xffff_ffff), g) == op_val(Op::And, g, op_val(Op::Xor, e, 0xffff_ffff)),
{
    let (x, y) = (e & f, (e ^ 0xffff_ffff) & g);
    assert(x ^ y == add(x, y) && x <= 0xffff_ffff && y <= 0xffff_ffff) by (bit_vector) requires e <= 0xffff_ffff, x == e & f, y == (e ^ 0xffff_ffff) & g;
    crate::tv_rule_tag::lemma_plus(x, y);
    assert(e & f == f & e) by (bit_vector);
    assert((e ^ 0xffff_ffff) & g == g & (e ^ 0xffff_ffff)) by (bit_vector);
}

/// `t` is `u & w`.
fn and_of(a: &Arena, t: usize) -> (r: Option<(usize, usize)>)
    requires a.wf(), a.has(t),
    ensures r matches Some((u, w)) ==> a.has(u) && a.has(w) && forall|q: Rho| #[trigger] val(a.ns@, q, t) == val(a.ns@, q, u) & val(a.ns@, q, w),
{
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    if let Node::Bin(Op::And, u, w) = a.ns[t] { proof { lemma_node_bin(*a, t, Op::And, u, w); } Some((u, w)) } else { None }
}

/// `t` is `u ^ w`.
fn xor_of(a: &Arena, t: usize) -> (r: Option<(usize, usize)>)
    requires a.wf(), a.has(t),
    ensures r matches Some((u, w)) ==> a.has(u) && a.has(w) && forall|q: Rho| #[trigger] val(a.ns@, q, t) == val(a.ns@, q, u) ^ val(a.ns@, q, w),
{
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    if let Node::Bin(Op::Xor, u, w) = a.ns[t] { proof { lemma_node_bin(*a, t, Op::Xor, u, w); } Some((u, w)) } else { None }
}

/// `t` is `e`, a word of 4 bytes, turned over.
fn turned(a: &Arena, fs: &Vec<Fact>, t: usize, e: usize) -> (r: bool)
    requires a.wf(), a.has(t), a.has(e), facts_in(a.ns@, fs@),
    ensures r ==> forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, t) == val(a.ns@, q, e) ^ 0xffff_ffff && val(a.ns@, q, e) <= 0xffff_ffff,
{
    let (u, m) = match xor_of(a, t) { Some(z) => z, None => return false };
    if u != e || !matches!(as_const(a, m), Some(0xffff_ffff)) { return false; }
    let (_, h) = range(a, fs, e);
    if h > 0xffff_ffff { return false; }
    proof {
        lemma_node_const(*a, m, 0xffff_ffff);
        assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, t) == val(a.ns@, q, e) ^ 0xffff_ffff && val(a.ns@, q, e) <= 0xffff_ffff by { let _ = val(a.ns@, q, m); }
    }
    true
}

/// One of `x` is the other of `y` turned over.
fn apart(a: &Arena, fs: &Vec<Fact>, x: (usize, usize), y: (usize, usize)) -> (r: bool)
    requires a.wf(), a.has(x.0), a.has(x.1), a.has(y.0), a.has(y.1), facts_in(a.ns@, fs@),
    ensures r ==> forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> (#[trigger] val(a.ns@, q, x.0) & val(a.ns@, q, x.1)) ^ (val(a.ns@, q, y.0) & val(a.ns@, q, y.1)) == op_val(Op::Add, val(a.ns@, q, x.0) & val(a.ns@, q, x.1), val(a.ns@, q, y.0) & val(a.ns@, q, y.1)),
{
    let (l, m) = (turned(a, fs, y.0, x.0), turned(a, fs, y.1, x.0));
    let (n, o) = (turned(a, fs, y.0, x.1), turned(a, fs, y.1, x.1));
    proof {
        if l || m || n || o { assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies (#[trigger] val(a.ns@, q, x.0) & val(a.ns@, q, x.1)) ^ (val(a.ns@, q, y.0) & val(a.ns@, q, y.1)) == op_val(Op::Add, val(a.ns@, q, x.0) & val(a.ns@, q, x.1), val(a.ns@, q, y.0) & val(a.ns@, q, y.1)) by {
            let (s, t, u, v) = (val(a.ns@, q, x.0), val(a.ns@, q, x.1), val(a.ns@, q, y.0), val(a.ns@, q, y.1));
            assert(s & t == t & s && u & v == v & u) by (bit_vector);
            if l { lemma_halves(s, t, v); } else if m { lemma_halves(s, t, u); } else if n { lemma_halves(t, s, v); } else { lemma_halves(t, s, u); }
        } }
    }
    l || m || n || o
}

pub open spec fn most(x: u64, y: u64, z: u64) -> u64 { (x & (y ^ z)) ^ (y & z) }

proof fn lemma_most(x: u64, y: u64, z: u64)
    ensures most(x, y, z) == most(y, x, z), most(x, y, z) == most(x, z, y), most(x, y, z) == most(z, y, x), most(x, y, z) == most(y, z, x), most(x, y, z) == most(z, x, y),
        ((x & y) ^ (x & z)) ^ (y & z) == most(x, y, z),
{
    assert(((x & (y ^ z)) ^ (y & z)) == ((y & (x ^ z)) ^ (x & z)) && ((x & (y ^ z)) ^ (y & z)) == ((x & (z ^ y)) ^ (z & y)) && ((x & (y ^ z)) ^ (y & z)) == ((z & (y ^ x)) ^ (y & x))) by (bit_vector);
    assert(((x & (y ^ z)) ^ (y & z)) == ((y & (z ^ x)) ^ (z & x)) && ((x & (y ^ z)) ^ (y & z)) == ((z & (x ^ y)) ^ (x & y)) && ((x & y) ^ (x & z)) ^ (y & z) == ((x & (y ^ z)) ^ (y & z))) by (bit_vector);
}

/// The three words, of which `i` has the bits that two of them have: `(x & (y ^ z)) ^ (y & z)`, the sides of each in any order.
fn three(a: &Arena, i: usize, p: usize, q0: usize) -> (r: Option<(usize, usize, usize)>)
    requires a.wf(), a.has(i), a.has(p), a.has(q0), forall|q: Rho| #[trigger] val(a.ns@, q, i) == val(a.ns@, q, p) ^ val(a.ns@, q, q0),
    ensures r matches Some((x, y, z)) ==> a.has(x) && a.has(y) && a.has(z) && forall|q: Rho| #[trigger] val(a.ns@, q, i) == most(val(a.ns@, q, x), val(a.ns@, q, y), val(a.ns@, q, z)),
{
    let (y, z) = match and_of(a, q0) { Some(w) => w, None => return None };
    if let Some((x, d)) = and_of(a, p) {
        for k in 0..2usize
            invariant a.wf(), a.has(i), a.has(p), a.has(q0), a.has(x), a.has(d), a.has(y), a.has(z), forall|q: Rho| #[trigger] val(a.ns@, q, i) == val(a.ns@, q, p) ^ val(a.ns@, q, q0),
                forall|q: Rho| #[trigger] val(a.ns@, q, p) == val(a.ns@, q, x) & val(a.ns@, q, d), forall|q: Rho| #[trigger] val(a.ns@, q, q0) == val(a.ns@, q, y) & val(a.ns@, q, z),
        {
            let (x1, d1) = if k == 0 { (x, d) } else { (d, x) };
            if let Some((u, w)) = xor_of(a, d1) {
                if (u == y && w == z) || (u == z && w == y) {
                    proof { assert forall|q: Rho| #[trigger] val(a.ns@, q, i) == most(val(a.ns@, q, x1), val(a.ns@, q, y), val(a.ns@, q, z)) by {
                        let (s, t, l, m) = (val(a.ns@, q, x1), val(a.ns@, q, d1), val(a.ns@, q, y), val(a.ns@, q, z));
                        let _ = (val(a.ns@, q, p), val(a.ns@, q, q0));
                        assert(l ^ m == m ^ l && s & t == t & s) by (bit_vector);
                    } }
                    return Some((x1, y, z));
                }
            }
        }
        return None;
    }
    let (u, w) = match xor_of(a, p) { Some(w) => w, None => return None };
    let ((b, c), (d, e)) = match (and_of(a, u), and_of(a, w)) { (Some(u), Some(w)) => (u, w), _ => return None };
    // `x` is what the first two have in common
    let (x, b1) = if b == d || b == e { (b, c) } else if c == d || c == e { (c, b) } else { return None };
    let d1 = if d == x { e } else { d };
    if !((b1 == y && d1 == z) || (b1 == z && d1 == y)) { return None; }
    proof { assert forall|q: Rho| #[trigger] val(a.ns@, q, i) == most(val(a.ns@, q, x), val(a.ns@, q, y), val(a.ns@, q, z)) by {
        let (s, l, m) = (val(a.ns@, q, x), val(a.ns@, q, y), val(a.ns@, q, z));
        let _ = (val(a.ns@, q, p), val(a.ns@, q, q0), val(a.ns@, q, u), val(a.ns@, q, w));
        assert(s & l == l & s && s & m == m & s && (s & l) ^ (s & m) == (s & m) ^ (s & l)) by (bit_vector);
        lemma_most(s, l, m);
    } }
    Some((x, y, z))
}

/// `i`, or a choice as a sum, or the majority of three as the first of them by its place in the arena has it.
pub fn pick(a: &mut Arena, fs: &Vec<Fact>, i: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(i), facts_in(old(a).ns@, fs@),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| facts_ok(old(a).ns@, q, fs@) ==> #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); assert(node_ok(a.ns@[i as int], i as int)); }
    let (p, w) = match a.ns[i] { Node::Low(..) => return match upset(a, fs, i) { Some(r) => r, None => i }, Node::Bin(Op::And, ..) => return masked(a, i), _ => match xor_of(a, i) { Some(z) => z, None => return i } };
    if let (Some(x), Some(y)) = (and_of(a, p), and_of(a, w)) {
        if apart(a, fs, x, y) || apart(a, fs, y, x) {
            let r = bin(a, Op::Add, p, w, 8);
            proof { assert forall|q: Rho| facts_ok(a0.ns@, q, fs@) implies #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by {
                let _ = (val(a0.ns@, q, p), val(a0.ns@, q, w), val(a0.ns@, q, x.0), val(a0.ns@, q, y.0));
                let (u, v) = (val(a0.ns@, q, p), val(a0.ns@, q, w));
                assert(u ^ v == v ^ u) by (bit_vector);
                assert(op_val(Op::Add, u, v) == op_val(Op::Add, v, u));
            } }
            return r;
        }
    }
    proof { assert forall|q: Rho| #[trigger] val(a.ns@, q, i) == val(a.ns@, q, w) ^ val(a.ns@, q, p) by { let (u, v) = (val(a.ns@, q, p), val(a.ns@, q, w)); assert(u ^ v == v ^ u) by (bit_vector); } }
    let (x, y, z) = match three(a, i, p, w) { Some(t) => t, None => match three(a, i, w, p) { Some(t) => t, None => return i } };
    // by their places, the first one first
    let (x1, y1) = if x <= y { (x, y) } else { (y, x) };
    let (y2, z1) = if y1 <= z { (y1, z) } else { (z, y1) };
    let (x2, y3) = if x1 <= y2 { (x1, y2) } else { (y2, x1) };
    let d = bin(a, Op::Xor, y3, z1, 8);
    let ghost a1 = *a;
    let l = bin(a, Op::And, x2, d, 8);
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); }
    let m = bin(a, Op::And, y3, z1, 8);
    let ghost a3 = *a;
    proof { lemma_ext_trans(a0, a2, a3); }
    let r = bin(a, Op::Xor, l, m, 8);
    proof {
        lemma_ext_trans(a0, a3, *a);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by {
            lemma_ext_val(a0, a1, q, x2);
            lemma_ext_val(a0, a2, q, y3); lemma_ext_val(a0, a2, q, z1);
            lemma_ext_val(a2, a3, q, l);
            let _ = (val(a1.ns@, q, d), val(a2.ns@, q, l), val(a3.ns@, q, m));
            assert(val(a.ns@, q, r) == most(val(a0.ns@, q, x2), val(a0.ns@, q, y3), val(a0.ns@, q, z1)));
            lemma_most(val(a0.ns@, q, x), val(a0.ns@, q, y), val(a0.ns@, q, z));
        }
    }
    r
}

} // verus!
