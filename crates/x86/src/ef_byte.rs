//! **Two terms over one byte are equal when they are for each of its 256 values.** An S-box without tables is a page of shifts, masks and `^` on one byte: LLVM makes `sar 7` and `and 0x1b` of
//! MIR's `(b >> 7) * 0x1b`, and no rewriting brings one to the other. So both are worked out, value by value, with the bits that each node is known to have: the machine does such sums in registers
//! of 32 bits, whose upper bits nobody knows.
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// Of a number, the bits that are known (`m`) and what they are.
#[derive(Clone, Copy)]
struct Kn {
    v: u64,
    m: u64,
}

spec fn fits(k: Kn, w: u64) -> bool { w & k.m == k.v & k.m }

proof fn lemma_all(v: u64, w: u64)
    ensures fits(Kn { v, m: u64::MAX }, w) == (v == w), fits(Kn { v, m: 0 }, w),
{
    assert(w & u64::MAX == w && v & u64::MAX == v && w & 0 == 0 && v & 0 == 0) by (bit_vector);
}

/// The known bits from the lowest up to the first that is not.
fn run(m: u64) -> (t: u64)
    ensures t & !m == 0, t & add(t, 1) == 0,
{
    let t = (!m & m.wrapping_add(1)).wrapping_sub(1);
    proof {
        lemma_plain(m, 1);
        lemma_plain(!m & add(m, 1), 1);
        assert(sub(!m & add(m, 1), 1) & !m == 0 && sub(!m & add(m, 1), 1) & add(sub(!m & add(m, 1), 1), 1) == 0) by (bit_vector);
    }
    t
}

proof fn lemma_sum(x: u64, y: u64, v: u64, w: u64, m: u64, t: u64)
    requires x & m == v & m, y & m == w & m, t & !m == 0, t & add(t, 1) == 0,
    ensures add(x, y) & t == add(v, w) & t, sub(x, y) & t == sub(v, w) & t,
{
    assert(x & t == v & t) by (bit_vector) requires x & m == v & m, t & !m == 0;
    assert(y & t == w & t) by (bit_vector) requires y & m == w & m, t & !m == 0;
    assert(add(x, y) & t == add(v, w) & t) by (bit_vector) requires x & t == v & t, y & t == w & t, t & add(t, 1) == 0;
    assert(sub(x, y) & t == sub(v, w) & t) by (bit_vector) requires x & t == v & t, y & t == w & t, t & add(t, 1) == 0;
}

fn sum(op: Op, a: Kn, b: Kn) -> (r: Kn)
    requires op is Add || op is Sub,
    ensures forall|x: u64, y: u64| fits(a, x) && fits(b, y) ==> fits(r, #[trigger] op_val(op, x, y)),
{
    let m = a.m & b.m;
    let t = run(m);
    let r = Kn { v: if matches!(op, Op::Sub) { a.v.wrapping_sub(b.v) } else { a.v.wrapping_add(b.v) }, m: t };
    proof {
        assert forall|x: u64, y: u64| fits(a, x) && fits(b, y) implies fits(r, #[trigger] op_val(op, x, y)) by {
            let (v, w, p, q) = (a.v, b.v, a.m, b.m);
            assert(x & (p & q) == v & (p & q) && y & (p & q) == w & (p & q)) by (bit_vector) requires x & p == v & p, y & q == w & q;
            lemma_sum(x, y, v, w, m, t);
            lemma_plain(x, y);
            lemma_plain(v, w);
        }
    }
    r
}

pub proof fn lemma_plain(x: u64, y: u64)
    ensures op_val(Op::Add, x, y) == add(x, y), op_val(Op::Sub, x, y) == sub(x, y), x.wrapping_add(y) == add(x, y), x.wrapping_sub(y) == sub(x, y),
{
    crate::ef_join::lemma_wrap_two(x, y);
    let b = 0x1_0000_0000_0000_0000int;
    if x + y < b { vstd::arithmetic::div_mod::lemma_small_mod((x + y) as nat, b as nat); } else { vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(x + y, b, 1, x + y - b); }
    if x >= y { vstd::arithmetic::div_mod::lemma_small_mod((x - y) as nat, b as nat); } else { vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(x - y, b, -1, x - y + b); }
}

/// `a` moved up by `c`.
fn up(a: Kn, c: u64) -> (r: Kn)
    requires c < 64,
    ensures forall|x: u64| fits(a, x) ==> fits(r, #[trigger] (x << c)),
{
    let r = Kn { v: a.v << c, m: (a.m << c) | !(u64::MAX << c) };
    proof {
        assert forall|x: u64| fits(a, x) implies fits(r, #[trigger] (x << c)) by {
            let (v, m) = (a.v, a.m);
            assert((x << c) & ((m << c) | !(u64::MAX << c)) == (v << c) & ((m << c) | !(u64::MAX << c))) by (bit_vector) requires x & m == v & m, c < 64;
        }
    }
    r
}

/// `a` moved down by `c`.
fn down(a: Kn, c: u64) -> (r: Kn)
    requires c < 64,
    ensures forall|x: u64| fits(a, x) ==> fits(r, #[trigger] (x >> c)),
{
    let r = Kn { v: a.v >> c, m: (a.m >> c) | !(u64::MAX >> c) };
    proof {
        assert forall|x: u64| fits(a, x) implies fits(r, #[trigger] (x >> c)) by {
            let (v, m) = (a.v, a.m);
            assert((x >> c) & ((m >> c) | !(u64::MAX >> c)) == (v >> c) & ((m >> c) | !(u64::MAX >> c))) by (bit_vector) requires x & m == v & m, c < 64;
        }
    }
    r
}

fn bits(op: Op, a: Kn, b: Kn) -> (r: Kn)
    requires op is And || op is Or || op is Xor,
    ensures forall|x: u64, y: u64| fits(a, x) && fits(b, y) ==> fits(r, #[trigger] op_val(op, x, y)),
{
    let (v, w, p, q) = (a.v, b.v, a.m, b.m);
    let r = match op { Op::And => Kn { v: v & w, m: p & q | p & !v | q & !w }, Op::Or => Kn { v: v | w, m: p & q }, _ => Kn { v: v ^ w, m: p & q } };
    proof {
        assert forall|x: u64, y: u64| fits(a, x) && fits(b, y) implies fits(r, #[trigger] op_val(op, x, y)) by {
            assert((x & y) & (p & q | p & !v | q & !w) == (v & w) & (p & q | p & !v | q & !w)) by (bit_vector) requires x & p == v & p, y & q == w & q;
            assert((x | y) & (p & q) == (v | w) & (p & q) && (x ^ y) & (p & q) == (v ^ w) & (p & q)) by (bit_vector) requires x & p == v & p, y & q == w & q;
        }
    }
    r
}

/// The lowest `n` bytes.
fn lows(n: u8, a: Kn) -> (r: Kn)
    ensures forall|x: u64| fits(a, x) ==> fits(r, #[trigger] (x as nat % bmod(n)) as u64),
{
    let k: u64 = if n == 1 { 0xff } else if n == 2 { 0xffff } else if n == 4 { 0xffff_ffff } else { u64::MAX };
    let r = Kn { v: a.v & k, m: a.m | !k };
    proof {
        assert forall|x: u64| fits(a, x) implies fits(r, #[trigger] (x as nat % bmod(n)) as u64) by {
            let (v, m) = (a.v, a.m);
            assert((x & k) & (m | !k) == (v & k) & (m | !k)) by (bit_vector) requires x & m == v & m;
            assert(x & 0xff == x % 0x100 && x & 0xffff == x % 0x1_0000 && x & 0xffff_ffff == x % 0x1_0000_0000 && x & 0xffff_ffff_ffff_ffff == x) by (bit_vector);
            vstd::arithmetic::div_mod::lemma_small_mod(x as nat, 0x1_0000_0000_0000_0000);
        }
    }
    r
}

/// What is known of `op` of two numbers from what is known of each.
fn of_op(op: Op, a: Kn, b: Kn) -> (r: Kn)
    ensures forall|x: u64, y: u64| fits(a, x) && fits(b, y) ==> fits(r, #[trigger] op_val(op, x, y)),
{
    let full = b.m == u64::MAX;
    if a.m == u64::MAX && full {
        let r = Kn { v: op_x(op, a.v, b.v), m: u64::MAX };
        proof { assert forall|x: u64, y: u64| fits(a, x) && fits(b, y) implies fits(r, #[trigger] op_val(op, x, y)) by { lemma_all(a.v, x); lemma_all(b.v, y); lemma_all(r.v, r.v); } }
        return r;
    }
    match op {
        Op::Add => return sum(op, a, b),
        Op::Sub => return sum(op, a, b),
        Op::And | Op::Or | Op::Xor => return bits(op, a, b),
        Op::Shl => if full && b.v < 64 {
            let r = up(a, b.v);
            proof { assert forall|x: u64, y: u64| fits(a, x) && fits(b, y) implies fits(r, #[trigger] op_val(op, x, y)) by { lemma_all(b.v, y); crate::tv_dshv::lemma_shl_bits(x, y); assert(fits(r, x << b.v)); } }
            return r;
        },
        Op::Shr => if full && b.v < 64 {
            let r = down(a, b.v);
            proof { assert forall|x: u64, y: u64| fits(a, x) && fits(b, y) implies fits(r, #[trigger] op_val(op, x, y)) by { lemma_all(b.v, y); crate::tv_dshv::lemma_shl_bits(x, y); assert(fits(r, x >> b.v)); } }
            return r;
        },
        Op::Mul => if full { if let Some(c) = crate::tv_rule_msk::log2(b.v) {
            let r = up(a, c);
            proof { assert forall|x: u64, y: u64| fits(a, x) && fits(b, y) implies fits(r, #[trigger] op_val(op, x, y)) by { lemma_all(b.v, y); crate::tv_rule_msk::lemma_mul_bits(x, c); assert(fits(r, x << c)); } }
            return r;
        } },
        _ => {},
    }
    proof { assert forall|x: u64| fits(Kn { v: 0, m: 0 }, x) by { lemma_all(0, x); } }
    Kn { v: 0, m: 0 }
}

/// The nodes that `x` and `y` are made of, children first, if there is just one among them, `l`, that is neither a number nor an operation. (What a list leaves out is only not known.)
#[verifier::exec_allows_no_decreases_clause]
fn made_of(a: &Arena, x: usize, y: usize) -> (r: Option<(Vec<usize>, usize)>)
    requires a.wf(), a.has(x), a.has(y),
    ensures r matches Some(p) ==> p.1 < a.ns@.len() && forall|i: int| 0 <= i < p.0@.len() ==> #[trigger] p.0@[i] < a.ns@.len(),
{
    let l = first(a, x);
    if first(a, y) != l { return None; }
    let mut todo: Vec<usize> = Vec::new();
    let mut ids: Vec<usize> = Vec::new();
    // whether a node is there yet
    let mut seen: Vec<bool> = Vec::new();
    let top = if x < y { y } else { x };
    if top == usize::MAX { return None; }
    seen.resize(top + 1, false);
    todo.push(x);
    todo.push(y);
    while let Some(i) = todo.pop()
        invariant
            a.wf(), seen@.len() == top + 1, top < a.ns@.len(), l < a.ns@.len(),
            forall|k: int| 0 <= k < todo@.len() ==> #[trigger] todo@[k] <= top,
            forall|k: int| 0 <= k < ids@.len() ==> #[trigger] ids@[k] < a.ns@.len(),
    {
        if seen[i] || i == l { continue; }
        seen.set(i, true);
        if ids.len() >= 8000 { return None; }
        ids.push(i);
        proof { assert(node_ok(a.ns@[i as int], i as int)); }
        match a.ns[i] {
            Node::Const(_) => {},
            Node::Bin(_, u, w) => { todo.push(u); todo.push(w); },
            Node::Low(_, u) => todo.push(u),
            _ => return None,
        }
    }
    let mut r: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < seen.len()
        invariant i <= seen@.len(), seen@.len() == top + 1, top < a.ns@.len(), forall|k: int| 0 <= k < r@.len() ==> #[trigger] r@[k] < a.ns@.len(),
        decreases seen@.len() - i,
    {
        if seen[i] { r.push(i); }
        i += 1;
    }
    Some((r, l))
}

/// The leaf that is found down the first operands that are no numbers.
fn first(a: &Arena, x: usize) -> (r: usize)
    requires a.wf(), a.has(x),
    ensures r < a.ns@.len(),
    decreases x,
{
    proof { assert(node_ok(a.ns@[x as int], x as int)); }
    match a.ns[x] {
        Node::Bin(_, u, w) => if matches!(a.ns[u], Node::Const(_)) { first(a, w) } else { first(a, u) },
        Node::Low(_, u) => first(a, u),
        _ => x,
    }
}

spec fn at(ns: Seq<Node>, q: Rho, l: usize, b: u64) -> bool { val(ns, q, l) & 0xff == b }

/// Whether `x` and `y` are the same number wherever the lowest byte of `l` is `b`.
fn at_byte(a: &Arena, ids: &Vec<usize>, x: usize, y: usize, l: usize, b: u64, tab: &mut Vec<Kn>) -> (r: bool)
    requires a.wf(), a.has(x), a.has(y), a.has(l), b < 256, forall|i: int| 0 <= i < ids@.len() ==> #[trigger] ids@[i] < a.ns@.len(), x < old(tab)@.len(), y < old(tab)@.len(), l < old(tab)@.len(),
    ensures final(tab)@.len() == old(tab)@.len(), r ==> forall|q: Rho| #[trigger] at(a.ns@, q, l, b) ==> val(a.ns@, q, x) == val(a.ns@, q, y),
{
    let n = tab.len();
    tab.clear();
    tab.resize(n, Kn { v: 0, m: 0 });
    tab.set(l, Kn { v: b, m: 0xff });
    proof {
        assert forall|q: Rho, j: int| #[trigger] at(a.ns@, q, l, b) && 0 <= j < tab@.len() implies fits(#[trigger] tab@[j], val(a.ns@, q, j as usize)) by {
            let w = val(a.ns@, q, l);
            assert(b & 0xff == b) by (bit_vector) requires b < 256;
            lemma_all(0, val(a.ns@, q, j as usize));
        }
    }
    let mut i: usize = 0;
    while i < ids.len()
        invariant
            a.wf(), a.has(l), forall|i: int| 0 <= i < ids@.len() ==> #[trigger] ids@[i] < a.ns@.len(), tab@.len() == n,
            forall|q: Rho, j: int| #[trigger] at(a.ns@, q, l, b) && 0 <= j < tab@.len() ==> fits(#[trigger] tab@[j], val(a.ns@, q, j as usize)),
        decreases ids.len() - i,
    {
        let k = ids[i];
        i += 1;
        if k >= n { continue; }
        proof { assert(node_ok(a.ns@[k as int], k as int)); }
        let r = match a.ns[k] {
            Node::Const(c) => Kn { v: c, m: u64::MAX },
            Node::Bin(op, u, w) => of_op(op, tab[u], tab[w]),
            Node::Low(c, u) => lows(c, tab[u]),
            _ => continue,
        };
        let ghost t0 = tab@;
        tab.set(k, r);
        proof {
            assert forall|q: Rho, j: int| #[trigger] at(a.ns@, q, l, b) && 0 <= j < tab@.len() implies fits(#[trigger] tab@[j], val(a.ns@, q, j as usize)) by {
                if j == k { lemma_node(*a, q, k, r, t0); } else { assert(tab@[j] == t0[j]); }
            }
        }
    }
    let (p, q) = (tab[x], tab[y]);
    proof {
        assert forall|q0: Rho| #[trigger] at(a.ns@, q0, l, b) && p.m == u64::MAX && q.m == u64::MAX && p.v == q.v implies val(a.ns@, q0, x) == val(a.ns@, q0, y) by {
            assert(fits(tab@[x as int], val(a.ns@, q0, x)));
            assert(fits(tab@[y as int], val(a.ns@, q0, y)));
            lemma_all(p.v, val(a.ns@, q0, x));
            lemma_all(p.v, val(a.ns@, q0, y));
        }
    }
    p.m == u64::MAX && q.m == u64::MAX && p.v == q.v
}

proof fn lemma_node(a: Arena, q: Rho, k: usize, r: Kn, t: Seq<Kn>)
    requires
        a.wf(), a.has(k), k < t.len(),
        match a.ns@[k as int] {
            Node::Const(c) => r == (Kn { v: c, m: u64::MAX }),
            Node::Bin(op, u, w) => forall|x: u64, y: u64| fits(t[u as int], x) && fits(t[w as int], y) ==> fits(r, #[trigger] op_val(op, x, y)),
            Node::Low(c, u) => forall|x: u64| fits(t[u as int], x) ==> fits(r, #[trigger] (x as nat % bmod(c)) as u64),
            _ => false,
        },
        forall|j: int| 0 <= j < t.len() ==> fits(#[trigger] t[j], val(a.ns@, q, j as usize)),
    ensures fits(r, val(a.ns@, q, k)),
{
    assert(node_ok(a.ns@[k as int], k as int));
    match a.ns@[k as int] {
        Node::Const(c) => { lemma_all(c, c); },
        Node::Bin(op, u, w) => { assert(fits(t[u as int], val(a.ns@, q, u)) && fits(t[w as int], val(a.ns@, q, w))); assert(val(a.ns@, q, k) == op_val(op, val(a.ns@, q, u), val(a.ns@, q, w))); },
        Node::Low(c, u) => { assert(fits(t[u as int], val(a.ns@, q, u))); assert(val(a.ns@, q, k) == (val(a.ns@, q, u) as nat % bmod(c)) as u64); },
        _ => {},
    }
}

/// `x` and `y` are one number, whatever the only byte that both are made of.
pub fn by_byte(a: &Arena, x: usize, y: usize) -> (r: bool)
    requires a.wf(), a.has(x), a.has(y),
    ensures r ==> forall|q: Rho| #[trigger] val(a.ns@, q, x) == val(a.ns@, q, y),
{
    let (ids, l) = match made_of(a, x, y) { Some(p) => p, None => return false };
    let top = if x < y { y } else { x };
    if l > top || top == usize::MAX { return false; }
    let mut tab: Vec<Kn> = Vec::new();
    tab.resize(top + 1, Kn { v: 0, m: 0 });
    let mut b: u64 = 0;
    while b < 256
        invariant
            a.wf(), a.has(x), a.has(y), a.has(l), forall|i: int| 0 <= i < ids@.len() ==> #[trigger] ids@[i] < a.ns@.len(), tab@.len() == top + 1, x <= top, y <= top, l <= top, b <= 256,
            forall|q: Rho, c: u64| c < b && #[trigger] at(a.ns@, q, l, c) ==> val(a.ns@, q, x) == val(a.ns@, q, y),
        decreases 256 - b,
    {
        if !at_byte(a, &ids, x, y, l, b, &mut tab) { return false; }
        b += 1;
    }
    proof {
        assert forall|q: Rho| #[trigger] val(a.ns@, q, x) == val(a.ns@, q, y) by {
            let w = val(a.ns@, q, l);
            assert(w & 0xff < 256) by (bit_vector);
            assert(at(a.ns@, q, l, w & 0xff));
        }
    }
    true
}

} // verus!
