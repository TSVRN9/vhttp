//! **Terms for words that are known to be in memory.** `ef_cans::old_open` tells of a place `live * (load ^ t) == 0`: if its bytes are of living objects, they are `t`. Once a run has read
//! there in MIR they are (`ef_may::permit`), and the fact becomes `load ^ t == 0` (`woken`); from then on the load is written as `t` (`told`).
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

proof fn lemma_xor_zero(x: u64, y: u64)
    requires x ^ y == 0,
    ensures x == y,
{
    assert(x ^ y == 0u64 ==> x == y) by (bit_vector);
}

/// Whether `narrow` may write `x` as `i`: seen from the terms alone, for the facts are many and it asks them all.
fn may_be(a: &Arena, x: usize, i: usize) -> bool
    requires a.wf(), a.has(x), a.has(i),
{
    if x == i { return true; }
    match a.ns[x] {
        Node::Low(_, y) => y == i || matches!(a.ns[i], Node::Low(1, z) if z == y),
        Node::Bin(Op::And, y, _) => y == i,
        _ => false,
    }
}

/// The facts say that `x` is not less than `y`, both as `narrow` writes them.
fn not_less(a: &Arena, fs: &Vec<Fact>, x: usize, y: usize) -> (r: bool)
    requires a.wf(), facts_in(a.ns@, fs@), a.has(x), a.has(y),
    ensures r ==> forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) ==> val(a.ns@, q, x) >= val(a.ns@, q, y),
{
    let mut k: usize = 0;
    while k < fs.len()
        invariant a.wf(), facts_in(a.ns@, fs@), a.has(x), a.has(y), k <= fs@.len(),
        decreases fs.len() - k,
    {
        proof { assert(fs@[k as int].t < a.ns@.len()); }
        let t = fs[k].t;
        if fs[k].v == 0 {
            if let Node::Bin(Op::Lt, u, w) = a.ns[t] {
                proof { assert(node_ok(a.ns@[t as int], t as int)); }
                if may_be(a, u, x) && may_be(a, w, y) && crate::tv_simp::narrow(a, fs, u) == x && crate::tv_simp::narrow(a, fs, w) == y {
                    proof {
                        assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies val(a.ns@, q, x) >= val(a.ns@, q, y) by {
                            assert(val(a.ns@, q, fs@[k as int].t) == 0);
                            assert(val(a.ns@, q, x) == val(a.ns@, q, u));
                            assert(val(a.ns@, q, y) == val(a.ns@, q, w));
                        }
                    }
                    return true;
                }
            }
        }
        k += 1;
    }
    false
}

/// What a comparison `u < w` that the facts know, with the value `v`, says of the comparison `op` of `x` and `y`; all four as `narrow` writes them.
fn by_order(op: Op, x: usize, y: usize, u: usize, w: usize, v: u64) -> (r: Option<u64>)
    ensures r matches Some(k) ==> {
        ||| u == x && w == y && forall|c: u64, d: u64| op_val(Op::Lt, c, d) == v ==> #[trigger] op_val(op, c, d) == k
        ||| u == y && w == x && forall|c: u64, d: u64| op_val(Op::Lt, c, d) == v ==> #[trigger] op_val(op, d, c) == k
    },
{
    let (on, back) = (u == x && w == y, u == y && w == x);
    match op {
        Op::Lt => if on && (v == 0 || v == 1) { Some(v) } else if back && v == 1 { Some(0) } else { None },
        Op::Eq => if (on || back) && v == 1 { Some(0) } else { None },
        _ => None,
    }
}

/// The value of the comparison `i`, if another of the same two terms that the facts know gives it.
pub fn ordered(a: &Arena, fs: &Vec<Fact>, i: usize) -> (r: Option<u64>)
    requires a.wf(), a.has(i), facts_in(a.ns@, fs@),
    ensures r matches Some(k) ==> forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, i) == k,
{
    let (op, x0, y0) = match a.ns[i] { Node::Bin(op, x, y) => if matches!(op, Op::Lt | Op::Eq) { (op, x, y) } else { return None }, _ => return None };
    proof { lemma_node_bin(*a, i, op, x0, y0); }
    let (x, y) = (crate::tv_simp::narrow(a, fs, x0), crate::tv_simp::narrow(a, fs, y0));
    let mut k: usize = 0;
    while k < fs.len()
        invariant
            a.wf(), a.has(i), facts_in(a.ns@, fs@), k <= fs@.len(), a.has(x0), a.has(y0), a.has(x), a.has(y),
            forall|q: Rho| #[trigger] val(a.ns@, q, i) == op_val(op, val(a.ns@, q, x0), val(a.ns@, q, y0)),
            forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, x) == val(a.ns@, q, x0),
            forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, y) == val(a.ns@, q, y0),
        decreases fs.len() - k,
    {
        proof { assert(fs@[k as int].t < a.ns@.len()); }
        let t = fs[k].t;
        // the same two, the other way round
        if let (Op::Eq, Node::Bin(Op::Eq, u, w)) = (op, a.ns[t]) {
            if u == y0 && w == x0 {
                let r = fs[k].v;
                proof {
                    lemma_node_bin(*a, t, Op::Eq, u, w);
                    assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, i) == r by { assert(val(a.ns@, q, fs@[k as int].t) == fs@[k as int].v); }
                }
                return Some(r);
            }
        }
        if let Node::Bin(Op::Lt, u0, w0) = a.ns[t] {
            proof { lemma_node_bin(*a, t, Op::Lt, u0, w0); }
            let near = may_be(a, u0, x) && may_be(a, w0, y) || may_be(a, u0, y) && may_be(a, w0, x);
            let (u, w) = if near { (crate::tv_simp::narrow(a, fs, u0), crate::tv_simp::narrow(a, fs, w0)) } else { (u0, w0) };
            if let Some(r) = by_order(op, x, y, u, w, fs[k].v) {
                proof {
                    assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, i) == r by {
                        assert(val(a.ns@, q, fs@[k as int].t) == fs@[k as int].v);
                        assert(val(a.ns@, q, u) == val(a.ns@, q, u0) && val(a.ns@, q, w) == val(a.ns@, q, w0));
                        assert(val(a.ns@, q, x) == val(a.ns@, q, x0) && val(a.ns@, q, y) == val(a.ns@, q, y0));
                        assert(op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) == r);
                    }
                }
                return Some(r);
            }
        }
        k += 1;
    }
    None
}

/// `i` loads the first bytes of what `x` loads, and if that is `y` they are all of it.
fn shorter(a: &Arena, fs: &Vec<Fact>, i: usize, x: usize, y: usize) -> (r: bool)
    requires a.wf(), a.has(i), a.has(x), a.has(y), facts_in(a.ns@, fs@),
    ensures r ==> forall|q: Rho| facts_ok(a.ns@, q, fs@) && val(a.ns@, q, x) == val(a.ns@, q, y) ==> #[trigger] val(a.ns@, q, i) == val(a.ns@, q, y),
{
    let ((n, p), (m, o)) = match (a.ns[i], a.ns[x]) { (Node::Load(n, p), Node::Load(m, o)) => ((n, p), (m, o)), _ => return false };
    if p != o || !(n == 1 || n == 2 || n == 4) || !(m == 2 || m == 4 || m == 8) || n >= m { return false; }
    let k = if n == 1 { 0xff } else if n == 2 { 0xffff } else { 0xffff_ffffu64 };
    let r = crate::tv_simp::within(a, fs, y, k);
    proof {
        assert(node_ok(a.ns@[i as int], i as int) && node_ok(a.ns@[x as int], x as int));
        if r {
            assert forall|q: Rho| facts_ok(a.ns@, q, fs@) && val(a.ns@, q, x) == val(a.ns@, q, y) implies #[trigger] val(a.ns@, q, i) == val(a.ns@, q, y) by {
                lemma_low_load(q.mem, val(a.ns@, q, p), n, m);
                assert(val(a.ns@, q, y) <= k);
            }
        }
    }
    r
}

/// `i` loads the first bytes of a word that the facts know: those of what it is.
pub fn first(a: &mut Arena, fs: &Vec<Fact>, i: usize) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(i), facts_in(old(a).ns@, fs@),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(t) ==> final(a).has(t) && forall|q: Rho| facts_ok(old(a).ns@, q, fs@) ==> #[trigger] val(final(a).ns@, q, t) == val(old(a).ns@, q, i),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    let (n, p) = match a.ns[i] { Node::Load(n, p) => (n, p), _ => return None };
    if !(n == 1 || n == 2 || n == 4) { return None; }
    let mut k: usize = 0;
    while k < fs.len()
        invariant *a == a0, a0 == *old(a), a.wf(), a.has(i), facts_in(a.ns@, fs@), k <= fs@.len(), a.ns@[i as int] == Node::Load(n, p), n == 1 || n == 2 || n == 4, ext(a0, a0),
        decreases fs.len() - k,
    {
        proof { assert(fs@[k as int].t < a.ns@.len()); }
        let t = fs[k].t;
        if fs[k].v == 0 {
            if let Node::Bin(Op::Xor, x, y) = a.ns[t] {
                proof { assert(node_ok(a.ns@[t as int], t as int)); }
                if let Node::Load(m, o) = a.ns[x] {
                    if o == p && n < m && (m == 2 || m == 4 || m == 8) {
                        let r = low(a, n, y);
                        proof {
                            assert(node_ok(a0.ns@[i as int], i as int) && node_ok(a0.ns@[x as int], x as int));
                            assert forall|q: Rho| facts_ok(a0.ns@, q, fs@) implies #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by {
                                assert(val(a0.ns@, q, fs@[k as int].t) == 0);
                                lemma_xor_zero(val(a0.ns@, q, x), val(a0.ns@, q, y));
                                lemma_low_load(q.mem, val(a0.ns@, q, p), n, m);
                            }
                        }
                        return Some(r);
                    }
                }
            }
        }
        k += 1;
    }
    None
}

/// The term that the facts say `i` is, or `i`: what a load is, and of two terms known to be equal, or neither less than the other, the older one.
pub fn told(a: &Arena, fs: &Vec<Fact>, i: usize) -> (r: usize)
    requires a.wf(), a.has(i), facts_in(a.ns@, fs@),
    ensures a.has(r), forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, r) == val(a.ns@, q, i),
{
    if matches!(a.ns[i], Node::Const(_)) { return i; }
    let mut k: usize = 0;
    while k < fs.len()
        invariant a.wf(), a.has(i), facts_in(a.ns@, fs@), k <= fs@.len(),
        decreases fs.len() - k,
    {
        proof { assert(fs@[k as int].t < a.ns@.len()); }
        let t = fs[k].t;
        if fs[k].v == 0 {
            if let Node::Bin(Op::Xor, x, y) = a.ns[t] {
                proof { assert(node_ok(a.ns@[t as int], t as int)); }
                if x == i {
                    proof {
                        assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, y) == val(a.ns@, q, i) by {
                            assert(val(a.ns@, q, fs@[k as int].t) == 0);
                            lemma_xor_zero(val(a.ns@, q, x), val(a.ns@, q, y));
                        }
                    }
                    return y;
                }
                if shorter(a, fs, i, x, y) {
                    proof {
                        assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, y) == val(a.ns@, q, i) by {
                            assert(val(a.ns@, q, fs@[k as int].t) == 0);
                            lemma_xor_zero(val(a.ns@, q, x), val(a.ns@, q, y));
                        }
                    }
                    return y;
                }
            }
        }
        if fs[k].v == 0 {
            if let Node::Bin(Op::Lt, x, y) = a.ns[t] {
                proof { assert(node_ok(a.ns@[t as int], t as int)); }
                // each as `simp` writes it
                let near = may_be(a, x, i) || may_be(a, y, i);
                let (u, w) = if near { (crate::tv_simp::narrow(a, fs, x), crate::tv_simp::narrow(a, fs, y)) } else { (x, y) };
                if ((u == i && w < u) || (w == i && u < w)) && not_less(a, fs, w, u) {
                    proof {
                        assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies val(a.ns@, q, u) == val(a.ns@, q, w) by {
                            assert(val(a.ns@, q, fs@[k as int].t) == 0);
                            assert(val(a.ns@, q, x) == val(a.ns@, q, y));
                            assert(val(a.ns@, q, u) == val(a.ns@, q, x));
                            assert(val(a.ns@, q, w) == val(a.ns@, q, y));
                        }
                    }
                    return if u == i { w } else { u };
                }
            }
        }
        if fs[k].v == 1 {
            if let Node::Bin(Op::Eq, x, y) = a.ns[t] {
                proof {
                    assert(node_ok(a.ns@[t as int], t as int));
                    assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, y) == val(a.ns@, q, x) by { assert(val(a.ns@, q, fs@[k as int].t) == 1); }
                }
                if x == i && y < x { return y; }
                if y == i && x < y { return x; }
            }
        }
        k += 1;
    }
    i
}

/// The value of the load `i`, if the facts know a longer one from its address.
pub fn begins(a: &Arena, fs: &Vec<Fact>, i: usize) -> (r: Option<u64>)
    requires a.wf(), a.has(i), facts_in(a.ns@, fs@),
    ensures r matches Some(k) ==> forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, i) == k,
{
    let (n, x) = match a.ns[i] { Node::Load(n, x) => (n, x), _ => return None };
    if !(n == 1 || n == 2 || n == 4) { return None; }
    proof { assert(node_ok(a.ns@[i as int], i as int)); }
    let mut k: usize = 0;
    while k < fs.len()
        invariant a.wf(), a.has(i), facts_in(a.ns@, fs@), k <= fs@.len(), a.ns@[i as int] == Node::Load(n, x), x < i, n == 1 || n == 2 || n == 4,
        decreases fs.len() - k,
    {
        proof { assert(fs@[k as int].t < a.ns@.len()); }
        let (t, v) = (fs[k].t, fs[k].v);
        if let Node::Load(m, y) = a.ns[t] {
            if y == x && n < m && (m == 2 || m == 4 || m == 8) {
                let r = if n == 1 { v % 0x100 } else if n == 2 { v % 0x1_0000 } else { v % 0x1_0000_0000 };
                proof {
                    assert(node_ok(a.ns@[t as int], t as int));
                    assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, i) == r by {
                        assert(val(a.ns@, q, fs@[k as int].t) == v);
                        lemma_low_load(q.mem, val(a.ns@, q, x), n, m);
                    }
                }
                return Some(r);
            }
        }
        k += 1;
    }
    None
}

/// Term `t` is the first of these plus the number.
fn based(a: &Arena, t: usize) -> (r: (usize, u64))
    requires a.wf(), a.has(t),
    ensures a.has(r.0), forall|q: Rho| #[trigger] val(a.ns@, q, t) == wrap(val(a.ns@, q, r.0) + r.1),
{
    if let Node::Bin(Op::Add, x, k) = a.ns[t] {
        proof { assert(node_ok(a.ns@[t as int], t as int)); }
        if let Some(c) = as_const(a, k) {
            proof {
                lemma_node_const(*a, k, c);
                assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == wrap(val(a.ns@, q, x) + c) by { assert(val(a.ns@, q, k) == c); }
            }
            return (x, c);
        }
    }
    proof { assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == wrap(val(a.ns@, q, t) + 0u64) by { crate::tv_step_rg::lemma_wrap_id(val(a.ns@, q, t)); } }
    (t, 0)
}

proof fn lemma_apart_by(x: u64, c: u64, d: u64)
    requires c <= d,
    ensures wrap(x + d) == wrap(wrap(x + c) + (d - c)),
{
}

/// How far `p` is behind `x`, if the terms say it.
fn behind(a: &Arena, x: usize, p: usize) -> (r: Option<u64>)
    requires a.wf(), a.has(x), a.has(p),
    ensures r matches Some(d) ==> forall|q: Rho| #[trigger] val(a.ns@, q, p) == wrap(val(a.ns@, q, x) + d),
{
    let ((b, c), (e, d)) = (based(a, x), based(a, p));
    if b != e || d < c { return None; }
    proof {
        assert forall|q: Rho| #[trigger] val(a.ns@, q, p) == wrap(val(a.ns@, q, x) + (d - c)) by {
            assert(val(a.ns@, q, x) == wrap(val(a.ns@, q, b) + c));
            lemma_apart_by(val(a.ns@, q, b), c, d);
        }
    }
    Some(d - c)
}

/// What the facts say of the bytes in the `n` at `x`, once these are known to be of living objects.
pub open spec fn wakes(ns: Seq<Node>, fs: Seq<Fact>, x: usize, n: u64, r: Seq<Fact>) -> bool {
    forall|q: Rho| #[trigger] facts_ok(ns, q, fs) && lv_at(q.lv, val(ns, q, x), n) ==> facts_ok(ns, q, r)
}

pub fn woken(a: &Arena, fs: &Vec<Fact>, x: usize, n: u64) -> (r: Vec<Fact>)
    requires a.wf(), a.has(x), facts_in(a.ns@, fs@),
    ensures facts_in(a.ns@, r@), wakes(a.ns@, fs@, x, n, r@),
{
    let mut r: Vec<Fact> = Vec::new();
    let mut k: usize = 0;
    while k < fs.len()
        invariant a.wf(), a.has(x), facts_in(a.ns@, fs@), k <= fs@.len(), facts_in(a.ns@, r@), wakes(a.ns@, fs@, x, n, r@),
        decreases fs.len() - k,
    {
        proof { assert(fs@[k as int].t < a.ns@.len()); }
        let t = fs[k].t;
        if fs[k].v == 0 {
            if let Node::Bin(Op::Mul, l, e) = a.ns[t] {
                proof { assert(node_ok(a.ns@[t as int], t as int)); }
                if let Node::Live(p, m) = a.ns[l] {
                    proof { assert(node_ok(a.ns@[l as int], l as int)); }
                    if let (true, Some(m1)) = (true, as_const(a, m)) {
                        let far = match behind(a, x, p) { Some(d) => d, None => u64::MAX };
                        if far < n && m1 <= n - far {
                            let ghost r0 = r@;
                            r.push(Fact { t: e, v: 0 });
                            proof {
                                lemma_node_const(*a, m, m1);
                                assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) && lv_at(q.lv, val(a.ns@, q, x), n) implies facts_ok(a.ns@, q, r@) by {
                                    assert(val(a.ns@, q, fs@[k as int].t) == 0);
                                    assert(val(a.ns@, q, m) == m1);
                                    assert(val(a.ns@, q, p) == wrap(val(a.ns@, q, x) + far));
                                    crate::tv_step_rg::lemma_wrap_id((val(a.ns@, q, x) + far) as u64);
                                    assert(lv_at(q.lv, val(a.ns@, q, p), m1));
                                    assert(l < t && p < l && m < l);
                                    assert(val(a.ns@, q, l) == 1);
                                    crate::tv_step_rg::lemma_wrap_id(val(a.ns@, q, e));
                                    assert(1 * val(a.ns@, q, e) == val(a.ns@, q, e)) by (nonlinear_arith);
                                    assert(val(a.ns@, q, e) == 0);
                                    assert forall|j: int| 0 <= j < r@.len() implies val(a.ns@, q, (#[trigger] r@[j]).t) == r@[j].v by { if j < r0.len() { assert(r@[j] == r0[j]); } }
                                }
                                assert forall|j: int| 0 <= j < r@.len() implies (#[trigger] r@[j]).t < a.ns@.len() by { if j < r0.len() { assert(r@[j] == r0[j]); } }
                            }
                        }
                    }
                }
            }
        }
        k += 1;
    }
    r
}

/// `fs` with those of `more` that it has not.
pub fn with_facts(a: &Arena, fs: Vec<Fact>, more: &Vec<Fact>) -> (r: Vec<Fact>)
    requires facts_in(a.ns@, fs@), facts_in(a.ns@, more@),
    ensures facts_in(a.ns@, r@), forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) && facts_ok(a.ns@, q, more@) ==> facts_ok(a.ns@, q, r@),
{
    let mut r = fs;
    let mut k: usize = 0;
    while k < more.len()
        invariant k <= more@.len(), facts_in(a.ns@, more@), facts_in(a.ns@, r@), forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) && facts_ok(a.ns@, q, more@) ==> facts_ok(a.ns@, q, r@),
        decreases more.len() - k,
    {
        let f = Fact { t: more[k].t, v: more[k].v };
        if !has_fact(&r, &f) {
            let ghost r0 = r@;
            r.push(f);
            proof {
                assert(more@[k as int].t < a.ns@.len());
                assert forall|j: int| 0 <= j < r@.len() implies (#[trigger] r@[j]).t < a.ns@.len() by { if j < r0.len() { assert(r@[j] == r0[j]); } }
                assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) && facts_ok(a.ns@, q, more@) implies facts_ok(a.ns@, q, r@) by {
                    assert(facts_ok(a.ns@, q, r0));
                    assert(val(a.ns@, q, more@[k as int].t) == more@[k as int].v);
                    assert forall|j: int| 0 <= j < r@.len() implies val(a.ns@, q, (#[trigger] r@[j]).t) == r@[j].v by { if j < r0.len() { assert(r@[j] == r0[j]); } }
                }
            }
        }
        k += 1;
    }
    r
}

fn has_fact(fs: &Vec<Fact>, f: &Fact) -> bool {
    let mut k: usize = 0;
    while k < fs.len()
        decreases fs.len() - k,
    {
        if fs[k].t == f.t && fs[k].v == f.v { return true; }
        k += 1;
    }
    false
}

} // verus!
