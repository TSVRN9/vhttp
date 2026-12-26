//! Rewrites that need the facts of a path, or only the low bytes of a term (docs/x86/design.md §8.5).
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

proof fn lemma_low_or(y: u64, k: u64, z: u64, n: u8)
    requires n == 1 || n == 2 || n == 4, k & mask_of_spec(n) == 0,
    ensures ((y & k) | z) as nat % bmod(n) == z as nat % bmod(n),
{
    if n == 1 {
        assert(k & 0xff == 0 ==> ((y & k) | z) % 0x100 == z % 0x100) by (bit_vector);
    } else if n == 2 {
        assert(k & 0xffff == 0 ==> ((y & k) | z) % 0x1_0000 == z % 0x1_0000) by (bit_vector);
    } else {
        assert(k & 0xffff_ffff == 0 ==> ((y & k) | z) % 0x1_0000_0000 == z % 0x1_0000_0000) by (bit_vector);
    }
}

proof fn lemma_low_and(y: u64, k: u64, n: u8)
    requires n == 1 || n == 2 || n == 4, k & mask_of_spec(n) == mask_of_spec(n),
    ensures (y & k) as nat % bmod(n) == y as nat % bmod(n),
{
    if n == 1 {
        assert(k & 0xff == 0xff ==> (y & k) % 0x100 == y % 0x100) by (bit_vector);
    } else if n == 2 {
        assert(k & 0xffff == 0xffff ==> (y & k) % 0x1_0000 == y % 0x1_0000) by (bit_vector);
    } else {
        assert(k & 0xffff_ffff == 0xffff_ffff ==> (y & k) % 0x1_0000_0000 == y % 0x1_0000_0000) by (bit_vector);
    }
}

pub fn cst(a: &Arena, t: usize) -> (r: Option<u64>)
    requires a.wf(), a.has(t),
    ensures r matches Some(c) ==> forall|q: Rho| #[trigger] val(a.ns@, q, t) == c,
{
    match a.ns[t] { Node::Const(c) => Some(c), _ => None }
}

/// A term with the low `n` bytes of `x`: past a merge of other bytes (`(y & k) | z`, how a write of a register's low byte is kept), a
/// mask that keeps them, and a wider truncation.
pub fn strip(a: &Arena, n: u8, x: usize, fuel: u8) -> (r: usize)
    requires a.wf(), a.has(x),
    ensures a.has(r), forall|q: Rho| #[trigger] val(a.ns@, q, r) as nat % bmod(n) == val(a.ns@, q, x) as nat % bmod(n),
        forall|q: Rho| #[trigger] val(a.ns@, q, x) as nat % bmod(n) == val(a.ns@, q, r) as nat % bmod(n),
    decreases fuel,
{
    if fuel == 0 || !(n == 1 || n == 2 || n == 4) { return x; }
    let m = mask_of(n);
    proof { assert(node_ok(a.ns@[x as int], x as int)); }
    match a.ns[x] {
        Node::Low(k, y) => if (k == 1 || k == 2 || k == 4) && k >= n {
            proof {
                assert forall|q: Rho| #[trigger] val(a.ns@, q, x) as nat % bmod(n) == val(a.ns@, q, y) as nat % bmod(n) by {
                    let v = val(a.ns@, q, y) as nat;
                    assert(val(a.ns@, q, x) == v % bmod(k));
                    assert((v % bmod(k)) % bmod(n) == v % bmod(n)) by (nonlinear_arith)
                        requires (bmod(k), bmod(n)) == (0x100nat, 0x100nat) || (bmod(k), bmod(n)) == (0x1_0000nat, 0x100nat) || (bmod(k), bmod(n)) == (0x1_0000nat, 0x1_0000nat)
                            || (bmod(k), bmod(n)) == (0x1_0000_0000nat, 0x100nat) || (bmod(k), bmod(n)) == (0x1_0000_0000nat, 0x1_0000nat) || (bmod(k), bmod(n)) == (0x1_0000_0000nat, 0x1_0000_0000nat);
                }
            }
            strip(a, n, y, fuel - 1)
        } else { x },
        Node::Bin(Op::And, y, z) => {
            let k = match cst(a, z) { Some(k) => k, None => return x };
            if k & m != m { return x; }
            proof {
                lemma_node_bin(*a, x, Op::And, y, z);
                assert forall|q: Rho| #[trigger] val(a.ns@, q, x) as nat % bmod(n) == val(a.ns@, q, y) as nat % bmod(n) by { lemma_low_and(val(a.ns@, q, y), k, n); }
            }
            strip(a, n, y, fuel - 1)
        },
        Node::Bin(Op::Or, u, z) => {
            proof { lemma_node_bin(*a, x, Op::Or, u, z); }
            if above(a, n, m, u) {
                proof {
                    assert forall|q: Rho| #[trigger] val(a.ns@, q, x) as nat % bmod(n) == val(a.ns@, q, z) as nat % bmod(n) by {
                        lemma_low_or(val(a.ns@, q, u), val(a.ns@, q, u), val(a.ns@, q, z), n);
                        let v = val(a.ns@, q, u);
                        assert(v & v == v) by (bit_vector);
                    }
                }
                strip(a, n, z, fuel - 1)
            } else if above(a, n, m, z) {
                proof {
                    assert forall|q: Rho| #[trigger] val(a.ns@, q, x) as nat % bmod(n) == val(a.ns@, q, u) as nat % bmod(n) by {
                        lemma_low_or(val(a.ns@, q, z), val(a.ns@, q, z), val(a.ns@, q, u), n);
                        let (v, w) = (val(a.ns@, q, z), val(a.ns@, q, u));
                        assert(v & v == v && w | v == v | w) by (bit_vector);
                    }
                }
                strip(a, n, u, fuel - 1)
            } else { x }
        },
        // what is added is a multiple: the bytes beside it
        Node::Bin(Op::Add, u, z) => {
            if !matches!(a.ns[z], Node::Bin(Op::Mul, _, _)) || !above(a, n, m, z) { return x; }
            proof {
                lemma_node_bin(*a, x, Op::Add, u, z);
                assert forall|q: Rho| #[trigger] val(a.ns@, q, x) as nat % bmod(n) == val(a.ns@, q, u) as nat % bmod(n) by { lemma_low_plus(val(a.ns@, q, u), val(a.ns@, q, z), n); }
            }
            strip(a, n, u, fuel - 1)
        },
        _ => x,
    }
}

/// Arithmetic of 64 bits is arithmetic of the low ones.
pub proof fn lemma_mod64(x: int, m: int)
    requires m == 0x100 || m == 0x1_0000 || m == 0x1_0000_0000,
    ensures wrap(x) as int % m == x % m,
{
    let c = 0x1_0000_0000_0000_0000int / m;
    assert(c * m == 0x1_0000_0000_0000_0000int);
    vstd::arithmetic::div_mod::lemma_mod_mod(x, m, c);
    assert(m * c == 0x1_0000_0000_0000_0000int) by (nonlinear_arith) requires c * m == 0x1_0000_0000_0000_0000int;
}

proof fn lemma_masked(z: u64, n: u8)
    requires n == 1 || n == 2 || n == 4,
    ensures (z & mask_of_spec(n) == 0) == (z as nat % bmod(n) == 0),
{
    if n == 1 { assert((z & 0xff == 0) == (z % 0x100 == 0)) by (bit_vector); }
    else if n == 2 { assert((z & 0xffff == 0) == (z % 0x1_0000 == 0)) by (bit_vector); }
    else { assert((z & 0xffff_ffff == 0) == (z % 0x1_0000_0000 == 0)) by (bit_vector); }
}

proof fn lemma_low_plus(u: u64, z: u64, n: u8)
    requires n == 1 || n == 2 || n == 4, z & mask_of_spec(n) == 0,
    ensures op_val(Op::Add, u, z) as nat % bmod(n) == u as nat % bmod(n),
{
    lemma_masked(z, n);
    let m = bmod(n) as int;
    lemma_mod64(u + z, m);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(u as int, z as int, m);
    vstd::arithmetic::div_mod::lemma_mod_twice(u as int, m);
}

proof fn lemma_times(y: u64, k: u64, n: u8)
    requires n == 1 || n == 2 || n == 4, k & mask_of_spec(n) == 0,
    ensures op_val(Op::Mul, y, k) & mask_of_spec(n) == 0,
{
    lemma_masked(k, n);
    let m = bmod(n) as int;
    lemma_mod64(y * k, m);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_right(y as int, k as int, m);
    assert(y * 0 == 0);
    lemma_masked(op_val(Op::Mul, y, k), n);
}

/// The low `n` bytes, those of `m`, are 0 in `u`: a masked term, or a multiple.
fn above(a: &Arena, n: u8, m: u64, u: usize) -> (r: bool)
    requires a.wf(), a.has(u), n == 1 || n == 2 || n == 4, m == mask_of_spec(n),
    ensures r ==> forall|q: Rho| #[trigger] val(a.ns@, q, u) & m == 0,
{
    if let Some(k) = cst(a, u) { return k & m == 0; }
    if let Node::Bin(Op::And, y, z) = a.ns[u] {
        proof { lemma_node_bin(*a, u, Op::And, y, z); assert(node_ok(a.ns@[u as int], u as int)); }
        let k = match cst(a, z) { Some(k) => k, None => return false };
        if k & m == 0 {
            proof {
                assert forall|q: Rho| #[trigger] val(a.ns@, q, u) & m == 0 by {
                    let v = val(a.ns@, q, y);
                    assert(k & m == 0 ==> (v & k) & m == 0) by (bit_vector);
                }
            }
            return true;
        }
    }
    if let Node::Bin(Op::Mul, y, z) = a.ns[u] {
        proof { lemma_node_bin(*a, u, Op::Mul, y, z); assert(node_ok(a.ns@[u as int], u as int)); }
        let k = match cst(a, z) { Some(k) => k, None => return false };
        if k & m == 0 {
            proof { assert forall|q: Rho| #[trigger] val(a.ns@, q, u) & m == 0 by { lemma_times(val(a.ns@, q, y), k, n); } }
            return true;
        }
    }
    false
}

/// Another term for the value of a truncation `i = Low(n, x)` that the facts keep small: a narrower truncation of `x` that a fact is about.
fn narrower(a: &Arena, fs: &Vec<Fact>, i: usize) -> (r: usize)
    requires a.wf(), a.has(i), facts_in(a.ns@, fs@),
    ensures a.has(r), forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, r) == val(a.ns@, q, i),
{
    let (n, x) = match a.ns[i] { Node::Low(n, x) => (n, x), _ => return i };
    if n != 2 && n != 4 { return i; }
    let mut k: usize = 0;
    while k < fs.len()
        invariant a.wf(), a.has(i), facts_in(a.ns@, fs@), a.ns@[i as int] == Node::Low(n, x),
        decreases fs.len() - k,
    {
        let t = fs[k].t;
        proof { assert(fs@[k as int].t < a.ns@.len()); }
        if let Node::Bin(Op::Lt, u, _) = a.ns[t] {
            proof { assert(node_ok(a.ns@[t as int], t as int)); }
            if let Node::Low(1, y) = a.ns[u] {
                if y == x && range(a, fs, i).1 <= 0xff {
                    proof {
                        assert(node_ok(a.ns@[i as int], i as int));
                        assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, u) == val(a.ns@, q, i) by {
                            let v = val(a.ns@, q, x);
                            assert(val(a.ns@, q, i) <= 0xff);
                            assert(val(a.ns@, q, i) == v as nat % bmod(n));
                            assert(val(a.ns@, q, u) == v as nat % bmod(1));
                            assert(v % 0x1_0000 <= 0xff ==> v % 0x1_0000 == v % 0x100) by (bit_vector);
                            assert(v % 0x1_0000_0000 <= 0xff ==> v % 0x1_0000_0000 == v % 0x100) by (bit_vector);
                        }
                    }
                    return u;
                }
            }
        }
        k += 1;
    }
    i
}

/// A mask of low bits.
pub open spec fn ones(k: u64) -> bool { k == 1 || k == 0xff || k == 0xffff || k == 0xffff_ffff }

/// The facts keep `x` within the ones of `k`: `x` itself, or both parts of an `^` or `|`.
pub fn within(a: &Arena, fs: &Vec<Fact>, x: usize, k: u64) -> (r: bool)
    requires a.wf(), a.has(x), facts_in(a.ns@, fs@), ones(k),
    ensures r ==> forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, x) <= k,
{
    if range(a, fs, x).1 <= k { return true; }
    if let Node::Bin(o, u, w) = a.ns[x] {
        proof { lemma_node_bin(*a, x, o, u, w); }
        if matches!(o, Op::Xor | Op::Or) && range(a, fs, u).1 <= k && range(a, fs, w).1 <= k {
            proof {
                assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, x) <= k by {
                    let (c, d) = (val(a.ns@, q, u), val(a.ns@, q, w));
                    assert(c <= k && d <= k);
                    assert((k == 1 || k == 0xff || k == 0xffff || k == 0xffff_ffff) && c <= k && d <= k ==> c ^ d <= k && c | d <= k) by (bit_vector);
                }
            }
            return true;
        }
    }
    false
}

/// `x & k`, or the low bytes of `x`, is `x` when the facts keep `x` within them; or `narrower`'s term. The low bytes of a sum stay: `tv_rule_low::low_sum` has
/// its own form for them, whether the facts bound the sum or not.
pub fn narrow(a: &Arena, fs: &Vec<Fact>, i: usize) -> (r: usize)
    requires a.wf(), a.has(i), facts_in(a.ns@, fs@),
    ensures a.has(r), forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, r) == val(a.ns@, q, i),
        forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, i) == val(a.ns@, q, r),
{
    if let Node::Low(n, x) = a.ns[i] {
        proof { assert(node_ok(a.ns@[i as int], i as int)); }
        if !matches!(a.ns[x], Node::Bin(Op::Add | Op::Sub | Op::Mul, _, _)) && (n == 1 || n == 2 || n == 4) && within(a, fs, x, mask_of(n)) {
            proof {
                assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, i) == val(a.ns@, q, x) by {
                    let v = val(a.ns@, q, x) as nat;
                    assert(v < bmod(n));
                    vstd::arithmetic::div_mod::lemma_small_mod(v, bmod(n));
                }
            }
            return x;
        }
    }
    if let Node::Bin(Op::And, x, y) = a.ns[i] {
        proof { lemma_node_bin(*a, i, Op::And, x, y); }
        if let Some(k) = cst(a, y) {
            if (k == 1 || k == 0xff || k == 0xffff || k == 0xffff_ffff) && within(a, fs, x, k) {
                proof {
                    assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, i) == val(a.ns@, q, x) by {
                        let v = val(a.ns@, q, x);
                        assert(v <= k);
                        assert((k == 1 || k == 0xff || k == 0xffff || k == 0xffff_ffff) && v <= k ==> v & k == v) by (bit_vector);
                    }
                }
                return x;
            }
        }
    }
    narrower(a, fs, i)
}

/// `low(n, u)`; of the negation of a 0/1 term it is `y * mask`, how MIR's `b as uN * uN::MAX` reads.
pub fn low_in(a: &mut Arena, fs: &Vec<Fact>, n: u8, u: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(u), facts_in(old(a).ns@, fs@),
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho| facts_ok(old(a).ns@, q, fs@) ==> #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, u) as nat % bmod(n),
{
    let ghost a0 = *a;
    if n != 1 && n != 2 && n != 4 { return low(a, n, u); }
    if let Node::Bin(Op::Sub, z, y) = a.ns[u] {
        proof { lemma_node_bin(*a, u, Op::Sub, z, y); assert(node_ok(a.ns@[u as int], u as int)); }
        if let Some(0) = cst(a, z) {
            if range(a, fs, y).1 <= 1 {
                let m = mask_of(n);
                let r = bin_c(a, Op::Mul, y, m, 8);
                proof {
                    assert forall|q: Rho| facts_ok(a0.ns@, q, fs@) implies #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, u) as nat % bmod(n) by {
                        let v = val(a0.ns@, q, y);
                        assert(v <= 1);
                        assert(val(a0.ns@, q, u) == wrap(0 - v));
                        assert(val(a.ns@, q, r) == wrap(v * m));
                        if v == 0 { assert(v * m == 0) by (nonlinear_arith) requires v == 0; } else { assert(v * m == m) by (nonlinear_arith) requires v == 1; }
                    }
                }
                return r;
            }
        }
    }
    crate::tv_rule_low::low_bits(a, n, u, 16)
}

/// `known`, also for what is computed from known terms: a branch the facts of the path decide.
pub fn known_ev(a: &Arena, fs: &Vec<Fact>, t: usize, fuel: u8) -> (r: Option<u64>)
    requires a.wf(), a.has(t), facts_in(a.ns@, fs@),
    ensures r matches Some(v) ==> forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, t) == v,
    decreases fuel,
{
    let ghost t0 = t;
    let t = narrow(a, fs, t);
    if let Some(v) = known(a, fs, t) {
        proof { assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, t0) == v by { assert(val(a.ns@, q, t) == v); } }
        return Some(v);
    }
    if fuel == 0 { return None; }
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    match a.ns[t] {
        Node::Bin(op, x, y) => {
            proof { lemma_node_bin(*a, t, op, x, y); }
            let u = match known_ev(a, fs, x, fuel - 1) { Some(u) => u, None => return None };
            let v = match known_ev(a, fs, y, fuel - 1) { Some(v) => v, None => return None };
            let w = op_x(op, u, v);
            proof {
                assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, t0) == w by {
                    assert(val(a.ns@, q, t) == val(a.ns@, q, t0));
                    assert(val(a.ns@, q, x) == u && val(a.ns@, q, y) == v);
                }
            }
            Some(w)
        },
        Node::Low(n, x) => {
            if !(n == 1 || n == 2 || n == 4 || n == 8) { return None; }
            let u = match known_ev(a, fs, x, fuel - 1) { Some(u) => u, None => return None };
            let w = if n == 1 { u % 0x100 } else if n == 2 { u % 0x1_0000 } else if n == 4 { u % 0x1_0000_0000 } else { u };
            proof {
                assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, t0) == w by {
                    assert(val(a.ns@, q, t) == val(a.ns@, q, t0));
                    assert(val(a.ns@, q, x) == u);
                    assert(val(a.ns@, q, t) == (u as nat % bmod(n)) as u64);
                }
            }
            Some(w)
        },
        _ => None,
    }
}

} // verus!
