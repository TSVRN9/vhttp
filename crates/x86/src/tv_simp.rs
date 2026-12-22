//! Rewrites that need the facts of a path, or only the low bytes of a term (docs/x86/design.md §8.3).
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

fn cst(a: &Arena, t: usize) -> (r: Option<u64>)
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
            if above(a, m, u) {
                proof {
                    assert forall|q: Rho| #[trigger] val(a.ns@, q, x) as nat % bmod(n) == val(a.ns@, q, z) as nat % bmod(n) by {
                        lemma_low_or(val(a.ns@, q, u), val(a.ns@, q, u), val(a.ns@, q, z), n);
                        let v = val(a.ns@, q, u);
                        assert(v & v == v) by (bit_vector);
                    }
                }
                strip(a, n, z, fuel - 1)
            } else if above(a, m, z) {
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
        _ => x,
    }
}

/// The bits of `m` are 0 in `u`, a masked term.
fn above(a: &Arena, m: u64, u: usize) -> (r: bool)
    requires a.wf(), a.has(u),
    ensures r ==> forall|q: Rho| #[trigger] val(a.ns@, q, u) & m == 0,
{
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
    false
}

/// `x & k` is `x` when the facts keep `x` within the ones of `k`.
pub fn narrow(a: &Arena, fs: &Vec<Fact>, i: usize) -> (r: usize)
    requires a.wf(), a.has(i), facts_in(a.ns@, fs@),
    ensures a.has(r), r <= i, forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, r) == val(a.ns@, q, i),
        forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, i) == val(a.ns@, q, r),
{
    if let Node::Bin(Op::And, x, y) = a.ns[i] {
        proof { lemma_node_bin(*a, i, Op::And, x, y); }
        if let Some(k) = cst(a, y) {
            if (k == 1 || k == 0xff || k == 0xffff || k == 0xffff_ffff) && range(a, fs, x).1 <= k {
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
    i
}

/// `known`, also for what is computed from known terms: a branch the facts of the path decide.
pub fn known_ev(a: &Arena, fs: &Vec<Fact>, t: usize, fuel: u8) -> (r: Option<u64>)
    requires a.wf(), a.has(t), facts_in(a.ns@, fs@),
    ensures r matches Some(v) ==> forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, t) == v,
    decreases fuel,
{
    if let Some(v) = known(a, fs, t) { return Some(v); }
    if fuel == 0 { return None; }
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    match a.ns[t] {
        Node::Bin(op, x, y) => {
            proof { lemma_node_bin(*a, t, op, x, y); }
            let u = match known_ev(a, fs, x, fuel - 1) { Some(u) => u, None => return None };
            let v = match known_ev(a, fs, y, fuel - 1) { Some(v) => v, None => return None };
            let w = op_x(op, u, v);
            proof {
                assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, t) == w by {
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
                assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, t) == w by {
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
