//! Sums of multiples of one term, which is how LEA and SUB multiply by a small constant: `c * z + d * z` and `c * z - d * z` are one multiple of
//! `z`, `x + (-c) * z` is `x - c * z`, and a sum with a constant is multiplied out. 0 shifted is 0. And a mask of a truncation that keeps all it masks is the mask of the whole term.
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::lemma2_to64;
use vstd::prelude::*;

verus! {

/// `x` as `c * z`.
fn multiple(a: &Arena, x: usize) -> (r: (usize, u64))
    requires a.wf(), a.has(x),
    ensures a.has(r.0), forall|q: Rho| #[trigger] val(a.ns@, q, x) == op_val(Op::Mul, val(a.ns@, q, r.0), r.1),
{
    proof {
        assert(node_ok(a.ns@[x as int], x as int));
        assert forall|q: Rho| #[trigger] val(a.ns@, q, x) == op_val(Op::Mul, val(a.ns@, q, x), 1) by {
            vstd::arithmetic::div_mod::lemma_small_mod(val(a.ns@, q, x) as nat, 0x1_0000_0000_0000_0000);
        }
    }
    if let Node::Bin(Op::Mul, z, w) = a.ns[x] {
        if let Some(c) = as_const(a, w) {
            proof {
                lemma_node_bin(*a, x, Op::Mul, z, w);
                lemma_node_const(*a, w, c);
            }
            return (z, c);
        }
    }
    (x, 1)
}

#[verifier::spinoff_prover]
proof fn lemma_lin(z: u64, c: u64, d: u64, x: u64)
    ensures
        op_val(Op::Add, op_val(Op::Mul, z, c), op_val(Op::Mul, z, d)) == op_val(Op::Mul, z, wrap(c + d)),
        op_val(Op::Sub, op_val(Op::Mul, z, c), op_val(Op::Mul, z, d)) == op_val(Op::Mul, z, wrap(c - d)),
        op_val(Op::Add, x, op_val(Op::Mul, z, c)) == op_val(Op::Sub, x, op_val(Op::Mul, z, wrap(0 - c))),
        op_val(Op::Add, op_val(Op::Mul, z, c), x) == op_val(Op::Sub, x, op_val(Op::Mul, z, wrap(0 - c))),
{
    let m = 0x1_0000_0000_0000_0000int;
    vstd::arithmetic::div_mod::lemma_add_mod_noop(z * c, z * d, m);
    vstd::arithmetic::div_mod::lemma_sub_mod_noop(z * c, z * d, m);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_right(z as int, c + d, m);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_right(z as int, c - d, m);
    vstd::arithmetic::div_mod::lemma_mul_mod_noop_right(z as int, 0 - c, m);
    assert(z * c + z * d == z * (c + d) && z * c - z * d == z * (c - d) && z * (0 - c) == -(z * c)) by (nonlinear_arith);
    vstd::arithmetic::div_mod::lemma_add_mod_noop_right(x as int, z * c, m);
    vstd::arithmetic::div_mod::lemma_sub_mod_noop_right(x as int, -(z * c), m);
}

#[verifier::spinoff_prover]
pub fn r_lin(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    hide(op_val);
    let add = match op { Op::Add => true, Op::Sub => false, _ => return None };
    if as_const(a, x).is_some() || as_const(a, y).is_some() { return None; }
    let (z, c) = multiple(a, x);
    let (u, d) = multiple(a, y);
    if z == u {
        let e = if add { c.wrapping_add(d) } else { c.wrapping_sub(d) };
        proof {
            assert(e == if add { wrap(c + d) } else { wrap(c - d) });
            assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Bc(Op::Mul, z, e)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by { lemma_lin(val(a.ns@, q, z), c, d, 0); }
        }
        return Some(Rw::Bc(Op::Mul, z, e));
    }
    if !add { return None; }
    if d >= 0x8000_0000_0000_0000 {
        let e = 0u64.wrapping_sub(d);
        proof {
            assert(e == wrap(0 - d));
            assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Ms(x, u, e)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by { lemma_lin(val(a.ns@, q, u), d, 0, val(a.ns@, q, x)); }
        }
        return Some(Rw::Ms(x, u, e));
    }
    if c >= 0x8000_0000_0000_0000 {
        let e = 0u64.wrapping_sub(c);
        proof {
            assert(e == wrap(0 - c));
            assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Ms(y, z, e)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by { lemma_lin(val(a.ns@, q, z), c, 0, val(a.ns@, q, y)); }
        }
        return Some(Rw::Ms(y, z, e));
    }
    None
}

proof fn lemma_undo(p: u64, w: u64)
    ensures wrap(wrap(p + w) - p) == w, wrap(wrap(p + w) - w) == p,
{
    let m = 0x1_0000_0000_0000_0000int;
    let s = wrap(p + w) as int;
    assert(s == p + w || s == p + w - m);
    assert((s - p) % m == w) by (nonlinear_arith) requires s == p + w || s == p + w - m, 0 <= w < m, m == 0x1_0000_0000_0000_0000int;
    assert((s - w) % m == p) by (nonlinear_arith) requires s == p + w || s == p + w - m, 0 <= p < m, m == 0x1_0000_0000_0000_0000int;
}

/// `(p + w) - p` is `w`, and `(p + w) - w` is `p`: a length from the two ends of a range.
pub fn r_undo(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    match (op, a.ns[x]) {
        (Op::Sub, Node::Bin(Op::Add, p, w)) if p == y || w == y => {
            proof {
                lemma_node_bin(*a, x, Op::Add, p, w);
                assert forall|q: Rho| #[trigger] op_val(Op::Sub, val(a.ns@, q, x), val(a.ns@, q, y)) == val(a.ns@, q, if p == y { w } else { p }) by { reveal(op_val); lemma_undo(val(a.ns@, q, p), val(a.ns@, q, w)); }
            }
            Some(Rw::Is(if p == y { w } else { p }))
        },
        _ => None,
    }
}

/// `x - (p + c)` is `(x - p) - c`: a constant goes to the outside, as it does from the left.
pub fn r_less(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    if !op_eq(op, Op::Sub) { return None; }
    let (p, w) = match a.ns[y] { Node::Bin(Op::Add, p, w) => (p, w), _ => return None };
    proof { lemma_node_bin(*a, y, Op::Add, p, w); }
    if as_const(a, w).is_none() { return None; }
    proof {
        assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Tri(Op::Sub, x, p, w)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by {
            lemma_less(val(a.ns@, q, x), val(a.ns@, q, p), val(a.ns@, q, w));
        }
    }
    Some(Rw::Tri(Op::Sub, x, p, w))
}

proof fn lemma_less(x: u64, p: u64, c: u64)
    ensures op_val(Op::Sub, op_val(Op::Sub, x, p), c) == op_val(Op::Sub, x, op_val(Op::Add, p, c)),
{
    let m = 0x1_0000_0000_0000_0000int;
    vstd::arithmetic::div_mod::lemma_sub_mod_noop(x - p, c as int, m);
    vstd::arithmetic::div_mod::lemma_small_mod(c as nat, m as nat);
    vstd::arithmetic::div_mod::lemma_sub_mod_noop_right(x as int, p + c, m);
}

/// `(p + w) * c` is `p * c + w * c`: the address of the element after the one at `p` is written as the machine counts it.
pub fn r_dist(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    if !op_eq(op, Op::Mul) { return None; }
    let c = match as_const(a, y) { Some(c) => c, None => return None };
    let (p, w) = match a.ns[x] { Node::Bin(Op::Add, p, w) => (p, w), _ => return None };
    proof { lemma_node_bin(*a, x, Op::Add, p, w); }
    let d = match as_const(a, w) { Some(d) => d, None => return None };
    let k = d.wrapping_mul(c);
    proof {
        lemma_node_const(*a, y, c);
        lemma_node_const(*a, w, d);
        assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Ma(p, c, k)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by {
            crate::tv_rule_or::lemma_dist(val(a.ns@, q, p), d, c);
        }
    }
    Some(Rw::Ma(p, c, k))
}

/// 0 shifted.
pub fn r_zero(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    match op { Op::Shl | Op::Shr => {}, _ => return None }
    if !matches!(as_const(a, x), Some(0)) { return None; }
    proof {
        lemma_node_const(*a, x, 0);
        assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::C(0)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by {
            let p = pow2((val(a.ns@, q, y) % 64) as nat);
            vstd::arithmetic::power2::lemma_pow2_pos((val(a.ns@, q, y) % 64) as nat);
            vstd::arithmetic::div_mod::lemma_div_of0(p as int);
            assert(0 * p == 0) by (nonlinear_arith);
        }
    }
    Some(Rw::C(0))
}

/// `Low(n, z) & c` for `c` within the `n` bytes.
pub fn r_mask(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    if !op_eq(op, Op::And) { return None; }
    let c = match as_const(a, y) { Some(c) => c, None => return None };
    proof { assert(node_ok(a.ns@[x as int], x as int)); }
    let (n, z) = match a.ns[x] { Node::Low(n, z) => (n, z), _ => return None };
    if c > mask_of(n) { return None; }
    proof {
        lemma_node_const(*a, y, c);
        assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Bc(op, z, c)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by {
            let v = val(a.ns@, q, z);
            assert(c <= 0xff ==> (v % 0x100) & c == v & c) by (bit_vector);
            assert(c <= 0xffff ==> (v % 0x1_0000) & c == v & c) by (bit_vector);
            assert(c <= 0xffff_ffff ==> (v % 0x1_0000_0000) & c == v & c) by (bit_vector);
            if bmod(n) == 0x1_0000_0000_0000_0000 { vstd::arithmetic::div_mod::lemma_small_mod(v as nat, bmod(n)); }
        }
    }
    Some(Rw::Bc(op, z, c))
}

proof fn lemma_compl(x: u64, u: u64)
    ensures op_val(Op::Add, x, op_val(Op::Xor, u, u64::MAX)) == op_val(Op::Sub, op_val(Op::Sub, x, u), 1), op_val(Op::Add, op_val(Op::Xor, u, u64::MAX), x) == op_val(Op::Sub, op_val(Op::Sub, x, u), 1),
{
    assert(u ^ 0xffff_ffff_ffff_ffff == sub(0xffff_ffff_ffff_ffff, u)) by (bit_vector);
    assert(op_val(Op::Xor, u, u64::MAX) == u64::MAX - u);
}

/// `x + !u` is `x - u - 1`.
pub fn r_compl(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    hide(op_val);
    if !op_eq(op, Op::Add) { return None; }
    proof { assert(node_ok(a.ns@[x as int], x as int) && node_ok(a.ns@[y as int], y as int)); }
    if let Node::Bin(Op::Xor, u, w) = a.ns[y] {
        if let Some(c) = as_const(a, w) {
            if c == u64::MAX {
                proof {
                    lemma_node_bin(*a, y, Op::Xor, u, w);
                    lemma_node_const(*a, w, c);
                    assert forall|q: Rho| #[trigger] val(a.ns@, q, x) == val(a.ns@, q, x) implies op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) == rw_val(a.ns@, q, Rw::Sum(Op::Sub, x, u, 1)) by { lemma_compl(val(a.ns@, q, x), val(a.ns@, q, u)); }
                }
                return Some(Rw::Sum(Op::Sub, x, u, 1));
            }
        }
    }
    if let Node::Bin(Op::Xor, u, w) = a.ns[x] {
        if let Some(c) = as_const(a, w) {
            if c == u64::MAX {
                proof {
                    lemma_node_bin(*a, x, Op::Xor, u, w);
                    lemma_node_const(*a, w, c);
                    assert forall|q: Rho| #[trigger] val(a.ns@, q, y) == val(a.ns@, q, y) implies op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) == rw_val(a.ns@, q, Rw::Sum(Op::Sub, y, u, 1)) by { lemma_compl(val(a.ns@, q, y), val(a.ns@, q, u)); }
                }
                return Some(Rw::Sum(Op::Sub, y, u, 1));
            }
        }
    }
    None
}

} // verus!
