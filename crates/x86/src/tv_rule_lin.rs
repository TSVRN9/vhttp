//! Sums of multiples of one term, which is how LEA and SUB multiply by a small constant: `c * z + d * z` and `c * z - d * z` are one multiple of
//! `z`, `x + (-c) * z` is `x - c * z`, and a sum with a constant is multiplied out. 0 shifted is 0. And a mask of a truncation that keeps all it masks is the mask of the whole term, one of an OR
//! leaves out the side that it cuts off (how a register keeps its other bytes), and one of `k - v` to the bits of a shift count takes `k` modulo the width.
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

/// `lemma_lin` for two multiples of one term.
proof fn lemma_same(z: u64, c: u64, d: u64, add: bool, e: u64)
    requires e == if add { wrap(c + d) } else { wrap(c - d) },
    ensures op_val(Op::Mul, z, e) == op_val(if add { Op::Add } else { Op::Sub }, op_val(Op::Mul, z, c), op_val(Op::Mul, z, d)),
{
    hide(op_val);
    lemma_lin(z, c, d, 0);
}

/// `lemma_lin` for a sum with a multiple by a number that is less than 0.
proof fn lemma_less_of(z: u64, c: u64, x: u64, e: u64)
    requires e == wrap(0 - c),
    ensures op_val(Op::Sub, x, op_val(Op::Mul, z, e)) == op_val(Op::Add, x, op_val(Op::Mul, z, c)), op_val(Op::Sub, x, op_val(Op::Mul, z, e)) == op_val(Op::Add, op_val(Op::Mul, z, c), x),
{
    hide(op_val);
    lemma_lin(z, c, 0, x);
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
            assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Bc(Op::Mul, z, e)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by { lemma_same(val(a.ns@, q, z), c, d, add, e); }
        }
        return Some(Rw::Bc(Op::Mul, z, e));
    }
    if !add { return None; }
    if d >= 0x8000_0000_0000_0000 {
        let e = 0u64.wrapping_sub(d);
        proof {
            assert(e == wrap(0 - d));
            assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Ms(x, u, e)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by { lemma_less_of(val(a.ns@, q, u), d, val(a.ns@, q, x), e); }
        }
        return Some(Rw::Ms(x, u, e));
    }
    if c >= 0x8000_0000_0000_0000 {
        let e = 0u64.wrapping_sub(c);
        proof {
            assert(e == wrap(0 - c));
            assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Ms(y, z, e)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by { lemma_less_of(val(a.ns@, q, z), c, val(a.ns@, q, y), e); }
        }
        return Some(Rw::Ms(y, z, e));
    }
    None
}

/// `p` where the term is `0 - p`.
fn minus(a: &Arena, y: usize) -> (r: Option<usize>)
    requires a.wf(), a.has(y),
    ensures r matches Some(p) ==> p < y && forall|q: Rho| #[trigger] val(a.ns@, q, y) == op_val(Op::Sub, 0, val(a.ns@, q, p)),
{
    match a.ns[y] {
        Node::Bin(Op::Sub, w, p) => {
            proof { lemma_node_bin(*a, y, Op::Sub, w, p); }
            if !matches!(as_const(a, w), Some(0)) { return None; }
            proof { lemma_node_const(*a, w, 0); }
            Some(p)
        },
        _ => None,
    }
}

proof fn lemma_neg_one(x: u64, p: u64)
    ensures
        op_val(Op::Sub, x, op_val(Op::Mul, p, u64::MAX)) == op_val(Op::Add, x, p),
        op_val(Op::Sub, x, op_val(Op::Sub, 0, p)) == op_val(Op::Add, x, p),
        op_val(Op::Add, x, op_val(Op::Sub, 0, p)) == op_val(Op::Sub, x, p),
        op_val(Op::Add, op_val(Op::Sub, 0, p), x) == op_val(Op::Sub, x, p),
{
    let m = 0x1_0000_0000_0000_0000int;
    assert(p * (m - 1) == m * p - p) by (nonlinear_arith);
    vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(p as int, -p, m);
    vstd::arithmetic::div_mod::lemma_sub_mod_noop_right(x as int, -p, m);
    vstd::arithmetic::div_mod::lemma_add_mod_noop_right(x as int, -p, m);
}

/// `x - (0 - p)` is `x + p`, and `x + (0 - p)` is `x - p`: LLVM counts below 0 where MIR counts up.
pub fn r_plus(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    let add = match op { Op::Add => true, Op::Sub => false, _ => return None };
    if let Some(p) = minus(a, y) {
        let o = if add { Op::Sub } else { Op::Add };
        proof { assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::B(o, x, p)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by { lemma_neg_one(val(a.ns@, q, x), val(a.ns@, q, p)); } }
        return Some(Rw::B(o, x, p));
    }
    if add {
        // a sum with a constant keeps its constant outside
        if as_const(a, y).is_some() { return None; }
        let p = minus(a, x)?;
        proof { assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::B(Op::Sub, y, p)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by { lemma_neg_one(val(a.ns@, q, y), val(a.ns@, q, p)); } }
        return Some(Rw::B(Op::Sub, y, p));
    }
    let p = match a.ns[y] {
        Node::Bin(Op::Mul, p, w) => {
            proof { lemma_node_bin(*a, y, Op::Mul, p, w); }
            if !matches!(as_const(a, w), Some(0xffff_ffff_ffff_ffff)) { return None; }
            proof { lemma_node_const(*a, w, u64::MAX); }
            p
        },
        _ => return None,
    };
    proof { assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::B(Op::Add, x, p)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by { lemma_neg_one(val(a.ns@, q, x), val(a.ns@, q, p)); } }
    Some(Rw::B(Op::Add, x, p))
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
        (Op::Sub, Node::Bin(Op::Add, _, _)) => undo_past(a, op, x, y),
        _ => None,
    }
}

/// `((p + w) + c) - p` is `w + c`, and `((p + w) + c) - w` is `p + c`.
fn undo_past(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y), op == Op::Sub,
    ensures rw_right(*a, op, x, y, r),
{
    let (z, c) = with_const(a, x);
    let (p, w) = match a.ns[z] { Node::Bin(Op::Add, p, w) => (p, w), _ => return None };
    if p != y && w != y { return None; }
    proof { lemma_node_bin(*a, z, Op::Add, p, w); }
    let o = if p == y { w } else { p };
    proof {
        assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Bc(Op::Add, o, c)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by {
            assert(val(a.ns@, q, x) == op_val(Op::Add, val(a.ns@, q, z), c));
            lemma_turn(val(a.ns@, q, p), val(a.ns@, q, w));
            lemma_undo_past(val(a.ns@, q, y), val(a.ns@, q, o), c);
        }
    }
    Some(Rw::Bc(Op::Add, o, c))
}

proof fn lemma_undo_past(p: u64, w: u64, c: u64)
    ensures op_val(Op::Sub, op_val(Op::Add, op_val(Op::Add, p, w), c), p) == op_val(Op::Add, w, c),
{
    let m = 0x1_0000_0000_0000_0000int;
    vstd::arithmetic::div_mod::lemma_add_mod_noop_right(c as int, p + w, m);
    vstd::arithmetic::div_mod::lemma_small_mod(p as nat, m as nat);
    vstd::arithmetic::div_mod::lemma_sub_mod_noop(p + w + c, p as int, m);
}

/// `x` as `z + d`, `d` a constant.
fn with_const(a: &Arena, x: usize) -> (r: (usize, u64))
    requires a.wf(), a.has(x),
    ensures r.0 <= x, forall|q: Rho| #[trigger] val(a.ns@, q, x) == op_val(Op::Add, val(a.ns@, q, r.0), r.1),
{
    if let Node::Bin(Op::Add, z, w) = a.ns[x] {
        proof { lemma_node_bin(*a, x, Op::Add, z, w); }
        if let Some(d) = as_const(a, w) { proof { lemma_node_const(*a, w, d); } return (z, d); }
    }
    proof { assert forall|q: Rho| #[trigger] val(a.ns@, q, x) == op_val(Op::Add, val(a.ns@, q, x), 0) by { lemma_plus0(val(a.ns@, q, x)); } }
    (x, 0)
}

pub proof fn lemma_plus0(x: u64)
    ensures op_val(Op::Add, x, 0) == x,
{
    vstd::arithmetic::div_mod::lemma_small_mod(x as nat, 0x1_0000_0000_0000_0000);
}

/// `(b + p * k + d) - q * k` is `b + (p - q) * k + d`: the address of an element whose index was reduced, as MIR has it, where LLVM reduces the address.
pub fn r_at(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    if !op_eq(op, Op::Sub) { return None; }
    let (q0, j) = match a.ns[y] { Node::Bin(Op::Mul, q0, j) => (q0, j), _ => return None };
    let (x1, d) = with_const(a, x);
    let (b, w) = match a.ns[x1] { Node::Bin(Op::Add, b, w) => (b, w), _ => return None };
    proof { lemma_node_bin(*a, y, Op::Mul, q0, j); lemma_node_bin(*a, x1, Op::Add, b, w); }
    // the two parts of a sum stand in the order in which they came
    let turned = if let Node::Bin(Op::Mul, _, l) = a.ns[w] { l != j } else { true };
    let (b, w) = if turned { (w, b) } else { (b, w) };
    proof { assert forall|q: Rho| #[trigger] val(a.ns@, q, x1) == op_val(Op::Add, val(a.ns@, q, b), val(a.ns@, q, w)) by { lemma_turn(val(a.ns@, q, b), val(a.ns@, q, w)); } }
    let (p, k) = match a.ns[w] { Node::Bin(Op::Mul, p, k) => (p, k), _ => return None };
    proof { lemma_node_bin(*a, w, Op::Mul, p, k); }
    if j != k { return None; }
    let c = match as_const(a, k) { Some(c) => c, None => return None };
    proof {
        lemma_node_const(*a, k, c);
        assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::At(b, p, q0, c, d)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by {
            assert(val(a.ns@, q, x) == op_val(Op::Add, val(a.ns@, q, x1), d));
            lemma_at(val(a.ns@, q, b), val(a.ns@, q, p), val(a.ns@, q, q0), c, d);
        }
    }
    Some(Rw::At(b, p, q0, c, d))
}

proof fn lemma_turn(x: u64, y: u64)
    ensures op_val(Op::Add, x, y) == op_val(Op::Add, y, x),
{
}

/// The sum with the difference multiplied out.
proof fn lemma_at_l(b: u64, p: u64, w: u64, c: u64, d: u64)
    ensures op_val(Op::Add, op_val(Op::Add, b, op_val(Op::Mul, op_val(Op::Sub, p, w), c)), d) == wrap(b + (p * c - w * c) + d),
{
    use vstd::arithmetic::div_mod::*;
    let m = 0x1_0000_0000_0000_0000int;
    vstd::arithmetic::mul::lemma_mul_is_distributive_sub_other_way(c as int, p as int, w as int);
    let e = (p - w) * c;
    assert(op_val(Op::Mul, op_val(Op::Sub, p, w), c) == wrap(e)) by { lemma_mul_mod_noop_left(p - w, c as int, m); }
    lemma_add_mod_noop_right(b as int, e, m);
    lemma_add_mod_noop_right(d as int, b + e, m);
}

/// The address less the multiple.
proof fn lemma_at_r(b: u64, p: u64, w: u64, c: u64, d: u64)
    ensures op_val(Op::Sub, op_val(Op::Add, op_val(Op::Add, b, op_val(Op::Mul, p, c)), d), op_val(Op::Mul, w, c)) == wrap(b + (p * c - w * c) + d),
{
    use vstd::arithmetic::div_mod::*;
    let m = 0x1_0000_0000_0000_0000int;
    let (pc, wc) = ((p * c) as int, (w * c) as int);
    lemma_add_mod_noop_right(b as int, pc, m);
    lemma_add_mod_noop_right(d as int, b + pc, m);
    lemma_sub_mod_noop(b + pc + d, wc, m);
}

proof fn lemma_at(b: u64, p: u64, w: u64, c: u64, d: u64)
    ensures op_val(Op::Add, op_val(Op::Add, b, op_val(Op::Mul, op_val(Op::Sub, p, w), c)), d) == op_val(Op::Sub, op_val(Op::Add, op_val(Op::Add, b, op_val(Op::Mul, p, c)), d), op_val(Op::Mul, w, c)),
{
    hide(op_val);
    lemma_at_l(b, p, w, c, d);
    lemma_at_r(b, p, w, c, d);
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

/// The `k` of `z & k`.
fn masked(a: &Arena, x: usize) -> (r: Option<u64>)
    requires a.wf(), a.has(x),
    ensures r matches Some(k) ==> forall|q: Rho| #[trigger] val(a.ns@, q, x) & !k == 0,
{
    proof { assert(node_ok(a.ns@[x as int], x as int)); }
    if let Node::Bin(Op::And, u, w) = a.ns[x] {
        let k = match as_const(a, w) { Some(k) => k, None => return None };
        proof {
            lemma_node_bin(*a, x, Op::And, u, w);
            lemma_node_const(*a, w, k);
            assert forall|q: Rho| #[trigger] val(a.ns@, q, x) & !k == 0 by { let z = val(a.ns@, q, u); assert((z & k) & !k == 0) by (bit_vector); }
        }
        return Some(k);
    }
    None
}

/// `(u | (z & k)) & c` is `u & c` where `k` and `c` have no bit in common.
pub fn r_mask_or(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    if !op_eq(op, Op::And) { return None; }
    let c = match as_const(a, y) { Some(c) => c, None => return None };
    proof { assert(node_ok(a.ns@[x as int], x as int)); }
    let (u, w) = match a.ns[x] { Node::Bin(Op::Or, u, w) => (u, w), _ => return None };
    proof { lemma_node_const(*a, y, c); lemma_node_bin(*a, x, Op::Or, u, w); }
    if let Some(k) = masked(a, w) {
        if k & c == 0 {
            proof {
                assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Bc(op, u, c)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by {
                    let (p, z) = (val(a.ns@, q, u), val(a.ns@, q, w));
                    assert(k & c == 0 && z & !k == 0 ==> (p | z) & c == p & c) by (bit_vector);
                }
            }
            return Some(Rw::Bc(op, u, c));
        }
    }
    if let Some(k) = masked(a, u) {
        if k & c == 0 {
            proof {
                assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Bc(op, w, c)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by {
                    let (p, z) = (val(a.ns@, q, w), val(a.ns@, q, u));
                    assert(k & c == 0 && z & !k == 0 ==> (z | p) & c == p & c) by (bit_vector);
                }
            }
            return Some(Rw::Bc(op, w, c));
        }
    }
    None
}

/// `(k - v) & c` is `((k & c) - v) & c` for the `c` of a shift count.
pub fn r_mask_sub(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    if !op_eq(op, Op::And) { return None; }
    let c = match as_const(a, y) { Some(c) => c, None => return None };
    if c != 7 && c != 15 && c != 31 && c != 63 { return None; }
    proof { assert(node_ok(a.ns@[x as int], x as int)); }
    let (u, v) = match a.ns[x] { Node::Bin(Op::Sub, u, v) => (u, v), _ => return None };
    let k = match as_const(a, u) { Some(k) => k, None => return None };
    if k <= c { return None; }
    proof {
        lemma_node_const(*a, y, c);
        lemma_node_const(*a, u, k);
        lemma_node_bin(*a, x, Op::Sub, u, v);
        assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Km(k & c, v, c)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by {
            let z = val(a.ns@, q, v);
            assert(c == 7 || c == 15 || c == 31 || c == 63 ==> sub(k & c, z) & c == sub(k, z) & c) by (bit_vector);
            lemma_sub(k, z);
            lemma_sub(k & c, z);
        }
    }
    Some(Rw::Km(k & c, v, c))
}

/// `(z >> s) < c` is `z < c * 2^s`, as LLVM compares. Not where the shift cuts bytes: `tv_rule_part` and `ef_same::parted` read those.
pub fn r_lt_shr(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    if !op_eq(op, Op::Lt) { return None; }
    let c = match as_const(a, y) { Some(c) => c, None => return None };
    proof { assert(node_ok(a.ns@[x as int], x as int)); }
    let (z, w) = match a.ns[x] { Node::Bin(Op::Shr, z, w) => (z, w), _ => return None };
    let s = match as_const(a, w) { Some(s) => s, None => return None };
    if s >= 64 || s % 8 == 0 || (c << s) >> s != c { return None; }
    proof {
        lemma_node_const(*a, y, c);
        lemma_node_const(*a, w, s);
        lemma_node_bin(*a, x, Op::Shr, z, w);
        assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Bc(op, z, c << s)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by {
            let v = val(a.ns@, q, z);
            crate::tv_rule_msk::lemma_shr_is(v, s);
            assert(s < 64 && (c << s) >> s == c ==> ((v >> s) < c <==> v < (c << s))) by (bit_vector);
        }
    }
    Some(Rw::Bc(op, z, c << s))
}

/// `(y & z) < y` says that they differ.
pub fn r_lt_and(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    if !op_eq(op, Op::Lt) { return None; }
    proof { assert(node_ok(a.ns@[x as int], x as int)); }
    let (u, w) = match a.ns[x] { Node::Bin(Op::And, u, w) => (u, w), _ => return None };
    if u != y && w != y { return None; }
    proof {
        lemma_node_bin(*a, x, Op::And, u, w);
        assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Not(Op::Eq, x, y)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by {
            let (p, z) = (val(a.ns@, q, u), val(a.ns@, q, w));
            assert(p & z <= p && p & z <= z) by (bit_vector);
        }
    }
    Some(Rw::Not(Op::Eq, x, y))
}

/// `!u < y`, how Rust asks for `u64::MAX - u < y`, says that `u + y` is too much for a word: as the machine does, by the carry.
pub fn r_over(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    if !op_eq(op, Op::Lt) || as_const(a, y).is_some() { return None; }
    proof { assert(node_ok(a.ns@[x as int], x as int)); }
    let (u, w) = match a.ns[x] { Node::Bin(Op::Xor, u, w) => (u, w), _ => return None };
    match as_const(a, w) { Some(c) => if c != u64::MAX { return None; }, None => return None }
    proof {
        lemma_node_bin(*a, x, Op::Xor, u, w);
        lemma_node_const(*a, w, u64::MAX);
        assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Cy(u, y)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by { lemma_over(val(a.ns@, q, u), val(a.ns@, q, y)); }
    }
    Some(Rw::Cy(u, y))
}

/// `(k - u) + c` is `(k + c) - u`.
pub fn r_from(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    if !op_eq(op, Op::Add) { return None; }
    let c = match as_const(a, y) { Some(c) => c, None => return None };
    proof { assert(node_ok(a.ns@[x as int], x as int)); }
    let (t, u) = match a.ns[x] { Node::Bin(Op::Sub, t, u) => (t, u), _ => return None };
    let k = match as_const(a, t) { Some(k) => k, None => return None };
    proof {
        lemma_node_const(*a, y, c);
        lemma_node_bin(*a, x, Op::Sub, t, u);
        lemma_node_const(*a, t, k);
        assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Km(k.wrapping_add(c), u, u64::MAX)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by { lemma_from(k, val(a.ns@, q, u), c); }
    }
    Some(Rw::Km(k.wrapping_add(c), u, u64::MAX))
}

proof fn lemma_from(k: u64, u: u64, c: u64)
    ensures op_val(Op::And, op_val(Op::Sub, k.wrapping_add(c), u), u64::MAX) == op_val(Op::Add, op_val(Op::Sub, k, u), c),
{
    let (m, d) = (0x1_0000_0000_0000_0000int, op_val(Op::Sub, k.wrapping_add(c), u));
    assert(d & 0xffff_ffff_ffff_ffff == d) by (bit_vector);
    vstd::arithmetic::div_mod::lemma_sub_mod_noop(k + c, u as int, m);
    vstd::arithmetic::div_mod::lemma_small_mod(u as nat, m as nat);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(k - u, c as int, m);
    vstd::arithmetic::div_mod::lemma_small_mod(c as nat, m as nat);
    assert(k.wrapping_add(c) as int == (k + c) % m) by { if k + c < m { vstd::arithmetic::div_mod::lemma_small_mod((k + c) as nat, m as nat); } else { vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(k + c - m, m); vstd::arithmetic::div_mod::lemma_small_mod((k + c - m) as nat, m as nat); } }
}

/// `(k - u) < !u` is `u < k + 1`: the carry of `!u + (k + 1)`, whose sum is written `k - u`.
pub fn r_neg_over(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    if !op_eq(op, Op::Lt) { return None; }
    proof { assert(node_ok(a.ns@[x as int], x as int)); assert(node_ok(a.ns@[y as int], y as int)); }
    let (u, w) = match a.ns[y] { Node::Bin(Op::Xor, u, w) => (u, w), _ => return None };
    match as_const(a, w) { Some(c) => if c != u64::MAX { return None; }, None => return None }
    let (t, v) = match a.ns[x] { Node::Bin(Op::Sub, t, v) => (t, v), _ => return None };
    if u != v { return None; }
    let k = match as_const(a, t) { Some(k) => k, None => return None };
    if k == u64::MAX { return None; }
    proof {
        lemma_node_bin(*a, y, Op::Xor, u, w);
        lemma_node_const(*a, w, u64::MAX);
        lemma_node_bin(*a, x, Op::Sub, t, v);
        lemma_node_const(*a, t, k);
        assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Bc(Op::Lt, u, (k + 1) as u64)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by { lemma_neg_over(k, val(a.ns@, q, u)); }
    }
    Some(Rw::Bc(Op::Lt, u, k + 1))
}

proof fn lemma_neg_over(k: u64, u: u64)
    requires k < u64::MAX,
    ensures op_val(Op::Lt, op_val(Op::Sub, k, u), op_val(Op::Xor, u, u64::MAX)) == op_val(Op::Lt, u, (k + 1) as u64),
{
    assert(u ^ 0xffff_ffff_ffff_ffff == sub(0xffff_ffff_ffff_ffff, u)) by (bit_vector);
    lemma_sub(k, u);
    assert(u <= k ==> sub(k, u) == k - u);
    assert(u > k ==> sub(k, u) == add(sub(0xffff_ffff_ffff_ffff, sub(u, k)), 1)) by (bit_vector);
}

proof fn lemma_over(u: u64, z: u64)
    ensures op_val(Op::Lt, op_val(Op::Xor, u, u64::MAX), z) == op_val(Op::Lt, op_val(Op::Add, u, z), u),
{
    assert(u ^ 0xffff_ffff_ffff_ffff == sub(0xffff_ffff_ffff_ffff, u)) by (bit_vector);
    assert(op_val(Op::Xor, u, u64::MAX) == u64::MAX - u);
    let s = u + z;
    if s <= u64::MAX { vstd::arithmetic::div_mod::lemma_small_mod(s as nat, 0x1_0000_0000_0000_0000); } else {
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(s - 0x1_0000_0000_0000_0000, 0x1_0000_0000_0000_0000);
        vstd::arithmetic::div_mod::lemma_small_mod((s - 0x1_0000_0000_0000_0000) as nat, 0x1_0000_0000_0000_0000);
    }
}

proof fn lemma_sub(x: u64, z: u64)
    ensures op_val(Op::Sub, x, z) == sub(x, z),
{
    let d = x - z;
    if d >= 0 { vstd::arithmetic::div_mod::lemma_small_mod(d as nat, 0x1_0000_0000_0000_0000); } else {
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(d, 0x1_0000_0000_0000_0000);
        vstd::arithmetic::div_mod::lemma_small_mod((d + 0x1_0000_0000_0000_0000) as nat, 0x1_0000_0000_0000_0000);
        assert(sub(x, z) as int == d + 0x1_0000_0000_0000_0000) by { assert(x < z ==> sub(x, z) == add(sub(0xffff_ffff_ffff_ffff, sub(z, x)), 1)) by (bit_vector); }
    }
}

proof fn lemma_compl(x: u64, u: u64)
    ensures op_val(Op::Add, x, op_val(Op::Xor, u, u64::MAX)) == op_val(Op::Sub, op_val(Op::Sub, x, u), 1), op_val(Op::Add, op_val(Op::Xor, u, u64::MAX), x) == op_val(Op::Sub, op_val(Op::Sub, x, u), 1),
{
    assert(u ^ 0xffff_ffff_ffff_ffff == sub(0xffff_ffff_ffff_ffff, u)) by (bit_vector);
    assert(op_val(Op::Xor, u, u64::MAX) == u64::MAX - u);
}

/// `x + !u` is `x - u - 1`, unless `!u` is a sum that stays within a word (`tv_rule_ones`).
pub fn r_compl(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    hide(op_val);
    if !op_eq(op, Op::Add) { return None; }
    proof { assert(node_ok(a.ns@[x as int], x as int) && node_ok(a.ns@[y as int], y as int)); }
    if let Node::Bin(Op::Xor, u, w) = a.ns[y] {
        if let Some(c) = as_const(a, w) {
            if c == u64::MAX && crate::tv_rule_ones::masked(a, u, None).is_none() {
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
            if c == u64::MAX && crate::tv_rule_ones::masked(a, u, None).is_none() {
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

proof fn lemma_less_compl(x: u64, u: u64)
    ensures op_val(Op::Sub, x, op_val(Op::Xor, u, u64::MAX)) == op_val(Op::Add, op_val(Op::Add, x, u), 1),
{
    let m = 0x1_0000_0000_0000_0000int;
    assert(u ^ 0xffff_ffff_ffff_ffff == sub(0xffff_ffff_ffff_ffff, u)) by (bit_vector);
    assert(op_val(Op::Xor, u, u64::MAX) == u64::MAX - u);
    vstd::arithmetic::div_mod::lemma_add_mod_noop((x + u) as int, 1, m);
    vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(x - (u64::MAX - u), m);
}

/// `x - !u` is `x + u + 1`.
pub fn r_less_compl(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    hide(op_val);
    if !op_eq(op, Op::Sub) { return None; }
    proof { assert(node_ok(a.ns@[y as int], y as int)); }
    if let Node::Bin(Op::Xor, u, w) = a.ns[y] {
        if let Some(c) = as_const(a, w) {
            if c == u64::MAX {
                proof {
                    lemma_node_bin(*a, y, Op::Xor, u, w);
                    lemma_node_const(*a, w, c);
                    assert forall|q: Rho| #[trigger] val(a.ns@, q, x) == val(a.ns@, q, x) implies op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) == rw_val(a.ns@, q, Rw::Sum(Op::Add, x, u, 1)) by { lemma_less_compl(val(a.ns@, q, x), val(a.ns@, q, u)); }
                }
                return Some(Rw::Sum(Op::Add, x, u, 1));
            }
        }
    }
    None
}

proof fn lemma_konst(x: u64, c: u64, u: u64)
    ensures op_val(Op::Add, x, op_val(Op::Sub, c, u)) == op_val(Op::Sub, op_val(Op::Sub, x, u), wrap(-c)), op_val(Op::Add, op_val(Op::Sub, c, u), x) == op_val(Op::Sub, op_val(Op::Sub, x, u), wrap(-c)),
{
    let m = 0x1_0000_0000_0000_0000int;
    vstd::arithmetic::div_mod::lemma_add_mod_noop_right(x as int, c - u, m);
    vstd::arithmetic::div_mod::lemma_sub_mod_noop(x - u, -c, m);
}

fn neg(c: u64) -> (r: u64)
    ensures r == wrap(-c),
{
    proof { if c == 0 { assert(wrap(0) == 0); } else { vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(-c as int, 0x1_0000_0000_0000_0000); vstd::arithmetic::div_mod::lemma_small_mod((0x1_0000_0000_0000_0000 - c) as nat, 0x1_0000_0000_0000_0000); } }
    if c == 0 { 0 } else { u64::MAX - c + 1 }
}

/// `c - u` for a constant `c`.
fn from_konst(a: &Arena, y: usize) -> (r: Option<(u64, usize)>)
    requires a.wf(), a.has(y),
    ensures r matches Some((c, u)) ==> u < y && forall|q: Rho| #[trigger] val(a.ns@, q, y) == op_val(Op::Sub, c, val(a.ns@, q, u)),
{
    if let Node::Bin(Op::Sub, w, u) = a.ns[y] {
        proof { lemma_node_bin(*a, y, Op::Sub, w, u); }
        let c = as_const(a, w)?;
        proof { lemma_node_const(*a, w, c); }
        return Some((c, u));
    }
    None
}

/// `x + (c - u)` is `(x - u) + c`: a sum keeps its constant outside. NOT of 32 bits is such a difference.
pub fn r_konst(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    if !op_eq(op, Op::Add) || as_const(a, x).is_some() || as_const(a, y).is_some() { return None; }
    if let Some((c, u)) = from_konst(a, y) {
        let d = neg(c);
        proof { assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Sum(Op::Sub, x, u, d)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by { lemma_konst(val(a.ns@, q, x), c, val(a.ns@, q, u)); } }
        return Some(Rw::Sum(Op::Sub, x, u, d));
    }
    let (c, u) = from_konst(a, x)?;
    let d = neg(c);
    proof { assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Sum(Op::Sub, y, u, d)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by { lemma_konst(val(a.ns@, q, y), c, val(a.ns@, q, u)); } }
    Some(Rw::Sum(Op::Sub, y, u, d))
}

} // verus!
