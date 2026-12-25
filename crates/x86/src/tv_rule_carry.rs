//! The rule of a carry: `x + y < y` is `x + y < x`, and `x + c < x` for a constant `c` is `!(x < 2^64 - c)`, the comparison LLVM
//! makes of it. `x < x - y`, the borrow, is `x < y`. `carry` builds the first from the operands themselves, whatever became of their sum.
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

proof fn lemma_carry_side(p: u64, r: u64)
    ensures ({
        let s = op_val(Op::Add, p, r);
        &&& (s < p) == (p + r > u64::MAX) && (s < r) == (p + r > u64::MAX)
        &&& r != 0 ==> (s < p) == !(p < (0u64).wrapping_sub(r))
    }),
{
}

pub fn r_carry(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    if !op_eq(op, Op::Lt) {
        return None;
    }
    let (p, q) = match a.ns[x] { Node::Bin(Op::Add, p, q) => (p, q), _ => return None };
    proof { lemma_node_bin(*a, x, Op::Add, p, q); }
    if y != p && y != q {
        return None;
    }
    if let Some(c) = as_const(a, q) {
        if c != 0 {
            proof {
                lemma_node_const(*a, q, c);
                assert forall|v: Rho| #[trigger] rw_val(a.ns@, v, Rw::Nc(Op::Lt, p, (0u64).wrapping_sub(c))) == op_val(op, val(a.ns@, v, x), val(a.ns@, v, y)) by {
                    lemma_carry_side(val(a.ns@, v, p), c);
                }
            }
            return Some(Rw::Nc(Op::Lt, p, (0u64).wrapping_sub(c)));
        }
    }
    if y == q && p != q {
        proof {
            assert forall|v: Rho| #[trigger] rw_val(a.ns@, v, Rw::B(Op::Lt, x, p)) == op_val(op, val(a.ns@, v, x), val(a.ns@, v, y)) by {
                lemma_carry_side(val(a.ns@, v, p), val(a.ns@, v, q));
            }
        }
        return Some(Rw::B(Op::Lt, x, p));
    }
    None
}

proof fn lemma_borrow(x: u64, y: u64)
    ensures
        op_val(Op::Lt, x, op_val(Op::Sub, x, y)) == op_val(Op::Lt, x, y),
        y != 0 ==> op_val(Op::Lt, x, op_val(Op::Add, x, y)) == op_val(Op::Lt, x, (0u64).wrapping_sub(y)),
{
}

/// `x < x - y` is `x < y`, the borrow, and `x < x + c` for a constant `c`, not 0, is `x < 2^64 - c`.
pub fn r_borrow(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    if !op_eq(op, Op::Lt) { return None; }
    let (sub, p, q) = match a.ns[y] { Node::Bin(Op::Sub, p, q) => (true, p, q), Node::Bin(Op::Add, p, q) => (false, p, q), _ => return None };
    if p != x { return None; }
    proof { lemma_node_bin(*a, y, if sub { Op::Sub } else { Op::Add }, p, q); }
    if sub {
        proof { assert forall|v: Rho| #[trigger] rw_val(a.ns@, v, Rw::B(Op::Lt, x, q)) == op_val(op, val(a.ns@, v, x), val(a.ns@, v, y)) by { lemma_borrow(val(a.ns@, v, x), val(a.ns@, v, q)); } }
        return Some(Rw::B(Op::Lt, x, q));
    }
    match as_const(a, q) {
        Some(c) if c != 0 => {
            proof {
                lemma_node_const(*a, q, c);
                assert forall|v: Rho| #[trigger] rw_val(a.ns@, v, Rw::Bc(Op::Lt, x, (0u64).wrapping_sub(c))) == op_val(op, val(a.ns@, v, x), val(a.ns@, v, y)) by { lemma_borrow(val(a.ns@, v, x), c); }
            }
            Some(Rw::Bc(Op::Lt, x, (0u64).wrapping_sub(c)))
        },
        _ => None,
    }
}

/// The carry of `s = x + y`: `s` below an operand, a constant only if both are, else the older one.
pub fn carry(a: &mut Arena, s: usize, x: usize, y: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(s), old(a).has(x), old(a).has(y),
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho| val(old(a).ns@, q, s) == op_val(Op::Add, val(old(a).ns@, q, x), val(old(a).ns@, q, y))
            ==> #[trigger] val(final(a).ns@, q, r) == op_val(Op::Lt, val(old(a).ns@, q, s), val(old(a).ns@, q, x)),
{
    let z = if as_const(a, x).is_some() || (y < x && as_const(a, y).is_none()) { y } else { x };
    let ghost a0 = *a;
    let r = bin(a, Op::Lt, s, z, 8);
    proof {
        assert forall|q: Rho| val(a0.ns@, q, s) == op_val(Op::Add, val(a0.ns@, q, x), val(a0.ns@, q, y))
            implies #[trigger] val(a.ns@, q, r) == op_val(Op::Lt, val(a0.ns@, q, s), val(a0.ns@, q, x)) by {
            lemma_carry_side(val(a0.ns@, q, x), val(a0.ns@, q, y));
        }
    }
    r
}

} // verus!
