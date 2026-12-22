//! Masks made of a bit (docs/x86/design.md §8.4). For `b` at most 1: `1 - b` and `b ^ 1` are `b == 0`; `b & 1` is `b`; `(b == 0) - 1` and
//! `(b - 1) ^ -1` are `0 - b`; `0 - (b == 0)` and `(0 - b) ^ -1` are `b - 1`. So each mask has one of the two forms `0 - b` and `b - 1`.
//! For any `x`, `-1 - x` is `x ^ -1`.
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// `t` is `b == 0` for a `b` at most 1.
fn negated(a: &Arena, t: usize) -> (r: Option<usize>)
    requires a.wf(), a.has(t),
    ensures r matches Some(b) ==> a.has(b) && forall|q: Rho| #[trigger] val(a.ns@, q, t) == 1 - val(a.ns@, q, b) && val(a.ns@, q, b) <= 1,
{
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    match a.ns[t] {
        Node::Bin(Op::Eq, b, z) => if matches!(as_const(a, z), Some(0)) && ub(a, b, 8) <= 1 {
            proof {
                lemma_node_bin(*a, t, Op::Eq, b, z);
                lemma_node_const(*a, z, 0);
                assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == 1 - val(a.ns@, q, b) && val(a.ns@, q, b) <= 1 by { let _ = val(a.ns@, q, z); }
            }
            Some(b)
        } else { None },
        _ => None,
    }
}

proof fn lemma_masks(b: u64)
    requires b <= 1,
    ensures
        op_val(Op::Sub, 1, b) == 1 - b, op_val(Op::Xor, b, 1) == 1 - b, op_val(Op::And, b, 1) == b,
        op_val(Op::Add, (1 - b) as u64, u64::MAX) == op_val(Op::Sub, 0, b),
        op_val(Op::Sub, 0, (1 - b) as u64) == op_val(Op::Add, b, u64::MAX),
        op_val(Op::Xor, op_val(Op::Add, b, u64::MAX), u64::MAX) == op_val(Op::Sub, 0, b),
        op_val(Op::Xor, op_val(Op::Sub, 0, b), u64::MAX) == op_val(Op::Add, b, u64::MAX),
{
    let m = 0x1_0000_0000_0000_0000int;
    assert(wrap(1 - b) == 1 - b);
    assert(0u64 ^ 1 == 1 && 1u64 ^ 1 == 0 && 0u64 & 1 == 0 && 1u64 & 1 == 1 && 0u64 ^ 0xffff_ffff_ffff_ffff == 0xffff_ffff_ffff_ffff && 0xffff_ffff_ffff_ffffu64 ^ 0xffff_ffff_ffff_ffff == 0) by (bit_vector);
    assert(wrap(m - 1) == u64::MAX && wrap(m) == 0 && wrap(-1) == u64::MAX && wrap(0) == 0) by { vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(-1, m, -1, m - 1); }
}

proof fn lemma_not(b: u64)
    ensures wrap(u64::MAX - b) == b ^ u64::MAX,
{
    assert(sub(0xffff_ffff_ffff_ffff, b) == b ^ 0xffff_ffff_ffff_ffff) by (bit_vector);
    vstd::arithmetic::div_mod::lemma_small_mod((u64::MAX - b) as nat, 0x1_0000_0000_0000_0000);
}

pub fn r_bool(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    hide(op_val);
    proof { assert(node_ok(a.ns@[x as int], x as int)); }
    match op {
        Op::Sub => match as_const(a, x) {
            Some(1) => if ub(a, y, 8) <= 1 {
                proof {
                    lemma_node_const(*a, x, 1);
                    assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Bc(Op::Eq, y, 0)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by { reveal(op_val); lemma_masks(val(a.ns@, q, y)); }
                }
                Some(Rw::Bc(Op::Eq, y, 0))
            } else { None },
            Some(0) => match negated(a, y) {
                Some(b) => {
                    proof {
                        lemma_node_const(*a, x, 0);
                        assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Bc(Op::Add, b, u64::MAX)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by { let _ = val(a.ns@, q, y); lemma_masks(val(a.ns@, q, b)); }
                    }
                    Some(Rw::Bc(Op::Add, b, u64::MAX))
                },
                None => None,
            },
            Some(u64::MAX) => {
                proof {
                    lemma_node_const(*a, x, u64::MAX);
                    assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Bc(Op::Xor, y, u64::MAX)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by { reveal(op_val); lemma_not(val(a.ns@, q, y)); }
                }
                Some(Rw::Bc(Op::Xor, y, u64::MAX))
            },
            _ => None,
        },
        Op::Xor => {
            let c = match as_const(a, y) { Some(c) => c, None => return None };
            proof { lemma_node_const(*a, y, c); }
            if c == 1 && ub(a, x, 8) <= 1 {
                proof {
                    assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Bc(Op::Eq, x, 0)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by { reveal(op_val); lemma_masks(val(a.ns@, q, x)); }
                }
                return Some(Rw::Bc(Op::Eq, x, 0));
            }
            if c != u64::MAX { return None; }
            match a.ns[x] {
                Node::Bin(Op::Sub, z, b) => if matches!(as_const(a, z), Some(0)) && ub(a, b, 8) <= 1 {
                    proof {
                        lemma_node_bin(*a, x, Op::Sub, z, b);
                        lemma_node_const(*a, z, 0);
                        assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Bc(Op::Add, b, u64::MAX)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by { let _ = val(a.ns@, q, z); lemma_masks(val(a.ns@, q, b)); }
                    }
                    Some(Rw::Bc(Op::Add, b, u64::MAX))
                } else { None },
                Node::Bin(Op::Add, b, k) => if matches!(as_const(a, k), Some(u64::MAX)) && ub(a, b, 8) <= 1 {
                    proof {
                        lemma_node_bin(*a, x, Op::Add, b, k);
                        lemma_node_const(*a, k, u64::MAX);
                        assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Ng(b)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by { let _ = val(a.ns@, q, k); lemma_masks(val(a.ns@, q, b)); }
                    }
                    Some(Rw::Ng(b))
                } else { None },
                _ => None,
            }
        },
        Op::And => if matches!(as_const(a, y), Some(1)) && ub(a, x, 8) <= 1 {
            proof {
                lemma_node_const(*a, y, 1);
                assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Is(x)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by { lemma_masks(val(a.ns@, q, x)); }
            }
            Some(Rw::Is(x))
        } else { None },
        Op::Add => if matches!(as_const(a, y), Some(u64::MAX)) {
            match negated(a, x) {
                Some(b) => {
                    proof {
                        lemma_node_const(*a, y, u64::MAX);
                        assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Ng(b)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by { let _ = val(a.ns@, q, x); lemma_masks(val(a.ns@, q, b)); }
                    }
                    Some(Rw::Ng(b))
                },
                None => None,
            }
        } else { None },
        _ => None,
    }
}

} // verus!
