//! **A sum in which a term is taken away and added again**: `w + (u - w)` is `u`, wherever in the two sums `w` is. Where a loop's counter is a number by the facts, `len - at` say, `at + counter` is
//! such a sum, and the two sides have it in other orders.
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// `t - w`, where `w` is a summand of `t`; `t + w` with `on`, where it is one that is taken away.
fn off(a: &mut Arena, t: usize, w: usize, on: bool, fuel: u8) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(t), old(a).has(w),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(r) ==> final(a).has(r) && forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == op_val(if on { Op::Add } else { Op::Sub }, val(old(a).ns@, q, t), val(old(a).ns@, q, w)),
    decreases fuel,
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); assert(node_ok(a.ns@[t as int], t as int)); }
    if fuel == 0 { return None; }
    if !on && t == w { return Some(konst(a, 0)); }
    let (op, x, y) = match a.ns[t] { Node::Bin(op, x, y) => if matches!(op, Op::Add | Op::Sub) { (op, x, y) } else { return None }, _ => return None };
    proof { lemma_node_bin(*a, t, op, x, y); }
    if on && y == w && matches!(op, Op::Sub) {
        proof { assert forall|q: Rho| #[trigger] val(a.ns@, q, x) == op_val(Op::Add, val(a0.ns@, q, t), val(a0.ns@, q, w)) by { lemma_back(val(a0.ns@, q, x), val(a0.ns@, q, y)); } }
        return Some(x);
    }
    if let Some(u) = off(a, x, w, on, fuel - 1) {
        let ghost a1 = *a;
        let r = bin(a, op, u, y, 8);
        proof {
            lemma_ext_trans(a0, a1, *a);
            assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == op_val(if on { Op::Add } else { Op::Sub }, val(a0.ns@, q, t), val(a0.ns@, q, w)) by {
                lemma_ext_val(a0, a1, q, y);
                let _ = val(a1.ns@, q, u);
                lemma_turn(val(a0.ns@, q, x), val(a0.ns@, q, y), val(a0.ns@, q, w));
            }
        }
        return Some(r);
    }
    let ghost a1 = *a;
    if !matches!(op, Op::Add) { return None; }
    if let Some(u) = off(a, y, w, on, fuel - 1) {
        let ghost a2 = *a;
        let r = bin(a, Op::Add, x, u, 8);
        proof {
            lemma_ext_trans(a0, a1, a2);
            lemma_ext_trans(a0, a2, *a);
            assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == op_val(if on { Op::Add } else { Op::Sub }, val(a0.ns@, q, t), val(a0.ns@, q, w)) by {
                lemma_ext_val(a0, a2, q, x);
                lemma_ext_val(a0, a1, q, y);
                lemma_ext_val(a0, a1, q, w);
                let _ = val(a2.ns@, q, u);
                lemma_turn(val(a0.ns@, q, y), val(a0.ns@, q, x), val(a0.ns@, q, w));
            }
        }
        return Some(r);
    }
    proof { lemma_ext_trans(a0, a1, *a); }
    None
}

/// Taken away and added again.
proof fn lemma_back(x: u64, y: u64)
    ensures op_val(Op::Add, op_val(Op::Sub, x, y), y) == x,
{
}

/// The third goes to the first of the two.
proof fn lemma_turn(x: u64, y: u64, w: u64)
    ensures
        op_val(Op::Add, op_val(Op::Add, x, w), y) == op_val(Op::Add, op_val(Op::Add, x, y), w),
        op_val(Op::Add, op_val(Op::Sub, x, w), y) == op_val(Op::Sub, op_val(Op::Add, x, y), w),
        op_val(Op::Sub, op_val(Op::Add, x, w), y) == op_val(Op::Add, op_val(Op::Sub, x, y), w),
        op_val(Op::Sub, op_val(Op::Sub, x, w), y) == op_val(Op::Sub, op_val(Op::Sub, x, y), w),
        op_val(Op::Add, y, op_val(Op::Add, x, w)) == op_val(Op::Add, op_val(Op::Add, y, x), w),
        op_val(Op::Add, y, op_val(Op::Sub, x, w)) == op_val(Op::Sub, op_val(Op::Add, y, x), w),
{
    hide(wrap);
    let (x1, y1, w1) = (x as int, y as int, w as int);
    lemma_swap(x1, y1, w1);
    lemma_swap(x1, y1, -w1);
    lemma_swap(x1, -y1, w1);
    lemma_swap(x1, -y1, -w1);
}

/// The order of two that are added.
proof fn lemma_swap(x: int, y: int, w: int)
    ensures wrap(wrap(x + w) + y) == wrap(wrap(x + y) + w), wrap(y + wrap(x + w)) == wrap(wrap(y + x) + w),
{
    lemma_in(x + w, y);
    lemma_in(x + y, w);
}

/// What is cut to 64 bits in a sum may be cut with it.
proof fn lemma_in(x: int, y: int)
    ensures wrap(wrap(x) + y) == wrap(x + y),
{
    vstd::arithmetic::div_mod::lemma_add_mod_noop(x, y, 0x1_0000_0000_0000_0000);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(x % 0x1_0000_0000_0000_0000, y, 0x1_0000_0000_0000_0000);
    vstd::arithmetic::div_mod::lemma_mod_twice(x, 0x1_0000_0000_0000_0000);
}

/// What is taken away in the sum `t`.
fn taken(a: &Arena, t: usize, fuel: u8, v: &mut Vec<usize>)
    requires a.wf(), a.has(t), forall|i: int| 0 <= i < old(v)@.len() ==> a.has(#[trigger] old(v)@[i]),
    ensures forall|i: int| 0 <= i < final(v)@.len() ==> a.has(#[trigger] final(v)@[i]),
    decreases fuel,
{
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    if fuel == 0 { return; }
    match a.ns[t] {
        Node::Bin(Op::Add, x, y) => { taken(a, x, fuel - 1, v); taken(a, y, fuel - 1, v); },
        Node::Bin(Op::Sub, x, y) => { if as_const(a, y).is_none() { v.push(y); } taken(a, x, fuel - 1, v); },
        _ => {},
    }
}

/// `x + y`, where a summand of `x` is taken away in `y`.
fn meet(a: &mut Arena, x: usize, y: usize) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(x), old(a).has(y),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(r) ==> final(a).has(r) && forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == op_val(Op::Add, val(old(a).ns@, q, x), val(old(a).ns@, q, y)),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    let mut v: Vec<usize> = Vec::new();
    taken(a, y, 4, &mut v);
    let mut i: usize = 0;
    while i < v.len()
        invariant a0 == *old(a), a.wf(), a0.wf(), ext(a0, *a), a0.has(x), a0.has(y), forall|i: int| 0 <= i < v@.len() ==> a0.has(#[trigger] v@[i]),
        decreases v@.len() - i,
    {
        let w = v[i];
        let ghost a1 = *a;
        if let Some(u) = off(a, x, w, false, 6) {
            let ghost a2 = *a;
            proof { lemma_ext_trans(a0, a1, a2); }
            if let Some(z) = off(a, y, w, true, 6) {
                let ghost a3 = *a;
                let r = bin(a, Op::Add, u, z, 8);
                proof {
                    lemma_ext_trans(a0, a2, a3);
                    lemma_ext_trans(a0, a3, *a);
                    assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == op_val(Op::Add, val(a0.ns@, q, x), val(a0.ns@, q, y)) by {
                        lemma_ext_val(a0, a1, q, x);
                        lemma_ext_val(a0, a1, q, w);
                        lemma_ext_val(a0, a2, q, y);
                        lemma_ext_val(a0, a2, q, w);
                        lemma_ext_val(a2, a3, q, u);
                        let _ = (val(a2.ns@, q, u), val(a3.ns@, q, z));
                        lemma_both(val(a0.ns@, q, x), val(a0.ns@, q, y), val(a0.ns@, q, w));
                    }
                }
                return Some(r);
            }
            proof { lemma_ext_trans(a0, a2, *a); }
        } else {
            proof { lemma_ext_trans(a0, a1, *a); }
        }
        i += 1;
    }
    None
}

proof fn lemma_both(x: u64, y: u64, w: u64)
    ensures op_val(Op::Add, op_val(Op::Sub, x, w), op_val(Op::Add, y, w)) == op_val(Op::Add, x, y),
{
    let z = wrap(y + w);
    assert(wrap(wrap(x - w) + z) == wrap(x + y)) by {
        lemma_in(x - w, z as int);
        lemma_in(y + w, x - w);
    }
}

/// `i`, or the sum without what is in it once and once taken away.
pub fn gone(a: &mut Arena, i: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(i),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); assert(node_ok(a.ns@[i as int], i as int)); }
    let (x, y) = match a.ns[i] { Node::Bin(Op::Add, x, y) => (x, y), _ => return i };
    if as_const(a, y).is_some() { return i; }
    proof { lemma_node_bin(*a, i, Op::Add, x, y); }
    if let Some(r) = meet(a, x, y) { return r; }
    let ghost a1 = *a;
    if let Some(r) = meet(a, y, x) {
        proof {
            lemma_ext_trans(a0, a1, *a);
            assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by {
                lemma_ext_val(a0, a1, q, x);
                lemma_ext_val(a0, a1, q, y);
                let (u, w) = (val(a0.ns@, q, x), val(a0.ns@, q, y));
                assert(op_val(Op::Add, u, w) == op_val(Op::Add, w, u));
            }
        }
        return r;
    }
    proof { lemma_ext_trans(a0, a1, *a); assert forall|q: Rho| #[trigger] val(a.ns@, q, i) == val(a0.ns@, q, i) by { lemma_ext_val(a0, *a, q, i); } }
    i
}

} // verus!
