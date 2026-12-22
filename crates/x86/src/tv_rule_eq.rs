//! `x - y == 0`, the zero flag of a CMP, is `x == y`; so is the same of their low bytes when both are no wider.
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

proof fn lemma_sub0(u: u64, v: u64, n: u8)
    requires n == 1 || n == 2 || n == 4 || n == 8, u < bmod(n), v < bmod(n),
    ensures wrap(u - v) as nat % bmod(n) == 0 <==> u == v,
{
    if u >= v {
        vstd::arithmetic::div_mod::lemma_small_mod((u - v) as nat, 0x1_0000_0000_0000_0000);
        vstd::arithmetic::div_mod::lemma_small_mod((u - v) as nat, bmod(n));
    } else {
        let d = (0x1_0000_0000_0000_0000 + u - v) as u64;
        assert(wrap(u - v) == d) by { vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(u - v, 0x1_0000_0000_0000_0000, -1, d as int); }
        assert(v <= 0xff && u < v && d == sub(u, v) ==> d % 0x100 != 0) by (bit_vector);
        assert(v <= 0xffff && u < v && d == sub(u, v) ==> d % 0x1_0000 != 0) by (bit_vector);
        assert(v <= 0xffff_ffff && u < v && d == sub(u, v) ==> d % 0x1_0000_0000 != 0) by (bit_vector);
        vstd::arithmetic::div_mod::lemma_small_mod(d as nat, 0x1_0000_0000_0000_0000);
    }
}

pub fn r_eq_sub(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    if !op_eq(op, Op::Eq) || !matches!(as_const(a, y), Some(0)) { return None; }
    proof { assert(node_ok(a.ns@[x as int], x as int)); }
    let (n, d) = match a.ns[x] { Node::Low(n, d) => (n, d), _ => (8u8, x) };
    proof { assert(node_ok(a.ns@[d as int], d as int)); }
    let (u, v) = match a.ns[d] { Node::Bin(Op::Sub, u, v) => (u, v), _ => return None };
    if !(n == 1 || n == 2 || n == 4 || n == 8) { return None; }
    if n != 8 && (ub(a, u, 8) > mask_of(n) || ub(a, v, 8) > mask_of(n)) { return None; }
    proof {
        lemma_node_bin(*a, d, Op::Sub, u, v);
        lemma_node_const(*a, y, 0);
        assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::B(Op::Eq, u, v)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by {
            lemma_sub0(val(a.ns@, q, u), val(a.ns@, q, v), n);
            let w = val(a.ns@, q, d);
            if n == 8 { vstd::arithmetic::div_mod::lemma_small_mod(w as nat, 0x1_0000_0000_0000_0000); }
        }
    }
    Some(Rw::B(Op::Eq, u, v))
}

} // verus!
