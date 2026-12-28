//! A sum that has `x >> j` and what that leaves of `x`, `x & (2^j - 1)`, written with `x` in place of the latter: compiled code and MIR write an index into a
//! table of tables each their own way (`(i / 4) * 33 + i * 24`, `(i / 4) * 129 + (i % 4) * 24`).
use crate::tv_lin::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// `x >> j` and `x & c` with `c = p - 1 = 2^j - 1`.
proof fn lemma_parts(x: u64, j: u64, c: u64)
    requires j < 64, c + 1 == pow2(j as nat),
    ensures x == op_val(Op::Shr, x, j) * (c + 1) + op_val(Op::And, x, c),
{
    let p = pow2(j as nat);
    vstd::arithmetic::power2::lemma_pow2_pos(j as nat);
    assert(p <= u64::MAX) by { vstd::arithmetic::power2::lemma2_to64_rest(); vstd::arithmetic::power2::lemma2_to64(); if j < 63 { vstd::arithmetic::power2::lemma_pow2_strictly_increases(j as nat, 63); } }
    crate::tv_div_term::lemma_low_mask(x, j, (c + 1) as u64);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x as int, p as int);
    assert(0 <= x as int / p as int <= x) by { vstd::arithmetic::div_mod::lemma_div_pos_is_pos(x as int, p as int); vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(x as int, 1, p as int); }
    assert(p * (x as int / p as int) == (x as int / p as int) * p) by (nonlinear_arith);
    assert(j % 64 == j);
    assert(op_val(Op::Shr, x, j) == x as int / p as int);
    assert(op_val(Op::And, x, c) == x as int % p as int);
}

/// What `whole` adds comes to nothing.
proof fn lemma_moved(r: (int, int, int, int), c: u64, d: u64, e: u64, x: int, h: int, m: int, p: int)
    requires cg(r.1, r.0 + c * x), cg(d as int, -(c * p)), cg(r.2, r.1 + d * h), cg(e as int, -(c as int)), cg(r.3, r.2 + e * m), x == h * p + m,
    ensures cg(r.3, r.0),
{
    lemma_cg_mul(d as int, -(c * p), h, h);
    lemma_cg_mul(e as int, -(c as int), m, m);
    lemma_cg_add(r.1, r.0 + c * x, d * h, -(c * p) * h);
    lemma_cg_add(r.2, r.0 + c * x + -(c * p) * h, e * m, -(c as int) * m);
    assert(c * x + -(c * p) * h + -(c as int) * m == 0) by (nonlinear_arith) requires x == h * p + m;
}

/// `-(c * p)` and `-c` as words.
proof fn lemma_less(c: u64, p: u64)
    ensures cg((0 - crate::state::wrap(c * p)) % md(), -(c * p)), cg((0 - c) % md(), -(c as int)),
{
    lemma_cg_wrap(c * p);
    lemma_cg_add(0, 0, crate::state::wrap(c * p) as int, c * p);
    vstd::arithmetic::div_mod::lemma_mod_twice(0 - crate::state::wrap(c * p), md());
    vstd::arithmetic::div_mod::lemma_mod_twice(0 - c, md());
}

/// For a term `x & (p - 1)` the other two that belong to it, where the sum has the shift.
fn halves(a: &Arena, l: &Lin, m: usize) -> (r: Option<(usize, usize, u64)>)
    requires a.wf(), a.has(m), lin_in(a.ns@, *l),
    ensures r matches Some((x, h, p)) ==> a.has(x) && a.has(h) && forall|q: Rho| #[trigger] val(a.ns@, q, x) == val(a.ns@, q, h) * p + val(a.ns@, q, m),
{
    let (x, k) = match a.ns[m] { Node::Bin(Op::And, x, k) => (x, k), _ => return None };
    proof { lemma_node_bin(*a, m, Op::And, x, k); }
    let c = as_const(a, k)?;
    if c == 0 || c == u64::MAX { return None; }
    let mut i: usize = 0;
    while i < l.ts.len()
        invariant a.wf(), a.has(m), a.has(x), a.has(k), a.ns@[m as int] == Node::Bin(Op::And, x, k), a.ns@[k as int] == Node::Const(c), c < u64::MAX, lin_in(a.ns@, *l),
        decreases l.ts@.len() - i,
    {
        let h = l.ts[i].0;
        proof { assert(l.ts@[i as int].0 < a.ns@.len()); }
        if let Node::Bin(Op::Shr, y, b) = a.ns[h] {
            proof { lemma_node_bin(*a, h, Op::Shr, y, b); }
            if y == x { if let Some(j) = as_const(a, b) {
                if j < 64 && (1u64 << j) == c + 1 {
                    proof {
                        lemma_node_bin(*a, m, Op::And, x, k);
                        lemma_node_const(*a, k, c);
                        lemma_node_const(*a, b, j);
                        vstd::bits::lemma_u64_pow2_no_overflow(j as nat);
                        vstd::bits::lemma_u64_shl_is_mul(1, j);
                        assert forall|q: Rho| #[trigger] val(a.ns@, q, x) == val(a.ns@, q, h) * (c + 1) + val(a.ns@, q, m) by { lemma_parts(val(a.ns@, q, x), j, c); }
                    }
                    return Some((x, h, c + 1));
                }
            } }
        }
        i += 1;
    }
    None
}

/// The sum, with one such pair of terms put together.
pub fn whole(a: &Arena, l: &mut Lin)
    requires a.wf(), lin_in(a.ns@, *old(l)),
    ensures lin_in(a.ns@, *final(l)), forall|q: Rho| cg(#[trigger] lval(a.ns@, q, *final(l)), lval(a.ns@, q, *old(l))),
{
    let ghost l0 = *l;
    let mut i: usize = 0;
    while i < l.ts.len()
        invariant *l == l0, l0 == *old(l), a.wf(), lin_in(a.ns@, l0),
        decreases l.ts@.len() - i,
    {
        let (m, c) = l.ts[i];
        proof { assert(l.ts@[i as int].0 < a.ns@.len()); }
        if let Some((x, h, p)) = halves(a, l, m) {
            add_to(a, l, x, c, 100);
            let ghost l1 = *l;
            let d = 0u64.wrapping_sub(c.wrapping_mul(p));
            put(a, l, h, d);
            let ghost l2 = *l;
            let e = 0u64.wrapping_sub(c);
            put(a, l, m, e);
            proof {
                lemma_less(c, p);
                assert forall|q: Rho| cg(#[trigger] lval(a.ns@, q, *l), lval(a.ns@, q, l0)) by {
                    let v = |t: usize| val(a.ns@, q, t) as int;
                    assert(val(a.ns@, q, x) == val(a.ns@, q, h) * p + val(a.ns@, q, m));
                    lemma_moved((lval(a.ns@, q, l0), lval(a.ns@, q, l1), lval(a.ns@, q, l2), lval(a.ns@, q, *l)), c, d, e, v(x), v(h), v(m), p as int);
                }
            }
            return;
        }
        i += 1;
    }
}

} // verus!
