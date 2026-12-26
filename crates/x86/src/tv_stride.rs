//! Two numbers that differ where a multiple of their difference is not 0: the machine counts bytes and leaves its loop at `4 * i == 64`, MIR counts words and asks whether `i` is below 16.
use crate::tv_lin::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// `e` is `m` times `d`.
fn scaled(a: &Arena, d: &Lin, e: &Lin, m: u64) -> (r: bool)
    requires a.wf(),
    ensures r ==> forall|q: Rho| cg(m * #[trigger] lval(a.ns@, q, *d), lval(a.ns@, q, *e)),
{
    hide(val);
    if d.ts.len() != e.ts.len() || d.k.wrapping_mul(m) != e.k { return false; }
    let mut i: usize = 0;
    while i < d.ts.len()
        invariant
            i <= d.ts@.len() == e.ts@.len(),
            forall|q: Rho| cg(m * #[trigger] lsum(a.ns@, q, d.ts@.take(i as int)), lsum(a.ns@, q, e.ts@.take(i as int))),
        decreases d.ts@.len() - i,
    {
        let (u, v) = (d.ts[i], e.ts[i]);
        if u.0 != v.0 || u.1.wrapping_mul(m) != v.1 { return false; }
        proof {
            let (s, t) = (d.ts@.take(i + 1), e.ts@.take(i + 1));
            assert(s.drop_last() =~= d.ts@.take(i as int) && t.drop_last() =~= e.ts@.take(i as int));
            assert(s.last() == u && t.last() == v);
            assert forall|q: Rho| cg(m * #[trigger] lsum(a.ns@, q, s), lsum(a.ns@, q, t)) by {
                let w = val(a.ns@, q, u.0) as int;
                let l = lsum(a.ns@, q, d.ts@.take(i as int));
                lemma_times(u.1, m, v.1, w);
                lemma_cg_add(m * l, lsum(a.ns@, q, e.ts@.take(i as int)), m * (u.1 * w), v.1 * w);
                assert(m * (l + u.1 * w) == m * l + m * (u.1 * w)) by (nonlinear_arith);
            }
        }
        i += 1;
    }
    proof {
        assert(d.ts@.take(i as int) =~= d.ts@ && e.ts@.take(i as int) =~= e.ts@);
        assert forall|q: Rho| cg(m * #[trigger] lval(a.ns@, q, *d), lval(a.ns@, q, *e)) by {
            let l = lsum(a.ns@, q, d.ts@);
            lemma_times(d.k, m, e.k, 1);
            lemma_cg_add(m * (d.k * 1), e.k * 1, m * l, lsum(a.ns@, q, e.ts@));
            assert(m * (d.k + l) == m * (d.k * 1) + m * l) by (nonlinear_arith);
        }
    }
    true
}

proof fn lemma_times(c: u64, m: u64, r: u64, w: int)
    requires r == (c * m) % 0x1_0000_0000_0000_0000,
    ensures cg(m * (c * w), r * w),
{
    vstd::arithmetic::div_mod::lemma_mod_twice(c * m, md());
    lemma_cg_mul(c * m, r as int, w, w);
    assert(m * (c * w) == (c * m) * w) by (nonlinear_arith);
}

/// `x` is not `y`, since `u` is not `w` and `u - w` is a multiple of `x - y`, which is `d`.
pub fn apart_by(a: &Arena, Ghost(fs): Ghost<Seq<Fact>>, x: usize, y: usize, d: &Lin, u: usize, w: usize) -> (r: bool)
    requires a.wf(), a.has(x), a.has(y), a.has(u), a.has(w), eq_is(*a, fs, u, w, false), forall|q: Rho| cg(#[trigger] lval(a.ns@, q, *d), val(a.ns@, q, x) - val(a.ns@, q, y)),
    ensures r ==> cmp_is(*a, fs, Op::Eq, x, y, 0),
{
    hide(val);
    if d.ts.len() == 0 || !(d.ts[0].1 == 1 || d.ts[0].1 == u64::MAX) { return false; }
    let e = diff(a, u, w);
    if e.ts.len() != d.ts.len() { return false; }
    let m = d.ts[0].1.wrapping_mul(e.ts[0].1);
    if !scaled(a, d, &e, m) { return false; }
    proof {
        assert forall|q: Rho| facts_ok(a.ns@, q, fs) implies #[trigger] op_val(Op::Eq, val(a.ns@, q, x), val(a.ns@, q, y)) == 0 by {
            let (vx, vy, vu, vw) = (val(a.ns@, q, x), val(a.ns@, q, y), val(a.ns@, q, u), val(a.ns@, q, w));
            assert((vu == vw) == false);
            let l = lval(a.ns@, q, *d);
            if vx == vy {
                lemma_cg_mul(m as int, m as int, l, 0);
                assert(m * 0 == 0);
                assert(cg(vu - vw, 0));
                lemma_zero(vu, vw);
            }
        }
    }
    true
}

/// Of a fact that `m * y` is some number, what `y` is, where the multiple does not wrap.
pub fn factor_x(a: &Arena, fs: &Vec<Fact>, x: &Fact) -> (r: Option<Fact>)
    requires a.wf(), a.has(x.t), facts_in(a.ns@, fs@),
    ensures r matches Some(y) ==> a.has(y.t) && forall|q: Rho| facts_ok(a.ns@, q, fs@) && #[trigger] val(a.ns@, q, x.t) == x.v ==> val(a.ns@, q, y.t) == y.v,
{
    let (y, k) = match a.ns[x.t] { Node::Bin(Op::Mul, y, k) => (y, k), _ => return None };
    proof { lemma_node_bin(*a, x.t, Op::Mul, y, k); assert(node_ok(a.ns@[x.t as int], x.t as int)); }
    let m = match crate::tv_simp::cst(a, k) { Some(m) => m, None => return None };
    if m < 2 || x.v % m != 0 || crate::tv_simp::cst(a, y).is_some() { return None; }
    let (_, hi) = range(a, fs, y);
    if hi > u64::MAX / m { return None; }
    let v = x.v / m;
    proof {
        assert forall|q: Rho| facts_ok(a.ns@, q, fs@) && #[trigger] val(a.ns@, q, x.t) == x.v implies val(a.ns@, q, y) == v by {
            let w = val(a.ns@, q, y);
            assert(val(a.ns@, q, k) == m);
            assert(w <= hi);
            assert(w * m <= u64::MAX) by (nonlinear_arith) requires w <= u64::MAX / m, m >= 2;
            vstd::arithmetic::div_mod::lemma_small_mod((w * m) as nat, md() as nat);
            assert(x.v == w * m);
            vstd::arithmetic::div_mod::lemma_div_multiples_vanish(w as int, m as int);
            assert(w * m == m * w) by (nonlinear_arith);
        }
    }
    Some(Fact { t: y, v })
}

} // verus!
