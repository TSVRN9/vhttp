//! That a place is off so many bytes from another, where the facts put two larger places apart: an area in the frame of a caller, and an argument that is off all of that frame (`ef_beneath`).
#[cfg(verus_keep_ghost)]
use crate::ef_apart::{gaps_ok, past};
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// `t` without the number added to it, and that number.
fn split(a: &Arena, t: usize) -> (r: (usize, u64))
    requires a.wf(), a.has(t),
    ensures a.has(r.0), forall|q: Rho| #[trigger] val(a.ns@, q, t) == wrap(val(a.ns@, q, r.0) + r.1),
{
    if let Node::Bin(Op::Add, x, c) = a.ns[t] {
        proof { lemma_node_bin(*a, t, Op::Add, x, c); }
        if let Some(k) = as_const(a, c) {
            proof { lemma_node_const(*a, c, k); }
            return (x, k);
        }
    }
    proof { assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == wrap(val(a.ns@, q, t) + 0u64) by { crate::tv_step_rg::lemma_wrap_id(val(a.ns@, q, t)); } }
    (t, 0)
}

/// What `d` past a gap is, where `d` is a step back or on that stays in what is off.
pub open spec fn clear(z: u64, h: u64, k: u64, n: u64) -> bool { if k <= 0x7fff_ffff_ffff_ffff { (k == 0 || k < h) && z + k >= n } else { z + k >= 0x1_0000_0000_0000_0000 + n } }

proof fn lemma_clear(p: u64, r: u64, z: u64, h: u64, k: u64, n: u64)
    requires wrap(p - r) >= z, wrap(r - p) >= h, clear(z, h, k, n),
    ensures wrap(p - r + k) >= n,
{
    let m = 0x1_0000_0000_0000_0000int;
    let d = if p >= r { p - r } else { p - r + m };
    assert(wrap(p - r) == d) by { if p >= r { vstd::arithmetic::div_mod::lemma_small_mod(d as nat, m as nat); } else { vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(p - r, m); vstd::arithmetic::div_mod::lemma_small_mod(d as nat, m as nat); } }
    let e = if r >= p { r - p } else { r - p + m };
    assert(wrap(r - p) == e) by { if r >= p { vstd::arithmetic::div_mod::lemma_small_mod(e as nat, m as nat); } else { vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(r - p, m); vstd::arithmetic::div_mod::lemma_small_mod(e as nat, m as nat); } }
    let s = d + k;
    let v = if s < m { s } else { s - m };
    vstd::arithmetic::div_mod::lemma_small_mod(v as nat, m as nat);
    assert((p - r + k) % m == v) by {
        let j = p - r + k;
        if j == v { } else if j + m == v { vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(j, m); } else { assert(j == m + v); vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(v, m); }
    }
}

/// The five numbers of a difference taken together.
proof fn lemma_sum(u: u64, w: u64, bu: u64, cu: u64, bw: u64, cw: u64, c: u64, p: u64, r: u64, cp: u64, cr: u64, k: u64)
    requires u == wrap(bu + cu), w == wrap(bw + cw), p == wrap(bu + cp), r == wrap(bw + cr), k == wrap(cu - cw + c - cp + cr),
    ensures wrap(wrap(u - w) + c) == wrap(p - r + k),
{
    let m = 0x1_0000_0000_0000_0000int;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(bu + cu, m);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(bw + cw, m);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(bu + cp, m);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(bw + cr, m);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(cu - cw + c - cp + cr, m);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(u - w, m);
    let (q1, q2, q3, q4, q5, q6) = ((bu + cu) / m, (bw + cw) / m, (bu + cp) / m, (bw + cr) / m, (cu - cw + c - cp + cr) / m, (u - w) / m);
    let t = q5 + q2 + q3 - q4 - q1 - q6;
    assert(wrap(u - w) + c == (p - r + k) + m * t) by (nonlinear_arith)
        requires
            bu + cu == m * q1 + u, bw + cw == m * q2 + w, bu + cp == m * q3 + p, bw + cr == m * q4 + r, cu - cw + c - cp + cr == m * q5 + k, u - w == m * q6 + wrap(u - w),
            t == q5 + q2 + q3 - q4 - q1 - q6;
    vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(t, p - r + k, m);
}

fn total(cu: u64, cw: u64, c: u64, cp: u64, cr: u64) -> (k: u64)
    ensures k == wrap(cu - cw + c - cp + cr),
{
    let m = 0x1_0000_0000_0000_0000i128;
    let s = cu as i128 - cw as i128 + c as i128 - cp as i128 + cr as i128;
    let mut t = s;
    let ghost mut j: int = 0;
    while t < 0
        invariant -2 * m <= t, t < 3 * m, m == 0x1_0000_0000_0000_0000i128, t == s + m * j,
        decreases m - t,
    { t = t + m; proof { j = j + 1; assert(m * j == m * (j - 1) + m) by (nonlinear_arith); } }
    while t >= m
        invariant 0 <= t < 3 * m, m == 0x1_0000_0000_0000_0000i128, t == s + m * j,
        decreases t,
    { t = t - m; proof { j = j - 1; assert(m * j == m * (j + 1) - m) by (nonlinear_arith); } }
    proof {
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(j, s as int, m as int);
        vstd::arithmetic::div_mod::lemma_small_mod(t as nat, m as nat);
        assert(m * j + s == t);
    }
    t as u64
}

/// The facts say that `x`, a question `(u - w) + c < n`, is 0.
pub fn off_x(a: &Arena, fs: &Vec<Fact>, x: usize) -> (r: bool)
    requires a.wf(), a.has(x), facts_in(a.ns@, fs@),
    ensures r ==> forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) ==> val(a.ns@, q, x) == 0,
{
    let (d, l) = match a.ns[x] { Node::Bin(Op::Lt, d, l) => (d, l), _ => return false };
    proof { lemma_node_bin(*a, x, Op::Lt, d, l); }
    let n = match as_const(a, l) { Some(n) => n, None => return false };
    proof { lemma_node_const(*a, l, n); }
    let (s, c) = split(a, d);
    let (u, w) = match a.ns[s] { Node::Bin(Op::Sub, u, w) => (u, w), _ => return false };
    proof { lemma_node_bin(*a, s, Op::Sub, u, w); }
    let ((bu, cu), (bw, cw)) = (split(a, u), split(a, w));
    let gs = crate::ef_apart::gaps(a, fs);
    let mut e: usize = 0;
    while e < gs.len()
        invariant
            e <= gs@.len(), a.wf(), gaps_ok(a.ns@, fs@, gs@), facts_in(a.ns@, fs@), a.has(x), a.has(u), a.has(w), a.has(bu), a.has(bw), a.has(s), a.has(d),
            forall|q: Rho| #[trigger] val(a.ns@, q, x) == b2u(val(a.ns@, q, d) < n),
            forall|q: Rho| #[trigger] val(a.ns@, q, d) == wrap(val(a.ns@, q, s) + c),
            forall|q: Rho| #[trigger] val(a.ns@, q, s) == wrap(val(a.ns@, q, u) - val(a.ns@, q, w)),
            forall|q: Rho| #[trigger] val(a.ns@, q, u) == wrap(val(a.ns@, q, bu) + cu),
            forall|q: Rho| #[trigger] val(a.ns@, q, w) == wrap(val(a.ns@, q, bw) + cw),
        decreases gs@.len() - e,
    {
        let (p, r, z) = gs[e];
        proof { assert(gs@[e as int].0 < a.ns@.len()); }
        let ((bp, cp), (br, cr)) = (split(a, p), split(a, r));
        if bp == bu && br == bw {
            let k = total(cu, cw, c, cp, cr);
            let mut g: usize = 0;
            while g < gs.len()
                invariant
                    g <= gs@.len(), a.wf(), gaps_ok(a.ns@, fs@, gs@), a.has(x), a.has(p), a.has(r), past(a.ns@, fs@, p, r, z), k == wrap(cu - cw + c - cp + cr),
                    forall|q: Rho| #[trigger] val(a.ns@, q, x) == b2u(val(a.ns@, q, d) < n),
                    forall|q: Rho| #[trigger] val(a.ns@, q, d) == wrap(val(a.ns@, q, s) + c),
                    forall|q: Rho| #[trigger] val(a.ns@, q, s) == wrap(val(a.ns@, q, u) - val(a.ns@, q, w)),
                    forall|q: Rho| #[trigger] val(a.ns@, q, u) == wrap(val(a.ns@, q, bu) + cu),
                    forall|q: Rho| #[trigger] val(a.ns@, q, w) == wrap(val(a.ns@, q, bw) + cw),
                    forall|q: Rho| #[trigger] val(a.ns@, q, p) == wrap(val(a.ns@, q, bu) + cp),
                    forall|q: Rho| #[trigger] val(a.ns@, q, r) == wrap(val(a.ns@, q, bw) + cr),
                decreases gs@.len() - g,
            {
                let (r2, p2, h) = gs[g];
                let ok = if k <= 0x7fff_ffff_ffff_ffff { (k == 0 || k < h) && (n <= z || k >= n - z) } else { z >= n && z - n >= 0u64.wrapping_sub(k) };
                if r2 == r && p2 == p && ok {
                    proof {
                        assert(past(a.ns@, fs@, gs@[g as int].0, gs@[g as int].1, gs@[g as int].2));
                        assert(clear(z, h, k, n));
                        assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies val(a.ns@, q, x) == 0 by {
                            let v = |t: usize| val(a.ns@, q, t);
                            lemma_sum(v(u), v(w), v(bu), cu, v(bw), cw, c, v(p), v(r), cp, cr, k);
                            lemma_clear(v(p), v(r), z, h, k, n);
                            assert(v(d) == wrap(wrap(v(u) - v(w)) + c));
                        }
                    }
                    return true;
                }
                g += 1;
            }
        }
        e += 1;
    }
    false
}

} // verus!
