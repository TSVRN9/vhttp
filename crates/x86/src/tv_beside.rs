//! **Two sums with one part in common** (docs/x86/calls.md §2.4a). An array is `i + n + 1` long and is written at `i + j`, where `j < n + 1` is known: the order of what they do not share is theirs,
//! if the longer one does not go round.
use crate::tv_lin::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// Of `t = x + w`, as numbers that may go round: `x`, if it is one term.
fn rest(a: &Arena, t: usize, w: usize) -> (r: Option<usize>)
    requires a.wf(), a.has(t), a.has(w),
    ensures r matches Some(x) ==> a.has(x) && forall|q: Rho| cg(#[trigger] val(a.ns@, q, x) as int, val(a.ns@, q, t) - val(a.ns@, q, w)),
{
    let d = diff(a, t, w);
    if d.ts.len() != 1 || d.k != 0 || d.ts[0].1 != 1 { return None; }
    let x = d.ts[0].0;
    proof {
        assert(a.has(x)) by { assert(lin_in(a.ns@, d)); }
        assert forall|q: Rho| cg(#[trigger] val(a.ns@, q, x) as int, val(a.ns@, q, t) - val(a.ns@, q, w)) by {
            assert(cg(lval(a.ns@, q, d), val(a.ns@, q, t) - val(a.ns@, q, w)));
            assert(lval(a.ns@, q, d) == val(a.ns@, q, x)) by { reveal_with_fuel(lsum, 3); assert(d.ts@.drop_last() =~= Seq::empty()); assert(d.ts@.last() == d.ts@[0]); }
        }
    }
    Some(x)
}

/// `t` is below 2^63, by its own range or as no more than something that is.
fn half(a: &Arena, fs: &Vec<Fact>, t: usize) -> (r: bool)
    requires a.wf(), a.has(t), facts_in(a.ns@, fs@),
    ensures r ==> forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, t) <= 0x7fff_ffff_ffff_ffff,
{
    if range(a, fs, t).1 <= 0x7fff_ffff_ffff_ffff { return true; }
    let mut k: usize = 0;
    while k < fs.len()
        invariant a.wf(), a.has(t), facts_in(a.ns@, fs@),
        decreases fs.len() - k,
    {
        proof { assert(fs@[k as int].t < a.ns@.len()); }
        if let Some((p, w, j)) = crate::tv_ord::says(a, fs[k], true) {
            if p == t && range(a, fs, w).1 <= 0x7fff_ffff_ffff_ffff {
                proof {
                    assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, t) <= 0x7fff_ffff_ffff_ffff by {
                        assert(val(a.ns@, q, fs@[k as int].t) == fs@[k as int].v);
                        assert(crate::tv_ord::le_at(a.ns@, q, p, w, j as int));
                        assert(val(a.ns@, q, w) <= 0x7fff_ffff_ffff_ffff);
                    }
                }
                return true;
            }
        }
        k += 1;
    }
    false
}

/// `s < t` for `s = x + p` and `t = x + w`, where a fact has `p < w`.
pub fn beside(a: &Arena, fs: &Vec<Fact>, s: usize, t: usize) -> (r: bool)
    requires a.wf(), a.has(s), a.has(t), facts_in(a.ns@, fs@),
    ensures r ==> forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) ==> val(a.ns@, q, s) < val(a.ns@, q, t),
{
    if !matches!(a.ns[s], Node::Bin(Op::Add, _, _)) || !matches!(a.ns[t], Node::Bin(Op::Add, _, _)) { return false; }
    let mut k: usize = 0;
    while k < fs.len()
        invariant a.wf(), a.has(s), a.has(t), facts_in(a.ns@, fs@),
        decreases fs.len() - k,
    {
        let f = fs[k];
        proof { assert(fs@[k as int].t < a.ns@.len()); assert(node_ok(a.ns@[f.t as int], f.t as int)); }
        if f.v == 1 {
            if let Node::Bin(Op::Lt, p, w) = a.ns[f.t] {
                if as_const(a, w).is_none() {
                    if let (Some(x), Some(y)) = (rest(a, t, w), rest(a, s, p)) {
                        if x == y && half(a, fs, x) && half(a, fs, w) {
                            proof {
                                lemma_node_bin(*a, f.t, Op::Lt, p, w);
                                assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies val(a.ns@, q, s) < val(a.ns@, q, t) by {
                                    assert(val(a.ns@, q, fs@[k as int].t) == 1);
                                    lemma_beside(val(a.ns@, q, x), val(a.ns@, q, p), val(a.ns@, q, w), val(a.ns@, q, s), val(a.ns@, q, t));
                                }
                            }
                            return true;
                        }
                    }
                }
            }
        }
        k += 1;
    }
    false
}

proof fn lemma_beside(x: u64, p: u64, w: u64, s: u64, t: u64)
    requires p < w, x <= 0x7fff_ffff_ffff_ffff, w <= 0x7fff_ffff_ffff_ffff, cg(x as int, t - w), cg(x as int, s - p),
    ensures s < t,
{
    lemma_cg_add(x as int, t - w, w as int, w as int);
    lemma_cg_add(x as int, s - p, p as int, p as int);
    vstd::arithmetic::div_mod::lemma_small_mod((x + w) as nat, md() as nat);
    vstd::arithmetic::div_mod::lemma_small_mod((x + p) as nat, md() as nat);
    vstd::arithmetic::div_mod::lemma_small_mod(t as nat, md() as nat);
    vstd::arithmetic::div_mod::lemma_small_mod(s as nat, md() as nat);
}

/// Between which numbers `x` is where a fact has `x - w` as a number and others bound `w`: what a loop that has come to its end knows of its count, `n - i == 1`.
pub fn onward(a: &Arena, fs: &Vec<Fact>, x: usize) -> (r: Option<(u64, u64)>)
    requires a.wf(), a.has(x), facts_in(a.ns@, fs@),
    ensures r matches Some((l, h)) ==> forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> l <= #[trigger] val(a.ns@, q, x) <= h,
{
    let mut k: usize = 0;
    while k < fs.len()
        invariant a.wf(), a.has(x), facts_in(a.ns@, fs@),
        decreases fs.len() - k,
    {
        let f = fs[k];
        proof { assert(fs@[k as int].t < a.ns@.len()); assert(node_ok(a.ns@[f.t as int], f.t as int)); }
        if let Node::Bin(Op::Sub, u, w) = a.ns[f.t] {
            if u == x && f.v <= 0xffff_ffff {
                let (l, h) = range0(a, fs, w);
                if l <= h && h <= 0xffff_ffff {
                    proof {
                        lemma_node_bin(*a, f.t, Op::Sub, u, w);
                        assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies l + f.v <= #[trigger] val(a.ns@, q, x) <= h + f.v by {
                            assert(val(a.ns@, q, fs@[k as int].t) == f.v);
                            let (e, g) = (val(a.ns@, q, x), val(a.ns@, q, w));
                            assert(l <= g <= h);
                            lemma_cg_wrap(e - g);
                            lemma_cg_add(e - g, f.v as int, g as int, g as int);
                            vstd::arithmetic::div_mod::lemma_small_mod(e as nat, md() as nat);
                            vstd::arithmetic::div_mod::lemma_small_mod((f.v + g) as nat, md() as nat);
                        }
                    }
                    return Some((l + f.v, h + f.v));
                }
            }
        }
        k += 1;
    }
    None
}

/// `y - x` as a number, where no term is left of it.
fn ahead(a: &Arena, y: usize, x: usize) -> (r: Option<u64>)
    requires a.wf(), a.has(x), a.has(y),
    ensures r matches Some(k) ==> forall|q: Rho| cg(k as int, #[trigger] val(a.ns@, q, y) - #[trigger] val(a.ns@, q, x)),
{
    let d = diff(a, y, x);
    if d.ts.len() != 0 { return None; }
    proof {
        assert forall|q: Rho| cg(d.k as int, #[trigger] val(a.ns@, q, y) - #[trigger] val(a.ns@, q, x)) by {
            assert(cg(lval(a.ns@, q, d), val(a.ns@, q, y) - val(a.ns@, q, x)));
            assert(lval(a.ns@, q, d) == d.k) by { reveal_with_fuel(lsum, 1); }
        }
    }
    Some(d.k)
}

/// `x` is `y` less a number, and less than `y`: something below `y` is, by the facts, `y` less a number that is no smaller. A counter that comes near its bound by another test than the loop's.
pub fn behind(a: &Arena, fs: &Vec<Fact>, x: usize, y: usize) -> (r: bool)
    requires a.wf(), a.has(x), a.has(y), facts_in(a.ns@, fs@),
    ensures r ==> forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, x) < #[trigger] val(a.ns@, q, y),
{
    let j = match ahead(a, y, x) { Some(j) => j, None => return false };
    if j == 0 { return false; }
    let mut k: usize = 0;
    while k < fs.len()
        invariant a.wf(), a.has(x), a.has(y), facts_in(a.ns@, fs@), j > 0, forall|q: Rho| cg(j as int, #[trigger] val(a.ns@, q, y) - #[trigger] val(a.ns@, q, x)),
        decreases fs.len() - k,
    {
        proof { assert(fs@[k as int].t < a.ns@.len()); }
        let t = fs[k].t;
        if fs[k].v == 1 {
            if let Node::Bin(Op::Lt, v, w) = a.ns[t] {
                proof { assert(node_ok(a.ns@[t as int], t as int)); lemma_node_bin(*a, t, Op::Lt, v, w); }
                if w == y {
                    if let Some(m) = off(a, fs, y, v) {
                        if j <= m {
                            proof {
                                assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, x) < #[trigger] val(a.ns@, q, y) by {
                                    assert(val(a.ns@, q, fs@[k as int].t) == 1);
                                    lemma_behind(val(a.ns@, q, x), val(a.ns@, q, y), val(a.ns@, q, v), j, m);
                                }
                            }
                            return true;
                        }
                    }
                }
            }
        }
        k += 1;
    }
    false
}

proof fn lemma_behind(x: u64, y: u64, v: u64, j: u64, m: u64)
    requires v < y, cg(j as int, y - x), y == crate::state::wrap(v + m), 0 < j <= m,
    ensures x < y,
{
    vstd::arithmetic::div_mod::lemma_small_mod(j as nat, md() as nat);
    if v + m >= md() {
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(1, v + m - md(), md());
        vstd::arithmetic::div_mod::lemma_small_mod((v + m - md()) as nat, md() as nat);
    } else {
        vstd::arithmetic::div_mod::lemma_small_mod((v + m) as nat, md() as nat);
    }
    assert(y - v == m);
    if x > y {
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(1, y - x, md());
        vstd::arithmetic::div_mod::lemma_small_mod((y - x + md()) as nat, md() as nat);
    }
}

} // verus!
