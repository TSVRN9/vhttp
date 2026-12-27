//! The low bytes of a sum in a comparison, where the facts order its parts: with `i < n` and `n` of four bytes, `i + 1` and `n - i - 1` are of four bytes too. The machine counts down in a
//! register of four bytes what is left of `n`, and MIR counts `i` up to it.
use crate::state::*;
use crate::tv_simp::narrow;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// What `x` is at most, by its shape and by what it is known to be less than.
fn most(a: &Arena, fs: &Vec<Fact>, x: usize) -> (r: u64)
    requires a.wf(), a.has(x), facts_in(a.ns@, fs@),
    ensures forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, x) <= r,
{
    let mut r = range(a, fs, x).1;
    let mut k: usize = 0;
    while k < fs.len()
        invariant a.wf(), a.has(x), facts_in(a.ns@, fs@), k <= fs@.len(), forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, x) <= r,
        decreases fs.len() - k,
    {
        proof { assert(fs@[k as int].t < a.ns@.len()); }
        let t = fs[k].t;
        if fs[k].v == 1 {
            if let Node::Bin(Op::Lt, u, w) = a.ns[t] {
                proof { lemma_node_bin(*a, t, Op::Lt, u, w); }
                if u == x || narrow(a, fs, u) == x {
                    let h = range(a, fs, w).1;
                    if h > 0 && h - 1 < r {
                        proof {
                            assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, x) <= h - 1 by {
                                assert(val(a.ns@, q, fs@[k as int].t) == 1);
                                assert(val(a.ns@, q, u) == val(a.ns@, q, x));
                                assert(val(a.ns@, q, w) <= h);
                            }
                        }
                        r = h - 1;
                    }
                }
            }
        }
        k += 1;
    }
    r
}

/// How much `x` is less than `y` at least, by one fact: 1, 0 where it is no more, or nothing.
fn below(a: &Arena, fs: &Vec<Fact>, x: usize, y: usize) -> (r: Option<u64>)
    requires a.wf(), a.has(x), a.has(y), facts_in(a.ns@, fs@),
    ensures r matches Some(d) ==> d <= 1 && forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) ==> val(a.ns@, q, x) + d <= val(a.ns@, q, y),
{
    let mut r: Option<u64> = None;
    let mut k: usize = 0;
    while k < fs.len()
        invariant
            a.wf(), a.has(x), a.has(y), facts_in(a.ns@, fs@), k <= fs@.len(),
            r matches Some(d) ==> d == 0 && forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) ==> val(a.ns@, q, x) + d <= val(a.ns@, q, y),
        decreases fs.len() - k,
    {
        proof { assert(fs@[k as int].t < a.ns@.len()); }
        let t = fs[k].t;
        if let Node::Bin(Op::Lt, u, w) = a.ns[t] {
            proof {
                lemma_node_bin(*a, t, Op::Lt, u, w);
                assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies val(a.ns@, q, t) == fs@[k as int].v by {}
            }
            if fs[k].v == 1 && (u == x || narrow(a, fs, u) == x) && (w == y || narrow(a, fs, w) == y) { return Some(1); }
            if fs[k].v == 0 && (u == y || narrow(a, fs, u) == y) && (w == x || narrow(a, fs, w) == x) { r = Some(0); }
        }
        k += 1;
    }
    r
}

proof fn lemma_fits(v: u64, n: u8)
    requires n == 1 || n == 2 || n == 4, v <= mask_of_spec(n),
    ensures (v as nat % bmod(n)) as u64 == v,
{
    vstd::arithmetic::div_mod::lemma_small_mod(v as nat, bmod(n));
}

/// `i`, or for the low bytes of `x - y` the difference, where `y` is no more than `x` and `x` within these.
fn less(a: &Arena, fs: &Vec<Fact>, i: usize) -> (r: usize)
    requires a.wf(), a.has(i), facts_in(a.ns@, fs@),
    ensures a.has(r), forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, r) == val(a.ns@, q, i),
{
    proof { assert(node_ok(a.ns@[i as int], i as int)); }
    let (n, s) = match a.ns[i] { Node::Low(n, s) => (n, s), _ => return i };
    if n != 1 && n != 2 && n != 4 { return i; }
    let m = mask_of(n);
    let (x, y) = match a.ns[s] { Node::Bin(Op::Sub, x, y) => (x, y), _ => return i };
    proof { lemma_node_bin(*a, s, Op::Sub, x, y); }
    if range(a, fs, x).1 > m || below(a, fs, y, x).is_none() { return i; }
    proof {
        assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, s) == val(a.ns@, q, i) by {
            crate::tv_step_rg::lemma_wrap_id((val(a.ns@, q, x) - val(a.ns@, q, y)) as u64);
            lemma_fits(val(a.ns@, q, s), n);
        }
    }
    s
}

/// `i`, or for the low bytes of a sum that is no more than these the sum.
pub fn fit(a: &mut Arena, fs: &Vec<Fact>, i: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(i), facts_in(old(a).ns@, fs@),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| facts_ok(old(a).ns@, q, fs@) ==> #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); assert(node_ok(a.ns@[i as int], i as int)); }
    let (n, s) = match a.ns[i] { Node::Low(n, s) => (n, s), _ => return i };
    if n != 1 && n != 2 && n != 4 { return i; }
    let m = mask_of(n);
    let (x, y) = match a.ns[s] { Node::Bin(Op::Add, x, y) => (x, y), Node::Bin(Op::Sub, _, _) => return less(a, fs, i), _ => return i };
    proof { lemma_node_bin(*a, s, Op::Add, x, y); }
    let c = match as_const(a, y) { Some(c) => c, None => return i };
    proof { lemma_node_const(*a, y, c); }
    let x0 = narrow(a, fs, x);
    let ghost narrowed = x0;
    let x1 = less(a, fs, x0);
    if c == u64::MAX {
        let (u, w) = match a.ns[x1] { Node::Bin(Op::Sub, u, w) => (u, w), _ => return i };
        proof { lemma_node_bin(*a, x1, Op::Sub, u, w); }
        if range(a, fs, u).1 > m { return i; }
        match below(a, fs, w, u) { Some(1) => {}, _ => return i }
    } else if c > m || most(a, fs, x1) > m - c { return i; }
    let r = bin_c(a, Op::Add, x1, c, 8);
    proof {
        assert forall|q: Rho| facts_ok(a0.ns@, q, fs@) implies #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by {
            let v = val(a0.ns@, q, x1);
            let z = val(a0.ns@, q, narrowed);
            assert(z == val(a0.ns@, q, x));
            assert(z == v);
            assert(val(a.ns@, q, r) == op_val(Op::Add, v, c));
            assert(val(a0.ns@, q, y) == c);
            assert(val(a0.ns@, q, s) == op_val(Op::Add, val(a0.ns@, q, x), val(a0.ns@, q, y)));
            assert(val(a0.ns@, q, i) == (op_val(Op::Add, v, c) as nat % bmod(n)) as u64);
            if c == u64::MAX {
                let (u, w) = (a0.ns@[x1 as int]->Bin_1, a0.ns@[x1 as int]->Bin_2);
                let (vu, vw) = (val(a0.ns@, q, u), val(a0.ns@, q, w));
                crate::tv_step_rg::lemma_wrap_id((vu - vw) as u64);
                assert(v == vu - vw);
                vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(v - 1, 0x1_0000_0000_0000_0000);
                crate::tv_step_rg::lemma_wrap_id((v - 1) as u64);
                lemma_fits((v - 1) as u64, n);
            } else {
                crate::tv_step_rg::lemma_wrap_id((v + c) as u64);
                lemma_fits((v + c) as u64, n);
            }
        }
    }
    r
}

} // verus!
