//! **A row of a constant table that has one number wherever the facts leave the index** (docs/x86/calls.md §2.4a). LLVM makes a table of a `match`; MIR has gone the way of all that is left, and has the
//! number there. The entries that the facts leave are all that number.
#[cfg(verus_keep_ghost)]
use crate::ef_tabled::as_file;
use crate::ef_told_rom::*;
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::tv_lin::*;
#[cfg(verus_keep_ghost)]
use crate::tv_rom::segs_apart;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// The entries looked at, at most.
const ROWS: u64 = 64;

/// `t`, or what it is the low bytes of, if that is a load.
fn load_in(a: &Arena, t: usize) -> (r: usize)
    requires a.wf(), a.has(t),
    ensures a.has(r),
{
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    match a.ns[t] { Node::Low(_, x) => x, _ => t }
}

/// The address `p` is `k` for each `u`, and `c`: what `u` is, and `(k, c)`.
fn strides(a: &Arena, p: usize) -> (r: Option<(usize, u64, u64)>)
    requires a.wf(), a.has(p),
    ensures r matches Some((u, k, c)) ==> a.has(u) && forall|q: Rho| q.vars.len() >= V_CUT && q.vars[0] == 0 ==> #[trigger] val(a.ns@, q, p) == wrap(k * val(a.ns@, q, u) + c),
{
    let mut b: usize = 0;
    let n = a.ns.len();
    while b < n && !matches!(a.ns[b], Node::Var(V_BASE))
        invariant n == a.ns@.len(),
        decreases n - b,
    {
        b += 1;
    }
    if b >= n { return None; }
    let l = diff(a, p, b);
    if l.ts.len() != 1 { return None; }
    let (u, k) = l.ts[0];
    proof {
        assert(l.ts@[0].0 < a.ns@.len());
        assert forall|q: Rho| q.vars.len() >= V_CUT && q.vars[0] == 0 implies #[trigger] val(a.ns@, q, p) == wrap(k * val(a.ns@, q, u) + l.k) by {
            assert(l.ts@.drop_last() =~= Seq::empty());
            assert(l.ts@.last() == (u, k));
            assert(lsum(a.ns@, q, l.ts@.drop_last()) == 0);
            assert(lval(a.ns@, q, l) == l.k + k * val(a.ns@, q, u));
            assert(val(a.ns@, q, b) == 0);
            let v = val(a.ns@, q, p);
            vstd::arithmetic::div_mod::lemma_small_mod(v as nat, md() as nat);
        }
    }
    Some((u, k, l.k))
}

/// The facts rule out that `u` is `k`: by what they say of `u == k`, or because one of them would fail.
fn isnt(a: &mut Arena, fs: &Vec<Fact>, u: usize, k: u64) -> (r: bool)
    requires old(a).wf(), old(a).has(u), facts_in(old(a).ns@, fs@),
    ensures final(a).wf(), final(a).ns@ == old(a).ns@, r ==> forall|q: Rho| #[trigger] facts_ok(old(a).ns@, q, fs@) ==> val(old(a).ns@, q, u) != k,
{
    let ghost a0 = *a;
    let n = a.ns.len();
    let t = bin_c(a, Op::Eq, u, k, 8);
    let ghost a1 = *a;
    proof { crate::tv_cut::lemma_facts_ext(a0, a1, fs@); }
    let d = crate::tv_case::decide(a, fs, t);
    proof {
        if d == Some(0u64) {
            assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) implies val(a0.ns@, q, u) != k by {
                assert(facts_ok(a1.ns@, q, fs@));
                assert(val(a1.ns@, q, t) == 0);
            }
        }
    }
    crate::tv_case::back_to(a, n, Ghost(a0));
    matches!(d, Some(0)) || crate::tv_case::never(a, fs, u, k)
}

/// The one number that the file has at `k * u + c`, where `t` reads, for each `u` that the facts leave.
fn one_of(img: &Image, a: &mut Arena, fs: &Vec<Fact>, t: usize) -> (r: Option<u64>)
    requires old(a).wf(), old(a).has(t), segs_apart(*img), facts_in(old(a).ns@, fs@),
    ensures final(a).wf(), final(a).ns@ == old(a).ns@, r matches Some(v) ==> forall|q: Rho| #[trigger] facts_ok(old(a).ns@, q, fs@) && as_file(*img, q) ==> val(old(a).ns@, q, t) == v,
{
    let ghost ns = a.ns@;
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    let (n, p) = match a.ns[t] { Node::Load(n, p) => (n, p), _ => return None };
    let (u, k, c) = match strides(a, p) { Some(x) => x, None => return None };
    let (lo, hi) = range(a, fs, u);
    if lo > hi || hi - lo >= ROWS { return None; }
    let mut one: Option<u64> = None;
    let mut j = lo;
    let mut left: u64 = hi - lo + 1;
    while left > 0
        invariant
            a.wf(), a.ns@ == ns, ns == old(a).ns@, ns[t as int] == Node::Load(n, p), a.has(t), a.has(p), a.has(u), segs_apart(*img), facts_in(ns, fs@), left <= ROWS, left > 0 ==> j as int + left == hi + 1,
            left == 0 ==> j == hi,
            forall|q: Rho| #[trigger] facts_ok(ns, q, fs@) ==> lo <= val(ns, q, u) <= hi,
            forall|q: Rho| q.vars.len() >= V_CUT && q.vars[0] == 0 ==> #[trigger] val(ns, q, p) == wrap(k * val(ns, q, u) + c),
            forall|q: Rho| #[trigger] facts_ok(ns, q, fs@) && as_file(*img, q) && (val(ns, q, u) < j || left == 0) ==> one is Some && val(ns, q, t) == one->Some_0,
        decreases left,
    {
        if !isnt(a, fs, u, j) {
            let at = k.wrapping_mul(j).wrapping_add(c);
            let v = match word_of(img, a, t, n, p, at) { Some(v) => v, None => return None };
            if let Some(w) = one { if w != v { return None; } }
            proof {
                assert forall|q: Rho| #[trigger] facts_ok(ns, q, fs@) && as_file(*img, q) && val(ns, q, u) == j implies val(ns, q, t) == v by {
                    assert(val(ns, q, p) == wrap(k * j + c));
                    vstd::arithmetic::div_mod::lemma_add_mod_noop(k * j, c as int, md());
                    vstd::arithmetic::div_mod::lemma_small_mod(c as nat, md() as nat);
                    assert(at == wrap(k * j + c));
                }
            }
            one = Some(v);
        }
        left -= 1;
        if left > 0 { j += 1; }
    }
    one
}

/// The facts with the number of such a load, `t` or what it is of.
pub fn row_told(img: &Image, a: &mut Arena, fs: Vec<Fact>, t: usize) -> (r: Vec<Fact>)
    requires old(a).wf(), old(a).has(t), segs_apart(*img), facts_in(old(a).ns@, fs@),
    ensures final(a).wf(), final(a).ns@ == old(a).ns@, facts_in(old(a).ns@, r@), rom_more(*img, old(a).ns@, fs@, r@),
{
    let ghost (ns, f0) = (a.ns@, fs@);
    let mut r = fs;
    let t = load_in(a, t);
    if !matches!(a.ns[t], Node::Load(..)) || known(a, &r, t).is_some() { return r; }
    if let Some(v) = one_of(img, a, &r, t) {
        r.push(Fact { t, v });
        proof {
            assert forall|q: Rho| #[trigger] facts_ok(ns, q, f0) && #[trigger] as_file(*img, q) implies facts_ok(ns, q, r@) by {
                assert(val(ns, q, t) == v);
                crate::ef_apart::lemma_push(ns, q, f0, Fact { t, v });
            }
        }
    }
    r
}

} // verus!
