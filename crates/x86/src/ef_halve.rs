//! **A load from within a word that has a name.** MIR has read 4 bytes at a place and a fact says what the 8 there are; the machine reads them later, 4 at a time, and the cut between has the
//! word's name only. The narrow load is then those bits of the name (`halves` for two terms, `of_name` as a rule of `tv_rule_tag::more`).
use crate::tv_case::back_to;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
#[cfg(verus_keep_ghost)]
use crate::ef_same::same;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// The bytes of `w` from the `c`th on, `n` of them, as a term.
fn cut(a: &mut Arena, n: u8, w: usize, c: u64) -> (r: usize)
    requires old(a).wf(), old(a).has(w), c < 8,
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == op_val(Op::Shr, val(old(a).ns@, q, w), (8 * c) as u64) as nat % bmod(n),
{
    let ghost a0 = *a;
    let s = bin_c(a, Op::Shr, w, 8 * c, 8);
    let ghost a1 = *a;
    let r = low(a, n, s);
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == op_val(Op::Shr, val(a0.ns@, q, w), (8 * c) as u64) as nat % bmod(n) by { assert(val(a1.ns@, q, s) == op_val(Op::Shr, val(a0.ns@, q, w), (8 * c) as u64)); }
    }
    r
}

/// `x` is `n` bytes from the `c`th on of the load `l`, which is `w` by the facts, and `y` those of `w`.
fn within(a: &mut Arena, fs: &Vec<Fact>, x: usize, y: usize, n: u8, l: usize, w: usize, c: u64) -> (r: bool)
    requires
        old(a).wf(), old(a).has(x), old(a).has(y), old(a).has(l), old(a).has(w), c < 8, facts_in(old(a).ns@, fs@),
        forall|q: Rho| #[trigger] facts_ok(old(a).ns@, q, fs@) ==> val(old(a).ns@, q, l) == val(old(a).ns@, q, w),
    ensures final(a).wf(), final(a).ns@ == old(a).ns@, r ==> same(old(a).ns@, fs@, x, y),
{
    let ghost a0 = *a;
    let len = a.ns.len();
    let u = cut(a, n, l, c);
    let ghost a1 = *a;
    let u1 = crate::tv_rule_part::part(a, u);
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); }
    if u1 != x { back_to(a, len, Ghost(a0)); return false; }
    let v = cut(a, n, w, c);
    let ghost a3 = *a;
    proof { lemma_ext_trans(a0, a2, a3); lemma_facts_ext(a0, a3, fs@); }
    let v1 = crate::tv_mx::simp(a, fs, v, 16);
    let ghost a4 = *a;
    proof { lemma_ext_trans(a0, a3, a4); lemma_facts_ext(a0, a4, fs@); }
    let r = v1 == y || v == y || crate::ef_join::one_val(a, fs, v1, y);
    proof {
        if r {
            assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) implies val(a0.ns@, q, x) == val(a0.ns@, q, y) by {
                assert(facts_ok(a3.ns@, q, fs@) && facts_ok(a4.ns@, q, fs@));
                lemma_ext_val(a0, a2, q, x);
                lemma_ext_val(a0, a2, q, w);
                lemma_ext_val(a0, a4, q, y);
                lemma_ext_val(a3, a4, q, v);
                assert(val(a2.ns@, q, u1) == val(a1.ns@, q, u));
                assert(val(a3.ns@, q, v) == val(a1.ns@, q, u));
                assert(val(a4.ns@, q, v1) == val(a3.ns@, q, v));
            }
        }
    }
    back_to(a, len, Ghost(a0));
    r
}

/// `x` is a load from within a word of memory that a fact names, and `y` the same bytes of the name.
fn half(a: &mut Arena, fs: &Vec<Fact>, x: usize, y: usize) -> (r: bool)
    requires old(a).wf(), old(a).has(x), old(a).has(y), facts_in(old(a).ns@, fs@),
    ensures final(a).wf(), final(a).ns@ == old(a).ns@, r ==> same(old(a).ns@, fs@, x, y),
{
    let ghost a0 = *a;
    proof { assert(node_ok(a.ns@[x as int], x as int)); }
    let (n, p) = match a.ns[x] { Node::Load(n, p) => if n == 1 || n == 2 || n == 4 { (n, p) } else { return false }, _ => return false };
    let mut i: usize = 0;
    while i < fs.len()
        invariant a0 == *old(a), a.wf(), a0.wf(), a.ns@ == a0.ns@, a0.has(x), a0.has(y), a0.has(p), facts_in(a0.ns@, fs@), n < 8,
        decreases fs@.len() - i,
    {
        let f = fs[i];
        proof { assert(fs@[i as int].t < a.ns@.len()); assert(node_ok(a.ns@[f.t as int], f.t as int)); }
        if f.v == 0 { if let Node::Bin(Op::Xor, l, w) = a.ns[f.t] {
            proof { lemma_node_bin(*a, f.t, Op::Xor, l, w); assert(node_ok(a.ns@[l as int], l as int)); }
            if let Node::Load(8, o) = a.ns[l] { if let Some(c) = crate::tv_ret::x_off(a, p, o) { if c < 8 && c + n as u64 <= 8 {
                proof {
                    assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies val(a.ns@, q, l) == val(a.ns@, q, w) by {
                        assert(val(a.ns@, q, fs@[i as int].t) == fs@[i as int].v);
                        let (s, t) = (val(a.ns@, q, l), val(a.ns@, q, w));
                        assert(s ^ t == 0 ==> s == t) by (bit_vector);
                    }
                }
                if within(a, fs, x, y, n, l, w, c) { return true; }
            } } }
        } }
        i += 1;
    }
    false
}

/// `i`, or for a load from within a word of memory that a fact names the same bytes of the name.
pub fn of_name(a: &mut Arena, fs: &Vec<Fact>, i: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(i), facts_in(old(a).ns@, fs@),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| facts_ok(old(a).ns@, q, fs@) ==> #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, i),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); assert(node_ok(a.ns@[i as int], i as int)); }
    let (n, p) = match a.ns[i] { Node::Load(n, p) => if n == 1 || n == 2 || n == 4 { (n, p) } else { return i }, _ => return i };
    let mut j: usize = 0;
    while j < fs.len()
        invariant a0 == *old(a), a.wf(), *a == a0, ext(a0, a0), a0.has(i), a0.has(p), facts_in(a0.ns@, fs@), n == 1 || n == 2 || n == 4,
        decreases fs@.len() - j,
    {
        let f = fs[j];
        proof { assert(fs@[j as int].t < a.ns@.len()); assert(node_ok(a.ns@[f.t as int], f.t as int)); }
        if f.v == 0 { if let Node::Bin(Op::Xor, l, w) = a.ns[f.t] {
            proof { lemma_node_bin(*a, f.t, Op::Xor, l, w); assert(node_ok(a.ns@[l as int], l as int)); }
            if let Node::Load(8, o) = a.ns[l] { if let Some(c) = crate::tv_ret::x_off(a, p, o) { if c < 8 && c + n as u64 <= 8 {
                let u = cut(a, n, l, c);
                let ghost a1 = *a;
                let u1 = crate::tv_rule_part::part(a, u);
                let ghost a2 = *a;
                proof { lemma_ext_trans(a0, a1, a2); }
                if u1 != i { proof { assert forall|q: Rho| #[trigger] val(a.ns@, q, i) == val(a0.ns@, q, i) by { lemma_ext_val(a0, a2, q, i); } } return i; }
                let r = cut(a, n, w, c);
                proof {
                    lemma_ext_trans(a0, a2, *a);
                    assert forall|q: Rho| facts_ok(a0.ns@, q, fs@) implies #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, i) by {
                        assert(val(a0.ns@, q, fs@[j as int].t) == fs@[j as int].v);
                        let (s, t) = (val(a0.ns@, q, l), val(a0.ns@, q, w));
                        assert(s ^ t == 0 ==> s == t) by (bit_vector);
                        lemma_ext_val(a0, a2, q, i);
                        lemma_ext_val(a0, a2, q, w);
                        assert(val(a2.ns@, q, u1) == val(a1.ns@, q, u));
                    }
                }
                return r;
            } } }
        } }
        j += 1;
    }
    i
}

/// `half`, for either of the two. The arena is left as it was.
pub fn halves(a: &mut Arena, fs: &Vec<Fact>, x: usize, y: usize) -> (r: bool)
    requires old(a).wf(), old(a).has(x), old(a).has(y), facts_in(old(a).ns@, fs@),
    ensures final(a).wf(), final(a).ns@ == old(a).ns@, r ==> same(old(a).ns@, fs@, x, y),
{
    let ghost a0 = *a;
    if half(a, fs, x, y) { return true; }
    let r = half(a, fs, y, x);
    proof { if r { assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) implies val(a0.ns@, q, x) == val(a0.ns@, q, y) by { assert(val(a0.ns@, q, y) == val(a0.ns@, q, x)); } } }
    r
}

} // verus!
