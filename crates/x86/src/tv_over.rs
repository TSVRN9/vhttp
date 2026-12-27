//! **A sum that has run over is below both of its parts.** Of `t = x + y` a fact may tell that `t < y` does not hold, and `t < x` is asked: where `x` is a sum itself, which of the two a comparison
//! has been written with depends on what had a name then.
use crate::tv_lin::lin_eq;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use crate::tv_lin::cmp_is;
use vstd::prelude::*;

verus! {

proof fn lemma_over(x: u64, y: u64)
    ensures op_val(Op::Lt, op_val(Op::Add, x, y), x) == op_val(Op::Lt, op_val(Op::Add, x, y), y),
{
    if x + y < 0x1_0000_0000_0000_0000 { vstd::arithmetic::div_mod::lemma_small_mod((x + y) as nat, 0x1_0000_0000_0000_0000); } else {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse((x + y) as int, 0x1_0000_0000_0000_0000, 1, x + y - 0x1_0000_0000_0000_0000);
    }
}

/// Whether `t < x`, by a fact of `t < y` where `t` is `x + y`.
pub fn over(a: &mut Arena, fs: &Vec<Fact>, t: usize, x: usize) -> (r: Option<u64>)
    requires old(a).wf(), old(a).has(t), old(a).has(x), facts_in(old(a).ns@, fs@),
    ensures final(a).ns@ == old(a).ns@, final(a).wf(), r matches Some(v) ==> cmp_is(*old(a), fs@, Op::Lt, t, x, v),
{
    let ghost a0 = *a;
    let n = a.ns.len();
    let mut i: usize = 0;
    while i < fs.len()
        invariant a0 == *old(a), a.wf(), a.ns@ == a0.ns@, n == a0.ns@.len(), a0.has(t), a0.has(x), facts_in(a0.ns@, fs@),
        decreases fs.len() - i,
    {
        let f = fs[i];
        i += 1;
        proof { assert(fs@[i - 1].t < a.ns@.len()); }
        let (u, y) = match a.ns[f.t] { Node::Bin(Op::Lt, u, y) => (u, y), _ => continue };
        proof { lemma_node_bin(*a, f.t, Op::Lt, u, y); }
        if as_const(a, y).is_some() || u != t && !matches!(lin_eq(a, fs, t, u), Some(1)) { continue; }
        proof { assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) implies val(a0.ns@, q, t) == val(a0.ns@, q, u) by {
            if u != t { assert(op_val(Op::Eq, val(a0.ns@, q, t), val(a0.ns@, q, u)) == 1); }
        } }
        let s = bin(a, Op::Add, x, y, 8);
        let ghost a1 = *a;
        proof { lemma_ext(a0, a1); crate::tv_cut::lemma_facts_ext(a0, a1, fs@); }
        let same = matches!(lin_eq(a, fs, t, s), Some(1));
        crate::tv_case::back_to(a, n, Ghost(a0));
        if same {
            proof {
                assert forall|q: Rho| facts_ok(a0.ns@, q, fs@) implies op_val(Op::Lt, #[trigger] val(a0.ns@, q, t), val(a0.ns@, q, x)) == f.v by {
                    assert(facts_ok(a1.ns@, q, fs@));
                    assert(op_val(Op::Eq, val(a1.ns@, q, t), val(a1.ns@, q, s)) == 1);
                    lemma_ext_val(a0, a1, q, t);
                    lemma_over(val(a0.ns@, q, x), val(a0.ns@, q, y));
                    assert(val(a0.ns@, q, fs@[i - 1].t) == f.v);
                }
            }
            return Some(f.v);
        }
    }
    None
}

} // verus!
