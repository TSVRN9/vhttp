//! **An address under the name that MIR has for the place** (docs/x86/calls.md §2.4). The machine comes to a place in a ring by `(p + i * 56 + 56) - n * 56` where MIR has `p + ((i + 1) - n) * 56`. The access is allowed there, by a
//! fact with MIR's term; what is known of the bytes is said of a load at that term. So the machine's load is made at that term too.
use crate::tv_ret::{near, x_off};
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use vstd::prelude::*;

verus! {

/// `t`, or a sum of the place of a permission and a constant that is `t`, if `t` is not written like any of those places.
pub fn named(a: &mut Arena, fs: &Vec<Fact>, t: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(t), facts_in(old(a).ns@, fs@),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, t),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    let mut best: Option<(usize, u64)> = None;
    let mut k: usize = 0;
    while k < fs.len()
        invariant *a == a0, a.wf(), a.has(t), facts_in(a.ns@, fs@), k <= fs@.len(),
            best matches Some((p, c)) ==> a.has(p) && forall|q: Rho| #[trigger] val(a.ns@, q, t) == wrap(val(a.ns@, q, p) + c),
        decreases fs.len() - k,
    {
        let (u, v) = (fs[k].t, fs[k].v);
        proof { assert(fs@[k as int].t < a.ns@.len()); }
        if v == 1 {
            if let Node::Can(_, p, l) = a.ns[u] {
                proof { assert(node_ok(a.ns@[u as int], u as int)); }
                if let (Some(z), Some(c)) = (as_const(a, l), x_off(a, t, p)) {
                    if c < z {
                        if near(a, t, p) { return t; }
                        if best.is_none() { best = Some((p, c)); }
                    }
                }
            }
        }
        k += 1;
    }
    match best {
        None => t,
        Some((p, 0)) => p,
        Some((p, c)) => bin_c(a, Op::Add, p, c, 8),
    }
}

} // verus!
