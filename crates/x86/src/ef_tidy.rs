//! **Registers under the facts**, for the walk over MIR and machine (docs/x86/calls.md §2.4). The address of an array's element is a sum with a product by the
//! index, or with a choice between two indices; MIR's permission is for the address it computed, where a fact since fixed the index or the choice. The rules of a
//! step compare sums only. So where a step is refused, the walk states the registers anew, each subterm that the facts decide replaced by its value.
#[cfg(verus_keep_ghost)]
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::ef_go::Went;
#[cfg(verus_keep_ghost)]
use crate::ef_led::*;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::{Pt, Side};
#[cfg(verus_keep_ghost)]
use crate::ef_state::*;
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::{lemma_facts_ext, lemma_ms_ext};
use crate::tv_mx::*;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use crate::tv_mt::lemma_ext_refl;
#[cfg(verus_keep_ghost)]
use crate::ef_val::Vw;
#[cfg(verus_keep_ghost)]
use crate::ef_go::goal;
use crate::tv_ret::x_off;
use vstd::prelude::*;

verus! {

/// `m2` is `m` but for the registers' terms, which have the same values where the facts hold.
pub open spec fn tidied(ns: Seq<Node>, facts: Seq<Fact>, m: MS, m2: MS) -> bool {
    &&& m2.pc == m.pc && m2.fl == m.fl && m2.stk@ == m.stk@ && m2.log@ == m.log@ && m2.x@ == m.x@ && m2.hs@ == m.hs@
    &&& m2.g@.len() == 16 && forall|i: int, q: Rho| 0 <= i < 16 && facts_ok(ns, q, facts) ==> #[trigger] val(ns, q, m2.g@[i]) == val(ns, q, m.g@[i])
}

/// `y` as a place that may be read, and a constant, where the two are the same sum written in two ways: the machine has `(b + i * 16) - s * 16` where MIR has `b + (i - s) * 16`.
fn placed(a: &mut Arena, facts: &Vec<Fact>, y: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(y), facts_in(old(a).ns@, facts@),
    ensures final(a).wf(), final(a).has(r), ext(*old(a), *final(a)), forall|q: Rho| #[trigger] facts_ok(old(a).ns@, q, facts@) ==> val(final(a).ns@, q, r) == val(old(a).ns@, q, y),
{
    let ghost a0 = *a;
    proof { lemma_ext_refl(*a); }
    if !matches!(a.ns[y], Node::Bin(Op::Add | Op::Sub, _, _)) { return y; }
    let mut k: usize = 0;
    while k < facts.len()
        invariant *a == a0, a0.wf(), a0.has(y), facts_in(a0.ns@, facts@), a0 == *old(a),
        decreases facts.len() - k,
    {
        proof { assert(facts@[k as int].t < a.ns@.len()); assert(node_ok(a.ns@[facts@[k as int].t as int], facts@[k as int].t as int)); }
        if let Node::Can(_, x, _) = a.ns[facts[k].t] {
            if x_off(a, y, x).is_some() { return y; }
            if let Some(d) = crate::tv_lin::off(a, facts, y, x) {
                if d < 0x1000 || d > u64::MAX - 0x1000 {
                    let r = bin_c(a, Op::Add, x, d, 8);
                    proof {
                        assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, facts@) implies val(a.ns@, q, r) == val(a0.ns@, q, y) by {
                            assert(val(a0.ns@, q, y) == wrap(val(a0.ns@, q, x) + d));
                            assert(val(a.ns@, q, r) == op_val(Op::Add, val(a0.ns@, q, x), d));
                        }
                    }
                    return r;
                }
            }
        }
        k += 1;
    }
    y
}

/// The register `r` with a term that has the same value.
pub fn tidy(stk: u64, a: &mut Arena, facts: &Vec<Fact>, m: &MS) -> (r: Option<MS>)
    requires old(a).wf(), facts_in(old(a).ns@, facts@), ms_in(old(a).ns@, stk, *m),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(m2) ==> ms_in(final(a).ns@, stk, m2) && tidied(final(a).ns@, facts@, *m, m2),
{
    let ghost a0 = *a;
    proof { lemma_ext_refl(*a); }
    let mut g: Vec<usize> = Vec::with_capacity(16);
    let mut new = false;
    let mut i: usize = 0;
    while i < 16
        invariant
            i <= 16, a.wf(), ext(a0, *a), a0.wf(), facts_in(a0.ns@, facts@), ms_in(a0.ns@, stk, *m), g@.len() == i,
            forall|j: int| 0 <= j < i ==> #[trigger] g@[j] < a.ns@.len(),
            forall|j: int, q: Rho| 0 <= j < i && facts_ok(a0.ns@, q, facts@) ==> #[trigger] val(a.ns@, q, g@[j]) == val(a0.ns@, q, m.g@[j]),
        decreases 16 - i,
    {
        let x = m.g[i];
        let ghost a1 = *a;
        proof { assert(m.g@[i as int] < a0.ns@.len()); lemma_facts_ext(a0, a1, facts@); }
        // the stack pointer stays the sum that the slots are told by
        let y = if i == 4 { x } else {
            let y = crate::tv_case::settle(a, facts, x);
            let ghost a2 = *a;
            proof { lemma_facts_ext(a1, a2, facts@); }
            let z = placed(a, facts, y);
            proof {
                lemma_ext_trans(a1, a2, *a);
                assert forall|q: Rho| #[trigger] facts_ok(a1.ns@, q, facts@) implies val(a.ns@, q, z) == val(a1.ns@, q, x) by { assert(facts_ok(a2.ns@, q, facts@)); assert(val(a2.ns@, q, y) == val(a1.ns@, q, x)); }
            }
            z
        };
        if y != x { new = true; }
        proof {
            if i == 4 { lemma_ext_refl(*a); }
            lemma_ext_trans(a0, a1, *a);
            assert forall|q: Rho| facts_ok(a0.ns@, q, facts@) implies #[trigger] val(a.ns@, q, y) == val(a0.ns@, q, x) by {
                assert(facts_ok(a1.ns@, q, facts@));
                lemma_ext_val(a0, a1, q, x);
            }
            assert forall|j: int, q: Rho| 0 <= j < i && facts_ok(a0.ns@, q, facts@) implies #[trigger] val(a.ns@, q, g@[j]) == val(a0.ns@, q, m.g@[j]) by {
                assert(g@[j] < a1.ns@.len());
                lemma_ext_val(a1, *a, q, g@[j]);
                assert(val(a1.ns@, q, g@[j]) == val(a0.ns@, q, m.g@[j]));
            }
        }
        g.push(y);
        i += 1;
    }
    if !new { return None; }
    let mut m2 = ms_clone(m, m.pc);
    m2.g = g;
    proof {
        lemma_ms_ext(a0, *a, stk, *m);
        lemma_facts_ext(a0, *a, facts@);
        assert forall|i: int, q: Rho| 0 <= i < 16 && facts_ok(a.ns@, q, facts@) implies #[trigger] val(a.ns@, q, m2.g@[i]) == val(a.ns@, q, m.g@[i]) by {
            assert(facts_ok(a0.ns@, q, facts@));
            assert(m.g@[i] < a0.ns@.len());
            lemma_ext_val(a0, *a, q, m.g@[i]);
            assert(val(a.ns@, q, g@[i]) == val(a0.ns@, q, m.g@[i]));
        }
    }
    Some(m2)
}

/// **From the registers stated anew the runs go on as from the old ones.**
pub proof fn thm_led_tidy(z: Wk, f: nat, ns: Seq<Node>, facts: Seq<Fact>, m: MS, m2: MS, st: SSt, h: Went)
    requires led(z, f, ns, facts, m2, st, h), tidied(ns, facts, m, m2),
    ensures led(z, f, ns, facts, m, st, h),
{
    reveal(led);
    assert forall|w: Side, we: crate::ef_cut::We, n: (nat, nat)| #[trigger] runs(z, w, we, n) implies seg(w, inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f), ns, facts, m, st, h) by {
        let (inv, hy, g) = (inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f));
        assert(seg(w, inv, hy, g, ns, facts, m2, st, h));
        reveal(seg);
        assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mac_ok(w, g, ns, m, b, p) && #[trigger] mir_ok(ns, st, b, v, p) && facts_ok(ns, b.q, facts) && hy(b) implies goal(w, inv, p, h) by {
            assert(mrel(ns, b.q, b.lay, b.s0, m2, p.s)) by {
                assert forall|i: int| 0 <= i < 16 implies p.s.gpr[i] == val(ns, b.q, #[trigger] m2.g@[i]) by { assert(p.s.gpr[i] == val(ns, b.q, m.g@[i])); }
            }
            assert(mac_ok(w, g, ns, m2, b, p));
        }
    }
}

} // verus!
