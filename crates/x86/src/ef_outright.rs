//! **What is in a hole of the frame is there outright** (docs/x86/calls.md §2.4a). A cut says of a word in memory `live * (load ^ t) == 0` (`ef_cans::old_open`): the callee before it may have given
//! the block back that the word was in. The function's own frame is no block, so there the word is `t`.
use crate::ef_act::{Fun, Tab};
#[cfg(verus_keep_ghost)]
use crate::ef_cut::{begun, footing, may_has, stands, We};
use crate::ef_see::{down_x, holed};
#[cfg(verus_keep_ghost)]
use crate::ef_seg::{pinned, Bk};
use crate::ef_sight::Sp;
#[cfg(verus_keep_ghost)]
use crate::ef_sight::{down_of, lemma_down};
#[cfg(verus_keep_ghost)]
use crate::ef_wide::wider;
#[cfg(verus_keep_ghost)]
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

pub open spec fn hole_has(u: Fun, c: u64, n: u64) -> bool { 0 < n <= c <= u.g.stk && exists|j: int| 0 <= j < u.hs@.len() && c <= (#[trigger] u.hs@[j]).off && u.hs@[j].off - u.hs@[j].n <= c - n }

/// The bytes of a hole are held.
proof fn lemma_held(t: Tab, we: We, f: nat, ns: Seq<Node>, b: Bk, p: usize, c: u64, n: u64)
    requires pinned(b), begun(t, we, f, b), down_of(ns, p) == Some(c), hole_has(t.funs[f as int], c, n),
    ensures lv_at(b.q.lv, val(ns, b.q, p), n),
{
    let u = t.funs[f as int];
    assert(b.q.vars.len() > V_RSP && b.q.vars[V_RSP as int] == b.lay.rsp) by { reveal(pinned); }
    assert(footing(t, we, f, b)) by { reveal(begun); }
    assert(b.lay.stk == u.g.stk && we.floor + u.need <= b.lay.rsp && u.g.stk <= u.need) by { reveal(stands); }
    lemma_down(ns, b.q, p);
    crate::ef_place::lemma_wrap_id((b.lay.rsp - c) as u64);
    let a = val(ns, b.q, p);
    let j = choose|j: int| 0 <= j < u.hs@.len() && c <= (#[trigger] u.hs@[j]).off && u.hs@[j].off - u.hs@[j].n <= c - n;
    assert(may_has(b, u.hs@));
    assert forall|z: u64| a <= z < a + n implies #[trigger] b.q.lv.contains(z) by {
        assert(b.lay.rsp - u.hs@[j].off <= z < b.lay.rsp - u.hs@[j].off + u.hs@[j].n);
        assert(in_hole(u.hs@, b.lay, z));
        // names the byte for `may_has`
        assert(!b.lent.contains(z) || b.q.lv.contains(z));
    }
}

/// What fact `x` says, less that the place is held; the place, how far it is below the entry's stack pointer, and its size.
fn unguarded(u: &Fun, a: &Arena, x: &Fact) -> (r: Option<(usize, usize, u64, u64)>)
    requires a.wf(), a.has(x.t),
    ensures
        r matches Some((d, p, c, n)) ==> x.v == 0 && a.has(d) && down_of(a.ns@, p) == Some(c) && hole_has(*u, c, n)
            && forall|q: Rho| #[trigger] val(a.ns@, q, x.t) == 0 && lv_at(q.lv, val(a.ns@, q, p), n) ==> val(a.ns@, q, d) == 0,
{
    if x.v != 0 { return None; }
    if let Node::Bin(Op::Mul, l, d) = a.ns[x.t] {
        proof { lemma_node_bin(*a, x.t, Op::Mul, l, d); }
        if let Node::Live(p, k) = a.ns[l] {
            proof { assert(node_ok(a.ns@[l as int], l as int)); }
            let n = as_const(a, k)?;
            let c = down_x(a, p)?;
            if n == 0 || n > c || c > u.g.stk { return None; }
            let y = Sp { o: 0, n: n as usize, pos: c, x: p };
            if y.n as u64 != n || !holed(u, &y) { return None; }
            proof {
                assert(hole_has(*u, c, n));
                assert forall|q: Rho| #[trigger] val(a.ns@, q, x.t) == 0 && lv_at(q.lv, val(a.ns@, q, p), n) implies val(a.ns@, q, d) == 0 by {
                    assert(val(a.ns@, q, k) == n);
                    assert(val(a.ns@, q, l) == 1);
                    let v = val(a.ns@, q, d);
                    assert(1 * v == v);
                    crate::ef_place::lemma_wrap_id(v);
                }
            }
            return Some((d, p, c, n));
        }
    }
    None
}

/// **The facts, with those of the frame outright.**
pub fn outright(Ghost(t): Ghost<Tab>, Ghost(f): Ghost<nat>, u: &Fun, a: &Arena, facts: Vec<Fact>) -> (r: Vec<Fact>)
    requires a.wf(), f < t.funs.len(), t.funs[f as int] == *u, facts_in(a.ns@, facts@),
    ensures facts_in(a.ns@, r@), wider(t, f, a.ns@, facts@, r@),
{
    let ghost f0 = facts@;
    proof { reveal(wider); }
    let mut r = facts;
    let mut i: usize = 0;
    while i < r.len()
        invariant a.wf(), f < t.funs.len(), t.funs[f as int] == *u, facts_in(a.ns@, r@), wider(t, f, a.ns@, f0, r@),
        decreases r.len() - i,
    {
        let x = Fact { t: r[i].t, v: r[i].v };
        proof { assert(a.has(r@[i as int].t)); }
        if let Some((d, p, c, n)) = unguarded(u, a, &x) {
            let ghost r0 = r@;
            r.set(i, Fact { t: d, v: 0 });
            proof {
                reveal(wider);
                assert forall|we: We, b: Bk| #[trigger] begun(t, we, f, b) && pinned(b) && b.lay.rsp % 16 == 8 && facts_ok(a.ns@, b.q, f0) implies facts_ok(a.ns@, b.q, r@) by {
                    assert(facts_ok(a.ns@, b.q, r0));
                    assert(val(a.ns@, b.q, r0[i as int].t) == 0);
                    lemma_held(t, we, f, a.ns@, b, p, c, n);
                    assert forall|k: int| 0 <= k < r@.len() implies val(a.ns@, b.q, (#[trigger] r@[k]).t) == r@[k].v by { if k != i { assert(r@[k] == r0[k]); } }
                }
            }
        }
        i += 1;
    }
    r
}

} // verus!
