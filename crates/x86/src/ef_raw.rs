//! **Stack bytes that nobody has written** (docs/x86/calls.md §2.4a). LLVM copies a struct with the padding between its fields, and an enum with the bytes that its variant does not use, from a template on the
//! stack in which it never wrote them. A piece knows the stack's bytes by slots only. At its beginning the memory of the terms is the machine's, the frame included, so a slot may be added for any of them: what it
//! holds is a load.
#[cfg(verus_keep_ghost)]
use crate::ef_seg::{mac_ok, Bk};
#[cfg(verus_keep_ghost)]
use crate::ef_sim::{Pt, Side};
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, wrap};
#[cfg(verus_keep_ghost)]
use crate::tv_glue::Gl;
use crate::tv_step_opnd::holes_x;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use crate::tv_glue::ms_view;
use vstd::prelude::*;

verus! {

/// `k` holds what is in memory at its place.
pub open spec fn raw(ns: Seq<Node>, stk: u64, hs: Seq<Hole>, k: Slot) -> bool {
    slot_in(ns, stk, k) && off_holes(hs, k.off, k.n) && forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(ns, q, k.t) == le_bytes(q.mem, wrap(q.vars[V_RSP as int] - k.off), k.n as nat)
}

/// `m2` is `m` with such slots.
#[verifier::opaque]
pub open spec fn raised(ns: Seq<Node>, stk: u64, m: MS, m2: MS) -> bool {
    &&& m2.g@ == m.g@ && m2.fl == m.fl && m2.pc == m.pc && m2.log@ == m.log@ && m2.x@ == m.x@ && m2.hs@ == m.hs@
    &&& forall|i: int| 0 <= i < m2.stk@.len() ==> m.stk@.contains(#[trigger] m2.stk@[i]) || raw(ns, stk, m.hs@, m2.stk@[i])
}

pub proof fn lemma_raised_same(ns: Seq<Node>, stk: u64, m: MS)
    ensures raised(ns, stk, m, m),
{
    reveal(raised);
}

/// Where the piece begins the machine is in that state too.
pub proof fn lemma_raised(w: Side, g: Gl, ns: Seq<Node>, m: MS, m2: MS, b: Bk, p: Pt)
    requires mac_ok(w, g, ns, m, b, p), raised(ns, g.stk, m, m2), b.q.mem == p.s.mem,
    ensures mac_ok(w, g, ns, m2, b, p),
{
    reveal(raised);
    let (q, lay, s) = (b.q, b.lay, p.s);
    assert forall|i: int| 0 <= i < m2.stk@.len() implies le_bytes(s.mem, (lay.rsp - (#[trigger] m2.stk@[i]).off) as u64, m2.stk@[i].n as nat) == val(ns, q, m2.stk@[i].t) by {
        let k = m2.stk@[i];
        if m.stk@.contains(k) {
            let j = choose|j: int| 0 <= j < m.stk@.len() && m.stk@[j] == k;
            assert(m.stk@[j] == k);
        } else {
            assert(raw(ns, g.stk, m.hs@, k));
            assert(k.off <= lay.stk <= lay.rsp);
            crate::ef_place::lemma_wrap_id((lay.rsp - k.off) as u64);
        }
    }
}

fn meets(ks: &Vec<Slot>, off: u64, n: u8) -> bool {
    let mut i: usize = 0;
    while i < ks.len()
        decreases ks.len() - i,
    {
        let k = ks[i];
        if k.n as u64 <= k.off && n as u64 <= off && k.off - (k.n as u64) < off && off - (n as u64) < k.off { return true; }
        i += 1;
    }
    false
}

/// `m` with slots for those of the places `ws` (how far below the entry's `rsp`, and how many bytes) that no slot of it meets. `sp` is that `rsp`.
pub fn raise(a: &mut Arena, stk: u64, mut m: MS, sp: usize, ws: &Vec<(u64, u8)>) -> (r: MS)
    requires old(a).wf(), old(a).has(sp), old(a).ns@[sp as int] == Node::Var(V_RSP), ms_in(old(a).ns@, stk, m),
    ensures final(a).wf(), ext(*old(a), *final(a)), ms_in(final(a).ns@, stk, r), raised(final(a).ns@, stk, m, r),
{
    let ghost (a0, m0) = (*a, m);
    proof { lemma_ext(a0, a0); lemma_raised_same(a0.ns@, stk, m0); }
    let mut i: usize = 0;
    while i < ws.len()
        invariant a.wf(), ext(a0, *a), a0.has(sp), a0.ns@[sp as int] == Node::Var(V_RSP), ms_in(a.ns@, stk, m), raised(a.ns@, stk, m0, m), i <= ws.len(),
        decreases ws.len() - i,
    {
        let (off, n) = ws[i];
        i += 1;
        if !(n == 1 || n == 2 || n == 4 || n == 8) || n as u64 > off || off > stk || !holes_x(&m.hs, off, n) || meets(&m.stk, off, n) { continue; }
        let ghost (a1, m1) = (*a, m);
        proof { assert(a.ns@[sp as int] == Node::Var(V_RSP)); }
        let p = bin_c(a, Op::Add, sp, 0u64.wrapping_sub(off), 8);
        let ghost a2 = *a;
        let t = load(a, n, p);
        let k = Slot { off, n, t };
        m.stk.push(k);
        proof {
            lemma_ext_trans(a1, a2, *a);
            lemma_ext_trans(a0, a1, *a);
            crate::tv_cut::lemma_ms_ext(a1, *a, stk, m1);
            assert(raw(a.ns@, stk, m0.hs@, k)) by {
                reveal(raised);
                assert forall|q: Rho| q.vars.len() >= V_CUT implies #[trigger] val(a.ns@, q, t) == le_bytes(q.mem, wrap(q.vars[V_RSP as int] - off), n as nat) by {
                    let v = val(a1.ns@, q, sp);
                    assert(v == q.vars[V_RSP as int]);
                    assert(val(a2.ns@, q, p) == wrap(v - off)) by { assert(wrap(v + (0u64 - off + 0x1_0000_0000_0000_0000)) == wrap(v - off)); }
                }
            }
            assert(raised(a.ns@, stk, m0, m)) by {
                reveal(raised);
                assert forall|j: int| 0 <= j < m.stk@.len() implies m0.stk@.contains(#[trigger] m.stk@[j]) || raw(a.ns@, stk, m0.hs@, m.stk@[j]) by {
                    if j < m1.stk@.len() {
                        assert(m.stk@[j] == m1.stk@[j]);
                        if !m0.stk@.contains(m1.stk@[j]) { lemma_raw_ext(a1, *a, stk, m0.hs@, m1.stk@[j]); }
                    }
                }
            }
        }
    }
    m
}

pub proof fn lemma_raised_ext(a: Arena, b: Arena, stk: u64, m: MS, m2: MS)
    requires ext(a, b), raised(a.ns@, stk, m, m2),
    ensures raised(b.ns@, stk, m, m2),
{
    reveal(raised);
    assert forall|i: int| 0 <= i < m2.stk@.len() implies m.stk@.contains(#[trigger] m2.stk@[i]) || raw(b.ns@, stk, m.hs@, m2.stk@[i]) by { if !m.stk@.contains(m2.stk@[i]) { lemma_raw_ext(a, b, stk, m.hs@, m2.stk@[i]); } }
}

/// From a copy of the state.
pub proof fn lemma_raised_like(ns: Seq<Node>, stk: u64, m: MS, mc: MS, m2: MS)
    requires ms_view(m, mc), mc.pc == m.pc, raised(ns, stk, mc, m2),
    ensures raised(ns, stk, m, m2),
{
    reveal(raised);
}

proof fn lemma_raw_ext(a: Arena, b: Arena, stk: u64, hs: Seq<Hole>, k: Slot)
    requires ext(a, b), raw(a.ns@, stk, hs, k),
    ensures raw(b.ns@, stk, hs, k),
{
    assert forall|q: Rho| q.vars.len() >= V_CUT implies #[trigger] val(b.ns@, q, k.t) == le_bytes(q.mem, wrap(q.vars[V_RSP as int] - k.off), k.n as nat) by { lemma_ext_val(a, b, q, k.t); }
}

} // verus!
