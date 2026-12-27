//! **What a call hands over is off the callee's frame** (docs/x86/calls.md §2.4a). What a run may read is off the stack below its own objects there, so a place that the caller may read
//! meets neither the callee's frame nor its return address. The callee's cut says so of an argument that it gets by its address, as two facts about differences of addresses
//! (`ef_apart`): LLVM reads such an argument after it has written to the frame. Here the caller gets the facts that this asks for.
use crate::ef_act::{Fun, Tab};
use crate::ef_cut::Stop;
#[cfg(verus_keep_ghost)]
use crate::ef_cut::{begun, footing, may_has, stands, We};
#[cfg(verus_keep_ghost)]
use crate::ef_act::{down, sunk, times, lemma_times, LEVELS};
#[cfg(verus_keep_ghost)]
use crate::ef_logs::lit;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::Pt;
use crate::ef_state::SSt;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::{free, mir_ok, pinned, Bk};
#[cfg(verus_keep_ghost)]
use crate::ef_state::fr_ok;
#[cfg(verus_keep_ghost)]
use crate::ef_val::Vw;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
#[cfg(verus_keep_ghost)]
use crate::tv_mt::lemma_ext_refl;
use crate::tv_seg::facts_clone;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// The piece that began with `b` is `more` bytes above the end of the stack beyond what its function needs.
pub open spec fn room(t: Tab, we: We, f: nat, b: Bk, more: u64) -> bool { we.floor + t.funs[f as int].need + more <= b.lay.rsp }

/// `f1` holds at every beginning of a piece of the function, with so much room, where `f0` does.
pub open spec fn also(t: Tab, f: nat, more: u64, ns: Seq<Node>, f0: Seq<Fact>, f1: Seq<Fact>) -> bool {
    forall|we: We, b: Bk| #[trigger] begun(t, we, f, b) && pinned(b) && b.q.vars.len() >= V_CUT && room(t, we, f, b, more) && facts_ok(ns, b.q, f0) ==> facts_ok(ns, b.q, f1)
}

/// The same where MIR is at `st`, not too deep.
pub open spec fn also_at(t: Tab, f: nat, st: SSt, ns: Seq<Node>, f0: Seq<Fact>, f1: Seq<Fact>) -> bool {
    forall|we: We, b: Bk, v: Vw, p: Pt| #[trigger] begun(t, we, f, b) && pinned(b) && b.q.vars.len() >= V_CUT && #[trigger] mir_ok(ns, st, b, v, p) && !sunk(p.c.stk) && facts_ok(ns, b.q, f0) ==> facts_ok(ns, b.q, f1)
}

/// The last activation of `st` is one of `u` as the first is: the function has called itself.
pub open spec fn again(u: Fun, st: SSt) -> bool { let n = st.frs@.len(); n >= 2 && st.frs@[0].inst == u.inst && st.frs@[n - 1].inst == u.inst }

/// **A function that has called itself is not at its last level yet**: the stack of one level is there beyond what it needs.
proof fn lemma_room(t: Tab, we: We, f: nat, ns: Seq<Node>, st: SSt, b: Bk, v: Vw, p: Pt)
    requires begun(t, we, f, b), mir_ok(ns, st, b, v, p), !sunk(p.c.stk), again(t.funs[f as int], st),
    ensures room(t, we, f, b, t.funs[f as int].rec),
{
    let u = t.funs[f as int];
    let (stk, lo, n, i) = (p.c.stk, b.low.len() as int, st.frs@.len() as int, u.inst as nat);
    let c = times(b.low, i);
    assert(footing(t, we, f, b)) by { reveal(begun); }
    assert(c < LEVELS && we.floor + down(u, c) <= b.lay.rsp) by { reveal(stands); }
    assert(stk.take(lo) == b.low && stk.len() == lo + n);
    assert(fr_ok(v, ns, b.q, st.frs@[0], stk[lo + 0]) && fr_ok(v, ns, b.q, st.frs@[n - 1], stk[lo + (n - 1)]));
    assert(times(stk, i) <= LEVELS);
    assert(stk.take(stk.len() as int) =~= stk);
    lemma_times(stk, lo, lo + 1, i);
    lemma_times(stk, lo + 1, stk.len() as int, i);
    let r = u.rec as int;
    assert(r * (LEVELS - 1 - c) >= r) by (nonlinear_arith) requires r >= 0, LEVELS - 1 - c >= 1;
}

/// No hole reaches to within `d` bytes of the entry's stack pointer from below.
pub open spec fn holes_over(hs: Seq<Hole>, d: u64) -> bool { forall|j: int| 0 <= j < hs.len() ==> (#[trigger] hs[j]).off <= d }

fn holes_over_x(hs: &Vec<Hole>, d: u64) -> (r: bool)
    ensures r ==> holes_over(hs@, d),
{
    let mut j: usize = 0;
    while j < hs.len()
        invariant forall|i: int| 0 <= i < j ==> (#[trigger] hs@[i]).off <= d,
        decreases hs.len() - j,
    {
        if hs[j].off > d { return false; }
        j += 1;
    }
    true
}

/// The `g` bytes that begin `l` below the stack pointer, and end no higher than `d` below it, meet nothing that may be read.
proof fn lemma_beneath(t: Tab, we: We, f: nat, b: Bk, x: u64, n: u64, d: u64, l: u64, g: u64, more: u64)
    requires begun(t, we, f, b), pinned(b), may_at(b.q.may, x, n, false), n > 0, 0 < g <= l, l - g == d, room(t, we, f, b, more), l <= t.funs[f as int].need + more, holes_over(t.funs[f as int].hs@, d),
    ensures l <= b.lay.rsp, wrap(b.lay.rsp - l - x) >= n, wrap(x - (b.lay.rsp - l)) >= g,
{
    let u = t.funs[f as int];
    assert(footing(t, we, f, b)) by { reveal(begun); }
    let y = b.lay.rsp - l;
    assert(may_has(b, u.hs@));
    if x < y + g && y < x + n {
        let z = (if x >= y { x as int } else { y }) as u64;
        assert(b.q.may.contains((z, false)));
        assert(free(b, z) || in_hole(u.hs@, b.lay, z));
        assert(we.floor <= z < b.lay.rsp - d);
        assert(false);
    }
}

proof fn lemma_two(ns: Seq<Node>, v: Rho, r0: Seq<Fact>, r: Seq<Fact>, k: usize, h: usize)
    requires facts_ok(ns, v, r0), r == r0.push(Fact { t: k, v: 0 }).push(Fact { t: h, v: 0 }), val(ns, v, k) == 0, val(ns, v, h) == 0,
    ensures facts_ok(ns, v, r),
{
    assert forall|j: int| 0 <= j < r.len() implies val(ns, v, (#[trigger] r[j]).t) == r[j].v by { if j < r0.len() { assert(r[j] == r0[j]); } }
}

/// Two facts more, about the place `x`.
fn one_x(Ghost(t): Ghost<Tab>, Ghost(f): Ghost<nat>, Ghost(more): Ghost<u64>, u: &Fun, a: &mut Arena, Ghost(f0): Ghost<Seq<Fact>>, r: &mut Vec<Fact>, x: usize, n: u64, d: u64, g: u64)
    requires
        old(a).wf(), f < t.funs.len(), t.funs[f as int] == *u, facts_in(old(a).ns@, f0), facts_in(old(a).ns@, old(r)@), also(t, f, more, old(a).ns@, f0, old(r)@), old(a).has(x), 0 < g, d + g <= u.need + more, d + g <= u64::MAX,
        holes_over(u.hs@, d),
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, final(r)@), also(t, f, more, final(a).ns@, f0, final(r)@),
{
    let ghost (a0, r0) = (*a, r@);
    proof { lemma_ext_refl(*a); }
    if n == 0 || !crate::ef_cans::has_can(a, r, x, n) { return; }
    let l = d + g;
    let sp = intern(a, Node::Var(V_RSP));
    let ghost a1 = *a;
    let low = bin_c(a, Op::Add, sp, 0u64.wrapping_sub(l), 8);
    let ghost a2 = *a;
    let p = bin(a, Op::Sub, low, x, 8);
    let ghost a3 = *a;
    let k = bin_c(a, Op::Lt, p, n, 8);
    let ghost a4 = *a;
    let q = bin(a, Op::Sub, x, low, 8);
    let ghost a5 = *a;
    let h = bin_c(a, Op::Lt, q, g, 8);
    r.push(Fact { t: k, v: 0 });
    r.push(Fact { t: h, v: 0 });
    proof {
        lemma_ext_trans(a4, a5, *a);
        lemma_ext_trans(a3, a4, *a);
        lemma_ext_trans(a2, a3, *a);
        lemma_ext_trans(a1, a2, *a);
        lemma_ext_trans(a0, a1, *a);
        lemma_ext_trans(a0, a1, a2);
        lemma_ext_trans(a0, a2, a3);
        lemma_ext_trans(a0, a3, a4);
        crate::tv_cut::lemma_facts_ext(a0, *a, f0);
        crate::tv_cut::lemma_facts_ext(a0, *a, r0);
        let ns = a.ns@;
        assert forall|we: We, b: Bk| #[trigger] begun(t, we, f, b) && pinned(b) && b.q.vars.len() >= V_CUT && room(t, we, f, b, more) && facts_ok(ns, b.q, f0) implies facts_ok(ns, b.q, r@) by {
            assert(facts_ok(a0.ns@, b.q, r0)) by { crate::tv_cut::lemma_facts_ext(a0, *a, f0); }
            assert(facts_ok(ns, b.q, r0));
            assert(may_at(b.q.may, val(a0.ns@, b.q, x), n, false)) by { assert(lit(b.q, None)) by { reveal(pinned); assert(pin(b.q, b.lay, b.s0)); } }
            lemma_beneath(t, we, f, b, val(a0.ns@, b.q, x), n, d, l, g, more);
            assert(b.q.vars[V_RSP as int] == b.lay.rsp) by { reveal(pinned); }
            lemma_vals(a0, a1, a2, a3, a4, a5, *a, b.q, x, sp, low, p, k, q, h, l, n, g);
            lemma_two(ns, b.q, r0, r@, k, h);
        }
    }
}

/// The two comparisons, on numbers.
proof fn lemma_cmp(s: u64, l: u64, x: u64, n: u64, g: u64)
    requires l <= s, wrap(s - l - x) >= n, wrap(x - (s - l)) >= g,
    ensures op_val(Op::Add, s, wrap(0 - l)) == s - l, op_val(Op::Lt, op_val(Op::Sub, (s - l) as u64, x), n) == 0, op_val(Op::Lt, op_val(Op::Sub, x, (s - l) as u64), g) == 0,
{
    if l == 0 { assert(wrap(s as int) == s); } else { assert(wrap(s + (0x1_0000_0000_0000_0000 - l)) == s - l); }
}

/// The two comparisons are false.
proof fn lemma_vals(a0: Arena, a1: Arena, a2: Arena, a3: Arena, a4: Arena, a5: Arena, a: Arena, v: Rho, x: usize, sp: usize, low: usize, p: usize, k: usize, q: usize, h: usize, l: u64, n: u64, g: u64)
    requires
        ext(a0, a1), ext(a0, a2), ext(a0, a4), ext(a1, a2), ext(a2, a3), ext(a3, a4), ext(a4, a5), ext(a5, a), ext(a4, a), ext(a2, a4), a0.has(x), a1.has(sp), a2.has(low), a3.has(p), a4.has(k), a5.has(q), a.has(h),
        a0.wf(), a1.wf(), a2.wf(), a3.wf(), a4.wf(), a5.wf(), a.wf(), v.vars.len() >= V_CUT, l <= v.vars[V_RSP as int],
        val(a1.ns@, v, sp) == v.vars[V_RSP as int],
        val(a2.ns@, v, low) == op_val(Op::Add, val(a1.ns@, v, sp), wrap(0 - l)),
        val(a3.ns@, v, p) == op_val(Op::Sub, val(a2.ns@, v, low), val(a2.ns@, v, x)),
        val(a4.ns@, v, k) == op_val(Op::Lt, val(a3.ns@, v, p), n),
        val(a5.ns@, v, q) == op_val(Op::Sub, val(a4.ns@, v, x), val(a4.ns@, v, low)),
        val(a.ns@, v, h) == op_val(Op::Lt, val(a5.ns@, v, q), g),
        wrap(v.vars[V_RSP as int] - l - val(a0.ns@, v, x)) >= n, wrap(val(a0.ns@, v, x) - (v.vars[V_RSP as int] - l)) >= g,
    ensures val(a.ns@, v, k) == 0, val(a.ns@, v, h) == 0,
{
    lemma_cmp(v.vars[V_RSP as int], l, val(a0.ns@, v, x), n, g);
    lemma_ext_val(a0, a2, v, x);
    lemma_ext_val(a0, a4, v, x);
    lemma_ext_val(a2, a4, v, low);
    lemma_ext_val(a4, a, v, k);
}

fn again_x(u: &Fun, st: &SSt) -> (r: bool)
    ensures r == again(*u, *st),
{
    let n = st.frs.len();
    n >= 2 && st.frs[0].inst == u.inst && st.frs[n - 1].inst == u.inst
}

/// **The facts of a call**, for the callee whose entry is the cut `c`: `d` is how far below the caller's entry its stack pointer is there, `stk` how far its frame goes down.
pub fn beneath_x(Ghost(t): Ghost<Tab>, Ghost(f): Ghost<nat>, u: &Fun, a: &mut Arena, facts: &Vec<Fact>, m: &MS, st: &SSt, c: &Stop, d: u64, stk: u64) -> (r: Vec<Fact>)
    requires old(a).wf(), f < t.funs.len(), t.funs[f as int] == *u, facts_in(old(a).ns@, facts@),
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, r@), also_at(t, f, *st, final(a).ns@, facts@, r@),
{
    let more = if again_x(u, st) { u.rec } else { 0 };
    let r = beneath_by(Ghost(t), Ghost(f), u, a, facts, m, c, d, stk, more);
    proof {
        let ns = a.ns@;
        assert forall|we: We, b: Bk, v: Vw, p: Pt| #[trigger] begun(t, we, f, b) && pinned(b) && b.q.vars.len() >= V_CUT && #[trigger] mir_ok(ns, *st, b, v, p) && !sunk(p.c.stk) && facts_ok(ns, b.q, facts@)
            implies facts_ok(ns, b.q, r@) by {
            if again(*u, *st) { lemma_room(t, we, f, ns, *st, b, v, p); } else { assert(footing(t, we, f, b)) by { reveal(begun); } assert(room(t, we, f, b, 0)) by { reveal(stands); } }
        }
    }
    r
}

/// The same where there is so much `more` room.
fn beneath_by(Ghost(t): Ghost<Tab>, Ghost(f): Ghost<nat>, u: &Fun, a: &mut Arena, facts: &Vec<Fact>, m: &MS, c: &Stop, d: u64, stk: u64, more: u64) -> (r: Vec<Fact>)
    requires old(a).wf(), f < t.funs.len(), t.funs[f as int] == *u, facts_in(old(a).ns@, facts@),
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, r@), also(t, f, more, final(a).ns@, facts@, r@),
{
    let ghost a0 = *a;
    proof { lemma_ext_refl(*a); }
    let mut r = facts_clone(facts);
    // the return address is the callee's too
    if d < 8 || stk > 0xffff_ffff || d > 0xffff_ffff || d + stk > u.need.saturating_add(more) || !holes_over_x(&u.hs, d - 8) { return r; }
    let mut i: usize = 0;
    while i < c.cans.len()
        invariant
            a.wf(), ext(a0, *a), f < t.funs.len(), t.funs[f as int] == *u, facts_in(a0.ns@, facts@), facts_in(a.ns@, facts@), facts_in(a.ns@, r@), also(t, f, more, a.ns@, facts@, r@), 8 <= d,
            stk <= 0xffff_ffff, d <= 0xffff_ffff, d + stk <= u.need + more, holes_over(u.hs@, (d - 8) as u64),
        decreases c.cans.len() - i,
    {
        let (e, n) = (c.cans[i].t, c.cans[i].n);
        if e < c.a.ns.len() {
            if let Node::Var(v) = c.a.ns[e] {
                if v >= V_GPR && v < V_GPR + 16 && v - V_GPR < m.g.len() && m.g[v - V_GPR] < a.ns.len() {
                    let ghost a1 = *a;
                    one_x(Ghost(t), Ghost(f), Ghost(more), u, a, Ghost(facts@), &mut r, m.g[v - V_GPR], n, d - 8, stk + 8);
                    proof { lemma_ext_trans(a0, a1, *a); crate::tv_cut::lemma_facts_ext(a0, *a, facts@); }
                }
            }
        }
        i += 1;
    }
    r
}

} // verus!
