//! **The check of a return from a leaf** (docs/x86/calls.md §2.5, stage E7): `ef_left::comes_back` decided for two cuts, the routine's first instruction and the instruction after the call.
//! The terms of the second are compared (`ef_join`) with those of the first in an arena of the first's nodes and one node for each variable of the second; the nine new variables are the
//! registers that the routine may change. It may refuse any pair.
use crate::ef_act::*;
#[cfg(verus_keep_ghost)]
use crate::ef_cans::rds_in;
use crate::ef_arrive::plain_x;
use crate::ef_seg::OUT;
#[cfg(verus_keep_ghost)]
use crate::ef_call::inside;
use crate::ef_cut::*;
use crate::ef_enter::*;
use crate::ef_join::*;
use crate::ef_left::*;
#[cfg(verus_keep_ghost)]
use crate::ef_state::st_in;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::ids_in;
#[cfg(verus_keep_ghost)]
use crate::tv_leak::valn;
use crate::tv_ret::x_off;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use crate::ef_state::{SFr, SSt};
#[cfg(verus_keep_ghost)]
use crate::ef_val::Ck;
#[cfg(verus_keep_ghost)]
use crate::ef_state::sp0;
use vstd::prelude::*;

verus! {

/// No variable from `n` on.
pub open spec fn below_n(ns: Seq<Node>, n: int) -> bool { forall|i: int| 0 <= i < ns.len() ==> (#[trigger] ns[i] matches Node::Var(k) ==> k < n) }

pub fn below_x(a: &Arena, n: usize) -> (r: bool)
    ensures r ==> below_n(a.ns@, n as int),
{
    let mut i: usize = 0;
    while i < a.ns.len()
        invariant i <= a.ns@.len(), forall|j: int| 0 <= j < i ==> (#[trigger] a.ns@[j] matches Node::Var(k) ==> k < n),
        decreases a.ns@.len() - i,
    {
        if let Node::Var(k) = a.ns[i] { if k >= n { return false; } }
        i += 1;
    }
    true
}

/// More variables change nothing.
pub proof fn lemma_more_vars(ns: Seq<Node>, q: Rho, q2: Rho, i: usize)
    requires plain(ns), below_n(ns, q.vars.len() as int), q.vars.len() <= q2.vars.len(), forall|k: int| 0 <= k < q.vars.len() ==> q2.vars[k] == q.vars[k],
    ensures val(ns, q, i) == val(ns, q2, i),
    decreases i,
{
    if i < ns.len() {
        match ns[i as int] {
            Node::Bin(_, x, y) => { if x < i && y < i { lemma_more_vars(ns, q, q2, x); lemma_more_vars(ns, q, q2, y); } },
            Node::Low(_, x) => { if x < i { lemma_more_vars(ns, q, q2, x); } },
            _ => {},
        }
    }
}

/// `ids[k]` is variable `k`, for `n` variables.
pub open spec fn all_vars(ns: Seq<Node>, ids: Seq<usize>, n: nat) -> bool { n <= usize::MAX && ids.len() == n && forall|k: int| 0 <= k < n ==> (#[trigger] ids[k]) < ns.len() && ns[ids[k] as int] == Node::Var(k as usize) }

/// The variable's node, if the arena has one.
fn var_at(ns: &Vec<Node>, k: usize) -> (r: Option<usize>)
    ensures r matches Some(i) ==> i < ns@.len() && ns@[i as int] == Node::Var(k),
{
    let mut i: usize = 0;
    while i < ns.len()
        invariant i <= ns@.len(),
        decreases ns@.len() - i,
    {
        if let Node::Var(v) = ns[i] { if v == k { return Some(i); } }
        i += 1;
    }
    None
}

/// The nodes of `b`, and a node for each of `n` variables: the one that `b` has, where it has one, because the comparisons of terms go by the node.
pub fn with_vars(b: &Arena, n: usize) -> (r: (Arena, Vec<usize>))
    requires b.wf(),
    ensures r.0.wf(), ext(*b, r.0), all_vars(r.0.ns@, r.1@, n as nat), plain(b.ns@) ==> plain(r.0.ns@),
{
    let mut ns: Vec<Node> = Vec::new();
    let mut i: usize = 0;
    while i < b.ns.len()
        invariant i <= b.ns@.len(), ns@ =~= b.ns@.take(i as int),
        decreases b.ns@.len() - i,
    {
        ns.push(b.ns[i]);
        i += 1;
    }
    let mut ids: Vec<usize> = Vec::new();
    let mut k: usize = 0;
    let ghost l = b.ns@.len();
    proof { assert(ns@ =~= b.ns@); assert(b.ns@.len() <= usize::MAX); }
    while k < n
        invariant
            k <= n, l == b.ns@.len(), l <= ns@.len(), ns@.take(l as int) =~= b.ns@, all_vars(ns@, ids@, k as nat), b.wf(),
            forall|j: int| l <= j < ns@.len() ==> (#[trigger] ns@[j]) is Var,
        decreases n - k,
    {
        let ghost n0 = ns@;
        match var_at(&ns, k) { Some(i) => { ids.push(i); }, None => { ids.push(ns.len()); ns.push(Node::Var(k)); } }
        proof { assert(ns@.take(l as int) =~= n0.take(l as int)); }
        k += 1;
    }
    let a = Arena { ns };
    proof {
        assert forall|j: int| 0 <= j < l implies b.ns@[j] == #[trigger] a.ns@[j] by { assert(a.ns@.take(l as int)[j] == b.ns@[j]); }
        assert forall|j: int| 0 <= j < a.ns@.len() implies node_ok(#[trigger] a.ns@[j], j) by { if j < l { assert(node_ok(b.ns@[j], j)); } }
        if plain(b.ns@) { assert forall|j: int| 0 <= j < a.ns@.len() implies !((#[trigger] a.ns@[j]) is Load) && !(a.ns@[j] is Can) by { if j < l { assert(!(b.ns@[j] is Load)); } } }
    }
    (a, ids)
}

/// The variables' nodes have the variables' values.
proof fn lemma_all_vars(ns: Seq<Node>, ids: Seq<usize>, q: Rho)
    requires all_vars(ns, ids, q.vars.len()),
    ensures valn(ns, q, ids) == q.vars, ids_in(ns, ids),
{
    assert forall|k: int| 0 <= k < ids.len() implies val(ns, q, #[trigger] ids[k]) == q.vars[k] by {}
    assert(valn(ns, q, ids) =~= q.vars);
}

/// The numbers.
pub fn shapes_x(u: &Fun, c0: &Stop, c1: &Stop, k: u64, need: u64) -> (r: bool)
    ensures r ==> shapes(*u, *c0, *c1, k, need) && c0.nv <= 0xffff,
{
    if c1.f != c0.f || c0.nv > 0xffff || c1.nv != c0.nv + 9 || !plain_x(&c0.a) || !plain_x(&c1.a) || !fun_ok_x(u) || !holes_same_x(&c0.m.hs, &u.hs) || !holes_same_x(&c1.m.hs, &u.hs) { return false; }
    if c0.st.log.len() != 0 || c0.m.g.len() != 16 || c1.m.g.len() != 16 || !is_free(&c1.m.fl) || c1.m.x.len() != 0 { return false; }
    if c0.m.pc == OUT || (if c1.m.pc == OUT { k != 0 } else { k < 8 }) || k > u.g.stk || need > u.need || k > u.need - need { return false; }
    let mut j: usize = 0;
    while j < u.hs.len()
        invariant j <= u.hs@.len(), forall|i: int| 0 <= i < j ==> (#[trigger] u.hs@[i]).off + 8 <= k,
        decreases u.hs@.len() - j,
    {
        if k < 8 || u.hs[j].off > k - 8 { return false; }
        j += 1;
    }
    let mut j: usize = 0;
    while j < c1.m.stk.len()
        invariant j <= c1.m.stk@.len(), forall|i: int| 0 <= i < j ==> n_ok((#[trigger] c1.m.stk@[i]).n) && inside(*u, k, c1.m.stk@[i].off, c1.m.stk@[i].n as u64),
        decreases c1.m.stk@.len() - j,
    {
        let s = &c1.m.stk[j];
        if !(s.n == 1 || s.n == 2 || s.n == 4 || s.n == 8) || !inside_x(u, k, s.off, s.n as u64) { return false; }
        j += 1;
    }
    true
}

/// What the comparisons of the terms give: `a0` has the first cut's nodes and the variables' `ids`.
#[verifier::opaque]
pub open spec fn turned_in(c0: Stop, c1: Stop, k: u64, a0: Arena, ids: Seq<usize>, fs: Seq<Fact>) -> bool {
    &&& ext(c0.a, a0) && all_vars(a0.ns@, ids, (V_CUT + c0.nv + 9) as nat)
    &&& forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs) ==> facts_ok(c1.a.ns@, sq(a0.ns@, q, ids), c1.facts@)
    &&& forall|q: Rho| #[trigger] val(a0.ns@, q, c0.m.g@[4]) == wrap(val(a0.ns@, q, ids[V_RSP as int]) + (0x1_0000_0000_0000_0000 - k))
    &&& forall|q: Rho| #[trigger] val(c1.a.ns@, sq(a0.ns@, q, ids), c1.m.g@[4]) == wrap(val(a0.ns@, q, c0.m.g@[4]) + 8)
    &&& forall|r: int| 0 <= r < 16 && r != 4 ==> #[trigger] reg_back(c0, c1, a0, ids, fs, r)
    &&& forall|i: int| 0 <= i < c1.m.stk@.len() ==> slot_back(c1.a.ns@, ids, a0.ns@, fs, #[trigger] c1.m.stk@[i], c0.m.stk@)
    &&& forall|i: int| 0 <= i < c1.cans@.len() ==> crate::ef_cans::rd_back(c1.a.ns@, ids, a0.ns@, fs, #[trigger] c1.cans@[i], c0.cans@)
    &&& k > 0 ==> exists|j: int| 0 <= j < c0.m.stk@.len() && (#[trigger] c0.m.stk@[j]).off == k && c0.m.stk@[j].n == 8 && forall|q: Rho| #[trigger] val(a0.ns@, q, c0.m.stk@[j].t) == wrap(val(a0.ns@, q, ids[V_BASE as int]) + c1.m.pc)
    &&& forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs) ==> st_same(c1.a.ns@, sq(a0.ns@, q, ids), c1.st, a0.ns@, q, c0.st, same_ids(c0.st.obs@.len()))
}

pub open spec fn slot_back(cs: Seq<Node>, ids: Seq<usize>, ns: Seq<Node>, fs: Seq<Fact>, k: Slot, stk: Seq<Slot>) -> bool { exists|j: int| #[trigger] slot_as(cs, ids, ns, fs, k, stk, j) }

/// Register `r` after the return: as it was, or a new variable.
pub open spec fn reg_back(c0: Stop, c1: Stop, a0: Arena, ids: Seq<usize>, fs: Seq<Fact>, r: int) -> bool {
    term_is(c1.a.ns@, c1.m.g@[r], ids, a0.ns@, fs, if saved(r) { c0.m.g@[r] } else { ids[V_CUT + c0.nv + spilt(r)] })
}

fn regs_back(c0: &Stop, c1: &Stop, ids: &Vec<usize>, Ghost(a0): Ghost<Arena>, a: &mut Arena, fs: &Vec<Fact>) -> (r: bool)
    requires c0.nv <= 0xffff, jn_ok(c1.a, ids@, a0, *old(a), fs@), ids@.len() == V_CUT + c0.nv + 9, c0.m.g@.len() == 16, c1.m.g@.len() == 16, forall|i: int| 0 <= i < 16 ==> #[trigger] c0.m.g@[i] < a0.ns@.len(),
    ensures jn_ok(c1.a, ids@, a0, *final(a), fs@), r ==> forall|r: int| 0 <= r < 16 && r != 4 ==> #[trigger] reg_back(*c0, *c1, a0, ids@, fs@, r),
{
    let mut r: usize = 0;
    while r < 16
        invariant
            r <= 16, c0.nv <= 0xffff, jn_ok(c1.a, ids@, a0, *a, fs@), ids@.len() == V_CUT + c0.nv + 9, c0.m.g@.len() == 16, c1.m.g@.len() == 16, forall|i: int| 0 <= i < 16 ==> #[trigger] c0.m.g@[i] < a0.ns@.len(),
            forall|i: int| 0 <= i < r && i != 4 ==> #[trigger] reg_back(*c0, *c1, a0, ids@, fs@, i),
        decreases 16 - r,
    {
        if r != 4 {
            let x = if r == 3 || r == 5 || r >= 12 { c0.m.g[r] } else { ids[V_CUT + c0.nv + if r <= 2 { r } else { r - 3 }] };
            if !term_same(&c1.a, c1.m.g[r], ids, Ghost(a0), a, fs, x) { return false; }
            proof { assert(reg_back(*c0, *c1, a0, ids@, fs@, r as int)); }
        }
        r += 1;
    }
    true
}

fn slots_back(c0: &Stop, c1: &Stop, ids: &Vec<usize>, Ghost(a0): Ghost<Arena>, a: &mut Arena, fs: &Vec<Fact>) -> (r: bool)
    requires jn_ok(c1.a, ids@, a0, *old(a), fs@), forall|j: int| 0 <= j < c0.m.stk@.len() ==> (#[trigger] c0.m.stk@[j]).t < a0.ns@.len(),
    ensures
        jn_ok(c1.a, ids@, a0, *final(a), fs@),
        r ==> forall|i: int| 0 <= i < c1.m.stk@.len() ==> slot_back(c1.a.ns@, ids@, a0.ns@, fs@, #[trigger] c1.m.stk@[i], c0.m.stk@),
{
    let mut i: usize = 0;
    while i < c1.m.stk.len()
        invariant
            i <= c1.m.stk@.len(), jn_ok(c1.a, ids@, a0, *a, fs@), forall|j: int| 0 <= j < c0.m.stk@.len() ==> (#[trigger] c0.m.stk@[j]).t < a0.ns@.len(),
            forall|l: int| 0 <= l < i ==> slot_back(c1.a.ns@, ids@, a0.ns@, fs@, #[trigger] c1.m.stk@[l], c0.m.stk@),
        decreases c1.m.stk@.len() - i,
    {
        match slot_same_x(&c1.a, ids, Ghost(a0), a, fs, &c1.m.stk[i], &c0.m.stk) {
            Some(j) => { proof { assert(slot_as(c1.a.ns@, ids@, a0.ns@, fs@, c1.m.stk@[i as int], c0.m.stk@, j as int)); } },
            None => return false,
        }
        i += 1;
    }
    true
}

/// The slot with the return address: `base` plus the second cut's address.
fn ret_back(c0: &Stop, k: u64, pc: u64, a0: &Arena, base: usize) -> (r: bool)
    requires a0.wf(), a0.has(base), forall|j: int| 0 <= j < c0.m.stk@.len() ==> (#[trigger] c0.m.stk@[j]).t < a0.ns@.len(),
    ensures r ==> exists|j: int| 0 <= j < c0.m.stk@.len() && (#[trigger] c0.m.stk@[j]).off == k && c0.m.stk@[j].n == 8 && forall|q: Rho| #[trigger] val(a0.ns@, q, c0.m.stk@[j].t) == wrap(val(a0.ns@, q, base) + pc),
{
    let mut j: usize = 0;
    while j < c0.m.stk.len()
        invariant j <= c0.m.stk@.len(), a0.wf(), a0.has(base), forall|j: int| 0 <= j < c0.m.stk@.len() ==> (#[trigger] c0.m.stk@[j]).t < a0.ns@.len(),
        decreases c0.m.stk@.len() - j,
    {
        let s = &c0.m.stk[j];
        if s.off == k && s.n == 8 {
            if let Some(c) = x_off(a0, s.t, base) { if c == pc { return true; } }
        }
        j += 1;
    }
    false
}

fn count_x(n: usize) -> (r: Vec<usize>)
    ensures r@ == same_ids(n as nat),
{
    let mut r: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant i <= n, r@.len() == i, forall|j: int| 0 <= j < i ==> #[trigger] r@[j] == j as usize,
        decreases n - i,
    { r.push(i); i += 1; }
    proof { assert(r@ =~= same_ids(n as nat)); }
    r
}

/// **The routine at `c0` returns to `c1`.** `stk`: the bound of the frame that `ms_in` speaks of.
pub fn comes_back_x(Ghost(t): Ghost<Tab>, u: &Fun, c0: &Stop, c1: &Stop, k: u64, need: u64, Ghost(stk): Ghost<u64>) -> (r: bool)
    requires c0.f < t.funs.len(), t.funs[c0.f as int] == *u, c0.a.wf(), c1.a.wf(), facts_in(c0.a.ns@, c0.facts@), ms_in(c0.a.ns@, stk, c0.m), st_in(c0.a.ns@, c0.st), crate::ef_cans::rds_in(c0.a.ns@, c0.cans@),
    ensures r ==> comes_back(t, *c0, *c1, k, need),
{
    if !shapes_x(u, c0, c1, k, need) || !below_x(&c0.a, V_CUT + c0.nv) { return false; }
    let (mut a0, ids) = with_vars(&c0.a, V_CUT + c0.nv + 9);
    let ghost a00 = a0;
    proof { crate::tv_cut::lemma_facts_ext(c0.a, a0, c0.facts@); lemma_in_ext(c0.a, a0, stk, c0.m, c0.st); }
    let fs = if crate::ef_olds::has_held_x(&c1.cans) { crate::ef_apart::apart_facts(&mut a0, &c0.facts, &c0.cans, ids[V_CUT + c0.nv], c0.m.g[7]) } else { crate::tv_seg::facts_clone(&c0.facts) };
    proof {
        if !has_held(c1.cans@) { crate::tv_mt::lemma_ext_refl(a0); }
        lemma_ext_trans(c0.a, a00, a0);
        assert(all_vars(a0.ns@, ids@, (V_CUT + c0.nv + 9) as nat)) by { assert forall|k: int| 0 <= k < ids@.len() implies (#[trigger] ids@[k]) < a0.ns@.len() && a0.ns@[ids@[k] as int] == Node::Var(k as usize) by { assert(ids@[k] < a00.ns@.len()); assert(a0.ns@[ids@[k] as int] == a00.ns@[ids@[k] as int]); } }
        assert(fs_ok(*c0, *c1, a0, ids@, fs@)) by { reveal(fs_ok); }
    }
    let (mut a, _) = with_vars(&a0, 0);
    proof {
        crate::tv_cut::lemma_facts_ext(c0.a, a0, c0.facts@);
        lemma_in_ext(c0.a, a0, stk, c0.m, c0.st);
        assert forall|i: int| 0 <= i < ids@.len() implies #[trigger] ids@[i] < a0.ns@.len() by {}
    }
    match x_off(&a0, c0.m.g[4], ids[V_RSP]) { Some(c) => if c != 0u64.wrapping_sub(k) { return false; }, None => return false }
    if k > 0 && !ret_back(c0, k, c1.m.pc, &a0, ids[V_BASE]) { return false; }
    if !term_off_x(&c1.a, c1.m.g[4], &ids, Ghost(a0), &mut a, Ghost(fs@), c0.m.g[4], 8) || !regs_back(c0, c1, &ids, Ghost(a0), &mut a, &fs) || !slots_back(c0, c1, &ids, Ghost(a0), &mut a, &fs) { return false; }
    let ps = count_x(c0.st.obs.len());
    if !mir_same(&c1.a, &c1.st, &ids, Ghost(a0), &mut a, &fs, &c0.st, &ps) || !facts_join(&c1.a, &c1.facts, &ids, Ghost(a0), &mut a, &fs) { return false; }
    if !crate::ef_cans::rds_back(&c1.a, &c1.cans, &c0.cans, &ids, Ghost(a0), &mut a, &fs) { return false; }
    proof { crate::tv_mem::lemma_lmem_ext(c0.a, a0, rho0(), c0.m.log@); }
    if !crate::ef_area::log_same(u, &c1.a, &c1.m.log, &ids, ids[V_GPR + 7], Ghost(a0), &mut a, &fs, &c0.m) { return false; }
    proof {
        assert(turned_in(*c0, *c1, k, a0, ids@, fs@)) by { reveal(turned_in); }
        lemma_comes_back(t, *c0, *c1, k, need, a0, ids@, fs@, stk);
    }
    true
}

/// What is in an arena is in a larger one.
proof fn lemma_in_ext(a: Arena, b: Arena, stk: u64, m: MS, st: SSt)
    requires ext(a, b), ms_in(a.ns@, stk, m), st_in(a.ns@, st),
    ensures st_in(b.ns@, st), forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < b.ns@.len(), forall|j: int| 0 <= j < m.stk@.len() ==> (#[trigger] m.stk@[j]).t < b.ns@.len(),
{
    crate::ef_seg::lemma_st_ext(a, b, arbitrary(), arbitrary(), st, arbitrary());
}

/// The comparisons, at a valuation of the first cut and the nine words.
proof fn lemma_comes_back(t: Tab, c0: Stop, c1: Stop, k: u64, need: u64, a0: Arena, ids: Seq<usize>, fs: Seq<Fact>, stk: u64)
    requires
        fs_ok(c0, c1, a0, ids, fs), c0.m.g@[7] < c0.a.ns@.len(),
        ms_in(c0.a.ns@, stk, c0.m), st_in(c0.a.ns@, c0.st), turned_in(c0, c1, k, a0, ids, fs), c0.f < t.funs.len(), shapes(t.funs[c0.f as int], c0, c1, k, need), below_n(c0.a.ns@, V_CUT + c0.nv), facts_in(c0.a.ns@, c0.facts@), crate::ef_cans::rds_in(c0.a.ns@, c0.cans@),
        crate::ef_area::log_is(t.funs[c0.f as int], c1.a.ns@, c1.m.log@, ids, a0.ns@, fs, ids[V_GPR + 7], c0.m),
    ensures comes_back(t, c0, c1, k, need),
{
    let u = t.funs[c0.f as int];
    assert forall|q: Rho, ws: Seq<u64>| q.vars.len() == V_CUT + c0.nv && ws.len() == 9 && crate::ef_logs::lit(q, None) && (has_held(c1.cans@) ==> set_apart(c0, q, ws[0])) && #[trigger] facts_ok(c0.a.ns@, q, c0.facts@) implies turns(u, c0, c1, k, q, #[trigger] q_after(q, ws)) by {
        lemma_log_at(u, c0, c1, k, a0, ids, fs, q, ws, stk);
        lemma_turned(u, c0, c1, k, need, a0, ids, fs, q, ws, stk);
    }
    reveal(comes_back);
}

/// A term of the first cut has its value in the larger arena under the larger valuation.
proof fn lemma_over(c0: Stop, a0: Arena, q: Rho, ws: Seq<u64>)
    requires ext(c0.a, a0), plain(c0.a.ns@), below_n(c0.a.ns@, q.vars.len() as int),
    ensures forall|i: usize| i < c0.a.ns@.len() ==> #[trigger] val(c0.a.ns@, q, i) == val(a0.ns@, q_after(q, ws), i),
{
    assert forall|i: usize| i < c0.a.ns@.len() implies #[trigger] val(c0.a.ns@, q, i) == val(a0.ns@, q_after(q, ws), i) by {
        lemma_more_vars(c0.a.ns@, q, q_after(q, ws), i);
        lemma_ext_val(c0.a, a0, q_after(q, ws), i);
    }
}

/// Every term of the first cut has one value in both.
pub open spec fn as_one(n: Seq<Node>, q: Rho, m: Seq<Node>, q2: Rho) -> bool { sp0(q) == sp0(q2) && forall|i: usize| i < n.len() ==> #[trigger] val(n, q, i) == val(m, q2, i) }

proof fn lemma_cks_as(cs: Seq<Node>, q1: Rho, c: Seq<Ck>, n: Seq<Node>, q: Rho, m: Seq<Node>, k: Seq<Ck>, ps: Seq<usize>)
    requires as_one(n, q, m, q1), crate::ef_val::cks_in(n, k), cks_same(cs, q1, c, m, q1, k, ps),
    ensures cks_same(cs, q1, c, n, q, k, ps),
{
    if crate::ef_cut::unsaid(c, k) { return; }
    assert forall|i: int| 0 <= i < c.len() implies ck_same(cs, q1, #[trigger] c[i], n, q, k[i], ps) by { assert(crate::ef_val::ck_in(n, k[i])); assert(ck_same(cs, q1, c[i], m, q1, k[i], ps)); }
}

proof fn lemma_fr_as(cs: Seq<Node>, q1: Rho, c: SFr, n: Seq<Node>, q: Rho, m: Seq<Node>, k: SFr, ps: Seq<usize>)
    requires as_one(n, q, m, q1), crate::ef_state::fr_in(n, k), fr_same(cs, q1, c, m, q1, k, ps),
    ensures fr_same(cs, q1, c, n, q, k, ps),
{
    assert forall|i: int| 0 <= i < c.locs@.len() implies lk_same(cs, q1, #[trigger] c.locs@[i], n, q, k.locs@[i], ps) by { assert(lk_same(cs, q1, c.locs@[i], m, q1, k.locs@[i], ps)); }
}

proof fn lemma_st_as(cs: Seq<Node>, q1: Rho, c: SSt, n: Seq<Node>, q: Rho, m: Seq<Node>, k: SSt, ps: Seq<usize>)
    requires as_one(n, q, m, q1), st_in(n, k), st_same(cs, q1, c, m, q1, k, ps),
    ensures st_same(cs, q1, c, n, q, k, ps),
{
    assert forall|i: int| 0 <= i < c.frs@.len() implies fr_same(cs, q1, #[trigger] c.frs@[i], n, q, k.frs@[i], ps) by { lemma_fr_as(cs, q1, c.frs@[i], n, q, m, k.frs@[i], ps); }
    assert forall|i: int| 0 <= i < c.obs@.len() implies ob_same(cs, q1, #[trigger] c.obs@[i], n, q, k.obs@[ps[i] as int], ps) by {
        let j = ps[i] as int;
        assert(ob_same(cs, q1, c.obs@[i], m, q1, k.obs@[j], ps));
        if c.obs@[i].live { lemma_cks_as(cs, q1, c.obs@[i].cs@, n, q, m, k.obs@[j].cs@, ps); }
    }
}

/// The larger valuation gives the first cut's terms their values, and the variables' nodes theirs.
pub open spec fn over_at(c0: Stop, a0: Arena, ids: Seq<usize>, fs: Seq<Fact>, q: Rho, q1: Rho) -> bool {
    as_one(c0.a.ns@, q, a0.ns@, q1) && sq(a0.ns@, q1, ids) == q1 && facts_ok(a0.ns@, q1, fs) && all_vars(a0.ns@, ids, q1.vars.len())
}

/// The facts `fs` hold where the first cut's do and, if the second says that places are held, the block got is off those of the first.
#[verifier::opaque]
pub open spec fn fs_ok(c0: Stop, c1: Stop, a0: Arena, ids: Seq<usize>, fs: Seq<Fact>) -> bool {
    forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, c0.facts@) && (has_held(c1.cans@) ==> crate::ef_apart::off_all(a0.ns@, q, c0.cans@, ids[V_CUT + c0.nv], c0.m.g@[7])) ==> facts_ok(a0.ns@, q, fs)
}

proof fn lemma_fs_at(c0: Stop, c1: Stop, a0: Arena, ids: Seq<usize>, fs: Seq<Fact>, q: Rho, ws: Seq<u64>, q1: Rho)
    requires
        fs_ok(c0, c1, a0, ids, fs), as_one(c0.a.ns@, q, a0.ns@, q1), facts_in(c0.a.ns@, c0.facts@), facts_ok(c0.a.ns@, q, c0.facts@), rds_in(c0.a.ns@, c0.cans@), c0.m.g@[7] < c0.a.ns@.len(),
        has_held(c1.cans@) ==> set_apart(c0, q, ws[0]), all_vars(a0.ns@, ids, (V_CUT + c0.nv + 9) as nat), q1.vars == q.vars + ws, q.vars.len() == V_CUT + c0.nv, ws.len() == 9,
    ensures facts_ok(a0.ns@, q1, fs),
{
    assert(facts_ok(a0.ns@, q1, c0.facts@)) by { assert forall|k: int| 0 <= k < c0.facts@.len() implies val(a0.ns@, q1, (#[trigger] c0.facts@[k]).t) == c0.facts@[k].v by { assert(val(c0.a.ns@, q, c0.facts@[k].t) == c0.facts@[k].v); } }
    if has_held(c1.cans@) {
        let r = ids[V_CUT + c0.nv];
        assert(val(a0.ns@, q1, r) == ws[0]) by { lemma_var_val(a0.ns@, ids, q1, V_CUT + c0.nv); }
        assert(crate::ef_apart::off_all(a0.ns@, q1, c0.cans@, r, c0.m.g@[7])) by {
            if ws[0] != 0 {
                assert forall|i: int| 0 <= i < c0.cans@.len() implies clear_of(val(a0.ns@, q1, (#[trigger] c0.cans@[i]).t), c0.cans@[i].h, val(a0.ns@, q1, r), val(a0.ns@, q1, c0.m.g@[7])) by {
                    assert(clear_of(val(c0.a.ns@, q, c0.cans@[i].t), c0.cans@[i].h, ws[0], val(c0.a.ns@, q, c0.m.g@[7])));
                    assert(crate::ef_cans::rd_in(c0.a.ns@.len(), c0.cans@[i]));
                }
            }
        }
    }
    reveal(fs_ok);
}

proof fn lemma_over_at(c0: Stop, c1: Stop, a0: Arena, ids: Seq<usize>, fs: Seq<Fact>, q: Rho, ws: Seq<u64>)
    requires
        ext(c0.a, a0), all_vars(a0.ns@, ids, (V_CUT + c0.nv + 9) as nat), plain(c0.a.ns@), below_n(c0.a.ns@, V_CUT + c0.nv), facts_in(c0.a.ns@, c0.facts@), q.vars.len() == V_CUT + c0.nv, ws.len() == 9,
        facts_ok(c0.a.ns@, q, c0.facts@), fs_ok(c0, c1, a0, ids, fs), rds_in(c0.a.ns@, c0.cans@), c0.m.g@[7] < c0.a.ns@.len(), has_held(c1.cans@) ==> set_apart(c0, q, ws[0]),
    ensures over_at(c0, a0, ids, fs, q, q_after(q, ws)),
{
    lemma_over(c0, a0, q, ws);
    lemma_all_vars(a0.ns@, ids, q_after(q, ws));
    lemma_fs_at(c0, c1, a0, ids, fs, q, ws, q_after(q, ws));
}

proof fn lemma_mir_at(c0: Stop, c1: Stop, k: u64, a0: Arena, ids: Seq<usize>, fs: Seq<Fact>, q: Rho, q1: Rho)
    requires turned_in(c0, c1, k, a0, ids, fs), over_at(c0, a0, ids, fs, q, q1), st_in(c0.a.ns@, c0.st),
    ensures facts_ok(c1.a.ns@, q1, c1.facts@), st_same(c1.a.ns@, q1, c1.st, c0.a.ns@, q, c0.st, same_ids(c0.st.obs@.len())),
{
    assert(facts_ok(c1.a.ns@, q1, c1.facts@) && st_same(c1.a.ns@, q1, c1.st, a0.ns@, q1, c0.st, same_ids(c0.st.obs@.len()))) by { reveal(turned_in); }
    lemma_st_as(c1.a.ns@, q1, c1.st, c0.a.ns@, q, a0.ns@, c0.st, same_ids(c0.st.obs@.len()));
}

proof fn lemma_var_val(ns: Seq<Node>, ids: Seq<usize>, q: Rho, k: int)
    requires all_vars(ns, ids, q.vars.len()), 0 <= k < q.vars.len(),
    ensures val(ns, q, ids[k]) == q.vars[k],
{
    assert(ns[ids[k] as int] == Node::Var(k as usize));
}

proof fn lemma_regs_at(c0: Stop, c1: Stop, k: u64, a0: Arena, ids: Seq<usize>, fs: Seq<Fact>, q: Rho, q1: Rho, r: int)
    requires turned_in(c0, c1, k, a0, ids, fs), over_at(c0, a0, ids, fs, q, q1), q1.vars.len() == V_CUT + c0.nv + 9, 0 <= r < 16, r != 4, c0.m.g@[r] < c0.a.ns@.len(),
    ensures val(c1.a.ns@, q1, c1.m.g@[r]) == if saved(r) { val(c0.a.ns@, q, c0.m.g@[r]) } else { q1.vars[V_CUT + c0.nv + spilt(r)] },
{
    assert(reg_back(c0, c1, a0, ids, fs, r)) by { reveal(turned_in); }
    if !saved(r) { lemma_var_val(a0.ns@, ids, q1, V_CUT + c0.nv + spilt(r)); }
}

proof fn lemma_sp_at(c0: Stop, c1: Stop, k: u64, a0: Arena, ids: Seq<usize>, fs: Seq<Fact>, q: Rho, q1: Rho)
    requires turned_in(c0, c1, k, a0, ids, fs), over_at(c0, a0, ids, fs, q, q1), q1.vars.len() >= V_CUT, c0.m.g@[4] < c0.a.ns@.len(),
    ensures val(c0.a.ns@, q, c0.m.g@[4]) == wrap(q1.vars[V_RSP as int] - k), val(c1.a.ns@, q1, c1.m.g@[4]) == wrap(q1.vars[V_RSP as int] - k + 8),
{
    lemma_var_val(a0.ns@, ids, q1, V_RSP as int);
    let (x, y) = (val(a0.ns@, q1, c0.m.g@[4]), val(c1.a.ns@, sq(a0.ns@, q1, ids), c1.m.g@[4]));
    lemma_turned_sp(c0, c1, k, a0, ids, fs, q1);
    lemma_sp_nums(q1.vars[V_RSP as int], k);
}

proof fn lemma_sp_nums(r: u64, k: u64)
    ensures wrap(r + (0x1_0000_0000_0000_0000 - k)) == wrap(r - k), wrap(wrap(r - k) + 8) == wrap(r - k + 8),
{
    let m = 0x1_0000_0000_0000_0000int;
    vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(r - k, m);
    vstd::arithmetic::div_mod::lemma_mod_bound(r - k, m);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(r - k, 8, m);
}

proof fn lemma_turned_sp(c0: Stop, c1: Stop, k: u64, a0: Arena, ids: Seq<usize>, fs: Seq<Fact>, q1: Rho)
    requires turned_in(c0, c1, k, a0, ids, fs), facts_ok(a0.ns@, q1, fs),
    ensures ({
        let (x, y) = (val(a0.ns@, q1, c0.m.g@[4]), val(c1.a.ns@, sq(a0.ns@, q1, ids), c1.m.g@[4]));
        x == wrap(val(a0.ns@, q1, ids[V_RSP as int]) + (0x1_0000_0000_0000_0000 - k)) && y == wrap(x + 8)
    }),
{
    reveal(turned_in);
}

proof fn lemma_slots_at(c0: Stop, c1: Stop, k: u64, a0: Arena, ids: Seq<usize>, fs: Seq<Fact>, q: Rho, q1: Rho, i: int, stk: u64)
    requires turned_in(c0, c1, k, a0, ids, fs), over_at(c0, a0, ids, fs, q, q1), 0 <= i < c1.m.stk@.len(), ms_in(c0.a.ns@, stk, c0.m),
    ensures slot_same(c1.a.ns@, q1, c1.m.stk@[i], c0.a.ns@, q, c0.m.stk@),
{
    assert(slot_back(c1.a.ns@, ids, a0.ns@, fs, c1.m.stk@[i], c0.m.stk@)) by { reveal(turned_in); }
    let j = choose|j: int| #[trigger] slot_as(c1.a.ns@, ids, a0.ns@, fs, c1.m.stk@[i], c0.m.stk@, j);
    assert(slot_in(c0.a.ns@, stk, c0.m.stk@[j]));
}

proof fn lemma_can_at(c0: Stop, c1: Stop, k: u64, a0: Arena, ids: Seq<usize>, fs: Seq<Fact>, q: Rho, q1: Rho, i: int)
    requires turned_in(c0, c1, k, a0, ids, fs), over_at(c0, a0, ids, fs, q, q1), 0 <= i < c1.cans@.len(), crate::ef_cans::rds_in(c0.a.ns@, c0.cans@),
    ensures crate::ef_cans::rd_from(c1.a.ns@, q1, c1.cans@[i], c0.a.ns@, q, c0.cans@),
{
    let e = c1.cans@[i];
    assert(crate::ef_cans::rd_back(c1.a.ns@, ids, a0.ns@, fs, e, c0.cans@)) by { reveal(turned_in); }
    let j = choose|j: int| #[trigger] crate::ef_cans::rd_at(c1.a.ns@, ids, a0.ns@, fs, e, c0.cans@, j);
    assert(c0.cans@[j].t < c0.a.ns@.len());
    assert(crate::ef_cans::rd_as(c1.a.ns@, q1, e, c0.a.ns@, q, c0.cans@, j));
}

proof fn lemma_ret_at(c0: Stop, c1: Stop, k: u64, a0: Arena, ids: Seq<usize>, fs: Seq<Fact>, q: Rho, q1: Rho, stk: u64)
    requires turned_in(c0, c1, k, a0, ids, fs), over_at(c0, a0, ids, fs, q, q1), q1.vars.len() >= V_CUT, ms_in(c0.a.ns@, stk, c0.m), k > 0,
    ensures exists|j: int| 0 <= j < c0.m.stk@.len() && (#[trigger] c0.m.stk@[j]).off == k && c0.m.stk@[j].n == 8 && val(c0.a.ns@, q, c0.m.stk@[j].t) == wrap(q1.vars[V_BASE as int] + c1.m.pc),
{
    lemma_var_val(a0.ns@, ids, q1, V_BASE as int);
    assert(exists|j: int| 0 <= j < c0.m.stk@.len() && (#[trigger] c0.m.stk@[j]).off == k && c0.m.stk@[j].n == 8 && val(a0.ns@, q1, c0.m.stk@[j].t) == wrap(val(a0.ns@, q1, ids[V_BASE as int]) + c1.m.pc)) by { reveal(turned_in); }
    let j = choose|j: int| 0 <= j < c0.m.stk@.len() && (#[trigger] c0.m.stk@[j]).off == k && c0.m.stk@[j].n == 8 && val(a0.ns@, q1, c0.m.stk@[j].t) == wrap(val(a0.ns@, q1, ids[V_BASE as int]) + c1.m.pc);
    assert(slot_in(c0.a.ns@, stk, c0.m.stk@[j]));
}

/// The first cut's writes, over the larger valuation `q2`, which has `q`'s memory.
proof fn lemma_log_as(c0: Stop, a0: Arena, q: Rho, q2: Rho, log: Seq<Wr>)
    requires as_one(c0.a.ns@, q, a0.ns@, q2), log_in(c0.a.ns@, log), q2.mem == q.mem,
    ensures lmem(c0.a.ns@, q, log) == lmem(a0.ns@, q2, log),
    decreases log.len(),
{
    if log.len() > 0 {
        assert(crate::tv_mem::wr_in(c0.a.ns@, log[log.len() - 1]));
        assert forall|i: int| 0 <= i < log.drop_last().len() implies crate::tv_mem::wr_in(c0.a.ns@, #[trigger] log.drop_last()[i]) by { assert(crate::tv_mem::wr_in(c0.a.ns@, log[i])); }
        lemma_log_as(c0, a0, q, q2, log.drop_last());
    }
}

proof fn lemma_log_at(u: Fun, c0: Stop, c1: Stop, k: u64, a0: Arena, ids: Seq<usize>, fs: Seq<Fact>, q: Rho, ws: Seq<u64>, stk: u64)
    requires
        fs_ok(c0, c1, a0, ids, fs), c0.m.g@[7] < c0.a.ns@.len(), has_held(c1.cans@) ==> set_apart(c0, q, ws[0]), rds_in(c0.a.ns@, c0.cans@),
        turned_in(c0, c1, k, a0, ids, fs), plain(c0.a.ns@), below_n(c0.a.ns@, V_CUT + c0.nv), facts_in(c0.a.ns@, c0.facts@), ms_in(c0.a.ns@, stk, c0.m),
        q.vars.len() == V_CUT + c0.nv, ws.len() == 9, facts_ok(c0.a.ns@, q, c0.facts@), crate::ef_logs::lit(q, None),
        crate::ef_area::log_is(u, c1.a.ns@, c1.m.log@, ids, a0.ns@, fs, ids[V_GPR + 7], c0.m),
    ensures crate::ef_area::log_there(u, c1.a.ns@, q_after(q, ws), c1.m.log@, q.vars[V_GPR + 7], lmem(c0.a.ns@, q, c0.m.log@)),
{
    let (n0, n1, q1) = (c0.a.ns@, c1.a.ns@, q_after(q, ws));
    let q2 = Rho { vars: q1.vars, ..q };
    assert(ext(c0.a, a0) && all_vars(a0.ns@, ids, (V_CUT + c0.nv + 9) as nat)) by { reveal(turned_in); }
    assert forall|i: usize| i < n0.len() implies #[trigger] val(n0, q, i) == val(a0.ns@, q2, i) by { lemma_more_vars(n0, q, q2, i); lemma_ext_val(c0.a, a0, q2, i); }
    lemma_log_as(c0, a0, q, q2, c0.m.log@);
    lemma_all_vars(a0.ns@, ids, q2);
    assert(crate::ef_logs::lit(q2, None)) by {
        let (lay, s0) = choose|lay: crate::abi::Layout, s0: crate::state::MState| #[trigger] pin(q, lay, s0);
        assert forall|i: int| 0 <= i < 16 implies #[trigger] q2.vars[V_GPR + i] == s0.gpr[i] by { assert(q.vars[V_GPR + i] == s0.gpr[i]); }
        assert(pin(q2, lay, s0));
    }
    lemma_fs_at(c0, c1, a0, ids, fs, q, ws, q2);
    assert(ids[V_GPR + 7] < a0.ns@.len() && a0.ns@[ids[V_GPR + 7] as int] == Node::Var((V_GPR + 7) as usize));
    crate::ef_area::lemma_log_is(u, n1, c1.m.log@, ids, a0.ns@, fs, ids[V_GPR + 7], c0.m, q2);
    assert(sq(a0.ns@, q2, ids) == q1);
    assert(q2.vars[V_GPR + 7] == q.vars[V_GPR + 7]);
}

#[verifier::spinoff_prover]
proof fn lemma_turned(u: Fun, c0: Stop, c1: Stop, k: u64, need: u64, a0: Arena, ids: Seq<usize>, fs: Seq<Fact>, q: Rho, ws: Seq<u64>, stk: u64)
    requires
        fs_ok(c0, c1, a0, ids, fs), c0.m.g@[7] < c0.a.ns@.len(), has_held(c1.cans@) ==> set_apart(c0, q, ws[0]),
        turned_in(c0, c1, k, a0, ids, fs), shapes(u, c0, c1, k, need), below_n(c0.a.ns@, V_CUT + c0.nv), facts_in(c0.a.ns@, c0.facts@), ms_in(c0.a.ns@, stk, c0.m), st_in(c0.a.ns@, c0.st),
        q.vars.len() == V_CUT + c0.nv, ws.len() == 9, facts_ok(c0.a.ns@, q, c0.facts@), crate::ef_cans::rds_in(c0.a.ns@, c0.cans@),
        crate::ef_area::log_there(u, c1.a.ns@, q_after(q, ws), c1.m.log@, q.vars[V_GPR + 7], lmem(c0.a.ns@, q, c0.m.log@)),
    ensures turns(u, c0, c1, k, q, q_after(q, ws)),
{
    let q1 = q_after(q, ws);
    assert(ext(c0.a, a0) && all_vars(a0.ns@, ids, (V_CUT + c0.nv + 9) as nat)) by { reveal(turned_in); }
    lemma_over_at(c0, c1, a0, ids, fs, q, ws);
    lemma_mir_at(c0, c1, k, a0, ids, fs, q, q1);
    lemma_sp_at(c0, c1, k, a0, ids, fs, q, q1);
    if k > 0 { lemma_ret_at(c0, c1, k, a0, ids, fs, q, q1, stk); }
    assert forall|i: int| 0 <= i < c1.cans@.len() implies crate::ef_cans::rd_from(c1.a.ns@, q1, #[trigger] c1.cans@[i], c0.a.ns@, q, c0.cans@) by { lemma_can_at(c0, c1, k, a0, ids, fs, q, q1, i); }
    assert forall|r: int| 0 <= r < 16 && r != 4 implies val(c1.a.ns@, q1, #[trigger] c1.m.g@[r]) == if saved(r) { val(c0.a.ns@, q, c0.m.g@[r]) } else { q1.vars[V_CUT + c0.nv + spilt(r)] } by { lemma_regs_at(c0, c1, k, a0, ids, fs, q, q1, r); }
    assert forall|i: int| 0 <= i < c1.m.stk@.len() implies #[trigger] slot_same(c1.a.ns@, q1, c1.m.stk@[i], c0.a.ns@, q, c0.m.stk@) by { lemma_slots_at(c0, c1, k, a0, ids, fs, q, q1, i, stk); }
}

} // verus!
