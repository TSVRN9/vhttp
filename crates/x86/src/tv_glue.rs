//! Code that is not checked against MIR but walked by `tv_step` alone (docs/x86/runtime.md §6): every way from a symbolic state to one
//! of the given places, or to the return. The rows of the runtime's own calls (`rt_glue*`) are read off the states the ways end in.
use crate::abi::Layout;
use crate::decode::decode;
#[cfg(verus_keep_ghost)]
use crate::decode::dec;
use crate::isa::Instr;
#[cfg(verus_keep_ghost)]
use crate::mem_code::at15;
#[cfg(verus_keep_ghost)]
use crate::mem_run::*;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
#[cfg(verus_keep_ghost)]
use crate::step::step_instr;
use crate::tv_case::decide;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::{lemma_facts_ext, lemma_mrel_ext, lemma_ms_ext};
#[cfg(verus_keep_ghost)]
use crate::tv_leak::lemma_sls_ext;
use crate::tv_mx::*;
use crate::tv_step::*;
use crate::tv_step_opnd::resolve;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// The code: its bytes, from image offset `sym` on, the stack below `lay.rsp` it may write, the regions it may read, and the places it is
/// walked to. The run it is part of ends `up` bytes below `lay.rsp + 8`, or, for `up == 0`, there or at any place above: it may be that of a caller.
pub struct Gl { pub code: Vec<u8>, pub sym: u64, pub stk: u64, pub up: u64, pub gs: Vec<Rg>, pub stops: Vec<u64> }

/// A way through: what holds on it, the state at its end, its leaks, and whether it ends at the return.
pub struct Way { pub facts: Vec<Fact>, pub m: MS, pub ls: Vec<SL>, pub ret: bool }

pub open spec fn way_in(ns: Seq<Node>, stk: u64, w: Way) -> bool { facts_in(ns, w.facts@) && ms_in(ns, stk, w.m) && sls_in(ns, w.ls@) }

pub open spec fn ways_in(ns: Seq<Node>, stk: u64, ws: Seq<Way>) -> bool { forall|k: int| 0 <= k < ws.len() ==> way_in(ns, stk, #[trigger] ws[k]) }

/// `z` is a run through the code, in place in `s0`.
pub open spec fn put(g: Gl, q: Rho, z: Fix, lay: Layout, s0: MState) -> bool {
    &&& z.at == lay.base + g.sym && z.bs == g.code@ && z.ctx.fs == lay.fs
    &&& z.rsp0 + g.up == lay.rsp || (g.up == 0 && lay.rsp <= z.rsp0 && z.rsp0 + 8 <= u64::MAX)
    &&& code_in(z, s0.mem, s0.wr)
    &&& g.stk <= lay.stk && q.gs == g.gs@
}

/// `s2` is the end of `w`.
pub open spec fn came(g: Gl, ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, w: Way, s2: MState) -> bool {
    &&& facts_ok(ns, q, w.facts@) && mrel(ns, q, lay, s0, w.m, s2)
    &&& if w.ret { s2.rip == lay.ret && s2.gpr[4] == wrap(lay.rsp + 8) } else { at_pc(lay, w.m.pc, s2) && g.stops@.contains(w.m.pc) }
}

pub open spec fn ends(g: Gl, z: Fix, ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, w: Way, s1: MState, s2: MState, n: nat) -> bool {
    came(g, ns, q, lay, s0, w, s2) && goes(z, s1, s2, sl_vals(ns, q, w.ls@), n)
}

/// The run from `s1` takes one of the ways.
pub open spec fn lands(g: Gl, z: Fix, ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, ws: Seq<Way>, s1: MState) -> bool {
    exists|k: int, s2: MState, n: nat| 0 <= k < ws.len() && #[trigger] ends(g, z, ns, q, lay, s0, ws[k], s1, s2, n)
}

/// The run is in `s`, which `m` describes on a path with `facts`, `n` steps and the leaks `ls` after `s1`.
pub open spec fn here(g: Gl, z: Fix, ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, facts: Seq<Fact>, m: MS, ls: Seq<SL>, s1: MState, s: MState, n: nat) -> bool {
    put(g, q, z, lay, s0) && facts_ok(ns, q, facts) && msim(ns, q, lay, s0, m, s) && goes(z, s1, s, sl_vals(ns, q, ls), n)
}

/// **What the walk claims.**
#[verifier::opaque]
pub open spec fn walked(g: Gl, n0: Seq<Node>, facts: Seq<Fact>, m: MS, ls: Seq<SL>, n1: Seq<Node>, ws: Seq<Way>) -> bool {
    forall|q: Rho, z: Fix, lay: Layout, s0: MState, s1: MState, s: MState, n: nat| #[trigger] here(g, z, n0, q, lay, s0, facts, m, ls, s1, s, n)
        ==> lands(g, z, n1, q, lay, s0, ws, s1)
}

// ---- growing ----

proof fn lemma_way_ext(a: Arena, b: Arena, stk: u64, w: Way)
    requires ext(a, b), way_in(a.ns@, stk, w),
    ensures way_in(b.ns@, stk, w),
{
    lemma_facts_ext(a, b, w.facts@);
    lemma_ms_ext(a, b, stk, w.m);
    lemma_sls_ext(a, b, w.ls@);
}

pub proof fn lemma_ways_ext(a: Arena, b: Arena, stk: u64, ws: Seq<Way>)
    requires ext(a, b), ways_in(a.ns@, stk, ws),
    ensures ways_in(b.ns@, stk, ws),
{
    assert forall|k: int| 0 <= k < ws.len() implies way_in(b.ns@, stk, #[trigger] ws[k]) by { assert(way_in(a.ns@, stk, ws[k])); lemma_way_ext(a, b, stk, ws[k]); }
}

/// More ways, over a larger arena.
#[verifier::spinoff_prover]
proof fn lemma_more(g: Gl, n0: Seq<Node>, facts: Seq<Fact>, m: MS, ls: Seq<SL>, a: Arena, b: Arena, ws: Seq<Way>, w2: Seq<Way>)
    requires ext(a, b), ways_in(a.ns@, g.stk, ws), walked(g, n0, facts, m, ls, a.ns@, ws), ws.len() <= w2.len(), w2.take(ws.len() as int) == ws,
    ensures walked(g, n0, facts, m, ls, b.ns@, w2),
{
    hide(mrel);
    hide(here);
    reveal(walked);
    assert forall|q: Rho, z: Fix, lay: Layout, s0: MState, s1: MState, s: MState, n: nat| #[trigger] here(g, z, n0, q, lay, s0, facts, m, ls, s1, s, n)
        implies lands(g, z, b.ns@, q, lay, s0, w2, s1) by {
        let (k, s2, n2) = choose|k: int, s2: MState, n2: nat| 0 <= k < ws.len() && #[trigger] ends(g, z, a.ns@, q, lay, s0, ws[k], s1, s2, n2);
        let w = ws[k];
        assert(w2.take(ws.len() as int)[k] == w2[k]);
        assert(way_in(a.ns@, g.stk, w));
        lemma_facts_ext(a, b, w.facts@);
        lemma_mrel_ext(a, b, g.stk, w.m, q, lay, s0, s2);
        lemma_sls_ext(a, b, w.ls@);
        assert(ends(g, z, b.ns@, q, lay, s0, w2[k], s1, s2, n2));
    }
}

// ---- one step ----

/// The step at `m0.pc`, from every state it describes.
#[verifier::opaque]
pub open spec fn steps(g: Gl, fs: Seq<Fact>, n0: Seq<Node>, m0: MS, n1: Seq<Node>, m1: MS, go: Go, ls: Seq<SL>) -> bool {
    forall|q: Rho, z: Fix, lay: Layout, s0: MState, s: MState| #[trigger] put(g, q, z, lay, s0) && facts_ok(n0, q, fs) && #[trigger] msim(n0, q, lay, s0, m0, s)
        ==> exists|s2: MState| #[trigger] stepped(n1, q, lay, s0, m1, go, s2) && goes(z, s, s2, sl_vals(n1, q, ls), 1)
}

/// It holds with one fact more.
pub proof fn lemma_steps_more(g: Gl, fs: Seq<Fact>, x: Fact, n0: Seq<Node>, m0: MS, n1: Seq<Node>, m1: MS, go: Go, ls: Seq<SL>)
    requires steps(g, fs, n0, m0, n1, m1, go, ls),
    ensures steps(g, fs.push(x), n0, m0, n1, m1, go, ls),
{
    reveal(steps);
    assert forall|q: Rho, z: Fix, lay: Layout, s0: MState, s: MState| #[trigger] put(g, q, z, lay, s0) && facts_ok(n0, q, fs.push(x)) && #[trigger] msim(n0, q, lay, s0, m0, s)
        implies exists|s2: MState| #[trigger] stepped(n1, q, lay, s0, m1, go, s2) && goes(z, s, s2, sl_vals(n1, q, ls), 1) by {
        assert forall|j: int| 0 <= j < fs.len() implies val(n0, q, (#[trigger] fs[j]).t) == fs[j].v by { assert(fs.push(x)[j] == fs[j]); }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_steps(g: Gl, fs: Seq<Fact>, a0: Arena, m0: MS, a1: Arena, m1: MS, p: u64, o: int, i: Instr, l: nat, go: Go, ls: Seq<SL>)
    requires
        ms_in(a0.ns@, g.stk, m0), m0.pc == p, 0 <= o, o == p - g.sym, o + 15 <= g.code@.len(), dec(at15(g.code@, o), p) == Some((i, l)),
        forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(a0.ns@, q, m0.g@[4]) != wrap(q.vars[3] + 8 - g.up),
        g.up == 0 ==> forall|q: Rho| q.vars.len() >= V_CUT && g.stk <= q.vars[3] ==> #[trigger] val(a0.ns@, q, m0.g@[4]) <= q.vars[3],
        transfers(g.gs@, fs, a0.ns@, m0, a1.ns@, m1, g.stk, i, l, go, ls),
    ensures steps(g, fs, a0.ns@, m0, a1.ns@, m1, go, ls),
{
    hide(step_instr);
    hide(dec);
    reveal(steps);
    assert forall|q: Rho, z: Fix, lay: Layout, s0: MState, s: MState| #[trigger] put(g, q, z, lay, s0) && facts_ok(a0.ns@, q, fs) && #[trigger] msim(a0.ns@, q, lay, s0, m0, s)
        implies exists|s2: MState| #[trigger] stepped(a1.ns@, q, lay, s0, m1, go, s2) && goes(z, s, s2, sl_vals(a1.ns@, q, ls), 1) by {
        let (s2, tr) = step_instr(lay.fs, rebased(lay.base, i), l, s)->Some_0;
        lemma_code(q.gs, q.may, z, lay, s0, s);
        assert(s.gpr[4] == val(a0.ns@, q, m0.g@[4]));
        lemma_step1_goes(z, lay, s, p, o, i, l, s2, tr);
        assert(stepped(a1.ns@, q, lay, s0, m1, go, s2));
    }
}

#[verifier::spinoff_prover]
pub fn one(g: &Gl, a: &mut Arena, facts: &Vec<Fact>, m: &mut MS) -> (r: Option<(Go, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, g.stk, *old(m)), facts_in(old(a).ns@, facts@),
    ensures
        r matches Some((go, ls)) ==> {
            &&& final(a).wf() && ext(*old(a), *final(a))
            &&& ms_in(final(a).ns@, g.stk, *final(m)) && sls_in(final(a).ns@, ls@)
            &&& go matches Go::Br { c, .. } ==> final(a).has(c)
            &&& steps(*g, facts@, old(a).ns@, *old(m), final(a).ns@, *final(m), go, ls@)
        },
{
    hide(transfers);
    hide(dec);
    let ghost (a0, m0) = (*a, *m);
    let p = m.pc;
    if p < g.sym || g.code.len() < 15 || p - g.sym > (g.code.len() - 15) as u64 { return None; }
    proof { assert(m.g@[4] < a.ns@.len()); }
    // the run does not end here
    if g.up > 0xffff { return None; }
    let c = match resolve(a, m.g[4]) { Some(c) => c, None => return None };
    if c == 8u64.wrapping_sub(g.up) || (g.up == 0 && 0u64.wrapping_sub(c) > g.stk) { return None; }
    proof {
        assert forall|q: Rho| q.vars.len() >= V_CUT implies #[trigger] val(a.ns@, q, m.g@[4]) != wrap(q.vars[3] + 8 - g.up) by {
            let (x, up) = (q.vars[3], g.up);
            assert(val(a.ns@, q, m.g@[4]) == wrap(x + c));
        }
        if g.up == 0 {
            assert forall|q: Rho| q.vars.len() >= V_CUT && g.stk <= q.vars[3] implies #[trigger] val(a.ns@, q, m.g@[4]) <= q.vars[3] by {
                assert(val(a.ns@, q, m.g@[4]) == wrap(q.vars[3] + c));
            }
        }
    }
    let o = (p - g.sym) as usize;
    let bs = vstd::slice::slice_subrange(g.code.as_slice(), o, o + 15);
    proof { assert(bs@ =~= at15(g.code@, o as int)); }
    let (i, l) = match decode(bs, p) { Some(x) => x, None => return None };
    if l < 1 || l > 15 { return None; }
    let (go, ls) = match sym_step(a, g.stk, &g.gs, facts, m, &i, l as u64) { Some(x) => x, None => return None };
    proof { lemma_steps(*g, facts@, a0, m0, *a, *m, p, o as int, i, l as nat, go, ls@); }
    Some((go, ls))
}

/// Where the walk goes on after a step: the state `m2` and what is known, `f2`.
pub open spec fn next_ok(n1: Seq<Node>, f0: Seq<Fact>, m1: MS, go: Go, m2: MS, f2: Seq<Fact>, q: Rho) -> bool {
    match go {
        Go::On => m2.pc == m1.pc && f2 == f0,
        Go::Br { c, t, f } => facts_ok(n1, q, f0) && m2.pc == (if val(n1, q, c) == 1 { t } else { f }) ==> facts_ok(n1, q, f2),
        Go::Ret => false,
    }
}

/// After the step, one of the ways on from `m2` or `m3`.
#[verifier::spinoff_prover]
proof fn lemma_after(g: Gl, a0: Arena, a1: Arena, a2: Arena, f0: Seq<Fact>, m0: MS, ls: Seq<SL>, m1: MS, go: Go, l1: Seq<SL>, m2: MS, f2: Seq<Fact>, m3: MS, f3: Seq<Fact>, ws: Seq<Way>)
    requires
        ext(a0, a1), ext(a1, a2), facts_in(a0.ns@, f0), sls_in(a0.ns@, ls), steps(g, f0, a0.ns@, m0, a1.ns@, m1, go, l1), !(go is Ret),
        ms_view(m1, m2), ms_view(m1, m3),
        go is On ==> m2.pc == m1.pc && f2 == f0,
        go matches Go::Br { c, t, f } ==> forall|q: Rho| #[trigger] facts_ok(a1.ns@, q, f0) && val(a1.ns@, q, c) <= 1 ==>
            (m2.pc == (if val(a1.ns@, q, c) == 1 { t } else { f }) && facts_ok(a1.ns@, q, f2))
            || (m3.pc == (if val(a1.ns@, q, c) == 1 { t } else { f }) && facts_ok(a1.ns@, q, f3)),
        walked(g, a1.ns@, f2, m2, ls + l1, a2.ns@, ws), walked(g, a1.ns@, f3, m3, ls + l1, a2.ns@, ws),
    ensures walked(g, a0.ns@, f0, m0, ls, a2.ns@, ws),
{
    hide(lands);
    hide(put);
    lemma_facts_ext(a0, a1, f0);
    lemma_sls_ext(a0, a1, ls);
    lemma_view(a1.ns@, g.stk, m1, m2);
    lemma_view(a1.ns@, g.stk, m1, m3);
    assert forall|q: Rho, z: Fix, lay: Layout, s0: MState, s1: MState, s: MState, n: nat| #[trigger] here(g, z, a0.ns@, q, lay, s0, f0, m0, ls, s1, s, n)
        implies lands(g, z, a2.ns@, q, lay, s0, ws, s1) by {
        reveal(steps);
        let s2 = choose|s2: MState| #[trigger] stepped(a1.ns@, q, lay, s0, m1, go, s2) && goes(z, s, s2, sl_vals(a1.ns@, q, l1), 1);
        lemma_goes_trans(z, s1, s, s2, sl_vals(a0.ns@, q, ls), n, sl_vals(a1.ns@, q, l1), 1);
        assert(sl_vals(a1.ns@, q, ls + l1) =~= sl_vals(a0.ns@, q, ls) + sl_vals(a1.ns@, q, l1)) by { assert(sl_vals(a1.ns@, q, ls) == sl_vals(a0.ns@, q, ls)); lemma_vals_add(a1.ns@, q, ls, l1); }
        assert(facts_ok(a1.ns@, q, f0));
        reveal(walked);
        if go is On || (at_pc(lay, m2.pc, s2) && facts_ok(a1.ns@, q, f2)) {
            assert(mrel(a1.ns@, q, lay, s0, m2, s2) == mrel(a1.ns@, q, lay, s0, m1, s2));
            assert(here(g, z, a1.ns@, q, lay, s0, f2, m2, ls + l1, s1, s2, n + 1));
        } else {
            assert(mrel(a1.ns@, q, lay, s0, m3, s2) == mrel(a1.ns@, q, lay, s0, m1, s2));
            assert(here(g, z, a1.ns@, q, lay, s0, f3, m3, ls + l1, s1, s2, n + 1));
        }
    }
    reveal(walked);
}

pub proof fn lemma_vals_add(ns: Seq<Node>, q: Rho, x: Seq<SL>, y: Seq<SL>)
    ensures sl_vals(ns, q, x + y) == sl_vals(ns, q, x) + sl_vals(ns, q, y),
{
    assert(sl_vals(ns, q, x + y) =~= sl_vals(ns, q, x) + sl_vals(ns, q, y));
}

pub open spec fn ms_view(m: MS, m2: MS) -> bool { m2.g@ == m.g@ && m2.fl == m.fl && m2.stk@ == m.stk@ && m2.log@ == m.log@ && m2.x@ == m.x@ && m2.hs@ == m.hs@ }

pub proof fn lemma_view(ns: Seq<Node>, stk: u64, m: MS, m2: MS)
    requires ms_view(m, m2),
    ensures
        ms_in(ns, stk, m) ==> ms_in(ns, stk, m2),
        forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] mrel(ns, q, lay, s0, m2, s) == mrel(ns, q, lay, s0, m, s),
{
    lemma_ms_view(ns, stk, m, m2);
}

/// A way that ends in the state `m`, or, `ret`, in the one the RET leads to.
#[verifier::spinoff_prover]
proof fn lemma_stop(g: Gl, a: Arena, f0: Seq<Fact>, m: MS, ls: Seq<SL>, w: Way, ws: Seq<Way>)
    requires ws.len() > 0, ws.last() == w, !w.ret, w.facts@ == f0, w.m == m, w.ls@ == ls, g.stops@.contains(m.pc),
    ensures walked(g, a.ns@, f0, m, ls, a.ns@, ws),
{
    hide(mrel);
    reveal(walked);
    assert forall|q: Rho, z: Fix, lay: Layout, s0: MState, s1: MState, s: MState, n: nat| #[trigger] here(g, z, a.ns@, q, lay, s0, f0, m, ls, s1, s, n)
        implies lands(g, z, a.ns@, q, lay, s0, ws, s1) by {
        assert(ends(g, z, a.ns@, q, lay, s0, ws[ws.len() - 1], s1, s, n));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_back(g: Gl, a0: Arena, a1: Arena, f0: Seq<Fact>, m0: MS, ls: Seq<SL>, m1: MS, l1: Seq<SL>, w: Way, ws: Seq<Way>)
    requires
        ext(a0, a1), facts_in(a0.ns@, f0), sls_in(a0.ns@, ls), steps(g, f0, a0.ns@, m0, a1.ns@, m1, Go::Ret, l1),
        ws.len() > 0, ws.last() == w, w.ret, w.facts@ == f0, w.m == m1, w.ls@ == ls + l1,
    ensures walked(g, a0.ns@, f0, m0, ls, a1.ns@, ws),
{
    hide(mrel);
    hide(put);
    reveal(walked);
    lemma_facts_ext(a0, a1, f0);
    lemma_sls_ext(a0, a1, ls);
    assert forall|q: Rho, z: Fix, lay: Layout, s0: MState, s1: MState, s: MState, n: nat| #[trigger] here(g, z, a0.ns@, q, lay, s0, f0, m0, ls, s1, s, n)
        implies lands(g, z, a1.ns@, q, lay, s0, ws, s1) by {
        reveal(steps);
        let s2 = choose|s2: MState| #[trigger] stepped(a1.ns@, q, lay, s0, m1, Go::Ret, s2) && goes(z, s, s2, sl_vals(a1.ns@, q, l1), 1);
        lemma_goes_trans(z, s1, s, s2, sl_vals(a0.ns@, q, ls), n, sl_vals(a1.ns@, q, l1), 1);
        lemma_vals_add(a1.ns@, q, ls, l1);
        assert(sl_vals(a1.ns@, q, ls) == sl_vals(a0.ns@, q, ls));
        assert(ends(g, z, a1.ns@, q, lay, s0, ws[ws.len() - 1], s1, s2, n + 1));
    }
}

// ---- the walk ----

fn facts_clone(f: &Vec<Fact>) -> (r: Vec<Fact>)
    ensures r@ == f@,
{
    let mut r: Vec<Fact> = Vec::new();
    let mut k: usize = 0;
    while k < f.len()
        invariant k <= f@.len(), r@ =~= f@.take(k as int),
        decreases f@.len() - k,
    {
        r.push(f[k]);
        k += 1;
    }
    r
}

fn sl_clone(l: &SL) -> (r: SL)
    ensures sl_same(r, *l),
{
    match l {
        SL::Pc(o) => SL::Pc(*o),
        SL::Rd(a, n) => SL::Rd(*a, *n),
        SL::Wr(a, n) => SL::Wr(*a, *n),
        SL::Vt(xs) => {
            let mut v: Vec<usize> = Vec::new();
            let mut k: usize = 0;
            while k < xs.len()
                invariant k <= xs@.len(), v@ =~= xs@.take(k as int),
                decreases xs@.len() - k,
            {
                v.push(xs[k]);
                k += 1;
            }
            proof { assert(v@ =~= xs@); }
            SL::Vt(v)
        },
    }
}

pub open spec fn sl_same(x: SL, y: SL) -> bool { if let (SL::Vt(u), SL::Vt(v)) = (x, y) { u@ == v@ } else { x == y } }

fn sls_clone(l: &Vec<SL>) -> (r: Vec<SL>)
    ensures forall|ns: Seq<Node>| #[trigger] sls_in(ns, l@) ==> sls_in(ns, r@), forall|ns: Seq<Node>, q: Rho| #[trigger] sl_vals(ns, q, r@) == sl_vals(ns, q, l@),
{
    let mut r: Vec<SL> = Vec::new();
    let mut k: usize = 0;
    while k < l.len()
        invariant k <= l@.len(), r@.len() == k, forall|i: int| 0 <= i < k ==> sl_same(#[trigger] r@[i], l@[i]),
        decreases l@.len() - k,
    {
        r.push(sl_clone(&l[k]));
        k += 1;
    }
    proof {
        assert forall|ns: Seq<Node>| #[trigger] sls_in(ns, l@) implies sls_in(ns, r@) by {
            assert forall|i: int| 0 <= i < r@.len() implies sl_in(ns, #[trigger] r@[i]) by { assert(sl_same(r@[i], l@[i]) && sl_in(ns, l@[i])); }
        }
        assert forall|ns: Seq<Node>, q: Rho| #[trigger] sl_vals(ns, q, r@) == sl_vals(ns, q, l@) by {
            assert forall|i: int| 0 <= i < r@.len() implies sl_val(ns, q, r@[i]) == sl_val(ns, q, l@[i]) by {
                assert(sl_same(r@[i], l@[i]));
                if let (SL::Vt(u), SL::Vt(v)) = (r@[i], l@[i]) { assert(sl_val(ns, q, r@[i])->Vt_0 =~= sl_val(ns, q, l@[i])->Vt_0); }
            }
            assert(sl_vals(ns, q, r@) =~= sl_vals(ns, q, l@));
        }
    }
    r
}

/// `walked` sees only what the leaks are worth.
proof fn lemma_same_ls(g: Gl, n0: Seq<Node>, f: Seq<Fact>, m: MS, l: Seq<SL>, l2: Seq<SL>, n1: Seq<Node>, ws: Seq<Way>)
    requires walked(g, n0, f, m, l, n1, ws), forall|ns: Seq<Node>, q: Rho| #[trigger] sl_vals(ns, q, l) == sl_vals(ns, q, l2),
    ensures walked(g, n0, f, m, l2, n1, ws),
{
    hide(lands);
    reveal(walked);
    assert forall|q: Rho, z: Fix, lay: Layout, s0: MState, s1: MState, s: MState, n: nat| #[trigger] here(g, z, n0, q, lay, s0, f, m, l2, s1, s, n)
        implies lands(g, z, n1, q, lay, s0, ws, s1) by {
        assert(sl_vals(n0, q, l) == sl_vals(n0, q, l2));
        assert(here(g, z, n0, q, lay, s0, f, m, l, s1, s, n));
    }
}

fn at_stop(g: &Gl, p: u64) -> (r: bool)
    ensures r ==> g.stops@.contains(p),
{
    let mut k: usize = 0;
    while k < g.stops.len()
        decreases g.stops@.len() - k,
    {
        if g.stops[k] == p { proof { assert(g.stops@[k as int] == p); } return true; }
        k += 1;
    }
    false
}

/// What the walk leaves in its arguments.
pub open spec fn grown(g: Gl, a0: Arena, a1: Arena, w0: Seq<Way>, w1: Seq<Way>) -> bool {
    a1.wf() && ext(a0, a1) && ways_in(a1.ns@, g.stk, w1) && w0.len() <= w1.len() && w1.take(w0.len() as int) == w0
}

/// **The walk** from `m` under `facts`, `ls` leaked so far: its ways are added to `out`.
pub fn walk(g: &Gl, a: &mut Arena, facts: Vec<Fact>, m: MS, ls: Vec<SL>, out: &mut Vec<Way>, fuel: u64) -> (r: bool)
    requires old(a).wf(), ms_in(old(a).ns@, g.stk, m), facts_in(old(a).ns@, facts@), sls_in(old(a).ns@, ls@), ways_in(old(a).ns@, g.stk, old(out)@),
    ensures r ==> grown(*g, *old(a), *final(a), old(out)@, final(out)@) && walked(*g, old(a).ns@, facts@, m, ls@, final(a).ns@, final(out)@),
    decreases fuel,
{
    hide(ms_in);
    hide(sls_in);
    hide(facts_in);
    if fuel == 0 { return false; }
    let ghost (a0, o0, f0, m0, l0) = (*a, out@, facts@, m, ls@);
    if at_stop(g, m.pc) {
        let w = Way { facts, m, ls, ret: false };
        out.push(w);
        proof {
            assert(out@.take(o0.len() as int) =~= o0);
            assert forall|k: int| 0 <= k < out@.len() implies way_in(a.ns@, g.stk, #[trigger] out@[k]) by { if k < o0.len() { assert(out@[k] == o0[k]); } }
            lemma_stop(*g, *a, f0, m0, l0, w, out@);
        }
        return true;
    }
    let mut m = m;
    let mut ls = ls;
    let (go, l1) = match one(g, a, &facts, &mut m) { Some(x) => x, None => return false };
    let ghost (a1, m1, gl1) = (*a, m, l1@);
    let mut l1 = l1;
    ls.append(&mut l1);
    proof {
        lemma_facts_ext(a0, a1, f0);
        lemma_sls_ext(a0, a1, l0);
        lemma_ways_ext(a0, a1, g.stk, o0);
        assert(ls@ == l0 + gl1);
        assert(sls_in(a1.ns@, ls@)) by { reveal(sls_in); }
    }
    match go {
        Go::On => {
            if !walk(g, a, facts, m, ls, out, fuel - 1) { return false; }
            proof { lemma_ext_trans(a0, a1, *a); lemma_after(*g, a0, a1, *a, f0, m0, l0, m1, go, gl1, m, f0, m, f0, out@); }
            true
        },
        Go::Ret => {
            let w = Way { facts, m, ls, ret: true };
            out.push(w);
            proof {
                assert(out@.take(o0.len() as int) =~= o0);
                assert forall|k: int| 0 <= k < out@.len() implies way_in(a.ns@, g.stk, #[trigger] out@[k]) by { if k < o0.len() { assert(out@[k] == o0[k]); } }
                lemma_back(*g, a0, a1, f0, m0, l0, m1, gl1, w, out@);
            }
            true
        },
        Go::Br { c, t, f } => {
            if let Some(v) = decide(a, &facts, c) {
                if v > 1 { return false; }
                let ghost ad = *a;
                proof { lemma_ext_trans(a1, ad, ad); assert(ext(a1, ad)); }
                let m2 = ms_clone(&m, if v == 1 { t } else { f });
                proof { lemma_view(ad.ns@, g.stk, m1, m2); }
                if !walk(g, a, facts, m2, ls, out, fuel - 1) { return false; }
                proof { lemma_ext_trans(a0, a1, *a); lemma_after(*g, a0, a1, *a, f0, m0, l0, m1, go, gl1, m2, f0, m2, f0, out@); }
                return true;
            }
            let mut fa = facts_clone(&facts);
            let mut fb = facts;
            add_fact(a, &mut fa, c, 1);
            let ma = ms_clone(&m, t);
            let mb = ms_clone(&m, f);
            let lb = sls_clone(&ls);
            let ghost (gfa, gla) = (fa@, ls@);
            proof { lemma_view(a1.ns@, g.stk, m1, ma); lemma_view(a1.ns@, g.stk, m1, mb); }
            add_fact(a, &mut fb, c, 0);
            let ghost gfb = fb@;
            if !walk(g, a, fa, ma, ls, out, fuel - 1) { return false; }
            let ghost (a2, o2) = (*a, out@);
            proof { lemma_ms_ext(a1, a2, g.stk, mb); lemma_facts_ext(a1, a2, gfb); lemma_sls_ext(a1, a2, lb@); }
            if !walk(g, a, fb, mb, lb, out, fuel - 1) { return false; }
            proof {
                let a3 = *a;
                lemma_ext_trans(a0, a1, a2);
                lemma_ext_trans(a1, a2, a3);
                lemma_ext_trans(a0, a2, a3);
                assert(out@.take(o0.len() as int) =~= out@.take(o2.len() as int).take(o0.len() as int));
                lemma_more(*g, a1.ns@, gfa, ma, gla, a2, a3, o2, out@);
                lemma_from(*g, a1, a2, gfb, mb, lb@, a3.ns@, out@);
                lemma_same_ls(*g, a1.ns@, gfb, mb, lb@, gla, a3.ns@, out@);
                lemma_after(*g, a0, a1, a3, f0, m0, l0, m1, go, gl1, ma, gfa, mb, gfb, out@);
            }
            true
        },
    }
}

/// A walk from a later arena is one from the earlier.
#[verifier::spinoff_prover]
proof fn lemma_from(g: Gl, a: Arena, b: Arena, f: Seq<Fact>, m: MS, ls: Seq<SL>, n1: Seq<Node>, ws: Seq<Way>)
    requires ext(a, b), facts_in(a.ns@, f), ms_in(a.ns@, g.stk, m), sls_in(a.ns@, ls), walked(g, b.ns@, f, m, ls, n1, ws),
    ensures walked(g, a.ns@, f, m, ls, n1, ws),
{
    hide(lands);
    hide(put);
    hide(mrel);
    reveal(walked);
    lemma_facts_ext(a, b, f);
    lemma_sls_ext(a, b, ls);
    assert forall|q: Rho, z: Fix, lay: Layout, s0: MState, s1: MState, s: MState, n: nat| #[trigger] here(g, z, a.ns@, q, lay, s0, f, m, ls, s1, s, n)
        implies lands(g, z, n1, q, lay, s0, ws, s1) by {
        lemma_mrel_ext(a, b, g.stk, m, q, lay, s0, s);
        assert(here(g, z, b.ns@, q, lay, s0, f, m, ls, s1, s, n));
    }
}

} // verus!
