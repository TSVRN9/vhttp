//! **The table of the cuts, and what the walk shows of a node** (docs/x86/calls.md §2.4a).
//!
//! `Tb` has the functions, the calls in them, the cuts, and for each call the state after its return. `inv_of` is the relation of the simulation: the pair is at one of the
//! cuts or right after one of the returns. `led` says of a node, a pair of symbolic states, that from every pair it describes, in every run of the program on the image, both
//! sides come to a pair of `inv_of` or to a common end; the lemmas here are its rules, each from one check (`ef_walk` applies them).
#[cfg(verus_keep_ghost)]
use crate::ef_act::*;
#[cfg(not(verus_keep_ghost))]
use crate::ef_act::{Fun, Site};
#[cfg(verus_keep_ghost)]
use crate::ef_back::*;
#[cfg(verus_keep_ghost)]
use crate::ef_block::Reads;
#[cfg(verus_keep_ghost)]
use crate::ef_call::*;
#[cfg(verus_keep_ghost)]
use crate::ef_cut::*;
#[cfg(not(verus_keep_ghost))]
use crate::ef_cut::Stop;
#[cfg(verus_keep_ghost)]
use crate::ef_die::panics;
#[cfg(verus_keep_ghost)]
use crate::ef_end::*;
#[cfg(verus_keep_ghost)]
use crate::ef_few::*;
use crate::ef_go::Went;
use crate::ef_haul_x::Hc;
#[cfg(verus_keep_ghost)]
use crate::ef_go::*;
use crate::ef_reads::Tables;
use crate::ef_ret::Rets;
#[cfg(verus_keep_ghost)]
use crate::ef_leafcall::{ends_at, holds_at, Way};
#[cfg(verus_keep_ghost)]
use crate::ef_leafs::{ends_so, leaf_block};
use crate::ef_routine_x::Rou;
#[cfg(verus_keep_ghost)]
use crate::ef_routine_x::{leaf_is, row};
use crate::ef_seg_leaf::Back;
#[cfg(verus_keep_ghost)]
use crate::ef_seg_leaf::{checked, exits, sends_plain, thm_seg_leaf};
#[cfg(verus_keep_ghost)]
use crate::ef_toleaf::LCall;
use crate::rt_re::ReTab;
#[cfg(verus_keep_ghost)]
use ctmir::mir::{BasicBlock, Body, MirCrate};
#[cfg(verus_keep_ghost)]
use crate::ef_ret::*;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
#[cfg(verus_keep_ghost)]
use crate::ef_state::*;
#[cfg(verus_keep_ghost)]
use crate::ef_val::*;
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::elf::{code_of, loaded};
#[cfg(verus_keep_ghost)]
use crate::state::{state_ok, wrap};
#[cfg(verus_keep_ghost)]
use crate::tv_glue::*;
#[cfg(verus_keep_ghost)]
use crate::tv_mem::*;
#[cfg(verus_keep_ghost)]
use crate::tv_step::Go;
#[cfg(verus_keep_ghost)]
use crate::tv_sym::*;
#[cfg(verus_keep_ghost)]
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctmir::mir::Ty;
use ctmir::sem_eff_xt::Cx as Dump;
#[cfg(verus_keep_ghost)]
use crate::tv_case::{among, left};
#[cfg(verus_keep_ghost)]
use crate::ef_see::sees;
#[cfg(verus_keep_ghost)]
use crate::ef_routine_x::cold_ok;
use vstd::prelude::*;

verus! {

/// A call of a routine of the runtime in the code of `funs[c0.f]`: the cut at its entry, `k` above which the piece's return address is, what `ef_seg_leaf` is told of the way back, and
/// the number of the cut that MIR and the machine then come to.
pub struct Lc { pub r: Rou, pub k: u64, pub c0: Stop, pub y: Back, pub to: usize }

/// `rets[k]`: the state after the return to `sites[k]`, if its callee returns; `leafs`: the calls of the runtime; `hauls`: the copies of variable length; `dies`: the entries of the panic code.
pub struct Tb<'a> { pub funs: &'a Vec<Fun>, pub sites: &'a Vec<Site>, pub cuts: Vec<Stop>, pub rets: Vec<Option<Rets>>, pub leafs: Vec<Lc>, pub hauls: Vec<Hc>, pub dies: Vec<u64> }

/// The program, how its places and operands are read, the image, the parts of the allocator in it, the routines of the runtime and where they are, and the table. `up`: the allocator is set
/// up. `idle`: the place (`stop_at`) that nothing goes on from in this table, because there the run changes over to another (`ef_warm`).
pub struct Wk<'a, 'b> { pub c: Dump<'a>, pub rd: &'b Tables, pub img: &'b Image, pub re: ReTab, pub rts: Vec<(Rou, u64)>, pub t: Tb<'b>, pub up: bool, pub idle: Option<usize> }

pub open spec fn tab(t: Tb) -> Tab { Tab { funs: t.funs@, sites: t.sites@ } }

/// A run of the program on its image, and where it lies. A static file is loaded at 0.
pub open spec fn run_of(z: Wk, w: Side, we: We) -> bool {
    w.m == *z.c.m && z.rd.sees(z.c, w) && one_run(we, w) && we.img == *z.img && we.base == 0 && ample(we) && env_ok_of(w) && we.heap == z.up && we.kn.recs == wrap(we.base + z.re.recs)
}

pub open spec fn env_ok_of(w: Side) -> bool { crate::step::env_ok(w.z.e) }

/// The places of the relation: the cuts, then the returns.
pub open spec fn stop_at(t: Tb, i: int) -> Option<Stop> {
    if 0 <= i < t.cuts@.len() { Some(t.cuts@[i]) } else if t.cuts@.len() <= i < t.cuts@.len() + t.rets@.len() { match t.rets@[i - t.cuts@.len()] { Some(y) => Some(y.r), None => None } } else { None }
}

pub open spec fn stands_at(t: Tb, we: We, w: Side, i: int, b: Bk, v: Vw, p: Pt) -> bool { stop_at(t, i) matches Some(c) && at(tab(t), we, w, c, b, v, p) }

/// The pairs that are at a cut.
pub open spec fn rel_of(t: Tb, we: We, w: Side) -> spec_fn(Pt) -> bool { |p: Pt| exists|i: int, b: Bk, v: Vw| #[trigger] stands_at(t, we, w, i, b, v, p) }

/// **The relation of the simulation**: a pair at a cut, or one whose MIR side is `ef_act::sunk` or about to make a copy that may cut a pointer in two (`ef_haul::torn_at`), of which nothing is said:
/// that no run of MIR comes to one is a hypothesis of the simulation.
pub open spec fn inv_of(t: Tb, we: We, w: Side) -> spec_fn(Pt) -> bool { crate::ef_tame::or_wild(w, rel_of(t, we, w)) }

/// How the piece began, with what the machine's state then says of its place.
pub open spec fn hy_of(t: Tb, we: We, f: nat) -> spec_fn(Bk) -> bool { |b: Bk| begun(tab(t), we, f, b) && b.lay.rsp % 16 == 8 }

/// Where a piece in the state `pc` may lead. A machine that has returned stands still until MIR has returned too, so the piece has no step of the machine. MIR's stack gets shorter by it, down to
/// `n.0`, and no exchange is made (`n.1`: how many there were): such pieces cannot follow one another for ever (`theorem_led`).
pub open spec fn inv_at(t: Tb, we: We, w: Side, pc: u64, n: (nat, nat)) -> spec_fn(Pt) -> bool {
    if pc == OUT { |p: Pt| rel_of(t, we, w)(p) && p.c.stk.len() <= n.0 && p.k == n.1 } else { inv_of(t, we, w) }
}

pub open spec fn hy_at(t: Tb, we: We, f: nat, pc: u64, n: (nat, nat)) -> spec_fn(Bk) -> bool {
    if pc == OUT { |b: Bk| hy_of(t, we, f)(b) && b.low.len() == n.0 && b.k == n.1 } else { hy_of(t, we, f) }
}

pub open spec fn runs(z: Wk, w: Side, we: We, n: (nat, nat)) -> bool { run_of(z, w, we) }

pub open spec fn gl(z: Wk, f: nat) -> Gl { z.t.funs@[f as int].g }

/// **From the node the runs come to a related pair or to a common end.**
#[verifier::opaque]
pub open spec fn led(z: Wk, f: nat, ns: Seq<Node>, facts: Seq<Fact>, m: MS, st: SSt, h: Went) -> bool {
    forall|w: Side, we: We, n: (nat, nat)| #[trigger] runs(z, w, we, n) ==> seg(w, inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f), ns, facts, m, st, h)
}

// ---- what the table has to be ----

/// The terms of a cut are its own.
pub open spec fn stop_ok(t: Tb, c: Stop) -> bool {
    c.f < t.funs@.len() && c.a.wf() && plain(c.a.ns@) && facts_in(c.a.ns@, c.facts@) && crate::ef_cans::rds_in(c.a.ns@, c.cans@) && ms_in(c.a.ns@, t.funs@[c.f as int].g.stk, c.m) && st_in(c.a.ns@, c.st)
}

/// The state after the return is what the call leaves, with MIR's write of the result.
pub open spec fn ret_ok(z: Wk, k: int) -> bool {
    z.t.rets@[k] matches Some(y) ==> {
        let s = z.t.sites@[k];
        &&& takes(z.t.funs@[s.f as int], z.t.funs@[s.to as int], s, y)
        &&& forall|w: Side| w.m == *z.c.m ==> #[trigger] mir_puts(w, y.r.a.ns@, y.r.facts@, y.st0, s.dest, y.rs@, y.r.st)
    }
}

/// What the checks of the table show, once.
#[verifier::opaque]
pub open spec fn tb_ok(z: Wk) -> bool {
    &&& z.t.rets@.len() == z.t.sites@.len() && sites_few(tab(z.t))
    &&& forall|k: int| 0 <= k < z.t.rets@.len() ==> #[trigger] ret_ok(z, k)
    &&& forall|j: int| 0 <= j < z.t.dies@.len() ==> panics(*z.img, #[trigger] z.t.dies@[j])
}

// ---- rules ----

/// Every piece has room for its locals and knows the constants.
pub proof fn lemma_hy(z: Wk, f: nat, w: Side, we: We)
    requires tb_ok(z), run_of(z, w, we),
    ensures forall|b: Bk| #[trigger] hy_of(z.t, we, f)(b) ==> roomy(b) && knows(w, b),
{
    assert forall|b: Bk| #[trigger] hy_of(z.t, we, f)(b) implies roomy(b) && knows(w, b) by {
        lemma_knows(tab(z.t), we, w, f, b);
        assert(sites_few(tab(z.t))) by { reveal(tb_ok); }
        thm_roomy(tab(z.t), we, f, b);
    }
}

/// `seg` with less known of how the piece began: the machine's half has `pinned` itself.
pub proof fn lemma_seg_hy(z: Wk, f: nat, w: Side, we: We, ns: Seq<Node>, facts: Seq<Fact>, m: MS, st: SSt, h: Went)
    requires seg(w, inv_of(z.t, we, w), |b: Bk| begun(tab(z.t), we, f, b), gl(z, f), ns, facts, m, st, h),
    ensures seg(w, inv_of(z.t, we, w), hy_of(z.t, we, f), gl(z, f), ns, facts, m, st, h),
{
    let (inv, g) = (inv_of(z.t, we, w), gl(z, f));
    reveal(seg);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mac_ok(w, g, ns, m, b, p) && #[trigger] mir_ok(ns, st, b, v, p) && facts_ok(ns, b.q, facts) && hy_of(z.t, we, f)(b) implies goal(w, inv, p, h) by {
        assert(begun(tab(z.t), we, f, b));
    }
}

/// The machine's stack pointer at the entry is where a call leaves it.
proof fn lemma_aligned(w: Side, g: Gl, ns: Seq<Node>, m: MS, b: Bk, p: Pt)
    requires mac_ok(w, g, ns, m, b, p),
    ensures b.lay.rsp % 16 == 8, state_ok(p.s), mem_rel(b.lay, b.s0, p.s), rgs_ok(b.q.gs, b.lay, b.s0), same_off(b.q.gs, b.q.may, b.lay, b.s0, p.s.mem), may_ok(b.q.may, b.lay, b.s0), pc_is(b.lay, m.pc, p.s),
{
}

/// A larger arena, from which the walk went on.
pub proof fn lemma_led_back(z: Wk, f: nat, a0: Arena, a1: Arena, facts: Seq<Fact>, m: MS, st: SSt, h: Went)
    requires ext(a0, a1), facts_in(a0.ns@, facts), ms_in(a0.ns@, gl(z, f).stk, m), st_in(a0.ns@, st), led(z, f, a1.ns@, facts, m, st, h),
    ensures led(z, f, a0.ns@, facts, m, st, h),
{
    reveal(led);
    crate::tv_cut::lemma_facts_ext(a0, a1, facts);
    assert forall|w: Side, we: We, n: (nat, nat)| #[trigger] runs(z, w, we, n) implies seg(w, inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f), a0.ns@, facts, m, st, h) by {
        lemma_seg_split(w, inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f), a0, a1, facts, m, st, facts, facts, h);
    }
}

/// A private object got its place.
pub proof fn lemma_led_see(z: Wk, f: nat, a0: Arena, a1: Arena, facts: Seq<Fact>, m: MS, st: SSt, st2: SSt, h: Went)
    requires ext(a0, a1), facts_in(a0.ns@, facts), ms_in(a0.ns@, gl(z, f).stk, m), st_in(a0.ns@, st), sees(tab(z.t), f, facts, a0.ns@, st, a1.ns@, st2), led(z, f, a1.ns@, facts, m, st2, h),
    ensures led(z, f, a0.ns@, facts, m, st, h),
{
    reveal(led);
    crate::tv_cut::lemma_facts_ext(a0, a1, facts);
    assert forall|w: Side, we: We, n: (nat, nat)| #[trigger] runs(z, w, we, n) implies seg(w, inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f), a0.ns@, facts, m, st, h) by {
        let (inv, hy, g) = (inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f));
        assert(seg(w, inv, hy, g, a1.ns@, facts, m, st2, h));
        reveal(seg);
        assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mac_ok(w, g, a0.ns@, m, b, p) && #[trigger] mir_ok(a0.ns@, st, b, v, p) && facts_ok(a0.ns@, b.q, facts) && hy(b) implies goal(w, inv, p, h) by {
            assert(exists|v2: Vw| mir_ok(a1.ns@, st2, b, v2, p)) by { reveal(sees); assert(begun(tab(z.t), we, f, b)); }
            let v2 = choose|v2: Vw| mir_ok(a1.ns@, st2, b, v2, p);
            crate::ef_seg::lemma_mac_ext(w, g, a0, a1, m, b, p);
            assert(facts_ok(a1.ns@, b.q, facts));
        }
    }
}

/// Copies of the states.
pub proof fn lemma_led_like(z: Wk, f: nat, ns: Seq<Node>, facts: Seq<Fact>, m: MS, st: SSt, m2: MS, st2: SSt, h: Went)
    requires led(z, f, ns, facts, m2, st2, h), ms_view(m, m2), m2.pc == m.pc, st_like(st, st2),
    ensures led(z, f, ns, facts, m, st, h),
{
    reveal(led);
    lemma_view(ns, gl(z, f).stk, m, m2);
    assert forall|w: Side, we: We, n: (nat, nat)| #[trigger] runs(z, w, we, n) implies seg(w, inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f), ns, facts, m, st, h) by {
        let (inv, hy, g) = (inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f));
        assert(seg(w, inv, hy, g, ns, facts, m2, st2, h));
        reveal(seg);
        assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mac_ok(w, g, ns, m, b, p) && #[trigger] mir_ok(ns, st, b, v, p) && facts_ok(ns, b.q, facts) && hy(b) implies goal(w, inv, p, h) by {
            lemma_mir_like(ns, st, st2, b, v, p);
            assert(mac_ok(w, g, ns, m2, b, p));
        }
    }
}

/// No pair is there.
pub proof fn lemma_led_none(z: Wk, f: nat, ns: Seq<Node>, facts: Seq<Fact>, m: MS, st: SSt, h: Went)
    requires forall|q: Rho| !#[trigger] facts_ok(ns, q, facts),
    ensures led(z, f, ns, facts, m, st, h),
{
    reveal(led);
    assert forall|w: Side, we: We, n: (nat, nat)| #[trigger] runs(z, w, we, n) implies seg(w, inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f), ns, facts, m, st, h) by {
        lemma_seg_none(w, inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f), ns, facts, m, st, h);
    }
}

/// One of several values of a term: the facts with it.
pub open spec fn one_of(f0: Seq<Fact>, t: usize, k: u64) -> Seq<Fact> { f0.push(Fact { t, v: k }) }

/// **A split on the value of a term**, which the facts leave only the values `ks`.
pub proof fn thm_led_cases(z: Wk, f: nat, ns: Seq<Node>, f0: Seq<Fact>, m: MS, st: SSt, t: usize, ks: Seq<u64>, h: Went)
    requires left(ns, f0, t, ks, 0), forall|j: int| 0 <= j < ks.len() ==> led(z, f, ns, one_of(f0, t, #[trigger] ks[j]), m, st, h),
    ensures led(z, f, ns, f0, m, st, h),
{
    reveal(led);
    assert forall|w: Side, we: We, n: (nat, nat)| #[trigger] runs(z, w, we, n) implies seg(w, inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f), ns, f0, m, st, h) by {
        let (inv, hy, g) = (inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f));
        reveal(seg);
        assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mac_ok(w, g, ns, m, b, p) && #[trigger] mir_ok(ns, st, b, v, p) && facts_ok(ns, b.q, f0) && hy(b) implies goal(w, inv, p, h) by {
            assert(among(ks, 0, val(ns, b.q, t)));
            let j = choose|j: int| 0 <= j < ks.len() && #[trigger] ks[j] == val(ns, b.q, t);
            let f1 = one_of(f0, t, ks[j]);
            assert(led(z, f, ns, f1, m, st, h));
            assert(seg(w, inv, hy, g, ns, f1, m, st, h));
            assert(facts_ok(ns, b.q, f1)) by { assert forall|i: int| 0 <= i < f1.len() implies val(ns, b.q, (#[trigger] f1[i]).t) == f1[i].v by { if i < f0.len() { assert(f0[i] == f1[i]); } } }
        }
    }
}

/// Facts that follow from others.
pub proof fn lemma_led_weaker(z: Wk, f: nat, ns: Seq<Node>, f0: Seq<Fact>, f1: Seq<Fact>, m: MS, st: SSt, h: Went)
    requires led(z, f, ns, f1, m, st, h), forall|q: Rho| #[trigger] facts_ok(ns, q, f0) ==> facts_ok(ns, q, f1),
    ensures led(z, f, ns, f0, m, st, h),
{
    reveal(led);
    assert forall|w: Side, we: We, n: (nat, nat)| #[trigger] runs(z, w, we, n) implies seg(w, inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f), ns, f0, m, st, h) by {
        assert(runs(z, w, we, n));
        assert(seg(w, inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f), ns, f1, m, st, h));
        reveal(seg);
    }
}

/// Facts that hold because of where the piece began.
pub proof fn lemma_led_begun(z: Wk, f: nat, ns: Seq<Node>, f0: Seq<Fact>, f1: Seq<Fact>, m: MS, st: SSt, h: Went)
    requires led(z, f, ns, f1, m, st, h), forall|we: We, b: Bk| #[trigger] begun(tab(z.t), we, f, b) && we.base == 0 && b.lay.rsp % 16 == 8 && crate::ef_seg::pinned(b) && b.q.vars.len() >= V_CUT && facts_ok(ns, b.q, f0) ==> facts_ok(ns, b.q, f1),
    ensures led(z, f, ns, f0, m, st, h),
{
    reveal(led);
    assert forall|w: Side, we: We, n: (nat, nat)| #[trigger] runs(z, w, we, n) implies seg(w, inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f), ns, f0, m, st, h) by {
        let (inv, hy, g) = (inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f));
        assert(seg(w, inv, hy, g, ns, f1, m, st, h));
        reveal(seg);
        assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mac_ok(w, g, ns, m, b, p) && #[trigger] mir_ok(ns, st, b, v, p) && facts_ok(ns, b.q, f0) && hy(b) implies goal(w, inv, p, h) by {
            assert(begun(tab(z.t), we, f, b));
            lemma_sane(tab(z.t), we, w, f, ns, m, b, p);
        }
    }
}

/// The same at a call, where MIR may have gone too deep, which ends the piece.
pub proof fn lemma_led_deep(z: Wk, f: nat, ns: Seq<Node>, f0: Seq<Fact>, f1: Seq<Fact>, m: MS, st: SSt)
    requires m.pc != OUT, led(z, f, ns, f1, m, st, Went { mir: true, mach: true }), crate::ef_beneath::also_at(tab(z.t), f, st, ns, f0, f1),
    ensures led(z, f, ns, f0, m, st, Went { mir: true, mach: true }),
{
    let h = Went { mir: true, mach: true };
    reveal(led);
    assert forall|w: Side, we: We, n: (nat, nat)| #[trigger] runs(z, w, we, n) implies seg(w, inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f), ns, f0, m, st, h) by {
        let (inv, hy, g) = (inv_of(z.t, we, w), hy_of(z.t, we, f), gl(z, f));
        assert(seg(w, inv, hy, g, ns, f1, m, st, h));
        reveal(seg);
        assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mac_ok(w, g, ns, m, b, p) && #[trigger] mir_ok(ns, st, b, v, p) && facts_ok(ns, b.q, f0) && hy(b) implies goal(w, inv, p, h) by {
            assert(begun(tab(z.t), we, f, b));
            lemma_sane(tab(z.t), we, w, f, ns, m, b, p);
            if sunk(p.c.stk) { assert(inv(p)); lemma_arrive(w, inv, p); }
        }
    }
}

/// **A step of the machine.**
pub proof fn thm_led_mach(z: Wk, f: nat, a0: Arena, a1: Arena, f0: Seq<Fact>, m0: MS, st: SSt, m1: MS, go: Go, ls: Seq<SL>, m2: MS, f2: Seq<Fact>, m3: MS, f3: Seq<Fact>, h: Went)
    requires
        m0.pc != OUT, m2.pc != OUT, m3.pc != OUT,
        ext(a0, a1), facts_in(a0.ns@, f0), st_in(a0.ns@, st), steps(gl(z, f), f0, a0.ns@, m0, a1.ns@, m1, go, ls), !(go is Ret), ms_view(m1, m2), ms_view(m1, m3),
        go is On ==> m2.pc == m1.pc && f2 == f0,
        go matches Go::Br { c, t, f } ==> forall|q: Rho| #[trigger] facts_ok(a1.ns@, q, f0) && val(a1.ns@, q, c) <= 1 ==>
            (m2.pc == (if val(a1.ns@, q, c) == 1 { t } else { f }) && facts_ok(a1.ns@, q, f2))
            || (m3.pc == (if val(a1.ns@, q, c) == 1 { t } else { f }) && facts_ok(a1.ns@, q, f3)),
        led(z, f, a1.ns@, f2, m2, st, Went { mach: true, ..h }), led(z, f, a1.ns@, f3, m3, st, Went { mach: true, ..h }),
    ensures led(z, f, a0.ns@, f0, m0, st, h),
{
    reveal(led);
    assert forall|w: Side, we: We, n: (nat, nat)| #[trigger] runs(z, w, we, n) implies seg(w, inv_at(z.t, we, w, m0.pc, n), hy_at(z.t, we, f, m0.pc, n), gl(z, f), a0.ns@, f0, m0, st, h) by {
        thm_seg_mach(w, inv_of(z.t, we, w), hy_of(z.t, we, f), gl(z, f), a0, a1, f0, m0, st, m1, go, ls, m2, f2, m3, f3, h);
    }
}

/// What `panics` asks of the machine's state.
pub proof fn lemma_at_dead(z: Wk, f: nat, w: Side, we: We, ns: Seq<Node>, m: MS, b: Bk, p: Pt)
    requires run_of(z, w, we), begun(tab(z.t), we, f, b), mac_ok(w, gl(z, f), ns, m, b, p),
    ensures state_ok(p.s), loaded(*z.img, 0, p.s), m.pc != OUT ==> p.s.rip == m.pc, w.z.ctx.code == code_of(*z.img, 0),
{
    lemma_aligned(w, gl(z, f), ns, m, b, p);
    assert(footing(tab(z.t), we, f, b)) by { reveal(begun); }
    crate::tv_callee::lemma_loaded(we.img, b.q.gs, b.q.may, b.lay, b.s0, p.s);
}

/// The machine is at an entry of the panic code.
pub proof fn lemma_dead(z: Wk, f: nat, w: Side, we: We, ns: Seq<Node>, facts: Seq<Fact>, m: MS)
    requires run_of(z, w, we), panics(*z.img, m.pc), m.pc != OUT,
    ensures dead_end(w, hy_of(z.t, we, f), gl(z, f), ns, facts, m),
{
    let (hy, g) = (hy_of(z.t, we, f), gl(z, f));
    assert forall|b: Bk, p: Pt| #[trigger] mac_ok(w, g, ns, m, b, p) && facts_ok(ns, b.q, facts) && hy(b) implies dies(w, p.s, p.k) by {
        lemma_at_dead(z, f, w, we, ns, m, b, p);
        crate::mem_run::lemma_goes_refl(w.z, p.s);
        crate::rt_more::lemma_leads_goes(w.z, w.z, p.s, p.k, p.s, seq![], 0);
        assert(crate::rt_more::leads(w.z, p.s, p.k, p.s, seq![], seq![], 0));
    }
    reveal(dead_end);
}

/// Of each way, the walk went on.
pub open spec fn leds(z: Wk, f: nat, ns: Seq<Node>, ws: Seq<Mw>, m: MS, h: Went) -> bool { forall|j: int| 0 <= j < ws.len() ==> led_way(z, f, ns, #[trigger] ws[j], m, h) }

pub open spec fn led_way(z: Wk, f: nat, ns: Seq<Node>, y: Mw, m: MS, h: Went) -> bool { led(z, f, ns, y.facts@, m, y.st, Went { mir: true, ..h }) }

/// **A block of MIR.** If it may panic, the machine is at the panic code already.
pub proof fn thm_led_mir(z: Wk, f: nat, a0: Arena, a1: Arena, f0: Seq<Fact>, m: MS, st: SSt, ws: Seq<Mw>, die: bool, h: Went)
    requires
        tb_ok(z), ext(a0, a1), ms_in(a0.ns@, gl(z, f).stk, m), forall|w: Side| w.m == *z.c.m && z.rd.sees(z.c, w) ==> #[trigger] mir_goes(w, a0.ns@, f0, st, a1.ns@, ws, die),
        die ==> panics(*z.img, m.pc) && m.pc != OUT, leds(z, f, a1.ns@, ws, m, h),
    ensures led(z, f, a0.ns@, f0, m, st, h),
{
    assert forall|w: Side, we: We, n: (nat, nat)| #[trigger] runs(z, w, we, n) implies seg(w, inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f), a0.ns@, f0, m, st, h) by {
        let (inv, hy, g) = (inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f));
        lemma_hy(z, f, w, we);
        assert(forall|b: Bk| #[trigger] hy(b) ==> hy_of(z.t, we, f)(b));
        if die { lemma_dead(z, f, w, we, a0.ns@, f0, m); }
        assert(segs(w, inv, hy, g, a1.ns@, ws, m, h)) by {
            reveal(segs);
            assert forall|j: int| 0 <= j < ws.len() implies #[trigger] seg_way(w, inv, hy, g, a1.ns@, ws, j, m, h) by { assert(led_way(z, f, a1.ns@, ws[j], m, h)); reveal(led); assert(runs(z, w, we, n)); }
        }
        thm_seg_mir(w, inv, hy, g, a0, a1, f0, m, st, ws, die, h);
    }
    reveal(led);
}

/// **The node is at a cut.**
pub proof fn thm_led_arrive(z: Wk, i: int, ns: Seq<Node>, facts: Seq<Fact>, m: MS, st: SSt, ids: Seq<usize>, ps: Seq<usize>)
    requires m.pc != OUT, 0 <= i < z.t.cuts@.len(), joins(tab(z.t), z.t.cuts@[i], ns, facts, m, st, ids, ps),
    ensures led(z, z.t.cuts@[i].f as nat, ns, facts, m, st, Went { mir: true, mach: true }),
{
    let (c, t) = (z.t.cuts@[i], tab(z.t));
    let f = c.f as nat;
    assert forall|w: Side, we: We, n: (nat, nat)| #[trigger] runs(z, w, we, n) implies seg(w, inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f), ns, facts, m, st, Went { mir: true, mach: true }) by {
        let (inv, hy, g) = (inv_of(z.t, we, w), hy_of(z.t, we, f), gl(z, f));
        assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mac_ok(w, g, ns, m, b, p) && #[trigger] mir_ok(ns, st, b, v, p) && facts_ok(ns, b.q, facts) && hy(b) implies inv(p) by {
            assert(crate::ef_cut::ends(t, we, w, c, ns, facts, m, st, ids, ps, b, v, p));
            thm_arrive(t, we, w, c, ns, facts, m, st, ids, ps, b, v, p);
            assert(stands_at(z.t, we, w, i, next(t, c, ns, ids, b, v, p), v_next(v, ps), p));
        }
        lemma_seg_arrive(w, inv, hy, g, ns, facts, m, st);
    }
    reveal(led);
}

/// **The node is a call at a site, and the callee's entry is a cut.**
pub proof fn thm_led_enter(z: Wk, i: int, x: Ent, ns: Seq<Node>, facts: Seq<Fact>, m: MS, st: SSt)
    requires m.pc != OUT, 0 <= i < z.t.cuts@.len(), calls(tab(z.t), z.t.cuts@[i], x, ns, facts, m, st),
    ensures led(z, z.t.sites@[x.t as int].f as nat, ns, facts, m, st, Went { mir: true, mach: true }),
{
    let (c, t) = (z.t.cuts@[i], tab(z.t));
    let f = z.t.sites@[x.t as int].f as nat;
    assert(sizes(t, c, x, m, st)) by { reveal(calls); }
    assert forall|w: Side, we: We, n: (nat, nat)| #[trigger] runs(z, w, we, n) implies seg(w, inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f), ns, facts, m, st, Went { mir: true, mach: true }) by {
        let (inv, hy, g) = (inv_of(z.t, we, w), hy_of(z.t, we, f), gl(z, f));
        assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mac_ok(w, g, ns, m, b, p) && #[trigger] mir_ok(ns, st, b, v, p) && facts_ok(ns, b.q, facts) && hy(b) implies inv(p) by {
            lemma_sane(t, we, w, f, ns, m, b, p);
            assert(parts(t, c, x, ns, b.q, m, st)) by { reveal(calls); }
            assert(ended(t, we, w, f, ns, facts, m, st, b, v, p));
            if !sunk(p.c.stk) {
                thm_enter(t, we, w, c, x, ns, facts, m, st, b, v, p);
                assert(stands_at(z.t, we, w, i, b_in(t, x, ns, m, st, b, v, p), v_next(v, x.ps2@), p));
            }
        }
        lemma_seg_arrive(w, inv, hy, g, ns, facts, m, st);
    }
    reveal(led);
}

/// Every call of `funs[f]` has a state after the return.
pub open spec fn all_back(t: Tb, f: nat) -> bool { forall|k: int| 0 <= k < t.sites@.len() && (#[trigger] t.sites@[k]).to == f ==> t.rets@[k] is Some }

pub open spec fn rt_of(t: Tb) -> Seq<Rets> { Seq::new(t.rets@.len(), |k: int| t.rets@[k]->Some_0) }

/// **The node returns.**
pub proof fn thm_led_ret(z: Wk, f: nat, a0: Arena, a1: Arena, a2: Arena, f0: Seq<Fact>, m0: MS, st: SSt, m1: MS, ls: Seq<SL>, y: Mw, cs: Seq<Ck>, ty: Ty, h: Went)
    requires
        m0.pc != OUT,
        tb_ok(z), all_back(z.t, f), ext(a0, a1), ext(a1, a2), facts_in(a0.ns@, f0), st_in(a0.ns@, st), ms_in(a1.ns@, gl(z, f).stk, m1), steps(gl(z, f), f0, a0.ns@, m0, a1.ns@, m1, Go::Ret, ls),
        forall|w: Side| w.m == *z.c.m && z.rd.sees(z.c, w) ==> #[trigger] mir_rets(w, a1.ns@, f0, st, a2.ns@, y, cs, ty), gives(tab(z.t), f, a2.ns@, y.facts@, m1, y.st, cs),
    ensures led(z, f, a0.ns@, f0, m0, st, h),
{
    let (t, rt, n) = (tab(z.t), rt_of(z.t), z.t.cuts@.len());
    reveal(tb_ok);
    assert(rets_ok(t, f, rt)) by {
        assert forall|k: int| 0 <= k < rt.len() && t.sites[k].to == f implies takes(t.funs[t.sites[k].f as int], t.funs[f as int], t.sites[k], #[trigger] rt[k]) by { assert(z.t.sites@[k].to == f); assert(ret_ok(z, k)); }
    }
    assert forall|w: Side, we: We, n: (nat, nat)| #[trigger] runs(z, w, we, n) implies seg(w, inv_at(z.t, we, w, m0.pc, n), hy_at(z.t, we, f, m0.pc, n), gl(z, f), a0.ns@, f0, m0, st, h) by {
        let inv = inv_of(z.t, we, w);
        assert(all_set(t, w, f, rt)) by {
            assert forall|k: int| 0 <= k < rt.len() && t.sites[k].to == f implies ({ let y = #[trigger] rt[k]; mir_puts(w, y.r.a.ns@, y.r.facts@, y.st0, t.sites[k].dest, y.rs@, y.r.st) }) by { assert(z.t.sites@[k].to == f); assert(ret_ok(z, k)); }
        }
        assert forall|n: (nat, nat)| #[trigger] all_in(t, we, w, f, rt, inv, n) by {
            reveal(all_in);
            assert forall|k: int, b: Bk, v: Vw, p: Pt| 0 <= k < rt.len() && t.sites[k].to == f && #[trigger] at(t, we, w, rt[k].r, b, v, p) implies inv(p) by { assert(z.t.sites@[k].to == f); assert(stands_at(z.t, we, w, z.t.cuts@.len() + k, b, v, p)); }
        }
        thm_seg_ret(t, we, w, f, rt, inv, a0, a1, a2, f0, m0, st, m1, ls, y, cs, ty, h);
        lemma_seg_hy(z, f, w, we, a0.ns@, f0, m0, st, h);
    }
    reveal(led);
}

/// What the checks of the table show of a call of the runtime.
pub open spec fn lc_ok(z: Wk, l: Lc) -> bool {
    &&& stop_ok(z.t, l.c0) && stop_ok(z.t, l.y.c1) && l.y.c1.f == l.c0.f && pl_in(l.y.c1.a.ns@, l.y.d1) && l.to < z.t.cuts@.len()
    &&& row(*z.img, z.re, l.r, l.c0.m.pc) && (z.up || cold_ok(l.r))
}

/// What is asked of a system call and of `exit` beside `ef_seg_leaf::checked`.
pub open spec fn sends(m: MirCrate, r: Rou, ns: Seq<Node>, fs: Seq<Fact>, st: SSt, c: LCall, h: Went) -> bool {
    (h.mir && h.mach || forall|w: Side| w.m == m ==> #[trigger] sends_plain(w, r, c, ns, fs, st)) && (r is Exit ==> forall|w: Side| w.m == m ==> #[trigger] exits(w))
}

/// **The node is a call of a routine of the runtime.**
pub proof fn thm_led_leaf(z: Wk, i: int, a0: Arena, a2: Arena, f0: Seq<Fact>, m: MS, st: SSt, c: LCall, f2: Seq<Fact>, st2: SSt, x: Way, h: Went)
    requires
        m.pc != OUT,
        0 <= i < z.t.leafs@.len(), lc_ok(z, z.t.leafs@[i]), ext(a0, a2), ms_in(a0.ns@, gl(z, z.t.leafs@[i].c0.f as nat).stk, m),
        forall|w: Side| w.m == *z.c.m && z.rd.sees(z.c, w) ==> #[trigger] leaf_block(w, a0.ns@, f0, st, leaf_is(z.t.leafs@[i].r), c, a2.ns@, f2, st2),
        checked(*z.c.m, tab(z.t), z.t.leafs@[i].r, a2.ns@, f2, m, st2, c, x), sends(*z.c.m, z.t.leafs@[i].r, a2.ns@, f2, st2, c, h),
        x.c0 == z.t.leafs@[i].c0, x.c2 == z.t.cuts@[z.t.leafs@[i].to as int],
    ensures led(z, z.t.leafs@[i].c0.f as nat, a0.ns@, f0, m, st, h),
{
    let (l, t) = (z.t.leafs@[i], tab(z.t));
    let (r, f) = (l.r, l.c0.f as nat);
    assert forall|w: Side, we: We, n: (nat, nat)| #[trigger] runs(z, w, we, n) implies seg(w, inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f), a0.ns@, f0, m, st, h) by {
        let inv = inv_of(z.t, we, w);
        assert(leaf_block(w, a0.ns@, f0, st, leaf_is(r), c, a2.ns@, f2, st2));
        reveal(leaf_block);
        let (bd, k, n1, f1) = choose|bd: Body, k: BasicBlock, n1: Seq<Node>, f1: Seq<Fact>| #[trigger] ends_so(w, bd, k, a0.ns@, f0, st, n1, f1, leaf_is(r), c, a2.ns@, f2, st2);
        assert(sends_plain(w, r, c, a2.ns@, f2, st2) || crate::ef_routine::spill_ok(w, inv, h));
        if r is Exit { assert(exits(w)); } else {
            assert(holds_at(t, we, w, x.c2, inv)) by {
                reveal(holds_at);
                assert forall|p: Pt| #[trigger] ends_at(t, we, w, x.c2, p) implies inv(p) by {
                    let (b, v) = choose|b: Bk, v: Vw| #[trigger] at(t, we, w, x.c2, b, v, p);
                    assert(stands_at(z.t, we, w, l.to as int, b, v, p));
                }
            }
        }
        thm_seg_leaf(w, t, we, inv, h, z.re, r, bd, k, a0, a2, f0, st, n1, f1, st2, f2, st2, m, c, x);
        lemma_seg_hy(z, f, w, we, a0.ns@, f0, m, st, h);
    }
    reveal(led);
}

// ---- the end ----

/// **The machine has returned, and MIR does.**
pub proof fn thm_led_out(z: Wk, f: nat, a1: Arena, a2: Arena, f0: Seq<Fact>, m: MS, st: SSt, y: Mw, cs: Seq<Ck>, ty: Ty, h: Went)
    requires
        tb_ok(z), all_back(z.t, f), ext(a1, a2), ms_in(a1.ns@, gl(z, f).stk, m), m.pc == OUT, h.mach, sp_up(a1.ns@, m),
        forall|w: Side| w.m == *z.c.m && z.rd.sees(z.c, w) ==> #[trigger] mir_rets(w, a1.ns@, f0, st, a2.ns@, y, cs, ty), gives(tab(z.t), f, a2.ns@, y.facts@, m, y.st, cs),
    ensures led(z, f, a1.ns@, f0, m, st, h),
{
    let (t, rt, nc) = (tab(z.t), rt_of(z.t), z.t.cuts@.len());
    reveal(tb_ok);
    lemma_rets_ok(z, f);
    assert forall|w: Side, we: We, n: (nat, nat)| #[trigger] runs(z, w, we, n) implies seg(w, inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f), a1.ns@, f0, m, st, h) by {
        let (inv, hy, g) = (inv_at(z.t, we, w, m.pc, n), hy_at(z.t, we, f, m.pc, n), gl(z, f));
        lemma_all_set(z, f, w);
        lemma_hy(z, f, w, we);
        assert(all_in(t, we, w, f, rt, inv, n)) by {
            reveal(all_in);
            assert forall|k: int, b: Bk, v: Vw, p: Pt| 0 <= k < rt.len() && t.sites[k].to == f && #[trigger] at(t, we, w, rt[k].r, b, v, p) && p.c.stk.len() <= n.0 && p.k == n.1 implies inv(p) by {
                assert(z.t.sites@[k].to == f);
                assert(stands_at(z.t, we, w, nc + k, b, v, p));
            }
        }
        assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mac_ok(w, g, a1.ns@, m, b, p) && #[trigger] mir_ok(a1.ns@, st, b, v, p) && facts_ok(a1.ns@, b.q, f0) && hy(b) implies goal(w, inv, p, h) by {
            assert(hy_of(z.t, we, f)(b));
            assert(to_pc(m, OUT) == m);
            lemma_up(w, g, a1.ns@, m, b, p);
            lemma_ret_pair(t, we, w, f, rt, inv, a1, a2, m, f0, st, y, cs, ty, b, v, p, h, n);
        }
        reveal(seg);
    }
    reveal(led);
}

/// `rsp` is one word above the return address.
pub open spec fn sp_up(ns: Seq<Node>, m: MS) -> bool { forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(ns, q, m.g@[4]) == wrap(q.vars[V_RSP as int] + 8) }

proof fn lemma_up(w: Side, g: Gl, ns: Seq<Node>, m: MS, b: Bk, p: Pt)
    requires mac_ok(w, g, ns, m, b, p), m.pc == OUT, sp_up(ns, m),
    ensures p.s.rip == b.lay.ret, p.s.gpr[4] == wrap(b.lay.rsp + 8),
{
    assert(p.s.gpr[4] == val(ns, b.q, m.g@[4]));
}

proof fn lemma_rets_ok(z: Wk, f: nat)
    requires tb_ok(z), all_back(z.t, f),
    ensures rets_ok(tab(z.t), f, rt_of(z.t)),
{
    reveal(tb_ok);
    let (t, rt) = (tab(z.t), rt_of(z.t));
    assert forall|k: int| 0 <= k < rt.len() && t.sites[k].to == f implies takes(t.funs[t.sites[k].f as int], t.funs[f as int], t.sites[k], #[trigger] rt[k]) by { assert(z.t.sites@[k].to == f); assert(ret_ok(z, k)); }
}

proof fn lemma_all_set(z: Wk, f: nat, w: Side)
    requires tb_ok(z), all_back(z.t, f), w.m == *z.c.m,
    ensures all_set(tab(z.t), w, f, rt_of(z.t)),
{
    reveal(tb_ok);
    let (t, rt) = (tab(z.t), rt_of(z.t));
    assert forall|k: int| 0 <= k < rt.len() && t.sites[k].to == f implies ({ let y = #[trigger] rt[k]; mir_puts(w, y.r.a.ns@, y.r.facts@, y.st0, t.sites[k].dest, y.rs@, y.r.st) }) by { assert(z.t.sites@[k].to == f); assert(ret_ok(z, k)); }
}

pub open spec fn idles(z: Wk, i: int) -> bool { z.idle matches Some(k) && k == i }

/// The pairs at the places that the table goes on from.
pub open spec fn rel_on(z: Wk, we: We, w: Side) -> spec_fn(Pt) -> bool { |p: Pt| exists|i: int, b: Bk, v: Vw| #[trigger] stands_at(z.t, we, w, i, b, v, p) && !idles(z, i) }

/// **The walk went from every cut and from every return**, the idle one apart. Where the machine has returned already it stands still, and there is no such place in a table with an idle one.
pub open spec fn all_led(z: Wk) -> bool {
    &&& forall|i: int| 0 <= i < z.t.cuts@.len() + z.t.rets@.len() && !idles(z, i) ==> (#[trigger] stop_at(z.t, i) matches Some(c) ==> led_from(z, c))
    &&& z.idle is Some ==> forall|i: int| #[trigger] stop_at(z.t, i) matches Some(c) ==> c.m.pc != OUT
}

/// The walk went from `c`, over a larger arena and with the facts that the cut's places may be read.
/// `m1`: the cut's state, with what else of the frame is to be read (`ef_raw`).
pub open spec fn led_from(z: Wk, c: Stop) -> bool { exists|a1: Arena, f1: Seq<Fact>, m1: MS| #[trigger] opens(z, c, a1, f1, m1) && led(z, c.f as nat, a1.ns@, f1, m1, c.st, first(c.m.pc)) }

pub open spec fn opens(z: Wk, c: Stop, a1: Arena, f1: Seq<Fact>, m1: MS) -> bool { stop_ok(z.t, c) && crate::ef_raw::raised(a1.ns@, gl(z, c.f as nat).stk, c.m, m1) && ext(c.a, a1) && crate::ef_cans::rds_told(c.a.ns@, c.cans@, a1.ns@, c.facts@, f1) }

pub open spec fn first(pc: u64) -> Went { Went { mir: false, mach: pc == OUT } }

/// Then the relation is one of the simulation: from each of its pairs the runs go on to another or end together (`ef_known::taken_up`, its first half).
/// `inv`: the whole relation, which has this table's, or all of it that is not at the idle place and what the runs go on in from there.
pub proof fn theorem_led(z: Wk, w: Side, we: We, inv: spec_fn(Pt) -> bool, p: Pt)
    requires
        all_led(z), run_of(z, w, we), rel_on(z, we, w)(p), forall|q: Pt| #[trigger] inv_of(z.t, we, w)(q) ==> inv(q),
    ensures goal(w, inv, p, Went { mir: false, mach: false }),
    decreases p.c.stk.len(),
{
    let (i, b, v) = choose|i: int, b: Bk, v: Vw| #[trigger] stands_at(z.t, we, w, i, b, v, p) && !idles(z, i);
    let c = stop_at(z.t, i)->Some_0;
    let whole = inv;
    let (h, n) = (first(c.m.pc), (b.low.len(), p.k));
    let (inv, hy, g) = (inv_at(z.t, we, w, c.m.pc, n), hy_at(z.t, we, c.f as nat, c.m.pc, n), gl(z, c.f as nat));
    assert(led_from(z, c));
    let (a1, f1, m1) = choose|a1: Arena, f1: Seq<Fact>, m1: MS| #[trigger] opens(z, c, a1, f1, m1) && led(z, c.f as nat, a1.ns@, f1, m1, c.st, h);
    assert(m1.pc == c.m.pc) by { reveal(crate::ef_raw::raised); }
    assert(runs(z, w, we, n));
    assert(seg(w, inv, hy, g, a1.ns@, f1, m1, c.st, h)) by { reveal(led); }
    reveal(at);
    assert(mir_ok(c.a.ns@, c.st, b, v, p));
    lemma_aligned(w, g, c.a.ns@, c.m, b, p);
    crate::ef_seg::lemma_mac_ext(w, g, c.a, a1, c.m, b, p);
    assert(b.q.mem == p.s.mem) by { reveal(begun); }
    crate::ef_raw::lemma_raised(w, g, a1.ns@, c.m, m1, b, p);
    crate::ef_seg::lemma_mir_ext(c.a, a1, c.st, b, v, p);
    crate::tv_cut::lemma_facts_ext(c.a, a1, c.facts@);
    assert(facts_ok(c.a.ns@, b.q, c.facts@) && crate::ef_cans::rds_ok(c.a.ns@, b.q, c.cans@, b.q));
    assert(facts_ok(a1.ns@, b.q, c.facts@));
    assert(facts_ok(a1.ns@, b.q, f1));
    assert(hy(b));
    assert(goal(w, inv, p, h)) by { reveal(seg); }
    if c.m.pc == OUT {
        assert forall|p1: Pt| #[trigger] inv(p1) implies p1.k == p.k && goal(w, whole, p1, Went { mir: false, mach: false }) by {
            assert(p1.c.stk.len() < p.c.stk.len());
            assert(z.idle is None) by { assert(stop_at(z.t, i) is Some); }
            let (i1, b1, v1) = choose|i: int, b: Bk, v: Vw| #[trigger] stands_at(z.t, we, w, i, b, v, p1);
            assert(stands_at(z.t, we, w, i1, b1, v1, p1) && !idles(z, i1));
            theorem_led(z, w, we, whole, p1);
        }
        lemma_then(w, whole, inv, p, Went { mir: false, mach: false });
    } else { crate::ef_go::lemma_goal_wide(w, inv, whole, p, h); }
}

} // verus!
