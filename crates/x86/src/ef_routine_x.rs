//! **The check of a call of one of the runtime's routines** (docs/x86/calls.md §2.5, stage E7), and what it proves: `thm_routine`, for every pair at the block, the goal of the simulation.
//! `rou_x` decides what `ef_routine`'s theorems ask of the terms. That the image has the routine there (`row`) comes from the check of the image's bytes; that no byte sent is part of a
//! pointer (`sent_if`) is not decided here and stays a hypothesis of the runs.
#[cfg(verus_keep_ghost)]
use crate::ef_act::Tab;
#[cfg(verus_keep_ghost)]
use crate::ef_args::*;
use crate::ef_args::{int_x, word_x};
#[cfg(verus_keep_ghost)]
use crate::ef_callee::svs_in;
use crate::ef_callee::SV;
#[cfg(verus_keep_ghost)]
use crate::ef_cut::{Stop, We};
#[cfg(verus_keep_ghost)]
use crate::ef_go::{goal, Went};
use crate::ef_join::one_val;
#[cfg(verus_keep_ghost)]
use crate::ef_leafcall::{holds_at, Way};
#[cfg(verus_keep_ghost)]
use crate::ef_leaves_sys::{is_buf, sent_if};
use crate::ef_routine::*;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::Bk;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::{Ch, Pt, Side};
#[cfg(verus_keep_ghost)]
use crate::ef_state::SSt;
#[cfg(verus_keep_ghost)]
use crate::ef_toleaf::*;
use crate::ef_val::{Ck, CK};
#[cfg(verus_keep_ghost)]
use crate::ef_val::{cks_in, Vw};
#[cfg(verus_keep_ghost)]
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::mem_img::holds;
#[cfg(verus_keep_ghost)]
use crate::rt_al::{al_row, fr_row};
#[cfg(verus_keep_ghost)]
use crate::rt_code::{exit_code, sys6_code};
#[cfg(verus_keep_ghost)]
use crate::rt_re::{re_row, ze_row, ReTab};
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
#[cfg(verus_keep_ghost)]
use crate::step::env_ok;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{EFr, Mem, Pl};
use ctmir::sem_eff_leaf::Leaf;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::{panics, Tgt};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_sys as es;
use vstd::arithmetic::power2::*;
use vstd::prelude::*;

verus! {

/// The routine, and what the check needs to be told: `j`, that the alignment is 2^j; `nr`, the number of the system call, and `last`, the term of its last argument.
/// `Free`: `rt_free` itself, where `__rust_dealloc` was inlined; `recs`, the address of the records, which it is given.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Rou { Alloc { j: u32 }, Zeroed { y: u64, j: u32 }, Dealloc, Free { recs: u64 }, Realloc { y: (u64, u64, u64), j: u32 }, Sys { nr: u64, last: usize }, Exit }

pub open spec fn leaf_is(r: Rou) -> Leaf {
    match r { Rou::Alloc { .. } => Leaf::Alloc, Rou::Zeroed { .. } => Leaf::AllocZ, Rou::Dealloc | Rou::Free { .. } => Leaf::Dealloc, Rou::Realloc { .. } => Leaf::Realloc, Rou::Sys { .. } => Leaf::Syscall, Rou::Exit => Leaf::Exit }
}

/// `r` calls the routine that is the leaf `l`.
pub fn one_leaf(l: &Leaf, r: &Rou) -> (o: bool)
    ensures o ==> *l == leaf_is(*r),
{
    match (l, r) {
        (Leaf::Alloc, Rou::Alloc { .. }) | (Leaf::AllocZ, Rou::Zeroed { .. }) | (Leaf::Dealloc, Rou::Dealloc) | (Leaf::Dealloc, Rou::Free { .. }) | (Leaf::Realloc, Rou::Realloc { .. }) | (Leaf::Syscall, Rou::Sys { .. }) | (Leaf::Exit, Rou::Exit) => true,
        _ => false,
    }
}

/// The image has the routine at `pc`.
pub open spec fn row(img: Image, tab: ReTab, r: Rou, pc: u64) -> bool {
    match r {
        Rou::Alloc { .. } => al_row(img, tab, pc), Rou::Zeroed { y, .. } => ze_row(img, tab, pc, y), Rou::Dealloc => fr_row(img, tab, pc, false), Rou::Free { recs } => fr_row(img, tab, pc, true) && recs == tab.recs, Rou::Realloc { y, .. } => re_row(img, tab, pc, y),
        Rou::Sys { .. } => holds(img, pc, sys6_code()), Rou::Exit => holds(img, pc, exit_code()),
    }
}

/// The bytes of stack below its return address that the routine uses.
pub open spec fn need_of(r: Rou) -> u64 { match r { Rou::Zeroed { .. } => 16, Rou::Realloc { .. } => 48, _ => 0 } }

/// The result, from rax's term `a` after the return.
pub open spec fn res_of(r: Rou, a: usize) -> Seq<Ck> {
    match r { Rou::Dealloc | Rou::Free { .. } => seq![], Rou::Sys { .. } => seq![Ck { n: 8, k: CK::Int(a) }], _ => seq![Ck { n: 8, k: CK::Word(a) }] }
}

pub open spec fn aligned(ns: Seq<Node>, fs: Seq<Fact>, x: usize, j: u32) -> bool { j <= 40 && pow2(j as nat) <= u64::MAX && known_as(ns, fs, x, pow2(j as nat) as u64) }

/// The code's number is that of the argument, as 32 bits.
pub open spec fn low_same(ns: Seq<Node>, fs: Seq<Fact>, x: usize, y: usize) -> bool { forall|q: Rho| #[trigger] facts_ok(ns, q, fs) ==> val(ns, q, x) % 0x1_0000_0000 == val(ns, q, y) % 0x1_0000_0000 }

/// **What the check of the arguments shows.** `k`: how far below the entry's rsp the return address is.
#[verifier::opaque]
pub open spec fn rou_ok(ns: Seq<Node>, fs: Seq<Fact>, m: MS, a: Seq<SV>, k: u64, r: Rou) -> bool {
    let g = m.g@;
    match r {
        Rou::Alloc { j } | Rou::Zeroed { j, .. } => a.len() == 2 && passes(ns, fs, a[0], false, g[7]) && passes(ns, fs, a[1], false, g[6]) && aligned(ns, fs, g[6], j),
        Rou::Dealloc => gives(ns, fs, a, m, false, 0),
        Rou::Free { recs } => gives(ns, fs, a, m, true, recs),
        Rou::Realloc { j, .. } => a.len() == 4 && passes(ns, fs, a[0], true, g[7]) && passes(ns, fs, a[1], false, g[6]) && passes(ns, fs, a[2], false, g[2]) && passes(ns, fs, a[3], false, g[1]) && aligned(ns, fs, g[2], j),
        Rou::Sys { nr, last } => k >= 16 && nr != es::nr_exit() && sys_args(ns, fs, m, a, k, nr, last),
        Rou::Exit => k >= 16 && a.len() == 1 && exists|y: usize| is_int(a[0], 4, y) && #[trigger] low_same(ns, fs, g[7], y),
    }
}

/// **A block of MIR that calls a routine, the machine at its first instruction, meets the goal.**
#[verifier::spinoff_prover]
pub proof fn thm_routine(w: Side, t: Tab, we: We, inv: spec_fn(Pt) -> bool, g: Went, tab: ReTab, r: Rou, ns: Seq<Node>, fs: Seq<Fact>, m: MS, st: SSt, c: LCall, x: Way, b: Bk, v: Vw, p: Pt, ch1: Ch,
    mem: Mem, fr: EFr, tg: Tgt, d: Pl)
    requires
        near(w, t, we, leaf_is(r), ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d), rou_ok(ns, fs, m, c.args@, x.k, r), row(we.img, tab, r, x.c0.m.pc), x.need == need_of(r),
        we.heap, we.kn.recs == wrap(we.base + tab.recs), env_ok(w.z.e),
        if r is Exit { !panics(w.m.insts@[tg.j as int]) } else {
            there(w, t, we, leaf_is(r), ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d) && holds_at(t, we, w, x.c2, inv) && x.y.cs == res_of(r, x.c1.m.g@[0]) && x.y.n == res_of(r, 0).len() * 8
        },
        r matches Rou::Sys { nr, .. } ==> sent_if(mem, nr as nat, tg.vs),
    ensures goal(w, inv, p, g),
{
    reveal(rou_ok);
    match r {
        Rou::Alloc { j } => { thm_alloc(w, t, we, inv, g, tab, None, j as nat, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d); },
        Rou::Zeroed { y, j } => { thm_alloc(w, t, we, inv, g, tab, Some(y), j as nat, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d); },
        Rou::Dealloc => { assert(gives(ns, fs, c.args@, m, false, tab.recs)); thm_dealloc(w, t, we, inv, g, tab, false, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d); },
        Rou::Free { recs } => { thm_dealloc(w, t, we, inv, g, tab, true, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d); },
        Rou::Realloc { y, j } => { thm_realloc(w, t, we, inv, g, tab, y, j as nat, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d); },
        Rou::Sys { nr, last } => { thm_sys(w, t, we, inv, g, nr, last, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d); },
        Rou::Exit => {
            let y = choose|y: usize| is_int(c.args@[0], 4, y) && #[trigger] low_same(ns, fs, m.g@[7], y);
            thm_exit(w, t, we, inv, g, y, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d);
        },
    }
}

// ---- deciding it ----

pub fn passes_x(a: &Arena, fs: &Vec<Fact>, x: &SV, ptr: bool, y: usize) -> (r: bool)
    requires a.wf(), facts_in(a.ns@, fs@), a.has(y), cks_in(a.ns@, x.cs@),
    ensures r ==> passes(a.ns@, fs@, *x, ptr, y),
{
    let t = match if ptr { word_x(x) } else { int_x(x, 8) } { Some(t) => t, None => return false };
    proof { assert(crate::ef_val::ck_in(a.ns@, x.cs@[0])); }
    let r = one_val(a, fs, t, y);
    proof { if r { assert(one(a.ns@, fs@, t, y)); } }
    r
}

pub fn known_x(a: &Arena, fs: &Vec<Fact>, x: usize, k: u64) -> (r: bool)
    requires a.wf(), facts_in(a.ns@, fs@), a.has(x),
    ensures r ==> known_as(a.ns@, fs@, x, k),
{
    match known(a, fs, x) { Some(v) => v == k, None => false }
}

pub fn aligned_x(a: &Arena, fs: &Vec<Fact>, x: usize, j: u32) -> (r: bool)
    requires a.wf(), facts_in(a.ns@, fs@), a.has(x),
    ensures r ==> aligned(a.ns@, fs@, x, j),
{
    if j > 40 { return false; }
    proof {
        lemma_pow2_strictly_increases(j as nat, 64);
        lemma2_to64_rest();
        vstd::bits::lemma_u64_shl_is_mul(1, j as u64);
    }
    known_x(a, fs, x, 1u64 << (j as u64))
}

/// Argument `i` of a system call (`sys_pass`).
fn sys_pass_x(a: &Arena, fs: &Vec<Fact>, m: &MS, args: &Vec<SV>, nr: u64, last: usize, i: usize) -> (r: bool)
    requires a.wf(), facts_in(a.ns@, fs@), m.g@.len() == 16, forall|j: int| 0 <= j < 16 ==> #[trigger] m.g@[j] < a.ns@.len(), a.has(last), args@.len() == 7, i < 6, svs_in(a.ns@, args@),
    ensures r ==> sys_pass(a.ns@, fs@, *m, args@, nr, last, i as int),
{
    let y = if i == 5 { last } else { m.g[if i == 0 { 6 } else if i == 1 { 2 } else if i == 2 { 1 } else if i == 3 { 8 } else { 9 }] };
    let b = if nr == 0 || nr == 1 || nr == 5 || nr == 228 || nr == 49 || nr == 257 { i == 1 } else if nr == 54 { i == 3 } else if nr == 44 { i == 1 || i == 4 }
        else if nr == 45 { i == 1 || i == 4 || i == 5 } else if nr == 271 { i == 0 || i == 2 } else { nr == 318 && i == 0 };
    proof { assert(b == is_buf(nr as nat, i as int)); assert(cks_in(a.ns@, args@[i + 1].cs@)); }
    passes_x(a, fs, &args[i + 1], b, y)
}

fn slot_x(m: &MS, k: u64, last: usize) -> (r: bool)
    ensures r ==> slot_at(*m, k, last),
{
    if k < 8 { return false; }
    let mut j: usize = 0;
    while j < m.stk.len()
        invariant j <= m.stk@.len(), k >= 8,
        decreases m.stk@.len() - j,
    {
        if m.stk[j].off == k - 8 && m.stk[j].n == 8 && m.stk[j].t == last { return true; }
        j += 1;
    }
    false
}

/// **`rou_ok` decided.**
pub fn rou_x(a: &Arena, fs: &Vec<Fact>, Ghost(stk): Ghost<u64>, m: &MS, args: &Vec<SV>, k: u64, r: Rou) -> (o: bool)
    requires a.wf(), facts_in(a.ns@, fs@), ms_in(a.ns@, stk, *m), svs_in(a.ns@, args@),
    ensures o ==> rou_ok(a.ns@, fs@, *m, args@, k, r),
{
    proof {
        reveal(rou_ok);
        assert forall|i: int| 0 <= i < args@.len() implies cks_in(a.ns@, (#[trigger] args@[i]).cs@) by {}
        assert(a.has(m.g@[7]) && a.has(m.g@[6]) && a.has(m.g@[2]) && a.has(m.g@[1]));
    }
    match r {
        Rou::Alloc { j } | Rou::Zeroed { j, .. } => args.len() == 2 && passes_x(a, fs, &args[0], false, m.g[7]) && passes_x(a, fs, &args[1], false, m.g[6]) && aligned_x(a, fs, m.g[6], j),
        Rou::Dealloc => args.len() == 3 && passes_x(a, fs, &args[0], true, m.g[7]) && passes_x(a, fs, &args[1], false, m.g[6]) && passes_x(a, fs, &args[2], false, m.g[2]),
        Rou::Free { recs } => args.len() == 3 && passes_x(a, fs, &args[0], true, m.g[6]) && passes_x(a, fs, &args[1], false, m.g[2]) && passes_x(a, fs, &args[2], false, m.g[1]) && known_x(a, fs, m.g[7], recs),
        Rou::Realloc { j, .. } => args.len() == 4 && passes_x(a, fs, &args[0], true, m.g[7]) && passes_x(a, fs, &args[1], false, m.g[6]) && passes_x(a, fs, &args[2], false, m.g[2])
            && passes_x(a, fs, &args[3], false, m.g[1]) && aligned_x(a, fs, m.g[2], j),
        Rou::Sys { nr, last } => {
            if k < 16 || nr == 231 || args.len() != 7 || last >= a.ns.len() || !slot_x(m, k, last) || !passes_x(a, fs, &args[0], false, m.g[7]) || !known_x(a, fs, m.g[7], nr) { return false; }
            let mut i: usize = 0;
            while i < 6
                invariant
                    i <= 6, a.wf(), facts_in(a.ns@, fs@), ms_in(a.ns@, stk, *m), a.has(last), args@.len() == 7, svs_in(a.ns@, args@),
                    forall|l: int| 0 <= l < i ==> #[trigger] sys_pass(a.ns@, fs@, *m, args@, nr, last, l),
                decreases 6 - i,
            {
                if !sys_pass_x(a, fs, m, args, nr, last, i) { return false; }
                i += 1;
            }
            true
        },
        Rou::Exit => {
            if k < 16 || args.len() != 1 { return false; }
            let y = match int_x(&args[0], 4) { Some(y) => y, None => return false };
            proof { assert(crate::ef_val::ck_in(a.ns@, args@[0].cs@[0])); }
            low_x(a, fs, m.g[7], y)
        },
    }
}

/// The two terms have one value, or `x` is the low half of `y` or `y` that of `x`.
fn low_x(a: &Arena, fs: &Vec<Fact>, x: usize, y: usize) -> (r: bool)
    requires a.wf(), facts_in(a.ns@, fs@), a.has(x), a.has(y),
    ensures r ==> low_same(a.ns@, fs@, x, y),
{
    let (x1, y1) = (strip(a, x), strip(a, y));
    one_val(a, fs, x1, y1)
}

/// Without a cut to 32 bits.
fn strip(a: &Arena, x: usize) -> (r: usize)
    requires a.wf(), a.has(x),
    ensures a.has(r), forall|q: Rho| #[trigger] val(a.ns@, q, x) % 0x1_0000_0000 == val(a.ns@, q, r) % 0x1_0000_0000,
{
    proof { assert(node_ok(a.ns@[x as int], x as int)); }
    match a.ns[x] { Node::Low(4, z) => { proof { assert(bmod(4) == 0x1_0000_0000) by { lemma2_to64(); lemma2_to64_rest(); } } z }, _ => x }
}

} // verus!
