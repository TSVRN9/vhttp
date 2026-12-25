//! **The runtime's routines as leaves** (docs/x86/calls.md §2.5, stage E7): from what a cut at a routine's first instruction gives (`ef_stand::enters_leaf`) and the
//! row of its code to what the leaf rule asks for (`ef_leafcall::did`), or to MIR's leaving the call undefined.
use crate::ef_cut::We;
#[cfg(verus_keep_ghost)]
use crate::ef_leaf::{ptrs_kept, whole_objs};
#[cfg(verus_keep_ghost)]
use crate::ef_leafcall::mid_pt;
#[cfg(verus_keep_ghost)]
use crate::ef_left::{below, left, may_stir};
use crate::ef_piece::Mid;
#[cfg(verus_keep_ghost)]
use crate::ef_piece::{moves, served};
#[cfg(verus_keep_ghost)]
use crate::ef_piece_heap::*;
#[cfg(verus_keep_ghost)]
use crate::ef_re::enters_ef;
use crate::ef_seg::Bk;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::follows;
use crate::ef_sim::{How, Pt, Side};
use crate::ef_stand::*;
#[cfg(verus_keep_ghost)]
use crate::ef_stir::{stays, stirs, writables};
use crate::ef_val::Vw;
use crate::eff_abi::Lie;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::{heap_base, low, mem_rep, ptr_rep};
#[cfg(verus_keep_ghost)]
use crate::rt_al::{al_row, fr_a, fr_n, fr_p, fr_row};
#[cfg(verus_keep_ghost)]
use crate::rt_re::{enters_at, frame, re_row, restored, ze_row};
use crate::rt_re::ReTab;
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, wrap};
use ctmir::mir::Ty;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{enc_pv, Er, Uk};
use ctmir::sem_eff::{EEnv, AB, EV, PV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::{leaf, num_arg, ptr_arg, LRes};
use ctmir::sem_eff_leaf::Leaf;
use ctmir::sem_eff_run::Tgt;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// What a routine leaves: both sides, where the machine has the objects now, the result, and the way.
pub ghost struct Got { pub m1: Mid, pub l1: Lie, pub bs: Seq<AB>, pub h: How }

/// It is what the leaf rule asks for (`ef_leafcall::did`).
pub open spec fn does(w: Side, we: We, need: u64, l: Leaf, v: Vw, pm: Pt, tg: Tgt, rt: Ty, g: Got) -> bool {
    served(w, mid_of(pm), tg, l, rt, g.m1, g.bs, g.h) && g.h.b >= 1 && left(we, need, v.l, pm, g.l1, mid_pt(pm, g.m1)) && (l is Dealloc ==> crate::ef_olds::gentle(we.kn, pm, mid_pt(pm, g.m1))) && (l is Alloc || l is AllocZ ==> crate::ef_olds::gains(we.kn, need, pm, mid_pt(pm, g.m1)))
}

/// MIR leaves the call undefined, in every environment that goes on as the run did.
pub open spec fn halts(w: Side, l: Leaf, pm: Pt, tg: Tgt, rt: Ty, u: Uk) -> bool {
    forall|e: EEnv| #[trigger] follows(w.fx, e, pm.ch, pm.c.io) ==> leaf(w.m, e, pm.c.mem, pm.c.io, l, tg.g, tg.vs, rt) == LRes::Err(Er::Ub(u))
}

/// Argument `i` is the number `x`, or no number at all.
pub open spec fn num_in(vs: Seq<EV>, i: int, x: u64) -> bool { 0 <= i < vs.len() && (num_arg(vs[i]) == Ok::<nat, Er>(x as nat) || num_arg(vs[i]) == Err::<nat, Er>(Er::Ub(Uk::Invalid))) }

/// Argument `i` is a pointer that `x` stands for, or one to nothing, or none at all.
pub open spec fn ptr_in(we: We, v: Vw, vs: Seq<EV>, i: int, x: u64) -> bool {
    0 <= i < vs.len() && match ptr_arg(vs[i]) { Ok(p) => p.prov is None || ptr_rep(we.kn, v.mem, v.l, p, x as nat), Err(r) => r == Er::Ub(Uk::Invalid) }
}

proof fn lemma_run_none(z: crate::mem_run::Fix, s: crate::state::MState, k: nat)
    ensures ({ let r = crate::step::run(z.ctx, z.e, s, z.ret, z.rsp0, k, 0); r.calls.len() == 0 && (r.end == crate::step::End::Returned(s) || r.end == crate::step::End::Running(s)) }),
{
    hide(crate::step::step);
}

proof fn lemma_leads_at(z: crate::mem_run::Fix, s: crate::state::MState, k: nat, s2: crate::state::MState, tr: Seq<crate::state::Leak>, cs: Seq<(crate::state::MState, crate::state::MState)>, m: nat, n: nat)
    requires crate::rt_more::leads(z, s, k, s2, tr, cs, m),
    ensures ({
        let (r1, r2) = (crate::step::run(z.ctx, z.e, s, z.ret, z.rsp0, k, n + m), crate::step::run(z.ctx, z.e, s2, z.ret, z.rsp0, k + cs.len(), n));
        r1.end == r2.end
    }),
{
    hide(crate::step::run);
    reveal(crate::rt_more::leads);
}

/// The routine did something: `rsp` is another.
pub proof fn lemma_moved(w: Side, a: Mid, b: Mid, h: How)
    requires moves(w, a, b, h), a.s.gpr[4] != b.s.gpr[4],
    ensures h.b >= 1,
{
    hide(crate::step::run);
    if h.b == 0 {
        let z = w.z;
        lemma_run_none(z, a.s, a.k);
        lemma_run_none(z, b.s, a.k + h.cs.len());
        lemma_leads_at(z, a.s, a.k, b.s, h.tr, h.cs, h.b, 0);
        assert(0nat + h.b == 0nat);
        assert(false);
    }
}

/// More may have been written than was.
pub proof fn lemma_stir_wide(hp: u64, d: spec_fn(int) -> bool, d2: spec_fn(int) -> bool, s: crate::state::MState, g: crate::state::MState)
    requires stirs(hp, true, d, s, g), forall|x: int| #[trigger] d(x) ==> d2(x),
    ensures stirs(hp, true, d2, s, g),
{
    reveal(stirs);
}

/// The machine's part of them.
#[verifier::spinoff_prover]
proof fn lemma_enters_at(we: We, w: Side, need: u64, sym: u64, b: Bk, v: Vw, p: Pt)
    requires enters_leaf(we, w, need, b, v, p), p.s.rip == wrap(we.base + sym),
    ensures enters_at(we.img, w.z, lay_leaf(we, need, b, p), need, p.s, sym),
{
    hide(mem_rep);
    hide(crate::ef_realloc::clear);
    hide(crate::elf::loaded);
    crate::mem_run::lemma_le_max(p.s.mem, p.s.gpr[4]);
    assert(crate::rt_mid::seated(we.img, lay_leaf(we, need, b, p), need, p.s, 0, seq![], seq![]));
}

/// The hypotheses of the allocator's rows.
#[verifier::spinoff_prover]
proof fn lemma_enters_heap(we: We, w: Side, tab: ReTab, need: u64, sym: u64, b: Bk, v: Vw, p: Pt)
    requires enters_leaf(we, w, need, b, v, p), we.heap, we.kn.recs == wrap(we.base + tab.recs), p.s.rip == wrap(we.base + sym),
    ensures enters_ef(we.img, tab, w.z, lay_leaf(we, need, b, p), need, p.s, sym, we.kn, p.c.mem, v.l, heap_base()), tally(p.ch, p.c.mem),
{
    hide(mem_rep);
    hide(enters_at);
    lemma_enters_at(we, w, need, sym, b, v, p);
}

/// What the rows leave is what the leaf rule wants.
#[verifier::spinoff_prover]
proof fn lemma_left(we: We, w: Side, need: u64, b: Bk, v: Vw, pm: Pt, m1: Mid, l1: Lie, l: Leaf, tg: Tgt, rt: Ty, bs: Seq<AB>, h: How)
    requires
        enters_leaf(we, w, need, b, v, pm), we.heap, served(w, mid_of(pm), tg, l, rt, m1, bs, h), tied(we.kn, l1, heap_base() as int, m1), ptrs_stay(we.kn, pm.c.mem, v.l, m1.mem, l1),
        restored(lay_leaf(we, need, b, pm), pm.s, m1.s), stirs(we.kn.recs, true, frame(pm.s.gpr[4], need), pm.s, m1.s), stays(pm.c.mem, v.l, m1.mem, l1), m1.mem != pm.c.mem, m1.ch.nu == pm.ch.nu,
        l is Dealloc ==> need == 0 && crate::ef_ours::lasting(we.kn, pm.s.mem, m1.s.mem),
        l is Alloc || l is AllocZ ==> crate::ef_ours::grown(we.kn, pm.s.mem, m1.s.mem, frame(pm.s.gpr[4], need), m1.s.gpr[0], pm.s.gpr[7]),
    ensures does(w, we, need, l, v, pm, tg, rt, Got { m1, l1, bs, h }),
{
    hide(mem_rep);
    hide(whole_objs);
    hide(low);
    hide(stays);
    hide(ptr_rep);
    hide(crate::ef_one::lone);
    hide(crate::ef_realloc::clear);
    hide(crate::elf::loaded);
    hide(le_bytes);
    crate::mem_run::lemma_le_max(pm.s.mem, pm.s.gpr[4]);
    let r = pm.s.gpr[4];
    assert(m1.s.gpr[4] == r + 8);
    assert(moves(w, mid_of(pm), m1, h)) by { reveal(served); }
    lemma_moved(w, mid_of(pm), m1, h);
    let d2 = may_stir(r, need, pm.c.mem, v.l);
    assert forall|x: int| #[trigger] frame(r, need)(x) implies d2(x) by { assert(below(r, need)(x)); }
    lemma_stir_wide(we.kn.recs, frame(r, need), d2, pm.s, m1.s);
    assert(ptrs_kept(we.kn, pm.c.mem, v.l, m1.mem, l1));
    reveal(left);
    reveal(crate::ef_olds::gentle);
    reveal(crate::ef_olds::gains);
}

/// The result is the pointer that rax stands for.
pub open spec fn ptr_got(we: We, g: Got) -> bool { exists|q: PV| g.bs == #[trigger] enc_pv(q) && q.addr <= u64::MAX && ptr_rep(we.kn, g.m1.mem, g.l1, q, g.m1.s.gpr[0] as nat) }

/// **`__rust_alloc` and `__rust_alloc_zeroed`.**
#[verifier::spinoff_prover]
pub proof fn thm_does_alloc(w: Side, we: We, tab: ReTab, sym: u64, y: Option<u64>, b: Bk, v: Vw, pm: Pt, j: nat, tg: Tgt, rt: Ty) -> (r: Result<Got, Uk>)
    requires
        match y { None => al_row(we.img, tab, sym), Some(y) => ze_row(we.img, tab, sym, y) }, enters_leaf(we, w, if y is None { 0 } else { 16 }, b, v, pm), we.heap,
        we.kn.recs == wrap(we.base + tab.recs), pm.s.rip == wrap(we.base + sym), pm.s.gpr[6] == pow2(j), j <= 40,
        tg.vs.len() == 2, num_in(tg.vs, 0, pm.s.gpr[7]), num_in(tg.vs, 1, pm.s.gpr[6]),
    ensures ({
        let l = if y is None { Leaf::Alloc } else { Leaf::AllocZ };
        match r { Ok(g) => does(w, we, if y is None { 0 } else { 16 }, l, v, pm, tg, rt, g) && ptr_got(we, g), Err(u) => halts(w, l, pm, tg, rt, u) }
    }),
{
    hide(al_row);
    hide(ze_row);
    hide(enters_leaf);
    hide(num_arg);
    hide(mem_rep);
    hide(ptr_rep);
    hide(stays);
    hide(low);
    let l = if y is None { Leaf::Alloc } else { Leaf::AllocZ };
    let need = if y is None { 0u64 } else { 16 };
    let a = mid_of(pm);
    if num_arg(tg.vs[0]) is Err || num_arg(tg.vs[1]) is Err {
        assert forall|e: EEnv| #[trigger] follows(w.fx, e, pm.ch, pm.c.io) implies leaf(w.m, e, pm.c.mem, pm.c.io, l, tg.g, tg.vs, rt) == LRes::Err(Er::Ub(Uk::Invalid)) by {
            lemma_is_heap(w.m, e, a.mem, a.io, l, tg.g, tg.vs, rt);
        }
        return Err(Uk::Invalid);
    }
    lemma_enters_heap(we, w, tab, need, sym, b, v, pm);
    match thm_piece_alloc(w, we.img, tab, lay_leaf(we, need, b, pm), a, sym, y, we.kn, v.l, heap_base() as int, j, tg, rt) {
        None => Err(Uk::Alloc),
        Some((m1, l1, q, bs, h)) => {
            lemma_left(we, w, need, b, v, pm, m1, l1, l, tg, rt, bs, h);
            Ok(Got { m1, l1, bs, h })
        },
    }
}

/// A pointer that names no object points to no block.
proof fn lemma_no_prov(w: Side, a: Mid, l: Leaf, tg: Tgt, rt: Ty)
    requires
        l is Dealloc && tg.vs.len() == 3 || l is Realloc && tg.vs.len() == 4 && num_arg(tg.vs[3]) is Ok,
        ptr_arg(tg.vs[0]) matches Ok(q) && q.prov is None, num_arg(tg.vs[1]) is Ok, num_arg(tg.vs[2]) is Ok,
    ensures forall|e: EEnv| #[trigger] leaf(w.m, e, a.mem, a.io, l, tg.g, tg.vs, rt) == LRes::Err(Er::Ub(Uk::Alloc)),
{
    hide(num_arg);
    hide(ptr_arg);
    hide(leaf);
    assert forall|e: EEnv| #[trigger] leaf(w.m, e, a.mem, a.io, l, tg.g, tg.vs, rt) == LRes::Err(Er::Ub(Uk::Alloc)) by { lemma_is_heap(w.m, e, a.mem, a.io, l, tg.g, tg.vs, rt); }
}

/// An argument that is no value.
proof fn lemma_no_value(w: Side, a: Mid, l: Leaf, tg: Tgt, rt: Ty)
    requires
        l is Dealloc && tg.vs.len() == 3 || l is Realloc && tg.vs.len() == 4,
        ptr_arg(tg.vs[0]) matches Err(r) ==> r == Er::Ub(Uk::Invalid), forall|i: int| 1 <= i < tg.vs.len() ==> (#[trigger] num_arg(tg.vs[i]) matches Err(r) ==> r == Er::Ub(Uk::Invalid)),
        ptr_arg(tg.vs[0]) is Err || exists|i: int| 1 <= i < tg.vs.len() && #[trigger] num_arg(tg.vs[i]) is Err,
    ensures forall|e: EEnv| #[trigger] leaf(w.m, e, a.mem, a.io, l, tg.g, tg.vs, rt) == LRes::Err(Er::Ub(Uk::Invalid)),
{
    hide(num_arg);
    hide(ptr_arg);
    hide(leaf);
    assert forall|e: EEnv| #[trigger] leaf(w.m, e, a.mem, a.io, l, tg.g, tg.vs, rt) == LRes::Err(Er::Ub(Uk::Invalid)) by { lemma_is_heap(w.m, e, a.mem, a.io, l, tg.g, tg.vs, rt); }
}

/// `realloc` to no bytes.
proof fn lemma_to_none(w: Side, a: Mid, tg: Tgt, rt: Ty)
    requires tg.vs.len() == 4, ptr_arg(tg.vs[0]) is Ok, num_arg(tg.vs[1]) is Ok, num_arg(tg.vs[2]) is Ok, num_at(tg.vs, 3, 0),
    ensures forall|e: EEnv| !e.strict ==> #[trigger] leaf(w.m, e, a.mem, a.io, Leaf::Realloc, tg.g, tg.vs, rt) == LRes::Err(Er::Ub(Uk::Alloc)),
{
    hide(num_arg);
    hide(ptr_arg);
    hide(leaf);
    assert forall|e: EEnv| !e.strict implies #[trigger] leaf(w.m, e, a.mem, a.io, Leaf::Realloc, tg.g, tg.vs, rt) == LRes::Err(Er::Ub(Uk::Alloc)) by { lemma_is_heap(w.m, e, a.mem, a.io, Leaf::Realloc, tg.g, tg.vs, rt); }
}

/// **`__rust_dealloc`**, or `rt_free` (`d`).
#[verifier::spinoff_prover]
pub proof fn thm_does_dealloc(w: Side, we: We, tab: ReTab, sym: u64, d: bool, b: Bk, v: Vw, pm: Pt, tg: Tgt, rt: Ty) -> (r: Result<Got, Uk>)
    requires
        fr_row(we.img, tab, sym, d), d ==> pm.s.gpr[7] == we.kn.recs, enters_leaf(we, w, 0, b, v, pm), we.heap, we.kn.recs == wrap(we.base + tab.recs), pm.s.rip == wrap(we.base + sym),
        tg.vs.len() == 3, ptr_in(we, v, tg.vs, 0, fr_p(d, pm.s)), num_in(tg.vs, 1, fr_n(d, pm.s)), num_in(tg.vs, 2, fr_a(d, pm.s)),
    ensures match r { Ok(g) => does(w, we, 0, Leaf::Dealloc, v, pm, tg, rt, g) && g.bs.len() == 0, Err(u) => halts(w, Leaf::Dealloc, pm, tg, rt, u) },
{
    hide(fr_row);
    hide(enters_leaf);
    hide(num_arg);
    hide(ptr_arg);
    hide(leaf);
    hide(mem_rep);
    hide(ptr_rep);
    hide(stays);
    hide(low);
    let (a, l) = (mid_of(pm), Leaf::Dealloc);
    if ptr_arg(tg.vs[0]) is Err || num_arg(tg.vs[1]) is Err || num_arg(tg.vs[2]) is Err {
        lemma_no_value(w, a, l, tg, rt);
        return Err(Uk::Invalid);
    }
    let q = ptr_arg(tg.vs[0])->Ok_0;
    if q.prov is None {
        lemma_no_prov(w, a, l, tg, rt);
        return Err(Uk::Alloc);
    }
    assert(v.mem == pm.c.mem) by { reveal(enters_leaf); }
    lemma_enters_heap(we, w, tab, 0, sym, b, v, pm);
    match thm_piece_dealloc(w, we.img, tab, lay_leaf(we, 0, b, pm), a, sym, d, we.kn, v.l, heap_base() as int, q, tg, rt) {
        None => Err(Uk::Alloc),
        Some((m1, h)) => {
            lemma_left(we, w, 0, b, v, pm, m1, v.l, l, tg, rt, seq![], h);
            Ok(Got { m1, l1: v.l, bs: seq![], h })
        },
    }
}

/// **`__rust_realloc`.**
#[verifier::spinoff_prover]
pub proof fn thm_does_realloc(w: Side, we: We, tab: ReTab, sym: u64, y: (u64, u64, u64), b: Bk, v: Vw, pm: Pt, j: nat, tg: Tgt, rt: Ty) -> (r: Result<Got, Uk>)
    requires
        re_row(we.img, tab, sym, y), enters_leaf(we, w, 48, b, v, pm), we.heap, we.kn.recs == wrap(we.base + tab.recs), pm.s.rip == wrap(we.base + sym), pm.s.gpr[2] == pow2(j), j <= 40,
        tg.vs.len() == 4, ptr_in(we, v, tg.vs, 0, pm.s.gpr[7]), num_in(tg.vs, 1, pm.s.gpr[6]), num_in(tg.vs, 2, pm.s.gpr[2]), num_in(tg.vs, 3, pm.s.gpr[1]),
    ensures match r { Ok(g) => does(w, we, 48, Leaf::Realloc, v, pm, tg, rt, g) && ptr_got(we, g), Err(u) => halts(w, Leaf::Realloc, pm, tg, rt, u) },
{
    hide(re_row);
    hide(enters_leaf);
    hide(num_arg);
    hide(ptr_arg);
    hide(leaf);
    hide(mem_rep);
    hide(ptr_rep);
    hide(stays);
    hide(low);
    let (a, l) = (mid_of(pm), Leaf::Realloc);
    if ptr_arg(tg.vs[0]) is Err || num_arg(tg.vs[1]) is Err || num_arg(tg.vs[2]) is Err || num_arg(tg.vs[3]) is Err {
        lemma_no_value(w, a, l, tg, rt);
        return Err(Uk::Invalid);
    }
    if pm.s.gpr[1] == 0 {
        lemma_to_none(w, a, tg, rt);
        return Err(Uk::Alloc);
    }
    let q = ptr_arg(tg.vs[0])->Ok_0;
    if q.prov is None {
        lemma_no_prov(w, a, l, tg, rt);
        return Err(Uk::Alloc);
    }
    assert(v.mem == pm.c.mem) by { reveal(enters_leaf); }
    lemma_enters_heap(we, w, tab, 48, sym, b, v, pm);
    match thm_piece_realloc(w, we.img, tab, lay_leaf(we, 48, b, pm), a, sym, y, we.kn, v.l, heap_base() as int, j, q, tg, rt) {
        None => Err(Uk::Alloc),
        Some((m1, l1, p, bs, h)) => {
            lemma_left(we, w, 48, b, v, pm, m1, l1, l, tg, rt, bs, h);
            Ok(Got { m1, l1, bs, h })
        },
    }
}

} // verus!
