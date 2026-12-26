//! **A block of MIR that calls one of the runtime's routines meets the goal of the simulation** (docs/x86/calls.md §2.5, stage E7): `ef_leafcall::thm_leaf` with what each routine does
//! (`ef_leaves`, `ef_leaves_sys`, `ef_ending`) and what the terms say of the arguments and the result (`ef_args`). An argument must have the term of its register, or one of the same value
//! wherever the facts hold; an alignment must be a known power of two.
use crate::ef_args::*;
use crate::ef_callee::SV;
#[cfg(verus_keep_ghost)]
use crate::ef_callee::svs_ok;
#[cfg(verus_keep_ghost)]
use crate::ef_cut::*;
use crate::ef_act::Tab;
use crate::ef_cut::We;
#[cfg(verus_keep_ghost)]
use crate::ef_ending::*;
#[cfg(verus_keep_ghost)]
use crate::ef_go::goal;
use crate::ef_go::Went;
#[cfg(verus_keep_ghost)]
use crate::ef_leafcall::*;
use crate::ef_leafcall::Way;
#[cfg(verus_keep_ghost)]
use crate::ef_leaves::*;
use crate::ef_leaves::Got;
#[cfg(verus_keep_ghost)]
use crate::ef_leaves_sys::*;
#[cfg(verus_keep_ghost)]
use crate::ef_left::{comes_back, fresh};
#[cfg(verus_keep_ghost)]
use crate::ef_seg::mir_ok;
use crate::ef_seg::Bk;
#[cfg(verus_keep_ghost)]
use crate::ef_spill::*;
use crate::ef_sim::{Ch, Pt, Side};
#[cfg(verus_keep_ghost)]
use crate::ef_stand::*;
use crate::ef_state::SSt;
use crate::ef_toleaf::*;
#[cfg(verus_keep_ghost)]
use crate::ef_val::cks_ok;
use crate::ef_val::{Ck, Vw, CK};
#[cfg(verus_keep_ghost)]
use crate::ef_way::amid;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::tv_sym::MS;
use crate::tv_term::{Fact, Node, Rho};
#[cfg(verus_keep_ghost)]
use crate::tv_term::{facts_ok, val};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::Uk;
use ctmir::sem_eff::{EFr, Mem, Pl, EV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::num_arg;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::panics;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_sys as es;
#[cfg(verus_keep_ghost)]
use crate::mem_img::holds;
#[cfg(verus_keep_ghost)]
use crate::rt_code::{exit_code, sys6_code};
#[cfg(verus_keep_ghost)]
use crate::rt_sys::sys6_call;
#[cfg(verus_keep_ghost)]
use crate::step::env_ok;
#[cfg(verus_keep_ghost)]
use crate::ef_pow::aligned;
#[cfg(verus_keep_ghost)]
use crate::rt_al::{al_row, fr_row};
#[cfg(verus_keep_ghost)]
use crate::rt_re::{re_row, ze_row};
use crate::rt_re::ReTab;
#[cfg(verus_keep_ghost)]
use crate::sys::arg;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use ctmir::sem_eff_leaf::Leaf;
use ctmir::sem_eff_run::Tgt;
use vstd::prelude::*;

verus! {

/// The two terms have one value wherever the facts hold.
pub open spec fn one(ns: Seq<Node>, fs: Seq<Fact>, x: usize, y: usize) -> bool { forall|q: Rho| #[trigger] facts_ok(ns, q, fs) ==> val(ns, q, x) == val(ns, q, y) }

/// The argument is a number (`ptr`: or a pointer) of eight bytes whose term has the value of `y`.
pub open spec fn passes(ns: Seq<Node>, fs: Seq<Fact>, a: SV, ptr: bool, y: usize) -> bool { exists|t: usize| (is_int(a, 8, t) || ptr && is_word(a, t)) && #[trigger] one(ns, fs, t, y) }

/// The term is the number `k` wherever the facts hold.
pub open spec fn known_as(ns: Seq<Node>, fs: Seq<Fact>, x: usize, k: u64) -> bool { forall|q: Rho| #[trigger] facts_ok(ns, q, fs) ==> val(ns, q, x) == k }

/// MIR calls the leaf and the machine is at the routine, which may not return.
#[verifier::opaque]
pub open spec fn near(w: Side, t: Tab, we: We, l: Leaf, ns: Seq<Node>, fs: Seq<Fact>, m: MS, st: SSt, c: LCall, x: Way, b: Bk, v: Vw, p: Pt, ch1: Ch, mem: Mem, fr: EFr, tg: Tgt, d: Pl) -> bool {
    &&& comes_back(t, x.c0, x.c1, x.k, x.need) && calls(t, we, w, x.c0, ns, fs, m, st, x.ids, x.ps, b, v, amid(p, ch1, mem, fr)) && p.c.stk.len() > 0 && x.k % 16 == 0 && soft_ok(t, x, l)
    &&& to_leaf(w, l, c, ns, fs, st, b, p, ch1, v, Ok((mem, fr, tg, d)))
}

/// Everything known of a call that returns.
#[verifier::opaque]
pub open spec fn there(w: Side, t: Tab, we: We, l: Leaf, ns: Seq<Node>, fs: Seq<Fact>, m: MS, st: SSt, c: LCall, x: Way, b: Bk, v: Vw, p: Pt, ch1: Ch, mem: Mem, fr: EFr, tg: Tgt, d: Pl) -> bool {
    way(w, t, ns, fs, c, x) && near(w, t, we, l, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d)
}

/// **The hypotheses of the routine's row.**
#[verifier::spinoff_prover]
pub proof fn thm_there(w: Side, t: Tab, we: We, l: Leaf, ns: Seq<Node>, fs: Seq<Fact>, m: MS, st: SSt, c: LCall, x: Way, b: Bk, v: Vw, p: Pt, ch1: Ch, mem: Mem, fr: EFr, tg: Tgt, d: Pl)
    requires near(w, t, we, l, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d),
    ensures
        enters_leaf(we, w, x.need, b_at(t, x.c0, ns, x.ids, b, v, amid(p, ch1, mem, fr)), v_next(v, x.ps), amid(p, ch1, mem, fr)), p.s.rip == wrap(we.base + x.c0.m.pc), v.kn == we.kn,
        svs_ok(v, ns, b.q, c.args@, tg.vs), tg.vs.len() == c.args@.len(), whole_args(tg.vs), calls(t, we, w, x.c0, ns, fs, m, st, x.ids, x.ps, b, v, amid(p, ch1, mem, fr)), p.s.gpr[4] == b.lay.rsp - x.k, facts_ok(ns, b.q, fs), forall|r: int| 0 <= r < 16 ==> p.s.gpr[r] == val(ns, b.q, #[trigger] m.g@[r]),
        x.k >= 16 ==> p.s.gpr[4] + 16 <= u64::MAX && crate::state::mapped(p.s, p.s.gpr[4], 16),
{
    reveal(near);
    let pm = amid(p, ch1, mem, fr);
    let (v0, b0) = (v_next(v, x.ps), b_at(t, x.c0, ns, x.ids, b, v, pm));
    thm_arrive(t, we, w, x.c0, ns, fs, m, st, x.ids, x.ps, b, v, pm);
    assert(fresh(b0, v0, pm)) by { reveal(mir_ok); }
    thm_stand(t, we, w, x.c0, x.c1, x.k, x.need, b0, v0, pm);
    assert(v.kn == we.kn) by { reveal(begun); }
}

/// **The routine did what the leaf does, and returned.**
#[verifier::spinoff_prover]
pub proof fn thm_did(w: Side, t: Tab, we: We, inv: spec_fn(Pt) -> bool, g: Went, l: Leaf, ns: Seq<Node>, fs: Seq<Fact>, m: MS, st: SSt, c: LCall, x: Way, b: Bk, v: Vw, p: Pt, ch1: Ch, mem: Mem,
    fr: EFr, tg: Tgt, d: Pl, r: Got)
    requires
        there(w, t, we, l, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d), does(w, we, x.need, l, v_next(v, x.ps), amid(p, ch1, mem, fr), tg, d.ty, r), holds_at(t, we, w, x.c2, inv),
        x.y.n == r.bs.len(), res_as(we, x, r), !(l is Exit), l is Syscall || we.heap,
    ensures goal(w, inv, p, g),
{
    reveal(there);
    reveal(near);
    let pm = amid(p, ch1, mem, fr);
    let p1 = mid_pt(pm, r.m1);
    assert(did(w, we, x.need, l, v, p, ch1, mem, fr, tg, d, r.m1, r.l1, r.bs, r.h));
    let (v1, b1) = (v_back(x, v, r.l1, p1), b_back(t, x, ns, b, v, pm, r.l1, p1));
    lemma_back_at(t, we, w, ns, fs, m, st, c, x, b, v, pm, r.l1, p1, d);
    assert(cks_ok(v1, x.c1.a.ns@, b1.q, x.y.cs, r.bs)) by { lemma_res(t, we, w, x, b1, v1, p1, r); }
    thm_leaf(t, we, w, inv, g, l, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d, r.m1, r.l1, r.bs, r.h);
}

/// The result as the way after the return has it: nothing, or the number or pointer in rax.
pub open spec fn res_as(we: We, x: Way, r: Got) -> bool {
    let a = x.c1.m.g@[0];
    x.y.cs == Seq::<Ck>::empty() && r.bs.len() == 0 || x.y.cs == seq![Ck { n: 8, k: CK::Int(a) }] && num_got(r) || x.y.cs == seq![Ck { n: 8, k: CK::Word(a) }] && ptr_got(we, r)
}

proof fn lemma_res(t: Tab, we: We, w: Side, x: Way, b1: Bk, v1: Vw, p1: Pt, r: Got)
    requires at(t, we, w, x.c1, b1, v1, p1), p1.s == r.m1.s, v1.mem == r.m1.mem, v1.l == r.l1, res_as(we, x, r),
    ensures cks_ok(v1, x.c1.a.ns@, b1.q, x.y.cs, r.bs),
{
    let a = x.c1.m.g@[0];
    assert(val(x.c1.a.ns@, b1.q, a) == p1.s.gpr[0]);
    if x.y.cs.len() != 0 {
        if num_got(r) && x.y.cs == seq![Ck { n: 8, k: CK::Int(a) }] { lemma_num_back(v1, x.c1.a.ns@, b1.q, a, r); }
        else { assert(v1.kn == we.kn) by { reveal(begun); } lemma_ptr_back(we, v1, x.c1.a.ns@, b1.q, a, r); }
    }
}

pub open spec fn came(w: Side, we: We, x: Way, l: Leaf, v0: Vw, pm: Pt, tg: Tgt, d: Pl, r: Result<Got, Uk>) -> bool {
    match r { Ok(o) => does(w, we, x.need, l, v0, pm, tg, d.ty, o) && x.y.n == (if x.y.cs.len() == 0 { 0usize } else { 8 }) && res_as(we, x, o), Err(u) => halts(w, l, pm, tg, d.ty, u) }
}

/// The result's length.
proof fn lemma_len(we: We, x: Way, r: Got)
    requires res_as(we, x, r),
    ensures r.bs.len() == if x.y.cs.len() == 0 { 0int } else { 8 },
{
    if num_got(r) { crate::ef_callee::lemma_enc_bytes(r.m1.s.gpr[0], 8); }
    if ptr_got(we, r) {
        let q = choose|q: ctmir::sem_eff::PV| r.bs == #[trigger] ctmir::sem_eff::enc_pv(q) && q.addr <= u64::MAX && crate::eff_abi::ptr_rep(we.kn, r.m1.mem, r.l1, q, r.m1.s.gpr[0] as nat);
        ctmir::sem_eff_agree_b::lemma_enc(q.addr, 8, q.prov);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_undef(w: Side, t: Tab, we: We, inv: spec_fn(Pt) -> bool, g: Went, l: Leaf, ns: Seq<Node>, fs: Seq<Fact>, m: MS, st: SSt, c: LCall, x: Way, b: Bk, v: Vw, p: Pt, ch1: Ch, mem: Mem,
    fr: EFr, tg: Tgt, d: Pl, u: Uk)
    requires there(w, t, we, l, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d), halts(w, l, amid(p, ch1, mem, fr), tg, d.ty, u),
    ensures goal(w, inv, p, g),
{
    reveal(there);
    reveal(near);
    thm_end_ub(w, inv, g, l, ns, fs, st, c, b, v, p, ch1, mem, fr, tg, d, u);
}

/// It did, or MIR leaves the call undefined.
#[verifier::spinoff_prover]
proof fn lemma_came(w: Side, t: Tab, we: We, inv: spec_fn(Pt) -> bool, g: Went, l: Leaf, ns: Seq<Node>, fs: Seq<Fact>, m: MS, st: SSt, c: LCall, x: Way, b: Bk, v: Vw, p: Pt, ch1: Ch, mem: Mem,
    fr: EFr, tg: Tgt, d: Pl, r: Result<Got, Uk>)
    requires l is Syscall || we.heap, !(l is Exit), there(w, t, we, l, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d), holds_at(t, we, w, x.c2, inv), came(w, we, x, l, v_next(v, x.ps), amid(p, ch1, mem, fr), tg, d, r),
    ensures goal(w, inv, p, g),
{
    match r {
        Ok(o) => { lemma_len(we, x, o); thm_did(w, t, we, inv, g, l, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d, o) },
        Err(u) => lemma_undef(w, t, we, inv, g, l, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d, u),
    }
}

proof fn lemma_near(w: Side, t: Tab, we: We, inv: spec_fn(Pt) -> bool, g: Went, l: Leaf, ns: Seq<Node>, fs: Seq<Fact>, m: MS, st: SSt, c: LCall, x: Way, b: Bk, v: Vw, p: Pt, ch1: Ch, mem: Mem,
    fr: EFr, tg: Tgt, d: Pl)
    requires there(w, t, we, l, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d),
    ensures near(w, t, we, l, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d),
{
    reveal(there);
}

proof fn lemma_num(ns: Seq<Node>, fs: Seq<Fact>, q: Rho, v: Vw, a: Seq<SV>, vs: Seq<EV>, i: int, y: usize)
    requires 0 <= i < a.len(), svs_ok(v, ns, q, a, vs), facts_ok(ns, q, fs), passes(ns, fs, a[i], false, y),
    ensures num_in(vs, i, val(ns, q, y)),
{
    let t = choose|t: usize| is_int(a[i], 8, t) && #[trigger] one(ns, fs, t, y);
    lemma_num_in(v, ns, q, a[i], vs, i, t);
}

proof fn lemma_ptr(we: We, ns: Seq<Node>, fs: Seq<Fact>, q: Rho, v: Vw, ps: Seq<usize>, a: Seq<SV>, vs: Seq<EV>, i: int, y: usize)
    requires 0 <= i < a.len(), svs_ok(v, ns, q, a, vs), facts_ok(ns, q, fs), passes(ns, fs, a[i], true, y), whole_args(vs), v.kn == we.kn,
    ensures ptr_in(we, v_next(v, ps), vs, i, val(ns, q, y)), ptr_is(we, v_next(v, ps), vs, i, val(ns, q, y)),
{
    let t = choose|t: usize| (is_int(a[i], 8, t) || is_word(a[i], t)) && #[trigger] one(ns, fs, t, y);
    lemma_ptr_is(we, v, ns, q, a[i], vs, i, t);
}

/// The word after the return address, which `rt_sys6` takes its last argument from.
pub open spec fn slot_at(m: MS, k: u64, t: usize) -> bool { k >= 8 && exists|j: int| 0 <= j < m.stk@.len() && (#[trigger] m.stk@[j]).off == k - 8 && m.stk@[j].n == 8 && m.stk@[j].t == t }

proof fn pow_of(ns: Seq<Node>, fs: Seq<Fact>, q: Rho, x: usize) -> (j: nat)
    requires aligned(ns, fs, x), facts_ok(ns, q, fs),
    ensures val(ns, q, x) == pow2(j),
{
    reveal(aligned);
    choose|j: nat| #[trigger] pow2(j) == val(ns, q, x)
}

/// **`__rust_alloc` and `__rust_alloc_zeroed`.**
#[verifier::spinoff_prover]
pub proof fn thm_alloc(w: Side, t: Tab, we: We, inv: spec_fn(Pt) -> bool, g: Went, tab: ReTab, y: Option<u64>, ns: Seq<Node>, fs: Seq<Fact>, m: MS, st: SSt, c: LCall, x: Way, b: Bk, v: Vw, p: Pt, ch1: Ch, mem: Mem,
    fr: EFr, tg: Tgt, d: Pl)
    requires
        there(w, t, we, if y is None { Leaf::Alloc } else { Leaf::AllocZ }, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d), holds_at(t, we, w, x.c2, inv), we.heap, we.kn.recs == wrap(we.base + tab.recs),
        match y { None => al_row(we.img, tab, x.c0.m.pc), Some(y) => ze_row(we.img, tab, x.c0.m.pc, y) }, x.need == if y is None { 0u64 } else { 16 },
        c.args@.len() == 2, passes(ns, fs, c.args@[0], false, m.g@[7]), passes(ns, fs, c.args@[1], false, m.g@[6]), aligned(ns, fs, m.g@[6]),
        x.y.n == 8, x.y.cs == seq![Ck { n: 8, k: CK::Word(x.c1.m.g@[0]) }],
    ensures goal(w, inv, p, g),
{
    let l = if y is None { Leaf::Alloc } else { Leaf::AllocZ };
    let pm = amid(p, ch1, mem, fr);
    let (b0, v0) = (b_at(t, x.c0, ns, x.ids, b, v, pm), v_next(v, x.ps));
    lemma_near(w, t, we, inv, g, l, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d);
    thm_there(w, t, we, l, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d);
    lemma_num(ns, fs, b.q, v, c.args@, tg.vs, 0, m.g@[7]);
    lemma_num(ns, fs, b.q, v, c.args@, tg.vs, 1, m.g@[6]);
    let j = pow_of(ns, fs, b.q, m.g@[6]);
    let r = thm_does_alloc(w, we, tab, x.c0.m.pc, y, b0, v0, pm, j, tg, d.ty);
    lemma_came(w, t, we, inv, g, l, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d, r);
}

/// The terms of the arguments of `__rust_dealloc`, or (`f`) of `rt_free`, which has the records' address before them.
pub open spec fn gives(ns: Seq<Node>, fs: Seq<Fact>, a: Seq<SV>, m: MS, f: bool, recs: u64) -> bool {
    let (p, n, al) = if f { (6int, 2int, 1int) } else { (7int, 6int, 2int) };
    a.len() == 3 && passes(ns, fs, a[0], true, m.g@[p]) && passes(ns, fs, a[1], false, m.g@[n]) && passes(ns, fs, a[2], false, m.g@[al]) && (f ==> known_as(ns, fs, m.g@[7], recs))
}

/// In a file for fixed addresses the records are where it says.
proof fn lemma_at_recs(w: Side, we: We, tab: ReTab, pc: u64, b: Bk, v: Vw, pm: Pt)
    requires enters_leaf(we, w, 0, b, v, pm), fr_row(we.img, tab, pc, true),
    ensures wrap(we.base + tab.recs) == tab.recs,
{
    reveal(enters_leaf);
}

/// **`__rust_dealloc`**, or `rt_free` (`f`).
#[verifier::spinoff_prover]
pub proof fn thm_dealloc(w: Side, t: Tab, we: We, inv: spec_fn(Pt) -> bool, g: Went, tab: ReTab, f: bool, ns: Seq<Node>, fs: Seq<Fact>, m: MS, st: SSt, c: LCall, x: Way, b: Bk, v: Vw, p: Pt, ch1: Ch, mem: Mem,
    fr: EFr, tg: Tgt, d: Pl)
    requires
        there(w, t, we, Leaf::Dealloc, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d), holds_at(t, we, w, x.c2, inv), we.heap, we.kn.recs == wrap(we.base + tab.recs), fr_row(we.img, tab, x.c0.m.pc, f), x.need == 0,
        gives(ns, fs, c.args@, m, f, tab.recs), x.y.n == 0, x.y.cs.len() == 0,
    ensures goal(w, inv, p, g),
{
    let pm = amid(p, ch1, mem, fr);
    let (b0, v0) = (b_at(t, x.c0, ns, x.ids, b, v, pm), v_next(v, x.ps));
    lemma_near(w, t, we, inv, g, Leaf::Dealloc, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d);
    thm_there(w, t, we, Leaf::Dealloc, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d);
    lemma_ptr(we, ns, fs, b.q, v, x.ps, c.args@, tg.vs, 0, m.g@[if f { 6 } else { 7 }]);
    lemma_num(ns, fs, b.q, v, c.args@, tg.vs, 1, m.g@[if f { 2 } else { 6 }]);
    lemma_num(ns, fs, b.q, v, c.args@, tg.vs, 2, m.g@[if f { 1 } else { 2 }]);
    if f { lemma_at_recs(w, we, tab, x.c0.m.pc, b0, v0, pm); }
    let r = thm_does_dealloc(w, we, tab, x.c0.m.pc, f, b0, v0, pm, tg, d.ty);
    assert(x.y.cs =~= Seq::<Ck>::empty());
    lemma_came(w, t, we, inv, g, Leaf::Dealloc, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d, r);
}

/// **`__rust_realloc`.**
#[verifier::spinoff_prover]
pub proof fn thm_realloc(w: Side, t: Tab, we: We, inv: spec_fn(Pt) -> bool, g: Went, tab: ReTab, y: (u64, u64, u64), ns: Seq<Node>, fs: Seq<Fact>, m: MS, st: SSt, c: LCall, x: Way, b: Bk, v: Vw, p: Pt, ch1: Ch, mem: Mem,
    fr: EFr, tg: Tgt, d: Pl)
    requires
        there(w, t, we, Leaf::Realloc, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d), holds_at(t, we, w, x.c2, inv), we.heap, we.kn.recs == wrap(we.base + tab.recs), re_row(we.img, tab, x.c0.m.pc, y), x.need == 48,
        c.args@.len() == 4, passes(ns, fs, c.args@[0], true, m.g@[7]), passes(ns, fs, c.args@[1], false, m.g@[6]), passes(ns, fs, c.args@[2], false, m.g@[2]), passes(ns, fs, c.args@[3], false, m.g@[1]),
        aligned(ns, fs, m.g@[2]), x.y.n == 8, x.y.cs == seq![Ck { n: 8, k: CK::Word(x.c1.m.g@[0]) }],
    ensures goal(w, inv, p, g),
{
    let pm = amid(p, ch1, mem, fr);
    let (b0, v0) = (b_at(t, x.c0, ns, x.ids, b, v, pm), v_next(v, x.ps));
    lemma_near(w, t, we, inv, g, Leaf::Realloc, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d);
    thm_there(w, t, we, Leaf::Realloc, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d);
    lemma_ptr(we, ns, fs, b.q, v, x.ps, c.args@, tg.vs, 0, m.g@[7]);
    lemma_num(ns, fs, b.q, v, c.args@, tg.vs, 1, m.g@[6]);
    lemma_num(ns, fs, b.q, v, c.args@, tg.vs, 2, m.g@[2]);
    lemma_num(ns, fs, b.q, v, c.args@, tg.vs, 3, m.g@[1]);
    let j = pow_of(ns, fs, b.q, m.g@[2]);
    let r = thm_does_realloc(w, we, tab, x.c0.m.pc, y, b0, v0, pm, j, tg, d.ty);
    lemma_came(w, t, we, inv, g, Leaf::Realloc, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d, r);
}

/// Where `rt_sys6` finds argument `k` of the call (psABI §3.2.3).
pub open spec fn sys_reg(k: int) -> int { if k == 0 { 6 } else if k == 1 { 2 } else if k == 2 { 1 } else if k == 3 { 8 } else { 9 } }

/// Argument `i` of the call, counted without its number.
pub open spec fn sys_pass(ns: Seq<Node>, fs: Seq<Fact>, m: MS, a: Seq<SV>, nr: u64, last: usize, i: int) -> bool {
    passes(ns, fs, a[i + 1], is_buf(nr as nat, i), if i == 5 { last } else { m.g@[sys_reg(i)] })
}

/// The terms of the seven arguments. `last`: that of the word on the stack.
pub open spec fn sys_args(ns: Seq<Node>, fs: Seq<Fact>, m: MS, a: Seq<SV>, k: u64, nr: u64, last: usize) -> bool {
    &&& a.len() == 7 && slot_at(m, k, last) && passes(ns, fs, a[0], false, m.g@[7]) && known_as(ns, fs, m.g@[7], nr)
    &&& forall|i: int| 0 <= i < 6 ==> #[trigger] sys_pass(ns, fs, m, a, nr, last, i)
}

/// The word on the stack.
proof fn lemma_slot(w: Side, t: Tab, we: We, c0: crate::ef_cut::Stop, ns: Seq<Node>, fs: Seq<Fact>, m: MS, st: SSt, ids: Seq<usize>, ps: Seq<usize>, b: Bk, v: Vw, p: Pt, k: u64, last: usize)
    requires calls(t, we, w, c0, ns, fs, m, st, ids, ps, b, v, p), slot_at(m, k, last), p.s.gpr[4] == b.lay.rsp - k,
    ensures crate::state::le_bytes(p.s.mem, wrap(p.s.gpr[4] + 8), 8) == val(ns, b.q, last),
{
    let j = choose|j: int| 0 <= j < m.stk@.len() && (#[trigger] m.stk@[j]).off == k - 8 && m.stk@[j].n == 8 && m.stk@[j].t == last;
    assert((b.lay.rsp - m.stk@[j].off) as u64 == wrap(p.s.gpr[4] + 8));
}

/// Where the kernel may be sent a byte of a pointer (`ef_spill`): the runs may end at the pair before the call, once both have moved.
pub open spec fn spill_ok(w: Side, inv: spec_fn(Pt) -> bool, g: Went) -> bool { g.mir && g.mach && forall|p: Pt| #[trigger] spills_at(w, p) ==> inv(p) }

/// **`rt_sys6`.**
#[verifier::spinoff_prover]
pub proof fn thm_sys(w: Side, t: Tab, we: We, inv: spec_fn(Pt) -> bool, g: Went, nr: u64, last: usize, ns: Seq<Node>, fs: Seq<Fact>, m: MS, st: SSt, c: LCall, x: Way, b: Bk, v: Vw, p: Pt, ch1: Ch, mem: Mem,
    fr: EFr, tg: Tgt, d: Pl)
    requires
        there(w, t, we, Leaf::Syscall, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d), holds_at(t, we, w, x.c2, inv), env_ok(w.z.e), holds(we.img, x.c0.m.pc, sys6_code()), x.need == 0, x.k >= 16,
        sys_args(ns, fs, m, c.args@, x.k, nr, last), nr != es::nr_exit(), (sent_if(mem, nr as nat, tg.vs) || spill_ok(w, inv, g)), x.y.n == 8, x.y.cs == seq![Ck { n: 8, k: CK::Int(x.c1.m.g@[0]) }],
    ensures goal(w, inv, p, g),
{
    let pm = amid(p, ch1, mem, fr);
    let (b0, v0) = (b_at(t, x.c0, ns, x.ids, b, v, pm), v_next(v, x.ps));
    lemma_near(w, t, we, inv, g, Leaf::Syscall, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d);
    thm_there(w, t, we, Leaf::Syscall, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d);
    lemma_slot(w, t, we, x.c0, ns, fs, m, st, x.ids, x.ps, b, v, pm, x.k, last);
    lemma_num(ns, fs, b.q, v, c.args@, tg.vs, 0, m.g@[7]);
    if !sent_if(mem, nr as nat, tg.vs) {
        assert(to_leaf(w, Leaf::Syscall, c, ns, fs, st, b, p, ch1, v, Ok((mem, fr, tg, d)))) by { reveal(near); }
        assert(num_arg(tg.vs[0]) is Ok);
        assert(spilt(w.m, mem, tg));
        assert(spills_at(w, p)) by { reveal(spills_at); }
        crate::ef_go::lemma_arrive(w, inv, p);
        return;
    }
    let c1 = sys6_call(pm.s);
    assert forall|k: int| 0 <= k < 6 implies #[trigger] arg_in(we, v0, tg.vs, nr as nat, c1, k) by {
        let y = if k == 5 { last } else { m.g@[sys_reg(k)] };
        assert(sys_pass(ns, fs, m, c.args@, nr, last, k));
        assert(arg(c1, k) == val(ns, b.q, y));
        if is_buf(nr as nat, k) { lemma_ptr(we, ns, fs, b.q, v, x.ps, c.args@, tg.vs, k + 1, y); } else { lemma_num(ns, fs, b.q, v, c.args@, tg.vs, k + 1, y); }
    }
    let r = thm_does_sys(w, we, x.c0.m.pc, b0, v0, pm, nr as nat, tg, d.ty);
    lemma_came(w, t, we, inv, g, Leaf::Syscall, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d, r);
}

/// **`rt_exit`.**
#[verifier::spinoff_prover]
pub proof fn thm_exit(w: Side, t: Tab, we: We, inv: spec_fn(Pt) -> bool, g: Went, y: usize, ns: Seq<Node>, fs: Seq<Fact>, m: MS, st: SSt, c: LCall, x: Way, b: Bk, v: Vw, p: Pt, ch1: Ch, mem: Mem,
    fr: EFr, tg: Tgt, d: Pl)
    requires
        near(w, t, we, Leaf::Exit, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d), env_ok(w.z.e), holds(we.img, x.c0.m.pc, exit_code()), x.need == 0, x.k >= 16, !panics(w.m.insts@[tg.j as int]),
        c.args@.len() == 1, is_int(c.args@[0], 4, y), forall|q: Rho| #[trigger] facts_ok(ns, q, fs) ==> val(ns, q, m.g@[7]) % 0x1_0000_0000 == val(ns, q, y) % 0x1_0000_0000,
    ensures goal(w, inv, p, g),
{
    let pm = amid(p, ch1, mem, fr);
    let (b0, v0) = (b_at(t, x.c0, ns, x.ids, b, v, pm), v_next(v, x.ps));
    thm_there(w, t, we, Leaf::Exit, ns, fs, m, st, c, x, b, v, p, ch1, mem, fr, tg, d);
    lemma_num32_in(v, ns, b.q, c.args@[0], tg.vs, 0, y, p.s.gpr[7]);
    assert(to_leaf(w, Leaf::Exit, c, ns, fs, st, b, p, ch1, v, Ok((mem, fr, tg, d)))) by { reveal(near); }
    thm_end_exit(w, inv, g, we, x.c0.m.pc, ns, fs, st, c, b, b0, v, v0, p, ch1, mem, fr, tg, d);
}

} // verus!
