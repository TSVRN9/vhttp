//! **A piece that ends in a return** (docs/x86/calls.md §2.4): what the steps of MIR on terms owe it, and the end of the piece from both. The machine makes its step first, RET;
//! then MIR runs the block that ends in `Return`, in one step: the block's statements, the read of the result, the death of the locals, and the write of the result to the caller.
use crate::ef_act::*;
use crate::ef_cut::*;
#[cfg(verus_keep_ghost)]
use crate::ef_frame::left;
#[cfg(verus_keep_ghost)]
use crate::ef_go::*;
#[cfg(verus_keep_ghost)]
use crate::ef_go::ends;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
use crate::ef_ret::*;
use crate::ef_seg::*;
use crate::ef_sim::*;
use crate::ef_state::*;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::rt_more::{lemma_leads_goes, same_run};
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
#[cfg(verus_keep_ghost)]
use crate::tv_glue::steps;
use crate::tv_glue::Gl;
#[cfg(verus_keep_ghost)]
use crate::tv_step::stepped;
use crate::tv_step::Go;
use crate::tv_sym::*;
use crate::tv_term::*;
use ctmir::mir::{Body, MirCrate, Ty};
use ctmir::sem_eff::{Cfg, EEnv, EFr, EOut, Mem, Pl, St, AB};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{Er, Uk};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::{get, loc_pl, set};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::{ret, stop};
use vstd::prelude::*;

verus! {

/// The write of the result `bs`, of type `rt`, and the jump back; `mem`: MIR's memory with the locals dead.
pub open spec fn ret_to(m: MirCrate, e: EEnv, c: Cfg, mem: Mem, fr: EFr, rt: Ty, bs: Seq<AB>) -> St {
    if c.stk.len() == 1 { St::Halt(EOut::Ret(bs, mem, c.io)) } else {
        let r = match fr.dest { Some(d) => if d.ty != rt { Err(Er::Ub(Uk::Abi)) } else { set(m, e, mem, d, bs) }, None => Ok(mem) };
        match (r, fr.next) {
            (Ok(m2), Some(k)) => { let low = c.stk.drop_last(); St::Go(Cfg { mem: m2, stk: low.update(low.len() - 1, EFr { bb: k, ..low.last() }), io: c.io }) },
            (Err(x), _) => stop(c, x),
            (_, None) => stop(c, Er::Ub(Uk::Unreachable)),
        }
    }
}

/// It is what `Return` does.
pub proof fn lemma_ret_to(m: MirCrate, e: EEnv, c: Cfg, b: Body, mem: Mem, fr: EFr)
    requires !e.strict, loc_pl(b, mem, fr, 0) is Ok, get(m, e, mem, loc_pl(b, mem, fr, 0)->Ok_0) is Ok,
    ensures ret(m, e, c, b, mem, fr) == ret_to(m, e, c, left(mem, fr), fr, b.locals@[0].ty, get(m, e, mem, loc_pl(b, mem, fr, 0)->Ok_0)->Ok_0.bs),
{
}

/// `p` with MIR at the end of the statements of the block, in the memory `mem`, its last activation `fr`.
pub open spec fn p_end(p: Pt, ch1: Ch, mem: Mem, fr: EFr) -> Pt { Pt { ch: ch1, c: Cfg { mem, stk: p.c.stk.update(p.c.stk.len() - 1, fr), io: p.c.io }, ..p } }

/// The step returns from the state `y` with the result `cs`. A local lives until then (the result's, if it has bytes), so the memory after is a new one, and no number is settled for it.
pub open spec fn went_back(w: Side, n1: Seq<Node>, y: Mw, cs: Seq<Ck>, rt: Ty, b: Bk, p: Pt, ch1: Ch, v1: Vw, mem: Mem, fr: EFr, bs: Seq<AB>) -> bool {
    &&& facts_ok(n1, b.q, y.facts@) && mir_ok(n1, y.st, b, v1, p_end(p, ch1, mem, fr)) && cks_ok(v1, n1, b.q, cs, bs) && left(mem, fr) != mem
    &&& end_of(w, ch1, p.c) == ret_to(w.m, spot(w.fx, ch1, nums_of(ch1)), p.c, left(mem, fr), fr, rt, bs)
}

/// How the step ends: in a return, or undefined.
pub open spec fn ret_end(w: Side, n1: Seq<Node>, y: Mw, cs: Seq<Ck>, rt: Ty, b: Bk, p: Pt, ch1: Ch) -> bool {
    ends(w, ch1, p.c, end_of(w, ch1, p.c)) && (
        (exists|v1: Vw, mem: Mem, fr: EFr, bs: Seq<AB>| #[trigger] went_back(w, n1, y, cs, rt, b, p, ch1, v1, mem, fr, bs))
        || (end_of(w, ch1, p.c) matches St::Halt(EOut::Stop(r, x)) && x == p.c.io && r is Ub)
    )
}

/// **What a block that ends in `Return` claims on terms** (`ef_seg::mir_goes` for the other blocks). `y`: the state after its statements, with the activation still there.
#[verifier::opaque]
pub open spec fn mir_rets(w: Side, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, n1: Seq<Node>, y: Mw, cs: Seq<Ck>, rt: Ty) -> bool {
    forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) ==> exists|ch1: Ch| ch_le(p.ch, ch1) && #[trigger] ret_end(w, n1, y, cs, rt, b, p, ch1)
}

/// The pair `p` with MIR's memory `mem`.
pub open spec fn p_mem(p: Pt, mem: Mem) -> Pt { Pt { c: Cfg { mem, ..p.c }, ..p } }

/// `bs` is written to `d`.
pub open spec fn sets_at(w: Side, ns: Seq<Node>, st1: SSt, b: Bk, p: Pt, d: Pl, bs: Seq<AB>) -> bool {
    match set(w.m, spot(w.fx, p.ch, nums_of(p.ch)), p.c.mem, d, bs) { Ok(mem) => exists|v1: Vw| #[trigger] mir_ok(ns, st1, b, v1, p_mem(p, mem)), Err(r) => r is Ub }
}

/// **What a write on terms claims**: that of the bytes `cs` to the place `d`, from `st0` to `st1`.
#[verifier::opaque]
pub open spec fn mir_sets(w: Side, ns: Seq<Node>, facts: Seq<Fact>, st0: SSt, d: SPl, cs: Seq<Ck>, st1: SSt) -> bool {
    forall|b: Bk, v: Vw, p: Pt, pl: Pl, bs: Seq<AB>| #[trigger] mir_ok(ns, st0, b, v, p) && facts_ok(ns, b.q, facts) && #[trigger] pl_ok(v, ns, b.q, d, pl) && #[trigger] cks_ok(v, ns, b.q, cs, bs)
        ==> sets_at(w, ns, st1, b, p, pl, bs)
}

/// What the write of a call's result claims: nothing is written if it goes nowhere.
#[verifier::opaque]
pub open spec fn mir_puts(w: Side, ns: Seq<Node>, facts: Seq<Fact>, st0: SSt, d: Option<SPl>, cs: Seq<Ck>, st1: SSt) -> bool {
    match d { Some(d) => mir_sets(w, ns, facts, st0, d, cs, st1), None => forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(ns, st0, b, v, p) ==> mir_ok(ns, st1, b, v, p) }
}

/// MIR's memory after it.
pub open spec fn put_at(w: Side, p: Pt, mem: Mem, d: Option<Pl>, bs: Seq<AB>) -> Result<Mem, Er> { match d { Some(d) => set(w.m, spot(w.fx, p.ch, nums_of(p.ch)), mem, d, bs), None => Ok(mem) } }

/// The result of every return of `funs[f]` is written on terms.
pub open spec fn all_set(t: Tab, w: Side, f: nat, rt: Seq<Rets>) -> bool {
    forall|k: int| 0 <= k < rt.len() && t.sites[k].to == f ==> { let y = #[trigger] rt[k]; mir_puts(w, y.r.a.ns@, y.r.facts@, y.st0, t.sites[k].dest, y.rs@, y.r.st) }
}

/// `inv` has every pair at the cuts after them with at most `n.0` activations of MIR, before the exchange number `n.1`.
#[verifier::opaque]
pub open spec fn all_in(t: Tab, we: We, w: Side, f: nat, rt: Seq<Rets>, inv: spec_fn(Pt) -> bool, n: (nat, nat)) -> bool {
    forall|k: int, b: Bk, v: Vw, p: Pt| 0 <= k < rt.len() && t.sites[k].to == f && #[trigger] at(t, we, w, rt[k].r, b, v, p) && p.c.stk.len() <= n.0 && p.k == n.1 ==> inv(p)
}

/// What the write of the result leaves is at the cut after the return.
proof fn lemma_written(t: Tab, we: We, w: Side, f: nat, rt: Seq<Rets>, inv: spec_fn(Pt) -> bool, bs: Seq<AB>, p: Pt, k: int, b2: Bk, v2: Vw, n: (nat, nat))
    requires back_at(t, we, w, f, rt, bs, p, k, b2, v2), all_set(t, w, f, rt), all_in(t, we, w, f, rt, inv, n), p.c.stk.len() <= n.0 + 1, p.k == n.1,
    ensures match put_at(w, p, back_cfg(p.c).mem, p.c.stk.last().dest, bs) { Ok(m2) => inv(p_mem(Pt { c: back_cfg(p.c), ..p }, m2)), Err(r) => r is Ub },
{
    let z = rt[k];
    reveal(all_in);
    assert(mir_puts(w, z.r.a.ns@, z.r.facts@, z.st0, t.sites[k].dest, z.rs@, z.r.st));
    lemma_set(w, z, t.sites[k].dest, bs, p, b2, v2, back_cfg(p.c));
    if let Ok(m2) = put_at(w, p, back_cfg(p.c).mem, p.c.stk.last().dest, bs) {
        lemma_at_cut(t, we, w, z, p, t.sites[k], b2, back_cfg(p.c), m2);
        let (p1, r) = (p_mem(Pt { c: back_cfg(p.c), ..p }, m2), rt[k].r);
        let v3 = choose|v3: Vw| #[trigger] at(t, we, w, r, b2, v3, p1);
        assert(at(t, we, w, rt[k].r, b2, v3, p1));
    }
}

proof fn lemma_set(w: Side, y: Rets, dest: Option<SPl>, bs: Seq<AB>, p: Pt, b2: Bk, v2: Vw, c0: Cfg)
    requires back_mir(y, dest, bs, p, b2, v2, c0), mir_puts(w, y.r.a.ns@, y.r.facts@, y.st0, dest, y.rs@, y.r.st),
    ensures match put_at(w, p, c0.mem, p.c.stk.last().dest, bs) { Ok(mem) => exists|v1: Vw| #[trigger] mir_ok(y.r.a.ns@, y.r.st, b2, v1, p_mem(Pt { c: c0, ..p }, mem)), Err(r) => r is Ub },
{
    reveal(mir_puts);
    reveal(back_mir);
    let p1 = Pt { c: c0, ..p };
    if let (Some(d), Some(pl)) = (dest, p.c.stk.last().dest) {
        assert(sets_at(w, y.r.a.ns@, y.r.st, b2, p1, pl, bs)) by { reveal(mir_sets); }
    } else {
        assert(p_mem(p1, c0.mem) == p1);
        assert(mir_ok(y.r.a.ns@, y.r.st, b2, v2, p_mem(p1, c0.mem)));
    }
}

proof fn lemma_at_cut(t: Tab, we: We, w: Side, y: Rets, p: Pt, c: Site, b2: Bk, c0: Cfg, m2: Mem)
    requires back_mach(t, we, w, y, p, c, b2), exists|v3: Vw| #[trigger] mir_ok(y.r.a.ns@, y.r.st, b2, v3, p_mem(Pt { c: c0, ..p }, m2)),
    ensures exists|v3: Vw| #[trigger] at(t, we, w, y.r, b2, v3, p_mem(Pt { c: c0, ..p }, m2)),
{
    reveal(back_mach);
    let p1 = p_mem(Pt { c: c0, ..p }, m2);
    let v3 = choose|v3: Vw| #[trigger] mir_ok(y.r.a.ns@, y.r.st, b2, v3, p1);
    assert(at(t, we, w, y.r, b2, v3, p1));
}

/// MIR's step, once it is known where its write leads.
proof fn lemma_do(w: Side, inv: spec_fn(Pt) -> bool, p: Pt, ch1: Ch, mem: Mem, fr: EFr, ty: Ty, bs: Seq<AB>, h: Went)
    requires
        h.mach, ch_le(p.ch, ch1), p.c.stk.len() > 1, fr.next is Some,
        ends(w, ch1, p.c, ret_to(w.m, spot(w.fx, ch1, nums_of(ch1)), p.c, mem, fr, ty, bs)),
        match put_at(w, Pt { ch: ch1, ..p }, mem, fr.dest, bs) {
            Ok(m2) => { let low = p.c.stk.drop_last(); inv(Pt { ch: ch1, c: Cfg { mem: m2, stk: low.update(low.len() - 1, EFr { bb: fr.next->Some_0, ..low.last() }), io: p.c.io }, ..p }) },
            Err(r) => r is Ub,
        },
    ensures goal(w, inv, p, h),
{
    let low = p.c.stk.drop_last();
    if fr.dest matches Some(d) && d.ty != ty { lemma_mir_stop(w, inv, p, ch1, Er::Ub(Uk::Abi), h); } else {
        match put_at(w, Pt { ch: ch1, ..p }, mem, fr.dest, bs) {
            Ok(m2) => { lemma_mir_last(w, inv, p, ch1, Cfg { mem: m2, stk: low.update(low.len() - 1, EFr { bb: fr.next->Some_0, ..low.last() }), io: p.c.io }, h); },
            Err(x) => { lemma_mir_stop(w, inv, p, ch1, x, h); },
        }
    }
}

/// After RET and MIR's return the pair is one of `inv`.
proof fn lemma_in_caller(
    t: Tab, we: We, w: Side, f: nat, rt: Seq<Rets>, inv: spec_fn(Pt) -> bool, n1: Seq<Node>, y: Mw, cs: Seq<Ck>, ty: Ty, m: MS, b: Bk, p: Pt, ch1: Ch, v1: Vw, mem: Mem, fr: EFr, bs: Seq<AB>, h: Went, n: (nat, nat),
)
    requires
        h.mach, p.c.stk.len() <= n.0 + 1, p.k == n.1, done(t, we, w, f, n1, y.facts@, m, y.st, cs, bs, b, v1, p_end(p, ch1, mem, fr)), rets_ok(t, f, rt), all_set(t, w, f, rt), all_in(t, we, w, f, rt, inv, n),
        ch_le(p.ch, ch1), went_back(w, n1, y, cs, ty, b, p, ch1, v1, mem, fr, bs), ends(w, ch1, p.c, end_of(w, ch1, p.c)), p.c.stk.len() > 0,
    ensures goal(w, inv, p, h),
{
    let pe = p_end(p, ch1, mem, fr);
    let (k, b2, v2) = thm_back(t, we, w, f, rt, n1, y.facts@, m, y.st, cs, bs, b, v1, pe);
    lemma_written(t, we, w, f, rt, inv, bs, pe, k, b2, v2, n);
    assert(can_back(pe.c)) by { reveal(back_at); }
    assert(pe.c.stk.last() == fr);
    assert(pe.c.stk.drop_last() =~= p.c.stk.drop_last());
    lemma_do(w, inv, p, ch1, left(mem, fr), fr, ty, bs, h);
}

/// One step of MIR to a pair of `inv`.
proof fn lemma_mir_last(w: Side, inv: spec_fn(Pt) -> bool, p: Pt, ch1: Ch, c1: Cfg, h: Went)
    requires h.mach, ch_le(p.ch, ch1), ends(w, ch1, p.c, St::Go(c1)), c1.io == p.c.io, inv(Pt { ch: ch1, c: c1, ..p }),
    ensures goal(w, inv, p, h),
{
    lemma_arrive(w, inv, Pt { ch: ch1, c: c1, ..p });
    assert((Went { mir: true, ..h }) == (Went { mir: true, mach: true }));
    lemma_mir_step(w, inv, p, ch1, c1, h);
}

/// `m` with the instruction pointer `pc`: what the check of a return says does not speak of it.
pub open spec fn to_pc(m: MS, pc: u64) -> MS { MS { pc, ..m } }

proof fn lemma_gives_pc(t: Tab, f: nat, ns: Seq<Node>, facts: Seq<Fact>, m: MS, st: SSt, cs: Seq<Ck>, pc: u64)
    requires gives(t, f, ns, facts, m, st, cs),
    ensures gives(t, f, ns, facts, to_pc(m, pc), st, cs),
{
    reveal(gives);
    let m2 = to_pc(m, pc);
    assert forall|q: Rho| sane(t.funs[f as int], q) && #[trigger] facts_ok(ns, q, facts) implies regs(ns, q, m2) == regs(ns, q, m) by { assert(regs(ns, q, m2) =~= regs(ns, q, m)); }
}

/// The same with the machine's state, in the larger arena; MIR's half is not looked at.
proof fn lemma_mac_end(w: Side, g: Gl, a1: Arena, a2: Arena, m: MS, b: Bk, p: Pt, pe: Pt)
    requires ext(a1, a2), ms_in(a1.ns@, g.stk, m), mac_ok(w, g, a1.ns@, m, b, p), pe.s == p.s, pe.k == p.k,
    ensures mac_ok(w, g, a2.ns@, m, b, pe),
{
    lemma_mac_ext(w, g, a1, a2, m, b, p);
}

proof fn lemma_low_one(t: Tab, f: nat, ns: Seq<Node>, y: Mw, cs: Seq<Ck>, m: MS, b: Bk, v: Vw, p: Pt)
    requires mir_ok(ns, y.st, b, v, p), gives(t, f, ns, y.facts@, m, y.st, cs),
    ensures p.c.stk.len() == b.low.len() + 1,
{
    reveal(gives);
}

proof fn lemma_gives_logs(t: Tab, f: nat, ns: Seq<Node>, facts: Seq<Fact>, m: MS, st: SSt, cs: Seq<Ck>, q: Rho)
    requires gives(t, f, ns, facts, m, st, cs), sane(t.funs[f as int], q), facts_ok(ns, q, facts),
    ensures m.hs@ == t.funs[f as int].hs@, t.funs[f as int].still ==> m.log@.len() == 0, logs(ns, q, m.log@, st.log@, but(t.funs[f as int])),
{
    reveal(gives);
}

proof fn lemma_done_mid(t: Tab, we: We, w: Side, f: nat, ns: Seq<Node>, y: Mw, cs: Seq<Ck>, ty: Ty, m2: MS, b: Bk, p: Pt, ch1: Ch, v1: Vw, mem: Mem, fr: EFr, bs: Seq<AB>)
    requires p.s.rip == b.lay.ret, p.s.gpr[4] == wrap(b.lay.rsp + 8), begun(t, we, f, b), mac_ok(w, t.funs[f as int].g, ns, m2, b, p_end(p, ch1, mem, fr)), gives(t, f, ns, y.facts@, m2, y.st, cs), went_back(w, ns, y, cs, ty, b, p, ch1, v1, mem, fr, bs),
    ensures done(t, we, w, f, ns, y.facts@, m2, y.st, cs, bs, b, v1, p_end(p, ch1, mem, fr)),
{
    let pe = p_end(p, ch1, mem, fr);
    lemma_sane(t, we, w, f, ns, m2, b, pe);
    assert(facts_ok(ns, b.q, y.facts@));
    lemma_gives_logs(t, f, ns, y.facts@, m2, y.st, cs, b.q);
}

/// MIR's step from there.
proof fn lemma_ret_mid(
    t: Tab, we: We, w: Side, f: nat, rt: Seq<Rets>, inv: spec_fn(Pt) -> bool, ns: Seq<Node>, m2: MS, y: Mw, cs: Seq<Ck>, ty: Ty, b: Bk, p: Pt, ch1: Ch, v1: Vw, mem: Mem, fr: EFr, bs: Seq<AB>, h: Went, n: (nat, nat),
)
    requires
        h.mach, b.low.len() <= n.0, p.k == n.1, begun(t, we, f, b), rets_ok(t, f, rt), all_set(t, w, f, rt), all_in(t, we, w, f, rt, inv, n),
        mac_ok(w, t.funs[f as int].g, ns, m2, b, p_end(p, ch1, mem, fr)), gives(t, f, ns, y.facts@, m2, y.st, cs), p.s.rip == b.lay.ret, p.s.gpr[4] == wrap(b.lay.rsp + 8),
        ch_le(p.ch, ch1), went_back(w, ns, y, cs, ty, b, p, ch1, v1, mem, fr, bs), ends(w, ch1, p.c, end_of(w, ch1, p.c)),
    ensures goal(w, inv, p, h),
{
    let pe = p_end(p, ch1, mem, fr);
    lemma_done_mid(t, we, w, f, ns, y, cs, ty, m2, b, p, ch1, v1, mem, fr, bs);
    lemma_low_one(t, f, ns, y, cs, m2, b, v1, pe);
    assert(pe.c.stk.len() == p.c.stk.len());
    lemma_in_caller(t, we, w, f, rt, inv, ns, y, cs, ty, m2, b, p, ch1, v1, mem, fr, bs, h, n);
}

/// The pair right after RET, `m` the machine's state there.
pub proof fn lemma_ret_pair(
    t: Tab, we: We, w: Side, f: nat, rt: Seq<Rets>, inv: spec_fn(Pt) -> bool, a1: Arena, a2: Arena, m: MS, f0: Seq<Fact>, st: SSt, y: Mw, cs: Seq<Ck>, ty: Ty, b: Bk, v: Vw, p: Pt, h: Went, n: (nat, nat),
)
    requires
        h.mach, b.low.len() <= n.0, p.k == n.1, knows(w, b), ext(a1, a2), ms_in(a1.ns@, t.funs[f as int].g.stk, m), begun(t, we, f, b), rets_ok(t, f, rt), all_set(t, w, f, rt), all_in(t, we, w, f, rt, inv, n),
        mac_ok(w, t.funs[f as int].g, a1.ns@, m, b, p), mir_ok(a1.ns@, st, b, v, p), facts_ok(a1.ns@, b.q, f0),
        mir_rets(w, a1.ns@, f0, st, a2.ns@, y, cs, ty), gives(t, f, a2.ns@, y.facts@, m, y.st, cs), p.s.rip == b.lay.ret, p.s.gpr[4] == wrap(b.lay.rsp + 8),
    ensures goal(w, inv, p, h),
{
    let ns = a2.ns@;
    assert(p.c.stk.len() > 0 && p.c.io == b.io);
    assert(exists|ch1: Ch| ch_le(p.ch, ch1) && #[trigger] ret_end(w, ns, y, cs, ty, b, p, ch1)) by { reveal(mir_rets); }
    let ch1 = choose|ch1: Ch| ch_le(p.ch, ch1) && #[trigger] ret_end(w, ns, y, cs, ty, b, p, ch1);
    if let St::Halt(EOut::Stop(r, x)) = end_of(w, ch1, p.c) { if x == p.c.io && r is Ub { lemma_mir_stop(w, inv, p, ch1, r, h); return; } }
    let (v1, mem, fr, bs) = choose|v1: Vw, mem: Mem, fr: EFr, bs: Seq<AB>| #[trigger] went_back(w, ns, y, cs, ty, b, p, ch1, v1, mem, fr, bs);
    lemma_mac_end(w, t.funs[f as int].g, a1, a2, m, b, p, p_end(p, ch1, mem, fr));
    lemma_ret_mid(t, we, w, f, rt, inv, ns, m, y, cs, ty, b, p, ch1, v1, mem, fr, bs, h, n);
}

/// RET.
proof fn lemma_ret_mach(w: Side, g: Gl, n0: Seq<Node>, f0: Seq<Fact>, m0: MS, a1: Arena, m1: MS, ls: Seq<SL>, b: Bk, p: Pt) -> (s2: MState)
    requires mac_ok(w, g, n0, m0, b, p), facts_ok(n0, b.q, f0), steps(g, f0, n0, m0, a1.ns@, m1, Go::Ret, ls), m0.pc != OUT,
    ensures
        crate::rt_more::leads(w.z, p.s, p.k, s2, sl_vals(a1.ns@, b.q, ls), seq![], 1), s2.rip == b.lay.ret, s2.gpr[4] == wrap(b.lay.rsp + 8),
        mac_ok(w, g, a1.ns@, to_pc(m1, OUT), b, Pt { s: s2, ..p }),
{
    let n1 = a1.ns@;
    assert(msim(n0, b.q, b.lay, b.s0, m0, p.s));
    assert(exists|s2: MState| #[trigger] stepped(n1, b.q, b.lay, b.s0, m1, Go::Ret, s2) && crate::mem_run::goes(b.z, p.s, s2, sl_vals(n1, b.q, ls), 1)) by { reveal(steps); }
    let s2 = choose|s2: MState| #[trigger] stepped(n1, b.q, b.lay, b.s0, m1, Go::Ret, s2) && crate::mem_run::goes(b.z, p.s, s2, sl_vals(n1, b.q, ls), 1);
    lemma_leads_goes(w.z, b.z, p.s, p.k, s2, sl_vals(n1, b.q, ls), 1);
    s2
}

/// **A return ends a piece**: the machine's step is RET, MIR's block returns, and every caller has a cut for it.
pub proof fn thm_seg_ret(
    t: Tab, we: We, w: Side, f: nat, rt: Seq<Rets>, inv: spec_fn(Pt) -> bool, a0: Arena, a1: Arena, a2: Arena, f0: Seq<Fact>, m0: MS, st: SSt, m1: MS, ls: Seq<SL>, y: Mw, cs: Seq<Ck>, ty: Ty, h: Went,
)
    requires
        ext(a0, a1), ext(a1, a2), facts_in(a0.ns@, f0), st_in(a0.ns@, st), ms_in(a1.ns@, t.funs[f as int].g.stk, m1), steps(t.funs[f as int].g, f0, a0.ns@, m0, a1.ns@, m1, Go::Ret, ls),
        mir_rets(w, a1.ns@, f0, st, a2.ns@, y, cs, ty), gives(t, f, a2.ns@, y.facts@, m1, y.st, cs), rets_ok(t, f, rt), all_set(t, w, f, rt), forall|n: (nat, nat)| #[trigger] all_in(t, we, w, f, rt, inv, n), one_run(we, w), m0.pc != OUT,
    ensures seg(w, inv, |b: Bk| begun(t, we, f, b), t.funs[f as int].g, a0.ns@, f0, m0, st, h),
{
    let g = t.funs[f as int].g;
    lemma_facts_ext(a0, a1, f0);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mac_ok(w, g, a0.ns@, m0, b, p) && #[trigger] mir_ok(a0.ns@, st, b, v, p) && facts_ok(a0.ns@, b.q, f0) && begun(t, we, f, b) implies goal(w, inv, p, h) by {
        lemma_knows(t, we, w, f, b);
        let s2 = lemma_ret_mach(w, g, a0.ns@, f0, m0, a1, m1, ls, b, p);
        let (p2, m2) = (Pt { s: s2, ..p }, to_pc(m1, OUT));
        lemma_mir_ext(a0, a1, st, b, v, p);
        assert(mir_ok(a1.ns@, st, b, v, p2)) by { reveal(mir_ok); }
        assert(all_in(t, we, w, f, rt, inv, (b.low.len(), p.k)));
        lemma_gives_pc(t, f, a2.ns@, y.facts@, m1, y.st, cs, OUT);
        lemma_ret_pair(t, we, w, f, rt, inv, a1, a2, m2, f0, st, y, cs, ty, b, v, p2, Went { mach: true, ..h }, (b.low.len(), p.k));
        lemma_mach_step(w, inv, p, s2, sl_vals(a1.ns@, b.q, ls), 1, h);
    }
    reveal(seg);
}

} // verus!
