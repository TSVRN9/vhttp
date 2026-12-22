//! CT-ASM NUM-R2 (docs/design/ct-asm.md §15.2 N4, §15.4, ruling COORD-CT20): the facts a load, a store, `push`,
//! `pop`, `call`, `ret`, `jmp` or `nop` keeps and generates (`rel::rel_post` for `mem_cls`).
//! - Kill (R-A1): a fact stays only if each of its variables is neither written (`wr_gpr`; a slot the store's span may
//!   overlap, `hits`) nor changed in meaning (`rel::compat` from the state before to the successor's). A slot's kill is
//!   the overlap `judge_mem::store` drops `stk` entries for, and a `call` is its return address push, so a slot fact
//!   survives a call exactly where `stk`'s own value does (R-A2). The callee's own stores kill at their own steps.
//! - Generate (§15.2 N4): an exact 8-byte stack store of a register (`mov`, `push`) gives `S(o) = G(r)`; an exact
//!   8-byte load of a slot `stk` names (`mov`, `pop`) gives `G(r) = S(o)`, the register then holding the slot's own
//!   `AbsVal`, so a reload never reads a slot under another kind (R-A1). The source's congruences are copied to the
//!   destination.
//! `kept` is generic in the kill set, for the other `rel_post` parts. Soundness: `sound_rel_mem`.
use crate::elf::Image;
use crate::infer_call::gx;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge::env;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::acc;
use crate::judge_mem::Env;
use crate::post_xm::acc_x;
use crate::post_xv::wb_x;
use crate::rel::*;
use crate::rel_x::{compat_x, eq_var};
use crate::seed::Seed;
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::{exact, slot_at, wf};
#[cfg(verus_keep_ghost)]
use crate::post_xm::ranges_ok;
use crate::taint_ops::{eq_gpr, slot_at_x};
use vstd::prelude::*;

verus! {

/// The instructions whose facts this file gives.
pub open spec fn mem_cls(i: Instr) -> bool {
    match i {
        Instr::Mov { dst, src, .. } => dst is Mem || src is Mem,
        Instr::Pop { dst } => dst is Reg,
        Instr::Push { .. } | Instr::Call { .. } | Instr::Ret | Instr::Jmp { .. } | Instr::Nop => true,
        _ => false,
    }
}

/// `[rsp + d]`.
pub open spec fn rsp_m(d: i64) -> Mem { Mem { base: Some(Gpr::Rsp), index: None, scale: 1, disp: d, rip: false } }

/// The memory operand `i` stores to, and the store's width.
pub open spec fn st_mem(i: Instr) -> Option<(Mem, nat)> {
    match i {
        Instr::Mov { w, dst: Opnd::Mem(m), .. } => Some((m, width_bytes(w))),
        Instr::Push { .. } | Instr::Call { .. } => Some((rsp_m(-8i64), 8)),
        _ => None,
    }
}

/// `i`'s store may write the 8-byte slot at `p`: its span, as `acc` gives it, overlaps the slot. A store `acc`
/// refuses may write any (`post` refuses it too).
pub open spec fn hits(e: Env, i: Instr, next: u64, a: AbsSt, p: int) -> bool {
    match st_mem(i) {
        None => false,
        Some((m, nb)) => hit_at(e, a, m, next, nb, p),
    }
}

/// An `nb`-byte store at `m` may write the 8-byte slot at `p`.
pub open spec fn hit_at(e: Env, a: AbsSt, m: Mem, next: u64, nb: nat, p: int) -> bool {
    match acc(e, a, m, next, nb, true) {
        Some((r, rg)) => r is Stack && rg.lo < p + 8 && p < rg.hi + nb,
        None => true,
    }
}

/// `i` may write the GPR at index `k`.
pub open spec fn wr_gpr(i: Instr, k: int) -> bool {
    match i {
        Instr::Mov { dst: Opnd::Reg(d), .. } => k == gpr_index(d),
        Instr::Mov { dst: Opnd::RegH(d), .. } => k == gpr_index(d),
        Instr::Pop { dst: Opnd::Reg(d) } => k == 4 || k == gpr_index(d),
        Instr::Pop { .. } | Instr::Push { .. } | Instr::Call { .. } | Instr::Ret => k == 4,
        _ => false,
    }
}

/// The variables `i` may write.
pub open spec fn kill_mem(e: Env, i: Instr, next: u64, a: AbsSt) -> spec_fn(Var) -> bool {
    |v: Var| match v {
        Var::G(r) => wr_gpr(i, gpr_index(r) as int),
        Var::S(p) => hits(e, i, next, a, p as int),
        Var::L(_) => false,
    }
}

// ---- what a step keeps (generic in the kill set) ----

/// `v` keeps its value (`kill` spares it) and its meaning (`compat`, R-A1) from `a` to `b`.
pub open spec fn keep_v(a: AbsSt, b: AbsSt, kill: spec_fn(Var) -> bool, v: Var) -> bool {
    !kill(v) && compat(a.gpr, a.stk, b.gpr, b.stk, v)
}

/// Every variable `x` uses is `keep_v`.
pub open spec fn keep_f(a: AbsSt, b: AbsSt, kill: spec_fn(Var) -> bool, x: Fact) -> bool {
    &&& x.t0.a == 0 || keep_v(a, b, kill, x.t0.v)
    &&& x.t1.a == 0 || keep_v(a, b, kill, x.t1.v)
    &&& x.t2.a == 0 || keep_v(a, b, kill, x.t2.v)
}

/// `a`'s facts and congruences that hold in `b` because their variables are kept.
pub open spec fn kept(a: AbsSt, b: AbsSt, kill: spec_fn(Var) -> bool) -> NumRelS {
    NumRelS {
        facts: a.rel.facts.filter(|x: Fact| keep_f(a, b, kill, x)),
        cong: a.rel.cong.filter(|c: Cong| keep_v(a, b, kill, c.v)),
    }
}

// ---- what a step generates ----

/// An exact 8-byte stack store of `q` at `m`: `S(o) = G(q)`.
pub open spec fn spill(e: Env, a: AbsSt, m: Mem, next: u64, q: Gpr) -> Option<(Var, Var)> {
    match acc(e, a, m, next, 8, true) {
        Some((Region::Stack, rg)) => if exact(rg) { Some((Var::S(rg.lo), Var::G(q))) } else { None },
        _ => None,
    }
}

/// An exact 8-byte load at `m` of a stack slot `stk` names, into `d`: `G(d) = S(o)`.
pub open spec fn reload(e: Env, a: AbsSt, m: Mem, next: u64, d: Gpr) -> Option<(Var, Var)> {
    match acc(e, a, m, next, 8, false) {
        Some((Region::Stack, rg)) => if exact(rg) && slot_at(a.stk, rg.lo as int) is Some {
            Some((Var::G(d), Var::S(rg.lo)))
        } else {
            None
        },
        _ => None,
    }
}

/// PUSH-MEM: `push m` of a slot `stk` names (SDM PUSH: the source is read at the old `rsp`), stored at `rsp - 8` clear of
/// it: `S(new) = S(o)`.
pub open spec fn repush(e: Env, a: AbsSt, m: Mem, next: u64) -> Option<(Var, Var)> {
    match (acc(e, a, m, next, 8, false), acc(e, a, rsp_m(-8i64), next, 8, true)) {
        (Some((Region::Stack, r)), Some((Region::Stack, w))) => if exact(r) && exact(w) && slot_at(a.stk, r.lo as int) is Some
            && (r.lo + 8 <= w.lo || w.lo + 8 <= r.lo) {
            Some((Var::S(w.lo), Var::S(r.lo)))
        } else {
            None
        },
        _ => None,
    }
}

/// The equality `(d, x)`, `d = x`, that `i` makes (§15.2 N4 spill and reload).
pub open spec fn eq_mem(e: Env, i: Instr, next: u64, a: AbsSt) -> Option<(Var, Var)> {
    match i {
        Instr::Mov { w: Width::W8, dst: Opnd::Mem(m), src: Opnd::Reg(q) } => spill(e, a, m, next, q),
        Instr::Mov { w: Width::W8, dst: Opnd::Reg(d), src: Opnd::Mem(m) } => reload(e, a, m, next, d),
        Instr::Push { src: Opnd::Reg(q) } => if q != Gpr::Rsp { spill(e, a, rsp_m(-8i64), next, q) } else { None },
        Instr::Push { src: Opnd::Mem(m) } => repush(e, a, m, next),
        Instr::Pop { dst: Opnd::Reg(d) } => if d != Gpr::Rsp { reload(e, a, rsp_m(0i64), next, d) } else { None },
        _ => None,
    }
}

/// `d = x` as two facts.
pub open spec fn eq_facts(d: Var, x: Var) -> Seq<Fact> {
    seq![
        Fact { t0: Term { v: d, a: 1 }, t1: Term { v: x, a: -1i64 }, t2: Term { v: x, a: 0 }, c: 0 },
        Fact { t0: Term { v: x, a: 1 }, t1: Term { v: d, a: -1i64 }, t2: Term { v: x, a: 0 }, c: 0 },
    ]
}

/// `x`'s congruences in `cs`, moved to `d`.
pub open spec fn cong_copy(cs: Seq<Cong>, d: Var, x: Var) -> Seq<Cong> {
    cs.filter(|c: Cong| c.v == x).map_values(|c: Cong| Cong { v: d, ..c })
}

/// `rel::rel_post` for `mem_cls(i)`: what `a`'s facts keep through `i` into the successor `b`, plus `i`'s equality.
pub open spec fn rel_post_mem(e: Env, i: Instr, pc: u64, n: nat, a: AbsSt, b: AbsSt) -> NumRelS {
    let next = (pc + n) as u64;
    let k = kept(a, b, kill_mem(e, i, next, a));
    if b.gpr.len() != 16 {
        rel_none()
    } else {
        match eq_mem(e, i, next, a) {
            Some((d, x)) => NumRelS { facts: k.facts + eq_facts(d, x), cong: k.cong + cong_copy(a.rel.cong, d, x) },
            None => k,
        }
    }
}

// ---- exec ----

pub fn mem_cls_x(i: Instr) -> (r: bool)
    ensures r == mem_cls(i),
{
    match i {
        Instr::Mov { dst: Opnd::Mem(_), .. } | Instr::Mov { src: Opnd::Mem(_), .. } => true,
        Instr::Pop { dst: Opnd::Reg(_) } => true,
        Instr::Push { .. } | Instr::Call { .. } | Instr::Ret | Instr::Jmp { .. } | Instr::Nop => true,
        _ => false,
    }
}

fn rsp_m_x(d: i64) -> (m: Mem)
    ensures m == rsp_m(d),
{
    Mem { base: Some(Gpr::Rsp), index: None, scale: 1, disp: d, rip: false }
}

fn st_mem_x(i: Instr) -> (r: Option<(Mem, u64)>)
    ensures
        match st_mem(i) {
            Some((m, nb)) => r == Some((m, nb as u64)) && nb <= 16,
            None => r is None,
        },
{
    match i {
        Instr::Mov { w, dst: Opnd::Mem(m), .. } => Some((m, wb_x(w))),
        Instr::Push { .. } | Instr::Call { .. } => Some((rsp_m_x(-8), 8)),
        _ => None,
    }
}

fn wr_gpr_x(i: Instr, k: usize) -> (r: bool)
    ensures r == wr_gpr(i, k as int),
{
    match i {
        Instr::Mov { dst: Opnd::Reg(d), .. } => k == gx(d),
        Instr::Mov { dst: Opnd::RegH(d), .. } => k == gx(d),
        Instr::Pop { dst: Opnd::Reg(d) } => k == 4 || k == gx(d),
        Instr::Pop { .. } | Instr::Push { .. } | Instr::Call { .. } | Instr::Ret => k == 4,
        _ => false,
    }
}

/// The store's span as `hits` reads it: `None` with no store, `Some(acc(..))` else.
pub open spec fn st_acc(e: Env, i: Instr, next: u64, a: AbsSt) -> Option<Option<(Region, Range)>> {
    match st_mem(i) {
        None => None,
        Some((m, nb)) => Some(acc(e, a, m, next, nb, true)),
    }
}

pub fn st_acc_x(img: &Image, seed: &Seed, depth: u64, i: Instr, next: u64, a: &AbsState) -> (r: (Option<Option<(Region, Range)>>, u64))
    requires wf(a@), ranges_ok(a@),
    ensures
        r.0 == st_acc(env(*img, *seed, depth as nat), i, next, a@),
        st_mem(i) matches Some((_, nb)) ==> r.1 == nb,
        r.0 matches Some(Some((_, rg))) ==> rg.hi + r.1 <= i128::MAX,
{
    match st_mem_x(i) {
        None => (None, 0),
        Some((m, nb)) => (Some(acc_x(img, seed, depth, a, m, next, nb, true)), nb),
    }
}

pub fn kill_x(i: Instr, sa: Option<Option<(Region, Range)>>, nb: u64, v: Var, Ghost(e): Ghost<Env>, Ghost(next): Ghost<u64>,
    Ghost(a): Ghost<AbsSt>) -> (r: bool)
    requires
        sa == st_acc(e, i, next, a), st_mem(i) matches Some((_, w)) ==> nb == w,
        sa matches Some(Some((_, rg))) ==> rg.hi + nb <= i128::MAX,
    ensures r == kill_mem(e, i, next, a)(v),
{
    match v {
        Var::G(g) => wr_gpr_x(i, gx(g)),
        Var::S(p) => match sa {
            None => false,
            Some(None) => true,
            Some(Some((Region::Stack, rg))) => (p > i128::MAX - 8 || rg.lo < p + 8) && p < rg.hi + nb as i128,
            Some(Some(_)) => false,
        },
        Var::L(_) => false,
    }
}

fn keep_v_x(i: Instr, sa: Option<Option<(Region, Range)>>, nb: u64, a: &AbsState, b: &AbsState, v: Var, Ghost(e): Ghost<Env>,
    Ghost(next): Ghost<u64>) -> (r: bool)
    requires
        sa == st_acc(e, i, next, a@), st_mem(i) matches Some((_, w)) ==> nb == w,
        sa matches Some(Some((_, rg))) ==> rg.hi + nb <= i128::MAX, a.gpr@.len() == 16, b.gpr@.len() == 16,
    ensures r == keep_v(a@, b@, kill_mem(e, i, next, a@), v),
{
    !kill_x(i, sa, nb, v, Ghost(e), Ghost(next), Ghost(a@)) && compat_x(&a.gpr, &a.stk, &b.gpr, &b.stk, v)
}

fn spill_x(img: &Image, seed: &Seed, depth: u64, a: &AbsState, m: Mem, next: u64, q: Gpr) -> (r: Option<(Var, Var)>)
    requires wf(a@), ranges_ok(a@),
    ensures r == spill(env(*img, *seed, depth as nat), a@, m, next, q),
{
    match acc_x(img, seed, depth, a, m, next, 8, true) {
        Some((Region::Stack, rg)) => if rg.lo == rg.hi { Some((Var::S(rg.lo), Var::G(q))) } else { None },
        _ => None,
    }
}

pub fn reload_x(img: &Image, seed: &Seed, depth: u64, a: &AbsState, m: Mem, next: u64, d: Gpr) -> (r: Option<(Var, Var)>)
    requires wf(a@), ranges_ok(a@),
    ensures r == reload(env(*img, *seed, depth as nat), a@, m, next, d),
{
    match acc_x(img, seed, depth, a, m, next, 8, false) {
        Some((Region::Stack, rg)) => if rg.lo == rg.hi && slot_at_x(&a.stk, rg.lo).is_some() {
            Some((Var::G(d), Var::S(rg.lo)))
        } else {
            None
        },
        _ => None,
    }
}

fn repush_x(img: &Image, seed: &Seed, depth: u64, a: &AbsState, m: Mem, next: u64) -> (r: Option<(Var, Var)>)
    requires wf(a@), ranges_ok(a@),
    ensures r == repush(env(*img, *seed, depth as nat), a@, m, next),
{
    match (acc_x(img, seed, depth, a, m, next, 8, false), acc_x(img, seed, depth, a, rsp_m_x(-8), next, 8, true)) {
        (Some((Region::Stack, r)), Some((Region::Stack, w))) => if r.lo == r.hi && w.lo == w.hi && slot_at_x(&a.stk, r.lo).is_some()
            && (r.lo + 8 <= w.lo || w.lo + 8 <= r.lo) {
            Some((Var::S(w.lo), Var::S(r.lo)))
        } else {
            None
        },
        _ => None,
    }
}

pub fn eq_mem_x(img: &Image, seed: &Seed, depth: u64, i: Instr, next: u64, a: &AbsState) -> (r: Option<(Var, Var)>)
    requires wf(a@), ranges_ok(a@),
    ensures r == eq_mem(env(*img, *seed, depth as nat), i, next, a@),
{
    match i {
        Instr::Mov { w: Width::W8, dst: Opnd::Mem(m), src: Opnd::Reg(q) } => spill_x(img, seed, depth, a, m, next, q),
        Instr::Mov { w: Width::W8, dst: Opnd::Reg(d), src: Opnd::Mem(m) } => reload_x(img, seed, depth, a, m, next, d),
        Instr::Push { src: Opnd::Reg(q) } => if !eq_gpr(q, Gpr::Rsp) { spill_x(img, seed, depth, a, rsp_m_x(-8), next, q) } else { None },
        Instr::Push { src: Opnd::Mem(m) } => repush_x(img, seed, depth, a, m, next),
        Instr::Pop { dst: Opnd::Reg(d) } => if !eq_gpr(d, Gpr::Rsp) { reload_x(img, seed, depth, a, rsp_m_x(0), next, d) } else { None },
        _ => None,
    }
}

/// `rel_post_mem`.
pub fn rel_post_mem_x(img: &Image, seed: &Seed, depth: u64, i: Instr, pc: u64, n: u64, a: &AbsState, b: &AbsState) -> (r: NumRel)
    requires wf(a@), ranges_ok(a@), pc + n <= u64::MAX,
    ensures r@ == rel_post_mem(env(*img, *seed, depth as nat), i, pc, n as nat, a@, b@),
{
    let ghost e = env(*img, *seed, depth as nat);
    let next = pc + n;
    let ghost kl = kill_mem(e, i, next, a@);
    if b.gpr.len() != 16 {
        let r = NumRel { facts: Vec::new(), cong: Vec::new() };
        proof { assert(r@.facts =~= rel_none().facts); assert(r@.cong =~= rel_none().cong); }
        return r;
    }
    let (sa, nb) = st_acc_x(img, seed, depth, i, next, a);
    let mut facts: Vec<Fact> = Vec::new();
    let mut j = 0;
    while j < a.rel.facts.len()
        invariant
            j <= a.rel.facts@.len(), a.gpr@.len() == 16, b.gpr@.len() == 16, kl == kill_mem(e, i, next, a@),
            sa == st_acc(e, i, next, a@), st_mem(i) matches Some((_, w)) ==> nb == w,
            sa matches Some(Some((_, rg))) ==> rg.hi + nb <= i128::MAX,
            facts@ == a@.rel.facts.take(j as int).filter(|x: Fact| keep_f(a@, b@, kl, x)),
        decreases a.rel.facts.len() - j,
    {
        let x = a.rel.facts[j];
        if (x.t0.a == 0 || keep_v_x(i, sa, nb, a, b, x.t0.v, Ghost(e), Ghost(next)))
            && (x.t1.a == 0 || keep_v_x(i, sa, nb, a, b, x.t1.v, Ghost(e), Ghost(next)))
            && (x.t2.a == 0 || keep_v_x(i, sa, nb, a, b, x.t2.v, Ghost(e), Ghost(next))) {
            facts.push(x);
        }
        proof {
            reveal(Seq::filter);
            assert(a@.rel.facts.take(j as int + 1).drop_last() =~= a@.rel.facts.take(j as int));
            assert(a@.rel.facts.take(j as int + 1).last() == x);
        }
        j += 1;
    }
    proof { assert(a@.rel.facts.take(a.rel.facts@.len() as int) =~= a@.rel.facts); }
    let mut cong: Vec<Cong> = Vec::new();
    let mut j = 0;
    while j < a.rel.cong.len()
        invariant
            j <= a.rel.cong@.len(), a.gpr@.len() == 16, b.gpr@.len() == 16, kl == kill_mem(e, i, next, a@),
            sa == st_acc(e, i, next, a@), st_mem(i) matches Some((_, w)) ==> nb == w,
            sa matches Some(Some((_, rg))) ==> rg.hi + nb <= i128::MAX,
            cong@ == a@.rel.cong.take(j as int).filter(|c: Cong| keep_v(a@, b@, kl, c.v)),
        decreases a.rel.cong.len() - j,
    {
        let c = a.rel.cong[j];
        if keep_v_x(i, sa, nb, a, b, c.v, Ghost(e), Ghost(next)) {
            cong.push(c);
        }
        proof {
            reveal(Seq::filter);
            assert(a@.rel.cong.take(j as int + 1).drop_last() =~= a@.rel.cong.take(j as int));
            assert(a@.rel.cong.take(j as int + 1).last() == c);
        }
        j += 1;
    }
    proof { assert(a@.rel.cong.take(a.rel.cong@.len() as int) =~= a@.rel.cong); }
    let ghost k = kept(a@, b@, kl);
    match eq_mem_x(img, seed, depth, i, next, a) {
        Some((d, x)) => {
            let ghost f0 = facts@;
            facts.push(Fact { t0: Term { v: d, a: 1 }, t1: Term { v: x, a: -1 }, t2: Term { v: x, a: 0 }, c: 0 });
            facts.push(Fact { t0: Term { v: x, a: 1 }, t1: Term { v: d, a: -1 }, t2: Term { v: x, a: 0 }, c: 0 });
            proof { assert(facts@ =~= f0 + eq_facts(d, x)); }
            let ghost c0 = cong@;
            let mut j = 0;
            while j < a.rel.cong.len()
                invariant
                    j <= a.rel.cong@.len(),
                    cong@ == c0 + a@.rel.cong.take(j as int).filter(|c: Cong| c.v == x).map_values(|c: Cong| Cong { v: d, ..c }),
                decreases a.rel.cong.len() - j,
            {
                let c = a.rel.cong[j];
                let ghost before = a@.rel.cong.take(j as int).filter(|c: Cong| c.v == x);
                if eq_var(c.v, x) {
                    proof {
                        assert(before.push(c).map_values(|c: Cong| Cong { v: d, ..c })
                            =~= before.map_values(|c: Cong| Cong { v: d, ..c }).push(Cong { v: d, ..c }));
                    }
                    cong.push(Cong { v: d, t: c.t, r: c.r });
                    proof { assert(cong@ =~= c0 + before.push(c).map_values(|c: Cong| Cong { v: d, ..c })); }
                }
                proof {
                    reveal(Seq::filter);
                    assert(a@.rel.cong.take(j as int + 1).drop_last() =~= a@.rel.cong.take(j as int));
                    assert(a@.rel.cong.take(j as int + 1).last() == c);
                }
                j += 1;
            }
            proof { assert(a@.rel.cong.take(a.rel.cong@.len() as int) =~= a@.rel.cong); }
            NumRel { facts, cong }
        },
        None => NumRel { facts, cong },
    }
}

} // verus!
