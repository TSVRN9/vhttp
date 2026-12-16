//! CT-ASM NUM-K (docs/design/ct-asm.md §15.1 class C7, ruling COORD-CT20): the facts an instruction with no other
//! `rel_post` arm keeps (`rel::rel_post` for `kcls`): SSE, `setcc`, `bt`/`bts`/`btr`/`btc` and `shld`/`shrd` on a
//! register, `mul`/`imul` (one operand), `div`/`idiv`, `xchg` of a register, `rep movs`/`rep stos`.
//! - Keep only (R-A1): a fact or congruence stays when none of its variables is written and each keeps its meaning
//!   (`rel::compat`), as in `rel_mem::kept` (generic in the kill set, R2's). Nothing is generated.
//! - Written GPRs (`wg`): the destination register of `sse` (`movd`/`movq`/`pmovmskb` to a GPR), `setcc`, `bt*`,
//!   `shd`; `rax`/`rdx` for `mul`; `xchg`'s two registers; `rcx`/`rsi`/`rdi` for `rep`. Flags are no variable.
//! - Written slots: an SSE store to memory kills the slots its span may overlap (`rel_mem::hit_at`, R2's overlap
//!   test, at the store's width `sse_nb`); `rep` writes memory over a range the model does not bound, so it kills
//!   every slot (R-A2: no fewer than `stk`'s own rule, which `post_rep` applies to the whole region).
//! - A class member whose write the model cannot bound (a memory destination of `setcc`, `bt*`, `shd`, `xchg`) is
//!   not in `kcls` and keeps nothing.
//! - `rep` also generates the facts `rel_rep::rep_gen` gives (NUM-A, ruling COORD-CT34 (d)).
//! Soundness: `sound_rel_keep`.
use crate::elf::Image;
use crate::infer_call::gx;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge::env;
use crate::judge_mem::Env;
use crate::post_xm::acc_x;
use crate::rel::*;
#[cfg(verus_keep_ghost)]
use crate::rel_alu::gi;
#[cfg(verus_keep_ghost)]
use crate::rel_mem::{hit_at, keep_f, keep_v, kept};
use crate::rel_x::compat_x;
use crate::seed::Seed;
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::wf;
#[cfg(verus_keep_ghost)]
use crate::post_xm::ranges_ok;
use vstd::prelude::*;

verus! {

/// The instructions whose facts this file gives. Disjoint from `mem_cls`, `alu_cls`, `jcc` and `cmovcc`.
pub open spec fn kcls(i: Instr) -> bool {
    match i {
        Instr::Sse { .. } => true,
        Instr::Setcc { dst, .. } => dst is Reg || dst is RegH,
        Instr::Bit { dst, .. } => dst is Reg,
        Instr::Shd { dst, .. } => dst is Reg,
        Instr::MulDiv { .. } => true,
        Instr::Xchg { a, .. } => a is Reg,
        Instr::RepMovs { .. } | Instr::RepStos { .. } => true,
        _ => false,
    }
}

/// `i` may write the GPR at index `k`.
pub open spec fn wg(i: Instr, k: int) -> bool {
    match i {
        Instr::Sse { dst: Opnd::Reg(d), .. } => k == gi(d),
        Instr::Sse { dst: Opnd::RegH(d), .. } => k == gi(d),
        Instr::Setcc { dst: Opnd::Reg(d), .. } => k == gi(d),
        Instr::Setcc { dst: Opnd::RegH(d), .. } => k == gi(d),
        Instr::Bit { dst: Opnd::Reg(d), .. } => k == gi(d),
        Instr::Shd { dst: Opnd::Reg(d), .. } => k == gi(d),
        Instr::MulDiv { .. } => k == 0 || k == 2,
        Instr::Xchg { a: Opnd::Reg(d), b, .. } => k == gi(d) || k == gi(b),
        Instr::RepMovs { .. } | Instr::RepStos { .. } => k == 1 || k == 6 || k == 7,
        _ => false,
    }
}

/// The bytes an SSE move to memory writes (`movd` 4, `movq`/`movsd` 8, 128-bit moves 16); 0 for an op that has no
/// memory destination (such a step faults).
pub open spec fn sse_nb(op: Sse) -> nat {
    match op {
        Sse::Movd => 4,
        Sse::Movq | Sse::Movsd => 8,
        Sse::Movaps | Sse::Movdqa | Sse::Movups | Sse::Movdqu | Sse::Movupd => 16,
        _ => 0,
    }
}

/// The store `i` makes and its width.
pub open spec fn kst(i: Instr) -> Option<(Mem, nat)> {
    match i {
        Instr::Sse { op, dst: Opnd::Mem(m), .. } => if sse_nb(op) > 0 { Some((m, sse_nb(op))) } else { None },
        _ => None,
    }
}

/// `i` writes memory over a range the model does not bound.
pub open spec fn kall(i: Instr) -> bool {
    i is RepMovs || i is RepStos
}

/// The variables `i` may write.
pub open spec fn kill_keep(e: Env, i: Instr, next: u64, a: AbsSt) -> spec_fn(Var) -> bool {
    |v: Var| match v {
        Var::G(r) => wg(i, gi(r)),
        Var::S(p) => kall(i) || match kst(i) {
            Some((m, nb)) => hit_at(e, a, m, next, nb, p as int),
            None => false,
        },
        Var::L(_) => false,
    }
}

/// `rel::rel_post` for `kcls(i)`: what is kept, and the facts `rep` generates (`rel_rep`, NUM-A).
pub open spec fn rel_post_keep(e: Env, i: Instr, pc: u64, n: nat, a: AbsSt, b: AbsSt) -> NumRelS {
    if b.gpr.len() != 16 { rel_none() } else {
        let k = kept(a, b, kill_keep(e, i, (pc + n) as u64, a));
        NumRelS { facts: k.facts + crate::rel_rep::rep_gen(e, i, pc, n, a, b), cong: k.cong }
    }
}

// ---- exec ----

pub fn kcls_x(i: Instr) -> (r: bool)
    ensures r == kcls(i),
{
    match i {
        Instr::Sse { .. } | Instr::MulDiv { .. } | Instr::RepMovs { .. } | Instr::RepStos { .. } => true,
        Instr::Setcc { dst, .. } => matches!(dst, Opnd::Reg(_) | Opnd::RegH(_)),
        Instr::Bit { dst, .. } | Instr::Shd { dst, .. } => matches!(dst, Opnd::Reg(_)),
        Instr::Xchg { a, .. } => matches!(a, Opnd::Reg(_)),
        _ => false,
    }
}

fn wg_x(i: Instr, k: usize) -> (r: bool)
    ensures r == wg(i, k as int),
{
    match i {
        Instr::Sse { dst: Opnd::Reg(d), .. } => k == gx(d),
        Instr::Sse { dst: Opnd::RegH(d), .. } => k == gx(d),
        Instr::Setcc { dst: Opnd::Reg(d), .. } => k == gx(d),
        Instr::Setcc { dst: Opnd::RegH(d), .. } => k == gx(d),
        Instr::Bit { dst: Opnd::Reg(d), .. } => k == gx(d),
        Instr::Shd { dst: Opnd::Reg(d), .. } => k == gx(d),
        Instr::MulDiv { .. } => k == 0 || k == 2,
        Instr::Xchg { a: Opnd::Reg(d), b, .. } => k == gx(d) || k == gx(b),
        Instr::RepMovs { .. } | Instr::RepStos { .. } => k == 1 || k == 6 || k == 7,
        _ => false,
    }
}

fn sse_nb_x(op: Sse) -> (r: u64)
    ensures r == sse_nb(op),
{
    match op {
        Sse::Movd => 4,
        Sse::Movq | Sse::Movsd => 8,
        Sse::Movaps | Sse::Movdqa | Sse::Movups | Sse::Movdqu | Sse::Movupd => 16,
        _ => 0,
    }
}

fn kst_x(i: Instr) -> (r: Option<(Mem, u64)>)
    ensures
        match kst(i) {
            Some((m, nb)) => r == Some((m, nb as u64)) && nb <= 16,
            None => r is None,
        },
{
    match i {
        Instr::Sse { op, dst: Opnd::Mem(m), .. } => if sse_nb_x(op) > 0 { Some((m, sse_nb_x(op))) } else { None },
        _ => None,
    }
}

fn kall_x(i: Instr) -> (r: bool)
    ensures r == kall(i),
{
    matches!(i, Instr::RepMovs { .. } | Instr::RepStos { .. })
}

/// The store's span as `kill_keep` reads it: `None` with no store, `Some(acc(..))` else.
pub open spec fn st_acc_k(e: Env, i: Instr, next: u64, a: AbsSt) -> Option<Option<(Region, Range)>> {
    match kst(i) {
        None => None,
        Some((m, nb)) => Some(crate::judge_mem::acc(e, a, m, next, nb, true)),
    }
}

fn st_acc_k_x(img: &Image, seed: &Seed, depth: u64, i: Instr, next: u64, a: &AbsState) -> (r: (Option<Option<(Region, Range)>>, u64))
    requires wf(a@), ranges_ok(a@),
    ensures
        r.0 == st_acc_k(env(*img, *seed, depth as nat), i, next, a@),
        kst(i) matches Some((_, nb)) ==> r.1 == nb,
        r.0 matches Some(Some((_, rg))) ==> rg.hi + r.1 <= i128::MAX,
{
    match kst_x(i) {
        None => (None, 0),
        Some((m, nb)) => (Some(acc_x(img, seed, depth, a, m, next, nb, true)), nb),
    }
}

fn kill_k_x(i: Instr, sa: Option<Option<(Region, Range)>>, nb: u64, v: Var, Ghost(e): Ghost<Env>, Ghost(next): Ghost<u64>,
    Ghost(a): Ghost<AbsSt>) -> (r: bool)
    requires
        sa == st_acc_k(e, i, next, a), kst(i) matches Some((_, w)) ==> nb == w,
        sa matches Some(Some((_, rg))) ==> rg.hi + nb <= i128::MAX,
    ensures r == kill_keep(e, i, next, a)(v),
{
    match v {
        Var::G(g) => wg_x(i, gx(g)),
        Var::S(p) => kall_x(i) || match sa {
            None => false,
            Some(None) => true,
            Some(Some((Region::Stack, rg))) => (p > i128::MAX - 8 || rg.lo < p + 8) && p < rg.hi + nb as i128,
            Some(Some(_)) => false,
        },
        Var::L(_) => false,
    }
}

fn keep_v_k_x(i: Instr, sa: Option<Option<(Region, Range)>>, nb: u64, a: &AbsState, b: &AbsState, v: Var, Ghost(e): Ghost<Env>,
    Ghost(next): Ghost<u64>) -> (r: bool)
    requires
        sa == st_acc_k(e, i, next, a@), kst(i) matches Some((_, w)) ==> nb == w,
        sa matches Some(Some((_, rg))) ==> rg.hi + nb <= i128::MAX, a.gpr@.len() == 16, b.gpr@.len() == 16,
    ensures r == keep_v(a@, b@, kill_keep(e, i, next, a@), v),
{
    !kill_k_x(i, sa, nb, v, Ghost(e), Ghost(next), Ghost(a@)) && compat_x(&a.gpr, &a.stk, &b.gpr, &b.stk, v)
}

/// `rel_post_keep`.
pub fn rel_post_keep_x(img: &Image, seed: &Seed, depth: u64, i: Instr, pc: u64, n: u64, a: &AbsState, b: &AbsState) -> (r: NumRel)
    requires wf(a@), ranges_ok(a@), pc + n <= u64::MAX,
    ensures r@ == rel_post_keep(env(*img, *seed, depth as nat), i, pc, n as nat, a@, b@),
{
    let ghost e = env(*img, *seed, depth as nat);
    let next = pc + n;
    let ghost kl = kill_keep(e, i, next, a@);
    if b.gpr.len() != 16 {
        let r = NumRel { facts: Vec::new(), cong: Vec::new() };
        proof { assert(r@.facts =~= rel_none().facts); assert(r@.cong =~= rel_none().cong); }
        return r;
    }
    let (sa, nb) = st_acc_k_x(img, seed, depth, i, next, a);
    let mut facts: Vec<Fact> = Vec::new();
    let mut j = 0;
    while j < a.rel.facts.len()
        invariant
            j <= a.rel.facts@.len(), a.gpr@.len() == 16, b.gpr@.len() == 16, kl == kill_keep(e, i, next, a@),
            sa == st_acc_k(e, i, next, a@), kst(i) matches Some((_, w)) ==> nb == w,
            sa matches Some(Some((_, rg))) ==> rg.hi + nb <= i128::MAX,
            facts@ == a@.rel.facts.take(j as int).filter(|x: Fact| keep_f(a@, b@, kl, x)),
        decreases a.rel.facts.len() - j,
    {
        let x = a.rel.facts[j];
        if (x.t0.a == 0 || keep_v_k_x(i, sa, nb, a, b, x.t0.v, Ghost(e), Ghost(next)))
            && (x.t1.a == 0 || keep_v_k_x(i, sa, nb, a, b, x.t1.v, Ghost(e), Ghost(next)))
            && (x.t2.a == 0 || keep_v_k_x(i, sa, nb, a, b, x.t2.v, Ghost(e), Ghost(next))) {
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
    crate::rel_rep::rep_gen_x(img, seed, depth, i, pc, n, a, b, &mut facts);
    let mut cong: Vec<Cong> = Vec::new();
    let mut j = 0;
    while j < a.rel.cong.len()
        invariant
            j <= a.rel.cong@.len(), a.gpr@.len() == 16, b.gpr@.len() == 16, kl == kill_keep(e, i, next, a@),
            sa == st_acc_k(e, i, next, a@), kst(i) matches Some((_, w)) ==> nb == w,
            sa matches Some(Some((_, rg))) ==> rg.hi + nb <= i128::MAX,
            cong@ == a@.rel.cong.take(j as int).filter(|c: Cong| keep_v(a@, b@, kl, c.v)),
        decreases a.rel.cong.len() - j,
    {
        let c = a.rel.cong[j];
        if keep_v_k_x(i, sa, nb, a, b, c.v, Ghost(e), Ghost(next)) {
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
    NumRel { facts, cong }
}

} // verus!
