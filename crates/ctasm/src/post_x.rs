//! The exec transfer function (docs/design/ct-asm.md §6.2, CT-ASM PX0): `post_x` is `judge_post::post` on exec states,
//! exactly (`succ_v(post_x(..)) == post(..)`), so `judge::check_cert` decides `cert_ok` with it and `infer` builds
//! certificates with it. This module holds the three refusals (a malformed state, a secret `rsp`, the variable-time
//! rule) and the dispatch by `sound::grp`; each group has its own module (`post_alu_mov_x`, `post_ctl_x`,
//! `post_sh_ar_fl_x`, `post_sse_str_x`) over the shared mirrors of `post_xv` (values, flags) and `post_xm` (operands).
//!
//! Exactness premise: `ranges_ok` (every register and stack slot `vok`). Outside it a spec range end can be an
//! `int as i128` cast Verus leaves unspecified (`rng`, `num_w`, `rng_or` on a reversed or i128-edge range), which no
//! exec value can equal. `ranges_ok_x` decides it; a certificate from `infer` meets it (joins and widenings keep
//! ranges ordered, a number's within `[0, 2^64)`).
use crate::elf::Image;
use crate::isa::*;
use crate::post_alu_mov_x::post_alu_mov_x;
use crate::post_ctl_x::post_ctl_x;
use crate::fact_x::fin_x;
use crate::post_sh_ar_fl_x::post_sh_ar_fl_x;
use crate::post_sse_str_x::post_sse_str_x;
use crate::post_xm::*;
use crate::post_xv::*;
use crate::seed::Seed;
use crate::taint::*;
use crate::taint_ops::clone_state;
#[cfg(verus_keep_ghost)]
use crate::doit::*;
#[cfg(verus_keep_ghost)]
use crate::judge::env;
#[cfg(verus_keep_ghost)]
use crate::judge_ctl::post_ctl;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::*;
#[cfg(verus_keep_ghost)]
use crate::judge_post::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::*;
use vstd::prelude::*;

verus! {

/// The successors' view.
pub open spec fn succ_v(r: Option<Vec<(u64, AbsState)>>) -> Option<Seq<(u64, AbsSt)>> {
    match r { Some(v) => Some(v@.map_values(|p: (u64, AbsState)| (p.0, p.1@))), None => None }
}

/// `post` past its refusals, `next` the fall-through pc: what each group's exec fn computes (a data successor before
/// `judge_fact::fin`, which `fact_x::fin_x` applies).
pub open spec fn post_body(e: Env, i: Instr, next: u64, a: AbsSt) -> Option<Seq<(u64, AbsSt)>> {
    match i {
        Instr::Call { .. } | Instr::Jmp { .. } | Instr::Jcc { .. } | Instr::Ret | Instr::Ud2 | Instr::Nop => post_ctl(e, i, next, a),
        _ => match post_data(e, i, next, AbsSt { cmp: None, ..a }) {
            Some(a1) => Some(seq![(next, a1)]),
            None => None,
        },
    }
}

/// A data instruction's one successor, at `next`.
pub fn one_x(next: u64, r: Option<AbsState>) -> (s: Option<Vec<(u64, AbsState)>>)
    ensures succ_v(s) == match opt_st(r) { Some(a1) => Some(seq![(next, a1)]), None => None },
{
    match r {
        Some(a1) => {
            let ghost v1 = a1@;
            let mut v = Vec::new();
            v.push((next, a1));
            proof { assert(succ_v(Some(v))->Some_0 =~= seq![(next, v1)]); }
            Some(v)
        },
        None => None,
    }
}

/// `a` with the flags' origin cleared (`post`'s data branch).
pub fn clear_cmp_x(a: &AbsState) -> (r: AbsState)
    ensures r@ == (AbsSt { cmp: None, ..a@ }), wf(a@) ==> wf(r@), ranges_ok(a@) ==> ranges_ok(r@),
{
    let mut r = clone_state(a);
    r.cmp = None;
    r
}

pub fn vok_x(v: AbsVal) -> (r: bool)
    ensures r == vok(v),
{
    v.range.lo <= v.range.hi && (!matches!(v.kind, Kind::Num) || (-0x1_0000_0000_0000_0000 < v.range.lo && v.range.hi < 0x1_0000_0000_0000_0000))
}

/// `ranges_ok`, for `check_cert` and `infer` to establish `post_x`'s premise.
pub fn ranges_ok_x(a: &AbsState) -> (r: bool)
    ensures r == ranges_ok(a@),
{
    let mut k = 0;
    while k < a.gpr.len()
        invariant k <= a.gpr@.len(), forall|k2: int| 0 <= k2 < k ==> vok(#[trigger] a.gpr@[k2]),
        decreases a.gpr@.len() - k,
    {
        if !vok_x(a.gpr[k]) {
            proof { assert(!vok(a@.gpr[k as int])); }
            return false;
        }
        k += 1;
    }
    let mut k = 0;
    while k < a.stk.len()
        invariant
            k <= a.stk@.len(), forall|k2: int| 0 <= k2 < a.gpr@.len() ==> vok(#[trigger] a.gpr@[k2]),
            forall|k2: int| 0 <= k2 < k ==> vok(#[trigger] a.stk@[k2].1),
        decreases a.stk@.len() - k,
    {
        if !vok_x(a.stk[k].1) {
            proof { assert(!vok(a@.stk[k as int].1)); }
            return false;
        }
        k += 1;
    }
    true
}

pub fn doit_x(i: Instr) -> (r: bool)
    ensures r == doit(i),
{
    match i {
        Instr::Sh { op, .. } => !matches!(op, Shift::Rcl | Shift::Rcr),
        Instr::MulDiv { op, .. } => matches!(op, MulDiv::Mul | MulDiv::Imul),
        Instr::Sse { op, ps, .. } => match op {
            Sse::PsImm => match ps {
                PsKind::Sll(n) | PsKind::Srl(n) => n == 2 || n == 4 || n == 8,
                PsKind::Sra(n) => n == 2 || n == 4,
                PsKind::Slldq | PsKind::Srldq => true,
            },
            Sse::Movsd | Sse::Movupd | Sse::Xorpd => false,
            _ => true,
        },
        Instr::RepMovs { w } | Instr::RepStos { w } => !matches!(w, Width::W8 | Width::W16),
        Instr::Xchg { .. } | Instr::Call { .. } | Instr::Jmp { .. } | Instr::Jcc { .. } | Instr::Ret | Instr::Ud2
            | Instr::Nop => false,
        _ => true,
    }
}

/// The 8 lanes of an access at `rg` of `r` are public.
fn pub8_x(a: &AbsState, r: Region, rg: Range) -> (res: bool)
    requires rg.lo <= rg.hi, rg.hi + 8 <= i128_max(),
    ensures res == forall|j: int| 0 <= j < 8 ==> !#[trigger] mem_sec(a@, r, rg, j),
{
    let mut j: i128 = 0;
    while j < 8
        invariant 0 <= j <= 8, rg.lo <= rg.hi, rg.hi + 8 <= i128_max(), forall|k: int| 0 <= k < j ==> !#[trigger] mem_sec(a@, r, rg, k),
        decreases 8 - j,
    {
        if mem_sec_x(a, r, rg, j) {
            return false;
        }
        j += 1;
    }
    true
}

/// `xop_pub`: an SSE operand is public.
pub fn xop_pub_x(img: &Image, seed: &Seed, depth: u64, a: &AbsState, o: Opnd, next: u64) -> (r: bool)
    requires wf(a@), ranges_ok(a@),
    ensures r == xop_pub(env(*img, *seed, depth as nat), a@, o, next),
{
    match o {
        Opnd::Xmm(y) => y < 16 && a.xmm[y as usize] == 0,
        Opnd::Reg(g) => gpr_x(a, g).sec == 0,
        Opnd::Imm(_) => true,
        Opnd::RegH(_) => false,
        Opnd::Mem(m) => match acc_x(img, seed, depth, a, m, next, 8, false) {
            Some((r, rg)) => pub8_x(a, r, rg),
            None => false,
        },
    }
}

/// `rd(..)`'s lanes of a `w`-wide value are public.
fn rd_pub_x(img: &Image, seed: &Seed, depth: u64, a: &AbsState, o: Opnd, w: Width, next: u64) -> (r: bool)
    requires wf(a@), ranges_ok(a@),
    ensures r == (rd(env(*img, *seed, depth as nat), a@, o, w, next) matches Some(p) && p.sec & wmask(w) == 0),
{
    match rd_x(img, seed, depth, a, o, w, next) { Some(p) => p.sec & wmask_x(w) == 0, None => false }
}

/// `vt_ok`: §6.2 item 3, the variable-time rule.
pub fn vt_ok_x(img: &Image, seed: &Seed, depth: u64, a: &AbsState, i: Instr, next: u64) -> (r: bool)
    requires wf(a@), ranges_ok(a@),
    ensures r == vt_ok(env(*img, *seed, depth as nat), a@, i, next),
{
    if doit_x(i) {
        return true;
    }
    match i {
        Instr::Sh { w, dst, count, .. } => rd_pub_x(img, seed, depth, a, dst, w, next)
            && (!matches!(count, Count::Cl) || !bit8_x(gpr_x(a, Gpr::Rcx).sec, 0)),
        Instr::Xchg { w, a: x, b } => rd_pub_x(img, seed, depth, a, x, w, next) && gpr_x(a, b).sec & wmask_x(w) == 0,
        Instr::Sse { dst, src, .. } => xop_pub_x(img, seed, depth, a, dst, next) && xop_pub_x(img, seed, depth, a, src, next),
        Instr::RepMovs { .. } => gpr_x(a, Gpr::Rcx).sec == 0,
        Instr::RepStos { .. } => gpr_x(a, Gpr::Rcx).sec == 0 && gpr_x(a, Gpr::Rax).sec == 0,
        Instr::MulDiv { .. } => false,
        _ => true,
    }
}

/// The successors of `i` (at image offset `pc`, `len` bytes long) from `a`, each with its state: exactly `post`.
pub fn post_x(img: &Image, seed: &Seed, depth: u64, i: Instr, pc: u64, len: u64, a: &AbsState) -> (r: Option<Vec<(u64, AbsState)>>)
    requires pc + len <= u64::MAX, ranges_ok(a@),
    ensures succ_v(r) == post(env(*img, *seed, depth as nat), i, pc, len as nat, a@),
{
    let next = pc + len;
    if a.gpr.len() != 16 || a.flags.len() != 6 || a.xmm.len() != 16 {
        return None;
    }
    if gpr_x(a, Gpr::Rsp).sec != 0 || !vt_ok_x(img, seed, depth, a, i, next) {
        return None;
    }
    match i {
        Instr::Alu { .. } | Instr::Mov { .. } | Instr::Movx { .. } | Instr::Lea { .. } | Instr::Xchg { .. } =>
            fin_x(img, seed, depth, i, next, a, post_alu_mov_x(img, seed, depth, i, next, a)),
        Instr::Push { .. } | Instr::Pop { .. } => fin_x(img, seed, depth, i, next, a, post_ctl_x(img, seed, depth, i, next, a)),
        Instr::Call { .. } | Instr::Jmp { .. } | Instr::Jcc { .. } | Instr::Ret | Instr::Ud2 | Instr::Nop =>
            post_ctl_x(img, seed, depth, i, next, a),
        Instr::Sh { .. } | Instr::Shd { .. } | Instr::Un { .. } | Instr::MulDiv { .. } | Instr::Imul { .. }
            | Instr::Bit { .. } | Instr::Setcc { .. } | Instr::Cmov { .. } =>
            fin_x(img, seed, depth, i, next, a, post_sh_ar_fl_x(img, seed, depth, i, next, a)),
        Instr::Sse { .. } | Instr::RepMovs { .. } | Instr::RepStos { .. } =>
            fin_x(img, seed, depth, i, next, a, post_sse_str_x(img, seed, depth, i, next, a)),
    }
}

} // verus!
