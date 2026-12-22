//! Exec mirror of `judge_fact::fin` (CT-ASM NUM-F), exact: `post_x` passes each data group's successor through it.
use crate::elf::Image;
use crate::isa::*;
use crate::post_xm::{acc_x, gpr_x};
use crate::post_sh_saf_x::shift_count_x;
use crate::post_xv::{gpr_ix, wmod_x};
use crate::refine_ctl_x::refine_x;
use crate::seed::Seed;
use crate::taint::*;
use crate::taint_ops::{eq_gpr, join_range_x};
#[cfg(verus_keep_ghost)]
use crate::judge::env;
#[cfg(verus_keep_ghost)]
use crate::judge_fact::*;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::{gpr, set_gpr};
#[cfg(verus_keep_ghost)]
use crate::judge_post::post_data;
#[cfg(verus_keep_ghost)]
use crate::judge_ctl::refine;
#[cfg(verus_keep_ghost)]
use crate::post_x::{post_body, succ_v};
#[cfg(verus_keep_ghost)]
use crate::post_xm::ranges_ok;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::*;
use vstd::prelude::*;

verus! {

fn fact_reg_x(c: CmpFact) -> (r: Gpr)
    ensures r == fact_reg(c),
{
    match c { CmpFact::Cmp { a, .. } | CmpFact::Test { a, .. } | CmpFact::Res { a, .. } | CmpFact::Slot { a, .. } | CmpFact::Car { a, .. } => a,
        CmpFact::SlotImm { .. } => Gpr::Rsp }
}

fn names_x(c: CmpFact, r: Gpr) -> (b: bool)
    ensures b == names(c, r),
{
    match c {
        CmpFact::Cmp { a, b, .. } | CmpFact::Car { a, b, .. } => eq_gpr(a, r) || match b { Opnd::Reg(y) => eq_gpr(y, r), _ => false },
        _ => eq_gpr(fact_reg_x(c), r),
    }
}

fn keeps_x(i: Instr, c: CmpFact) -> (b: bool)
    ensures b == keeps(i, c),
{
    match i {
        Instr::Mov { dst: Opnd::Reg(r), .. } | Instr::Setcc { dst: Opnd::Reg(r), .. } => !names_x(c, r),
        Instr::Movx { dst: r, .. } | Instr::Lea { dst: r, .. } | Instr::Cmov { dst: r, .. } => !names_x(c, r),
        Instr::Mov { dst: Opnd::Mem(_), .. } | Instr::Setcc { dst: Opnd::Mem(_), .. } => !matches!(c, CmpFact::Slot { .. } | CmpFact::SlotImm { .. }),
        _ => false,
    }
}

fn slot_off_x(img: &Image, seed: &Seed, depth: u64, a: &AbsState, m: Mem, next: u64) -> (r: Option<i128>)
    requires wf(a@), ranges_ok(a@),
    ensures r == slot_off(env(*img, *seed, depth as nat), a@, m, next),
{
    match acc_x(img, seed, depth, a, m, next, 8, false) {
        Some((Region::Stack, rg)) => if rg.lo == rg.hi { Some(rg.lo) } else { None },
        _ => None,
    }
}

fn gen_x(img: &Image, seed: &Seed, depth: u64, a: &AbsState, i: Instr, next: u64) -> (r: Option<CmpFact>)
    requires wf(a@), ranges_ok(a@),
    ensures r == gen(env(*img, *seed, depth as nat), a@, i, next),
{
    match i {
        Instr::Alu { op, w, dst: Opnd::Reg(r), src } =>
            if matches!(op, Alu::Add | Alu::Sub) && matches!(w, Width::W8)
                && match src { Opnd::Imm(_) => true, Opnd::Reg(y) => !eq_gpr(y, r), _ => false } {
                Some(CmpFact::Car { a: r, b: src, sub: matches!(op, Alu::Sub) })
            } else if matches!(op, Alu::Add | Alu::Sub | Alu::And | Alu::Or | Alu::Xor) && matches!(w, Width::W4 | Width::W8) {
                Some(CmpFact::Res { w, a: r })
            } else if matches!(op, Alu::Cmp) && matches!(w, Width::W8) {
                match src {
                    Opnd::Mem(m) => match slot_off_x(img, seed, depth, a, m, next) {
                        Some(o) => Some(CmpFact::Slot { a: r, o, swap: false }),
                        None => None,
                    },
                    _ => None,
                }
            } else {
                None
            },
        Instr::Alu { op, w, dst: Opnd::Mem(m), src: Opnd::Imm(k) } =>
            if matches!(op, Alu::Cmp) && matches!(w, Width::W8) {
                match slot_off_x(img, seed, depth, a, m, next) { Some(o) => Some(CmpFact::SlotImm { o, k }), None => None }
            } else {
                None
            },
        Instr::Alu { op, w, dst: Opnd::Mem(m), src: Opnd::Reg(x) } =>
            if matches!(op, Alu::Cmp) && matches!(w, Width::W8) {
                match slot_off_x(img, seed, depth, a, m, next) { Some(o) => Some(CmpFact::Slot { a: x, o, swap: true }), None => None }
            } else {
                None
            },
        Instr::Un { op, w, dst: Opnd::Reg(r) } =>
            if matches!(op, Unary::Inc | Unary::Dec | Unary::Neg) && matches!(w, Width::W4 | Width::W8) {
                Some(CmpFact::Res { w, a: r })
            } else {
                None
            },
        Instr::Sh { op, w, dst: Opnd::Reg(r), count } => {
            let nz = match count { Count::Imm(k) => shift_count_x(w, k) != 0, Count::One => true, Count::Cl => false };
            if matches!(op, Shift::Shl | Shift::Shr) && matches!(w, Width::W4 | Width::W8) && nz { Some(CmpFact::Res { w, a: r }) } else { None }
        },
        _ => None,
    }
}

fn fin_cmp_x(img: &Image, seed: &Seed, depth: u64, a: &AbsState, i: Instr, next: u64, c1: Option<CmpFact>) -> (r: Option<CmpFact>)
    requires wf(a@), ranges_ok(a@),
    ensures r == fin_cmp(env(*img, *seed, depth as nat), a@, i, next, c1),
{
    if c1.is_some() {
        return c1;
    }
    let g = gen_x(img, seed, depth, a, i, next);
    if g.is_some() {
        return g;
    }
    match a.cmp {
        Some(c) => if keeps_x(i, c) {
            a.cmp
        } else {
            match c {
                CmpFact::Car { a: x, .. } => if keeps_x(i, CmpFact::Res { w: Width::W8, a: x }) { Some(CmpFact::Res { w: Width::W8, a: x }) } else { None },
                _ => None,
            }
        },
        None => None,
    }
}

fn nat_in_x(v: AbsVal, w: Width) -> (b: bool)
    requires w == Width::W4 || w == Width::W8,
    ensures b == nat_in(v, w),
{
    matches!(v.kind, Kind::Num) && 0 <= v.range.lo && v.range.lo <= v.range.hi && v.range.hi < wmod_x(w)
}

fn cmov_ref_x(a: &AbsState, c: Cond, w: Width, dst: Gpr, y: Gpr, v1: AbsVal) -> (r: AbsVal)
    requires wf(a@), ranges_ok(a@),
    ensures r == cmov_ref(a@, c, w, dst, y, v1),
{
    if !matches!(w, Width::W4 | Width::W8) {
        return v1;
    }
    let rt = refine_x(a, c, true);
    let rf = refine_x(a, c, false);
    let vt = gpr_x(&rt, y);
    let vf = gpr_x(&rf, dst);
    if nat_in_x(vt, w) && nat_in_x(vf, w) {
        AbsVal { sec: v1.sec, kind: Kind::Num, range: join_range_x(vt.range, vf.range) }
    } else {
        v1
    }
}

fn dead_x(a: &AbsState, c: CmpFact) -> (b: bool)
    requires wf(a@),
    ensures b == dead(a@, c),
{
    let v = gpr_x(a, fact_reg_x(c));
    matches!(v.kind, Kind::Num | Kind::Ptr(_)) && v.range.lo > v.range.hi
}

fn decided_x(a: &AbsState, c: Cond) -> (r: Option<bool>)
    requires wf(a@), ranges_ok(a@),
    ensures r == decided(a@, c),
{
    match a.cmp {
        Some(fc) => if dead_x(&refine_x(a, c, true), fc) {
            Some(false)
        } else if dead_x(&refine_x(a, c, false), fc) {
            Some(true)
        } else {
            None
        },
        None => None,
    }
}

fn setcc_ref_x(a: &AbsState, c: Cond, r: Gpr, v1: AbsVal) -> (res: AbsVal)
    requires wf(a@), ranges_ok(a@),
    ensures res == setcc_ref(a@, c, r, v1),
{
    let old = gpr_x(a, r);
    match decided_x(a, c) {
        Some(b) => if matches!(old.kind, Kind::Num) && 0 <= old.range.lo && old.range.hi < 256 {
            let k: i128 = if b { 1 } else { 0 };
            AbsVal { sec: v1.sec, kind: Kind::Num, range: Range { lo: k, hi: k, lt: None } }
        } else {
            v1
        },
        None => v1,
    }
}

/// `fin`, exactly.
fn fin_st_x(img: &Image, seed: &Seed, depth: u64, i: Instr, next: u64, a: &AbsState, a1: AbsState) -> (r: AbsState)
    requires wf(a@), ranges_ok(a@),
    ensures r@ == fin(env(*img, *seed, depth as nat), i, next, a@, a1@),
{
    proof { reveal(fin); }
    let ghost e = env(*img, *seed, depth as nat);
    let ghost v1 = a1@;
    match i {
        Instr::Alu { .. } | Instr::Un { .. } | Instr::Sh { .. } | Instr::Mov { .. } | Instr::Movx { .. } | Instr::Lea { .. }
            | Instr::Cmov { .. } | Instr::Setcc { .. } => {
            let c = fin_cmp_x(img, seed, depth, a, i, next, a1.cmp);
            let mut b = a1;
            b.cmp = c;
            proof { assert(b@ == (AbsSt { cmp: fin_cmp(e, a@, i, next, v1.cmp), ..v1 })); }
            if b.gpr.len() == 16 {
                match i {
                    Instr::Cmov { c: cc, w, dst, src: Opnd::Reg(y) } => {
                        let k = gpr_ix(dst);
                        let v = cmov_ref_x(a, cc, w, dst, y, b.gpr[k]);
                        let ghost b0 = b@;
                        b.gpr.set(k, v);
                        proof { assert(b@ =~= set_gpr(b0, dst, v)); }
                    },
                    Instr::Setcc { c: cc, dst: Opnd::Reg(r) } => {
                        let k = gpr_ix(r);
                        let v = setcc_ref_x(a, cc, r, b.gpr[k]);
                        let ghost b0 = b@;
                        b.gpr.set(k, v);
                        proof { assert(b@ =~= set_gpr(b0, r, v)); }
                    },
                    _ => {},
                }
            }
            b
        },
        _ => a1,
    }
}

/// `post`'s data arm from `post_body`'s: the one successor through `fin`.
pub fn fin_x(img: &Image, seed: &Seed, depth: u64, i: Instr, next: u64, a: &AbsState, r: Option<Vec<(u64, AbsState)>>)
    -> (res: Option<Vec<(u64, AbsState)>>)
    requires
        wf(a@), ranges_ok(a@),
        !(i is Call || i is Jmp || i is Jcc || i is Ret || i is Ud2 || i is Nop),
        succ_v(r) == post_body(env(*img, *seed, depth as nat), i, next, a@),
    ensures
        succ_v(res) == match post_data(env(*img, *seed, depth as nat), i, next, AbsSt { cmp: None, ..a@ }) {
            Some(a1) => Some(seq![(next, fin(env(*img, *seed, depth as nat), i, next, a@, a1))]),
            None => None,
        },
{
    let ghost e = env(*img, *seed, depth as nat);
    match r {
        None => None,
        Some(mut v) => {
            let ghost a1 = post_data(e, i, next, AbsSt { cmp: None, ..a@ })->Some_0;
            assert(v@.len() == 1 && v@[0].1@ == a1 && v@[0].0 == next) by {
                assert(succ_v(Some(v))->Some_0 == seq![(next, a1)]);
                assert(succ_v(Some(v))->Some_0[0] == (v@[0].0, v@[0].1@));
            }
            match v.pop() {
                Some((pc, s1)) => {
                    let b = fin_st_x(img, seed, depth, i, next, a, s1);
                    let mut out: Vec<(u64, AbsState)> = Vec::new();
                    out.push((pc, b));
                    proof { assert(succ_v(Some(out))->Some_0 =~= seq![(next, fin(e, i, next, a@, a1))]); }
                    Some(out)
                },
                None => None,
            }
        },
    }
}

} // verus!
