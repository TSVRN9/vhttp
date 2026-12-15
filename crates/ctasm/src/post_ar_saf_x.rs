//! `post_sh_ar_fl_x`'s arithmetic: `post_un`, `post_mul` and `post_imul` on exec states, each equal to its spec (CT-ASM PX-saf).
use crate::elf::Image;
use crate::isa::*;
use crate::post_xm::*;
use crate::post_xv::*;
use crate::seed::Seed;
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::judge::env;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::*;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::*;
#[cfg(verus_keep_ghost)]
use crate::sem_core::wmod;
#[cfg(verus_keep_ghost)]
use crate::judge_post::{fl_arith, neg_val, post_imul, post_mul, post_un};
use crate::post_sh_saf_x::numf_x;

verus! {

fn fl_arith_x(all: bool, lo: bool) -> (r: Vec<FlagT>)
    ensures r@ == fl_arith(all, lo), r@.len() == 6,
{
    fl6_x(ft_x(all), ft_x(lo), ft_x(lo), ft_x(all), ft_x(all), ft_x(all))
}

/// `neg_val`.
fn neg_val_x(w: Width, p: AbsVal) -> (r: AbsVal)
    requires w != Width::W16, vok(p),
    ensures r == neg_val(w, p), vok(r),
{
    let range = if is_w8(w) && matches!(p.kind, Kind::Num) { sub_range_x(Width::W8, cst_x(Width::W8, 0).range, p.range, false) }
        else { full_w_x(w) };
    AbsVal { sec: pfx8_x(p.sec) & wmask_x(w), kind: Kind::Num, range }
}

pub fn post_un_x(img: &Image, seed: &Seed, depth: u64, a: AbsState, op: Unary, w: Width, dst: Opnd, next: u64) -> (r: Option<AbsState>)
    requires wf(a@), ranges_ok(a@),
    ensures opt_st(r) == post_un(env(*img, *seed, depth as nat), a@, op, w, dst, next),
{
    reveal(post_un);
    if matches!(w, Width::W16) {
        return None;
    }
    match rd_x(img, seed, depth, &a, dst, w, next) {
        Some(p) => {
            let wm = wmask_x(w);
            let all = p.sec & wm != 0;
            let lo = bit8_x(p.sec, 0);
            match op {
                Unary::Not => wr_x(img, seed, depth, a, dst, w, numf_x(p.sec & wm, w), next),
                Unary::Neg => {
                    let f = fl_arith_x(all, lo);
                    let mut a = a;
                    with_flags_x(&mut a, f);
                    wr_x(img, seed, depth, a, dst, w, neg_val_x(w, p), next)
                },
                Unary::Inc | Unary::Dec => {
                    let f = fl6_x(a.flags[0], ft_x(lo), ft_x(lo), ft_x(all), ft_x(all), ft_x(all));
                    let v = if matches!(op, Unary::Inc) { add_val_x(w, p, cst_x(w, 1)) } else { sub_val_x(w, p, cst_x(w, 1)) };
                    let mut a = a;
                    with_flags_x(&mut a, f);
                    wr_x(img, seed, depth, a, dst, w, v, next)
                },
                Unary::Bswap => if matches!(dst, Opnd::Reg(_)) && matches!(w, Width::W4 | Width::W8) {
                    let n: u8 = if is_w8(w) { 8 } else { 4 };
                    let s = p.sec;
                    let m = mk8_x(
                        0 < n && bit8_x(s, n - 1), 1 < n && bit8_x(s, n - 2), 2 < n && bit8_x(s, n - 3), 3 < n && bit8_x(s, n - 4),
                        4 < n && bit8_x(s, if n >= 5 { n - 5 } else { 0 }), 5 < n && bit8_x(s, if n >= 6 { n - 6 } else { 0 }),
                        6 < n && bit8_x(s, if n >= 7 { n - 7 } else { 0 }), 7 < n && bit8_x(s, if n >= 8 { n - 8 } else { 0 }));
                    wr_x(img, seed, depth, a, dst, w, numf_x(m, w), next)
                } else {
                    None
                },
            }
        },
        None => None,
    }
}

pub fn post_mul_x(img: &Image, seed: &Seed, depth: u64, a: AbsState, op: MulDiv, w: Width, src: Opnd, next: u64) -> (r: Option<AbsState>)
    requires wf(a@), ranges_ok(a@),
    ensures opt_st(r) == post_mul(env(*img, *seed, depth as nat), a@, op, w, src, next),
{
    reveal(post_mul);
    if matches!(op, MulDiv::Div | MulDiv::Idiv) || matches!(w, Width::W16) {
        return None;
    }
    match rd_x(img, seed, depth, &a, src, w, next) {
        Some(q) => {
            let rax = gpr_x(&a, Gpr::Rax);
            let all = (rax.sec | q.sec) & wmask_x(w) != 0;
            let f = fl6_x(ft_x(all), FlagT::Undef, FlagT::Undef, FlagT::Undef, FlagT::Undef, ft_x(all));
            let mut a = a;
            with_flags_x(&mut a, f);
            if matches!(w, Width::W1) {
                let v = merge_x(Width::W2, rax, numf_x(if all { 3 } else { 0 }, Width::W2));
                set_gpr_x(&mut a, Gpr::Rax, v);
            } else {
                let v = numf_x(if all { wmask_x(w) } else { 0 }, w);
                let rdx = gpr_x(&a, Gpr::Rdx);
                set_gpr_x(&mut a, Gpr::Rax, merge_x(w, rax, v));
                set_gpr_x(&mut a, Gpr::Rdx, merge_x(w, rdx, v));
            }
            Some(a)
        },
        None => None,
    }
}

pub fn post_imul_x(img: &Image, seed: &Seed, depth: u64, a: AbsState, w: Width, dst: Gpr, src: Opnd, imm: Option<i64>, next: u64)
    -> (r: Option<AbsState>)
    requires wf(a@), ranges_ok(a@),
    ensures opt_st(r) == post_imul(env(*img, *seed, depth as nat), a@, w, dst, src, imm, next),
{
    reveal(post_imul);
    if matches!(w, Width::W1 | Width::W16) {
        return None;
    }
    match rd_x(img, seed, depth, &a, src, w, next) {
        Some(q) => {
            let x = match imm { None => trunc_x(w, gpr_x(&a, dst)), Some(_) => q };
            let all = (x.sec | q.sec) & wmask_x(w) != 0;
            let range = match imm {
                Some(k) => {
                    let half = half_x(w);
                    if 0 <= k && (k as i128) < half && matches!(q.kind, Kind::Num) && 0 <= q.range.lo && {
                        proof {
                            assert(wmod(w) <= two64());
                            assert(q.range.hi * (k as int) < 0x8000_0000_0000_0000_0000_0000_0000_0000int) by (nonlinear_arith)
                                requires q.range.hi < two64(), 0 <= k, (k as int) < half, half <= two64() / 2, 0 <= q.range.hi;
                        }
                        q.range.hi * (k as i128) < half
                    } {
                        proof {
                            assert(q.range.lo * (k as int) <= q.range.hi * (k as int)) by (nonlinear_arith) requires q.range.lo <= q.range.hi, 0 <= k;
                            assert(0 <= q.range.lo * (k as int)) by (nonlinear_arith) requires 0 <= q.range.lo, 0 <= k;
                        }
                        num_w_x(w, q.range.lo * (k as i128), q.range.hi * (k as i128), None)
                    } else {
                        full_w_x(w)
                    }
                },
                None => full_w_x(w),
            };
            let f = fl6_x(ft_x(all), FlagT::Undef, FlagT::Undef, FlagT::Undef, FlagT::Undef, ft_x(all));
            let mut a = a;
            with_flags_x(&mut a, f);
            let v = AbsVal { sec: if all { wmask_x(w) } else { 0 }, kind: Kind::Num, range };
            proof { assert(vok(v)); }
            wr_x(img, seed, depth, a, Opnd::Reg(dst), w, v, next)
        },
        None => None,
    }
}

} // verus!
