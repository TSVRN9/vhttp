//! `post_sh_ar_fl_x`'s shifts: `post_sh` and `post_shd` on exec states, each equal to its spec (CT-ASM PX-saf).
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
use crate::judge_post::{fl6, ft, count_imm, post_sh, post_shd, sh_flags, sh_range, sh_sec};
#[cfg(verus_keep_ghost)]
use crate::sem_core::{shift_count, wbits};

verus! {

/// `num(sec, full_w(w))`, a valid value.
pub fn numf_x(sec: u8, w: Width) -> (v: AbsVal)
    requires w != Width::W16,
    ensures v == num(sec, full_w(w)), vok(v),
{
    let range = full_w_x(w);
    proof { assert(vok(AbsVal { sec, kind: Kind::Num, range })); }
    AbsVal { sec, kind: Kind::Num, range }
}

pub fn count_x(c: Count) -> (r: Option<u8>)
    ensures match r { Some(k) => count_imm(c) == Some(k as nat), None => count_imm(c) is None },
{
    match c { Count::Imm(k) => Some(k), Count::One => Some(1), Count::Cl => None }
}

pub fn shift_count_x(w: Width, k: u8) -> (t: u8)
    ensures t as nat == shift_count(w, k as nat), t < 64,
{
    if is_w8(w) { k % 64 } else { k % 32 }
}

/// `2^t`.
fn pow2_x(t: u8) -> (r: i128)
    requires t < 64,
    ensures r as int == vstd::arithmetic::power2::pow2(t as nat), 0 < r < two64(),
{
    proof { crate::sound_saf_bitm::lemma_mask_pow(t as nat); }
    (1u64 << (t as u64)) as i128
}

/// `sh_range`, a valid number range.
pub fn sh_range_x(op: Shift, w: Width, p: AbsVal, count: Count) -> (r: Range)
    requires w != Width::W16,
    ensures r == sh_range(op, w, p, count), vok(num(0, r)),
{
    let k = match count_x(count) { Some(k) => k, None => { return full_w_x(w); } };
    let d = pow2_x(shift_count_x(w, k));
    let (lo, hi) = (p.range.lo, p.range.hi);
    let m = wmod_x(w);
    if !matches!(p.kind, Kind::Num) || lo < 0 || lo > hi || hi >= m {
        return full_w_x(w);
    }
    match op {
        Shift::Shl => if hi < m / d {
            proof {
                crate::sound_saf_math::lemma_mul_below(lo as int, hi as int, d as int, m as int);
                crate::sound_saf_math::lemma_mul_below(hi as int, hi as int, d as int, m as int);
            }
            Range { lo: lo * d, hi: hi * d, lt: None }
        } else {
            full_w_x(w)
        },
        Shift::Shr | Shift::Sar => if matches!(op, Shift::Shr) || hi < m / 2 {
            proof {
                vstd::arithmetic::div_mod::lemma_div_is_ordered(lo as int, hi as int, d as int);
                vstd::arithmetic::div_mod::lemma_div_nonincreasing(hi as int, d as int);
                vstd::arithmetic::div_mod::lemma_div_pos_is_pos(lo as int, d as int);
            }
            Range { lo: lo / d, hi: hi / d, lt: p.range.lt }
        } else {
            full_w_x(w)
        },
        _ => full_w_x(w),
    }
}

fn sh_sec_x(op: Shift, w: Width, p: u8, count: Count, spread: bool) -> (r: u8)
    ensures r == sh_sec(op, w, p, count, spread),
{
    let wm = wmask_x(w);
    let m = p & wm;
    let wide = if m != 0 || spread { wm } else { 0 };
    match count_x(count) {
        Some(k) => if spread {
            wide
        } else {
            let q = shift_count_x(w, k) / 8;
            match op {
                Shift::Shl => (pfx8_x(m) << q) & wm,
                Shift::Shr => (sfx8_x(m) >> q) & wm,
                _ => if m != 0 { wm } else { 0 },
            }
        },
        None => wide,
    }
}

fn all_undef_x() -> (r: Vec<FlagT>)
    ensures r@ == fl6(FlagT::Undef, FlagT::Undef, FlagT::Undef, FlagT::Undef, FlagT::Undef, FlagT::Undef), r@.len() == 6,
{
    fl6_x(FlagT::Undef, FlagT::Undef, FlagT::Undef, FlagT::Undef, FlagT::Undef, FlagT::Undef)
}

fn same_x(f: &Vec<FlagT>) -> (r: Vec<FlagT>)
    requires f@.len() == 6,
    ensures r@ == f@,
{
    let r = fl6_x(f[0], f[1], f[2], f[3], f[4], f[5]);
    proof { assert(r@ =~= f@); }
    r
}

fn sh_flags_x(op: Shift, w: Width, count: Count, f: &Vec<FlagT>, s: bool) -> (r: Vec<FlagT>)
    requires f@.len() == 6,
    ensures r@ == sh_flags(op, w, count, f@, s), r@.len() == 6,
{
    match count_x(count) {
        None => all_undef_x(),
        Some(k) => {
            let t = shift_count_x(w, k);
            let of = if t == 1 { ft_x(s) } else { FlagT::Undef };
            if t == 0 {
                same_x(f)
            } else {
                match op {
                    Shift::Shl | Shift::Shr => fl6_x(
                        if (t as u64) < 8 * wb_x(w) { ft_x(s) } else { FlagT::Undef }, ft_x(s), FlagT::Undef, ft_x(s), ft_x(s), of),
                    Shift::Sar => fl6_x(ft_x(s), ft_x(s), FlagT::Undef, ft_x(s), ft_x(s), of),
                    _ => fl6_x(ft_x(s), f[1], f[2], f[3], f[4], of),
                }
            }
        },
    }
}

pub fn post_sh_x(img: &Image, seed: &Seed, depth: u64, a: AbsState, op: Shift, w: Width, dst: Opnd, count: Count, next: u64)
    -> (r: Option<AbsState>)
    requires wf(a@), ranges_ok(a@),
    ensures opt_st(r) == post_sh(env(*img, *seed, depth as nat), a@, op, w, dst, count, next),
{
    reveal(post_sh);
    if matches!(w, Width::W16) {
        return None;
    }
    let rc = matches!(op, Shift::Rcl | Shift::Rcr);
    if rc && matches!(a.flags[0], FlagT::Undef) {
        return None;
    }
    match rd_x(img, seed, depth, &a, dst, w, next) {
        Some(p) => {
            let rcx = gpr_x(&a, Gpr::Rcx);
            let cs = (matches!(count, Count::Cl) && bit8_x(rcx.sec, 0)) || (rc && matches!(a.flags[0], FlagT::Sec));
            let sec = sh_sec_x(op, w, p.sec, count, cs);
            let s = p.sec & wmask_x(w) != 0 || cs;
            let f = sh_flags_x(op, w, count, &a.flags, s);
            let mut a = a;
            with_flags_x(&mut a, f);
            let range = sh_range_x(op, w, p, count);
            proof { assert(vok(AbsVal { sec, kind: Kind::Num, range })); }
            wr_x(img, seed, depth, a, dst, w, AbsVal { sec, kind: Kind::Num, range }, next)
        },
        None => None,
    }
}

/// `post_shd`'s flags (split out of `post_shd_x` for rlimit).
fn shd_flags_x(a: &AbsState, w: Width, count: Count, s: bool) -> (f: Vec<FlagT>)
    requires wf(a@),
    ensures f@.len() == 6, f@ == match count_imm(count) {
        None => fl6(FlagT::Undef, FlagT::Undef, FlagT::Undef, FlagT::Undef, FlagT::Undef, FlagT::Undef),
        Some(k) => {
            let t = shift_count(w, k);
            if t == 0 { a@.flags } else { fl6(ft(s), ft(s), FlagT::Undef, ft(s), ft(s), if t == 1 { ft(s) } else { FlagT::Undef }) }
        },
    },
{
    match count_x(count) {
        None => all_undef_x(),
        Some(k) => {
            let t = shift_count_x(w, k);
            if t == 0 {
                same_x(&a.flags)
            } else {
                fl6_x(ft_x(s), ft_x(s), FlagT::Undef, ft_x(s), ft_x(s), if t == 1 { ft_x(s) } else { FlagT::Undef })
            }
        },
    }
}

pub fn post_shd_x(img: &Image, seed: &Seed, depth: u64, a: AbsState, w: Width, dst: Opnd, src: Gpr, count: Count, next: u64)
    -> (r: Option<AbsState>)
    requires wf(a@), ranges_ok(a@),
    ensures opt_st(r) == post_shd(env(*img, *seed, depth as nat), a@, w, dst, src, count, next),
{
    reveal(post_shd);
    if matches!(w, Width::W16) {
        return None;
    }
    let defined = match count_x(count) {
        Some(k) => (shift_count_x(w, k) as u64) <= 8 * wb_x(w),
        None => matches!(w, Width::W4 | Width::W8),
    };
    match (rd_x(img, seed, depth, &a, dst, w, next), rd_x(img, seed, depth, &a, Opnd::Reg(src), w, next)) {
        (Some(p), Some(q)) => if !defined {
            None
        } else {
            let rcx = gpr_x(&a, Gpr::Rcx);
            let s = (p.sec | q.sec) & wmask_x(w) != 0 || (matches!(count, Count::Cl) && bit8_x(rcx.sec, 0));
            let f = shd_flags_x(&a, w, count, s);
            let mut a = a;
            with_flags_x(&mut a, f);
            wr_x(img, seed, depth, a, dst, w, numf_x(if s { wmask_x(w) } else { 0 }, w), next)
        },
        _ => None,
    }
}

} // verus!
