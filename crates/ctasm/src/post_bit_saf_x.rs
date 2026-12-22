//! `post_sh_ar_fl_x`'s bit tests, SETcc and CMOVcc on exec states, each equal to its spec (CT-ASM PX-saf).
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
use crate::judge_post::{cond_t, post_bit};
use crate::post_sh_saf_x::numf_x;

verus! {

pub fn post_bit_x(img: &Image, seed: &Seed, depth: u64, a: AbsState, op: BitOp, w: Width, dst: Opnd, bo: Opnd, next: u64)
    -> (r: Option<AbsState>)
    requires wf(a@), ranges_ok(a@),
    ensures opt_st(r) == post_bit(env(*img, *seed, depth as nat), a@, op, w, dst, bo, next),
{
    reveal(post_bit);
    if matches!(w, Width::W1 | Width::W16) || !matches!(bo, Opnd::Imm(_) | Opnd::Reg(_)) || !matches!(dst, Opnd::Reg(_) | Opnd::Mem(_))
        || (matches!(dst, Opnd::Mem(_)) && matches!(bo, Opnd::Reg(_))) {
        return None;
    }
    let wm = wmask_x(w);
    let bsec = match bo { Opnd::Reg(r) => gpr_x(&a, r).sec & wm != 0, _ => false };
    match rd_x(img, seed, depth, &a, dst, w, next) {
        Some(p) => {
            let cf = match bo {
                Opnd::Imm(k) => {
                    let m = imm_mod_x(k, Width::W1) as u64;
                    let wbits = 8 * wb_x(w);
                    proof { assert(w == Width::W2 || w == Width::W4 || w == Width::W8); }
                    let q = (m % wbits) / 8;
                    proof { assert(q < 8); }
                    let idx = q as u8;
                    proof {
                        assert(crate::sem_core::wmod(Width::W1) == 256);
                        assert(m as int == k as int % 256);
                        assert(wbits as int == crate::sem_core::wbits(w) as int);
                        assert(idx as int == ((k as int % 256) % crate::sem_core::wbits(w) as int) / 8);
                    }
                    bit8_x(p.sec, idx)
                },
                _ => bsec || p.sec & wm != 0,
            };
            let f = fl6_x(ft_x(cf), FlagT::Undef, FlagT::Undef, a.flags[3], FlagT::Undef, FlagT::Undef);
            let mut a = a;
            with_flags_x(&mut a, f);
            if matches!(op, BitOp::Bt) {
                Some(a)
            } else {
                let m = (p.sec | (if bsec { 0xffu8 } else { 0u8 })) & wm;
                wr_x(img, seed, depth, a, dst, w, numf_x(m, w), next)
            }
        },
        None => None,
    }
}

pub fn post_setcc_x(img: &Image, seed: &Seed, depth: u64, a: AbsState, c: Cond, dst: Opnd, next: u64) -> (r: Option<AbsState>)
    requires wf(a@), ranges_ok(a@),
    ensures opt_st(r) == ({
        let t = cond_t(a@.flags, c);
        if t is Undef { None } else { wr(env(*img, *seed, depth as nat), a@, dst, Width::W1, num(if t is Sec { 1 } else { 0 }, num_w(Width::W1, 0, 1, None)), next) }
    }),
{
    let t = cond_t_x(&a.flags, c);
    if matches!(t, FlagT::Undef) {
        None
    } else {
        let range = num_w_x(Width::W1, 0, 1, None);
        let v = AbsVal { sec: if matches!(t, FlagT::Sec) { 1 } else { 0 }, kind: Kind::Num, range };
        wr_x(img, seed, depth, a, dst, Width::W1, v, next)
    }
}

proof fn lemma_join_vok(a: AbsVal, b: AbsVal)
    requires vok(a), vok(b),
    ensures vok(join_val(a, b)),
{
    if a.kind == b.kind {
    } else {
        assert(vok(join_val(a, b)));
    }
}

pub fn post_cmov_x(img: &Image, seed: &Seed, depth: u64, a: AbsState, c: Cond, w: Width, dst: Gpr, src: Opnd, next: u64)
    -> (r: Option<AbsState>)
    requires wf(a@), ranges_ok(a@),
    ensures opt_st(r) == ({
        let t = cond_t(a@.flags, c);
        match rd(env(*img, *seed, depth as nat), a@, src, w, next) {
            Some(q) => if t is Undef { None } else {
                let v = join_val(trunc(w, gpr(a@, dst)), q);
                wr(env(*img, *seed, depth as nat), a@, Opnd::Reg(dst), w, AbsVal { sec: v.sec | (if t is Sec { wmask(w) } else { 0 }), ..v }, next)
            },
            None => None,
        }
    }),
{
    let t = cond_t_x(&a.flags, c);
    match rd_x(img, seed, depth, &a, src, w, next) {
        Some(q) => if matches!(t, FlagT::Undef) {
            None
        } else {
            let old = trunc_x(w, gpr_x(&a, dst));
            let v = crate::taint_ops::jv_x(false, old, q);
            proof { lemma_join_vok(old, q); }
            let v2 = AbsVal { sec: v.sec | (if matches!(t, FlagT::Sec) { wmask_x(w) } else { 0 }), ..v };
            wr_x(img, seed, depth, a, Opnd::Reg(dst), w, v2, next)
        },
        None => None,
    }
}

} // verus!
