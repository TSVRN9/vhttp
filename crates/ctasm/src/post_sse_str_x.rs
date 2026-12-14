//! `post_x`'s SseStr group (SSE, REP MOVS, REP STOS), exact against `post_x::post_body` (CT-ASM PX0 froze the signature).
use crate::elf::Image;
use crate::mask_ss_x::*;
use crate::post_x::{clear_cmp_x, one_x};
use crate::post_xm::*;
use crate::post_xv::*;
use crate::rep_ss_x::post_rep_x;
use crate::isa::*;
use crate::seed::Seed;
use crate::taint::*;
use crate::taint_ops::eq_opnd;
#[cfg(verus_keep_ghost)]
use crate::judge::env;
#[cfg(verus_keep_ghost)]
use crate::post_x::{post_body, succ_v};
#[cfg(verus_keep_ghost)]
use crate::judge_mem::*;
#[cfg(verus_keep_ghost)]
use crate::judge_sse::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::*;
#[cfg(verus_keep_ghost)]
use crate::sound::{grp, Grp};
#[cfg(verus_keep_ghost)]
use crate::taint_ops::wf;
use vstd::prelude::*;

verus! {

/// The SSE forms and REP MOVS/STOS: `post_data` on `a` with the flags' origin cleared, one successor at `next`
/// (`one_x`).
///
/// Shared mirrors for this group besides the list below: `post_xm::{span_ok_x, cut_region_x, drop_slots_x}`,
/// `post_xv::{mk16_x, bit16_x, on16_x, lt_add_x, rng_x}`. To mirror here: `judge_sse::post_sse` (opaque: reveal it) with
/// `aligned`, `mem16` (`lane_x` per lane, `mk16_x`), `src16`, `set_xmm`, `store16` (`store_x` with `m` the mask itself),
/// `elem16`, `unpack16`, `sse_mask` (`sem_sse::sel`), `ps_mask`, `post_movgx`, `post_mov128`; and `post_rep` (opaque)
/// with `rep_elt`, `rep_span` (`span_ok_x` with `n = c.hi * eb`), `rep_adv` (`rng_x`), its stack filter
/// (`drop_slots_x` with `h = di.hi + c.hi * eb`) and `all_pub_x` over `[si.lo, si.hi + c.hi * eb)`.
///
/// Shared mirrors (each `==` its spec, `vok`/`ranges_ok` carried through): `post_x::{clear_cmp_x, one_x}`;
/// `post_xm::{gpr_x, set_gpr_x, with_flags_x, rd_x, wr_x, acc_x, load_x, lane_x, mem_sec_x, all_pub_x, store_x, abs_ea_x}`;
/// `post_xv::{add_val_x, sub_val_x, trunc_x, merge_x, cst_x, full_w_x, num_w_x, wmask_x, wmod_x, wb_x, is_w8, bit8_x,
/// pfx8_x, sfx8_x, mk8_x, ft_x, fl6_x, cond_t_x}`; `taint_ops::{clone_state, jv_x (join_val), eq_opnd, eq_gpr}`.
/// `aligned`.
fn aligned_x(r: Region, rg: Range) -> (b: bool)
    ensures b == aligned(r, rg),
{
    rg.lo == rg.hi && match r {
        Region::Stack => stk_al_x(rg.lo),
        Region::Image => rg.lo % 16 == 0,
        _ => false,
    }
}

/// A stack offset 8 below a 16-byte boundary.
fn stk_al_x(lo: i128) -> (b: bool)
    ensures b == ((lo + 8) % 16 == 0),
{
    lo % 16 == 8 || lo % 16 == -8
}

/// `mem16`, `n <= 16` lanes read.
fn mem16_x(a: &AbsState, r: Region, rg: Range, n: u64) -> (m: u16)
    requires n <= 16, rg.lo <= rg.hi, rg.hi + n <= i128_max(),
    ensures m == mem16(a@, r, rg, n as nat),
{
    build16(move |j: u16| -> (b: bool)
        requires j < 16
        ensures b == (j < n && mem_sec(a@, r, rg, j as int))
        { lane_x(a, r, rg, n, j as u8) },
        Ghost(|j: int| j < n as nat && mem_sec(a@, r, rg, j)))
}

/// `src16`.
fn src16_x(img: &Image, seed: &Seed, depth: u64, a: &AbsState, o: Opnd, al: bool, next: u64) -> (r: Option<u16>)
    requires wf(a@), ranges_ok(a@),
    ensures r == src16(env(*img, *seed, depth as nat), a@, o, al, next),
{
    match o {
        Opnd::Xmm(y) => if y < 16 { Some(a.xmm[y as usize]) } else { None },
        Opnd::Mem(m) => match acc_x(img, seed, depth, a, m, next, 16, false) {
            Some((r, rg)) => if al && !aligned_x(r, rg) { None } else { Some(mem16_x(a, r, rg, 16)) },
            None => None,
        },
        _ => None,
    }
}

/// `set_xmm`.
fn set_xmm_x(a: AbsState, x: u8, m: u16) -> (b: AbsState)
    requires wf(a@), x < 16,
    ensures b@ == set_xmm(a@, x, m), wf(b@), ranges_ok(a@) ==> ranges_ok(b@),
{
    let mut b = a;
    b.xmm.set(x as usize, m);
    b
}

/// `store16`.
fn store16_x(img: &Image, seed: &Seed, depth: u64, a: AbsState, m: Mem, x: u16, n: u64, al: bool, next: u64) -> (r: Option<AbsState>)
    requires wf(a@), ranges_ok(a@), n == 8 || n == 16,
    ensures opt_st(r) == store16(env(*img, *seed, depth as nat), a@, m, x, n as nat, al, next), r matches Some(b) ==> wf(b@) && ranges_ok(b@),
{
    match acc_x(img, seed, depth, &a, m, next, n, true) {
        Some((r, rg)) => if al && !aligned_x(r, rg) { None } else {
            Some(store_x(a, r, rg, n, x, Ghost(|j: int| bit16(x, j)), top8_x(), false))
        },
        None => None,
    }
}

fn low16_x(n: u64) -> (m: u16)
    requires n == 4 || n == 8,
    ensures m == low16(n as nat),
{
    proof {
        assert(low16(4) == 0xfu16) by (compute);
        assert(low16(8) == 0xffu16) by (compute);
    }
    if n == 4 { 0xf } else { 0xff }
}

/// `post_movgx`.
fn post_movgx_x(img: &Image, seed: &Seed, depth: u64, a: AbsState, dst: Opnd, src: Opnd, n: u64, next: u64) -> (r: Option<AbsState>)
    requires wf(a@), ranges_ok(a@), n == 4 || n == 8,
    ensures opt_st(r) == post_movgx(env(*img, *seed, depth as nat), a@, dst, src, n as nat, next),
        r matches Some(b) ==> wf(b@) && ranges_ok(b@),
{
    let lo = low16_x(n);
    match dst {
        Opnd::Xmm(x) => if x >= 16 { None } else {
            match src {
                Opnd::Xmm(y) => if y < 16 { let m = a.xmm[y as usize] & lo; Some(set_xmm_x(a, x, m)) } else { None },
                Opnd::Reg(g) => { let m = (gpr_x(&a, g).sec as u16) & lo; Some(set_xmm_x(a, x, m)) },
                Opnd::Mem(m) => match acc_x(img, seed, depth, &a, m, next, n, false) {
                    Some((r, rg)) => { let mm = mem16_x(&a, r, rg, n); Some(set_xmm_x(a, x, mm)) },
                    None => None,
                },
                _ => None,
            }
        },
        _ => match src {
            Opnd::Xmm(y) => if y < 16 {
                let w = if n == 4 { Width::W4 } else { Width::W8 };
                let fw = full_w_x(w);
                let v = AbsVal { sec: (a.xmm[y as usize] & lo) as u8, kind: Kind::Num, range: fw };
                proof { assert(vok(v)); }
                wr_x(img, seed, depth, a, dst, w, v, next)
            } else { None },
            _ => None,
        },
    }
}

/// `post_mov128`.
fn post_mov128_x(img: &Image, seed: &Seed, depth: u64, a: AbsState, dst: Opnd, src: Opnd, al: bool, next: u64) -> (r: Option<AbsState>)
    requires wf(a@), ranges_ok(a@),
    ensures opt_st(r) == post_mov128(env(*img, *seed, depth as nat), a@, dst, src, al, next),
        r matches Some(b) ==> wf(b@) && ranges_ok(b@),
{
    match (dst, src) {
        (Opnd::Xmm(x), _) => if x >= 16 { None } else {
            match src16_x(img, seed, depth, &a, src, al, next) { Some(m) => Some(set_xmm_x(a, x, m)), None => None }
        },
        (Opnd::Mem(m), Opnd::Xmm(y)) => if y >= 16 { None } else {
            let v = a.xmm[y as usize];
            store16_x(img, seed, depth, a, m, v, 16, al, next)
        },
        _ => None,
    }
}

/// `post_sse` for `movsd`.
fn post_movsd_x(img: &Image, seed: &Seed, depth: u64, a: AbsState, ps: PsKind, dst: Opnd, src: Opnd, imm: u8, next: u64)
    -> (r: Option<AbsState>)
    requires wf(a@), ranges_ok(a@),
    ensures opt_st(r) == post_sse(env(*img, *seed, depth as nat), a@, Sse::Movsd, ps, dst, src, imm, next),
        r matches Some(b) ==> wf(b@) && ranges_ok(b@),
{
    proof { reveal(post_sse); }
    match (dst, src) {
        (Opnd::Xmm(x), Opnd::Xmm(y)) => if x < 16 && y < 16 {
            let m = (a.xmm[x as usize] & 0xff00u16) | (a.xmm[y as usize] & 0x00ffu16);
            Some(set_xmm_x(a, x, m))
        } else { None },
        (Opnd::Xmm(x), Opnd::Mem(m)) => if x >= 16 { None } else {
            match acc_x(img, seed, depth, &a, m, next, 8, false) {
                Some((r, rg)) => { let mm = mem16_x(&a, r, rg, 8); Some(set_xmm_x(a, x, mm)) },
                None => None,
            }
        },
        (Opnd::Mem(m), Opnd::Xmm(y)) => if y >= 16 { None } else {
            let v = a.xmm[y as usize];
            store16_x(img, seed, depth, a, m, v, 8, false, next)
        },
        _ => None,
    }
}

/// `post_sse` for `pinsrw`.
fn post_pinsrw_x(img: &Image, seed: &Seed, depth: u64, a: AbsState, ps: PsKind, dst: Opnd, src: Opnd, imm: u8, next: u64)
    -> (r: Option<AbsState>)
    requires wf(a@), ranges_ok(a@),
    ensures opt_st(r) == post_sse(env(*img, *seed, depth as nat), a@, Sse::Pinsrw, ps, dst, src, imm, next),
        r matches Some(b) ==> wf(b@) && ranges_ok(b@),
{
    proof { reveal(post_sse); }
    match dst {
        Opnd::Xmm(x) => if x >= 16 { None } else {
            let k = imm % 8;
            let lanes: Option<u16> = match src {
                Opnd::Reg(g) => Some((gpr_x(&a, g).sec as u16) & 3u16),
                Opnd::Mem(m) => match acc_x(img, seed, depth, &a, m, next, 2, false) {
                    Some((r, rg)) => Some(mem16_x(&a, r, rg, 2)),
                    None => None,
                },
                _ => None,
            };
            match lanes {
                Some(l) => {
                    let old = a.xmm[x as usize];
                    let mm = build16(move |j: u16| -> (b: bool)
                        requires j < 16
                        ensures b == (if j as int == 2 * k as int || j as int == 2 * k as int + 1 { bit16(l, j as int - 2 * k as int) } else { bit16(old, j as int) })
                        {
                            if j == 2 * (k as u16) || j == 2 * (k as u16) + 1 { bit16_x(l, j - 2 * (k as u16)) } else { bit16_x(old, j) }
                        },
                        Ghost(|j: int| if j == 2 * k as int || j == 2 * k as int + 1 { bit16(l, j - 2 * k as int) } else { bit16(old, j) }));
                    Some(set_xmm_x(a, x, mm))
                },
                None => None,
            }
        },
        _ => None,
    }
}

/// `post_sse` (opaque).
fn post_sse_x(img: &Image, seed: &Seed, depth: u64, a: AbsState, op: Sse, ps: PsKind, dst: Opnd, src: Opnd, imm: u8, next: u64)
    -> (r: Option<AbsState>)
    requires wf(a@), ranges_ok(a@),
    ensures opt_st(r) == post_sse(env(*img, *seed, depth as nat), a@, op, ps, dst, src, imm, next),
        r matches Some(b) ==> wf(b@) && ranges_ok(b@),
{
    proof { reveal(post_sse); }
    match op {
        Sse::Movd => post_movgx_x(img, seed, depth, a, dst, src, 4, next),
        Sse::Movq => post_movgx_x(img, seed, depth, a, dst, src, 8, next),
        Sse::Movaps | Sse::Movdqa => post_mov128_x(img, seed, depth, a, dst, src, true, next),
        Sse::Movups | Sse::Movdqu | Sse::Movupd => post_mov128_x(img, seed, depth, a, dst, src, false, next),
        Sse::Movsd => post_movsd_x(img, seed, depth, a, ps, dst, src, imm, next),
        Sse::Pinsrw => post_pinsrw_x(img, seed, depth, a, ps, dst, src, imm, next),
        Sse::Pmovmskb => match (dst, src) {
            (Opnd::Reg(_), Opnd::Xmm(y)) => if y < 16 {
                let m = a.xmm[y as usize];
                let rg = num_w_x(Width::W4, 0, 0xffff, None);
                let v = AbsVal { sec: (if m & 0x00ffu16 != 0 { 1u8 } else { 0u8 }) | (if m & 0xff00u16 != 0 { 2u8 } else { 0u8 }),
                    kind: Kind::Num, range: rg };
                proof { assert(vok(v)); }
                wr_x(img, seed, depth, a, dst, Width::W4, v, next)
            } else { None },
            _ => None,
        },
        Sse::PsImm => match dst {
            Opnd::Xmm(x) => if x < 16 {
                match ps_mask_x(ps, a.xmm[x as usize], imm) { Some(m) => Some(set_xmm_x(a, x, m)), None => None }
            } else { None },
            _ => None,
        },
        _ => match dst {
            Opnd::Xmm(x) => if x < 16 {
                match src16_x(img, seed, depth, &a, src, true, next) {
                    Some(s) => match sse_mask_x(op, a.xmm[x as usize], s, imm, eq_opnd(src, dst)) {
                        Some(m) => Some(set_xmm_x(a, x, m)),
                        None => None,
                    },
                    None => None,
                }
            } else { None },
            _ => None,
        },
    }
}

pub fn post_sse_str_x(img: &Image, seed: &Seed, depth: u64, i: Instr, next: u64, a: &AbsState) -> (r: Option<Vec<(u64, AbsState)>>)
    requires grp(i) == Grp::SseStr, wf(a@), ranges_ok(a@),
    ensures succ_v(r) == post_body(env(*img, *seed, depth as nat), i, next, a@),
{
    let a1 = clear_cmp_x(a);
    match i {
        Instr::Sse { op, ps, dst, src, imm } => one_x(next, post_sse_x(img, seed, depth, a1, op, ps, dst, src, imm, next)),
        Instr::RepMovs { w } => one_x(next, post_rep_x(img, seed, depth, &a1, w, true)),
        Instr::RepStos { w } => one_x(next, post_rep_x(img, seed, depth, &a1, w, false)),
        _ => { proof { assert(false); } None },
    }
}

} // verus!
